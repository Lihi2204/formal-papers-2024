module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hongbin Chen, Changtao Sheng, and Li-Lian Wang,
"FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic Implementation in One Dimension",
arXiv:2407.08988 (v1), https://arxiv.org/abs/2407.08988. Original paper copyright (c) 2024 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2407_08988/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonuniform Interval Meshes for the 1D Nonlocal Laplacian

Canonical one-dimensional nonuniform finite element meshes on `[a, b]` from Hongbin Chen, Changtao
Sheng, and Li-Lian Wang, *FEM on nonuniform meshes for nonlocal Laplacian: Semi-analytic
Implementation in One Dimension* (`arXiv:2407.08988v1`, Sections 3.1 and 3.2):

1. **Boundary-graded mesh** (`boundaryGradedMesh`): symmetric algebraic grading on `2 * m`
   subintervals clustering nodes near `a` and `b`.
2. **Midpoint-graded mesh** (`midpointGradedMesh`): symmetric algebraic grading on `2 * m`
   subintervals clustering nodes near `(a + b) / 2`.
3. **Geometric mesh** (`geometricMesh`): symmetric geometric grading on `2 * m` subintervals with
   ratio `q ∈ (0, 1)`.
4. **Shishkin piecewise-uniform mesh** (`shishkinMesh`): three-zone piecewise-uniform subdivision on
   `2 * M + N` elements with boundary fine step `shishkinFineStep` and interior coarse step
   `shishkinCoarseStep` for `η ∈ (0, 1 / 2)` (Section 3.1(iii)).

## Main declarations

* `boundaryGradedMesh`, `isStrictIntervalSubdivision_boundaryGradedMesh`,
  `boundaryGradedMesh_one_sub_zero`, `boundaryGradedMesh_eq_uniform_of_one`,
  `boundaryGradedMesh_eq_uniformKnots_of_one`: boundary-graded mesh and uniform-limit bridge.
* `midpointGradedMesh`, `isStrictIntervalSubdivision_midpointGradedMesh`,
  `midpointGradedMesh_succ_sub_midpoint`: midpoint-graded mesh for interior discontinuities.
* `geometricMesh`, `isStrictIntervalSubdivision_geometricMesh`, `geometricMesh_one_sub_zero`,
  `geometricMesh_midpoint_sub_pred`, `geometricMesh_succ_sub_midpoint`: geometric mesh.
* `shishkinFineStep`, `shishkinCoarseStep`, `shishkinMesh`, `shishkinMesh_succ_sub_castSucc`,
  `isStrictIntervalSubdivision_shishkinMesh`, `shishkinCoarseStep_div_shishkinFineStep`:
  three-zone piecewise-uniform Shishkin mesh.

## Source correspondence

`arxiv-version-CSW2024.tex` (`arXiv:2407.08988v1`):
- Section 3.1(i), `\label{GradedM1}` (lines 1287–1294): `boundaryGradedMesh` and properties.
- Section 3.1(ii), `\label{GeometricM3}` (lines 1304–1312): `geometricMesh` and properties.
- Section 3.1(iii) (lines 1319–1331): `shishkinFineStep`, `shishkinCoarseStep`, `shishkinMesh`.
- Section 3.2 Example 2, `\label{GradedM}` (lines 1725–1733): `midpointGradedMesh` and properties.

## Formalization Notes

None for the mesh definitions formalized in this module; note that Section 3.1(iii) writes
`[0, η]` and `[1 - η, 1]` on the unit interval while giving step formulas for general `[a, b]`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_08988

private lemma fin_rev_val {n : ℕ} (j : Fin (n + 1)) : (Fin.rev j).val = n - j.val := by
  rw [Fin.val_rev]; omega

private lemma rev_div_eq_two_sub {m : ℕ} (hm : 0 < m) (j : Fin (2 * m + 1)) :
    ((Fin.rev j).val : ℝ) / (m : ℝ) = 2 - (j.val : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [fin_rev_val, Nat.cast_sub (Nat.le_of_lt_succ j.isLt), Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hm_ne]

private lemma two_sub_rev_div {m : ℕ} (hm : 0 < m) (j : Fin (2 * m + 1)) :
    2 - ((Fin.rev j).val : ℝ) / (m : ℝ) = (j.val : ℝ) / (m : ℝ) := by
  linarith [rev_div_eq_two_sub hm j]

/-! ### 1. Boundary-graded mesh -/

/-- Symmetric boundary-graded mesh on `[a, b]` with `2 * m` subintervals and exponent `γ`,
clustering nodes near endpoints `a` and `b`. -/
def boundaryGradedMesh (a b : ℝ) (m : ℕ) (γ : ℝ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.val < m then a + ((b - a) / 2) * ((j.val : ℝ) / m) ^ γ
  else b - ((b - a) / 2) * (2 - (j.val : ℝ) / m) ^ γ

/-- Definitional expansion of `boundaryGradedMesh`. -/
theorem boundaryGradedMesh_def (a b : ℝ) (m : ℕ) (γ : ℝ) :
    boundaryGradedMesh a b m γ = fun j ↦
      if j.val < m then a + ((b - a) / 2) * ((j.val : ℝ) / m) ^ γ
      else b - ((b - a) / 2) * (2 - (j.val : ℝ) / m) ^ γ := rfl

/-- Evaluation formula for `boundaryGradedMesh`. -/
@[simp, grind =]
theorem boundaryGradedMesh_apply (a b : ℝ) (m : ℕ) (γ : ℝ) (j : Fin (2 * m + 1)) :
    boundaryGradedMesh a b m γ j =
      if j.val < m then a + ((b - a) / 2) * ((j.val : ℝ) / m) ^ γ
      else b - ((b - a) / 2) * (2 - (j.val : ℝ) / m) ^ γ := rfl

/-- Left-half formula for `boundaryGradedMesh` when `j.val < m`. -/
theorem boundaryGradedMesh_of_lt (a b : ℝ) {m : ℕ} (γ : ℝ) {j : Fin (2 * m + 1)} (hj : j.val < m) :
    boundaryGradedMesh a b m γ j = a + ((b - a) / 2) * ((j.val : ℝ) / m) ^ γ := by
  rw [boundaryGradedMesh_apply, ite_eq_left hj]

/-- Right-half formula for `boundaryGradedMesh` when `m ≤ j.val`. -/
theorem boundaryGradedMesh_of_ge (a b : ℝ) {m : ℕ} (γ : ℝ) {j : Fin (2 * m + 1)} (hj : m ≤ j.val) :
    boundaryGradedMesh a b m γ j = b - ((b - a) / 2) * (2 - (j.val : ℝ) / m) ^ γ := by
  rw [boundaryGradedMesh_apply, ite_eq_right (not_lt.mpr hj)]

/-- Left endpoint value `boundaryGradedMesh a b m γ 0 = a` for `0 < m` and `0 < γ`. -/
theorem boundaryGradedMesh_zero (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    boundaryGradedMesh a b m γ 0 = a := by
  rw [boundaryGradedMesh_of_lt a b γ (by simpa using hm)]; simp [Real.zero_rpow hγ.ne']

/-- Right endpoint value `boundaryGradedMesh a b m γ (Fin.last (2 * m)) = b` for `0 < m` and
`0 < γ`. -/
theorem boundaryGradedMesh_last (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    boundaryGradedMesh a b m γ (Fin.last (2 * m)) = b := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [boundaryGradedMesh_of_ge a b γ (by simp only [Fin.val_last]; omega)]
  have hdiv : ((Fin.last (2 * m)).val : ℝ) / (m : ℝ) = 2 := by
    rw [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hm_ne]
  rw [hdiv, sub_self, Real.zero_rpow hγ.ne', mul_zero, sub_zero]

/-- Midpoint value `boundaryGradedMesh a b m γ ⟨m, _⟩ = (a + b) / 2` for `0 < m`. -/
theorem boundaryGradedMesh_midpoint (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ) :
    boundaryGradedMesh a b m γ ⟨m, by omega⟩ = (a + b) / 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [boundaryGradedMesh_of_ge a b γ le_rfl]
  dsimp only; rw [div_self hm_ne]; norm_num [Real.one_rpow]; ring

/-- Reflection symmetry of `boundaryGradedMesh` across `(a + b) / 2` for `0 < m`. -/
theorem boundaryGradedMesh_rev (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ) (j : Fin (2 * m + 1)) :
    boundaryGradedMesh a b m γ (Fin.rev j) = a + b - boundaryGradedMesh a b m γ j := by
  have hj_le : j.val ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  rcases lt_trichotomy j.val m with hj_lt | hj_eq | hj_gt
  · have hge : m ≤ (Fin.rev j).val := by rw [fin_rev_val]; omega
    rw [boundaryGradedMesh_of_ge a b γ hge,
      boundaryGradedMesh_of_lt a b γ hj_lt, two_sub_rev_div hm j]; ring
  · have hrev : Fin.rev j = ⟨m, by omega⟩ := Fin.ext (by rw [fin_rev_val]; dsimp; omega)
    have hmid : j = ⟨m, by omega⟩ := Fin.ext hj_eq
    rw [congrArg (boundaryGradedMesh a b m γ) hrev, congrArg (boundaryGradedMesh a b m γ) hmid,
      boundaryGradedMesh_midpoint a b hm γ]; ring
  · have hlt : (Fin.rev j).val < m := by rw [fin_rev_val]; omega
    rw [boundaryGradedMesh_of_lt a b γ hlt,
      boundaryGradedMesh_of_ge a b γ hj_gt.le, rev_div_eq_two_sub hm j]; ring

/-- For `a < b`, `0 < m`, and `0 < γ`, `boundaryGradedMesh a b m γ` is a strict interval
subdivision of `[a, b]`. -/
theorem isStrictIntervalSubdivision_boundaryGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    Order.IsStrictIntervalSubdivision (boundaryGradedMesh a b m γ) a b := by
  refine Order.isStrictIntervalSubdivision_iff.mpr
    ⟨?_, boundaryGradedMesh_zero a b hm hγ, boundaryGradedMesh_last a b hm hγ⟩
  intro i j hij
  rw [Fin.lt_def] at hij
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hj_le : j.val ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [boundaryGradedMesh_of_lt a b γ hi, boundaryGradedMesh_of_lt a b γ hj]
      have hdiv : (i.val : ℝ) / m < (j.val : ℝ) / m :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm_pos
      have hr := Real.rpow_lt_rpow (div_nonneg (Nat.cast_nonneg _) hm_pos.le) hdiv hγ
      linarith [mul_lt_mul_of_pos_left hr hba]
    · have hj_ge : m ≤ j.val := not_lt.mp hj
      have hi_lt : boundaryGradedMesh a b m γ i < (a + b) / 2 := by
        rw [boundaryGradedMesh_of_lt a b γ hi]
        have h1 : (i.val : ℝ) / m < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hi)
        have hr : ((i.val : ℝ) / m) ^ γ < 1 := by
          simpa [Real.one_rpow] using
            Real.rpow_lt_rpow (div_nonneg (Nat.cast_nonneg _) hm_pos.le) h1 hγ
        linarith [mul_lt_mul_of_pos_left hr hba]
      have hmid_le : (a + b) / 2 ≤ boundaryGradedMesh a b m γ j := by
        rw [boundaryGradedMesh_of_ge a b γ hj_ge]
        have hj_le' : (j.val : ℝ) / m ≤ 2 := (div_le_iff₀ hm_pos).mpr (by exact_mod_cast hj_le)
        have hj_ge' : (1 : ℝ) ≤ (j.val : ℝ) / m :=
          (one_le_div hm_pos).mpr (Nat.cast_le.mpr hj_ge)
        have hr : (2 - (j.val : ℝ) / m) ^ γ ≤ 1 := by
          have hr' := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 2 - (j.val : ℝ) / m)
            (by linarith : 2 - (j.val : ℝ) / m ≤ 1) hγ.le
          rwa [Real.one_rpow] at hr'
        linarith [mul_le_mul_of_nonneg_left hr hba.le]
      exact hi_lt.trans_le hmid_le
  · rw [boundaryGradedMesh_of_ge a b γ (not_lt.mp hi), boundaryGradedMesh_of_ge a b γ (by omega)]
    have hj_le' : (j.val : ℝ) / m ≤ 2 := (div_le_iff₀ hm_pos).mpr (by exact_mod_cast hj_le)
    have hdiv : (i.val : ℝ) / m < (j.val : ℝ) / m :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm_pos
    have hr := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ 2 - (j.val : ℝ) / m)
      (by linarith : 2 - (j.val : ℝ) / m < 2 - (i.val : ℝ) / m) hγ
    linarith [mul_lt_mul_of_pos_left hr hba]

/-- Boundary step `x₁ - x₀ = ((b - a) / 2) * (1 / m) ^ γ` of `boundaryGradedMesh` for `0 < m`
and `0 < γ`. -/
theorem boundaryGradedMesh_one_sub_zero (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    boundaryGradedMesh a b m γ ⟨1, by omega⟩ - boundaryGradedMesh a b m γ 0 =
      ((b - a) / 2) * (1 / (m : ℝ)) ^ γ := by
  rw [boundaryGradedMesh_zero a b hm hγ]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · rw [boundaryGradedMesh_midpoint a b Nat.one_pos γ]; norm_num [Real.one_rpow]; ring
  · rw [boundaryGradedMesh_of_lt a b γ hm2]; dsimp only; rw [Nat.cast_one]; ring

/-- At `γ = 1` and `0 < m`, `boundaryGradedMesh` reduces to the uniform mesh
`a + j * ((b - a) / (2 * m))`. -/
theorem boundaryGradedMesh_eq_uniform_of_one (a b : ℝ) {m : ℕ} (hm : 0 < m)
    (j : Fin (2 * m + 1)) :
    boundaryGradedMesh a b m 1 j = a + (j.val : ℝ) * ((b - a) / (2 * m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hj : j.val < m
  · rw [boundaryGradedMesh_of_lt a b 1 hj, Real.rpow_one]; field_simp [hm_ne]
  · rw [boundaryGradedMesh_of_ge a b 1 (not_lt.mp hj), Real.rpow_one]; field_simp [hm_ne]; ring

/-- Bridge to canonical `FreeKnotSpline.uniformKnots`: at `γ = 1` and `0 < m`,
`boundaryGradedMesh` agrees pointwise with `FreeKnotSpline.uniformKnots a b (2 * m - 1)`. -/
theorem boundaryGradedMesh_eq_uniformKnots_of_one (a b : ℝ) {m : ℕ} (hm : 0 < m)
    (j : Fin (2 * m + 1)) :
    boundaryGradedMesh a b m 1 j =
      FreeKnotSpline.uniformKnots a b (2 * m - 1) (j.cast (by omega)) := by
  rw [boundaryGradedMesh_eq_uniform_of_one a b hm j, FreeKnotSpline.uniformKnots_apply]
  have hm1 : ((2 * m - 1 : ℕ) : ℝ) + 1 = (2 * m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  simp only [Fin.val_cast, hm1]; ring

/-! ### 2. Midpoint-graded mesh -/

/-- Symmetric midpoint-graded mesh on `[a, b]` with `2 * m` subintervals and exponent `γ`,
clustering nodes near the midpoint `(a + b) / 2`. -/
def midpointGradedMesh (a b : ℝ) (m : ℕ) (γ : ℝ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.val < m then (b + a) / 2 - ((b - a) / 2) * (1 - (j.val : ℝ) / m) ^ γ
  else (b + a) / 2 + ((b - a) / 2) * ((j.val : ℝ) / m - 1) ^ γ

/-- Definitional expansion of `midpointGradedMesh`. -/
theorem midpointGradedMesh_def (a b : ℝ) (m : ℕ) (γ : ℝ) :
    midpointGradedMesh a b m γ = fun j ↦
      if j.val < m then (b + a) / 2 - ((b - a) / 2) * (1 - (j.val : ℝ) / m) ^ γ
      else (b + a) / 2 + ((b - a) / 2) * ((j.val : ℝ) / m - 1) ^ γ := rfl

/-- Evaluation formula for `midpointGradedMesh`. -/
@[simp, grind =]
theorem midpointGradedMesh_apply (a b : ℝ) (m : ℕ) (γ : ℝ) (j : Fin (2 * m + 1)) :
    midpointGradedMesh a b m γ j =
      if j.val < m then (b + a) / 2 - ((b - a) / 2) * (1 - (j.val : ℝ) / m) ^ γ
      else (b + a) / 2 + ((b - a) / 2) * ((j.val : ℝ) / m - 1) ^ γ := rfl

/-- Left-half formula for `midpointGradedMesh` when `j.val < m`. -/
theorem midpointGradedMesh_of_lt (a b : ℝ) {m : ℕ} (γ : ℝ) {j : Fin (2 * m + 1)} (hj : j.val < m) :
    midpointGradedMesh a b m γ j = (b + a) / 2 - ((b - a) / 2) * (1 - (j.val : ℝ) / m) ^ γ := by
  rw [midpointGradedMesh_apply, ite_eq_left hj]

/-- Right-half formula for `midpointGradedMesh` when `m ≤ j.val`. -/
theorem midpointGradedMesh_of_ge (a b : ℝ) {m : ℕ} (γ : ℝ) {j : Fin (2 * m + 1)} (hj : m ≤ j.val) :
    midpointGradedMesh a b m γ j = (b + a) / 2 + ((b - a) / 2) * ((j.val : ℝ) / m - 1) ^ γ := by
  rw [midpointGradedMesh_apply, ite_eq_right (not_lt.mpr hj)]

/-- Left endpoint value `midpointGradedMesh a b m γ 0 = a` for `0 < m`. -/
theorem midpointGradedMesh_zero (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ) :
    midpointGradedMesh a b m γ 0 = a := by
  rw [midpointGradedMesh_of_lt a b γ (by simpa using hm)]; norm_num [Real.one_rpow]; ring

/-- Right endpoint value `midpointGradedMesh a b m γ (Fin.last (2 * m)) = b` for `0 < m`. -/
theorem midpointGradedMesh_last (a b : ℝ) {m : ℕ} (hm : 0 < m) (γ : ℝ) :
    midpointGradedMesh a b m γ (Fin.last (2 * m)) = b := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [midpointGradedMesh_of_ge a b γ (by simp only [Fin.val_last]; omega)]
  have hdiv : ((Fin.last (2 * m)).val : ℝ) / (m : ℝ) = 2 := by
    rw [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hm_ne]
  rw [hdiv]; norm_num [Real.one_rpow]; ring

/-- Midpoint value `midpointGradedMesh a b m γ ⟨m, _⟩ = (a + b) / 2` for `0 < m` and `0 < γ`. -/
theorem midpointGradedMesh_midpoint (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    midpointGradedMesh a b m γ ⟨m, by omega⟩ = (a + b) / 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [midpointGradedMesh_of_ge a b γ le_rfl]
  dsimp only; rw [div_self hm_ne, sub_self, Real.zero_rpow hγ.ne', mul_zero, add_zero]; ring

/-- Reflection symmetry of `midpointGradedMesh` across `(a + b) / 2` for `0 < m` and `0 < γ`. -/
theorem midpointGradedMesh_rev (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ)
    (j : Fin (2 * m + 1)) :
    midpointGradedMesh a b m γ (Fin.rev j) = a + b - midpointGradedMesh a b m γ j := by
  have hj_le : j.val ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  rcases lt_trichotomy j.val m with hj_lt | hj_eq | hj_gt
  · have hge : m ≤ (Fin.rev j).val := by rw [fin_rev_val]; omega
    rw [midpointGradedMesh_of_ge a b γ hge,
      midpointGradedMesh_of_lt a b γ hj_lt, rev_div_eq_two_sub hm j,
      show 2 - (j.val : ℝ) / m - 1 = 1 - (j.val : ℝ) / m by ring]; ring
  · have hrev : Fin.rev j = ⟨m, by omega⟩ := Fin.ext (by rw [fin_rev_val]; dsimp; omega)
    have hmid : j = ⟨m, by omega⟩ := Fin.ext hj_eq
    rw [congrArg (midpointGradedMesh a b m γ) hrev, congrArg (midpointGradedMesh a b m γ) hmid,
      midpointGradedMesh_midpoint a b hm hγ]; ring
  · have hlt : (Fin.rev j).val < m := by rw [fin_rev_val]; omega
    rw [midpointGradedMesh_of_lt a b γ hlt,
      midpointGradedMesh_of_ge a b γ hj_gt.le, rev_div_eq_two_sub hm j,
      show 1 - (2 - (j.val : ℝ) / m) = (j.val : ℝ) / m - 1 by ring]; ring

/-- For `a < b`, `0 < m`, and `0 < γ`, `midpointGradedMesh a b m γ` is a strict interval
subdivision of `[a, b]`. -/
theorem isStrictIntervalSubdivision_midpointGradedMesh {a b : ℝ} (hab : a < b) {m : ℕ}
    (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    Order.IsStrictIntervalSubdivision (midpointGradedMesh a b m γ) a b := by
  refine Order.isStrictIntervalSubdivision_iff.mpr
    ⟨?_, midpointGradedMesh_zero a b hm γ, midpointGradedMesh_last a b hm γ⟩
  intro i j hij
  rw [Fin.lt_def] at hij
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [midpointGradedMesh_of_lt a b γ hi, midpointGradedMesh_of_lt a b γ hj]
      have hj1 : (j.val : ℝ) / m < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hj)
      have hdiv : (i.val : ℝ) / m < (j.val : ℝ) / m :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm_pos
      have hr := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ 1 - (j.val : ℝ) / m)
        (by linarith : 1 - (j.val : ℝ) / m < 1 - (i.val : ℝ) / m) hγ
      linarith [mul_lt_mul_of_pos_left hr hba]
    · have hj_ge : m ≤ j.val := not_lt.mp hj
      rw [midpointGradedMesh_of_lt a b γ hi, midpointGradedMesh_of_ge a b γ hj_ge]
      have hi1 : (i.val : ℝ) / m < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hi)
      have h1 := Real.rpow_pos_of_pos (by linarith : 0 < 1 - (i.val : ℝ) / m) γ
      have hj1 : (1 : ℝ) ≤ (j.val : ℝ) / m := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hj_ge)
      have h2 := Real.rpow_nonneg (by linarith : 0 ≤ (j.val : ℝ) / m - 1) γ
      linarith [mul_pos hba h1, mul_nonneg hba.le h2]
  · have hi_ge : m ≤ i.val := not_lt.mp hi
    rw [midpointGradedMesh_of_ge a b γ hi_ge, midpointGradedMesh_of_ge a b γ (by omega)]
    have hi1 : (1 : ℝ) ≤ (i.val : ℝ) / m := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hi_ge)
    have hdiv : (i.val : ℝ) / m < (j.val : ℝ) / m :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hm_pos
    have hr := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ (i.val : ℝ) / m - 1)
      (by linarith : (i.val : ℝ) / m - 1 < (j.val : ℝ) / m - 1) hγ
    linarith [mul_lt_mul_of_pos_left hr hba]

/-- Interior step `x_{m+1} - x_m = ((b - a) / 2) * (1 / m) ^ γ` adjacent to the midpoint of
`midpointGradedMesh` for `0 < m` and `0 < γ`. -/
theorem midpointGradedMesh_succ_sub_midpoint (a b : ℝ) {m : ℕ} (hm : 0 < m) {γ : ℝ} (hγ : 0 < γ) :
    midpointGradedMesh a b m γ ⟨m + 1, by omega⟩ - midpointGradedMesh a b m γ ⟨m, by omega⟩ =
      ((b - a) / 2) * (1 / (m : ℝ)) ^ γ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [midpointGradedMesh_midpoint a b hm hγ, midpointGradedMesh_of_ge a b γ (Nat.le_succ m)]
  dsimp only
  rw [show ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) by
    rw [Nat.cast_add, Nat.cast_one]; field_simp [hm_ne]; ring]
  ring

/-! ### 3. Geometric mesh -/

/-- Symmetric geometric mesh on `[a, b]` with `2 * m` subintervals and subdivision ratio `q`,
clustering nodes geometrically toward endpoints `a` and `b`. -/
def geometricMesh (a b : ℝ) (m : ℕ) (q : ℝ) (j : Fin (2 * m + 1)) : ℝ :=
  if j.val = 0 then a
  else if j.val < m then a + q ^ (m - j.val) * ((b - a) / 2)
  else if j.val < 2 * m then b - q ^ (j.val - m) * ((b - a) / 2)
  else b

/-- Definitional expansion of `geometricMesh`. -/
theorem geometricMesh_def (a b : ℝ) (m : ℕ) (q : ℝ) :
    geometricMesh a b m q = fun j ↦
      if j.val = 0 then a
      else if j.val < m then a + q ^ (m - j.val) * ((b - a) / 2)
      else if j.val < 2 * m then b - q ^ (j.val - m) * ((b - a) / 2)
      else b := rfl

/-- Evaluation formula for `geometricMesh`. -/
@[simp, grind =]
theorem geometricMesh_apply (a b : ℝ) (m : ℕ) (q : ℝ) (j : Fin (2 * m + 1)) :
    geometricMesh a b m q j =
      if j.val = 0 then a
      else if j.val < m then a + q ^ (m - j.val) * ((b - a) / 2)
      else if j.val < 2 * m then b - q ^ (j.val - m) * ((b - a) / 2)
      else b := rfl

/-- Left endpoint value `geometricMesh a b m q 0 = a`. -/
theorem geometricMesh_zero (a b : ℝ) (m : ℕ) (q : ℝ) : geometricMesh a b m q 0 = a := rfl

/-- Right endpoint value `geometricMesh a b m q (Fin.last (2 * m)) = b` for `0 < m`. -/
theorem geometricMesh_last (a b : ℝ) {m : ℕ} (hm : 0 < m) (q : ℝ) :
    geometricMesh a b m q (Fin.last (2 * m)) = b := by
  rw [geometricMesh_apply, Fin.val_last, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Left-interior branch formula `a + q ^ (m - j) * ((b - a) / 2)` for `1 ≤ j < m`. -/
theorem geometricMesh_of_one_le_of_lt (a b : ℝ) {m : ℕ} (q : ℝ) {j : Fin (2 * m + 1)}
    (hj₁ : 1 ≤ j.val) (hj₂ : j.val < m) :
    geometricMesh a b m q j = a + q ^ (m - j.val) * ((b - a) / 2) := by
  rw [geometricMesh_apply, ite_eq_right (by omega), ite_eq_left hj₂]

/-- Right-interior branch formula `b - q ^ (j - m) * ((b - a) / 2)` for `m ≤ j < 2 * m`. -/
theorem geometricMesh_of_le_of_lt (a b : ℝ) {m : ℕ} (q : ℝ) {j : Fin (2 * m + 1)}
    (hj₁ : m ≤ j.val) (hj₂ : j.val < 2 * m) :
    geometricMesh a b m q j = b - q ^ (j.val - m) * ((b - a) / 2) := by
  rw [geometricMesh_apply, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj₂]

/-- Midpoint value `geometricMesh a b m q ⟨m, _⟩ = (a + b) / 2` for `0 < m`. -/
theorem geometricMesh_midpoint (a b : ℝ) {m : ℕ} (hm : 0 < m) (q : ℝ) :
    geometricMesh a b m q ⟨m, by omega⟩ = (a + b) / 2 := by
  rw [geometricMesh_of_le_of_lt a b q le_rfl (by dsimp; omega)]
  dsimp; rw [Nat.sub_self, pow_zero]; ring

/-- Reflection symmetry of `geometricMesh` across `(a + b) / 2` for `0 < m`. -/
theorem geometricMesh_rev (a b : ℝ) {m : ℕ} (hm : 0 < m) (q : ℝ) (j : Fin (2 * m + 1)) :
    geometricMesh a b m q (Fin.rev j) = a + b - geometricMesh a b m q j := by
  have hj_le : j.val ≤ 2 * m := Nat.le_of_lt_succ j.isLt
  by_cases hj0 : j.val = 0
  · rw [show j = 0 from Fin.ext hj0, Fin.rev_zero, geometricMesh_last a b hm q,
      geometricMesh_zero]; ring
  · by_cases hj_last : j.val = 2 * m
    · rw [show j = Fin.last (2 * m) from Fin.ext hj_last, Fin.rev_last, geometricMesh_zero,
        geometricMesh_last a b hm q]; ring
    · rcases lt_trichotomy j.val m with hjm | hmid | hj_gt
      · rw [geometricMesh_of_le_of_lt a b q (by rw [fin_rev_val]; omega)
            (by rw [fin_rev_val]; omega), geometricMesh_of_one_le_of_lt a b q (by omega) hjm,
          show (Fin.rev j).val - m = m - j.val by rw [fin_rev_val]; omega]; ring
      · have hrev : Fin.rev j = ⟨m, by omega⟩ := Fin.ext (by rw [fin_rev_val]; dsimp; omega)
        have hjm : j = ⟨m, by omega⟩ := Fin.ext hmid
        rw [congrArg (geometricMesh a b m q) hrev, congrArg (geometricMesh a b m q) hjm,
          geometricMesh_midpoint a b hm q]; ring
      · rw [geometricMesh_of_one_le_of_lt a b q (by rw [fin_rev_val]; omega)
            (by rw [fin_rev_val]; omega),
          geometricMesh_of_le_of_lt a b q hj_gt.le (by omega),
          show m - (Fin.rev j).val = j.val - m by rw [fin_rev_val]; omega]; ring

/-- For `a < b`, `0 < m`, and `0 < q < 1`, `geometricMesh a b m q` is a strict interval
subdivision of `[a, b]`. -/
theorem isStrictIntervalSubdivision_geometricMesh {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 0 < m)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Order.IsStrictIntervalSubdivision (geometricMesh a b m q) a b := by
  refine Order.isStrictIntervalSubdivision_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
      geometricMesh_zero a b m q, geometricMesh_last a b hm q⟩
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hi_lt : i.val < 2 * m := i.isLt
  by_cases hi0 : i.val = 0
  · rw [show i.castSucc = 0 from Fin.ext (by simp [hi0]), geometricMesh_zero]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
    · rw [show i.succ = ⟨1, by omega⟩ from Fin.ext (by simp [hi0]),
        geometricMesh_midpoint a b Nat.one_pos q]; linarith
    · rw [geometricMesh_of_one_le_of_lt a b q (by simp [hi0])
          (by simp only [Fin.val_succ, hi0]; omega)]
      linarith [mul_pos (pow_pos hq₀ (m - i.succ.val)) hba]
  · have hi₁ : 1 ≤ i.val := by omega
    by_cases his_lt_m : i.val + 1 < m
    · rw [geometricMesh_of_one_le_of_lt a b q (by simpa using hi₁)
          (by simp only [Fin.val_castSucc]; omega),
        geometricMesh_of_one_le_of_lt a b q (by simp only [Fin.val_succ]; omega)
          (by simpa using his_lt_m)]
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hpow := pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ (by omega : m - (i.val + 1) < m - i.val)
      linarith [mul_lt_mul_of_pos_right hpow hba]
    · by_cases his_eq_m : i.val + 1 = m
      · rw [show i.succ = ⟨m, by omega⟩ from Fin.ext (by simp [his_eq_m]),
          geometricMesh_midpoint a b hm q,
          geometricMesh_of_one_le_of_lt a b q (by simpa using hi₁)
            (by simp only [Fin.val_castSucc]; omega)]
        simp only [Fin.val_castSucc]
        rw [show m - i.val = 1 by omega, pow_one]; linarith [mul_lt_mul_of_pos_right hq₁ hba]
      · have hi_ge_m : m ≤ i.val := by omega
        by_cases his_lt_2m : i.val + 1 < 2 * m
        · rw [geometricMesh_of_le_of_lt a b q (by simpa using hi_ge_m)
              (by simp only [Fin.val_castSucc]; omega),
            geometricMesh_of_le_of_lt a b q (by simp only [Fin.val_succ]; omega)
              (by simpa using his_lt_2m)]
          simp only [Fin.val_castSucc, Fin.val_succ]
          have hpow := pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ (by omega : i.val - m < i.val + 1 - m)
          linarith [mul_lt_mul_of_pos_right hpow hba]
        · rw [show i.succ = Fin.last (2 * m) from
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega),
            geometricMesh_last a b hm q,
            geometricMesh_of_le_of_lt a b q (by simpa using hi_ge_m) (by simp [hi_lt])]
          linarith [mul_pos (pow_pos hq₀ (i.castSucc.val - m)) hba]

/-- Boundary step `x₁ - x₀ = ((b - a) / 2) * q ^ (m - 1)` of `geometricMesh` for `2 ≤ m`. -/
theorem geometricMesh_one_sub_zero (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    geometricMesh a b m q ⟨1, by omega⟩ - geometricMesh a b m q 0 =
      ((b - a) / 2) * q ^ (m - 1) := by
  rw [geometricMesh_zero, geometricMesh_of_one_le_of_lt a b q le_rfl hm]; dsimp; ring

/-- Interior step `x_m - x_{m-1} = ((b - a) / 2) * (1 - q)` immediately left of the midpoint of
`geometricMesh` for `2 ≤ m`. -/
theorem geometricMesh_midpoint_sub_pred (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    geometricMesh a b m q ⟨m, by omega⟩ - geometricMesh a b m q ⟨m - 1, by omega⟩ =
      ((b - a) / 2) * (1 - q) := by
  rw [geometricMesh_midpoint a b (by omega) q,
    geometricMesh_of_one_le_of_lt a b q (by dsimp; omega) (by dsimp; omega)]
  dsimp; rw [show m - (m - 1) = 1 by omega, pow_one]; ring

/-- Interior step `x_{m+1} - x_m = ((b - a) / 2) * (1 - q)` immediately right of the midpoint of
`geometricMesh` for `2 ≤ m`. -/
theorem geometricMesh_succ_sub_midpoint (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (q : ℝ) :
    geometricMesh a b m q ⟨m + 1, by omega⟩ - geometricMesh a b m q ⟨m, by omega⟩ =
      ((b - a) / 2) * (1 - q) := by
  rw [geometricMesh_midpoint a b (by omega) q,
    geometricMesh_of_le_of_lt a b q (Nat.le_succ m) (by dsimp; omega)]
  dsimp; rw [show m + 1 - m = 1 by omega, pow_one]; ring

/-! ### 4. Shishkin piecewise-uniform mesh (Section 3.1(iii)) -/

/-- Fine boundary-layer step `h = (η / M) * (b - a)` of a Shishkin mesh on `[a, b]`. -/
def shishkinFineStep (a b : ℝ) (M : ℕ) (η : ℝ) : ℝ := (η / M) * (b - a)

/-- Definitional expansion of `shishkinFineStep`. -/
theorem shishkinFineStep_def (a b : ℝ) (M : ℕ) (η : ℝ) :
    shishkinFineStep a b M η = (η / M) * (b - a) := rfl

/-- Positivity of `shishkinFineStep` for `a < b`, `0 < M`, and `0 < η`. -/
theorem shishkinFineStep_pos {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    0 < shishkinFineStep a b M η :=
  mul_pos (div_pos hη (Nat.cast_pos.mpr hM)) (sub_pos.mpr hab)

/-- Coarse interior step `H = ((1 - 2 * η) / N) * (b - a)` of a Shishkin mesh on `[a, b]`. -/
def shishkinCoarseStep (a b : ℝ) (N : ℕ) (η : ℝ) : ℝ := ((1 - 2 * η) / N) * (b - a)

/-- Definitional expansion of `shishkinCoarseStep`. -/
theorem shishkinCoarseStep_def (a b : ℝ) (N : ℕ) (η : ℝ) :
    shishkinCoarseStep a b N η = ((1 - 2 * η) / N) * (b - a) := rfl

/-- Positivity of `shishkinCoarseStep` for `a < b`, `0 < N`, and `η < 1 / 2`. -/
theorem shishkinCoarseStep_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) {η : ℝ}
    (hη : η < 1 / 2) : 0 < shishkinCoarseStep a b N η :=
  mul_pos (div_pos (by linarith) (Nat.cast_pos.mpr hN)) (sub_pos.mpr hab)

/-- Piecewise-uniform Shishkin mesh on `[a, b]` with `2 * M + N` elements and transition parameter
`η`, placing `M` fine elements on each boundary layer and `N` coarse elements in the interior. -/
def shishkinMesh (a b : ℝ) (M N : ℕ) (η : ℝ) (j : Fin (2 * M + N + 1)) : ℝ :=
  if j.val ≤ M then a + (j.val : ℝ) * shishkinFineStep a b M η
  else if j.val ≤ M + N then a + η * (b - a) + ((j.val - M : ℕ) : ℝ) * shishkinCoarseStep a b N η
  else b - η * (b - a) + ((j.val - (M + N) : ℕ) : ℝ) * shishkinFineStep a b M η

/-- Definitional expansion of `shishkinMesh`. -/
theorem shishkinMesh_def (a b : ℝ) (M N : ℕ) (η : ℝ) :
    shishkinMesh a b M N η = fun j ↦
      if j.val ≤ M then a + (j.val : ℝ) * shishkinFineStep a b M η
      else if j.val ≤ M + N then
        a + η * (b - a) + ((j.val - M : ℕ) : ℝ) * shishkinCoarseStep a b N η
      else b - η * (b - a) + ((j.val - (M + N) : ℕ) : ℝ) * shishkinFineStep a b M η := rfl

/-- Evaluation formula for `shishkinMesh`. -/
@[simp, grind =]
theorem shishkinMesh_apply (a b : ℝ) (M N : ℕ) (η : ℝ) (j : Fin (2 * M + N + 1)) :
    shishkinMesh a b M N η j =
      if j.val ≤ M then a + (j.val : ℝ) * shishkinFineStep a b M η
      else if j.val ≤ M + N then
        a + η * (b - a) + ((j.val - M : ℕ) : ℝ) * shishkinCoarseStep a b N η
      else b - η * (b - a) + ((j.val - (M + N) : ℕ) : ℝ) * shishkinFineStep a b M η := rfl

/-- Left fine-zone branch formula for `shishkinMesh` when `j.val ≤ M`. -/
theorem shishkinMesh_of_le (a b : ℝ) {M : ℕ} (N : ℕ) (η : ℝ) {j : Fin (2 * M + N + 1)}
    (hj : j.val ≤ M) : shishkinMesh a b M N η j = a + (j.val : ℝ) * shishkinFineStep a b M η :=
  ite_eq_left hj

/-- Interior coarse-zone branch formula for `shishkinMesh` when `M < j.val ≤ M + N`. -/
theorem shishkinMesh_of_gt_of_le (a b : ℝ) {M N : ℕ} (η : ℝ) {j : Fin (2 * M + N + 1)}
    (hj₁ : M < j.val) (hj₂ : j.val ≤ M + N) :
    shishkinMesh a b M N η j =
      a + η * (b - a) + ((j.val - M : ℕ) : ℝ) * shishkinCoarseStep a b N η := by
  rw [shishkinMesh_apply, ite_eq_right (not_le.mpr hj₁), ite_eq_left hj₂]

/-- Right fine-zone branch formula for `shishkinMesh` when `M + N < j.val`. -/
theorem shishkinMesh_of_gt (a b : ℝ) {M N : ℕ} (η : ℝ) {j : Fin (2 * M + N + 1)}
    (hj : M + N < j.val) :
    shishkinMesh a b M N η j =
      b - η * (b - a) + ((j.val - (M + N) : ℕ) : ℝ) * shishkinFineStep a b M η := by
  rw [shishkinMesh_apply, ite_eq_right (by omega), ite_eq_right (not_le.mpr hj)]

/-- Left endpoint value `shishkinMesh a b M N η 0 = a`. -/
theorem shishkinMesh_zero (a b : ℝ) (M N : ℕ) (η : ℝ) : shishkinMesh a b M N η 0 = a := by
  simp [shishkinMesh_apply]

/-- Left transition node `shishkinMesh a b M N η ⟨M, _⟩ = a + η * (b - a)` for `0 < M`. -/
theorem shishkinMesh_leftTransition (a b : ℝ) {M : ℕ} (hM : 0 < M) (N : ℕ) (η : ℝ) :
    shishkinMesh a b M N η ⟨M, by omega⟩ = a + η * (b - a) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [shishkinMesh_of_le a b N η le_rfl, shishkinFineStep_def]; dsimp; field_simp [hM_ne]

/-- Right transition node `shishkinMesh a b M N η ⟨M + N, _⟩ = b - η * (b - a)` for `0 < N`. -/
theorem shishkinMesh_rightTransition (a b : ℝ) (M : ℕ) {N : ℕ} (hN : 0 < N) (η : ℝ) :
    shishkinMesh a b M N η ⟨M + N, by omega⟩ = b - η * (b - a) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [shishkinMesh_of_gt_of_le a b η (by dsimp; omega) le_rfl, shishkinCoarseStep_def]
  dsimp; rw [Nat.add_sub_cancel_left]; field_simp [hN_ne]; ring

/-- Right endpoint value `shishkinMesh a b M N η (Fin.last (2 * M + N)) = b` for `0 < M`. -/
theorem shishkinMesh_last (a b : ℝ) {M : ℕ} (hM : 0 < M) (N : ℕ) (η : ℝ) :
    shishkinMesh a b M N η (Fin.last (2 * M + N)) = b := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [shishkinMesh_of_gt a b η (by simp only [Fin.val_last]; omega), shishkinFineStep_def,
    Fin.val_last, show 2 * M + N - (M + N) = M by omega]
  field_simp [hM_ne]; ring

/-- Reflection symmetry of `shishkinMesh` across `(a + b) / 2` for `0 < M` and `0 < N`. -/
theorem shishkinMesh_rev (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ)
    (j : Fin (2 * M + N + 1)) :
    shishkinMesh a b M N η (Fin.rev j) = a + b - shishkinMesh a b M N η j := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hj_le : j.val ≤ 2 * M + N := Nat.le_of_lt_succ j.isLt
  by_cases hjM : j.val < M
  · rw [shishkinMesh_of_gt a b η (by rw [fin_rev_val]; omega),
      shishkinMesh_of_le a b N η hjM.le, fin_rev_val, shishkinFineStep_def,
      show 2 * M + N - j.val - (M + N) = M - j.val by omega, Nat.cast_sub hjM.le]
    field_simp [hM_ne]; ring
  · by_cases hj_eq_M : j.val = M
    · have hrev : Fin.rev j = ⟨M + N, by omega⟩ := Fin.ext (by rw [fin_rev_val]; dsimp; omega)
      have hj_fin : j = ⟨M, by omega⟩ := Fin.ext hj_eq_M
      rw [congrArg (shishkinMesh a b M N η) hrev, congrArg (shishkinMesh a b M N η) hj_fin,
        shishkinMesh_rightTransition a b M hN η, shishkinMesh_leftTransition a b hM N η]; ring
    · by_cases hj_lt_MN : j.val < M + N
      · rw [shishkinMesh_of_gt_of_le a b η (by rw [fin_rev_val]; omega)
            (by rw [fin_rev_val]; omega),
          shishkinMesh_of_gt_of_le a b η (by omega) hj_lt_MN.le, fin_rev_val,
          shishkinCoarseStep_def, show 2 * M + N - j.val - M = N - (j.val - M) by omega,
          Nat.cast_sub (by omega : j.val - M ≤ N)]
        field_simp [hN_ne]; ring
      · by_cases hj_eq_MN : j.val = M + N
        · have hrev : Fin.rev j = ⟨M, by omega⟩ := Fin.ext (by rw [fin_rev_val]; dsimp; omega)
          have hj_fin : j = ⟨M + N, by omega⟩ := Fin.ext hj_eq_MN
          rw [congrArg (shishkinMesh a b M N η) hrev, congrArg (shishkinMesh a b M N η) hj_fin,
            shishkinMesh_leftTransition a b hM N η, shishkinMesh_rightTransition a b M hN η]; ring
        · rw [shishkinMesh_of_le a b N η (by rw [fin_rev_val]; omega),
            shishkinMesh_of_gt a b η (by omega), fin_rev_val, shishkinFineStep_def,
            show 2 * M + N - j.val = M - (j.val - (M + N)) by omega,
            Nat.cast_sub (by omega : j.val - (M + N) ≤ M)]
          field_simp [hM_ne]; ring

/-- Exact zone-wise consecutive element step formula for `shishkinMesh` when `0 < M` and
`0 < N`. -/
theorem shishkinMesh_succ_sub_castSucc (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (η : ℝ)
    (i : Fin (2 * M + N)) :
    shishkinMesh a b M N η i.succ - shishkinMesh a b M N η i.castSucc =
      if i.val < M ∨ M + N ≤ i.val then shishkinFineStep a b M η
      else shishkinCoarseStep a b N η := by
  have hi_lt : i.val < 2 * M + N := i.isLt
  by_cases hiM : i.val < M
  · rw [ite_eq_left (Or.inl hiM), shishkinMesh_of_le a b N η (by simp only [Fin.val_succ]; omega),
      shishkinMesh_of_le a b N η (by simp only [Fin.val_castSucc]; omega)]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  · by_cases hi_eq_M : i.val = M
    · rw [ite_eq_right (by omega),
        show i.castSucc = ⟨M, by omega⟩ from Fin.ext (by simp [hi_eq_M]),
        shishkinMesh_leftTransition a b hM N η,
        shishkinMesh_of_gt_of_le a b η (by simp only [Fin.val_succ]; omega)
          (by simp only [Fin.val_succ]; omega)]
      simp only [Fin.val_succ, show i.val + 1 - M = 1 by omega, Nat.cast_one]; ring
    · by_cases hi_lt_MN : i.val < M + N
      · rw [ite_eq_right (by omega),
          shishkinMesh_of_gt_of_le a b η (by simp only [Fin.val_succ]; omega)
            (by simp only [Fin.val_succ]; omega),
          shishkinMesh_of_gt_of_le a b η (by simp only [Fin.val_castSucc]; omega)
            (by simp only [Fin.val_castSucc]; omega)]
        simp only [Fin.val_succ, Fin.val_castSucc, show i.val + 1 - M = (i.val - M) + 1 by omega,
          Nat.cast_add, Nat.cast_one]; ring
      · by_cases hi_eq_MN : i.val = M + N
        · rw [ite_eq_left (Or.inr (by omega)),
            show i.castSucc = ⟨M + N, by omega⟩ from Fin.ext (by simp [hi_eq_MN]),
            shishkinMesh_rightTransition a b M hN η,
            shishkinMesh_of_gt a b η (by simp only [Fin.val_succ]; omega)]
          simp only [Fin.val_succ, show i.val + 1 - (M + N) = 1 by omega, Nat.cast_one]; ring
        · rw [ite_eq_left (Or.inr (by omega)),
            shishkinMesh_of_gt a b η (by simp only [Fin.val_succ]; omega),
            shishkinMesh_of_gt a b η (by simp only [Fin.val_castSucc]; omega)]
          simp only [Fin.val_succ, Fin.val_castSucc,
            show i.val + 1 - (M + N) = (i.val - (M + N)) + 1 by omega, Nat.cast_add, Nat.cast_one]
          ring

/-- Every element step of `shishkinMesh` equals `shishkinFineStep` or `shishkinCoarseStep`. -/
theorem shishkinMesh_succ_sub_castSucc_eq_or (a b : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (η : ℝ) (i : Fin (2 * M + N)) :
    shishkinMesh a b M N η i.succ - shishkinMesh a b M N η i.castSucc = shishkinFineStep a b M η ∨
      shishkinMesh a b M N η i.succ - shishkinMesh a b M N η i.castSucc =
        shishkinCoarseStep a b N η := by
  rw [shishkinMesh_succ_sub_castSucc a b hM hN η i]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- For `a < b`, `0 < M`, `0 < N`, and `0 < η < 1 / 2`, `shishkinMesh a b M N η` is a strict
interval subdivision of `[a, b]`. -/
theorem isStrictIntervalSubdivision_shishkinMesh {a b : ℝ} (hab : a < b) {M N : ℕ} (hM : 0 < M)
    (hN : 0 < N) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 2) :
    Order.IsStrictIntervalSubdivision (shishkinMesh a b M N η) a b := by
  refine Order.isStrictIntervalSubdivision_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
      shishkinMesh_zero a b M N η, shishkinMesh_last a b hM N η⟩
  rcases shishkinMesh_succ_sub_castSucc_eq_or a b hM hN η i with h | h
  · linarith [shishkinFineStep_pos hab hM hη₀]
  · linarith [shishkinCoarseStep_pos hab hN hη₁]

/-- Exact coarse-to-fine step ratio `H / h = M * (1 - 2 * η) / (N * η)` of a Shishkin mesh. -/
theorem shishkinCoarseStep_div_shishkinFineStep {a b : ℝ} (hab : a < b) {M N : ℕ} (hM : 0 < M)
    (hN : 0 < N) {η : ℝ} (hη : 0 < η) :
    shishkinCoarseStep a b N η / shishkinFineStep a b M η =
      (M : ℝ) * (1 - 2 * η) / ((N : ℝ) * η) := by
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [shishkinCoarseStep_def, shishkinFineStep_def]
  field_simp [hba_ne, hM_ne, hN_ne, hη.ne']

end Papers.arxiv_2407_08988
