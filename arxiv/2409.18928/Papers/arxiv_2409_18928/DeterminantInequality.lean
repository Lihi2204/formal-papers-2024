module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Averkov, Ivan Soprunov, "An
   Algebraic-Combinatorial Proof of a Bézout-Type Inequality for Mixed Volumes of
   Three-Dimensional Zonoids", arXiv:2409.18928, https://arxiv.org/abs/2409.18928v1, DOI:
   https://doi.org/10.1007/s00454-025-00745-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18928.PolyhedralBiconvex
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Determinant Inequalities and Absolute Grassmann–Plücker Cones

This module formalizes the determinant-minor Bézout inequality in `ℝ^3`, its reduction via
polyhedral bi-convexity on the weighted braid arrangement to a four-variable square identity, and
its algebraic-geometric interpretation on the image of the real Grassmannian Plücker cone under
coordinatewise absolute values:
1. **Four-part square identity and equality criterion**: `bezout_four_part_sub_eq_sq`,
   `bezout_four_part_le`, and `bezout_four_part_eq_iff` (`s₁s₄ = s₂s₃`).
2. **Three-dimensional determinant minor inequality**: `det3Cols`, `det2Cols`, `sumAbsDet3`,
   `sumAbsDet3_mul_eq_of_twoSlope`, `sumAbsDet3_mul_sum_abs_le`, and `sum_abs_det3_coords_mul_le`.
3. **Real Grassmannian Plücker cone and `Abs(Gr(3, m + 2))`**: `grassmannPluckerCone`,
   `absPluckerMap`, `absGrassmannPlucker`, Plücker index embeddings,
   `absGrassmannPlucker_bezout_ineq`, `forall_absGrassmannPlucker_bezout_iff`,
   `absGrassmannPlucker_four_imp_all`, `absGrassmannPlucker_six_bezout_ineq`, and
   `exists_absGrassmannPlucker_six_bezout_eq_pos`.

## Main declarations

* `Papers.arxiv_2409_18928.bezout_four_part_sub_eq_sq`,
  `Papers.arxiv_2409_18928.bezout_four_part_le`,
  `Papers.arxiv_2409_18928.bezout_four_part_eq_iff`
* `Papers.arxiv_2409_18928.det3Cols`, `Papers.arxiv_2409_18928.det2Cols`,
  `Papers.arxiv_2409_18928.sumAbsDet3`, `Papers.arxiv_2409_18928.vec3OfRows`,
  `Papers.arxiv_2409_18928.sumAbsDet3_mul_eq_of_twoSlope`,
  `Papers.arxiv_2409_18928.sumAbsDet3_mul_sum_abs_le`,
  `Papers.arxiv_2409_18928.sum_abs_det3_coords_mul_le`
* `Papers.arxiv_2409_18928.grassmannPluckerCone`,
  `Papers.arxiv_2409_18928.absPluckerMap`,
  `Papers.arxiv_2409_18928.absGrassmannPlucker`,
  `Papers.arxiv_2409_18928.pluckerIdx3`, `Papers.arxiv_2409_18928.pluckerIdx36`,
  `Papers.arxiv_2409_18928.pluckerIdxTriple`,
  `Papers.arxiv_2409_18928.pluckerIdxSingleLastTwo`,
  `Papers.arxiv_2409_18928.pluckerIdxPairFirst`,
  `Papers.arxiv_2409_18928.pluckerIdxPairSecond`,
  `Papers.arxiv_2409_18928.absGrassmannPlucker_bezout_ineq`,
  `Papers.arxiv_2409_18928.forall_absGrassmannPlucker_bezout_iff`,
  `Papers.arxiv_2409_18928.absGrassmannPlucker_four_imp_all`,
  `Papers.arxiv_2409_18928.absGrassmannPlucker_six_bezout_ineq`,
  `Papers.arxiv_2409_18928.exists_absGrassmannPlucker_six_bezout_eq_pos`

## Source correspondence

* Lemma 2 (`\label{L:FMMZ}`, `\eqref{e:matrix}`, `3_zonoids_dim_3.tex`, lines 363–379, 447–504):
  `det3Cols`, `det2Cols`, `sumAbsDet3`, `sumAbsDet3_mul_eq_of_twoSlope`,
  `sumAbsDet3_mul_sum_abs_le`, `sum_abs_det3_coords_mul_le`.
* Remarks 7–9 (`3_zonoids_dim_3.tex`, lines 500–527): `bezout_four_part_sub_eq_sq`,
  `bezout_four_part_le`, `bezout_four_part_eq_iff`, `grassmannPluckerCone`, `absPluckerMap`,
  `absGrassmannPlucker`, `absGrassmannPlucker_bezout_ineq`, `forall_absGrassmannPlucker_bezout_iff`,
  `absGrassmannPlucker_four_imp_all`, `absGrassmannPlucker_six_bezout_ineq`,
  `exists_absGrassmannPlucker_six_bezout_eq_pos`.

## Formalization Notes

None.
-/

public section

open Set Topology
open scoped Matrix

namespace Papers.arxiv_2409_18928

/-! ### Four-part algebraic identity and equality characterization -/

/-- Exact degree-`4` polynomial identity expressing the difference between the factored four-part
product `(s₁ + s₂)(s₃ + s₄)(s₁ + s₃)(s₂ + s₄)` and the elementary-symmetric product
`(s₂s₃s₄ + s₁s₃s₄ + s₁s₂s₄ + s₁s₂s₃)(s₁ + s₂ + s₃ + s₄)` as `(s₁s₄ - s₂s₃)²`. -/
theorem bezout_four_part_sub_eq_sq (s₁ s₂ s₃ s₄ : ℝ) :
    (s₁ + s₂) * (s₃ + s₄) * (s₁ + s₃) * (s₂ + s₄) -
        (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄) =
      (s₁ * s₄ - s₂ * s₃) ^ 2 := by ring

/-- Four-variable homogeneous inequality deduced from `(s₁s₄ - s₂s₃)² ≥ 0`. -/
theorem bezout_four_part_le (s₁ s₂ s₃ s₄ : ℝ) :
    (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄) ≤
      (s₁ + s₂) * (s₃ + s₄) * (s₁ + s₃) * (s₂ + s₄) := by
  linarith [bezout_four_part_sub_eq_sq s₁ s₂ s₃ s₄, sq_nonneg (s₁ * s₄ - s₂ * s₃)]

/-- Equality holds in `bezout_four_part_le` if and only if `s₁ * s₄ = s₂ * s₃`. -/
theorem bezout_four_part_eq_iff (s₁ s₂ s₃ s₄ : ℝ) :
    (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄) =
        (s₁ + s₂) * (s₃ + s₄) * (s₁ + s₃) * (s₂ + s₄) ↔ s₁ * s₄ = s₂ * s₃ := by
  have hsq := bezout_four_part_sub_eq_sq s₁ s₂ s₃ s₄
  refine ⟨fun h ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun h ↦ ?_⟩
  have hzero : (s₁ * s₄ - s₂ * s₃) ^ 2 = 0 := by rw [sub_eq_zero.mpr h, zero_pow two_ne_zero]
  linarith

/-! ### Determinant functionals in `ℝ^3` and `ℝ^2` -/

/-- Determinant of the `3 × 3` matrix with columns `u, v, w : EuclideanSpace ℝ (Fin 3)`. -/
def det3Cols (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Matrix.of fun r c : Fin 3 ↦ (![u, v, w] c) r).det

theorem det3Cols_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3Cols u v w = (Matrix.of fun r c : Fin 3 ↦ (![u, v, w] c) r).det := by rfl

/-- Cofactor expansion of `det3Cols u v w` along the first row. -/
theorem det3Cols_eq (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3Cols u v w = u 0 * (v 1 * w 2 - w 1 * v 2) -
      v 0 * (u 1 * w 2 - w 1 * u 2) + w 0 * (u 1 * v 2 - v 1 * u 2) := by
  rw [det3Cols_def, Matrix.det_fin_three]; simp; ring

private lemma det3Cols_smul (a b c : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3Cols (a • u) (b • v) (c • w) = a * b * c * det3Cols u v w := by
  simp only [det3Cols_eq, PiLp.smul_apply, smul_eq_mul]; ring
private lemma abs_det3Cols_swap₁₂ (u v w : EuclideanSpace ℝ (Fin 3)) :
    |det3Cols v u w| = |det3Cols u v w| := by
  rw [show det3Cols v u w = -det3Cols u v w by simp only [det3Cols_eq]; ring, abs_neg]
private lemma abs_det3Cols_swap₂₃ (u v w : EuclideanSpace ℝ (Fin 3)) :
    |det3Cols u w v| = |det3Cols u v w| := by
  rw [show det3Cols u w v = -det3Cols u v w by simp only [det3Cols_eq]; ring, abs_neg]

/-- Determinant of the `2 × 2` matrix with first column `(p₁, q₁)` and second column `(p₂, q₂)`. -/
def det2Cols (p₁ q₁ p₂ q₂ : ℝ) : ℝ := (Matrix.of fun r c : Fin 2 ↦
  if r = 0 then (if c = 0 then p₁ else p₂) else (if c = 0 then q₁ else q₂)).det

theorem det2Cols_def (p₁ q₁ p₂ q₂ : ℝ) : det2Cols p₁ q₁ p₂ q₂ = (Matrix.of fun r c : Fin 2 ↦
  if r = 0 then (if c = 0 then p₁ else p₂) else (if c = 0 then q₁ else q₂)).det := by rfl

/-- Closed-form evaluation `p₁ * q₂ - p₂ * q₁` of the `2 × 2` column determinant `det2Cols`. -/
@[simp, grind =] theorem det2Cols_eq (p₁ q₁ p₂ q₂ : ℝ) :
    det2Cols p₁ q₁ p₂ q₂ = p₁ * q₂ - p₂ * q₁ := by rw [det2Cols_def, Matrix.det_fin_two]; simp

/-- Sum of `|det3Cols (a i) (a j) (a k)|` over all strictly increasing triples `i < j < k` in
`Fin m`. -/
def sumAbsDet3 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
    ∑ k ∈ Finset.univ.filter (j < ·), |det3Cols (a i) (a j) (a k)|

theorem sumAbsDet3_def {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    sumAbsDet3 a = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
      ∑ k ∈ Finset.univ.filter (j < ·), |det3Cols (a i) (a j) (a k)| := by rfl

/-- Assembles coordinate rows `x, y : EuclideanSpace ℝ (Fin m)` and `z : Fin m → ℝ` into a family
of `m` column vectors `(x_i, y_i, z_i)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3OfRows {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x i, y i, z i]

theorem vec3OfRows_def {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℝ) (i : Fin m) :
    vec3OfRows x y z i = WithLp.toLp 2 ![x i, y i, z i] := by rfl

@[simp, grind =] theorem vec3OfRows_apply_zero {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    (z : Fin m → ℝ) (i : Fin m) : vec3OfRows x y z i 0 = x i := by rfl

@[simp, grind =] theorem vec3OfRows_apply_one {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    (z : Fin m → ℝ) (i : Fin m) : vec3OfRows x y z i 1 = y i := by rfl

@[simp, grind =] theorem vec3OfRows_apply_two {m : ℕ} (x y : EuclideanSpace ℝ (Fin m))
    (z : Fin m → ℝ) (i : Fin m) : vec3OfRows x y z i 2 = z i := by rfl

/-! ### Unordered triple symmetry, two-slope evaluation, and the `3 × m` minor inequality -/

private lemma six_mul_sumAbsDet3_eq {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    6 * sumAbsDet3 a = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, |det3Cols (a i) (a j) (a k)| := by
  let t : Fin m → Fin m → Fin m → ℝ := fun i j k ↦ |det3Cols (a i) (a j) (a k)|
  let g : Fin m → Fin m → Fin m → ℝ := fun p q r ↦ if p < q ∧ q < r then t p q r else 0
  have hs₁₂ : ∀ i j k, t j i k = t i j k := fun i j k ↦ abs_det3Cols_swap₁₂ (a i) (a j) (a k)
  have hs₂₃ : ∀ i j k, t i k j = t i j k := fun i j k ↦ abs_det3Cols_swap₂₃ (a i) (a j) (a k)
  have hdiag₁₂ : ∀ i k, t i i k = 0 := fun _ _ ↦ abs_eq_zero.mpr (by simp only [det3Cols_eq]; ring)
  have hdiag₂₃ : ∀ i j, t i j j = 0 := fun _ _ ↦ abs_eq_zero.mpr (by simp only [det3Cols_eq]; ring)
  have hdiag₁₃ : ∀ i j, t i j i = 0 := fun i j ↦ by rw [hs₁₂, hdiag₂₃]
  have hsix : ∀ i j k : Fin m,
      t i j k = g i j k + g i k j + g j i k + g j k i + g k i j + g k j i := fun i j k ↦ by
    dsimp [g]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hik := hij.trans hjk; simp [hij, hjk, hik, hij.not_gt, hjk.not_gt, hik.not_gt]
      · simp [hij, hij.not_gt, hdiag₂₃]
      · rcases lt_trichotomy i k with hik | rfl | hki
        · simp [hij, hkj, hik, hij.not_gt, hkj.not_gt, hik.not_gt, hs₂₃]
        · simp [hij, hij.not_gt, hdiag₁₃]
        · simp [hij, hkj, hki, hij.not_gt, hkj.not_gt, hki.not_gt, hs₁₂, hs₂₃]
    · simp [show ¬(i < k ∧ k < i) from fun h ↦ lt_asymm h.1 h.2, hdiag₁₂]
    · rcases lt_trichotomy i k with hik | rfl | hki
      · have hjk := hji.trans hik; simp [hji, hik, hjk, hji.not_gt, hik.not_gt, hjk.not_gt, hs₁₂]
      · simp [hji, hji.not_gt, hdiag₁₃]
      · rcases lt_trichotomy j k with hjk | rfl | hkj
        · simp [hji, hki, hjk, hji.not_gt, hki.not_gt, hjk.not_gt, hs₁₂, hs₂₃]
        · simp [hji, hji.not_gt, hdiag₂₃]
        · simp [hji, hki, hkj, hji.not_gt, hki.not_gt, hkj.not_gt, hs₁₂, hs₂₃]
  have hord : (∑ p, ∑ q, ∑ r, g p q r) = sumAbsDet3 a := by
    rw [sumAbsDet3_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p < q <;> simp [g, hpq, Finset.sum_filter, t]
  have s2 : (∑ i, ∑ j, ∑ k, g i k j) = ∑ p, ∑ q, ∑ r, g p q r :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have s3 : (∑ i, ∑ j, ∑ k, g j i k) = ∑ p, ∑ q, ∑ r, g p q r := Finset.sum_comm
  have s4 : (∑ i, ∑ j, ∑ k, g j k i) = ∑ p, ∑ q, ∑ r, g p q r := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have s5 : (∑ i, ∑ j, ∑ k, g k i j) = ∑ p, ∑ q, ∑ r, g p q r := by
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    exact Finset.sum_comm
  have s6 : (∑ i, ∑ j, ∑ k, g k j i) = ∑ p, ∑ q, ∑ r, g p q r := by
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [← hord]
  calc
    6 * ∑ p, ∑ q, ∑ r, g p q r
        = (∑ i, ∑ j, ∑ k, g i j k) + (∑ i, ∑ j, ∑ k, g i k j) + (∑ i, ∑ j, ∑ k, g j i k) +
          (∑ i, ∑ j, ∑ k, g j k i) + (∑ i, ∑ j, ∑ k, g k i j) + (∑ i, ∑ j, ∑ k, g k j i) := by
          rw [s2, s3, s4, s5, s6]; ring
    _ = ∑ i, ∑ j, ∑ k, t i j k := by
          simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ (hsix i j k).symm

private def twoSlopeCorner (lam lam' mu mu' : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![lam, mu, 1] | 1 => WithLp.toLp 2 ![lam, mu', 1]
  | 2 => WithLp.toLp 2 ![lam', mu, 1] | 3 => WithLp.toLp 2 ![lam', mu', 1]

private lemma abs_det3Cols_twoSlopeCorner (lam lam' mu mu' : ℝ) (p q r : Fin 4) :
    |det3Cols (twoSlopeCorner lam lam' mu mu' p) (twoSlopeCorner lam lam' mu mu' q)
      (twoSlopeCorner lam lam' mu mu' r)| =
      if p ≠ q ∧ p ≠ r ∧ q ≠ r then |lam - lam'| * |mu - mu'| else 0 := by
  let lhs := |det3Cols (twoSlopeCorner lam lam' mu mu' p) (twoSlopeCorner lam lam' mu mu' q)
    (twoSlopeCorner lam lam' mu mu' r)|
  let rhs : ℝ := if p ≠ q ∧ p ≠ r ∧ q ≠ r then |lam - lam'| * |mu - mu'| else 0
  have hlhs : 0 ≤ lhs := abs_nonneg _
  have hrhs : 0 ≤ rhs := by dsimp [rhs]; split_ifs <;> positivity
  have hsq : lhs ^ 2 = rhs ^ 2 := by
    dsimp [lhs, rhs]; rw [sq_abs]
    (fin_cases p <;> fin_cases q <;> fin_cases r <;>
      (simp only [det3Cols_eq, twoSlopeCorner]; simp [← abs_mul, sq_abs])) <;> ring
  nlinarith

/-- Closed-form evaluation of `sumAbsDet3 (vec3OfRows x y z) * (∑ i, |z i|)` when `x` and `y`
take two slope values `(λ, λ')` on `(E, Eᶜ)` and `(μ, μ')` on `(F, Fᶜ)` relative to `z`. -/
theorem sumAbsDet3_mul_eq_of_twoSlope {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)} (z : Fin m → ℝ)
    (E F : Finset (Fin m)) (lam lam' mu mu' : ℝ)
    (hx : ∀ i : Fin m, x i = z i * if i ∈ E then lam else lam')
    (hy : ∀ i : Fin m, y i = z i * if i ∈ F then mu else mu') :
    let s₁ := ∑ i ∈ E ∩ F, |z i|; let s₂ := ∑ i ∈ E ∩ Fᶜ, |z i|
    let s₃ := ∑ i ∈ Eᶜ ∩ F, |z i|; let s₄ := ∑ i ∈ Eᶜ ∩ Fᶜ, |z i|
    sumAbsDet3 (vec3OfRows x y z) * (∑ i : Fin m, |z i|) = |lam - lam'| * |mu - mu'| *
        ((s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄)) := by
  intro s₁ s₂ s₃ s₄
  let partIdx : Fin m → Fin 4 := fun i ↦
    if i ∈ E then (if i ∈ F then 0 else 1) else (if i ∈ F then 2 else 3)
  let c := twoSlopeCorner lam lam' mu mu'
  have ha_eq : ∀ i : Fin m, vec3OfRows x y z i = z i • c (partIdx i) := fun i ↦ by
    ext r; fin_cases r <;> by_cases hiE : i ∈ E <;> by_cases hiF : i ∈ F <;>
      simp [vec3OfRows, partIdx, c, twoSlopeCorner, hx i, hy i, hiE, hiF]
  let S : Fin 4 → ℝ := fun p ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ partIdx i = p), |z i|
  have hS (p : Fin 4) (A : Finset (Fin m)) (hA : ∀ i, partIdx i = p ↔ i ∈ A) :
      S p = ∑ i ∈ A, |z i| := congrArg (fun B ↦ ∑ i ∈ B, |z i|) (Finset.ext fun i ↦ by simp [hA i])
  have hS₀ : S 0 = s₁ := hS 0 (E ∩ F) fun i ↦ by
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;> simp [partIdx, hE, hF]
  have hS₁ : S 1 = s₂ := hS 1 (E ∩ Fᶜ) fun i ↦ by
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;> simp [partIdx, hE, hF]
  have hS₂ : S 2 = s₃ := hS 2 (Eᶜ ∩ F) fun i ↦ by
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;> simp [partIdx, hE, hF]
  have hS₃ : S 3 = s₄ := hS 3 (Eᶜ ∩ Fᶜ) fun i ↦ by
    by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;> simp [partIdx, hE, hF]
  have hfib : ∀ g : Fin 4 → ℝ, ∑ i : Fin m, |z i| * g (partIdx i) = ∑ p : Fin 4, S p * g p := by
    intro g; rw [← Finset.sum_fiberwise_of_maps_to (g := partIdx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (∑ i ∈ Finset.univ.filter (fun i ↦ partIdx i = p), |z i| * g (partIdx i)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ partIdx i = p), |z i| * g p from
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], ← Finset.sum_mul]
  have hsum_z : ∑ i : Fin m, |z i| = s₁ + s₂ + s₃ + s₄ := by
    have h1 := hfib fun _ ↦ 1
    simp only [mul_one, Fin.sum_univ_four, Fin.isValue, hS₀, hS₁, hS₂, hS₃] at h1; linarith
  have htriple : 6 * sumAbsDet3 (vec3OfRows x y z) = 6 * (|lam - lam'| * |mu - mu'| *
        (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃)) := by
    rw [six_mul_sumAbsDet3_eq]
    have hterm : ∀ i j k : Fin m,
        |det3Cols (vec3OfRows x y z i) (vec3OfRows x y z j) (vec3OfRows x y z k)| =
          |z i| * (|z j| * (|z k| * |det3Cols (c (partIdx i)) (c (partIdx j)) (c (partIdx k))|)) :=
      fun i j k ↦ by
        rw [ha_eq i, ha_eq j, ha_eq k, det3Cols_smul, abs_mul, abs_mul, abs_mul]; ring
    simp_rw [hterm]
    calc
      ∑ i, ∑ j, ∑ k, |z i| * (|z j| * (|z k| * |det3Cols (c (partIdx i)) (c (partIdx j))
          (c (partIdx k))|))
          = ∑ i, |z i| * (∑ j, |z j| * (∑ k, |z k| *
              |det3Cols (c (partIdx i)) (c (partIdx j)) (c (partIdx k))|)) := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ p, S p * ∑ q, S q * ∑ r, S r * |det3Cols (c p) (c q) (c r)| := by
            rw [hfib (fun p ↦ ∑ j, |z j| * ∑ k, |z k| *
              |det3Cols (c p) (c (partIdx j)) (c (partIdx k))|)]
            refine Finset.sum_congr rfl fun p _ ↦ congrArg (S p * ·) ?_
            rw [hfib (fun q ↦ ∑ k, |z k| * |det3Cols (c p) (c q) (c (partIdx k))|)]
            exact Finset.sum_congr rfl fun q _ ↦ congrArg (S q * ·)
              (hfib (fun r ↦ |det3Cols (c p) (c q) (c r)|))
      _ = 6 * (|lam - lam'| * |mu - mu'| *
            (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃)) := by
            simp_rw [c, abs_det3Cols_twoSlopeCorner]
            simp [Fin.sum_univ_four, Fin.isValue, hS₀, hS₁, hS₂, hS₃]; ring
  have hd : sumAbsDet3 (vec3OfRows x y z) = |lam - lam'| * |mu - mu'| *
      (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) := by linarith
  rw [hd, hsum_z]; ring

private lemma isBiConvex_sumAbsDet3_mul {m : ℕ} (z : Fin m → ℝ) :
    IsBiConvex (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      sumAbsDet3 (vec3OfRows p.1 p.2 z) * (∑ i : Fin m, |z i|)) := by
  have hcore : IsBiConvex (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      sumAbsDet3 (vec3OfRows p.1 p.2 z)) := by
    refine IsBiConvex.finset_sum Finset.univ fun i _ ↦
      IsBiConvex.finset_sum (Finset.univ.filter (i < ·)) fun j _ ↦
        IsBiConvex.finset_sum (Finset.univ.filter (j < ·)) fun k _ ↦
          isBiConvex_abs_of_biaffine (fun y ↦ ?_) (fun x ↦ ?_)
    · let φₗ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
        (y j * z k - y k * z j) • EuclideanSpace.projₗ i -
          (y i * z k - y k * z i) • EuclideanSpace.projₗ j +
          (y i * z j - y j * z i) • EuclideanSpace.projₗ k
      refine ⟨φₗ.toAffineMap, fun x ↦ ?_⟩
      simp only [det3Cols_eq, vec3OfRows_apply_zero, vec3OfRows_apply_one, vec3OfRows_apply_two,
        φₗ, LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, PiLp.projₗ_apply, smul_eq_mul]; ring
    · let ψₗ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
        -(x j * z k - x k * z j) • EuclideanSpace.projₗ i +
          (x i * z k - x k * z i) • EuclideanSpace.projₗ j -
          (x i * z j - x j * z i) • EuclideanSpace.projₗ k
      refine ⟨ψₗ.toAffineMap, fun y ↦ ?_⟩
      simp only [det3Cols_eq, vec3OfRows_apply_zero, vec3OfRows_apply_one, vec3OfRows_apply_two,
        ψₗ, LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, PiLp.projₗ_apply, smul_eq_mul]; ring
  have hsmul := hcore.smul (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z i))
  convert hsmul using 1; ext p; simp [mul_comm]

private lemma sumAbsDet3_mul_le_of_four_part
    (hfour : ∀ s₁ s₂ s₃ s₄ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ → 0 ≤ s₄ → ∀ lam lam' mu mu' : ℝ,
      |lam - lam'| * |mu - mu'| *
          ((s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄)) ≤
        |lam - lam'| * |mu - mu'| * ((s₁ + s₂) * (s₃ + s₄) * (s₁ + s₃) * (s₂ + s₄)))
    {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|) := by
  have hsplit (A B : Finset (Fin m)) (f : Fin m → ℝ) :
      ∑ i ∈ A, f i = (∑ i ∈ A ∩ B, f i) + ∑ i ∈ A ∩ Bᶜ, f i := by
    have hEq : A = A ∩ B ∪ A ∩ Bᶜ := by ext i; by_cases hB : i ∈ B <;> simp
    conv_lhs => rw [hEq]
    exact Finset.sum_union (Disjoint.mono inf_le_right inf_le_right disjoint_compl_right)
  have hnonzero : ∀ (x y : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℝ), (∀ i, z i ≠ 0) →
      sumAbsDet3 (vec3OfRows x y z) * (∑ i : Fin m, |z i|) ≤
        sumAbsSlopeDet z y * sumAbsSlopeDet z x := by
    intro x y z hz; rw [mul_comm (sumAbsSlopeDet z y)]
    refine (biconvex_le_mul_iff_on_generatingSet
      (isPolyhedralSubdivision_weightedBraidSubdivision hz)
      (isPolyhedralSubdivision_weightedBraidSubdivision hz)
      (isGeneratingSet_twoSlopeGeneratingSet hz) (isGeneratingSet_twoSlopeGeneratingSet hz)
      (isBiConvex_sumAbsDet3_mul z)
      (isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet hz)
      (isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet hz)).mpr ?_ x y
    intro x' hx' y' hy'
    obtain ⟨E, lam, lam', hx'⟩ := mem_twoSlopeGeneratingSet_iff.mp hx'
    obtain ⟨F, mu, mu', hy'⟩ := mem_twoSlopeGeneratingSet_iff.mp hy'
    have hx_mul : ∀ i : Fin m, x' i = z i * if i ∈ E then lam else lam' :=
      fun i ↦ by rw [← hx' i, mul_div_cancel₀ _ (hz i)]
    have hy_mul : ∀ i : Fin m, y' i = z i * if i ∈ F then mu else mu' :=
      fun i ↦ by rw [← hy' i, mul_div_cancel₀ _ (hz i)]
    rw [sumAbsDet3_mul_eq_of_twoSlope z E F lam lam' mu mu' hx_mul hy_mul,
      sumAbsSlopeDet_eq_of_twoSlope z E lam lam' hx_mul,
      sumAbsSlopeDet_eq_of_twoSlope z F mu mu' hy_mul, hsplit E F, hsplit Eᶜ F, hsplit F E,
      hsplit Fᶜ E, Finset.inter_comm F E, Finset.inter_comm F Eᶜ, Finset.inter_comm Fᶜ E,
      Finset.inter_comm Fᶜ Eᶜ]
    have hle := hfour (∑ i ∈ E ∩ F, |z i|) (∑ i ∈ E ∩ Fᶜ, |z i|) (∑ i ∈ Eᶜ ∩ F, |z i|)
      (∑ i ∈ Eᶜ ∩ Fᶜ, |z i|) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) lam lam' mu mu'
    linarith
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ a i 0
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ a i 1
  let z : Fin m → ℝ := fun i ↦ a i 2; have ha_rows : vec3OfRows x y z = a := by
    ext i r; fin_cases r <;> rfl
  let zSeq : ℕ → Fin m → ℝ := fun n i ↦
    if 0 ≤ z i then z i + 1 / ((n : ℝ) + 1) else z i - 1 / ((n : ℝ) + 1)
  have hzSeq_ne : ∀ (n : ℕ) (i : Fin m), zSeq n i ≠ 0 := fun n i ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [zSeq]; split_ifs <;> linarith
  have htend_z : Filter.Tendsto zSeq Filter.atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ by
    dsimp [zSeq]; split_ifs
    · have h := (tendsto_const_nhds (x := z i)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at h
    · have h := (tendsto_const_nhds (x := z i)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [sub_zero] at h
  have hcontL : Continuous (fun z' : Fin m → ℝ ↦
      sumAbsDet3 (vec3OfRows x y z') * (∑ i : Fin m, |z' i|)) := by
    simp only [sumAbsDet3_def, det3Cols_eq, vec3OfRows_apply_zero, vec3OfRows_apply_one,
      vec3OfRows_apply_two]; fun_prop
  have hcontR : Continuous (fun z' : Fin m → ℝ ↦ sumAbsSlopeDet z' y * sumAbsSlopeDet z' x) := by
    simp only [sumAbsSlopeDet_def]; fun_prop
  have hlim := le_of_tendsto_of_tendsto ((hcontL.tendsto z).comp htend_z)
    ((hcontR.tendsto z).comp htend_z)
    (Filter.Eventually.of_forall fun n ↦ hnonzero x y (zSeq n) (hzSeq_ne n))
  rw [ha_rows] at hlim
  simpa [sumAbsSlopeDet_def, det2Cols_eq, x, y, z] using hlim

/-- For every `m : ℕ` and every family `a : Fin m → EuclideanSpace ℝ (Fin 3)`, the product of the
`3 × 3` minor sum `sumAbsDet3 a` with `∑ i, |a_i 2|` is at most the product of the two `2 × 2`
coordinate-minor sums in rows `(1, 2)` and `(0, 2)`. -/
theorem sumAbsDet3_mul_sum_abs_le {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|) :=
  sumAbsDet3_mul_le_of_four_part
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦
      mul_le_mul_of_nonneg_left (bezout_four_part_le _ _ _ _)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) a

/-- Coordinatewise form of `sumAbsDet3_mul_sum_abs_le` for three row tuples `x y z : Fin m → ℝ`. -/
theorem sum_abs_det3_coords_mul_le {m : ℕ} (x y z : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), ∑ k ∈ Finset.univ.filter (j < ·),
        |det3Cols (WithLp.toLp 2 ![x i, y i, z i]) (WithLp.toLp 2 ![x j, y j, z j])
          (WithLp.toLp 2 ![x k, y k, z k])|) * (∑ i : Fin m, |z i|) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |y i * z j - y j * z i|) *
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |x i * z j - x j * z i|) := by
  simpa [sumAbsDet3_def, det2Cols_eq] using
    sumAbsDet3_mul_sum_abs_le (fun i : Fin m ↦ WithLp.toLp 2 ![x i, y i, z i])

/-! ### Real Grassmannian Plücker cone and `Abs(Gr(3, m + 2))` -/

/-- The real `(d, n)`-Grassmannian cone in Plücker space `Set.powersetCard (Fin n) d → ℝ`, defined
as the range of `TauCeti.plucker` on `d × n` real matrices. -/
def grassmannPluckerCone (d n : ℕ) : Set (Set.powersetCard (Fin n) d → ℝ) :=
  Set.range (TauCeti.plucker (R := ℝ) (ι := Fin n) (p := d))

theorem grassmannPluckerCone_def (d n : ℕ) :
    grassmannPluckerCone d n =
      Set.range (TauCeti.plucker (R := ℝ) (ι := Fin n) (p := d)) := by rfl

@[simp, grind =] theorem mem_grassmannPluckerCone_iff {d n : ℕ}
    {g : Set.powersetCard (Fin n) d → ℝ} :
    g ∈ grassmannPluckerCone d n ↔ ∃ A : Fin d → Fin n → ℝ, TauCeti.plucker A = g := Iff.rfl

/-- Componentwise absolute value map on `Set.powersetCard (Fin n) d → ℝ`. -/
def absPluckerMap (d n : ℕ) (g : Set.powersetCard (Fin n) d → ℝ) :
    Set.powersetCard (Fin n) d → ℝ := fun I ↦ |g I|

theorem absPluckerMap_def (d n : ℕ) (g : Set.powersetCard (Fin n) d → ℝ) :
    absPluckerMap d n g = fun I ↦ |g I| := by rfl

@[simp, grind =] theorem absPluckerMap_apply (d n : ℕ) (g : Set.powersetCard (Fin n) d → ℝ)
    (I : Set.powersetCard (Fin n) d) : absPluckerMap d n g I = |g I| := by rfl

/-- Image `Abs(Gr(d, n))` of the real `(d, n)`-Grassmannian Plücker cone under componentwise
absolute values. -/
def absGrassmannPlucker (d n : ℕ) : Set (Set.powersetCard (Fin n) d → ℝ) :=
  absPluckerMap d n '' grassmannPluckerCone d n

theorem absGrassmannPlucker_def (d n : ℕ) :
    absGrassmannPlucker d n = absPluckerMap d n '' grassmannPluckerCone d n := by rfl

@[simp, grind =] theorem mem_absGrassmannPlucker_iff {d n : ℕ}
    {q : Set.powersetCard (Fin n) d → ℝ} :
    q ∈ absGrassmannPlucker d n ↔ ∃ A : Fin d → Fin n → ℝ, ∀ I, q I = |TauCeti.plucker A I| := by
  simp only [absGrassmannPlucker_def, mem_image, mem_grassmannPluckerCone_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩; exact ⟨A, fun _ ↦ rfl⟩
  · rintro ⟨A, hA⟩; exact ⟨TauCeti.plucker A, ⟨A, rfl⟩, funext fun I ↦ (hA I).symm⟩

/-- Constructs a `3`-element subset in `Set.powersetCard (Fin n) 3` from three strictly increasing
indices `i < j < k`. -/
noncomputable def pluckerIdx3 {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    Set.powersetCard (Fin n) 3 :=
  Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![i, j, k] fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [hij.trans hjk])

theorem pluckerIdx3_def {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    pluckerIdx3 i j k hij hjk = Set.powersetCard.ofFinEmbEquiv
      (OrderEmbedding.ofStrictMono ![i, j, k] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [hij.trans hjk]) := by rfl

@[simp, grind =] theorem mem_pluckerIdx3_iff {n : ℕ} {i j k x : Fin n} (hij : i < j) (hjk : j < k) :
    x ∈ pluckerIdx3 i j k hij hjk ↔ x = i ∨ x = j ∨ x = k := by
  rw [pluckerIdx3_def, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
  · subst hr; fin_cases r; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Specialization of `pluckerIdx3` to `Fin 6` for `3 × 6` Plücker coordinates. -/
noncomputable def pluckerIdx36 (i j k : Fin 6) (hij : i < j := by decide)
    (hjk : j < k := by decide) : Set.powersetCard (Fin 6) 3 := pluckerIdx3 i j k hij hjk

theorem pluckerIdx36_def (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    pluckerIdx36 i j k hij hjk = pluckerIdx3 i j k hij hjk := by rfl

/-- Embeds a `3`-element subset `I` of `Fin m` into `Set.powersetCard (Fin (m + 2)) 3` along the
first `m` coordinates `Fin.castAdd 2`. -/
noncomputable def pluckerIdxTriple {m : ℕ} (I : Set.powersetCard (Fin m) 3) :
    Set.powersetCard (Fin (m + 2)) 3 :=
  let e := Set.powersetCard.ofFinEmbEquiv.symm I
  pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.castAdd 2 (e 2))
    (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide))
    (show e 1 < e 2 from e.lt_iff_lt.mpr (by decide))

theorem pluckerIdxTriple_def {m : ℕ} (I : Set.powersetCard (Fin m) 3) :
    pluckerIdxTriple I = let e := Set.powersetCard.ofFinEmbEquiv.symm I
      pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.castAdd 2 (e 2))
        (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide))
        (show e 1 < e 2 from e.lt_iff_lt.mpr (by decide)) := by rfl

@[simp, grind =] theorem mem_pluckerIdxTriple_iff {m : ℕ} {I : Set.powersetCard (Fin m) 3}
    {x : Fin (m + 2)} : x ∈ pluckerIdxTriple I ↔ ∃ a ∈ I, Fin.castAdd 2 a = x := by
  rw [pluckerIdxTriple_def, mem_pluckerIdx3_iff]; refine ⟨?_, fun ⟨a, ha, hax⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp ⟨0, rfl⟩, rfl⟩
    · exact ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp ⟨1, rfl⟩, rfl⟩
    · exact ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mp ⟨2, rfl⟩, rfl⟩
  · obtain ⟨r, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I a).mpr ha
    subst hax; fin_cases r; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Embeds a single index `i : Fin m` into `Set.powersetCard (Fin (m + 2)) 3` as the triple
`{i, m, m + 1}` pairing `Fin.castAdd 2 i` with the last two indices `Fin.natAdd m 0` and
`Fin.natAdd m 1`. -/
noncomputable def pluckerIdxSingleLastTwo {m : ℕ} (i : Fin m) : Set.powersetCard (Fin (m + 2)) 3 :=
  pluckerIdx3 (Fin.castAdd 2 i) (Fin.natAdd m 0) (Fin.natAdd m 1)
    (by simp [Fin.lt_def]) (by simp [Fin.lt_def])

theorem pluckerIdxSingleLastTwo_def {m : ℕ} (i : Fin m) : pluckerIdxSingleLastTwo i =
    pluckerIdx3 (Fin.castAdd 2 i) (Fin.natAdd m 0) (Fin.natAdd m 1)
      (by simp [Fin.lt_def]) (by simp [Fin.lt_def]) := by rfl

@[simp, grind =] theorem mem_pluckerIdxSingleLastTwo_iff {m : ℕ} {i : Fin m} {x : Fin (m + 2)} :
    x ∈ pluckerIdxSingleLastTwo i ↔
      x = Fin.castAdd 2 i ∨ x = Fin.natAdd m 0 ∨ x = Fin.natAdd m 1 := mem_pluckerIdx3_iff _ _

private lemma mem_pluckerIdxPair_aux {m : ℕ} (S : Set.powersetCard (Fin m) 2) (c x : Fin (m + 2))
    (hc : Fin.castAdd 2 (Set.powersetCard.ofFinEmbEquiv.symm S 1) < c) :
    x ∈ pluckerIdx3 (Fin.castAdd 2 (Set.powersetCard.ofFinEmbEquiv.symm S 0))
        (Fin.castAdd 2 (Set.powersetCard.ofFinEmbEquiv.symm S 1)) c
        (show Set.powersetCard.ofFinEmbEquiv.symm S 0 < Set.powersetCard.ofFinEmbEquiv.symm S 1
          from (Set.powersetCard.ofFinEmbEquiv.symm S).lt_iff_lt.mpr (by decide)) hc ↔
      (∃ a ∈ S, Fin.castAdd 2 a = x) ∨ x = c := by
  rw [mem_pluckerIdx3_iff]; refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨0, rfl⟩, rfl⟩
    · exact Or.inl ⟨_, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨1, rfl⟩, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · obtain ⟨r, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S a).mpr ha
      fin_cases r; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · exact Or.inr (Or.inr rfl)

/-- Adjoins the penultimate index `Fin.natAdd m 0` to a `2`-element subset `S` of `Fin m`. -/
noncomputable def pluckerIdxPairFirst {m : ℕ} (S : Set.powersetCard (Fin m) 2) :
    Set.powersetCard (Fin (m + 2)) 3 :=
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.natAdd m 0)
    (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide)) (by simp [Fin.lt_def])

theorem pluckerIdxPairFirst_def {m : ℕ} (S : Set.powersetCard (Fin m) 2) :
    pluckerIdxPairFirst S = let e := Set.powersetCard.ofFinEmbEquiv.symm S
      pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.natAdd m 0)
        (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide)) (by simp [Fin.lt_def]) := by rfl

@[simp, grind =] theorem mem_pluckerIdxPairFirst_iff {m : ℕ} {S : Set.powersetCard (Fin m) 2}
    {x : Fin (m + 2)} :
    x ∈ pluckerIdxPairFirst S ↔ (∃ a ∈ S, Fin.castAdd 2 a = x) ∨ x = Fin.natAdd m 0 := by
  rw [pluckerIdxPairFirst_def]; exact mem_pluckerIdxPair_aux S _ x _

/-- Adjoins the last index `Fin.natAdd m 1` to a `2`-element subset `T` of `Fin m`. -/
noncomputable def pluckerIdxPairSecond {m : ℕ} (T : Set.powersetCard (Fin m) 2) :
    Set.powersetCard (Fin (m + 2)) 3 :=
  let e := Set.powersetCard.ofFinEmbEquiv.symm T
  pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.natAdd m 1)
    (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide)) (by simp [Fin.lt_def])

theorem pluckerIdxPairSecond_def {m : ℕ} (T : Set.powersetCard (Fin m) 2) :
    pluckerIdxPairSecond T = let e := Set.powersetCard.ofFinEmbEquiv.symm T
      pluckerIdx3 (Fin.castAdd 2 (e 0)) (Fin.castAdd 2 (e 1)) (Fin.natAdd m 1)
        (show e 0 < e 1 from e.lt_iff_lt.mpr (by decide)) (by simp [Fin.lt_def]) := by rfl

@[simp, grind =] theorem mem_pluckerIdxPairSecond_iff {m : ℕ} {T : Set.powersetCard (Fin m) 2}
    {x : Fin (m + 2)} :
    x ∈ pluckerIdxPairSecond T ↔ (∃ a ∈ T, Fin.castAdd 2 a = x) ∨ x = Fin.natAdd m 1 := by
  rw [pluckerIdxPairSecond_def]; exact mem_pluckerIdxPair_aux T _ x _

private def colVec3 {n : ℕ} (A : Fin 3 → Fin n → ℝ) (t : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun r : Fin 3 ↦ A r t

private lemma plucker_pluckerIdx3 {n : ℕ} (A : Fin 3 → Fin n → ℝ) {i j k : Fin n}
    (hij : i < j) (hjk : j < k) :
    TauCeti.plucker A (pluckerIdx3 i j k hij hjk) =
      det3Cols (colVec3 A i) (colVec3 A j) (colVec3 A k) := by
  rw [pluckerIdx3_def, TauCeti.plucker_apply, Equiv.symm_apply_apply, det3Cols_def]
  congr 1; ext r c; fin_cases c <;> rfl

private lemma sum_powersetCard_two_eq {m : ℕ} (F : Fin m → Fin m → ℝ) :
    (∑ S : Set.powersetCard (Fin m) 2,
        F (Set.powersetCard.ofFinEmbEquiv.symm S 0) (Set.powersetCard.ofFinEmbEquiv.symm S 1)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), F i j := by
  rw [← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]; simp only [Equiv.symm_apply_apply]
  let sP : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
  let eqv : (Fin 2 ↪o Fin m) ≃ sP :=
    { toFun := fun e ↦ ⟨(e 0, e 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      invFun := fun p ↦ OrderEmbedding.ofStrictMono ![p.1.1, p.1.2] fun a b hab ↦ by
        have hp := (Finset.mem_filter.mp p.2).2; fin_cases a <;> fin_cases b <;> simp_all
      left_inv := fun e ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp eqv.symm]
  have h1 : (∑ p : sP, F (eqv.symm p 0) (eqv.symm p 1)) = ∑ p : sP, F p.1.1 p.1.2 := rfl
  rw [h1, Finset.sum_coe_sort sP (fun p ↦ F p.1 p.2)]
  simp_rw [sP, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

private lemma sum_powersetCard_three_eq {m : ℕ} (G : Fin m → Fin m → Fin m → ℝ) :
    (∑ I : Set.powersetCard (Fin m) 3,
        G (Set.powersetCard.ofFinEmbEquiv.symm I 0) (Set.powersetCard.ofFinEmbEquiv.symm I 1)
          (Set.powersetCard.ofFinEmbEquiv.symm I 2)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (j < ·), G i j k := by
  rw [← Equiv.sum_comp Set.powersetCard.ofFinEmbEquiv]; simp only [Equiv.symm_apply_apply]
  let sT : Finset (Fin m × Fin m × Fin m) :=
    Finset.univ.filter fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2
  let eqv : (Fin 3 ↪o Fin m) ≃ sT :=
    { toFun := fun e ↦ ⟨(e 0, e 1, e 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      invFun := fun t ↦ OrderEmbedding.ofStrictMono ![t.1.1, t.1.2.1, t.1.2.2] fun a b hab ↦ by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp t.2).2
        fin_cases a <;> fin_cases b <;> simp_all [h1.trans h2]
      left_inv := fun e ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun t ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp eqv.symm]
  have h1 : (∑ t : sT, G (eqv.symm t 0) (eqv.symm t 1) (eqv.symm t 2)) =
      ∑ t : sT, G t.1.1 t.1.2.1 t.1.2.2 := rfl
  rw [h1, Finset.sum_coe_sort sT (fun t ↦ G t.1 t.2.1 t.2.2)]
  simp_rw [sT, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [hij]

private def stdAugmentedMatrix {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → Fin (m + 2) → ℝ := fun r ↦
  Fin.append (fun i : Fin m ↦ a i r) ![(![1, 0, 0] : Fin 3 → ℝ) r, (![0, 1, 0] : Fin 3 → ℝ) r]

private lemma colVec3_stdAugmentedMatrix_castAdd {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3))
    (i : Fin m) : colVec3 (stdAugmentedMatrix a) (Fin.castAdd 2 i) = a i := by
  ext r; simp [colVec3, stdAugmentedMatrix]
private lemma colVec3_stdAugmentedMatrix_last0 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    colVec3 (stdAugmentedMatrix a) (Fin.natAdd m 0) = WithLp.toLp 2 ![1, 0, 0] := by
  ext r; simp [colVec3, stdAugmentedMatrix]
private lemma colVec3_stdAugmentedMatrix_last1 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    colVec3 (stdAugmentedMatrix a) (Fin.natAdd m 1) = WithLp.toLp 2 ![0, 1, 0] := by
  ext r; simp [colVec3, stdAugmentedMatrix]

private lemma plucker_sums_stdAugmentedMatrix {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    let q := absPluckerMap 3 (m + 2) (TauCeti.plucker (stdAugmentedMatrix a))
    (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) = sumAbsDet3 a ∧
      (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) = ∑ i : Fin m, |a i 2| ∧
      (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) ∧
      (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T)) =
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|) := by
  intro q; refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [q, absPluckerMap_apply, pluckerIdxTriple_def, plucker_pluckerIdx3,
      colVec3_stdAugmentedMatrix_castAdd]
    rw [sum_powersetCard_three_eq (fun i j k ↦ |det3Cols (a i) (a j) (a k)|), sumAbsDet3_def]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [q, absPluckerMap_apply, pluckerIdxSingleLastTwo_def, plucker_pluckerIdx3,
      colVec3_stdAugmentedMatrix_castAdd, colVec3_stdAugmentedMatrix_last0,
      colVec3_stdAugmentedMatrix_last1, det3Cols_eq]; congr 1; simp
  · simp only [q, absPluckerMap_apply, pluckerIdxPairFirst_def, plucker_pluckerIdx3,
      colVec3_stdAugmentedMatrix_castAdd, colVec3_stdAugmentedMatrix_last0]
    rw [sum_powersetCard_two_eq (fun i j ↦ |det3Cols (a i) (a j) (WithLp.toLp 2 ![1, 0, 0])|)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [det3Cols_eq, det2Cols_eq]; congr 1; simp
  · simp only [q, absPluckerMap_apply, pluckerIdxPairSecond_def, plucker_pluckerIdx3,
      colVec3_stdAugmentedMatrix_castAdd, colVec3_stdAugmentedMatrix_last1]
    rw [sum_powersetCard_two_eq (fun i j ↦ |det3Cols (a i) (a j) (WithLp.toLp 2 ![0, 1, 0])|)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : det3Cols (a i) (a j) (WithLp.toLp 2 ![0, 1, 0]) =
        -(a i 0 * a j 2 - a j 0 * a i 2) := by simp only [det3Cols_eq]; simp; ring
    rw [hd, abs_neg, det2Cols_eq]

private lemma forall_det3_of_absGrassmannPlucker_bezout {m : ℕ}
    (hpl : ∀ q ∈ absGrassmannPlucker 3 (m + 2),
      (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) *
          (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) ≤
        (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) *
          (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T)))
    (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|) := by
  obtain ⟨h1, h2, h3, h4⟩ := plucker_sums_stdAugmentedMatrix a
  have hineq := hpl (absPluckerMap 3 (m + 2) (TauCeti.plucker (stdAugmentedMatrix a)))
    (mem_absGrassmannPlucker_iff.mpr ⟨stdAugmentedMatrix a, fun _ ↦ rfl⟩)
  rwa [h1, h2, h3, h4] at hineq

private lemma absGrassmannPlucker_bezout_of_forall_det3 {m : ℕ}
    (hdet : ∀ a : Fin m → EuclideanSpace ℝ (Fin 3),
      sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|))
    {q : Set.powersetCard (Fin (m + 2)) 3 → ℝ} (hq : q ∈ absGrassmannPlucker 3 (m + 2)) :
    (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) *
        (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) ≤
      (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) *
        (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T)) := by
  obtain ⟨A, hqA⟩ := mem_absGrassmannPlucker_iff.mp hq
  let u : EuclideanSpace ℝ (Fin 3) := colVec3 A (Fin.natAdd m 0)
  let w : EuclideanSpace ℝ (Fin 3) := colVec3 A (Fin.natAdd m 1)
  let nVec : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c : Fin 3 ↦ (![u, w, nVec] c) r
  have hPdet : P.det =
      (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by
    change det3Cols u w nVec = _; simp only [det3Cols_eq, nVec]; simp; ring
  by_cases hΔ : P.det = 0
  · have hsq₁ := sq_nonneg (u 1 * w 2 - u 2 * w 1)
    have hsq₂ := sq_nonneg (u 2 * w 0 - u 0 * w 2)
    have hsq₃ := sq_nonneg (u 0 * w 1 - u 1 * w 0)
    have hm₁ : u 1 * w 2 - u 2 * w 1 = 0 := by nlinarith
    have hm₂ : u 2 * w 0 - u 0 * w 2 = 0 := by nlinarith
    have hm₃ : u 0 * w 1 - u 1 * w 0 = 0 := by nlinarith
    have hzero_single : ∑ i : Fin m, q (pluckerIdxSingleLastTwo i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hqA, pluckerIdxSingleLastTwo_def, plucker_pluckerIdx3]
        refine abs_eq_zero.mpr ?_
        change det3Cols (colVec3 A (Fin.castAdd 2 i)) u w = 0
        simp only [det3Cols_eq]; linear_combination
          colVec3 A (Fin.castAdd 2 i) 0 * hm₁ + colVec3 A (Fin.castAdd 2 i) 1 * hm₂ +
            colVec3 A (Fin.castAdd 2 i) 2 * hm₃
    rw [hzero_single, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by rw [hqA]; exact abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ by rw [hqA]; exact abs_nonneg _)
  · let N : Matrix (Fin 3) (Fin 3) ℝ := P.det⁻¹ • P.adjugate
    have hNP : N * P = 1 := by
      dsimp [N]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
    have hNdet_ne : N.det ≠ 0 := fun h0 ↦ by
      have : (N * P).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
      rw [hNP, Matrix.det_one] at this; exact one_ne_zero this
    let A' : Fin 3 → Fin (m + 2) → ℝ := fun r ↦ ∑ k : Fin 3, N r k • A k
    let a' : Fin m → EuclideanSpace ℝ (Fin 3) := fun i ↦ colVec3 A' (Fin.castAdd 2 i)
    have hA'_eq : A' = stdAugmentedMatrix a' := by
      ext r t
      refine Fin.addCases (fun _ ↦ by simp [stdAugmentedMatrix, a', colVec3]) (fun c ↦ ?_) t
      fin_cases c
      · have hcol := congr_fun (congr_fun hNP r) 0; fin_cases r <;>
          simpa [Matrix.mul_apply, Matrix.one_apply, A', P, u, colVec3, stdAugmentedMatrix]
            using hcol
      · have hcol := congr_fun (congr_fun hNP r) 1; fin_cases r <;>
          simpa [Matrix.mul_apply, Matrix.one_apply, A', P, w, colVec3, stdAugmentedMatrix]
            using hcol
    have hscale : ∀ J : Set.powersetCard (Fin (m + 2)) 3,
        absPluckerMap 3 (m + 2) (TauCeti.plucker (stdAugmentedMatrix a')) J = |N.det| * q J :=
      fun J ↦ by rw [← hA'_eq, absPluckerMap_apply, TauCeti.plucker_sum_smul N A J, abs_mul, hqA J]
    obtain ⟨h1, h2, h3, h4⟩ := plucker_sums_stdAugmentedMatrix a'
    have hineq' := hdet a'
    rw [← h1, ← h2, ← h3, ← h4] at hineq'
    simp_rw [hscale, ← Finset.mul_sum] at hineq'
    have hpos : 0 < |N.det| * |N.det| := mul_pos (abs_pos.mpr hNdet_ne) (abs_pos.mpr hNdet_ne)
    nlinarith

/-- For every `m : ℕ` and every `q ∈ absGrassmannPlucker 3 (m + 2)`, the quadratic Bézout-type
Plücker inequality holds. -/
theorem absGrassmannPlucker_bezout_ineq {m : ℕ} {q : Set.powersetCard (Fin (m + 2)) 3 → ℝ}
    (hq : q ∈ absGrassmannPlucker 3 (m + 2)) :
    (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) *
        (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) ≤
      (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) *
        (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T)) :=
  absGrassmannPlucker_bezout_of_forall_det3 sumAbsDet3_mul_sum_abs_le hq

/-- For each fixed `m : ℕ`, validity of the quadratic Plücker inequality on all of
`absGrassmannPlucker 3 (m + 2)` is equivalent to validity of the `3 × m` determinant-minor
inequality on all `a : Fin m → EuclideanSpace ℝ (Fin 3)`. -/
theorem forall_absGrassmannPlucker_bezout_iff (m : ℕ) :
    (∀ q ∈ absGrassmannPlucker 3 (m + 2),
      (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) *
          (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) ≤
        (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) *
          (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T))) ↔
      ∀ a : Fin m → EuclideanSpace ℝ (Fin 3),
        sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
              |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
              |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|) :=
  ⟨forall_det3_of_absGrassmannPlucker_bezout, fun h _ hq ↦
    absGrassmannPlucker_bezout_of_forall_det3 h hq⟩

private def fourPartVectors (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  let z₄ : Fin 4 → ℝ := ![s₁, s₂, s₃, s₄]
  vec3OfRows (WithLp.toLp 2 fun i ↦ z₄ i * if i ∈ ({0, 1} : Finset (Fin 4)) then lam else lam')
    (WithLp.toLp 2 fun i ↦ z₄ i * if i ∈ ({0, 2} : Finset (Fin 4)) then mu else mu') z₄

private lemma fourPartVectors_sums {s₁ s₂ s₃ s₄ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃)
    (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    let a₄ := fourPartVectors s₁ s₂ s₃ s₄ lam lam' mu mu'
    sumAbsDet3 a₄ * (∑ i : Fin 4, |a₄ i 2|) = |lam - lam'| * |mu - mu'| *
        ((s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) * (s₁ + s₂ + s₃ + s₄)) ∧
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a₄ i 1) (a₄ i 2) (a₄ j 1) (a₄ j 2)|) *
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
          |det2Cols (a₄ i 0) (a₄ i 2) (a₄ j 0) (a₄ j 2)|) =
        |lam - lam'| * |mu - mu'| * ((s₁ + s₂) * (s₃ + s₄) * (s₁ + s₃) * (s₂ + s₄)) := by
  let z₄ : Fin 4 → ℝ := ![s₁, s₂, s₃, s₄]
  let E₄ : Finset (Fin 4) := {0, 1}; let F₄ : Finset (Fin 4) := {0, 2}
  let x₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ z₄ i * if i ∈ E₄ then lam else lam'
  let y₄ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i ↦ z₄ i * if i ∈ F₄ then mu else mu'
  have hx₄ : ∀ i : Fin 4, x₄ i = z₄ i * if i ∈ E₄ then lam else lam' := fun _ ↦ rfl
  have hy₄ : ∀ i : Fin 4, y₄ i = z₄ i * if i ∈ F₄ then mu else mu' := fun _ ↦ rfl
  have hp₁ : ∑ i ∈ E₄ ∩ F₄, |z₄ i| = s₁ := by
    rw [show E₄ ∩ F₄ = {0} by decide]; simp [z₄, abs_of_nonneg hs₁]
  have hp₂ : ∑ i ∈ E₄ ∩ F₄ᶜ, |z₄ i| = s₂ := by
    rw [show E₄ ∩ F₄ᶜ = {1} by decide]; simp [z₄, abs_of_nonneg hs₂]
  have hp₃ : ∑ i ∈ E₄ᶜ ∩ F₄, |z₄ i| = s₃ := by
    rw [show E₄ᶜ ∩ F₄ = {2} by decide]; simp [z₄, abs_of_nonneg hs₃]
  have hp₄ : ∑ i ∈ E₄ᶜ ∩ F₄ᶜ, |z₄ i| = s₄ := by
    rw [show E₄ᶜ ∩ F₄ᶜ = {3} by decide]; simp [z₄, abs_of_nonneg hs₄]
  have hE : ∑ i ∈ E₄, |z₄ i| = s₁ + s₂ := by simp [E₄, z₄, abs_of_nonneg hs₁, abs_of_nonneg hs₂]
  have hEc : ∑ i ∈ E₄ᶜ, |z₄ i| = s₃ + s₄ := by
    rw [show E₄ᶜ = {2, 3} by decide]; simp [z₄, abs_of_nonneg hs₃, abs_of_nonneg hs₄]
  have hF : ∑ i ∈ F₄, |z₄ i| = s₁ + s₃ := by simp [F₄, z₄, abs_of_nonneg hs₁, abs_of_nonneg hs₃]
  have hFc : ∑ i ∈ F₄ᶜ, |z₄ i| = s₂ + s₄ := by
    rw [show F₄ᶜ = {1, 3} by decide]; simp [z₄, abs_of_nonneg hs₂, abs_of_nonneg hs₄]
  intro a₄; have ha₄ : a₄ = vec3OfRows x₄ y₄ z₄ := rfl; refine ⟨?_, ?_⟩
  · rw [ha₄]; simpa only [vec3OfRows_apply_two, hp₁, hp₂, hp₃, hp₄] using
      sumAbsDet3_mul_eq_of_twoSlope z₄ E₄ F₄ lam lam' mu mu' hx₄ hy₄
  · have hr₁ : (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
        |det2Cols (y₄ i) (z₄ i) (y₄ j) (z₄ j)|) = |mu - mu'| * (s₁ + s₃) * (s₂ + s₄) := by
      rw [← hF, ← hFc]; simpa [det2Cols_eq, sumAbsSlopeDet_def] using
        sumAbsSlopeDet_eq_of_twoSlope z₄ F₄ mu mu' hy₄
    have hr₂ : (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
        |det2Cols (x₄ i) (z₄ i) (x₄ j) (z₄ j)|) = |lam - lam'| * (s₁ + s₂) * (s₃ + s₄) := by
      rw [← hE, ← hEc]; simpa [det2Cols_eq, sumAbsSlopeDet_def] using
        sumAbsSlopeDet_eq_of_twoSlope z₄ E₄ lam lam' hx₄
    simp only [ha₄, vec3OfRows_apply_zero, vec3OfRows_apply_one, vec3OfRows_apply_two, hr₁, hr₂]
    ring

/-- Validity of the quadratic Plücker inequality on `absGrassmannPlucker 3 6` (`m = 4`) implies its
validity on `absGrassmannPlucker 3 (m + 2)` for every `m : ℕ`, via the two-slope four-part
reduction. -/
theorem absGrassmannPlucker_four_imp_all
    (h4 : ∀ q ∈ absGrassmannPlucker 3 6,
      (∑ I : Set.powersetCard (Fin 4) 3, q (pluckerIdxTriple I)) *
          (∑ i : Fin 4, q (pluckerIdxSingleLastTwo i)) ≤
        (∑ S : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairFirst S)) *
          (∑ T : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairSecond T)))
    (m : ℕ) {q : Set.powersetCard (Fin (m + 2)) 3 → ℝ} (hq : q ∈ absGrassmannPlucker 3 (m + 2)) :
    (∑ I : Set.powersetCard (Fin m) 3, q (pluckerIdxTriple I)) *
        (∑ i : Fin m, q (pluckerIdxSingleLastTwo i)) ≤
      (∑ S : Set.powersetCard (Fin m) 2, q (pluckerIdxPairFirst S)) *
        (∑ T : Set.powersetCard (Fin m) 2, q (pluckerIdxPairSecond T)) := by
  have hdet4 := forall_det3_of_absGrassmannPlucker_bezout h4
  refine absGrassmannPlucker_bezout_of_forall_det3 (sumAbsDet3_mul_le_of_four_part ?_) hq
  intro s₁ s₂ s₃ s₄ hs₁ hs₂ hs₃ hs₄ lam lam' mu mu'
  obtain ⟨hl, hr⟩ := fourPartVectors_sums hs₁ hs₂ hs₃ hs₄ lam lam' mu mu'
  linarith [hdet4 (fourPartVectors s₁ s₂ s₃ s₄ lam lam' mu mu')]

private lemma plucker_six_sum_expansions (q : Set.powersetCard (Fin 6) 3 → ℝ) :
    (∑ I : Set.powersetCard (Fin 4) 3, q (pluckerIdxTriple I)) =
      q (pluckerIdx36 1 2 3) + q (pluckerIdx36 0 2 3) + q (pluckerIdx36 0 1 3) +
      q (pluckerIdx36 0 1 2) ∧
    (∑ i : Fin 4, q (pluckerIdxSingleLastTwo i)) =
      q (pluckerIdx36 0 4 5) + q (pluckerIdx36 1 4 5) + q (pluckerIdx36 2 4 5) +
      q (pluckerIdx36 3 4 5) ∧
    (∑ S : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairFirst S)) =
      q (pluckerIdx36 0 1 4) + q (pluckerIdx36 0 2 4) + q (pluckerIdx36 0 3 4) +
      q (pluckerIdx36 1 2 4) + q (pluckerIdx36 1 3 4) + q (pluckerIdx36 2 3 4) ∧
    (∑ T : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairSecond T)) =
      q (pluckerIdx36 0 1 5) + q (pluckerIdx36 0 2 5) + q (pluckerIdx36 0 3 5) +
      q (pluckerIdx36 1 2 5) + q (pluckerIdx36 1 3 5) + q (pluckerIdx36 2 3 5) := by
  have hc0 : Fin.castAdd 2 (0 : Fin 4) = 0 := rfl; have hc1 : Fin.castAdd 2 (1 : Fin 4) = 1 := rfl
  have hc2 : Fin.castAdd 2 (2 : Fin 4) = 2 := rfl; have hc3 : Fin.castAdd 2 (3 : Fin 4) = 3 := rfl
  have hn0 : Fin.natAdd 4 (0 : Fin 2) = 4 := rfl; have hn1 : Fin.natAdd 4 (1 : Fin 2) = 5 := rfl
  have hlt : ((0 : Fin 4) < 1) ∧ ((0 : Fin 4) < 2) ∧ ((0 : Fin 4) < 3) ∧ ((1 : Fin 4) < 2) ∧
      ((1 : Fin 4) < 3) ∧ ((2 : Fin 4) < 3) ∧ ¬((0 : Fin 4) < 0) ∧ ¬((1 : Fin 4) < 0) ∧
      ¬((1 : Fin 4) < 1) ∧ ¬((2 : Fin 4) < 0) ∧ ¬((2 : Fin 4) < 1) ∧ ¬((2 : Fin 4) < 2) ∧
      ¬((3 : Fin 4) < 0) ∧ ¬((3 : Fin 4) < 1) ∧ ¬((3 : Fin 4) < 2) ∧ ¬((3 : Fin 4) < 3) := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · let G : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k ↦
      if hij : i < j then if hjk : j < k then q (pluckerIdx3 (Fin.castAdd 2 i) (Fin.castAdd 2 j)
        (Fin.castAdd 2 k) (show i < j from hij) (show j < k from hjk)) else 0 else 0
    have hG : ∀ I : Set.powersetCard (Fin 4) 3, q (pluckerIdxTriple I) =
        G (Set.powersetCard.ofFinEmbEquiv.symm I 0) (Set.powersetCard.ofFinEmbEquiv.symm I 1)
          (Set.powersetCard.ofFinEmbEquiv.symm I 2) := fun I ↦ by
      set e := Set.powersetCard.ofFinEmbEquiv.symm I; rw [pluckerIdxTriple_def]; dsimp only [G]
      rw [dite_eq_left (e.lt_iff_lt.mpr (by decide)), dite_eq_left (e.lt_iff_lt.mpr (by decide))]
    simp_rw [hG, sum_powersetCard_three_eq G]
    simp only [Fin.sum_univ_four, Finset.sum_filter, Fin.isValue, G, hlt, ↓reduceIte, ↓reduceDIte,
      hc0, hc1, hc2, hc3, pluckerIdx36_def]; ring
  · simp only [Fin.sum_univ_four, Fin.isValue, pluckerIdxSingleLastTwo_def,
      hc0, hc1, hc2, hc3, hn0, hn1, pluckerIdx36_def]
  · let F₁ : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if hij : i < j then q (pluckerIdx3 (Fin.castAdd 2 i) (Fin.castAdd 2 j)
        (Fin.natAdd 4 (0 : Fin 2)) (show i < j from hij) (by simp [Fin.lt_def])) else 0
    have hF₁ : ∀ S : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairFirst S) =
        F₁ (Set.powersetCard.ofFinEmbEquiv.symm S 0)
          (Set.powersetCard.ofFinEmbEquiv.symm S 1) := fun S ↦ by
      set e := Set.powersetCard.ofFinEmbEquiv.symm S
      rw [pluckerIdxPairFirst_def]; dsimp only [F₁]; rw [dite_eq_left (e.lt_iff_lt.mpr (by decide))]
    simp_rw [hF₁, sum_powersetCard_two_eq F₁]
    simp only [Fin.sum_univ_four, Finset.sum_filter, Fin.isValue, F₁, hlt, ↓reduceIte, ↓reduceDIte,
      hc0, hc1, hc2, hc3, hn0, pluckerIdx36_def]; ring
  · let F₂ : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if hij : i < j then q (pluckerIdx3 (Fin.castAdd 2 i) (Fin.castAdd 2 j)
        (Fin.natAdd 4 (1 : Fin 2)) (show i < j from hij) (by simp [Fin.lt_def]; omega)) else 0
    have hF₂ : ∀ T : Set.powersetCard (Fin 4) 2, q (pluckerIdxPairSecond T) =
        F₂ (Set.powersetCard.ofFinEmbEquiv.symm T 0)
          (Set.powersetCard.ofFinEmbEquiv.symm T 1) := fun T ↦ by
      set e := Set.powersetCard.ofFinEmbEquiv.symm T; rw [pluckerIdxPairSecond_def]; dsimp only [F₂]
      rw [dite_eq_left (e.lt_iff_lt.mpr (by decide))]
    simp_rw [hF₂, sum_powersetCard_two_eq F₂]
    simp only [Fin.sum_univ_four, Finset.sum_filter, Fin.isValue, F₂, hlt, ↓reduceIte, ↓reduceDIte,
      hc0, hc1, hc2, hc3, hn1, pluckerIdx36_def]; ring

/-- Explicit `20`-coordinate Bézout-type inequality on `absGrassmannPlucker 3 6` (`Abs(Gr(3, 6))`):
`(q₁₂₃ + q₀₂₃ + q₀₁₃ + q₀₁₂)(q₀₄₅ + q₁₄₅ + q₂₄₅ + q₃₄₅) ≤
 (q₀₁₄ + q₀₂₄ + q₀₃₄ + q₁₂₄ + q₁₃₄ + q₂₃₄)(q₀₁₅ + q₀₂₅ + q₀₃₅ + q₁₂₅ + q₁₃₅ + q₂₃₅)`
in `0`-indexed coordinates on `Fin 6`. -/
theorem absGrassmannPlucker_six_bezout_ineq {q : Set.powersetCard (Fin 6) 3 → ℝ}
    (hq : q ∈ absGrassmannPlucker 3 6) :
    (q (pluckerIdx36 1 2 3) + q (pluckerIdx36 0 2 3) + q (pluckerIdx36 0 1 3) +
      q (pluckerIdx36 0 1 2)) *
    (q (pluckerIdx36 0 4 5) + q (pluckerIdx36 1 4 5) + q (pluckerIdx36 2 4 5) +
      q (pluckerIdx36 3 4 5)) ≤
    (q (pluckerIdx36 0 1 4) + q (pluckerIdx36 0 2 4) + q (pluckerIdx36 0 3 4) +
      q (pluckerIdx36 1 2 4) + q (pluckerIdx36 1 3 4) + q (pluckerIdx36 2 3 4)) *
    (q (pluckerIdx36 0 1 5) + q (pluckerIdx36 0 2 5) + q (pluckerIdx36 0 3 5) +
      q (pluckerIdx36 1 2 5) + q (pluckerIdx36 1 3 5) + q (pluckerIdx36 2 3 5)) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := plucker_six_sum_expansions q
  rw [← e₁, ← e₂, ← e₃, ← e₄]; exact absGrassmannPlucker_bezout_ineq hq

/-- Non-degenerate sharpness witness in `absGrassmannPlucker 3 6` (`s₁ = s₂ = s₃ = s₄ = 1`) for
which both sides of `absGrassmannPlucker_six_bezout_ineq` are strictly positive and equal. -/
theorem exists_absGrassmannPlucker_six_bezout_eq_pos :
    ∃ q ∈ absGrassmannPlucker 3 6,
      0 < (q (pluckerIdx36 1 2 3) + q (pluckerIdx36 0 2 3) + q (pluckerIdx36 0 1 3) +
            q (pluckerIdx36 0 1 2)) *
          (q (pluckerIdx36 0 4 5) + q (pluckerIdx36 1 4 5) + q (pluckerIdx36 2 4 5) +
            q (pluckerIdx36 3 4 5)) ∧
      (q (pluckerIdx36 1 2 3) + q (pluckerIdx36 0 2 3) + q (pluckerIdx36 0 1 3) +
        q (pluckerIdx36 0 1 2)) *
      (q (pluckerIdx36 0 4 5) + q (pluckerIdx36 1 4 5) + q (pluckerIdx36 2 4 5) +
        q (pluckerIdx36 3 4 5)) =
      (q (pluckerIdx36 0 1 4) + q (pluckerIdx36 0 2 4) + q (pluckerIdx36 0 3 4) +
        q (pluckerIdx36 1 2 4) + q (pluckerIdx36 1 3 4) + q (pluckerIdx36 2 3 4)) *
      (q (pluckerIdx36 0 1 5) + q (pluckerIdx36 0 2 5) + q (pluckerIdx36 0 3 5) +
        q (pluckerIdx36 1 2 5) + q (pluckerIdx36 1 3 5) + q (pluckerIdx36 2 3 5)) := by
  let a₄ := fourPartVectors 1 1 1 1 1 0 1 0
  let q := absPluckerMap 3 6 (TauCeti.plucker (stdAugmentedMatrix a₄))
  refine ⟨q, mem_absGrassmannPlucker_iff.mpr ⟨stdAugmentedMatrix a₄, fun _ ↦ rfl⟩, ?_⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := plucker_six_sum_expansions q
  obtain ⟨h1, h2, h3, h4⟩ := plucker_sums_stdAugmentedMatrix a₄
  obtain ⟨hl, hr⟩ := fourPartVectors_sums zero_le_one zero_le_one zero_le_one zero_le_one 1 0 1 0
  rw [← e₁, ← e₂, ← e₃, ← e₄, h1, h2, h3, h4, hl, hr]; norm_num

end Papers.arxiv_2409_18928
