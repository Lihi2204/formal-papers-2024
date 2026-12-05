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

public import PaperLib.Geometry.Convex.MixedVolume.Basic
public import PaperLib.Geometry.Convex.Zonoid.AffineZonoid
public import PaperLib.Geometry.Convex.Zonoid.MixedVolume
public import Papers.arxiv_2409_18928.DeterminantInequality
public import Papers.arxiv_2409_18928.GeneralConvexComparison

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Bézout-Type Mixed-Volume Inequality for Three-Dimensional Zonoids

This module formalizes the three-dimensional mixed-volume properties `(P1)`–`(P8)`, the Bézout-type
inequality with sharp constant `3 / 2` for affine zonoids in `ℝ^3`, its equivalence with the
`3 × m` determinant-minor inequality, the strict containment of zonoid volume polynomials inside
general volume polynomials, and the four-segment equality and sharpness analysis
(`arxiv-2409.18928`):

1. **Mixed-volume properties `(P1)`–`(P8)`**: `mixedVolume3_perm`,
   `mixedVolume3_finset_sum_smul_left` (`_mid`, `_right`),
   `not_forall_mixedVolume3_sum_smul_unscaled`, `mixedVolume3_map` (`_map_linearMap`),
   `mixedVolume3_eq_zero_of_parallel_segments_12` (`_13`, `_23`), `mixedVolume3_vadd`,
   `continuous_mixedVolume3` (`_left`, `_mid`, `_right`), and `mixedVolume3_segment_origin`.
2. **Zonotope evaluations, main inequality, and equivalence**: `mixedVolume3_zonotope_self`,
   `_e1_e2`, `_self_e1`, `_self_e2`, `zonoid_bezout_of_det3_ineq`, `mixedVolume3_zonoid_bezout`,
   `mixedVolume_set_zonoid_bezout`, and `zonoid_bezout_iff_det3_ineq`.
3. **Strict containment of zonoid volume polynomials**: `zonoidVolumePolynomials`,
   `convexBodyVolumePolynomials`, and `zonoidVolumePolynomials_ssubset_convexBodyVolumePolynomials`.
4. **Four-segment zonotopes, `s₁ s₄ = s₂ s₃` equality, 4-segment reduction, and sharpness**:
   `fourSegmentZonotope`, `mixedVolume3_fourSegmentZonotope_eq_iff`,
   `zonoid_bezout_of_four_segments`, `unitCube3`, `exists_fullDim_zonoids_bezout_pos`,
   `exists_fourSegmentZonotope_bezout_eq_pos`, and `zonoid_bezout_const_iff`.

## Main declarations

- `Papers.arxiv_2409_18928.mixedVolume3_perm`,
  `Papers.arxiv_2409_18928.mixedVolume3_finset_sum_smul_left`,
  `Papers.arxiv_2409_18928.not_forall_mixedVolume3_sum_smul_unscaled`,
  `Papers.arxiv_2409_18928.mixedVolume3_map`, `Papers.arxiv_2409_18928.mixedVolume3_vadd`,
  `Papers.arxiv_2409_18928.continuous_mixedVolume3`,
  `Papers.arxiv_2409_18928.mixedVolume3_segment_origin`.
- `Papers.arxiv_2409_18928.zonoid_bezout_of_det3_ineq`,
  `Papers.arxiv_2409_18928.mixedVolume3_zonoid_bezout`,
  `Papers.arxiv_2409_18928.mixedVolume_set_zonoid_bezout`,
  `Papers.arxiv_2409_18928.zonoid_bezout_iff_det3_ineq`.
- `Papers.arxiv_2409_18928.zonoidVolumePolynomials`,
  `Papers.arxiv_2409_18928.convexBodyVolumePolynomials`,
  `Papers.arxiv_2409_18928.zonoidVolumePolynomials_ssubset_convexBodyVolumePolynomials`.
- `Papers.arxiv_2409_18928.fourSegmentZonotope`,
  `Papers.arxiv_2409_18928.mixedVolume3_fourSegmentZonotope_eq_iff`,
  `Papers.arxiv_2409_18928.zonoid_bezout_of_four_segments`,
  `Papers.arxiv_2409_18928.zonoid_bezout_const_iff`.

## Source correspondence

Source: `3_zonoids_dim_3.tex`.
- Lines 317–322 (`\label{main:thm}`, `\eqref{the:ineq}`): `mixedVolume3_zonoid_bezout`,
  `mixedVolume_set_zonoid_bezout`.
- Line 331: `zonoidVolumePolynomials`, `convexBodyVolumePolynomials`,
  `zonoidVolumePolynomials_ssubset_convexBodyVolumePolynomials`.
- Lines 346–359 (`(P1)`–`(P8)`): Section 1 declarations.
- Lines 360–362: `mixedVolume3_zonotope_*`, `zonoid_bezout_of_det3_ineq`,
  `zonoid_bezout_iff_det3_ineq`.
- Lines 511–513: Section 4 declarations.

## Formalization Notes

- Line 349 (`(P2)`) omits `\alpha_i` on the RHS (`\sum_{i=1}^m \V(A_i, B, C)` instead of
  `\sum_{i=1}^m \alpha_i \V(A_i, B, C)`); corrected in `mixedVolume3_finset_sum_smul_left` and
  refuted literally in `not_forall_mixedVolume3_sum_smul_unscaled`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2409_18928

/-! ### Section 1: Three-dimensional mixed-volume properties `(P1)`–`(P8)` -/

section MixedVolume3Properties

/-- `(P1)`: `ConvexBody.mixedVolume` in `ℝ^3` is invariant under every `σ : Equiv.Perm (Fin 3)`. -/
theorem mixedVolume3_perm
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) (σ : Equiv.Perm (Fin 3)) :
    ConvexBody.mixedVolume (A ∘ σ) = ConvexBody.mixedVolume A :=
  ConvexBody.mixedVolume_comp_perm A σ

private lemma mixedVolume3_zero_left (B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 0 B C = 0 := by
  have h := ConvexBody.mixedVolume_update_zero ![0, B, C] 0
  have hupd : Function.update ![0, B, C] 0 0 = ![0, B, C] := by funext i; fin_cases i <;> rfl
  rwa [hupd, ← mixedVolume3_def] at h

/-- `(P2)` (first slot): finite nonnegative Minkowski-linearity in the first argument. -/
theorem mixedVolume3_finset_sum_smul_left {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i) (A : ι → ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (∑ i ∈ s, α i • A i) B C = ∑ i ∈ s, α i * mixedVolume3 (A i) B C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedVolume3_zero_left]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, mixedVolume3_add_left,
      mixedVolume3_smul_left (hα j (Finset.mem_insert_self j t)),
      ih (fun i hi ↦ hα i (Finset.mem_insert_of_mem hi))]

/-- `(P2)` (second slot): finite nonnegative Minkowski-linearity in the second argument. -/
theorem mixedVolume3_finset_sum_smul_mid {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i) (A : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (B : ι → ConvexBody (EuclideanSpace ℝ (Fin 3))) (C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A (∑ i ∈ s, α i • B i) C = ∑ i ∈ s, α i * mixedVolume3 A (B i) C := by
  rw [mixedVolume3_comm_12 (∑ i ∈ s, α i • B i) A C,
    mixedVolume3_finset_sum_smul_left s α hα B A C]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mixedVolume3_comm_12 A (B i) C]

/-- `(P2)` (third slot): finite nonnegative Minkowski-linearity in the third argument. -/
theorem mixedVolume3_finset_sum_smul_right {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (hα : ∀ i ∈ s, 0 ≤ α i) (A B : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (C : ι → ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B (∑ i ∈ s, α i • C i) = ∑ i ∈ s, α i * mixedVolume3 A B (C i) := by
  rw [mixedVolume3_comm_13 (∑ i ∈ s, α i • C i) B A,
    mixedVolume3_finset_sum_smul_left s α hα C B A]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mixedVolume3_comm_13 A B (C i)]

private lemma mixedVolume3_finset_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → ConvexBody (EuclideanSpace ℝ (Fin 3))) (B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (∑ i ∈ s, A i) B C = ∑ i ∈ s, mixedVolume3 (A i) B C := by
  simpa [one_smul] using
    mixedVolume3_finset_sum_smul_left s (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) A B C
private lemma mixedVolume3_finset_sum_mid {ι : Type*} (s : Finset ι)
    (A : ConvexBody (EuclideanSpace ℝ (Fin 3))) (B : ι → ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A (∑ i ∈ s, B i) C = ∑ i ∈ s, mixedVolume3 A (B i) C := by
  simpa [one_smul] using
    mixedVolume3_finset_sum_smul_mid s (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) A B C
private lemma mixedVolume3_finset_sum_right {ι : Type*} (s : Finset ι)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin 3))) (C : ι → ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B (∑ i ∈ s, C i) = ∑ i ∈ s, mixedVolume3 A B (C i) := by
  simpa [one_smul] using
    mixedVolume3_finset_sum_smul_right s (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) A B C

/-- Counterexample refuting the unscaled clerical slip in `(P2)` even for `1 ≤ m` and `α i ≥ 0`. -/
theorem not_forall_mixedVolume3_sum_smul_unscaled :
    ¬ (∀ (m : ℕ), 1 ≤ m → ∀ (α : Fin m → ℝ), (∀ i, 0 ≤ α i) →
        ∀ (A : Fin m → ConvexBody (EuclideanSpace ℝ (Fin 3)))
          (B C : ConvexBody (EuclideanSpace ℝ (Fin 3))),
          mixedVolume3 (∑ i : Fin m, α i • A i) B C = ∑ i : Fin m, mixedVolume3 (A i) B C) := by
  intro hall
  have h := hall 1 (by decide) (fun _ ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
    (fun _ ↦ squarePyramid) squarePyramid squarePyramid
  rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    mixedVolume3_smul_left (by norm_num : (0 : ℝ) ≤ 2), mixedVolume3_squarePyramid_aaa] at h
  norm_num at h

/-- `(P4)` (`ContinuousLinearMap`): `mixedVolume3` scales by `|LinearMap.det T.toLinearMap|`. -/
theorem mixedVolume3_map (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (A.map T) (B.map T) (C.map T) =
      |LinearMap.det T.toLinearMap| * mixedVolume3 A B C := by
  have h : (![A.map T, B.map T, C.map T] : Fin 3 → _) = fun i ↦ (![A, B, C] i).map T := by
    funext i; fin_cases i <;> rfl
  rw [mixedVolume3_def, mixedVolume3_def, h, ConvexBody.mixedVolume_map]

/-- `(P4)` (`LinearMap` form): `mixedVolume3` scales by `|LinearMap.det φ|`. -/
theorem mixedVolume3_map_linearMap (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (A.map φ.toContinuousLinearMap) (B.map φ.toContinuousLinearMap)
        (C.map φ.toContinuousLinearMap) =
      |LinearMap.det φ| * mixedVolume3 A B C := by
  simpa using mixedVolume3_map φ.toContinuousLinearMap A B C

/-- `(P5)` (slots `1` and `2`): `mixedVolume3 A B C = 0` when `A` and `B` are parallel segments. -/
theorem mixedVolume3_eq_zero_of_parallel_segments_12
    {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))} {w p q : EuclideanSpace ℝ (Fin 3)} {la lb : ℝ}
    (hA : A = ConvexBody.segment p (p + la • w)) (hB : B = ConvexBody.segment q (q + lb • w)) :
    mixedVolume3 A B C = 0 :=
  mixedVolume3_def A B C ▸ ConvexBody.mixedVolume_eq_zero_of_parallel_segments ![A, B, C]
    (a := 0) (b := 1) (by decide) hA hB

/-- `(P5)` (slots `1` and `3`): `mixedVolume3 A B C = 0` when `A` and `C` are parallel segments. -/
theorem mixedVolume3_eq_zero_of_parallel_segments_13
    {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))} {w p q : EuclideanSpace ℝ (Fin 3)} {la lc : ℝ}
    (hA : A = ConvexBody.segment p (p + la • w)) (hC : C = ConvexBody.segment q (q + lc • w)) :
    mixedVolume3 A B C = 0 :=
  mixedVolume3_def A B C ▸ ConvexBody.mixedVolume_eq_zero_of_parallel_segments ![A, B, C]
    (a := 0) (b := 2) (by decide) hA hC

/-- `(P5)` (slots `2` and `3`): `mixedVolume3 A B C = 0` when `B` and `C` are parallel segments. -/
theorem mixedVolume3_eq_zero_of_parallel_segments_23
    {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))} {w p q : EuclideanSpace ℝ (Fin 3)} {lb lc : ℝ}
    (hB : B = ConvexBody.segment p (p + lb • w)) (hC : C = ConvexBody.segment q (q + lc • w)) :
    mixedVolume3 A B C = 0 :=
  mixedVolume3_def A B C ▸ ConvexBody.mixedVolume_eq_zero_of_parallel_segments ![A, B, C]
    (a := 1) (b := 2) (by decide) hB hC

/-- `(P6)`: `mixedVolume3` is invariant under independent translations of `A`, `B`, and `C`. -/
theorem mixedVolume3_vadd (u v w : EuclideanSpace ℝ (Fin 3))
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (u +ᵥ A) (v +ᵥ B) (w +ᵥ C) = mixedVolume3 A B C := by
  have h : (![u +ᵥ A, v +ᵥ B, w +ᵥ C] : Fin 3 → _) =
      fun i ↦ (![u, v, w] i) +ᵥ (![A, B, C] i) := by funext i; fin_cases i <;> rfl
  rw [mixedVolume3_def, mixedVolume3_def, h, ConvexBody.mixedVolume_vadd]

/-- `(P7)` (joint): `mixedVolume3` is jointly continuous in the Hausdorff metric. -/
theorem continuous_mixedVolume3 :
    Continuous (fun p : ConvexBody (EuclideanSpace ℝ (Fin 3)) ×
        ConvexBody (EuclideanSpace ℝ (Fin 3)) × ConvexBody (EuclideanSpace ℝ (Fin 3)) ↦
      mixedVolume3 p.1 p.2.1 p.2.2) := by
  let tup : ConvexBody (EuclideanSpace ℝ (Fin 3)) × ConvexBody (EuclideanSpace ℝ (Fin 3)) ×
      ConvexBody (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3)) :=
    fun p i ↦ if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
  have htup : Continuous tup := continuous_pi fun i ↦ by fin_cases i <;> dsimp [tup] <;> fun_prop
  have heq : (fun p : ConvexBody _ × ConvexBody _ × ConvexBody _ ↦ mixedVolume3 p.1 p.2.1 p.2.2) =
      ConvexBody.mixedVolume ∘ tup := by
    funext p; rw [Function.comp_apply, mixedVolume3_def]; congr 1; funext i; fin_cases i <;> rfl
  exact heq ▸ ConvexBody.continuous_mixedVolume.comp htup

/-- `(P7)` (first slot): `mixedVolume3` is continuous in its first argument. -/
theorem continuous_mixedVolume3_left (B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    Continuous (fun A ↦ mixedVolume3 A B C) :=
  continuous_mixedVolume3.comp (Continuous.prodMk continuous_id (continuous_const (y := (B, C))))

/-- `(P7)` (second slot): `mixedVolume3` is continuous in its second argument. -/
theorem continuous_mixedVolume3_mid (A C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    Continuous (fun B ↦ mixedVolume3 A B C) :=
  continuous_mixedVolume3.comp
    (Continuous.prodMk continuous_const (Continuous.prodMk continuous_id continuous_const))

/-- `(P7)` (third slot): `mixedVolume3` is continuous in its third argument. -/
theorem continuous_mixedVolume3_right (A B : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    Continuous (fun C ↦ mixedVolume3 A B C) :=
  continuous_mixedVolume3.comp
    (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))

private lemma det_colMatrix_eq_det3Cols (a b c : EuclideanSpace ℝ (Fin 3)) :
    (ConvexBody.colMatrix ![a, b, c]).det = det3Cols a b c := by
  rw [ConvexBody.colMatrix_def, det3Cols_def]

/-- `(P8)` (`1 / 6` form): `V([0, a], [0, b], [0, c]) = (1 / 6) * |det3Cols a b c|`. -/
theorem mixedVolume3_segment_origin (a b c : EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.segment 0 a) (ConvexBody.segment 0 b) (ConvexBody.segment 0 c) =
      (1 / 6 : ℝ) * |det3Cols a b c| := by
  have h : (![ConvexBody.segment 0 a, ConvexBody.segment 0 b, ConvexBody.segment 0 c] :
      Fin 3 → _) = fun i ↦ ConvexBody.segment 0 (![a, b, c] i) := by funext i; fin_cases i <;> rfl
  rw [mixedVolume3_def, h, ConvexBody.mixedVolume_segment_origin, det_colMatrix_eq_det3Cols]
  norm_num [Nat.factorial]

/-- `(P8)` (`(3!)⁻¹` form): `V([0, a], [0, b], [0, c]) = (3!)⁻¹ * |det3Cols a b c|`. -/
theorem mixedVolume3_segment_origin_factorial (a b c : EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.segment 0 a) (ConvexBody.segment 0 b) (ConvexBody.segment 0 c) =
      (Nat.factorial 3 : ℝ)⁻¹ * |det3Cols a b c| := by
  rw [mixedVolume3_segment_origin]; norm_num [Nat.factorial]
end MixedVolume3Properties

/-! ### Section 2: Zonotope mixed-volume evaluations, main theorem, and equivalence -/

section ZonoidBezoutMain

private lemma unitSegmentE1_eq_segment : unitSegmentE1 = ConvexBody.segment 0 (stdBasis3 0) :=
  ConvexBody.ext (by rw [coe_unitSegmentE1, ConvexBody.coe_segment])
private lemma unitSegmentE2_eq_segment : unitSegmentE2 = ConvexBody.segment 0 (stdBasis3 1) :=
  ConvexBody.ext (by rw [coe_unitSegmentE2, ConvexBody.coe_segment])

/-- `unitSegmentE1` is an affine zonoid in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isZonoid_unitSegmentE1 : unitSegmentE1.IsAffineZonoid :=
  unitSegmentE1_eq_segment ▸ ConvexBody.isAffineZonoid_segment 0 (stdBasis3 0)

/-- `unitSegmentE2` is an affine zonoid in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isZonoid_unitSegmentE2 : unitSegmentE2.IsAffineZonoid :=
  unitSegmentE2_eq_segment ▸ ConvexBody.isAffineZonoid_segment 0 (stdBasis3 1)

/-- Diagonal mixed volume of an `m`-generator zonotope in `ℝ^3`: `V(Z, Z, Z) = sumAbsDet3 a`. -/
theorem mixedVolume3_zonotope_self {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.zonotope Finset.univ a) (ConvexBody.zonotope Finset.univ a)
        (ConvexBody.zonotope Finset.univ a) = sumAbsDet3 a := by
  rw [mixedVolume3_self, ConvexBody.volume_zonotope_fin_three, sumAbsDet3_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [det_colMatrix_eq_det3Cols]

/-- Mixed volume `V(Z, [0, e₁], [0, e₂]) = (1 / 6) * ∑ i, |a_i 2|` for an `m`-generator zonotope. -/
theorem mixedVolume3_zonotope_e1_e2 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.zonotope Finset.univ a) unitSegmentE1 unitSegmentE2 =
      (1 / 6 : ℝ) * ∑ i : Fin m, |a i 2| := by
  rw [ConvexBody.zonotope_eq_sum_segment, mixedVolume3_finset_sum_left, unitSegmentE1_eq_segment,
    unitSegmentE2_eq_segment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mixedVolume3_segment_origin]; congr 2; simp [det3Cols_eq, stdBasis3_apply]

private lemma sum_pairs_symm_diag_zero {m : ℕ} (f : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
      2 * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hsplit : ∀ i j : Fin m,
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp [hdiag]
    · rw [ite_eq_right hji.not_gt, ite_eq_left hji, zero_add, hsym]
  have hcongr : (∑ i : Fin m, ∑ j : Fin m, f i j) =
      ∑ i : Fin m, ∑ j : Fin m, ((if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hcongr]; simp_rw [Finset.sum_add_distrib]
  have hcomm : (∑ i : Fin m, ∑ j : Fin m, if j < i then f j i else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0 := Finset.sum_comm
  rw [hcomm, ← two_mul]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm

private lemma mixedVolume3_zonotope_self_segment {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.zonotope Finset.univ a) (ConvexBody.zonotope Finset.univ a)
        (ConvexBody.segment 0 u) =
      (1 / 3 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), |det3Cols (a i) (a j) u| := by
  rw [ConvexBody.zonotope_eq_sum_segment, mixedVolume3_finset_sum_left]
  simp_rw [mixedVolume3_finset_sum_mid, mixedVolume3_segment_origin, ← Finset.mul_sum]
  rw [sum_pairs_symm_diag_zero (fun i j ↦ |det3Cols (a i) (a j) u|)
    (fun i j ↦ by
      rw [show det3Cols (a j) (a i) u = -det3Cols (a i) (a j) u by simp only [det3Cols_eq]; ring,
        abs_neg])
    (fun i ↦ abs_eq_zero.mpr (by simp only [det3Cols_eq]; ring))]
  ring

/-- Mixed volume `V(Z, Z, [0, e₁])` in terms of `2 × 2` minors in rows `(1, 2)`. -/
theorem mixedVolume3_zonotope_self_e1 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.zonotope Finset.univ a) (ConvexBody.zonotope Finset.univ a)
        unitSegmentE1 =
      (1 / 3 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)| := by
  rw [unitSegmentE1_eq_segment, mixedVolume3_zonotope_self_segment]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; simp [det3Cols_eq, det2Cols_eq, stdBasis3_apply]

/-- Mixed volume `V(Z, Z, [0, e₂])` in terms of `2 × 2` minors in rows `(0, 2)`. -/
theorem mixedVolume3_zonotope_self_e2 {m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin 3)) :
    mixedVolume3 (ConvexBody.zonotope Finset.univ a) (ConvexBody.zonotope Finset.univ a)
        unitSegmentE2 =
      (1 / 3 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
        |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)| := by
  rw [unitSegmentE2_eq_segment, mixedVolume3_zonotope_self_segment]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show det3Cols (a i) (a j) (stdBasis3 1) = -det2Cols (a i 0) (a i 2) (a j 0) (a j 2) by
    simp [det3Cols_eq, det2Cols_eq, stdBasis3_apply]; ring, abs_neg]

private lemma exists_parallel_of_cross_eq_zero {b c : EuclideanSpace ℝ (Fin 3)}
    (hm₁ : b 1 * c 2 - b 2 * c 1 = 0) (hm₂ : b 2 * c 0 - b 0 * c 2 = 0)
    (hm₃ : b 0 * c 1 - b 1 * c 0 = 0) :
    ∃ (w : EuclideanSpace ℝ (Fin 3)) (lb lc : ℝ), b = lb • w ∧ c = lc • w := by
  by_cases hb : b = 0
  · exact ⟨c, 0, 1, by simp [hb], by simp⟩
  · obtain ⟨r, hbr⟩ : ∃ r : Fin 3, b r ≠ 0 := by
      by_contra! hall; exact hb (by ext r; simpa using hall r)
    refine ⟨b, 1, c r / b r, (one_smul ℝ b).symm, ?_⟩
    ext j; simp only [PiLp.smul_apply, smul_eq_mul]
    have hminor : b r * c j - c r * b j = 0 := by
      fin_cases r <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    field_simp [hbr]; linarith

/-- Reduction theorem: if the `3 × m` determinant-minor inequality holds for all generator families
`a : Fin m → EuclideanSpace ℝ (Fin 3)`, then the `3 / 2` Bézout inequality holds for all zonoids
`A, B, C` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem zonoid_bezout_of_det3_ineq
    (hdet : ∀ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 3)),
      sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
            |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|))
    {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hA : A.IsAffineZonoid) (hB : B.IsAffineZonoid) (hC : C.IsAffineZonoid) :
    mixedVolume3 A A A * mixedVolume3 A B C ≤
      (3 / 2 : ℝ) * mixedVolume3 A A B * mixedVolume3 A A C := by
  have hstep1 : ∀ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 3)),
      let Z := ConvexBody.zonotope Finset.univ a
      mixedVolume3 Z Z Z * mixedVolume3 Z unitSegmentE1 unitSegmentE2 ≤
        (3 / 2 : ℝ) * mixedVolume3 Z Z unitSegmentE1 * mixedVolume3 Z Z unitSegmentE2 := by
    intro m a Z; dsimp only [Z]
    rw [mixedVolume3_zonotope_self, mixedVolume3_zonotope_e1_e2, mixedVolume3_zonotope_self_e1,
      mixedVolume3_zonotope_self_e2]
    linarith [hdet m a]
  have hstep2 : ∀ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 3))
      (b c : EuclideanSpace ℝ (Fin 3)),
      let Z := ConvexBody.zonotope Finset.univ a
      mixedVolume3 Z Z Z * mixedVolume3 Z (ConvexBody.segment 0 b) (ConvexBody.segment 0 c) ≤
        (3 / 2 : ℝ) * mixedVolume3 Z Z (ConvexBody.segment 0 b) *
          mixedVolume3 Z Z (ConvexBody.segment 0 c) := by
    intro m a b c Z
    let nVec : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![b 1 * c 2 - b 2 * c 1, b 2 * c 0 - b 0 * c 2, b 0 * c 1 - b 1 * c 0]
    let P : Matrix (Fin 3) (Fin 3) ℝ := ConvexBody.colMatrix ![b, c, nVec]
    have hPdet : P.det = (b 1 * c 2 - b 2 * c 1) ^ 2 + (b 2 * c 0 - b 0 * c 2) ^ 2 +
        (b 0 * c 1 - b 1 * c 0) ^ 2 := by
      rw [det_colMatrix_eq_det3Cols, det3Cols_eq]; simp [nVec]; ring
    by_cases hΔ : P.det = 0
    · obtain ⟨w, lb, lc, hb_eq, hc_eq⟩ := exists_parallel_of_cross_eq_zero (b := b) (c := c)
        (by nlinarith [sq_nonneg (b 1 * c 2 - b 2 * c 1), sq_nonneg (b 2 * c 0 - b 0 * c 2),
          sq_nonneg (b 0 * c 1 - b 1 * c 0)])
        (by nlinarith [sq_nonneg (b 1 * c 2 - b 2 * c 1), sq_nonneg (b 2 * c 0 - b 0 * c 2),
          sq_nonneg (b 0 * c 1 - b 1 * c 0)])
        (by nlinarith [sq_nonneg (b 1 * c 2 - b 2 * c 1), sq_nonneg (b 2 * c 0 - b 0 * c 2),
          sq_nonneg (b 0 * c 1 - b 1 * c 0)])
      rw [hb_eq, hc_eq]
      have hvan : mixedVolume3 Z (ConvexBody.segment 0 (lb • w))
          (ConvexBody.segment 0 (lc • w)) = 0 :=
        mixedVolume3_eq_zero_of_parallel_segments_23 (p := 0) (q := 0)
          (by rw [zero_add]) (by rw [zero_add])
      rw [hvan, mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (mixedVolume3_nonneg _ _ _))
        (mixedVolume3_nonneg _ _ _)
    · let stdB : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      have hstdB : ∀ r : Fin 3, stdB r = stdBasis3 r := fun r ↦ by
        simp [stdB, stdBasis3_def, EuclideanSpace.basisFun_apply]
      let ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        stdB.constr ℝ ![b, c, nVec]
      have hψ_basis : ∀ r : Fin 3, ψ (stdBasis3 r) = ![b, c, nVec] r := fun r ↦ by
        rw [← hstdB r]; exact stdB.constr_basis ℝ ![b, c, nVec] r
      let N : Matrix (Fin 3) (Fin 3) ℝ := P.det⁻¹ • P.adjugate
      have hPN : P * N = 1 := by
        dsimp [N]
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      let a' : Fin m → EuclideanSpace ℝ (Fin 3) :=
        fun i ↦ ∑ r : Fin 3, (∑ k : Fin 3, N r k * a i k) • stdBasis3 r
      have hψ_a' : ψ.toContinuousLinearMap ∘ a' = a := by
        funext i; change ψ (a' i) = a i; simp only [a', map_sum, map_smul, hψ_basis]
        ext s; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
        have hrow : ∑ r : Fin 3, (∑ k : Fin 3, N r k * a i k) * (![b, c, nVec] r s) =
            ∑ k : Fin 3, (P * N) s k * a i k := by
          simp only [Matrix.mul_apply, Fin.sum_univ_three, P, ConvexBody.colMatrix_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          ring
        rw [hrow, hPN]; simp [Matrix.one_apply]
      let Z' : ConvexBody (EuclideanSpace ℝ (Fin 3)) := ConvexBody.zonotope Finset.univ a'
      have hZ_map : Z'.map ψ.toContinuousLinearMap = Z := by
        dsimp [Z', Z]; rw [ConvexBody.map_zonotope, hψ_a']
      have hB_map : unitSegmentE1.map ψ.toContinuousLinearMap = ConvexBody.segment 0 b := by
        rw [unitSegmentE1_eq_segment, ConvexBody.map_segment, map_zero]
        exact congrArg (ConvexBody.segment 0) (hψ_basis 0)
      have hC_map : unitSegmentE2.map ψ.toContinuousLinearMap = ConvexBody.segment 0 c := by
        rw [unitSegmentE2_eq_segment, ConvexBody.map_segment, map_zero]
        exact congrArg (ConvexBody.segment 0) (hψ_basis 1)
      rw [← hZ_map, ← hB_map, ← hC_map, mixedVolume3_map_linearMap, mixedVolume3_map_linearMap,
        mixedVolume3_map_linearMap, mixedVolume3_map_linearMap]
      have hsc := mul_le_mul_of_nonneg_left (hstep1 m a') (sq_nonneg |LinearMap.det ψ|)
      dsimp only [Z'] at hsc ⊢; linarith
  have hstep3 : ∀ {ZA ZB ZC : ConvexBody (EuclideanSpace ℝ (Fin 3))},
      ZA.IsZonotope → ZB.IsZonotope → ZC.IsZonotope →
      mixedVolume3 ZA ZA ZA * mixedVolume3 ZA ZB ZC ≤
        (3 / 2 : ℝ) * mixedVolume3 ZA ZA ZB * mixedVolume3 ZA ZA ZC := by
    intro ZA ZB ZC hZA hZB hZC
    obtain ⟨tA, mA, a, rfl⟩ := ConvexBody.isZonotope_iff_exists_vadd_zonotope.mp hZA
    obtain ⟨tB, mB, b, rfl⟩ := ConvexBody.isZonotope_iff_exists_vadd_zonotope.mp hZB
    obtain ⟨tC, mC, c, rfl⟩ := ConvexBody.isZonotope_iff_exists_vadd_zonotope.mp hZC
    rw [mixedVolume3_vadd, mixedVolume3_vadd, mixedVolume3_vadd, mixedVolume3_vadd]
    let Z₀ := ConvexBody.zonotope Finset.univ a
    have hL_sum : mixedVolume3 Z₀ Z₀ Z₀ *
        mixedVolume3 Z₀ (ConvexBody.zonotope Finset.univ b) (ConvexBody.zonotope Finset.univ c) =
        ∑ j : Fin mB, ∑ k : Fin mC, mixedVolume3 Z₀ Z₀ Z₀ *
          mixedVolume3 Z₀ (ConvexBody.segment 0 (b j)) (ConvexBody.segment 0 (c k)) := by
      rw [ConvexBody.zonotope_eq_sum_segment Finset.univ b,
        ConvexBody.zonotope_eq_sum_segment Finset.univ c,
        mixedVolume3_finset_sum_mid, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mixedVolume3_finset_sum_right, Finset.mul_sum]
    have hR_sum : (3 / 2 : ℝ) * mixedVolume3 Z₀ Z₀ (ConvexBody.zonotope Finset.univ b) *
        mixedVolume3 Z₀ Z₀ (ConvexBody.zonotope Finset.univ c) =
        ∑ j : Fin mB, ∑ k : Fin mC, (3 / 2 : ℝ) * mixedVolume3 Z₀ Z₀ (ConvexBody.segment 0 (b j)) *
          mixedVolume3 Z₀ Z₀ (ConvexBody.segment 0 (c k)) := by
      rw [ConvexBody.zonotope_eq_sum_segment Finset.univ b,
        ConvexBody.zonotope_eq_sum_segment Finset.univ c, mixedVolume3_finset_sum_right,
        mixedVolume3_finset_sum_right, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
    change mixedVolume3 Z₀ Z₀ Z₀ *
        mixedVolume3 Z₀ (ConvexBody.zonotope Finset.univ b) (ConvexBody.zonotope Finset.univ c) ≤
      (3 / 2 : ℝ) * mixedVolume3 Z₀ Z₀ (ConvexBody.zonotope Finset.univ b) *
        mixedVolume3 Z₀ Z₀ (ConvexBody.zonotope Finset.univ c)
    rw [hL_sum, hR_sum]
    exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hstep2 mA a (b j) (c k)
  obtain ⟨ZA, hZA, hlimA⟩ := ConvexBody.isAffineZonoid_iff.mp hA
  obtain ⟨ZB, hZB, hlimB⟩ := ConvexBody.isAffineZonoid_iff.mp hB
  obtain ⟨ZC, hZC, hlimC⟩ := ConvexBody.isAffineZonoid_iff.mp hC
  have hmv_lim {X Y W : ℕ → ConvexBody (EuclideanSpace ℝ (Fin 3))}
      {X₀ Y₀ W₀ : ConvexBody (EuclideanSpace ℝ (Fin 3))}
      (hX : Tendsto X atTop (𝓝 X₀)) (hY : Tendsto Y atTop (𝓝 Y₀))
      (hW : Tendsto W atTop (𝓝 W₀)) :
      Tendsto (fun n ↦ mixedVolume3 (X n) (Y n) (W n)) atTop (𝓝 (mixedVolume3 X₀ Y₀ W₀)) :=
    (continuous_mixedVolume3.tendsto _).comp
      (Filter.Tendsto.prodMk_nhds hX (Filter.Tendsto.prodMk_nhds hY hW))
  exact le_of_tendsto_of_tendsto
    ((hmv_lim hlimA hlimA hlimA).mul (hmv_lim hlimA hlimB hlimC))
    (((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul (hmv_lim hlimA hlimA hlimB)).mul
      (hmv_lim hlimA hlimA hlimC))
    (Filter.Eventually.of_forall fun n ↦ hstep3 (hZA n) (hZB n) (hZC n))

/-- **Bézout-Type Mixed-Volume Inequality for Three-Dimensional Zonoids** (`ConvexBody` form):
$$V(A, A, A)\, V(A, B, C) \le \frac{3}{2}\, V(A, A, B)\, V(A, A, C).$$ -/
theorem mixedVolume3_zonoid_bezout {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hA : A.IsAffineZonoid) (hB : B.IsAffineZonoid) (hC : C.IsAffineZonoid) :
    mixedVolume3 A A A * mixedVolume3 A B C ≤
      (3 / 2 : ℝ) * mixedVolume3 A A B * mixedVolume3 A A C :=
  zonoid_bezout_of_det3_ineq (fun _ a ↦ sumAbsDet3_mul_sum_abs_le a) hA hB hC

private lemma coe_finset_sum_convexBody {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] (I : Finset (Fin 3)) (K : Fin 3 → ConvexBody E) :
    ((∑ i ∈ I, K i : ConvexBody E) : Set E) = ∑ i ∈ I, (K i : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ConvexBody.coe_add, ih]
private lemma mixedVolume3_eq_convex_mixedVolume
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B C = Convex.mixedVolume ![(A : Set (EuclideanSpace ℝ (Fin 3))),
      (B : Set (EuclideanSpace ℝ (Fin 3))), (C : Set (EuclideanSpace ℝ (Fin 3)))] := by
  rw [mixedVolume3_def, ConvexBody.mixedVolume_def, Convex.mixedVolume_def, one_div]
  refine congrArg _ (Finset.sum_congr rfl fun I _ ↦ ?_); rw [coe_finset_sum_convexBody]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl

/-- **Bézout-Type Mixed-Volume Inequality for Three-Dimensional Zonoids** (`Set` form):
$$V(A, A, A)\, V(A, B, C) \le \frac{3}{2}\, V(A, A, B)\, V(A, A, C).$$ -/
theorem mixedVolume_set_zonoid_bezout {A B C : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : Convex.IsAffineZonoid A) (hB : Convex.IsAffineZonoid B)
    (hC : Convex.IsAffineZonoid C) :
    Convex.mixedVolume ![A, A, A] * Convex.mixedVolume ![A, B, C] ≤
      (3 / 2 : ℝ) * Convex.mixedVolume ![A, A, B] * Convex.mixedVolume ![A, A, C] := by
  obtain ⟨KA, rfl, hKA⟩ := Convex.isAffineZonoid_iff.mp hA
  obtain ⟨KB, rfl, hKB⟩ := Convex.isAffineZonoid_iff.mp hB
  obtain ⟨KC, rfl, hKC⟩ := Convex.isAffineZonoid_iff.mp hC
  rw [← mixedVolume3_eq_convex_mixedVolume, ← mixedVolume3_eq_convex_mixedVolume,
    ← mixedVolume3_eq_convex_mixedVolume, ← mixedVolume3_eq_convex_mixedVolume]
  exact mixedVolume3_zonoid_bezout hKA hKB hKC

/-- Equivalence between the three-dimensional zonoid Bézout inequality with constant `3 / 2` and
the `3 × m` determinant-minor inequality over all `m` and `a : Fin m → EuclideanSpace ℝ (Fin 3)`. -/
theorem zonoid_bezout_iff_det3_ineq :
    (∀ A B C : ConvexBody (EuclideanSpace ℝ (Fin 3)),
        A.IsAffineZonoid → B.IsAffineZonoid → C.IsAffineZonoid →
        mixedVolume3 A A A * mixedVolume3 A B C ≤
          (3 / 2 : ℝ) * mixedVolume3 A A B * mixedVolume3 A A C) ↔
      (∀ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin 3)),
        sumAbsDet3 a * (∑ i : Fin m, |a i 2|) ≤
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
              |det2Cols (a i 1) (a i 2) (a j 1) (a j 2)|) *
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·),
              |det2Cols (a i 0) (a i 2) (a j 0) (a j 2)|)) := by
  refine ⟨fun hzon m a ↦ ?_, fun hdet A B C hA hB hC ↦ zonoid_bezout_of_det3_ineq hdet hA hB hC⟩
  have h := hzon (ConvexBody.zonotope Finset.univ a) unitSegmentE1 unitSegmentE2
    (ConvexBody.isAffineZonoid_zonotope Finset.univ a)
    isZonoid_unitSegmentE1 isZonoid_unitSegmentE2
  rw [mixedVolume3_zonotope_self, mixedVolume3_zonotope_e1_e2, mixedVolume3_zonotope_self_e1,
    mixedVolume3_zonotope_self_e2] at h; linarith
end ZonoidBezoutMain

/-! ### Section 3: Strict containment of 3D zonoid volume polynomials -/
section VolumePolynomialContainment
/-- Degree-`d` volume polynomials in `k` variables of affine zonoid `k`-tuples in `ℝ^d`. -/
def zonoidVolumePolynomials (d k : ℕ) : Set (MvPolynomial (Fin k) ℝ) :=
  {p | ∃ Z : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d)),
    (∀ i, (Z i).IsAffineZonoid) ∧ volumePolynomial Z = p}
/-- Definitional unfolding of `Papers.arxiv_2409_18928.zonoidVolumePolynomials`. -/
theorem zonoidVolumePolynomials_def (d k : ℕ) :
    zonoidVolumePolynomials d k = {p | ∃ Z : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d)),
      (∀ i, (Z i).IsAffineZonoid) ∧ volumePolynomial Z = p} := (rfl)
/-- Membership characterization for `Papers.arxiv_2409_18928.zonoidVolumePolynomials`. -/
@[simp, grind =] theorem mem_zonoidVolumePolynomials_iff {d k : ℕ} {p : MvPolynomial (Fin k) ℝ} :
    p ∈ zonoidVolumePolynomials d k ↔ ∃ Z : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d)),
      (∀ i, (Z i).IsAffineZonoid) ∧ volumePolynomial Z = p := Iff.rfl

/-- All degree-`d` volume polynomials in `k` variables of convex bodies in `ℝ^d`. -/
def convexBodyVolumePolynomials (d k : ℕ) : Set (MvPolynomial (Fin k) ℝ) :=
  Set.range (volumePolynomial (d := d) (k := k))
/-- Definitional unfolding of `Papers.arxiv_2409_18928.convexBodyVolumePolynomials`. -/
theorem convexBodyVolumePolynomials_def (d k : ℕ) :
    convexBodyVolumePolynomials d k = Set.range (volumePolynomial (d := d) (k := k)) := (rfl)
/-- Membership characterization for
`Papers.arxiv_2409_18928.convexBodyVolumePolynomials`. -/
@[simp, grind =]
theorem mem_convexBodyVolumePolynomials_iff {d k : ℕ} {p : MvPolynomial (Fin k) ℝ} :
    p ∈ convexBodyVolumePolynomials d k ↔
      ∃ A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d)), volumePolynomial A = p := Iff.rfl
/-- Every zonoid volume polynomial is a convex-body volume polynomial. -/
theorem zonoidVolumePolynomials_subset_convexBodyVolumePolynomials (d k : ℕ) :
    zonoidVolumePolynomials d k ⊆ convexBodyVolumePolynomials d k := fun _ ⟨Z, _, hZ⟩ ↦ ⟨Z, hZ⟩

/-- **Strict Containment of 3D Zonoid Volume Polynomials**: `zonoidVolumePolynomials 3 3` is a
strict subset of `convexBodyVolumePolynomials 3 3`. -/
theorem zonoidVolumePolynomials_ssubset_convexBodyVolumePolynomials :
    zonoidVolumePolynomials 3 3 ⊂ convexBodyVolumePolynomials 3 3 := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨zonoidVolumePolynomials_subset_convexBodyVolumePolynomials 3 3, fun heq ↦ ?_⟩
  have hp₀ : volumePolynomial ![squarePyramid, unitSegmentE1, unitSegmentE2] ∈
      convexBodyVolumePolynomials 3 3 := ⟨_, rfl⟩
  rw [← heq, mem_zonoidVolumePolynomials_iff] at hp₀; obtain ⟨Z, hZ, hZp₀⟩ := hp₀
  exact volumePolynomial_ne_squarePyramid_of_le_three_halves
    (mixedVolume3_zonoid_bezout (hZ 0) (hZ 1) (hZ 2)) hZp₀
end VolumePolynomialContainment

/-! ### Section 4: Four-segment zonotopes, equality criterion, 4-segment reduction, and sharpness -/

section FourSegmentSharpness

/-- The four-segment zonotope
$s_1 [0, (\lambda, \mu, 1)] + s_2 [0, (\lambda, \mu', 1)]
  + s_3 [0, (\lambda', \mu, 1)] + s_4 [0, (\lambda', \mu', 1)]$. -/
def fourSegmentZonotope (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) :
    ConvexBody (EuclideanSpace ℝ (Fin 3)) :=
  s₁ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam, mu, 1]) +
    s₂ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam, mu', 1]) +
    s₃ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam', mu, 1]) +
    s₄ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam', mu', 1])
/-- Definitional unfolding of `Papers.arxiv_2409_18928.fourSegmentZonotope`. -/
theorem fourSegmentZonotope_def (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) :
    fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu' =
      s₁ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam, mu, 1]) +
        s₂ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam, mu', 1]) +
        s₃ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam', mu, 1]) +
        s₄ • ConvexBody.segment 0 (WithLp.toLp 2 ![lam', mu', 1]) := (rfl)
/-- Representation of `fourSegmentZonotope` as `ConvexBody.zonotope Finset.univ`. -/
theorem fourSegmentZonotope_eq_zonotope (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) :
    fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu' =
      ConvexBody.zonotope Finset.univ
        ![s₁ • WithLp.toLp 2 ![lam, mu, 1], s₂ • WithLp.toLp 2 ![lam, mu', 1],
          s₃ • WithLp.toLp 2 ![lam', mu, 1], s₄ • WithLp.toLp 2 ![lam', mu', 1]] := by
  rw [fourSegmentZonotope_def, ConvexBody.zonotope_eq_sum_segment, Fin.sum_univ_four]
  simp only [ConvexBody.segment_smul, smul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
/-- Every `fourSegmentZonotope` is a zonotope. -/
theorem isZonotope_fourSegmentZonotope (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) :
    (fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu').IsZonotope :=
  fourSegmentZonotope_eq_zonotope s₁ s₂ s₃ s₄ lam lam' mu mu' ▸ ConvexBody.isZonotope_zonotope _ _
/-- Every `fourSegmentZonotope` is an affine zonoid. -/
theorem isZonoid_fourSegmentZonotope (s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ) :
    (fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu').IsAffineZonoid :=
  (isZonotope_fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu').isAffineZonoid

private lemma filter_lt_fin4 :
    Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} ∧
      Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} ∧
      Finset.univ.filter ((2 : Fin 4) < ·) = {3} ∧
      Finset.univ.filter ((3 : Fin 4) < ·) = ∅ := by decide
private lemma abs_det3Cols_smul_corner {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u v w : EuclideanSpace ℝ (Fin 3)) {p q : ℝ}
    (hd : det3Cols u v w = p * q ∨ det3Cols u v w = -(p * q)) :
    |det3Cols (a • u) (b • v) (c • w)| = a * b * c * (|p| * |q|) := by
  have hsm : det3Cols (a • u) (b • v) (c • w) = a * b * c * det3Cols u v w := by
    simp only [det3Cols_eq, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsm, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rcases hd with h | h <;> rw [h] <;> simp [abs_mul]
private lemma sum_pairs_lt_fin4 (g : Fin 4 → Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·), g i j) =
      g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := filter_lt_fin4; rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty]; ring

/-- Exact volume `V(A, A, A)` of `fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'` (`0 ≤ s_i`). -/
theorem mixedVolume3_fourSegmentZonotope_self {s₁ s₂ s₃ s₄ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
    mixedVolume3 A A A = |lam - lam'| * |mu - mu'| *
      (s₂ * s₃ * s₄ + s₁ * s₃ * s₄ + s₁ * s₂ * s₄ + s₁ * s₂ * s₃) := by
  intro A; obtain ⟨hf0, hf1, hf2, hf3⟩ := filter_lt_fin4; dsimp only [A]
  rw [fourSegmentZonotope_eq_zonotope, mixedVolume3_zonotope_self, sumAbsDet3_def,
    Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  simp only [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Finset.sum_empty,
    hf1, hf2, hf3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero]
  rw [abs_det3Cols_smul_corner hs₁ hs₂ hs₃ _ _ _ (Or.inr (by simp [det3Cols_eq]; ring) :
      _ = (lam - lam') * (mu - mu') ∨ _),
    abs_det3Cols_smul_corner hs₁ hs₂ hs₄ _ _ _ (Or.inr (by simp [det3Cols_eq]; ring) :
      _ = (lam - lam') * (mu - mu') ∨ _),
    abs_det3Cols_smul_corner hs₁ hs₃ hs₄ _ _ _ (Or.inl (by simp [det3Cols_eq]; ring) :
      _ = (lam - lam') * (mu - mu') ∨ _),
    abs_det3Cols_smul_corner hs₂ hs₃ hs₄ _ _ _ (Or.inl (by simp [det3Cols_eq]; ring) :
      _ = (lam - lam') * (mu - mu') ∨ _)]; ring

/-- Exact mixed volume `V(A, [0, e₁], [0, e₂])` of `fourSegmentZonotope` (`0 ≤ s_i`). -/
theorem mixedVolume3_fourSegmentZonotope_e1_e2 {s₁ s₂ s₃ s₄ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    mixedVolume3 (fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu')
        unitSegmentE1 unitSegmentE2 = (1 / 6 : ℝ) * (s₁ + s₂ + s₃ + s₄) := by
  rw [fourSegmentZonotope_eq_zonotope, mixedVolume3_zonotope_e1_e2, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mul_one,
    abs_of_nonneg hs₁, abs_of_nonneg hs₂, abs_of_nonneg hs₃, abs_of_nonneg hs₄]

/-- Exact mixed volume `V(A, A, [0, e₁])` of `fourSegmentZonotope` (`0 ≤ s_i`). -/
theorem mixedVolume3_fourSegmentZonotope_self_e1 {s₁ s₂ s₃ s₄ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
    mixedVolume3 A A unitSegmentE1 = (1 / 3 : ℝ) * |mu - mu'| * ((s₁ + s₃) * (s₂ + s₄)) := by
  intro A; dsimp only [A]
  rw [fourSegmentZonotope_eq_zonotope, mixedVolume3_zonotope_self_e1, sum_pairs_lt_fin4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mul_one, det2Cols_eq]
  rw [show s₁ * mu * s₂ - s₂ * mu' * s₁ = s₁ * s₂ * (mu - mu') by ring,
    show s₁ * mu * s₃ - s₃ * mu * s₁ = 0 by ring, show s₂ * mu' * s₄ - s₄ * mu' * s₂ = 0 by ring,
    show s₁ * mu * s₄ - s₄ * mu' * s₁ = s₁ * s₄ * (mu - mu') by ring,
    show s₂ * mu' * s₃ - s₃ * mu * s₂ = -(s₂ * s₃ * (mu - mu')) by ring,
    show s₃ * mu * s₄ - s₄ * mu' * s₃ = s₃ * s₄ * (mu - mu') by ring]
  simp only [abs_zero, abs_neg, abs_mul, abs_of_nonneg hs₁, abs_of_nonneg hs₂,
    abs_of_nonneg hs₃, abs_of_nonneg hs₄]; ring

/-- Exact mixed volume `V(A, A, [0, e₂])` of `fourSegmentZonotope` (`0 ≤ s_i`). -/
theorem mixedVolume3_fourSegmentZonotope_self_e2 {s₁ s₂ s₃ s₄ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
    mixedVolume3 A A unitSegmentE2 = (1 / 3 : ℝ) * |lam - lam'| * ((s₁ + s₂) * (s₃ + s₄)) := by
  intro A; dsimp only [A]
  rw [fourSegmentZonotope_eq_zonotope, mixedVolume3_zonotope_self_e2, sum_pairs_lt_fin4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mul_one, det2Cols_eq]
  rw [show s₁ * lam * s₂ - s₂ * lam * s₁ = 0 by ring,
    show s₃ * lam' * s₄ - s₄ * lam' * s₃ = 0 by ring,
    show s₁ * lam * s₃ - s₃ * lam' * s₁ = s₁ * s₃ * (lam - lam') by ring,
    show s₁ * lam * s₄ - s₄ * lam' * s₁ = s₁ * s₄ * (lam - lam') by ring,
    show s₂ * lam * s₃ - s₃ * lam' * s₂ = s₂ * s₃ * (lam - lam') by ring,
    show s₂ * lam * s₄ - s₄ * lam' * s₂ = s₂ * s₄ * (lam - lam') by ring]
  simp only [abs_zero, abs_mul, abs_of_nonneg hs₁, abs_of_nonneg hs₂,
    abs_of_nonneg hs₃, abs_of_nonneg hs₄]; ring

/-- Square-defect identity for `fourSegmentZonotope` (`0 ≤ s_i`). -/
theorem mixedVolume3_fourSegmentZonotope_sub_eq_sq {s₁ s₂ s₃ s₄ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄) (lam lam' mu mu' : ℝ) :
    let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
    (3 / 2 : ℝ) * mixedVolume3 A A unitSegmentE1 * mixedVolume3 A A unitSegmentE2 -
        mixedVolume3 A A A * mixedVolume3 A unitSegmentE1 unitSegmentE2 =
      (1 / 6 : ℝ) * |lam - lam'| * |mu - mu'| * (s₁ * s₄ - s₂ * s₃) ^ 2 := by
  intro A; dsimp only [A]
  rw [mixedVolume3_fourSegmentZonotope_self hs₁ hs₂ hs₃ hs₄,
    mixedVolume3_fourSegmentZonotope_e1_e2 hs₁ hs₂ hs₃ hs₄,
    mixedVolume3_fourSegmentZonotope_self_e1 hs₁ hs₂ hs₃ hs₄,
    mixedVolume3_fourSegmentZonotope_self_e2 hs₁ hs₂ hs₃ hs₄]; ring

/-- **Equality Characterization on `fourSegmentZonotope`**: for `s₁, s₂, s₃, s₄ ≥ 0` and
`lam ≠ lam'`, `mu ≠ mu'`, equality holds in the `3 / 2` Bézout inequality if and only if
`s₁ * s₄ = s₂ * s₃`. -/
theorem mixedVolume3_fourSegmentZonotope_eq_iff {s₁ s₂ s₃ s₄ lam lam' mu mu' : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (hs₄ : 0 ≤ s₄)
    (hlam : lam ≠ lam') (hmu : mu ≠ mu') :
    let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
    mixedVolume3 A A A * mixedVolume3 A unitSegmentE1 unitSegmentE2 =
        (3 / 2 : ℝ) * mixedVolume3 A A unitSegmentE1 * mixedVolume3 A A unitSegmentE2 ↔
      s₁ * s₄ = s₂ * s₃ := by
  intro A; have hsub := mixedVolume3_fourSegmentZonotope_sub_eq_sq hs₁ hs₂ hs₃ hs₄ lam lam' mu mu'
  dsimp only [A] at hsub ⊢
  have hpos : 0 < (1 / 6 : ℝ) * |lam - lam'| * |mu - mu'| :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hlam)))
      (abs_pos.mpr (sub_ne_zero.mpr hmu))
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hzero : (1 / 6 : ℝ) * |lam - lam'| * |mu - mu'| * (s₁ * s₄ - s₂ * s₃) ^ 2 = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).elim (fun hc ↦ absurd hc hpos.ne')
      (fun hsq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · have hsq : (s₁ * s₄ - s₂ * s₃) ^ 2 = 0 := by rw [sub_eq_zero.mpr heq, zero_pow two_ne_zero]
    linarith [show (1 / 6 : ℝ) * |lam - lam'| * |mu - mu'| * (s₁ * s₄ - s₂ * s₃) ^ 2 = 0 by
      rw [hsq, mul_zero]]

private lemma isBiConvex_sumAbsDet3_mul_aux {m : ℕ} (z : Fin m → ℝ) :
    IsBiConvex (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      sumAbsDet3 (vec3OfRows p.1 p.2 z) * (∑ i : Fin m, |z i|)) := by
  have hcore : IsBiConvex (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      sumAbsDet3 (vec3OfRows p.1 p.2 z)) := by
    simp_rw [sumAbsDet3_def]
    refine IsBiConvex.finset_sum Finset.univ fun (i : Fin m) _ ↦
      IsBiConvex.finset_sum (Finset.univ.filter (i < ·)) fun (j : Fin m) _ ↦
        IsBiConvex.finset_sum (Finset.univ.filter (j < ·)) fun (k : Fin m) _ ↦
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

/-- **Four-Segment Reduction**: if the `3 / 2` Bézout inequality holds for every
`fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'` (`0 ≤ s_i`) paired with `unitSegmentE1` and
`unitSegmentE2`, then it holds for all zonoids `A, B, C` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem zonoid_bezout_of_four_segments
    (hfour : ∀ s₁ s₂ s₃ s₄ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ → 0 ≤ s₄ → ∀ lam lam' mu mu' : ℝ,
      let A := fourSegmentZonotope s₁ s₂ s₃ s₄ lam lam' mu mu'
      mixedVolume3 A A A * mixedVolume3 A unitSegmentE1 unitSegmentE2 ≤
        (3 / 2 : ℝ) * mixedVolume3 A A unitSegmentE1 * mixedVolume3 A A unitSegmentE2)
    {A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hA : A.IsAffineZonoid) (hB : B.IsAffineZonoid) (hC : C.IsAffineZonoid) :
    mixedVolume3 A A A * mixedVolume3 A B C ≤
      (3 / 2 : ℝ) * mixedVolume3 A A B * mixedVolume3 A A C := by
  refine zonoid_bezout_of_det3_ineq (fun m a ↦ ?_) hA hB hC
  have hsplit (E₁ E₂ : Finset (Fin m)) (f : Fin m → ℝ) :
      ∑ i ∈ E₁, f i = (∑ i ∈ E₁ ∩ E₂, f i) + ∑ i ∈ E₁ ∩ E₂ᶜ, f i := by
    have hEq : E₁ = E₁ ∩ E₂ ∪ E₁ ∩ E₂ᶜ := by ext i; by_cases hi : i ∈ E₂ <;> simp
    conv_lhs => rw [hEq]
    exact Finset.sum_union (Disjoint.mono inf_le_right inf_le_right disjoint_compl_right)
  have hnonzero (x y : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℝ) (hz : ∀ i, z i ≠ 0) :
      sumAbsDet3 (vec3OfRows x y z) * (∑ i : Fin m, |z i|) ≤
        sumAbsSlopeDet z y * sumAbsSlopeDet z x := by
    rw [mul_comm (sumAbsSlopeDet z y)]
    refine (biconvex_le_mul_iff_on_generatingSet
      (isPolyhedralSubdivision_weightedBraidSubdivision hz)
      (isPolyhedralSubdivision_weightedBraidSubdivision hz)
      (isGeneratingSet_twoSlopeGeneratingSet hz) (isGeneratingSet_twoSlopeGeneratingSet hz)
      (isBiConvex_sumAbsDet3_mul_aux z)
      (isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet hz)
      (isConsistentWith_weightedBraidSubdivision_sumAbsSlopeDet hz)).mpr ?_ x y
    intro x' hx' y' hy'
    obtain ⟨E, lam, lam', hx'⟩ := mem_twoSlopeGeneratingSet_iff.mp hx'
    obtain ⟨F, mu, mu', hy'⟩ := mem_twoSlopeGeneratingSet_iff.mp hy'
    have hx_m : ∀ i : Fin m, x' i = z i * if i ∈ E then lam else lam' :=
      fun i ↦ by rw [← hx' i, mul_div_cancel₀ _ (hz i)]
    have hy_m : ∀ i : Fin m, y' i = z i * if i ∈ F then mu else mu' :=
      fun i ↦ by rw [← hy' i, mul_div_cancel₀ _ (hz i)]
    rw [sumAbsDet3_mul_eq_of_twoSlope z E F lam lam' mu mu' hx_m hy_m,
      sumAbsSlopeDet_eq_of_twoSlope z E lam lam' hx_m,
      sumAbsSlopeDet_eq_of_twoSlope z F mu mu' hy_m, hsplit E F, hsplit Eᶜ F, hsplit F E,
      hsplit Fᶜ E, Finset.inter_comm F E, Finset.inter_comm F Eᶜ, Finset.inter_comm Fᶜ E,
      Finset.inter_comm Fᶜ Eᶜ]
    have hs₁ : 0 ≤ ∑ i ∈ E ∩ F, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs₂ : 0 ≤ ∑ i ∈ E ∩ Fᶜ, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs₃ : 0 ≤ ∑ i ∈ Eᶜ ∩ F, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs₄ : 0 ≤ ∑ i ∈ Eᶜ ∩ Fᶜ, |z i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hf := hfour _ _ _ _ hs₁ hs₂ hs₃ hs₄ lam lam' mu mu'; dsimp only at hf
    rw [mixedVolume3_fourSegmentZonotope_self hs₁ hs₂ hs₃ hs₄,
      mixedVolume3_fourSegmentZonotope_e1_e2 hs₁ hs₂ hs₃ hs₄,
      mixedVolume3_fourSegmentZonotope_self_e1 hs₁ hs₂ hs₃ hs₄,
      mixedVolume3_fourSegmentZonotope_self_e2 hs₁ hs₂ hs₃ hs₄] at hf
    linarith
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ a i 0
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ a i 1
  let z : Fin m → ℝ := fun i ↦ a i 2
  have ha_rows : vec3OfRows x y z = a := by
    ext i r; fin_cases r <;> dsimp only
    exacts [vec3OfRows_apply_zero x y z i, vec3OfRows_apply_one x y z i,
      vec3OfRows_apply_two x y z i]
  let zSeq : ℕ → Fin m → ℝ := fun n i ↦
    if 0 ≤ z i then z i + 1 / ((n : ℝ) + 1) else z i - 1 / ((n : ℝ) + 1)
  have hzSeq_ne (n : ℕ) (i : Fin m) : zSeq n i ≠ 0 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    dsimp [zSeq]; split_ifs <;> linarith
  have htend_z : Tendsto zSeq atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i ↦ by
    dsimp [zSeq]; split_ifs
    · simpa using (tendsto_const_nhds (x := z i)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · simpa using (tendsto_const_nhds (x := z i)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hcontL : Continuous (fun z' : Fin m → ℝ ↦
      sumAbsDet3 (vec3OfRows x y z') * (∑ i : Fin m, |z' i|)) := by
    simp only [sumAbsDet3_def, det3Cols_eq, vec3OfRows_apply_zero, vec3OfRows_apply_one,
      vec3OfRows_apply_two]; fun_prop
  have hcontR : Continuous (fun z' : Fin m → ℝ ↦ sumAbsSlopeDet z' y * sumAbsSlopeDet z' x) := by
    simp only [sumAbsSlopeDet_def]; fun_prop
  have hlim := le_of_tendsto_of_tendsto ((hcontL.tendsto z).comp htend_z)
    ((hcontR.tendsto z).comp htend_z)
    (Filter.Eventually.of_forall fun n ↦ hnonzero x y (zSeq n) (hzSeq_ne n))
  rw [ha_rows] at hlim; simpa [sumAbsSlopeDet_def, det2Cols_eq, x, y, z] using hlim

/-- Unit cube `[0, e₁] + [0, e₂] + [0, e₃]` in `EuclideanSpace ℝ (Fin 3)`, bundled as a zonotope. -/
def unitCube3 : ConvexBody (EuclideanSpace ℝ (Fin 3)) := ConvexBody.zonotope Finset.univ stdBasis3

/-- Definitional unfolding of `Papers.arxiv_2409_18928.unitCube3`. -/
theorem unitCube3_def : unitCube3 = ConvexBody.zonotope Finset.univ stdBasis3 := (rfl)

/-- `unitCube3` is an affine zonoid. -/
theorem isZonoid_unitCube3 : unitCube3.IsAffineZonoid :=
  ConvexBody.isAffineZonoid_zonotope Finset.univ stdBasis3

/-- `unitCube3` has three-dimensional mixed volume `V(unitCube3, unitCube3, unitCube3) = 1`. -/
theorem mixedVolume3_unitCube3_self : mixedVolume3 unitCube3 unitCube3 unitCube3 = 1 := by
  rw [unitCube3_def, mixedVolume3_self, ConvexBody.volume_zonotope_fin_self,
    show ConvexBody.colMatrix stdBasis3 = ConvexBody.colMatrix ![stdBasis3 0, stdBasis3 1,
      stdBasis3 2] by congr 1; funext i; fin_cases i <;> rfl, det_colMatrix_eq_det3Cols]
  simp [det3Cols_eq, stdBasis3_apply]

/-- `unitCube3` has nonempty topological interior in `EuclideanSpace ℝ (Fin 3)`. -/
theorem interior_unitCube3_nonempty :
    (interior (unitCube3 : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c (1 / 4), fun x hx ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  rw [unitCube3_def, ConvexBody.coe_zonotope, Convex.mem_zonotope_iff]
  refine ⟨fun i ↦ x i, fun i _ ↦ ?_, ?_⟩
  · have hcoord : |x i - c i| < 1 / 4 :=
      ((by simp [Real.norm_eq_abs] : |x i - c i| = ‖(x - c) i‖).trans_le
        (PiLp.norm_apply_le (x - c) i)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have hci : c i = 1 / 2 := by fin_cases i <;> rfl
    rw [hci] at hcoord
    exact ⟨by linarith [(abs_lt.mp hcoord).1], by linarith [(abs_lt.mp hcoord).2]⟩
  · ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [stdBasis3_apply]

/-- Full-dimensional non-vacuity witness: there exist zonoids `A, B, C` in `ℝ^3` with nonempty
interior and strictly positive mixed volumes satisfying the `3 / 2` Bézout inequality. -/
theorem exists_fullDim_zonoids_bezout_pos :
    ∃ A B C : ConvexBody (EuclideanSpace ℝ (Fin 3)),
      A.IsAffineZonoid ∧ B.IsAffineZonoid ∧ C.IsAffineZonoid ∧
        (interior (A : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
        (interior (B : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
        (interior (C : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty ∧
        0 < mixedVolume3 A A A ∧ 0 < mixedVolume3 A B C ∧
        mixedVolume3 A A A * mixedVolume3 A B C ≤
          (3 / 2 : ℝ) * mixedVolume3 A A B * mixedVolume3 A A C := by
  have hpos : 0 < mixedVolume3 unitCube3 unitCube3 unitCube3 :=
    mixedVolume3_unitCube3_self ▸ zero_lt_one
  exact ⟨unitCube3, unitCube3, unitCube3, isZonoid_unitCube3, isZonoid_unitCube3,
    isZonoid_unitCube3, interior_unitCube3_nonempty, interior_unitCube3_nonempty,
    interior_unitCube3_nonempty, hpos, hpos,
    mixedVolume3_zonoid_bezout isZonoid_unitCube3 isZonoid_unitCube3 isZonoid_unitCube3⟩

/-- Non-degenerate equality witness (`s₁ = s₂ = s₃ = s₄ = 1`, `lam = 0`, `lam' = 1`, `mu = 0`,
`mu' = 1`) attaining strictly positive equality `4 * (2 / 3) = (3 / 2) * (4 / 3) * (4 / 3)`. -/
theorem exists_fourSegmentZonotope_bezout_eq_pos :
    let A := fourSegmentZonotope 1 1 1 1 0 1 0 1
    A.IsAffineZonoid ∧ unitSegmentE1.IsAffineZonoid ∧ unitSegmentE2.IsAffineZonoid ∧
      mixedVolume3 A A A = 4 ∧ mixedVolume3 A unitSegmentE1 unitSegmentE2 = 2 / 3 ∧
      mixedVolume3 A A unitSegmentE1 = 4 / 3 ∧ mixedVolume3 A A unitSegmentE2 = 4 / 3 ∧
      mixedVolume3 A A A * mixedVolume3 A unitSegmentE1 unitSegmentE2 =
        (3 / 2 : ℝ) * mixedVolume3 A A unitSegmentE1 * mixedVolume3 A A unitSegmentE2 := by
  intro A; have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h1 : mixedVolume3 A A A = 4 := by
    dsimp [A]; rw [mixedVolume3_fourSegmentZonotope_self h01 h01 h01 h01]; norm_num
  have h2 : mixedVolume3 A unitSegmentE1 unitSegmentE2 = 2 / 3 := by
    dsimp [A]; rw [mixedVolume3_fourSegmentZonotope_e1_e2 h01 h01 h01 h01]; norm_num
  have h3 : mixedVolume3 A A unitSegmentE1 = 4 / 3 := by
    dsimp [A]; rw [mixedVolume3_fourSegmentZonotope_self_e1 h01 h01 h01 h01]; norm_num
  have h4 : mixedVolume3 A A unitSegmentE2 = 4 / 3 := by
    dsimp [A]; rw [mixedVolume3_fourSegmentZonotope_self_e2 h01 h01 h01 h01]; norm_num
  exact ⟨isZonoid_fourSegmentZonotope 1 1 1 1 0 1 0 1, isZonoid_unitSegmentE1,
    isZonoid_unitSegmentE2, h1, h2, h3, h4, by rw [h1, h2, h3, h4]; norm_num⟩

/-- **Sharpness of `3 / 2` for Three-Dimensional Zonoids**:
`V(A, A, A) * V(A, B, C) ≤ κ * V(A, A, B) * V(A, A, C)` holds for all zonoids `A, B, C` in `ℝ^3`
if and only if `3 / 2 ≤ κ`. -/
theorem zonoid_bezout_const_iff (κ : ℝ) :
    (∀ A B C : ConvexBody (EuclideanSpace ℝ (Fin 3)),
        A.IsAffineZonoid → B.IsAffineZonoid → C.IsAffineZonoid →
        mixedVolume3 A A A * mixedVolume3 A B C ≤
          κ * mixedVolume3 A A B * mixedVolume3 A A C) ↔ 3 / 2 ≤ κ := by
  refine ⟨fun hall ↦ ?_, fun hκ A B C hA hB hC ↦ ?_⟩
  · obtain ⟨hA, hB, hC, h1, h2, h3, h4, _⟩ := exists_fourSegmentZonotope_bezout_eq_pos
    have hsp := hall _ _ _ hA hB hC; rw [h1, h2, h3, h4] at hsp; linarith
  · nlinarith [mixedVolume3_zonoid_bezout hA hB hC,
      mul_nonneg (mixedVolume3_nonneg A A B) (mixedVolume3_nonneg A A C)]
end FourSegmentSharpness
end Papers.arxiv_2409_18928
