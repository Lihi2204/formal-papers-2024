module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rhoslyn Coles, Myfanwy E. Evans, "Can
   solvents tie knots? Helical folds of biopolymers in liquid environments", arXiv:2412.20181
   (v1), https://arxiv.org/abs/2412.20181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.HadwigerEuler3D
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Symmetrization.Basic

import PaperLib.Geometry.Euclidean.BallIntersection
import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import PaperLib.Geometry.Convex.MixedVolume.Polynomial
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import PaperLib.Geometry.Symmetrization.MeanWidthBounds
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minkowski Functionals of Two-Ball Lenses in `ℝ³`

Exact evaluation (under standard Lean axioms) of all four Minkowski functionals of the symmetric
two-ball lens `Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r` in `EuclideanSpace ℝ (Fin 3)`
for `0 ≤ e < 2 * r` with `e = dist v₁ v₂`:

- Volume `volume.real`,
- Surface area `3 * quermassintegralMixed 1`,
- Integrated mean curvature `4 * π * meanRadius`,
- Hadwiger Euler characteristic `IntegralGeometry.hadwigerEuler3D`,

together with a concrete non-vacuity witness at `r = 1`, `e = 1`.
-/

public section

namespace Papers.arxiv_2412_20181

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Canonical Lens `ConvexBody` and Euler Characteristic -/

/-- Canonical `ConvexBody` for the intersection of two closed balls
`Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r` whenever `0 ≤ r` and `dist v₁ v₂ ≤ 2 * r`
(containing `midpoint ℝ v₁ v₂`). -/
noncomputable def lensConvexBody {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hdist : dist v₁ v₂ ≤ 2 * r) (hr : 0 ≤ r) :
    ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r
  convex' := (convex_closedBall v₁ r).inter (convex_closedBall v₂ r)
  isCompact' := (isCompact_closedBall v₁ r).inter (isCompact_closedBall v₂ r)
  nonempty' := by
    refine ⟨midpoint ℝ v₁ v₂, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_midpoint_left, Real.norm_ofNat]
      nlinarith [dist_nonneg (x := v₁) (y := v₂)]
    · rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, dist_midpoint_right, Real.norm_ofNat]
      nlinarith [dist_nonneg (x := v₁) (y := v₂)]

/-- Definitional unfolding of `lensConvexBody`. -/
theorem lensConvexBody_def {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hdist : dist v₁ v₂ ≤ 2 * r) (hr : 0 ≤ r) :
    (lensConvexBody hdist hr : Set (EuclideanSpace ℝ (Fin 3))) =
      Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r := by rfl

@[simp, grind =]
theorem coe_lensConvexBody {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hdist : dist v₁ v₂ ≤ 2 * r) (hr : 0 ≤ r) :
    (lensConvexBody hdist hr : Set (EuclideanSpace ℝ (Fin 3))) =
      Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r := by rfl

@[simp, grind =]
theorem mem_lensConvexBody {v₁ v₂ x : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hdist : dist v₁ v₂ ≤ 2 * r) (hr : 0 ≤ r) :
    x ∈ lensConvexBody hdist hr ↔
      x ∈ Metric.closedBall v₁ r ∧ x ∈ Metric.closedBall v₂ r := by rfl

/-- Hadwiger Euler characteristic of the intersection of two overlapping closed balls in `ℝ³`. -/
theorem hadwigerEuler3D_closedBall_inter_closedBall
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) (hdist : dist v₁ v₂ ≤ 2 * r) :
    IntegralGeometry.hadwigerEuler3D (Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r) = 1 := by
  let L := lensConvexBody hdist hr
  exact IntegralGeometry.hadwigerEuler3D_of_isCompact_convex_nonempty
    L.isCompact L.convex L.nonempty

/-! ### Section 2: Volume of a Two-Ball Lens -/

/-- Exact volume of the intersection of two equal-radius closed balls in `ℝ³` with center distance
`e = dist v₁ v₂` satisfying `0 ≤ e < 2 * r`. -/
theorem volume_real_closedBall_inter_closedBall_fin_three
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r e : ℝ}
    (he : 0 ≤ e) (her : e < 2 * r) (hdist : dist v₁ v₂ = e) :
    volume.real (Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r) =
      (4 * Real.pi / 3) * r ^ 3 - Real.pi * (r ^ 2 * e - e ^ 3 / 12) := by
  have hr : 0 < r := by linarith
  rcases he.eq_or_lt with rfl | he_pos
  · have hv : v₁ = v₂ := dist_eq_zero.mp hdist
    subst hv
    rw [Set.inter_self, ConvexBody.volume_real_closedBall_fin_three v₁ hr.le]
    ring
  · have hae : (Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r : Set E3) =ᵐ[volume]
        (Metric.ball v₁ r ∩ Metric.ball v₂ r : Set E3) := by
      have hsub : (Metric.ball v₁ r ∩ Metric.ball v₂ r : Set E3) ⊆
          Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r :=
        Set.inter_subset_inter Metric.ball_subset_closedBall Metric.ball_subset_closedBall
      have hdiff : ((Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r) \
          (Metric.ball v₁ r ∩ Metric.ball v₂ r) : Set E3) ⊆
          Metric.sphere v₁ r ∪ Metric.sphere v₂ r := by
        rintro x ⟨⟨hx1, hx2⟩, hxnot⟩
        by_cases h1 : x ∈ Metric.ball v₁ r
        · right
          have h2 : ¬(dist x v₂ < r) := fun h ↦ hxnot ⟨h1, h⟩
          exact le_antisymm hx2 (not_lt.mp h2)
        · left
          exact le_antisymm hx1 (not_lt.mp h1)
      have hnull : volume ((Metric.closedBall v₁ r ∩ Metric.closedBall v₂ r) \
          (Metric.ball v₁ r ∩ Metric.ball v₂ r) : Set E3) = 0 :=
        measure_mono_null hdiff (measure_union_null (Measure.addHaar_sphere volume v₁ r)
          (Measure.addHaar_sphere volume v₂ r))
      exact MeasureTheory.ae_eq_set.mpr ⟨hnull, by simp [Set.sdiff_eq_empty.mpr hsub]⟩
    rw [measureReal_congr hae,
      EuclideanGeometry.volume_real_ball_inter_ball_fin_three hr hr
        (by simp [hdist, he_pos]) (by linarith), hdist]
    have he_ne : e ≠ 0 := he_pos.ne'
    field_simp [he_ne]
    ring

/-! ### Section 3: Canonical Axis-Aligned Lens and Rigid-Motion Alignment -/

private def e₀ : E3 := IntegralGeometry.spatialPt 1 0 0

private lemma norm_e₀ : ‖e₀‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [e₀]

private lemma inner_e₀ (x : E3) : ⟪e₀, x⟫ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e₀]

private lemma inner_e₀_right (x : E3) : ⟪x, e₀⟫ = x 0 := by
  rw [real_inner_comm, inner_e₀]

private noncomputable def canonLens (r a : ℝ) (ha : 0 ≤ a) (har : a ≤ r) : ConvexBody E3 :=
  lensConvexBody (v₁ := (-a) • e₀) (v₂ := a • e₀) (r := r)
    (by
      rw [dist_eq_norm, ← sub_smul, norm_smul, norm_e₀, mul_one,
        show -a - a = -(2 * a) by ring, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith)
    (by linarith)

private lemma coe_canonLens (r a : ℝ) (ha : 0 ≤ a) (har : a ≤ r) :
    (canonLens r a ha har : Set E3) =
      Metric.closedBall ((-a) • e₀) r ∩ Metric.closedBall (a • e₀) r := by rfl

private lemma vadd_eq_singleton_add (m : E3) (K : ConvexBody E3) :
    m +ᵥ K = ConvexBody.singleton m + K := by
  ext x
  rw [ConvexBody.coe_vadd, ConvexBody.coe_add, ConvexBody.coe_singleton, Set.mem_vadd_set,
    Set.mem_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨m, rfl, y, hy, rfl⟩
  · rintro ⟨_, rfl, y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

private lemma exists_rigid_align_lens {v₁ v₂ : E3} {r e : ℝ}
    (he : 0 < e) (her : e < 2 * r) (hdist : dist v₁ v₂ = e) :
    ∃ (m : E3) (U : E3 ≃ₗᵢ[ℝ] E3),
      lensConvexBody (by linarith : dist v₁ v₂ ≤ 2 * r) (by linarith) =
        m +ᵥ (canonLens r (e / 2) (by linarith) (by linarith)).map
          U.toLinearIsometry.toContinuousLinearMap := by
  let u : E3 := e⁻¹ • (v₂ - v₁)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he),
      show ‖v₂ - v₁‖ = dist v₁ v₂ by rw [dist_comm, dist_eq_norm], hdist, inv_mul_cancel₀ he.ne']
  let e₁ := Convex.orthogonalHyperplaneEquiv norm_e₀
  let e₂ := Convex.orthogonalHyperplaneEquiv hu
  let U : E3 ≃ₗᵢ[ℝ] E3 := (e₁.trans e₂.symm).extendOrthogonalComplement norm_e₀ hu
  have hUe₀ : U e₀ = u :=
    LinearIsometryEquiv.extendOrthogonalComplement_apply_self _ norm_e₀ hu
  let m : E3 := midpoint ℝ v₁ v₂
  have hm1 : m + U ((-(e / 2)) • e₀) = v₁ := by
    rw [map_smul, hUe₀, smul_smul,
      show -(e / 2) * e⁻¹ = -(2⁻¹ : ℝ) by field_simp [he.ne']]
    simp only [m, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hm2 : m + U ((e / 2) • e₀) = v₂ := by
    rw [map_smul, hUe₀, smul_smul,
      show e / 2 * e⁻¹ = (2⁻¹ : ℝ) by field_simp [he.ne']]
    simp only [m, midpoint_eq_smul_add, invOf_eq_inv]
    module
  refine ⟨m, U, ?_⟩
  ext x
  simp only [coe_lensConvexBody, ConvexBody.coe_vadd, ConvexBody.coe_map, coe_canonLens,
    Set.mem_vadd_set, Set.mem_image, vadd_eq_add,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨U (U.symm (x - m)), ⟨U.symm (x - m), ?_, rfl⟩, by simp⟩
    constructor
    · rw [Metric.mem_closedBall, ← U.dist_map, U.apply_symm_apply,
        show dist (x - m) (U ((-(e / 2)) • e₀)) = dist x (m + U ((-(e / 2)) • e₀)) by
          rw [dist_eq_norm, dist_eq_norm, show x - m - U ((-(e / 2)) • e₀) =
            x - (m + U ((-(e / 2)) • e₀)) by abel], hm1]
      exact hx1
    · rw [Metric.mem_closedBall, ← U.dist_map, U.apply_symm_apply,
        show dist (x - m) (U ((e / 2) • e₀)) = dist x (m + U ((e / 2) • e₀)) by
          rw [dist_eq_norm, dist_eq_norm, show x - m - U ((e / 2) • e₀) =
            x - (m + U ((e / 2) • e₀)) by abel], hm2]
      exact hx2
  · rintro ⟨_, ⟨y, ⟨hy1, hy2⟩, rfl⟩, rfl⟩
    constructor
    · rw [Metric.mem_closedBall, ← hm1, dist_add_left, U.dist_map]
      exact hy1
    · rw [Metric.mem_closedBall, ← hm2, dist_add_left, U.dist_map]
      exact hy2

/-! ### Section 4: Orthogonal Decomposition and Parallel-Body Slices -/

private lemma norm_sq_add_smul_e₀ (w : (ℝ ∙ e₀)ᗮ) (s : ℝ) :
    ‖(w : E3) + s • e₀‖ ^ 2 = ‖w‖ ^ 2 + s ^ 2 := by
  have h := TauCeti.norm_add_smul_sq e₀ norm_e₀ w s
  simpa using h

private lemma mem_canonLens_iff_orth {r a : ℝ} (ha : 0 ≤ a) (har : a ≤ r)
    (w : (ℝ ∙ e₀)ᗮ) (s : ℝ) :
    (w : E3) + s • e₀ ∈ canonLens r a ha har ↔ ‖w‖ ^ 2 + (|s| + a) ^ 2 ≤ r ^ 2 := by
  have hr : 0 ≤ r := by linarith
  have h1 : dist ((w : E3) + s • e₀) ((-a) • e₀) ^ 2 = ‖w‖ ^ 2 + (s + a) ^ 2 := by
    rw [dist_eq_norm, show (w : E3) + s • e₀ - (-a) • e₀ = (w : E3) + (s + a) • e₀ by module,
      norm_sq_add_smul_e₀]
  have h2 : dist ((w : E3) + s • e₀) (a • e₀) ^ 2 = ‖w‖ ^ 2 + (s - a) ^ 2 := by
    rw [dist_eq_norm, show (w : E3) + s • e₀ - a • e₀ = (w : E3) + (s - a) • e₀ by module,
      norm_sq_add_smul_e₀]
  simp only [canonLens, mem_lensConvexBody, Metric.mem_closedBall]
  have hiff1 : dist ((w : E3) + s • e₀) ((-a) • e₀) ≤ r ↔ ‖w‖ ^ 2 + (s + a) ^ 2 ≤ r ^ 2 := by
    rw [← h1, sq_le_sq₀ dist_nonneg hr]
  have hiff2 : dist ((w : E3) + s • e₀) (a • e₀) ≤ r ↔ ‖w‖ ^ 2 + (s - a) ^ 2 ≤ r ^ 2 := by
    rw [← h2, sq_le_sq₀ dist_nonneg hr]
  rw [hiff1, hiff2]
  constructor
  · rintro ⟨hm1, hm2⟩
    rcases le_total 0 s with hs | hs
    · rwa [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs]
      have : (-s + a) ^ 2 = (s - a) ^ 2 := by ring
      rwa [this]
  · intro h
    have hsp : (s + a) ^ 2 ≤ (|s| + a) ^ 2 := by
      have : |s + a| ≤ |s| + a := by
        calc |s + a| ≤ |s| + |a| := abs_add_le s a
          _ = |s| + a := by rw [abs_of_nonneg ha]
      nlinarith [sq_abs (s + a), abs_nonneg (s + a), abs_nonneg s]
    have hsm : (s - a) ^ 2 ≤ (|s| + a) ^ 2 := by
      have : |s - a| ≤ |s| + a := by
        calc |s - a| ≤ |s| + |a| := abs_sub s a
          _ = |s| + a := by rw [abs_of_nonneg ha]
      nlinarith [sq_abs (s - a), abs_nonneg (s - a), abs_nonneg s]
    exact ⟨by linarith, by linarith⟩

private lemma cauchy_bound_canonLens {r a : ℝ} (ha : 0 < a) (har : a < r)
    {w : (ℝ ∙ e₀)ᗮ} {s : ℝ} (h : ‖w‖ ^ 2 + (|s| + a) ^ 2 ≤ r ^ 2) :
    Real.sqrt (r ^ 2 - a ^ 2) * ‖w‖ + a * |s| ≤ r ^ 2 - a ^ 2 := by
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hcs : (b * ‖w‖ + a * (|s| + a)) ^ 2 ≤ (r ^ 2) ^ 2 := by
    have hid : (b ^ 2 + a ^ 2) * (‖w‖ ^ 2 + (|s| + a) ^ 2) =
        (b * ‖w‖ + a * (|s| + a)) ^ 2 + (a * ‖w‖ - b * (|s| + a)) ^ 2 := by ring
    have hba : b ^ 2 + a ^ 2 = r ^ 2 := by linarith
    nlinarith [sq_nonneg (a * ‖w‖ - b * (|s| + a))]
  have hlin : b * ‖w‖ + a * (|s| + a) ≤ r ^ 2 := by
    have hnn : 0 ≤ b * ‖w‖ + a * (|s| + a) := by positivity
    nlinarith [sq_nonneg (r ^ 2 - (b * ‖w‖ + a * (|s| + a)))]
  linarith

private lemma mem_smul_unitBall_iff {t : ℝ} (ht : 0 ≤ t) {y : E3} :
    y ∈ ((t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3) ↔ ‖y‖ ≤ t := by
  rw [ConvexBody.coe_smul, ConvexBody.coe_unitBall]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      nlinarith
    · intro hy
      refine ⟨t⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      rw [inv_mul_le_iff₀ ht_pos]
      linarith

private noncomputable def parallelSliceRadius (r a t s : ℝ) : ℝ :=
  if |s| ≤ a * t / r then
    Real.sqrt (r ^ 2 - a ^ 2) + Real.sqrt (t ^ 2 - s ^ 2)
  else
    Real.sqrt ((r + t) ^ 2 - (|s| + a) ^ 2)

private lemma parallelSliceRadius_nonneg (r a t s : ℝ) : 0 ≤ parallelSliceRadius r a t s := by
  unfold parallelSliceRadius
  split_ifs <;> positivity

private lemma mem_parallel_canonLens_mp {r a t : ℝ} (ha : 0 < a) (har : a < r) (ht : 0 ≤ t)
    (w : (ℝ ∙ e₀)ᗮ) (s : ℝ)
    (hmem : (w : E3) + s • e₀ ∈
        ((canonLens r a ha.le har.le + t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3)) :
    |s| ≤ r + t - a ∧ ‖w‖ ≤ parallelSliceRadius r a t s := by
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  have hr : 0 < r := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [ConvexBody.coe_add, Set.mem_add] at hmem
  rcases hmem with ⟨z, hz, y, hy, hzy⟩
  have hy_norm : ‖y‖ ≤ t := (mem_smul_unitBall_iff ht).mp hy
  let wz : (ℝ ∙ e₀)ᗮ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm z).1
  let sz : ℝ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm z).2
  let wy : (ℝ ∙ e₀)ᗮ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm y).1
  let sy : ℝ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm y).2
  have hz_eq : (wz : E3) + sz • e₀ = z := by
    rw [← TauCeti.orthogonalLineEquiv_apply e₀ norm_e₀]
    exact (TauCeti.orthogonalLineEquiv e₀ norm_e₀).apply_symm_apply z
  have hy_eq : (wy : E3) + sy • e₀ = y := by
    rw [← TauCeti.orthogonalLineEquiv_apply e₀ norm_e₀]
    exact (TauCeti.orthogonalLineEquiv e₀ norm_e₀).apply_symm_apply y
  have hws_eq : (wz + wy, sz + sy) = (w, s) := by
    apply (TauCeti.orthogonalLineEquiv e₀ norm_e₀).injective
    simp only [TauCeti.orthogonalLineEquiv_apply, Submodule.coe_add, add_smul]
    calc ((wz : E3) + wy) + (sz • e₀ + sy • e₀)
        = ((wz : E3) + sz • e₀) + ((wy : E3) + sy • e₀) := by abel
      _ = z + y := by rw [hz_eq, hy_eq]
      _ = (w : E3) + s • e₀ := hzy
  have hw_eq : w = wz + wy := (Prod.mk.inj hws_eq).1.symm
  have hs_eq : s = sz + sy := (Prod.mk.inj hws_eq).2.symm
  have hz_mem : ‖wz‖ ^ 2 + (|sz| + a) ^ 2 ≤ r ^ 2 :=
    (mem_canonLens_iff_orth ha.le har.le wz sz).mp (by rwa [hz_eq])
  have hy_mem : ‖wy‖ ^ 2 + sy ^ 2 ≤ t ^ 2 := by
    rw [← norm_sq_add_smul_e₀ wy sy, hy_eq]
    exact pow_le_pow_left₀ (norm_nonneg y) hy_norm 2
  have hs_le : |s| ≤ r + t - a := by
    have hsz : |sz| + a ≤ r := by nlinarith [sq_nonneg ‖wz‖, abs_nonneg sz]
    have hsy : |sy| ≤ t := by nlinarith [sq_abs sy, sq_nonneg ‖wy‖, abs_nonneg sy]
    calc |s| = |sz + sy| := by rw [hs_eq]
      _ ≤ |sz| + |sy| := abs_add_le sz sy
      _ ≤ r + t - a := by linarith
  refine ⟨hs_le, ?_⟩
  unfold parallelSliceRadius
  split_ifs with hcut
  · have hts : s ^ 2 ≤ t ^ 2 := by
      have h1 : |s| ≤ t := by
        have : a * t / r ≤ t := by
          rw [div_le_iff₀ hr]
          nlinarith
        linarith
      nlinarith [sq_abs s, abs_nonneg s]
    set c := Real.sqrt (t ^ 2 - s ^ 2)
    have hc2 : c ^ 2 = t ^ 2 - s ^ 2 := Real.sq_sqrt (by linarith)
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have hcz : b * ‖wz‖ + a * |sz| ≤ b ^ 2 := by
      simpa [b, hb2] using cauchy_bound_canonLens ha har hz_mem
    have hca : b * |s| ≤ a * c := by
      have h1 : |s| * r ≤ a * t := (le_div_iff₀ hr).mp hcut
      have h3 : r ^ 2 * s ^ 2 ≤ a ^ 2 * t ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow, mul_pow, sq_abs] at hsq
        linarith
      have h2 : (b * |s|) ^ 2 ≤ (a * c) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, hb2, hc2]
        linarith
      nlinarith [mul_nonneg hb_pos.le (abs_nonneg s), mul_nonneg ha.le hc_nonneg]
    have hsy_sq : s ^ 2 - 2 * |s| * |sz| + |sz| ^ 2 ≤ sy ^ 2 := by
      have hsy_eq : sy = s - sz := by linarith
      have habs : s * sz ≤ |s| * |sz| := by
        rw [← abs_mul]; exact le_abs_self _
      rw [hsy_eq, sq_abs]
      nlinarith
    have hwy_le : b * ‖wy‖ ≤ b * c + a * |sz| := by
      have hwy1 : ‖wy‖ ^ 2 ≤ c ^ 2 + 2 * |s| * |sz| - |sz| ^ 2 := by linarith
      have hwy2 : b ^ 2 * ‖wy‖ ^ 2 ≤ b ^ 2 * (c ^ 2 + 2 * |s| * |sz| - |sz| ^ 2) :=
        mul_le_mul_of_nonneg_left hwy1 (sq_nonneg b)
      have hwy3 : 2 * b * |sz| * (b * |s|) ≤ 2 * b * |sz| * (a * c) :=
        mul_le_mul_of_nonneg_left hca (by positivity)
      have hsq : (b * ‖wy‖) ^ 2 ≤ (b * c + a * |sz|) ^ 2 := by
        calc (b * ‖wy‖) ^ 2 = b ^ 2 * ‖wy‖ ^ 2 := by ring
          _ ≤ b ^ 2 * (c ^ 2 + 2 * |s| * |sz| - |sz| ^ 2) := hwy2
          _ = (b * c) ^ 2 + 2 * b * |sz| * (b * |s|) - (b * |sz|) ^ 2 := by ring
          _ ≤ (b * c) ^ 2 + 2 * b * |sz| * (a * c) - (b * |sz|) ^ 2 := by linarith
          _ ≤ (b * c + a * |sz|) ^ 2 := by
              nlinarith [sq_nonneg (a * |sz|), sq_nonneg (b * |sz|)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    have hw_le : ‖w‖ ≤ ‖wz‖ + ‖wy‖ := by rw [hw_eq]; exact norm_add_le wz wy
    have hbw : b * ‖w‖ ≤ b * (b + c) := by
      have h1 : b * ‖w‖ ≤ b * ‖wz‖ + b * ‖wy‖ := by
        have := mul_le_mul_of_nonneg_left hw_le hb_pos.le
        linarith
      linarith
    exact le_of_mul_le_mul_left hbw hb_pos
  · have h1 : dist ((w : E3) + s • e₀) ((-a) • e₀) ≤ r + t := by
      rw [← hzy]
      calc dist (z + y) ((-a) • e₀)
          ≤ dist (z + y) z + dist z ((-a) • e₀) := dist_triangle (z + y) z ((-a) • e₀)
        _ = ‖y‖ + dist z ((-a) • e₀) := by rw [dist_self_add_left]
        _ ≤ t + r := add_le_add hy_norm ((mem_lensConvexBody _ _).mp hz).1
        _ = r + t := add_comm t r
    have h2 : dist ((w : E3) + s • e₀) (a • e₀) ≤ r + t := by
      rw [← hzy]
      calc dist (z + y) (a • e₀)
          ≤ dist (z + y) z + dist z (a • e₀) := dist_triangle (z + y) z (a • e₀)
        _ = ‖y‖ + dist z (a • e₀) := by rw [dist_self_add_left]
        _ ≤ t + r := add_le_add hy_norm ((mem_lensConvexBody _ _).mp hz).2
        _ = r + t := add_comm t r
    have hball : (w : E3) + s • e₀ ∈ canonLens (r + t) a ha.le (by linarith) := ⟨h1, h2⟩
    have hsq : ‖w‖ ^ 2 + (|s| + a) ^ 2 ≤ (r + t) ^ 2 :=
      (mem_canonLens_iff_orth ha.le (by linarith) w s).mp hball
    exact Real.le_sqrt_of_sq_le (by linarith)

private lemma mem_parallel_canonLens_mpr {r a t : ℝ} (ha : 0 < a) (har : a < r) (ht : 0 ≤ t)
    (w : (ℝ ∙ e₀)ᗮ) (s : ℝ)
    (hcond : |s| ≤ r + t - a ∧ ‖w‖ ≤ parallelSliceRadius r a t s) :
    (w : E3) + s • e₀ ∈
      ((canonLens r a ha.le har.le + t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3) := by
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  have hr : 0 < r := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [ConvexBody.coe_add, Set.mem_add]
  rcases hcond with ⟨hs_le, hw_le⟩
  unfold parallelSliceRadius at hw_le
  split_ifs at hw_le with hcut
  · have hts : s ^ 2 ≤ t ^ 2 := by
      have h1 : |s| ≤ t := by
        have : a * t / r ≤ t := by rw [div_le_iff₀ hr]; nlinarith
        linarith
      nlinarith [sq_abs s, abs_nonneg s]
    by_cases hwb : ‖w‖ ≤ b
    · refine ⟨(w : E3), ?_, s • e₀, ?_, rfl⟩
      · have : (w : E3) = (w : E3) + (0 : ℝ) • e₀ := by simp
        rw [this, SetLike.mem_coe, mem_canonLens_iff_orth]
        simp only [abs_zero, zero_add]
        nlinarith [hb2, norm_nonneg w]
      · rw [mem_smul_unitBall_iff ht, norm_smul, Real.norm_eq_abs, norm_e₀, mul_one]
        have : a * t / r ≤ t := by rw [div_le_iff₀ hr]; nlinarith
        linarith
    · push Not at hwb
      have hw_pos : 0 < ‖w‖ := by linarith
      let wz : (ℝ ∙ e₀)ᗮ := (b / ‖w‖) • w
      let wy : (ℝ ∙ e₀)ᗮ := ((‖w‖ - b) / ‖w‖) • w
      refine ⟨(wz : E3), ?_, (wy : E3) + s • e₀, ?_, ?_⟩
      · have : (wz : E3) = (wz : E3) + (0 : ℝ) • e₀ := by simp
        rw [this, SetLike.mem_coe, mem_canonLens_iff_orth]
        simp only [abs_zero, zero_add, wz, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hb_pos hw_pos)]
        rw [div_mul_cancel₀ b hw_pos.ne', hb2]
        linarith
      · rw [mem_smul_unitBall_iff ht]
        have hwy_norm : ‖wy‖ = ‖w‖ - b := by
          simp only [wy, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (by linarith : 0 < ‖w‖ - b) hw_pos)]
          exact div_mul_cancel₀ _ hw_pos.ne'
        have hsq : ‖(wy : E3) + s • e₀‖ ^ 2 ≤ t ^ 2 := by
          rw [norm_sq_add_smul_e₀, hwy_norm]
          have h1 : ‖w‖ - b ≤ Real.sqrt (t ^ 2 - s ^ 2) := by linarith
          have h2 : (‖w‖ - b) ^ 2 ≤ Real.sqrt (t ^ 2 - s ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h1 2
          rw [Real.sq_sqrt (by linarith)] at h2
          linarith
        nlinarith [norm_nonneg ((wy : E3) + s • e₀)]
      · have hadd : wz + wy = w := by
          simp only [wz, wy, ← add_smul]
          rw [show b / ‖w‖ + (‖w‖ - b) / ‖w‖ = 1 by field_simp [hw_pos.ne']; ring, one_smul]
        calc (wz : E3) + ((wy : E3) + s • e₀)
            = ((wz + wy : (ℝ ∙ e₀)ᗮ) : E3) + s • e₀ := by simp [add_assoc]
          _ = (w : E3) + s • e₀ := by rw [hadd]
  · push Not at hcut
    have hrt : 0 < r + t := by linarith
    have hsq_nonneg : 0 ≤ (r + t) ^ 2 - (|s| + a) ^ 2 := by
      nlinarith [abs_nonneg s]
    have hw_sq : ‖w‖ ^ 2 + (|s| + a) ^ 2 ≤ (r + t) ^ 2 := by
      have h1 : ‖w‖ ^ 2 ≤ Real.sqrt ((r + t) ^ 2 - (|s| + a) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      rw [Real.sq_sqrt hsq_nonneg] at h1
      linarith
    rcases le_total 0 s with hs | hs
    · have hs_gt : a * t / r < s := by rwa [abs_of_nonneg hs] at hcut
      let v : E3 := (w : E3) + (s + a) • e₀
      have hv_norm : ‖v‖ ≤ r + t := by
        have hv2 : ‖v‖ ^ 2 ≤ (r + t) ^ 2 := by
          rw [norm_sq_add_smul_e₀]
          rwa [abs_of_nonneg hs] at hw_sq
        nlinarith [norm_nonneg v]
      let z : E3 := (-a) • e₀ + (r / (r + t)) • v
      let y : E3 := (t / (r + t)) • v
      refine ⟨z, ?_, y, ?_, ?_⟩
      · have hz_eq : z = (((r / (r + t)) • w : (ℝ ∙ e₀)ᗮ) : E3) +
            ((r * s - a * t) / (r + t)) • e₀ := by
          simp only [z, v, Submodule.coe_smul, smul_add, smul_smul]
          have hcoef : -a + r / (r + t) * (s + a) = (r * s - a * t) / (r + t) := by
            field_simp [hrt.ne']; ring
          calc (-a) • e₀ + ((r / (r + t)) • (w : E3) + (r / (r + t) * (s + a)) • e₀)
              = (r / (r + t)) • (w : E3) + ((-a + r / (r + t) * (s + a)) • e₀) := by module
            _ = (r / (r + t)) • (w : E3) + ((r * s - a * t) / (r + t)) • e₀ := by rw [hcoef]
        have hsz_pos : 0 < (r * s - a * t) / (r + t) := by
          apply div_pos _ hrt
          have := (div_lt_iff₀ hr).mp hs_gt
          linarith
        rw [hz_eq, SetLike.mem_coe, mem_canonLens_iff_orth, abs_of_pos hsz_pos]
        have hcoef2 : (r * s - a * t) / (r + t) + a = r / (r + t) * (s + a) := by
          field_simp [hrt.ne']; ring
        rw [hcoef2, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hrt)]
        have : (r / (r + t) * ‖w‖) ^ 2 + (r / (r + t) * (s + a)) ^ 2 =
            (r / (r + t)) ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_sq_add_smul_e₀]; ring
        rw [this]
        have hv2 : ‖v‖ ^ 2 ≤ (r + t) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        calc (r / (r + t)) ^ 2 * ‖v‖ ^ 2
            ≤ (r / (r + t)) ^ 2 * (r + t) ^ 2 :=
              mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
          _ = r ^ 2 := by field_simp [hrt.ne']
      · rw [mem_smul_unitBall_iff ht, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ht hrt.le)]
        calc t / (r + t) * ‖v‖ ≤ t / (r + t) * (r + t) :=
              mul_le_mul_of_nonneg_left hv_norm (div_nonneg ht hrt.le)
          _ = t := div_mul_cancel₀ t hrt.ne'
      · calc z + y = (-a) • e₀ + ((r / (r + t) + t / (r + t)) • v) := by
              simp only [z, y, add_smul, add_assoc]
          _ = (-a) • e₀ + (1 : ℝ) • v := by
              rw [show r / (r + t) + t / (r + t) = 1 by field_simp [hrt.ne']]
          _ = (w : E3) + s • e₀ := by simp only [v, one_smul]; module
    · have hs_lt : s < -(a * t / r) := by
        rw [abs_of_nonpos hs] at hcut; linarith
      let v : E3 := (w : E3) + (s - a) • e₀
      have hv_norm : ‖v‖ ≤ r + t := by
        have hv2 : ‖v‖ ^ 2 ≤ (r + t) ^ 2 := by
          rw [norm_sq_add_smul_e₀]
          rw [abs_of_nonpos hs] at hw_sq
          have : (s - a) ^ 2 = (-s + a) ^ 2 := by ring
          linarith
        nlinarith [norm_nonneg v]
      let z : E3 := a • e₀ + (r / (r + t)) • v
      let y : E3 := (t / (r + t)) • v
      refine ⟨z, ?_, y, ?_, ?_⟩
      · have hz_eq : z = (((r / (r + t)) • w : (ℝ ∙ e₀)ᗮ) : E3) +
            ((r * s + a * t) / (r + t)) • e₀ := by
          simp only [z, v, Submodule.coe_smul, smul_add, smul_smul]
          have hcoef : a + r / (r + t) * (s - a) = (r * s + a * t) / (r + t) := by
            field_simp [hrt.ne']; ring
          calc a • e₀ + ((r / (r + t)) • (w : E3) + (r / (r + t) * (s - a)) • e₀)
              = (r / (r + t)) • (w : E3) + ((a + r / (r + t) * (s - a)) • e₀) := by module
            _ = (r / (r + t)) • (w : E3) + ((r * s + a * t) / (r + t)) • e₀ := by rw [hcoef]
        have hsz_neg : (r * s + a * t) / (r + t) < 0 := by
          apply div_neg_of_neg_of_pos _ hrt
          have : a * t / r < -s := by linarith
          have := (div_lt_iff₀ hr).mp this
          linarith
        rw [hz_eq, SetLike.mem_coe, mem_canonLens_iff_orth, abs_of_neg hsz_neg]
        have hcoef2 : -((r * s + a * t) / (r + t)) + a = r / (r + t) * (a - s) := by
          field_simp [hrt.ne']; ring
        rw [hcoef2, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hrt)]
        have : (r / (r + t) * ‖w‖) ^ 2 + (r / (r + t) * (a - s)) ^ 2 =
            (r / (r + t)) ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_sq_add_smul_e₀]; ring
        rw [this]
        have hv2 : ‖v‖ ^ 2 ≤ (r + t) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
        calc (r / (r + t)) ^ 2 * ‖v‖ ^ 2
            ≤ (r / (r + t)) ^ 2 * (r + t) ^ 2 :=
              mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
          _ = r ^ 2 := by field_simp [hrt.ne']
      · rw [mem_smul_unitBall_iff ht, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ht hrt.le)]
        calc t / (r + t) * ‖v‖ ≤ t / (r + t) * (r + t) :=
              mul_le_mul_of_nonneg_left hv_norm (div_nonneg ht hrt.le)
          _ = t := div_mul_cancel₀ t hrt.ne'
      · calc z + y = a • e₀ + ((r / (r + t) + t / (r + t)) • v) := by
              simp only [z, y, add_smul, add_assoc]
          _ = a • e₀ + (1 : ℝ) • v := by
              rw [show r / (r + t) + t / (r + t) = 1 by field_simp [hrt.ne']]
          _ = (w : E3) + s • e₀ := by simp only [v, one_smul]; module

private lemma mem_parallel_canonLens_iff {r a t : ℝ} (ha : 0 < a) (har : a < r) (ht : 0 ≤ t)
    (w : (ℝ ∙ e₀)ᗮ) (s : ℝ) :
    (w : E3) + s • e₀ ∈
        ((canonLens r a ha.le har.le + t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3) ↔
      |s| ≤ r + t - a ∧ ‖w‖ ≤ parallelSliceRadius r a t s :=
  ⟨mem_parallel_canonLens_mp ha har ht w s, mem_parallel_canonLens_mpr ha har ht w s⟩

/-! ### Section 5: Surface Area of a Two-Ball Lens (`3 * quermassintegralMixed 1`) -/

private lemma volume_orthHyperplane_closedBall {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure (ℝ ∙ e₀)ᗮ) (Metric.closedBall (0 : (ℝ ∙ e₀)ᗮ) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
  let e := Convex.orthogonalHyperplaneEquiv norm_e₀
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre : e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R =
      Metric.closedBall (0 : (ℝ ∙ e₀)ᗮ) R := by
    ext w
    simp [Metric.mem_closedBall]
  rw [← hpre, hmp.measure_preimage (measurableSet_closedBall.nullMeasurableSet)]
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Metric.closedBall 0 R) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal (EuclideanGeometry.volume_real_closedBall_fin_two 0 hR)

private lemma volume_real_parallel_canonLens {r a t : ℝ} (ha : 0 < a) (har : a < r) (ht : 0 ≤ t) :
    let b := Real.sqrt (r ^ 2 - a ^ 2)
    let I₀ := ∫ u in (0 : ℝ)..(a / r), Real.sqrt (1 - u ^ 2)
    volume.real
        ((canonLens r a ha.le har.le + t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3) =
      2 * Real.pi * (b ^ 2 * (a * t / r) + 2 * b * I₀ * t ^ 2 +
        (t ^ 2 * (a * t / r) - (a * t / r) ^ 3 / 3) +
        ((r + t) ^ 2 * (r + t - a) - (r + t) ^ 3 / 3) -
        ((r + t) ^ 2 * (a * t / r) - (a * t / r + a) ^ 3 / 3)) := by
  intro b I₀
  have hr : 0 < r := by linarith
  set c := a * t / r
  set L := r + t - a
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_le_t : c ≤ t := by
    dsimp [c]; rw [div_le_iff₀ hr]; nlinarith
  have hc_le_L : c ≤ L := by linarith
  have hL_nonneg : 0 ≤ L := by linarith
  let K : Set E3 :=
    ((canonLens r a ha.le har.le + t • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3)
  have hK_meas : NullMeasurableSet K volume :=
    (canonLens r a ha.le har.le +
      t • ConvexBody.unitBall 3).isCompact.isClosed.measurableSet.nullMeasurableSet
  let f : ℝ → ℝ := fun s ↦ if |s| ≤ L then Real.pi * (parallelSliceRadius r a t s) ^ 2 else 0
  have hsec : ∀ s : ℝ,
      (volume : Measure (ℝ ∙ e₀)ᗮ) {w : (ℝ ∙ e₀)ᗮ | (w : E3) + s • e₀ ∈ K} =
        ENNReal.ofReal (f s) := by
    intro s
    by_cases hs : |s| ≤ L
    · have hset : {w : (ℝ ∙ e₀)ᗮ | (w : E3) + s • e₀ ∈ K} =
          Metric.closedBall (0 : (ℝ ∙ e₀)ᗮ) (parallelSliceRadius r a t s) := by
        ext w
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, K,
          mem_parallel_canonLens_iff ha har ht]
        exact and_iff_right hs
      rw [hset, volume_orthHyperplane_closedBall (parallelSliceRadius_nonneg r a t s)]
      simp [f, hs]
    · have hset : {w : (ℝ ∙ e₀)ᗮ | (w : E3) + s • e₀ ∈ K} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, K,
          mem_parallel_canonLens_iff ha har ht]
        exact fun h ↦ hs h.1
      rw [hset, measure_empty]
      simp [f, hs]
  have hvol_lint : volume K = ∫⁻ s : ℝ, ENNReal.ofReal (f s) := by
    rw [TauCeti.volume_eq_lintegral_volume_hyperplaneSection e₀ norm_e₀ hK_meas]
    exact lintegral_congr hsec
  have hf_nonneg : ∀ s, 0 ≤ f s := fun s ↦ by
    dsimp [f]; split_ifs <;> positivity
  have hR_cont : Continuous (fun s ↦ parallelSliceRadius r a t s) := by
    unfold parallelSliceRadius
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro s hs
    have hts : t ^ 2 - s ^ 2 = (t * b / r) ^ 2 := by
      have hs2 : s ^ 2 = (a * t / r) ^ 2 := by
        rw [← sq_abs, hs]
      have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
      rw [hs2]; field_simp [hr.ne']; nlinarith
    have hrt : (r + t) ^ 2 - (|s| + a) ^ 2 = (b * (r + t) / r) ^ 2 := by
      have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
      rw [hs]; field_simp [hr.ne']; nlinarith
    rw [hts, hrt, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    field_simp [hr.ne']
    ring
  have hf_eq_ind : f = Set.indicator (Set.Icc (-L) L)
      (fun s ↦ Real.pi * (parallelSliceRadius r a t s) ^ 2) := by
    ext s
    simp only [f, Set.indicator, Set.mem_Icc, abs_le]
  have hf_int : Integrable f volume := by
    rw [hf_eq_ind]
    have hcont : Continuous (fun s ↦ Real.pi * (parallelSliceRadius r a t s) ^ 2) :=
      continuous_const.mul (hR_cont.pow 2)
    exact (hcont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hvol_int : volume.real K = ∫ s : ℝ, f s := by
    rw [Measure.real, hvol_lint,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
        hf_int.aestronglyMeasurable]
  rw [hvol_int, hf_eq_ind, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have heven : ∀ s : ℝ, Real.pi * (parallelSliceRadius r a t (-s)) ^ 2 =
      Real.pi * (parallelSliceRadius r a t s) ^ 2 := by
    intro s
    simp [parallelSliceRadius, abs_neg]
  have hsplit_sym : ∫ s in (-L)..L, Real.pi * (parallelSliceRadius r a t s) ^ 2 =
      2 * ∫ s in (0 : ℝ)..L, Real.pi * (parallelSliceRadius r a t s) ^ 2 := by
    have hcont : Continuous (fun s ↦ Real.pi * (parallelSliceRadius r a t s) ^ 2) :=
      continuous_const.mul (hR_cont.pow 2)
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := -L) (b := 0) (c := L)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have h2 : ∫ s in (-L)..(0 : ℝ), Real.pi * (parallelSliceRadius r a t s) ^ 2 =
        ∫ s in (0 : ℝ)..L, Real.pi * (parallelSliceRadius r a t s) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun s ↦ Real.pi * (parallelSliceRadius r a t s) ^ 2) (a := 0) (b := L)
      simp only [neg_zero, heven] at hsub
      exact hsub.symm
    linarith
  have hcont_pi : Continuous (fun s ↦ Real.pi * (parallelSliceRadius r a t s) ^ 2) :=
    continuous_const.mul (hR_cont.pow 2)
  rw [hsplit_sym, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := c) (c := L)
    (hcont_pi.intervalIntegrable _ _) (hcont_pi.intervalIntegrable _ _)]
  have hint1 : ∫ s in (0 : ℝ)..c, Real.pi * (parallelSliceRadius r a t s) ^ 2 =
      Real.pi * (b ^ 2 * c + 2 * b * I₀ * t ^ 2 + (t ^ 2 * c - c ^ 3 / 3)) := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) c,
        Real.pi * (parallelSliceRadius r a t s) ^ 2 =
          Real.pi * (b ^ 2 + 2 * b * Real.sqrt (t ^ 2 - s ^ 2) + (t ^ 2 - s ^ 2)) := by
      intro s hs
      rw [Set.uIcc_of_le hc_nonneg] at hs
      have habs : |s| ≤ a * t / r := by rw [abs_of_nonneg hs.1]; exact hs.2
      have hts : 0 ≤ t ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2, hc_le_t]
      unfold parallelSliceRadius
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd habs h)]
      congr 1
      have hsq : Real.sqrt (t ^ 2 - s ^ 2) ^ 2 = t ^ 2 - s ^ 2 := Real.sq_sqrt hts
      nlinarith
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hcont1 : Continuous (fun _ : ℝ ↦ b ^ 2) := continuous_const
    have hcont2 : Continuous (fun s : ℝ ↦ 2 * b * Real.sqrt (t ^ 2 - s ^ 2)) := by fun_prop
    have hcont12 : Continuous (fun s : ℝ ↦ b ^ 2 + 2 * b * Real.sqrt (t ^ 2 - s ^ 2)) := by fun_prop
    have hcont3 : Continuous (fun s : ℝ ↦ t ^ 2 - s ^ 2) := by fun_prop
    rw [intervalIntegral.integral_add
        (hcont12.intervalIntegrable _ _) (hcont3.intervalIntegrable _ _),
      intervalIntegral.integral_add
        (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hpart1 : ∫ _ in (0 : ℝ)..c, b ^ 2 = b ^ 2 * c := by
      simp [mul_comm]
    have hpart2 : ∫ s in (0 : ℝ)..c, 2 * b * Real.sqrt (t ^ 2 - s ^ 2) = 2 * b * I₀ * t ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp [c]
      · have hsub : ∫ s in (0 : ℝ)..c, Real.sqrt (t ^ 2 - s ^ 2) =
            t ^ 2 * I₀ := by
          have hc_eq : c = t * (a / r) := by dsimp [c]; ring
          rw [hc_eq, show (0 : ℝ) = t * 0 by ring]
          have hcomp := intervalIntegral.integral_comp_mul_left
            (fun s ↦ Real.sqrt (t ^ 2 - s ^ 2)) (a := (0 : ℝ)) (b := a / r) ht_pos.ne'
          have hsimp : ∀ u : ℝ, Real.sqrt (t ^ 2 - (t * u) ^ 2) = t * Real.sqrt (1 - u ^ 2) := by
            intro u
            rw [show t ^ 2 - (t * u) ^ 2 = t ^ 2 * (1 - u ^ 2) by ring,
              Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht_pos.le]
          simp_rw [hsimp, intervalIntegral.integral_const_mul] at hcomp
          have : t * (t * I₀) = ∫ s in (t * 0)..(t * (a / r)), Real.sqrt (t ^ 2 - s ^ 2) := by
            have := congrArg (fun x ↦ t * x) hcomp
            simpa [I₀, mul_assoc, mul_inv_cancel_left₀ ht_pos.ne'] using this
          linarith
        rw [hsub]
        ring
    have hpart3 : ∫ s in (0 : ℝ)..c, (t ^ 2 - s ^ 2) = t ^ 2 * c - c ^ 3 / 3 := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) c,
          HasDerivAt (fun x ↦ t ^ 2 * x - x ^ 3 / 3) (t ^ 2 - s ^ 2) s := by
        intro s _
        have h1 : HasDerivAt (fun x ↦ t ^ 2 * x) (t ^ 2) s := by
          simpa using (hasDerivAt_id s).const_mul (t ^ 2)
        have h2 : HasDerivAt (fun x ↦ x ^ 3 / 3) (s ^ 2) s := by
          convert ((hasDerivAt_pow 3 s).div_const 3) using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont3.intervalIntegrable _ _)]
      ring
    rw [hpart1, hpart2, hpart3]
  have hint2 : ∫ s in c..L, Real.pi * (parallelSliceRadius r a t s) ^ 2 =
      Real.pi * (((r + t) ^ 2 * L - (r + t) ^ 3 / 3) -
        ((r + t) ^ 2 * c - (c + a) ^ 3 / 3)) := by
    have hcongr : ∀ s ∈ Set.uIcc c L,
        Real.pi * (parallelSliceRadius r a t s) ^ 2 =
          Real.pi * ((r + t) ^ 2 - (s + a) ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le hc_le_L] at hs
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hsq_nn : 0 ≤ (r + t) ^ 2 - (s + a) ^ 2 := by nlinarith [hs.2]
      by_cases heq : s = c
      · subst heq
        have habs : |c| ≤ a * t / r := by rw [abs_of_nonneg hc_nonneg]
        unfold parallelSliceRadius
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd habs h)]
        congr 1
        have hts : t ^ 2 - c ^ 2 = (t * b / r) ^ 2 := by
          have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
          dsimp [c]; field_simp [hr.ne']; nlinarith
        rw [hts, Real.sqrt_sq (by positivity)]
        have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
        dsimp [c]; field_simp [hr.ne']; nlinarith
      · have hgt : ¬(|s| ≤ a * t / r) := by
          rw [abs_of_nonneg hs0]
          exact not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm heq))
        unfold parallelSliceRadius
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), abs_of_nonneg hs0, Real.sq_sqrt hsq_nn]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ s ∈ Set.uIcc c L,
        HasDerivAt (fun x ↦ (r + t) ^ 2 * x - (x + a) ^ 3 / 3)
          ((r + t) ^ 2 - (s + a) ^ 2) s := by
      intro s _
      have h1 : HasDerivAt (fun x ↦ (r + t) ^ 2 * x) ((r + t) ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((r + t) ^ 2)
      have h2 : HasDerivAt (fun x ↦ (x + a) ^ 3 / 3) ((s + a) ^ 2) s := by
        have hlin : HasDerivAt (fun x ↦ x + a) 1 s := (hasDerivAt_id s).add_const a
        convert (((hlin.pow 3).div_const 3)) using 1; ring
      exact h1.sub h2
    have hcont : Continuous (fun s ↦ (r + t) ^ 2 - (s + a) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hLa : L + a = r + t := by dsimp [L]; ring
    rw [hLa]
  rw [hint1, hint2]
  ring

private lemma three_mul_quermassintegralMixed_canonLens {r a : ℝ} (ha : 0 < a) (har : a < r) :
    3 * (canonLens r a ha.le har.le).quermassintegralMixed 1 =
      4 * Real.pi * r ^ 2 - 4 * Real.pi * r * a := by
  have hr : 0 < r := by linarith
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  set I₀ := ∫ u in (0 : ℝ)..(a / r), Real.sqrt (1 - u ^ 2)
  let L₀ := canonLens r a ha.le har.le
  let P : ℝ → ℝ := fun t ↦
    2 * Real.pi * (b ^ 2 * (a * t / r) + 2 * b * I₀ * t ^ 2 +
      (t ^ 2 * (a * t / r) - (a * t / r) ^ 3 / 3) +
      ((r + t) ^ 2 * (r + t - a) - (r + t) ^ 3 / 3) -
      ((r + t) ^ 2 * (a * t / r) - (a * t / r + a) ^ 3 / 3))
  have hderiv_vol := ConvexBody.hasDerivWithinAt_volume_real_add_smul (n := 3)
    (by norm_num) L₀ (ConvexBody.unitBall 3)
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ volume.real ((L₀ + max t 0 • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3))
      P (Set.Ici 0) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    dsimp only
    rw [max_eq_left ht0]
    exact volume_real_parallel_canonLens ha har ht0
  have hP_deriv : HasDerivAt P (4 * Real.pi * r ^ 2 - 4 * Real.pi * r * a) 0 := by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ a * t / r) (a / r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      exact h1.div_const r
    have hd1 : HasDerivAt (fun t : ℝ ↦ b ^ 2 * (a * t / r)) (b ^ 2 * (a / r)) 0 :=
      hd_lin.const_mul (b ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * b * I₀ * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * b * I₀)
    have hd3a : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (a * t / r)) 0 0 := by
      have h := HasDerivAt.mul (hasDerivAt_pow 2 (0 : ℝ)) hd_lin
      convert h using 1
      norm_num
    have hd3b : HasDerivAt (fun t : ℝ ↦ (a * t / r) ^ 3 / 3) 0 0 := by
      have h := (hd_lin.pow 3).div_const 3
      convert h using 1
      norm_num
    have hd_rt : HasDerivAt (fun t : ℝ ↦ r + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add r
    have hd_rt2 : HasDerivAt (fun t : ℝ ↦ (r + t) ^ 2) (2 * r) 0 := by
      have h := hd_rt.pow 2
      convert h using 1
      norm_num
    have hd_rta : HasDerivAt (fun t : ℝ ↦ r + t - a) 1 0 :=
      hd_rt.sub_const a
    have hd4a : HasDerivAt (fun t : ℝ ↦ (r + t) ^ 2 * (r + t - a))
        (2 * r * (r - a) + r ^ 2) 0 := by
      have h := hd_rt2.mul hd_rta
      convert h using 1
      ring
    have hd4b : HasDerivAt (fun t : ℝ ↦ (r + t) ^ 3 / 3) (r ^ 2) 0 := by
      have h := (hd_rt.pow 3).div_const 3
      convert h using 1
      norm_num
    have hd5a : HasDerivAt (fun t : ℝ ↦ (r + t) ^ 2 * (a * t / r)) (r ^ 2 * (a / r)) 0 := by
      have h := hd_rt2.mul hd_lin
      convert h using 1
      ring
    have hd5b : HasDerivAt (fun t : ℝ ↦ (a * t / r + a) ^ 3 / 3) (a ^ 2 * (a / r)) 0 := by
      have h := ((hd_lin.add_const a).pow 3).div_const 3
      convert h using 1
      norm_num
      ring
    have hd_all :=
      (((((hd1.add hd2).add (hd3a.sub hd3b)).add (hd4a.sub hd4b)).sub
        (hd5a.sub hd5b)).const_mul (2 * Real.pi))
    convert hd_all using 1
    field_simp [hr.ne']
    nlinarith [hb2]
  have hP_within : HasDerivWithinAt
      (fun t : ℝ ↦ volume.real ((L₀ + max t 0 • ConvexBody.unitBall 3 : ConvexBody E3) : Set E3))
      (4 * Real.pi * r ^ 2 - 4 * Real.pi * r * a) (Set.Ici 0) 0 :=
    hP_deriv.hasDerivWithinAt.congr hcongr (hcongr Set.self_mem_Ici)
  have heq := UniqueDiffWithinAt.eq_deriv (Set.Ici (0 : ℝ))
    (uniqueDiffWithinAt_Ici (0 : ℝ)) hderiv_vol hP_within
  have hqm : (3 : ℝ) * ConvexBody.mixedVolume
      (fun i : Fin 3 ↦ if i.1 < 3 - 1 then L₀ else ConvexBody.unitBall 3) =
      3 * L₀.quermassintegralMixed 1 := by
    rw [ConvexBody.quermassintegralMixed_def]
    congr 2
    funext i
    have : (i.1 < 3 - 1) ↔ (i.1 + 1 < 3) := by omega
    simp [this]
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num] at heq
  linarith [heq, hqm]

/-- Exact surface area `3 * quermassintegralMixed 1` of the intersection of two equal-radius closed
balls in `ℝ³` with center distance `e = dist v₁ v₂` satisfying `0 ≤ e < 2 * r`. -/
theorem three_mul_quermassintegralMixed_lens
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r e : ℝ}
    (he : 0 ≤ e) (her : e < 2 * r) (hdist : dist v₁ v₂ = e) :
    3 * (lensConvexBody (by linarith : dist v₁ v₂ ≤ 2 * r) (by linarith)).quermassintegralMixed 1 =
      4 * Real.pi * r ^ 2 - 2 * Real.pi * r * e := by
  have hr : 0 < r := by linarith
  rcases he.eq_or_lt with rfl | he_pos
  · have hv : v₁ = v₂ := dist_eq_zero.mp hdist
    subst hv
    have heq : lensConvexBody (by linarith : dist v₁ v₁ ≤ 2 * r) (by linarith) =
        v₁ +ᵥ (r • ConvexBody.unitBall 3) := by
      ext x
      rw [coe_lensConvexBody, Set.inter_self, ConvexBody.coe_vadd, Set.mem_vadd_set]
      constructor
      · intro hx
        refine ⟨x - v₁, (mem_smul_unitBall_iff hr.le).mpr ?_, add_sub_cancel v₁ x⟩
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      · rintro ⟨y, hy, rfl⟩
        have hyn := (mem_smul_unitBall_iff hr.le).mp hy
        simpa [Metric.mem_closedBall, dist_eq_norm] using hyn
    rw [heq, ConvexBody.quermassintegralMixed_vadd,
      ConvexBody.quermassintegralMixed_smul (by norm_num : 1 ≤ 3) hr.le,
      ConvexBody.quermassintegralMixed_unitBall]
    have hvol : ConvexBody.unitBallVol 3 = 4 * Real.pi / 3 := by
      rw [← ConvexBody.volume_real_unitBall_eq 3, ConvexBody.coe_unitBall,
        ConvexBody.volume_real_closedBall_fin_three 0 zero_le_one]
      ring
    rw [hvol]
    norm_num
    ring
  · obtain ⟨m, U, halign⟩ := exists_rigid_align_lens he_pos her hdist
    rw [halign, ConvexBody.quermassintegralMixed_vadd,
      ConvexBody.quermassintegralMixed_linearIsometryEquiv,
      three_mul_quermassintegralMixed_canonLens (by linarith) (by linarith)]
    ring

/-! ### Section 6: Integrated Mean Curvature of a Two-Ball Lens (`4 * π * meanRadius`) -/

private lemma innerSupportFun_canonLens {r a : ℝ} (ha : 0 < a) (har : a < r)
    (θ : Metric.sphere (0 : E3) 1) :
    (canonLens r a ha.le har.le).innerSupportFun θ.1 =
      if |θ.1 0| ≤ a / r then
        Real.sqrt (r ^ 2 - a ^ 2) * Real.sqrt (1 - (θ.1 0) ^ 2)
      else
        r - a * |θ.1 0| := by
  have hr : 0 < r := by linarith
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hθ_norm : ‖θ.1‖ = 1 := by simp
  let θp : (ℝ ∙ e₀)ᗮ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm θ.1).1
  let θ0 : ℝ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm θ.1).2
  have hθ0_eq : θ0 = θ.1 0 := by
    dsimp [θ0]
    rw [TauCeti.orthogonalLineEquiv_symm_snd, inner_e₀]
  have hθ_eq : (θp : E3) + θ0 • e₀ = θ.1 := by
    rw [← TauCeti.orthogonalLineEquiv_apply e₀ norm_e₀]
    exact (TauCeti.orthogonalLineEquiv e₀ norm_e₀).apply_symm_apply θ.1
  have hθp_sq : ‖θp‖ ^ 2 + θ0 ^ 2 = 1 := by
    rw [← norm_sq_add_smul_e₀ θp θ0, hθ_eq, hθ_norm, one_pow]
  have hθp_norm : ‖θp‖ = Real.sqrt (1 - θ0 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg θp)]
    congr 1; linarith
  rw [ConvexBody.innerSupportFun_def]
  split_ifs with hcut
  · apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ (canonLens r a ha.le har.le).nonempty) ?_
      rintro _ ⟨x, hx, rfl⟩
      let wx : (ℝ ∙ e₀)ᗮ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm x).1
      let sx : ℝ := ((TauCeti.orthogonalLineEquiv e₀ norm_e₀).symm x).2
      have hx_eq : (wx : E3) + sx • e₀ = x := by
        rw [← TauCeti.orthogonalLineEquiv_apply e₀ norm_e₀]
        exact (TauCeti.orthogonalLineEquiv e₀ norm_e₀).apply_symm_apply x
      have hx_mem : ‖wx‖ ^ 2 + (|sx| + a) ^ 2 ≤ r ^ 2 :=
        (mem_canonLens_iff_orth ha.le har.le wx sx).mp (by rwa [hx_eq])
      have hcs : b * ‖wx‖ + a * |sx| ≤ b ^ 2 := by
        simpa [b, hb2] using cauchy_bound_canonLens ha har hx_mem
      have hθ_ineq : b * |θ0| ≤ a * ‖θp‖ := by
        have h1 : |θ0| * r ≤ a := by
          rw [hθ0_eq]; exact (le_div_iff₀ hr).mp hcut
        have h3 : r ^ 2 * θ0 ^ 2 ≤ a ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, sq_abs] at hsq
          linarith
        have h2 : (b * |θ0|) ^ 2 ≤ (a * ‖θp‖) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs, hb2]
          nlinarith [hθp_sq]
        nlinarith [mul_nonneg hb_pos.le (abs_nonneg θ0), mul_nonneg ha.le (norm_nonneg θp)]
      have hinner : ⟪x, θ.1⟫ = ⟪(wx : E3), (θp : E3)⟫ + sx * θ0 := by
        rw [← hx_eq, ← hθ_eq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, norm_e₀, one_pow, mul_one,
          show ⟪(wx : E3), e₀⟫ = 0 from by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp wx.2),
          show ⟪e₀, (θp : E3)⟫ = 0 from
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp θp.2]
        ring
      have hbd : ⟪x, θ.1⟫ ≤ ‖wx‖ * ‖θp‖ + |sx| * |θ0| := by
        rw [hinner]
        have h1 : ⟪(wx : E3), (θp : E3)⟫ ≤ ‖wx‖ * ‖θp‖ := by
          calc ⟪(wx : E3), (θp : E3)⟫ ≤ |⟪(wx : E3), (θp : E3)⟫| := le_abs_self _
            _ ≤ ‖(wx : E3)‖ * ‖(θp : E3)‖ := abs_real_inner_le_norm _ _
            _ = ‖wx‖ * ‖θp‖ := rfl
        have h2 : sx * θ0 ≤ |sx| * |θ0| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith
      have hmul : b * ⟪x, θ.1⟫ ≤ b * (b * ‖θp‖) := by
        calc b * ⟪x, θ.1⟫
            ≤ b * (‖wx‖ * ‖θp‖ + |sx| * |θ0|) := mul_le_mul_of_nonneg_left hbd hb_pos.le
          _ = (b * ‖wx‖) * ‖θp‖ + |sx| * (b * |θ0|) := by ring
          _ ≤ (b * ‖wx‖) * ‖θp‖ + |sx| * (a * ‖θp‖) := by
                gcongr
          _ = (b * ‖wx‖ + a * |sx|) * ‖θp‖ := by ring
          _ ≤ b ^ 2 * ‖θp‖ := mul_le_mul_of_nonneg_right hcs (norm_nonneg θp)
          _ = b * (b * ‖θp‖) := by ring
      have := le_of_mul_le_mul_left hmul hb_pos
      rwa [hθp_norm, hθ0_eq] at this
    · have hθp_pos : 0 < ‖θp‖ := by
        have h1 : |θ0| < 1 := by
          rw [hθ0_eq]
          calc |θ.1 0| ≤ a / r := hcut
            _ < 1 := (div_lt_one hr).mpr har
        have h2 : θ0 ^ 2 < 1 := by nlinarith [sq_abs θ0, abs_nonneg θ0]
        nlinarith [hθp_sq, norm_nonneg θp]
      let xw : (ℝ ∙ e₀)ᗮ := (b / ‖θp‖) • θp
      have hx_mem : (xw : E3) ∈ (canonLens r a ha.le har.le : Set E3) := by
        have : (xw : E3) = (xw : E3) + (0 : ℝ) • e₀ := by simp
        rw [this, SetLike.mem_coe, mem_canonLens_iff_orth]
        simp only [abs_zero, zero_add, xw, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hb_pos hθp_pos), div_mul_cancel₀ b hθp_pos.ne', hb2]
        linarith
      have hx_val : ⟪(xw : E3), θ.1⟫ = b * Real.sqrt (1 - (θ.1 0) ^ 2) := by
        have h1 : ⟪(xw : E3), θ.1⟫ = b / ‖θp‖ * ‖θp‖ ^ 2 := by
          rw [← hθ_eq, inner_add_right, inner_smul_right,
            show ⟪(xw : E3), e₀⟫ = 0 from by
              rw [real_inner_comm]
              exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp xw.2,
            mul_zero, add_zero]
          simp only [xw, Submodule.coe_smul, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          rfl
        rw [h1, show b / ‖θp‖ * ‖θp‖ ^ 2 = b * ‖θp‖ by field_simp [hθp_pos.ne'], hθp_norm, hθ0_eq]
      rw [← hx_val]
      refine le_csSup ?_ ⟨(xw : E3), hx_mem, rfl⟩
      exact ((canonLens r a ha.le har.le).isCompact.image
        (continuous_id.inner continuous_const)).bddAbove
  · push Not at hcut
    apply le_antisymm
    · refine csSup_le (Set.Nonempty.image _ (canonLens r a ha.le har.le).nonempty) ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases le_total 0 (θ.1 0) with h0 | h0
      · rw [abs_of_nonneg h0]
        have hx1 : ‖x - (-a) • e₀‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using ((mem_lensConvexBody _ _).mp hx).1
        have hdecomp : ⟪x, θ.1⟫ = ⟪x - (-a) • e₀, θ.1⟫ - a * θ.1 0 := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_e₀]
          ring
        have hcs : ⟪x - (-a) • e₀, θ.1⟫ ≤ r := by
          calc ⟪x - (-a) • e₀, θ.1⟫ ≤ |⟪x - (-a) • e₀, θ.1⟫| := le_abs_self _
            _ ≤ ‖x - (-a) • e₀‖ * ‖θ.1‖ := abs_real_inner_le_norm _ _
            _ = ‖x - (-a) • e₀‖ := by rw [hθ_norm, mul_one]
            _ ≤ r := hx1
        linarith
      · rw [abs_of_nonpos h0]
        have hx2 : ‖x - a • e₀‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using ((mem_lensConvexBody _ _).mp hx).2
        have hdecomp : ⟪x, θ.1⟫ = ⟪x - a • e₀, θ.1⟫ + a * θ.1 0 := by
          rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_e₀]
          ring
        have hcs : ⟪x - a • e₀, θ.1⟫ ≤ r := by
          calc ⟪x - a • e₀, θ.1⟫ ≤ |⟪x - a • e₀, θ.1⟫| := le_abs_self _
            _ ≤ ‖x - a • e₀‖ * ‖θ.1‖ := abs_real_inner_le_norm _ _
            _ = ‖x - a • e₀‖ := by rw [hθ_norm, mul_one]
            _ ≤ r := hx2
        linarith
    · rcases le_total 0 (θ.1 0) with h0 | h0
      · rw [abs_of_nonneg h0] at hcut ⊢
        let x : E3 := (-a) • e₀ + r • θ.1
        have hx_mem : x ∈ (canonLens r a ha.le har.le : Set E3) := by
          refine ⟨?_, ?_⟩
          · simp [x, Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos hr, hθ_norm]
          · rw [Metric.mem_closedBall, dist_eq_norm,
              show x - a • e₀ = r • θ.1 - (2 * a) • e₀ by dsimp [x]; module]
            have hsq : ‖r • θ.1 - (2 * a) • e₀‖ ^ 2 ≤ r ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hr, abs_of_pos (by linarith : 0 < 2 * a), hθ_norm, norm_e₀, mul_one,
                mul_one, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_e₀_right]
              have h1 : a < θ.1 0 * r := (div_lt_iff₀ hr).mp hcut
              nlinarith
            nlinarith [norm_nonneg (r • θ.1 - (2 * a) • e₀)]
        have hx_val : ⟪x, θ.1⟫ = r - a * θ.1 0 := by
          dsimp [x]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, inner_e₀, real_inner_self_eq_norm_sq, hθ_norm]
          ring
        rw [← hx_val]
        refine le_csSup ?_ ⟨x, hx_mem, rfl⟩
        exact ((canonLens r a ha.le har.le).isCompact.image
          (continuous_id.inner continuous_const)).bddAbove
      · rw [abs_of_nonpos h0] at hcut ⊢
        let x : E3 := a • e₀ + r • θ.1
        have hx_mem : x ∈ (canonLens r a ha.le har.le : Set E3) := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm,
              show x - (-a) • e₀ = r • θ.1 + (2 * a) • e₀ by dsimp [x]; module]
            have hsq : ‖r • θ.1 + (2 * a) • e₀‖ ^ 2 ≤ r ^ 2 := by
              rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hr, abs_of_pos (by linarith : 0 < 2 * a), hθ_norm, norm_e₀, mul_one,
                mul_one, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_e₀_right]
              have h1 : a < -(θ.1 0) * r := (div_lt_iff₀ hr).mp hcut
              nlinarith
            nlinarith [norm_nonneg (r • θ.1 + (2 * a) • e₀)]
          · simp [x, Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos hr, hθ_norm]
        have hx_val : ⟪x, θ.1⟫ = r - a * (-θ.1 0) := by
          dsimp [x]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, inner_e₀, real_inner_self_eq_norm_sq, hθ_norm]
          ring
        rw [← hx_val]
        refine le_csSup ?_ ⟨x, hx_mem, rfl⟩
        exact ((canonLens r a ha.le har.le).isCompact.image
          (continuous_id.inner continuous_const)).bddAbove

private lemma map_eval_zero_uniformSphereMeasure_fin3 :
    (TauCeti.Probability.uniformSphereMeasure E3).map
      (fun u : Metric.sphere (0 : E3) 1 ↦ u.val 0) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
  rw [TauCeti.Probability.map_eval_uniformSphereMeasure (0 : Fin 3)]
  have hcard : ((Fintype.card (Fin 3) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hcard, TauCeti.Probability.betaMeasure_one_one,
    show (fun x : ℝ ↦ -1 + 2 * x) = fun x : ℝ ↦ -1 + (1 - (-1)) * x by ext x; ring]
  exact TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)

private lemma meanRadius_canonLens {r a : ℝ} (ha : 0 < a) (har : a < r) :
    (canonLens r a ha.le har.le).meanRadius =
      r - a + (Real.sqrt (r ^ 2 - a ^ 2) / 2) * (Real.pi / 2 - Real.arccos (a / r)) := by
  have hr : 0 < r := by linarith
  set b := Real.sqrt (r ^ 2 - a ^ 2)
  set α := a / r
  have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hα_pos : 0 < α := div_pos ha hr
  have hα_lt : α < 1 := (div_lt_one hr).mpr har
  let g : ℝ → ℝ := fun t ↦ if |t| ≤ α then b * Real.sqrt (1 - t ^ 2) else r - a * |t|
  have hg_cont : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
    intro t ht
    have h1 : 1 - t ^ 2 = (b / r) ^ 2 := by
      have ht2 : t ^ 2 = α ^ 2 := by rw [← sq_abs, ht]
      rw [ht2]; dsimp [α]; field_simp [hr.ne']; nlinarith [hb2]
    rw [h1, Real.sqrt_sq (by positivity), ht]
    dsimp [α]; field_simp [hr.ne']; nlinarith [hb2]
  have hmean : (canonLens r a ha.le har.le).meanRadius =
      ∫ t in (0 : ℝ)..1, g t := by
    rw [ConvexBody.meanRadius_def]
    have hfun : (fun θ : Metric.sphere (0 : E3) 1 ↦
        (canonLens r a ha.le har.le).innerSupportFun θ.1) =
        fun θ ↦ g (θ.1 0) := funext fun θ ↦ innerSupportFun_canonLens ha har θ
    rw [hfun]
    have hmeas : AEMeasurable (fun θ : Metric.sphere (0 : E3) 1 ↦ θ.1 0)
        (TauCeti.Probability.uniformSphereMeasure E3) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        continuous_subtype_val).aemeasurable
    have hpush := integral_map hmeas hg_cont.aestronglyMeasurable
    rw [map_eval_zero_uniformSphereMeasure_fin3] at hpush
    rw [← hpush, TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
    have heven : ∀ t : ℝ, g (-t) = g t := fun t ↦ by simp [g, abs_neg]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hneg : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
      have hsub := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero, heven] at hsub
      exact hsub.symm
    rw [smul_eq_mul, ← hsplit, hneg]
    ring
  rw [hmean, ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := 0) (b := α) (c := 1)
    (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
  have hint1 : ∫ t in (0 : ℝ)..α, g t =
      (b / 2) * (α * (b / r) + (Real.pi / 2 - Real.arccos α)) := by
    have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) α, g t = b * Real.sqrt (1 - t ^ 2) := by
      intro t ht
      rw [Set.uIcc_of_le hα_pos.le] at ht
      simp [g, abs_of_nonneg ht.1, ht.2]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt (fun x ↦ (b / 2) * (x * Real.sqrt (1 - x ^ 2) + Real.arcsin x))
          (b * Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hα_pos.le] at ht
      have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hα_lt
      have ht_gt : -1 < t := by linarith [ht.1]
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith
      have hsq_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt2_pos
      have hd_poly : HasDerivAt (fun x ↦ 1 - x ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1; ring
      have hd_sqrt : HasDerivAt (fun x ↦ Real.sqrt (1 - x ^ 2))
          ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2))) t :=
        hd_poly.sqrt h1mt2_pos.ne'
      have hd_prod : HasDerivAt (fun x ↦ x * Real.sqrt (1 - x ^ 2))
          (1 * Real.sqrt (1 - t ^ 2) + t * ((-2 * t) / (2 * Real.sqrt (1 - t ^ 2)))) t :=
        (hasDerivAt_id t).mul hd_sqrt
      have hd_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
        Real.hasDerivAt_arcsin ht_gt.ne' ht_lt1.ne
      convert ((hd_prod.add hd_asin).const_mul (b / 2)) using 1
      have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt2_pos.le
      field_simp [hsq_pos.ne']
      rw [hsq]
      ring
    have hcont : Continuous (fun t ↦ b * Real.sqrt (1 - t ^ 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hsqrt_α : Real.sqrt (1 - α ^ 2) = b / r := by
      rw [show 1 - α ^ 2 = (b / r) ^ 2 by dsimp [α]; field_simp [hr.ne']; nlinarith [hb2],
        Real.sqrt_sq (by positivity)]
    have hasin : Real.arcsin α = Real.pi / 2 - Real.arccos α := by
      linarith [Real.arccos_eq_pi_div_two_sub_arcsin α]
    simp [hsqrt_α, hasin]
  have hint2 : ∫ t in α..1, g t = (r - a / 2) - (r * α - a / 2 * α ^ 2) := by
    have hcongr : ∀ t ∈ Set.uIcc α 1, g t = r - a * t := by
      intro t ht
      rw [Set.uIcc_of_le hα_lt.le] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      by_cases heq : t = α
      · subst heq
        simp only [g, abs_of_nonneg hα_pos.le, le_rfl, ↓reduceIte]
        rw [show 1 - α ^ 2 = (b / r) ^ 2 by dsimp [α]; field_simp [hr.ne']; nlinarith [hb2],
          Real.sqrt_sq (by positivity)]
        dsimp [α]; field_simp [hr.ne']; nlinarith [hb2]
      · have hgt : ¬(|t| ≤ α) := by
          rw [abs_of_nonneg ht0]
          exact not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm heq))
        dsimp only [g]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt), abs_of_nonneg ht0]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc α 1,
        HasDerivAt (fun x ↦ r * x - a / 2 * x ^ 2) (r - a * t) t := by
      intro t _
      have h1 : HasDerivAt (fun x ↦ r * x) r t := by
        simpa using (hasDerivAt_id t).const_mul r
      have h2 : HasDerivAt (fun x ↦ a / 2 * x ^ 2) (a * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (a / 2) using 1; ring
      exact h1.sub h2
    have hcont : Continuous (fun t ↦ r - a * t) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    ring
  rw [hint1, hint2]
  dsimp [α]
  field_simp [hr.ne']
  nlinarith [hb2]

/-- Exact integrated mean curvature `4 * π * meanRadius` of the intersection of two equal-radius
closed balls in `ℝ³` with center distance `e = dist v₁ v₂` satisfying `0 ≤ e < 2 * r`. -/
theorem four_mul_pi_mul_meanRadius_lens
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {r e : ℝ}
    (he : 0 ≤ e) (her : e < 2 * r) (hdist : dist v₁ v₂ = e) :
    4 * Real.pi * (lensConvexBody (by linarith : dist v₁ v₂ ≤ 2 * r) (by linarith)).meanRadius =
      4 * Real.pi * r -
        2 * Real.pi * (e - Real.sqrt (r ^ 2 - (e / 2) ^ 2) *
          (Real.pi / 2 - Real.arccos (e / (2 * r)))) := by
  have hr : 0 < r := by linarith
  rcases he.eq_or_lt with rfl | he_pos
  · have hv : v₁ = v₂ := dist_eq_zero.mp hdist
    subst hv
    have heq : lensConvexBody (by linarith : dist v₁ v₁ ≤ 2 * r) (by linarith) =
        ConvexBody.closedBall v₁ r hr.le := by
      ext x
      simp [coe_lensConvexBody, ConvexBody.coe_closedBall]
    rw [heq, ConvexBody.meanRadius_closedBall_center v₁ hr.le]
    simp [Real.arccos_zero]
  · obtain ⟨m, U, halign⟩ := exists_rigid_align_lens he_pos her hdist
    rw [halign, vadd_eq_singleton_add, ConvexBody.meanRadius_translate,
      ConvexBody.meanRadius_map_linearIsometryEquiv,
      meanRadius_canonLens (by linarith) (by linarith),
      show e / 2 / r = e / (2 * r) by ring]
    ring

/-! ### Section 7: Concrete Non-Vacuity Witness -/

private lemma dist_zero_spatialPt_one :
    dist (0 : EuclideanSpace ℝ (Fin 3)) (IntegralGeometry.spatialPt 1 0 0) = 1 := by
  rw [dist_zero_left]
  exact norm_e₀

/-- Non-vacuity witness: two unit closed balls in `ℝ³` at center distance `1` yield exact volume
`5π / 12`, surface area `2π`, integrated mean curvature `2π + (√3 / 6) π²`, and Euler
characteristic `1`. -/
theorem lens_unitBalls_measures_witness :
    let L := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      Metric.closedBall (IntegralGeometry.spatialPt 1 0 0) 1
    let Lcb := lensConvexBody (v₁ := (0 : EuclideanSpace ℝ (Fin 3)))
      (v₂ := IntegralGeometry.spatialPt 1 0 0) (r := 1)
      (by rw [dist_zero_spatialPt_one]; norm_num) zero_le_one
    volume.real L = 5 * Real.pi / 12 ∧
      3 * Lcb.quermassintegralMixed 1 = 2 * Real.pi ∧
      4 * Real.pi * Lcb.meanRadius = 2 * Real.pi + Real.sqrt 3 / 6 * Real.pi ^ 2 ∧
      IntegralGeometry.hadwigerEuler3D L = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [volume_real_closedBall_inter_closedBall_fin_three (r := 1) (e := 1)
      zero_le_one (by norm_num) dist_zero_spatialPt_one]
    ring
  · rw [three_mul_quermassintegralMixed_lens (r := 1) (e := 1)
      zero_le_one (by norm_num) dist_zero_spatialPt_one]
    ring
  · rw [four_mul_pi_mul_meanRadius_lens (r := 1) (e := 1)
      zero_le_one (by norm_num) dist_zero_spatialPt_one]
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - (1 / 2) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 : ℝ) ^ 2 - (1 / 2) ^ 2 = 3 / 4 by norm_num,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have harccos : Real.arccos ((1 : ℝ) / (2 * 1)) = Real.pi / 3 := by
      rw [show (1 : ℝ) / (2 * 1) = Real.cos (Real.pi / 3) by
        rw [Real.cos_pi_div_three]; norm_num]
      exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
    rw [hsqrt, harccos]
    ring
  · exact hadwigerEuler3D_closedBall_inter_closedBall zero_le_one
      (by rw [dist_zero_spatialPt_one]; norm_num)

end Papers.arxiv_2412_20181
