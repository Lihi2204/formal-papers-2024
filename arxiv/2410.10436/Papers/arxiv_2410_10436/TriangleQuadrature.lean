module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# 2D Hausdorff Surface Integration and 3D Triangulated Centroid Quadrature

Composite centroid quadrature on 3D triangulated surfaces with respect to the $2$-dimensional
Euclidean Hausdorff measure $\mu_{\mathrm{HE}}^2$ (`sn-article.tex`,
`\label{lemma:midpoint}`).

## Main declarations

* Reference & physical triangles: `Papers.arxiv_2410_10436.unitRefTriangle`,
  `Papers.arxiv_2410_10436.triangleElem`, `Papers.arxiv_2410_10436.convex_triangleElem`,
  `Papers.arxiv_2410_10436.isCompact_triangleElem`,
  `Papers.arxiv_2410_10436.measurableSet_triangleElem`,
  `Papers.arxiv_2410_10436.triangleCentroid`,
  `Papers.arxiv_2410_10436.triangleCentroid_mem_triangleElem`,
  `Papers.arxiv_2410_10436.triangleAreaDouble`,
  `Papers.arxiv_2410_10436.triangleAreaDouble_sq_eq_cross_sq`.
* 2D Hausdorff integration & single-triangle centroid bound:
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_two_triangleElem`,
  `Papers.arxiv_2410_10436.toReal_euclideanHausdorffMeasure_two_triangleElem`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_two_triangleElem_lt_top`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_two_segment_eq_zero`,
  `Papers.arxiv_2410_10436.integral_triangleElem_muHE_two`,
  `Papers.arxiv_2410_10436.integral_sub_triangleCentroid_eq_zero`,
  `Papers.arxiv_2410_10436.abs_integral_triangleElem_sub_centroid_le`.
* Composite centroid rule on 3D triangulations: `Papers.arxiv_2410_10436.triangleCentroidSum`,
  `Papers.arxiv_2410_10436.triangulationMeshSize`,
  `Papers.arxiv_2410_10436.diam_le_triangulationMeshSize`,
  `Papers.arxiv_2410_10436.triangulationMeshSize_nonneg`,
  `Papers.arxiv_2410_10436.toReal_euclideanHausdorffMeasure_two_iUnion_triangleElem`,
  `Papers.arxiv_2410_10436.abs_integral_sub_triangleCentroidSum_le_sharp`,
  `Papers.arxiv_2410_10436.exists_const_abs_integral_sub_triangleCentroidSum_le`.

## Source correspondence

* `sn-article.tex`: `\label{lemma:midpoint}` (3D triangulated
  surface part, lines 308–313 and 355–396).

-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Measure Set Module
open scoped BigOperators ENNReal InnerProductSpace Topology

private lemma euclideanHausdorffMeasure_affine_image_two
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (a : V) (L : U →L[ℝ] V) (s : Set U) :
    μHE[finrank ℝ U] ((fun x ↦ a + L x) '' s) =
      ENNReal.ofReal L.toLinearMap.normDet * volume s := by
  have himg : (fun x ↦ a + L x) '' s = (IsometryEquiv.vaddConst a) '' (L.toLinearMap '' s) := by
    ext y
    simp only [mem_image, IsometryEquiv.vaddConst_apply, vadd_eq_add, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨L x, ⟨x, hx, rfl⟩, (add_comm (L x) a).trans hy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (add_comm a (L x)).trans hy⟩⟩
  rw [himg, (IsometryEquiv.vaddConst a).isometry.euclideanHausdorffMeasure_image,
    L.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume]

private lemma integral_affine_image_eq_normDet_smul_two
    {U V F : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : V) (L : U →L[ℝ] V) {s : Set U} (hs : MeasurableSet s) (g : V → F) :
    ∫ y in (fun x ↦ a + L x) '' s, g y ∂μHE[finrank ℝ U] =
      ∫ x in s, L.toLinearMap.normDet • g (a + L x) := by
  let φ : U → V := fun x ↦ a + L x
  by_cases hinj : Function.Injective L
  · have hfderiv : ∀ x : U, HasFDerivAt φ L x := fun x ↦ by
      convert (hasFDerivAt_const a x).add L.hasFDerivAt using 2; exact (zero_add L).symm
    have hd : ∀ x ∈ s, DifferentiableAt ℝ φ x := fun x _ ↦ (hfderiv x).differentiableAt
    have hfinj : ∀ x ∈ s, Function.Injective (fderiv ℝ φ x) := fun x _ ↦ by
      rw [(hfderiv x).fderiv]; exact hinj
    have hφinj : InjOn φ s := fun _ _ _ _ h ↦ hinj (add_left_cancel h)
    rw [TauCeti.integral_image_eq_integral_normDet_fderiv_smul hs hd hfinj hφinj g]
    exact setIntegral_congr_fun hs fun x _ ↦ by rw [(hfderiv x).fderiv]
  · have hdet : L.toLinearMap.normDet = 0 :=
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr (LinearMap.ker_eq_bot.not.mpr hinj)
    have hnull : μHE[finrank ℝ U] (φ '' s) = 0 := by
      rw [euclideanHausdorffMeasure_affine_image_two, hdet, ENNReal.ofReal_zero, zero_mul]
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, hdet]; simp

private lemma exists_uniform_iteratedFDeriv_bound_two
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} {f : E → F} {k : ℕ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ k f U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ m f y‖ ≤ M := by
  have hbound : ∀ m : Fin (k + 1), ∃ B : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ (m : ℕ) f y‖ ≤ B := by
    intro m
    have hm : ((m : ℕ) : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
    have hcont : ContinuousOn (iteratedFDeriv ℝ (m : ℕ) f) U := fun y hy ↦
      ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := (0 : ℕ))
        (by simpa using hm)).continuousAt.continuousWithinAt
    exact hK.exists_bound_of_continuousOn (hcont.mono hKU)
  choose B hB using hbound
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (k + 1) ↦ max (B m) 0),
    (le_max_right _ _).trans
      (Finset.le_sup' (fun m : Fin (k + 1) ↦ max (B m) 0) (Finset.mem_univ 0)),
    fun m hm y hy ↦ ?_⟩
  let idx : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  exact (show ‖iteratedFDeriv ℝ m f y‖ ≤ B idx from hB idx y hy).trans
    ((le_max_left _ _).trans
      (Finset.le_sup' (fun i : Fin (k + 1) ↦ max (B i) 0) (Finset.mem_univ idx)))

private lemma sum_weighted_sq_le_two {ι : Type*} [Fintype ι] {c h : ℝ} {a b : ι → ℝ}
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hbh : ∀ i, b i ≤ h) :
    c * ∑ i : ι, a i * b i ^ 2 ≤ c * (∑ i : ι, a i) * h ^ 2 := by
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb0 i) (hbh i) 2) (ha i)) hc

/-- The standard unit reference triangle
$\{(s, t) \in \mathbb{R}^2 \mid 0 \le s,\; 0 \le t,\; s + t \le 1\}$. -/
def unitRefTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

theorem unitRefTriangle_def :
    unitRefTriangle = {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} := by rfl

@[simp]
theorem mem_unitRefTriangle {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitRefTriangle ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by rfl

private lemma isClosed_unitRefTriangle : IsClosed unitRefTriangle := by
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
    (EuclideanSpace.proj 0).continuous
  have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
    (EuclideanSpace.proj 1).continuous
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le (hc0.add hc1) continuous_const))

private lemma measurableSet_unitRefTriangle : MeasurableSet unitRefTriangle :=
  isClosed_unitRefTriangle.measurableSet

private lemma isCompact_unitRefTriangle : IsCompact unitRefTriangle := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitRefTriangle ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun p ⟨hp0, hp1, hsum⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖p‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith
  nlinarith [norm_nonneg p]

private lemma convex_unitRefTriangle : Convex ℝ unitRefTriangle := fun p hp q hq a b ha hb hab ↦ by
  simp only [mem_unitRefTriangle, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The physical triangular surface element in $\mathbb{R}^3$ spanned by vertices
$v_1, v_2, v_3$, defined as the convex hull $\mathrm{conv}\{v_1, v_2, v_3\}$. -/
def triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 3)))

theorem triangleElem_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleElem v₁ v₂ v₃ = convexHull ℝ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rfl

/-- Every triangular element `triangleElem v₁ v₂ v₃` is convex. -/
theorem convex_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ (triangleElem v₁ v₂ v₃) := by rw [triangleElem_def]; exact convex_convexHull ℝ _

theorem mem_triangleElem_left (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    v₁ ∈ triangleElem v₁ v₂ v₃ := by rw [triangleElem_def]; exact subset_convexHull ℝ _ (by simp)
theorem mem_triangleElem_mid (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    v₂ ∈ triangleElem v₁ v₂ v₃ := by rw [triangleElem_def]; exact subset_convexHull ℝ _ (by simp)
theorem mem_triangleElem_right (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    v₃ ∈ triangleElem v₁ v₂ v₃ := by rw [triangleElem_def]; exact subset_convexHull ℝ _ (by simp)

private def triangleParamCLM (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (v₂ - v₁) + (EuclideanSpace.proj 1).smulRight (v₃ - v₁)

private lemma triangleParamCLM_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    triangleParamCLM v₁ v₂ v₃ p = p 0 • (v₂ - v₁) + p 1 • (v₃ - v₁) := rfl

private lemma triangleElem_eq_affine_image (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleElem v₁ v₂ v₃ =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ v₁ + triangleParamCLM v₁ v₂ v₃ p) '' unitRefTriangle := by
  have hconv := convex_triangleElem v₁ v₂ v₃
  have hv₁ := mem_triangleElem_left v₁ v₂ v₃
  have hv₂ := mem_triangleElem_mid v₁ v₂ v₃
  have hv₃ := mem_triangleElem_right v₁ v₂ v₃
  apply Subset.antisymm
  · rw [triangleElem_def]; refine convexHull_min ?_ ?_
    · rintro y (rfl | rfl | rfl)
      · exact ⟨0, by simp [mem_unitRefTriangle], by simp [triangleParamCLM]⟩
      · exact ⟨EuclideanSpace.single 0 1, by simp [mem_unitRefTriangle],
          by ext i; simp [triangleParamCLM]⟩
      · exact ⟨EuclideanSpace.single 1 1, by simp [mem_unitRefTriangle],
          by ext i; simp [triangleParamCLM]⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
      refine ⟨a • p + b • q, convex_unitRefTriangle hp hq ha hb hab, ?_⟩
      simp only [map_add, map_smul, smul_add]
      calc v₁ + (a • triangleParamCLM v₁ v₂ v₃ p + b • triangleParamCLM v₁ v₂ v₃ q)
          = (a + b) • v₁ + (a • triangleParamCLM v₁ v₂ v₃ p + b • triangleParamCLM v₁ v₂ v₃ q) := by
            rw [hab, one_smul]
        _ = a • v₁ + a • triangleParamCLM v₁ v₂ v₃ p +
              (b • v₁ + b • triangleParamCLM v₁ v₂ v₃ q) := by rw [add_smul]; abel
  · rintro _ ⟨p, ⟨hp0, hp1, hsum⟩, rfl⟩; dsimp only
    have hlin : v₁ + triangleParamCLM v₁ v₂ v₃ p =
        (1 - (p 0 + p 1)) • v₁ + (p 0 • v₂ + p 1 • v₃) := by
      ext i; simp only [triangleParamCLM_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
    rw [hlin]
    rcases eq_or_lt_of_le (add_nonneg hp0 hp1) with hs0 | hspos
    · have hp0_z : p 0 = 0 := by linarith
      have hp1_z : p 1 = 0 := by linarith
      rw [hp0_z, hp1_z]; simpa using hv₁
    · set s : ℝ := p 0 + p 1
      have h23 := hconv hv₂ hv₃ (div_nonneg hp0 hspos.le) (div_nonneg hp1 hspos.le)
        (by rw [← add_div, div_self hspos.ne'])
      convert hconv hv₁ h23 (by linarith : 0 ≤ 1 - s) hspos.le (by ring) using 2
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hspos.ne',
        mul_div_cancel₀ _ hspos.ne']

/-- Every triangular element `triangleElem v₁ v₂ v₃` is compact. -/
theorem isCompact_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (triangleElem v₁ v₂ v₃) := by
  rw [triangleElem_eq_affine_image]; exact isCompact_unitRefTriangle.image (by fun_prop)

/-- Every triangular element `triangleElem v₁ v₂ v₃` is Borel measurable. -/
theorem measurableSet_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    MeasurableSet (triangleElem v₁ v₂ v₃) :=
  (isCompact_triangleElem v₁ v₂ v₃).isClosed.measurableSet

/-- The barycenter (centroid) $\frac{1}{3}(v_1 + v_2 + v_3)$ of a triangle in $\mathbb{R}^3$. -/
def triangleCentroid (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • (v₁ + v₂ + v₃)

theorem triangleCentroid_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleCentroid v₁ v₂ v₃ = (1 / 3 : ℝ) • (v₁ + v₂ + v₃) := by rfl

@[simp]
theorem triangleCentroid_apply (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    triangleCentroid v₁ v₂ v₃ i = (1 / 3 : ℝ) * (v₁ i + v₂ i + v₃ i) := by
  simp only [triangleCentroid_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

/-- The centroid $\frac{1}{3}(v_1 + v_2 + v_3)$ belongs to `triangleElem v₁ v₂ v₃`. -/
theorem triangleCentroid_mem_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleCentroid v₁ v₂ v₃ ∈ triangleElem v₁ v₂ v₃ := by
  have hconv := convex_triangleElem v₁ v₂ v₃
  have hm12 := hconv (mem_triangleElem_left v₁ v₂ v₃) (mem_triangleElem_mid v₁ v₂ v₃)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  convert hconv hm12 (mem_triangleElem_right v₁ v₂ v₃)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) using 1
  ext i; simp only [triangleCentroid_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Twice the Euclidean area
$|A| = \sqrt{\|v_2 - v_1\|^2 \|v_3 - v_1\|^2 - \langle v_2 - v_1, v_3 - v_1 \rangle^2}$
of the triangle with vertices $v_1, v_2, v_3 \in \mathbb{R}^3$. -/
def triangleAreaDouble (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (‖v₂ - v₁‖ ^ 2 * ‖v₃ - v₁‖ ^ 2 - ⟪v₂ - v₁, v₃ - v₁⟫_ℝ ^ 2)

theorem triangleAreaDouble_def (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaDouble v₁ v₂ v₃ =
      Real.sqrt (‖v₂ - v₁‖ ^ 2 * ‖v₃ - v₁‖ ^ 2 - ⟪v₂ - v₁, v₃ - v₁⟫_ℝ ^ 2) := by rfl

/-- `triangleAreaDouble v₁ v₂ v₃` is nonnegative. -/
theorem triangleAreaDouble_nonneg (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ triangleAreaDouble v₁ v₂ v₃ := Real.sqrt_nonneg _

@[simp]
theorem triangleAreaDouble_self_left (v₁ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaDouble v₁ v₁ v₃ = 0 := by simp [triangleAreaDouble_def]

@[simp]
theorem triangleAreaDouble_self_right (v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaDouble v₁ v₂ v₁ = 0 := by simp [triangleAreaDouble_def]

/-- Squared Gram-determinant formula for `triangleAreaDouble`:
$|A|^2 = \|v_2 - v_1\|^2 \|v_3 - v_1\|^2 - \langle v_2 - v_1, v_3 - v_1 \rangle^2$. -/
theorem triangleAreaDouble_sq (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaDouble v₁ v₂ v₃ ^ 2 =
      ‖v₂ - v₁‖ ^ 2 * ‖v₃ - v₁‖ ^ 2 - ⟪v₂ - v₁, v₃ - v₁⟫_ℝ ^ 2 := by
  rw [triangleAreaDouble_def, Real.sq_sqrt]
  have hsq : ⟪v₂ - v₁, v₃ - v₁⟫_ℝ ^ 2 ≤ (‖v₂ - v₁‖ * ‖v₃ - v₁‖) ^ 2 := by
    rw [← sq_abs ⟪v₂ - v₁, v₃ - v₁⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v₂ - v₁) (v₃ - v₁)) 2
  linarith [show (‖v₂ - v₁‖ * ‖v₃ - v₁‖) ^ 2 = ‖v₂ - v₁‖ ^ 2 * ‖v₃ - v₁‖ ^ 2 by ring]

/-- Lagrange cross-product coordinate identity for `triangleAreaDouble`:
$|A|^2 = \|(v_2 - v_1) \times (v_3 - v_1)\|^2$. -/
theorem triangleAreaDouble_sq_eq_cross_sq (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    triangleAreaDouble v₁ v₂ v₃ ^ 2 =
      ((v₂ 1 - v₁ 1) * (v₃ 2 - v₁ 2) - (v₂ 2 - v₁ 2) * (v₃ 1 - v₁ 1)) ^ 2 +
        ((v₂ 2 - v₁ 2) * (v₃ 0 - v₁ 0) - (v₂ 0 - v₁ 0) * (v₃ 2 - v₁ 2)) ^ 2 +
        ((v₂ 0 - v₁ 0) * (v₃ 1 - v₁ 1) - (v₂ 1 - v₁ 1) * (v₃ 0 - v₁ 0)) ^ 2 := by
  rw [triangleAreaDouble_sq, EuclideanSpace.norm_sq_eq (v₂ - v₁),
    EuclideanSpace.norm_sq_eq (v₃ - v₁), PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

private lemma triangleParamCLM_normDet (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    (triangleParamCLM v₁ v₂ v₃).toLinearMap.normDet = triangleAreaDouble v₁ v₂ v₃ := by
  let L := (triangleParamCLM v₁ v₂ v₃).toLinearMap
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : L (b 0) = v₂ - v₁ := by ext i; simp [L, b, triangleParamCLM]
  have hb1 : L (b 1) = v₃ - v₁ := by ext i; simp [L, b, triangleParamCLM]
  have hsq : L.normDet ^ 2 = triangleAreaDouble v₁ v₂ v₃ ^ 2 := by
    have hg := L.normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    rw [hg, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, hb0, hb1, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (v₂ - v₁) (v₃ - v₁), triangleAreaDouble_sq]; ring
  exact (sq_eq_sq₀ L.normDet_nonneg (triangleAreaDouble_nonneg v₁ v₂ v₃)).mp hsq

private lemma integral_one_sub_zero_one : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := fun s _ ↦
    ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).intervalIntegrable 0 1)]
  norm_num

private lemma integral_unitRefTriangle_fst {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ p in unitRefTriangle, g (p 0) = ∫ s in (0 : ℝ)..1, (1 - s) * g s := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (@PiLp.volume_preserving_ofLp (Fin 2) _)
  let S : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hS_meas : MeasurableSet S :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet
  have hpre : e ⁻¹' S = unitRefTriangle := by ext p; simp [e, S, mem_unitRefTriangle]
  have hcomp : IsCompact S := by
    rw [← e.image_preimage S, hpre]
    exact isCompact_unitRefTriangle.image
      (Continuous.prodMk (EuclideanSpace.proj 0).continuous (EuclideanSpace.proj 1).continuous)
  have heq : ∫ p in unitRefTriangle, g (p 0) = ∫ q in S, g q.1 := by
    rw [← hpre]
    simpa [e] using hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q : ℝ × ℝ ↦ g q.1) S
  have hint : Integrable (S.indicator fun q : ℝ × ℝ ↦ g q.1) (volume.prod volume) := by
    rw [← volume_eq_prod, integrable_indicator_iff hS_meas]
    exact (hg.comp continuous_fst).continuousOn.integrableOn_compact hcomp
  rw [heq, ← integral_indicator hS_meas, volume_eq_prod, integral_prod _ hint]
  have hsec : ∀ s : ℝ, Prod.mk s ⁻¹' S = if s ∈ Icc (0 : ℝ) 1 then Icc 0 (1 - s) else ∅ := by
    intro s; ext t; simp only [S, mem_preimage, mem_Icc]
    split_ifs with hs
    · exact ⟨fun ⟨_, ht0, hsum⟩ ↦ ⟨ht0, by linarith⟩, fun ⟨ht0, hts⟩ ↦ ⟨hs.1, ht0, by linarith⟩⟩
    · exact ⟨fun ⟨hs0, ht0, hsum⟩ ↦ absurd ⟨hs0, by linarith⟩ hs, False.elim⟩
  have hinner : (fun s : ℝ ↦ ∫ t : ℝ, S.indicator (fun q : ℝ × ℝ ↦ g q.1) (s, t)) =
      (Icc (0 : ℝ) 1).indicator (fun s ↦ (1 - s) * g s) := by
    ext s
    have hind : (fun t : ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ g q.1) (s, t)) =
        (Prod.mk s ⁻¹' S).indicator (fun _ ↦ g s) := by
      ext t; by_cases ht : (s, t) ∈ S <;> simp [ht]
    rw [hind, hsec s]
    split_ifs with hs
    · rw [indicator_of_mem hs, integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith [hs.2]), sub_zero, smul_eq_mul]
    · simp [hs]
  rw [hinner, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma volume_unitRefTriangle : volume unitRefTriangle = ENNReal.ofReal (1 / 2) := by
  have hreal : volume.real unitRefTriangle = 1 / 2 := by
    have h := integral_unitRefTriangle_fst (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    rw [setIntegral_const, smul_eq_mul, mul_one] at h
    simp_rw [mul_one] at h
    exact h.trans integral_one_sub_zero_one
  rw [measureReal_def] at hreal
  rw [← ENNReal.ofReal_toReal isCompact_unitRefTriangle.measure_lt_top.ne, hreal]

private lemma integral_unitRefTriangle_coord_zero :
    ∫ p in unitRefTriangle, p 0 = (1 / 6 : ℝ) := by
  have hid := integral_unitRefTriangle_fst continuous_id
  dsimp only [id] at hid
  rw [hid]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 3) ((1 - s) * s) s := fun s _ ↦
    (((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * s).intervalIntegrable 0 1)]
  norm_num

private lemma integral_unitRefTriangle_coord_one :
    ∫ p in unitRefTriangle, p 1 = (1 / 6 : ℝ) := by
  let swapLIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  have hmp : MeasurePreserving swapLIE volume volume := by
    have hvol := swapLIE.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
    rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hvol
  have hpre : swapLIE ⁻¹' unitRefTriangle = unitRefTriangle := by
    ext p; simp only [mem_preimage, mem_unitRefTriangle]
    have h0 : swapLIE p 0 = p 1 := by simp [swapLIE, LinearIsometryEquiv.piLpCongrLeft_apply]
    have h1 : swapLIE p 1 = p 0 := by simp [swapLIE, LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [h0, h1, add_comm (p 1) (p 0)]; tauto
  have hemb := hmp.setIntegral_preimage_emb swapLIE.toHomeomorph.measurableEmbedding
    (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) unitRefTriangle
  rw [hpre] at hemb
  rw [← integral_unitRefTriangle_coord_zero, ← hemb]
  exact setIntegral_congr_fun measurableSet_unitRefTriangle fun p _ ↦ by
    simp [swapLIE, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The $2$-dimensional Euclidean Hausdorff measure of the triangle `triangleElem v₁ v₂ v₃` in
$\mathbb{R}^3$ equals $\mathrm{ofReal}(|A| / 2)$. -/
theorem euclideanHausdorffMeasure_two_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    μHE[2] (triangleElem v₁ v₂ v₃) = ENNReal.ofReal (triangleAreaDouble v₁ v₂ v₃ / 2) := by
  have h := euclideanHausdorffMeasure_affine_image_two v₁
    (triangleParamCLM v₁ v₂ v₃) unitRefTriangle
  rw [finrank_euclideanSpace_fin, ← triangleElem_eq_affine_image, triangleParamCLM_normDet,
    volume_unitRefTriangle, ← ENNReal.ofReal_mul (triangleAreaDouble_nonneg v₁ v₂ v₃)] at h
  rw [h]; ring_nf

/-- The real-valued $2$-dimensional Euclidean Hausdorff measure of `triangleElem v₁ v₂ v₃` equals
its Euclidean area $|A| / 2$. -/
theorem toReal_euclideanHausdorffMeasure_two_triangleElem (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] (triangleElem v₁ v₂ v₃)).toReal = triangleAreaDouble v₁ v₂ v₃ / 2 := by
  rw [euclideanHausdorffMeasure_two_triangleElem,
    ENNReal.toReal_ofReal (div_nonneg (triangleAreaDouble_nonneg v₁ v₂ v₃) zero_le_two)]

/-- Every triangle in $\mathbb{R}^3$ has finite $2$-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_two_triangleElem_lt_top (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    μHE[2] (triangleElem v₁ v₂ v₃) < ⊤ := by
  rw [euclideanHausdorffMeasure_two_triangleElem]; exact ENNReal.ofReal_lt_top

/-- Any line segment $[a, b] \subseteq \mathbb{R}^3$ has zero $2$-dimensional Euclidean Hausdorff
measure $\mu_{\mathrm{HE}}^2([a, b]) = 0$. -/
theorem euclideanHausdorffMeasure_two_segment_eq_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    μHE[2] (segment ℝ a b) = 0 := by
  refine measure_mono_null ((convex_triangleElem a b a).segment_subset
    (mem_triangleElem_left a b a) (mem_triangleElem_mid a b a)) ?_
  rw [euclideanHausdorffMeasure_two_triangleElem, triangleAreaDouble_self_right, zero_div,
    ENNReal.ofReal_zero]

/-- Bochner parameterization of the $2$-dimensional Hausdorff surface integral over
`triangleElem v₁ v₂ v₃` via `unitRefTriangle`:
$\int_{T} f\,d\mu_{\mathrm{HE}}^2 = |A| \int_{e_0} f(v_1 + s(v_2 - v_1) + t(v_3 - v_1))\,ds\,dt$. -/
theorem integral_triangleElem_muHE_two (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ x in triangleElem v₁ v₂ v₃, f x ∂μHE[2] =
      triangleAreaDouble v₁ v₂ v₃ *
        ∫ p in unitRefTriangle, f (v₁ + p 0 • (v₂ - v₁) + p 1 • (v₃ - v₁)) := by
  have h := integral_affine_image_eq_normDet_smul_two v₁ (triangleParamCLM v₁ v₂ v₃)
    measurableSet_unitRefTriangle f
  rw [finrank_euclideanSpace_fin, ← triangleElem_eq_affine_image, triangleParamCLM_normDet] at h
  rw [h]
  simp only [triangleParamCLM_apply, smul_eq_mul, ← add_assoc]
  exact MeasureTheory.integral_const_mul _ _

/-- Zero first moment around the triangle centroid:
$\int_{T} (x - x_c)\,d\mu_{\mathrm{HE}}^2 = 0$. -/
theorem integral_sub_triangleCentroid_eq_zero (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x in triangleElem v₁ v₂ v₃, (x - triangleCentroid v₁ v₂ v₃) ∂μHE[2] = 0 := by
  have h := integral_affine_image_eq_normDet_smul_two v₁ (triangleParamCLM v₁ v₂ v₃)
    measurableSet_unitRefTriangle (fun x ↦ x - triangleCentroid v₁ v₂ v₃)
  rw [finrank_euclideanSpace_fin, ← triangleElem_eq_affine_image] at h
  rw [h]
  have hshift : ∀ p : EuclideanSpace ℝ (Fin 2),
      v₁ + triangleParamCLM v₁ v₂ v₃ p - triangleCentroid v₁ v₂ v₃ =
        (p 0 - 1 / 3) • (v₂ - v₁) + (p 1 - 1 / 3) • (v₃ - v₁) := fun p ↦ by
    ext i
    simp only [triangleParamCLM_apply, triangleCentroid_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  simp_rw [hshift]
  rw [MeasureTheory.integral_smul]
  have hc0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 - (1 / 3 : ℝ)) unitRefTriangle :=
    ((EuclideanSpace.proj 0).continuous.sub continuous_const).continuousOn
  have hc1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 - (1 / 3 : ℝ)) unitRefTriangle :=
    ((EuclideanSpace.proj 1).continuous.sub continuous_const).continuousOn
  have hi0 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 - 1 / 3) • (v₂ - v₁))
      unitRefTriangle :=
    (hc0.smul (continuousOn_const : ContinuousOn (fun _ ↦ v₂ - v₁) unitRefTriangle))
      |>.integrableOn_compact isCompact_unitRefTriangle
  have hi1 : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 - 1 / 3) • (v₃ - v₁))
      unitRefTriangle :=
    (hc1.smul (continuousOn_const : ContinuousOn (fun _ ↦ v₃ - v₁) unitRefTriangle))
      |>.integrableOn_compact isCompact_unitRefTriangle
  rw [integral_add hi0 hi1, integral_smul_const, integral_smul_const]
  have hp0_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) unitRefTriangle :=
    (EuclideanSpace.proj 0).continuous.continuousOn.integrableOn_compact isCompact_unitRefTriangle
  have hp1_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) unitRefTriangle :=
    (EuclideanSpace.proj 1).continuous.continuousOn.integrableOn_compact isCompact_unitRefTriangle
  have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ)) unitRefTriangle :=
    continuousOn_const.integrableOn_compact isCompact_unitRefTriangle
  have hm0 : ∫ p in unitRefTriangle, (p 0 - (1 / 3 : ℝ)) = 0 := by
    rw [integral_sub hp0_int hint_c, integral_unitRefTriangle_coord_zero, setIntegral_const,
      measureReal_def, volume_unitRefTriangle, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  have hm1 : ∫ p in unitRefTriangle, (p 1 - (1 / 3 : ℝ)) = 0 := by
    rw [integral_sub hp1_int hint_c, integral_unitRefTriangle_coord_one, setIntegral_const,
      measureReal_def, volume_unitRefTriangle, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    norm_num
  rw [hm0, hm1, zero_smul, zero_smul, add_zero, smul_zero]

/-- Single-triangle $C^2$ centroid quadrature error bound: if $f : \mathbb{R}^3 \to \mathbb{R}$ is
$C^2$ on an open set $U$ containing $T = \mathrm{conv}\{v_1, v_2, v_3\}$ and $\|D^2 f(x)\| \le K$
on $T$, then $|\int_T f\,d\mu_{\mathrm{HE}}^2 - \frac{|A|}{2} f(x_c)| \le
\frac{|A|}{4} K\,\mathrm{diam}(T)^2$. -/
theorem abs_integral_triangleElem_sub_centroid_le
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 3)} {K : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hT : triangleElem v₁ v₂ v₃ ⊆ U)
    (hK : ∀ x ∈ triangleElem v₁ v₂ v₃, ‖iteratedFDeriv ℝ 2 f x‖ ≤ K) :
    |(∫ x in triangleElem v₁ v₂ v₃, f x ∂μHE[2]) -
      (triangleAreaDouble v₁ v₂ v₃ / 2) * f (triangleCentroid v₁ v₂ v₃)| ≤
      (triangleAreaDouble v₁ v₂ v₃ / 4) * K * Metric.diam (triangleElem v₁ v₂ v₃) ^ 2 := by
  set T := triangleElem v₁ v₂ v₃
  set xc := triangleCentroid v₁ v₂ v₃
  have hxc_mem : xc ∈ T := triangleCentroid_mem_triangleElem v₁ v₂ v₃
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK xc hxc_mem)
  have hT_comp : IsCompact T := isCompact_triangleElem v₁ v₂ v₃
  have hT_meas : MeasurableSet T := measurableSet_triangleElem v₁ v₂ v₃
  have hT_fin : μHE[2] T ≠ ⊤ := (euclideanHausdorffMeasure_two_triangleElem_lt_top v₁ v₂ v₃).ne
  let rem : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ f x - f xc - fderiv ℝ f xc (x - xc)
  have hrem_bound : ∀ x ∈ T, |rem x| ≤ (1 / 2 : ℝ) * K * Metric.diam T ^ 2 := by
    intro x hx
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, xc + t • (x - xc) ∈ T := fun t ht ↦
      (convex_triangleElem v₁ v₂ v₃).segment_subset hxc_mem hx
        (segment_eq_image' ℝ xc x ▸ ⟨t, ht, rfl⟩)
    have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (xc + t • (x - xc)) := fun t ht ↦
      hf.contDiffAt (hU.mem_nhds (hT (hseg t ht)))
    have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hcd
    rw [add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_one] at htaylor
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedFDeriv_zero_apply,
      Nat.factorial_one, iteratedFDeriv_one_apply, pow_one, smul_eq_mul] at htaylor
    have hrem_eq : rem x = ∫ t in (0 : ℝ)..1,
        (1 - t) * iteratedFDeriv ℝ 2 f (xc + t • (x - xc)) (fun _ ↦ x - xc) := by
      dsimp only [rem]; linarith
    have hcont_int : ContinuousOn
        (fun t : ℝ ↦ (1 - t) * iteratedFDeriv ℝ 2 f (xc + t • (x - xc)) (fun _ ↦ x - xc))
        (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).mul fun t ht ↦
        ((((hcd t ht).iteratedFDeriv_right (i := 2) (m := 0) (by simp)).continuousAt.comp
          (x := t) (by fun_prop)).continuousWithinAt).eval_const _
    have hpwise : ∀ t ∈ Icc (0 : ℝ) 1,
        |(1 - t) * iteratedFDeriv ℝ 2 f (xc + t • (x - xc)) (fun _ ↦ x - xc)| ≤
          (1 - t) * (K * ‖x - xc‖ ^ 2) := fun t ht ↦ by
      rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
      have hop := (iteratedFDeriv ℝ 2 f (xc + t • (x - xc))).le_opNorm (fun _ : Fin 2 ↦ x - xc)
      simp only [Real.norm_eq_abs, Fin.prod_const] at hop
      exact hop.trans (mul_le_mul_of_nonneg_right (hK _ (hseg t ht)) (sq_nonneg _))
    have hint_le : |rem x| ≤ (1 / 2 : ℝ) * K * ‖x - xc‖ ^ 2 := by
      calc |rem x|
          ≤ ∫ t in (0 : ℝ)..1, (1 - t) * (K * ‖x - xc‖ ^ 2) := by
            rw [hrem_eq]
            exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
              (intervalIntegral.integral_mono_on zero_le_one
                (by rw [← Set.uIcc_of_le zero_le_one] at hcont_int
                    exact hcont_int.intervalIntegrable.abs)
                ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * (K * ‖x - xc‖ ^ 2))
                  |>.intervalIntegrable 0 1) hpwise)
        _ = (1 / 2 : ℝ) * K * ‖x - xc‖ ^ 2 := by
            rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]; ring
    have hdist : ‖x - xc‖ ≤ Metric.diam T :=
      dist_eq_norm x xc ▸ Metric.dist_le_diam_of_mem hT_comp.isBounded hx hxc_mem
    exact hint_le.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity))
  have hint_f : IntegrableOn f T μHE[2] :=
    (hf.continuousOn.mono hT).integrableOn_of_subset_isCompact hT_comp hT_meas Subset.rfl hT_fin
  have hint_c : IntegrableOn (fun _ ↦ f xc) T μHE[2] :=
    continuousOn_const.integrableOn_of_subset_isCompact hT_comp hT_meas Subset.rfl hT_fin
  have hint_sub : IntegrableOn (fun x ↦ x - xc) T μHE[2] :=
    (continuous_id.sub continuous_const).continuousOn.integrableOn_of_subset_isCompact
      hT_comp hT_meas Subset.rfl hT_fin
  have herr_eq : (∫ x in T, f x ∂μHE[2]) - (triangleAreaDouble v₁ v₂ v₃ / 2) * f xc =
      ∫ x in T, rem x ∂μHE[2] := by
    symm
    calc ∫ x in T, (f x - f xc - fderiv ℝ f xc (x - xc)) ∂μHE[2]
        = ∫ x in T, (f x - f xc) ∂μHE[2] - ∫ x in T, fderiv ℝ f xc (x - xc) ∂μHE[2] :=
          integral_sub (hint_f.sub hint_c) ((fderiv ℝ f xc).integrable_comp hint_sub)
      _ = (∫ x in T, f x ∂μHE[2]) - (∫ _ in T, f xc ∂μHE[2]) - 0 := by
          rw [integral_sub hint_f hint_c, (fderiv ℝ f xc).integral_comp_comm hint_sub,
            integral_sub_triangleCentroid_eq_zero, map_zero]
      _ = (∫ x in T, f x ∂μHE[2]) - (triangleAreaDouble v₁ v₂ v₃ / 2) * f xc := by
          rw [sub_zero, setIntegral_const, measureReal_def,
            toReal_euclideanHausdorffMeasure_two_triangleElem, smul_eq_mul]
  have hfin_inst : Fact (μHE[2] T < ⊤) :=
    ⟨euclideanHausdorffMeasure_two_triangleElem_lt_top v₁ v₂ v₃⟩
  rw [herr_eq, ← Real.norm_eq_abs]
  have hnorm := norm_setIntegral_le_of_norm_le_const hfin_inst.out
    (C := (1 / 2 : ℝ) * K * Metric.diam T ^ 2) fun x hx ↦
      Real.norm_eq_abs (rem x) ▸ hrem_bound x hx
  rw [measureReal_def, toReal_euclideanHausdorffMeasure_two_triangleElem] at hnorm
  exact hnorm.trans_eq (by ring)

/-- Composite centroid quadrature sum of $f : \mathbb{R}^3 \to \mathbb{R}$ over an $m$-triangle
surface mesh with vertex arrays $v_1, v_2, v_3 : \mathrm{Fin}\,m \to \mathbb{R}^3$:
$\sum_{j = 0}^{m - 1} \frac{|A_j|}{2} f(x_{c, j})$. -/
def triangleCentroidSum {m : ℕ} (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin m,
    (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) * f (triangleCentroid (v₁ j) (v₂ j) (v₃ j))

theorem triangleCentroidSum_def {m : ℕ} (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) :
    triangleCentroidSum f v₁ v₂ v₃ =
      ∑ j : Fin m, (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) *
        f (triangleCentroid (v₁ j) (v₂ j) (v₃ j)) := by rfl

@[simp]
theorem triangleCentroidSum_zero_fun {m : ℕ} (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) :
    triangleCentroidSum (fun _ ↦ 0) v₁ v₂ v₃ = 0 := by simp [triangleCentroidSum_def]

@[simp]
theorem triangleCentroidSum_zero_triangles (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v₁ v₂ v₃ : Fin 0 → EuclideanSpace ℝ (Fin 3)) : triangleCentroidSum f v₁ v₂ v₃ = 0 := by
  simp [triangleCentroidSum_def]

/-- Maximal element diameter $h = \max_{0 \le j < m} \mathrm{diam}(T_j)$ of a non-empty 3D surface
triangulation. -/
def triangulationMeshSize {m : ℕ} (hm : 0 < m)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    (fun j : Fin m ↦ Metric.diam (triangleElem (v₁ j) (v₂ j) (v₃ j)))

theorem triangulationMeshSize_def {m : ℕ} (hm : 0 < m)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) :
    triangulationMeshSize hm v₁ v₂ v₃ =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun j : Fin m ↦ Metric.diam (triangleElem (v₁ j) (v₂ j) (v₃ j))) := by rfl

/-- Every triangle diameter $\mathrm{diam}(T_j)$ is bounded above by
`triangulationMeshSize hm v₁ v₂ v₃`. -/
theorem diam_le_triangulationMeshSize {m : ℕ} (hm : 0 < m)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) (j : Fin m) :
    Metric.diam (triangleElem (v₁ j) (v₂ j) (v₃ j)) ≤ triangulationMeshSize hm v₁ v₂ v₃ := by
  rw [triangulationMeshSize_def]
  exact Finset.le_sup' (fun i : Fin m ↦ Metric.diam (triangleElem (v₁ i) (v₂ i) (v₃ i)))
    (Finset.mem_univ j)

/-- The triangulation mesh size is nonnegative. -/
theorem triangulationMeshSize_nonneg {m : ℕ} (hm : 0 < m)
    (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)) : 0 ≤ triangulationMeshSize hm v₁ v₂ v₃ :=
  Metric.diam_nonneg.trans (diam_le_triangulationMeshSize hm v₁ v₂ v₃ ⟨0, hm⟩)

/-- Additivity of surface area: for a surface $\Gamma_p \subseteq \mathbb{R}^3$ covered by $m$
triangles with $\mu_{\mathrm{HE}}^2$-null pairwise intersections,
$(\mu_{\mathrm{HE}}^2 \Gamma_p)$ in $\mathbb{R}$ equals $\sum_{j = 0}^{m - 1} |A_j| / 2$. -/
theorem toReal_euclideanHausdorffMeasure_two_iUnion_triangleElem {m : ℕ}
    {Γ_p : Set (EuclideanSpace ℝ (Fin 3))} (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
    (hcover : (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p)
    (hdisj : Pairwise fun i j : Fin m ↦
      μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩
        triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) :
    (μHE[2] Γ_p).toReal = ∑ j : Fin m, triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2 := by
  rw [← hcover, measure_iUnion₀ hdisj
    (fun j ↦ (measurableSet_triangleElem (v₁ j) (v₂ j) (v₃ j)).nullMeasurableSet), tsum_fintype]
  simp_rw [euclideanHausdorffMeasure_two_triangleElem]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ _ ↦
    ENNReal.toReal_ofReal (div_nonneg (triangleAreaDouble_nonneg _ _ _) zero_le_two)

/-- Sharp quantitative composite centroid error bound on a 3D triangulated surface $\Gamma_p$:
when $f \in C^2(U)$ on an open neighborhood $U$ of compact $\Gamma_p$
($\mu_{\mathrm{HE}}^2 \Gamma_p < \infty$) satisfies $\|D^2 f(y)\| \le K$ on $\Gamma_p$, any valid
triangulation of $\Gamma_p$ has quadrature error at most
$\frac{1}{2} K (\mu_{\mathrm{HE}}^2 \Gamma_p) h^2$. -/
theorem abs_integral_sub_triangleCentroidSum_le_sharp
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {K : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hΓ_fin : μHE[2] Γ_p < ⊤)
    (hK0 : 0 ≤ K) (hK : ∀ y ∈ Γ_p, ‖iteratedFDeriv ℝ 2 f y‖ ≤ K)
    {m : ℕ} (hm : 0 < m) (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3))
    (hcover : (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p)
    (hdisj : Pairwise fun i j : Fin m ↦
      μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩
        triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) :
    |(∫ y in Γ_p, f y ∂μHE[2]) - triangleCentroidSum f v₁ v₂ v₃| ≤
      (1 / 2 : ℝ) * K * (μHE[2] Γ_p).toReal * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
  let tri : Fin m → Set (EuclideanSpace ℝ (Fin 3)) := fun j ↦ triangleElem (v₁ j) (v₂ j) (v₃ j)
  have hint : IntegrableOn f (⋃ j : Fin m, tri j) μHE[2] := hcover ▸
    (hf.continuousOn.mono hΓU).integrableOn_of_subset_isCompact
      hΓ_comp hΓ_comp.measurableSet Subset.rfl hΓ_fin.ne
  have hdecomp : ∫ y in Γ_p, f y ∂μHE[2] = ∑ j : Fin m, ∫ y in tri j, f y ∂μHE[2] := by
    rw [← hcover, integral_iUnion_ae
      (fun _ ↦ (measurableSet_triangleElem _ _ _).nullMeasurableSet) hdisj hint, tsum_fintype]
  have htri_sub : ∀ j : Fin m, tri j ⊆ Γ_p := fun j ↦ hcover ▸ subset_iUnion tri j
  rw [hdecomp, triangleCentroidSum_def, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin m, ((∫ y in tri j, f y ∂μHE[2]) -
          (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) *
            f (triangleCentroid (v₁ j) (v₂ j) (v₃ j)))|
      ≤ ∑ j : Fin m, (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 4) * K *
          Metric.diam (tri j) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
          abs_integral_triangleElem_sub_centroid_le hU hf ((htri_sub j).trans hΓU)
            fun y hy ↦ hK y (htri_sub j hy))
    _ = ((1 / 2 : ℝ) * K) * ∑ j : Fin m,
          (triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) * Metric.diam (tri j) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ((1 / 2 : ℝ) * K) * (∑ j : Fin m, triangleAreaDouble (v₁ j) (v₂ j) (v₃ j) / 2) *
          triangulationMeshSize hm v₁ v₂ v₃ ^ 2 :=
        sum_weighted_sq_le_two (by positivity)
          (fun _ ↦ div_nonneg (triangleAreaDouble_nonneg _ _ _) zero_le_two)
          (fun _ ↦ Metric.diam_nonneg) (diam_le_triangulationMeshSize hm v₁ v₂ v₃)
    _ = (1 / 2 : ℝ) * K * (μHE[2] Γ_p).toReal * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
        rw [← toReal_euclideanHausdorffMeasure_two_iUnion_triangleElem v₁ v₂ v₃ hcover hdisj]

/-- Uniform $O(h^2)$ composite centroid convergence on a 3D triangulated surface: for any open set
$U \subseteq \mathbb{R}^3$, compact surface $\Gamma_p \subseteq U$ with
$\mu_{\mathrm{HE}}^2 \Gamma_p < \infty$, and $f \in C^2(U)$, there exists a constant $C_2 > 0$
independent of the mesh such that every triangulation of $\Gamma_p$ satisfies
$|\int_{\Gamma_p} f\,d\mu_{\mathrm{HE}}^2 - \sum_{j = 0}^{m - 1} \frac{|A_j|}{2} f(x_{c, j})|
\le C_2 h^2$. -/
theorem exists_const_abs_integral_sub_triangleCentroidSum_le
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hΓ_fin : μHE[2] Γ_p < ⊤)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ C₂ > 0, ∀ (m : ℕ) (hm : 0 < m) (v₁ v₂ v₃ : Fin m → EuclideanSpace ℝ (Fin 3)),
      (⋃ j : Fin m, triangleElem (v₁ j) (v₂ j) (v₃ j)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[2] (triangleElem (v₁ i) (v₂ i) (v₃ i) ∩
          triangleElem (v₁ j) (v₂ j) (v₃ j)) = 0) →
      |(∫ y in Γ_p, f y ∂μHE[2]) - triangleCentroidSum f v₁ v₂ v₃| ≤
        C₂ * triangulationMeshSize hm v₁ v₂ v₃ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_uniform_iteratedFDeriv_bound_two hU hΓ_comp hΓU hf
  refine ⟨(1 / 2 : ℝ) * K * (μHE[2] Γ_p).toReal + 1, ?_,
    fun m hm v₁ v₂ v₃ hcover hdisj ↦ ?_⟩
  · have harea : 0 ≤ (μHE[2] Γ_p).toReal := ENNReal.toReal_nonneg; positivity
  · refine (abs_integral_sub_triangleCentroidSum_le_sharp hU hf hΓ_comp hΓU hΓ_fin hK0
      (hK 2 le_rfl) hm v₁ v₂ v₃ hcover hdisj).trans ?_
    nlinarith [sq_nonneg (triangulationMeshSize hm v₁ v₂ v₃)]

end Papers.arxiv_2410_10436
