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

import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# 1D Hausdorff Segment Integration and 2D Polygonal Midpoint Quadrature

Composite midpoint quadrature on 2D polygonal contours with respect to the $1$-dimensional
Euclidean Hausdorff measure $\mu_{\mathrm{HE}}^1$ (`sn-article.tex`,
`\label{lemma:midpoint}`).

## Main declarations

* Segment geometry & measure: `Papers.arxiv_2410_10436.isCompact_segment_euclid`,
  `Papers.arxiv_2410_10436.measurableSet_segment_euclid`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_one_segment`,
  `Papers.arxiv_2410_10436.toReal_euclideanHausdorffMeasure_one_segment`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_one_segment_lt_top`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_one_singleton`,
  `Papers.arxiv_2410_10436.euclideanHausdorffMeasure_one_inter_segment_eq_zero_of_subsingleton`,
  `Papers.arxiv_2410_10436.integral_segment_muHE_one`,
  `Papers.arxiv_2410_10436.abs_integral_segment_sub_midpoint_le`.
* Polygonal composite midpoint rule: `Papers.arxiv_2410_10436.polygonMidpointSum`,
  `Papers.arxiv_2410_10436.polygonMeshSize`,
  `Papers.arxiv_2410_10436.norm_sub_le_polygonMeshSize`,
  `Papers.arxiv_2410_10436.polygonMeshSize_nonneg`,
  `Papers.arxiv_2410_10436.toReal_euclideanHausdorffMeasure_one_iUnion_segment`,
  `Papers.arxiv_2410_10436.abs_integral_sub_polygonMidpointSum_le_sharp`,
  `Papers.arxiv_2410_10436.exists_const_abs_integral_sub_polygonMidpointSum_le`.

## Source correspondence

* `sn-article.tex`: `\label{lemma:midpoint}` (2D polygonal curve
  part, lines 298–306 and 316–354).

-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Measure Set Module
open scoped BigOperators ENNReal InnerProductSpace Topology

private lemma euclideanHausdorffMeasure_affine_image_one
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

private lemma integral_affine_image_eq_normDet_smul_one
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
      rw [euclideanHausdorffMeasure_affine_image_one, hdet, ENNReal.ofReal_zero, zero_mul]
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, hdet]; simp

private lemma exists_uniform_iteratedFDeriv_bound_one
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

private lemma sum_weighted_sq_le_one {ι : Type*} [Fintype ι] {c h : ℝ} {a b : ι → ℝ}
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hbh : ∀ i, b i ≤ h) :
    c * ∑ i : ι, a i * b i ^ 2 ≤ c * (∑ i : ι, a i) * h ^ 2 := by
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb0 i) (hbh i) 2) (ha i)) hc

private def segmentParamCLM {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (b - a)

private lemma segmentParamCLM_normDet {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    (segmentParamCLM a b).toLinearMap.normDet = ‖b - a‖ := by
  rw [LinearMap.normDet_eq_norm_apply_one]; simp [segmentParamCLM]

private lemma segment_eq_affine_image {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    segment ℝ a b = (fun t : ℝ ↦ a + segmentParamCLM a b t) '' Icc (0 : ℝ) 1 := by
  rw [segment_eq_image']; rfl

/-- Every closed line segment `[a, b]` in $\mathbb{R}^d$ is compact. -/
theorem isCompact_segment_euclid {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)

/-- Every closed line segment `[a, b]` in $\mathbb{R}^d$ is Borel measurable. -/
theorem measurableSet_segment_euclid {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (segment ℝ a b) :=
  (isCompact_segment_euclid a b).isClosed.measurableSet

/-- The $1$-dimensional Euclidean Hausdorff measure of the line segment $[a, b]$ in $\mathbb{R}^d$
equals $\mathrm{ofReal}\,\|b - a\|$. -/
theorem euclideanHausdorffMeasure_one_segment {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    μHE[1] (segment ℝ a b) = ENNReal.ofReal ‖b - a‖ := by
  have h := euclideanHausdorffMeasure_affine_image_one a (segmentParamCLM a b) (Icc (0 : ℝ) 1)
  rwa [Module.finrank_self, ← segment_eq_affine_image, segmentParamCLM_normDet, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one, mul_one] at h

/-- The real-valued $1$-dimensional Euclidean Hausdorff measure of the line segment $[a, b]$ in
$\mathbb{R}^d$ equals the Euclidean length $\|b - a\|$. -/
theorem toReal_euclideanHausdorffMeasure_one_segment {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    (μHE[1] (segment ℝ a b)).toReal = ‖b - a‖ := by
  rw [euclideanHausdorffMeasure_one_segment, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- Every line segment $[a, b]$ in $\mathbb{R}^d$ has finite $1$-dimensional Euclidean Hausdorff
measure. -/
theorem euclideanHausdorffMeasure_one_segment_lt_top {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) : μHE[1] (segment ℝ a b) < ⊤ := by
  rw [euclideanHausdorffMeasure_one_segment]; exact ENNReal.ofReal_lt_top

/-- Any singleton in $\mathbb{R}^d$ has zero $1$-dimensional Euclidean Hausdorff measure. -/
@[simp]
theorem euclideanHausdorffMeasure_one_singleton {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    μHE[1] ({p} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  rw [← segment_same ℝ p, euclideanHausdorffMeasure_one_segment, sub_self, norm_zero,
    ENNReal.ofReal_zero]

/-- Any subsingleton subset of $\mathbb{R}^d$ has zero $1$-dimensional Euclidean Hausdorff
measure. -/
theorem euclideanHausdorffMeasure_one_eq_zero_of_subsingleton {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s.Subsingleton) : μHE[1] s = 0 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · exact measure_empty
  · exact euclideanHausdorffMeasure_one_singleton p

/-- Two line segments in $\mathbb{R}^d$ whose intersection contains at most one point have
$\mu_{\mathrm{HE}}^1$-null intersection. -/
theorem euclideanHausdorffMeasure_one_inter_segment_eq_zero_of_subsingleton {d : ℕ}
    {a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (Fin d)}
    (h : (segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂).Subsingleton) :
    μHE[1] (segment ℝ a₁ b₁ ∩ segment ℝ a₂ b₂) = 0 :=
  euclideanHausdorffMeasure_one_eq_zero_of_subsingleton h

/-- Bochner parameterization of the $1$-dimensional Hausdorff line integral along a segment
$[a, b] \subseteq \mathbb{R}^d$:
$\int_{[a, b]} f\,d\mu_{\mathrm{HE}}^1 = \|b - a\| \int_0^1 f(a + t(b - a))\,dt$. -/
theorem integral_segment_muHE_one {d : ℕ} (a b : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in segment ℝ a b, f x ∂μHE[1] = ‖b - a‖ * ∫ t in (0 : ℝ)..1, f (a + t • (b - a)) := by
  have h := integral_affine_image_eq_normDet_smul_one a (segmentParamCLM a b)
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1)) f
  rw [Module.finrank_self, ← segment_eq_affine_image, segmentParamCLM_normDet] at h
  rw [h]
  simp only [segmentParamCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Single-segment $C^2$ midpoint quadrature error bound: if $f : \mathbb{R}^d \to \mathbb{R}$ is
$C^2$ on an open set $U$ containing $[a, b]$ and $\|D^2 f(x)\| \le K$ on $[a, b]$, then
$|\int_{[a, b]} f\,d\mu_{\mathrm{HE}}^1 - \|b - a\| f((a + b)/2)| \le K \|b - a\|^3 / 24$. -/
theorem abs_integral_segment_sub_midpoint_le {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    {a b : EuclideanSpace ℝ (Fin d)} {K : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hab : segment ℝ a b ⊆ U)
    (hK : ∀ x ∈ segment ℝ a b, ‖iteratedFDeriv ℝ 2 f x‖ ≤ K) :
    |(∫ x in segment ℝ a b, f x ∂μHE[1]) - ‖b - a‖ * f ((1 / 2 : ℝ) • (a + b))| ≤
      K * ‖b - a‖ ^ 3 / 24 := by
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ a + t • (b - a)
  have hφ_mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ segment ℝ a b := fun t ht ↦
    segment_eq_image' ℝ a b ▸ ⟨t, ht, rfl⟩
  have hφ_cd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (φ t) := fun t ht ↦
    hf.contDiffAt (hU.mem_nhds (hab (hφ_mem t ht)))
  let g : ℝ → ℝ := fun t ↦ f (φ t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (φ t) (b - a)
  let g'' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 f (φ t) (fun _ ↦ b - a)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hf.continuousOn.mono hab).comp (by fun_prop : Continuous φ).continuousOn hφ_mem
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    ((hφ_cd t (Ioo_subset_Icc_self ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      t (((hasDerivAt_id t).smul_const (b - a)).const_add a |>.congr_deriv (one_smul ℝ (b - a)))
  have hg'_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have hcd := hφ_cd t (Ioo_subset_Icc_self ht)
    have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) (φ t) :=
      hcd.differentiableAt_iteratedFDeriv (by norm_cast)
    have hdiff_comp : DifferentiableAt ℝ
        (fun s : ℝ ↦ iteratedFDeriv ℝ 1 f (a + s • (b - a)) (fun _ ↦ b - a)) t :=
      (hdiff1.comp t (by fun_prop : DifferentiableAt ℝ φ t)).continuousMultilinear_apply_const _
    rw [show g' = fun s ↦ iteratedFDeriv ℝ 1 f (a + s • (b - a)) (fun _ ↦ b - a) by
      ext s; simp [g', φ]]
    have hder := hdiff_comp.hasDerivAt
    rwa [hcd.deriv_fderiv_add_smul] at hder
  have hg''_bound : ∀ t ∈ Ioo (0 : ℝ) 1, |g'' t| ≤ K * ‖b - a‖ ^ 2 := fun t ht ↦ by
    have hop := (iteratedFDeriv ℝ 2 f (φ t)).le_opNorm (fun _ : Fin 2 ↦ b - a)
    simp only [Real.norm_eq_abs, Fin.prod_const] at hop
    exact hop.trans (mul_le_mul_of_nonneg_right
      (hK (φ t) (hφ_mem t (Ioo_subset_Icc_self ht))) (sq_nonneg _))
  have h1d := PaperLib.Quadrature.abs_integral_sub_midpoint_le_of_hasDerivAt_second
    (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hg_deriv hg'_deriv hg''_bound
  have hmid : φ ((0 + 1) / 2) = (1 / 2 : ℝ) • (a + b) := by
    ext i; simp only [φ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  dsimp only [g] at h1d
  rw [sub_zero, one_mul, hmid] at h1d
  rw [integral_segment_muHE_one, ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg (b - a))]
  exact (mul_le_mul_of_nonneg_left h1d (norm_nonneg _)).trans_eq (by ring)

/-- Composite midpoint quadrature sum of $f : \mathbb{R}^2 \to \mathbb{R}$ over an $m$-edge
polygonal chain with vertices $x_0, \dots, x_m$:
$\sum_{j = 0}^{m - 1} f\bigl(\frac{1}{2}(x_j + x_{j + 1})\bigr) \|x_{j + 1} - x_j\|$. -/
def polygonMidpointSum {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin m, f ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) * ‖x j.succ - x j.castSucc‖

theorem polygonMidpointSum_def {m : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    polygonMidpointSum f x =
      ∑ j : Fin m, f ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) * ‖x j.succ - x j.castSucc‖ := by
  rfl

@[simp]
theorem polygonMidpointSum_zero_fun {m : ℕ} (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    polygonMidpointSum (fun _ ↦ 0) x = 0 := by simp [polygonMidpointSum_def]

@[simp]
theorem polygonMidpointSum_zero_segments (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) : polygonMidpointSum f x = 0 := by
  simp [polygonMidpointSum_def]

/-- Mesh size $h = \max_{0 \le j < m} \|x_{j + 1} - x_j\|$ of a non-empty polygonal chain in
$\mathbb{R}^2$. -/
def polygonMeshSize {m : ℕ} (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖)

theorem polygonMeshSize_def {m : ℕ} (hm : 0 < m)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    polygonMeshSize hm x = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun j : Fin m ↦ ‖x j.succ - x j.castSucc‖) := by rfl

/-- Every edge length $\|x_{j + 1} - x_j\|$ is bounded above by `polygonMeshSize hm x`. -/
theorem norm_sub_le_polygonMeshSize {m : ℕ} (hm : 0 < m)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (j : Fin m) :
    ‖x j.succ - x j.castSucc‖ ≤ polygonMeshSize hm x := by
  rw [polygonMeshSize_def]
  exact Finset.le_sup' (fun i : Fin m ↦ ‖x i.succ - x i.castSucc‖) (Finset.mem_univ j)

/-- The polygonal mesh size is nonnegative. -/
theorem polygonMeshSize_nonneg {m : ℕ} (hm : 0 < m)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) : 0 ≤ polygonMeshSize hm x :=
  (norm_nonneg _).trans (norm_sub_le_polygonMeshSize hm x ⟨0, hm⟩)

/-- Additivity of perimeter: for a curve $\Gamma_p \subseteq \mathbb{R}^2$ covered by $m$ line
segments with $\mu_{\mathrm{HE}}^1$-null pairwise intersections, $(\mu_{\mathrm{HE}}^1 \Gamma_p)$
in $\mathbb{R}$ equals $\sum_{j = 0}^{m - 1} \|x_{j + 1} - x_j\|$. -/
theorem toReal_euclideanHausdorffMeasure_one_iUnion_segment {m : ℕ}
    {Γ_p : Set (EuclideanSpace ℝ (Fin 2))} (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hcover : (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p)
    (hdisj : Pairwise fun i j : Fin m ↦
      μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩
        segment ℝ (x j.castSucc) (x j.succ)) = 0) :
    (μHE[1] Γ_p).toReal = ∑ j : Fin m, ‖x j.succ - x j.castSucc‖ := by
  rw [← hcover, measure_iUnion₀ hdisj
    (fun j ↦ (measurableSet_segment_euclid (x j.castSucc) (x j.succ)).nullMeasurableSet),
    tsum_fintype]
  simp_rw [euclideanHausdorffMeasure_one_segment]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (norm_nonneg _)

/-- Sharp quantitative composite midpoint error bound on a 2D polygon $\Gamma_p$: when
$f \in C^2(U)$ on an open neighborhood $U$ of compact $\Gamma_p$
($\mu_{\mathrm{HE}}^1 \Gamma_p < \infty$) satisfies $\|D^2 f(y)\| \le K$ on $\Gamma_p$, any valid
polygonal decomposition of $\Gamma_p$ has quadrature error at most
$\frac{1}{24} K (\mu_{\mathrm{HE}}^1 \Gamma_p) h^2$. -/
theorem abs_integral_sub_polygonMidpointSum_le_sharp
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hΓ_fin : μHE[1] Γ_p < ⊤)
    (hK0 : 0 ≤ K) (hK : ∀ y ∈ Γ_p, ‖iteratedFDeriv ℝ 2 f y‖ ≤ K)
    {m : ℕ} (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    (hcover : (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p)
    (hdisj : Pairwise fun i j : Fin m ↦
      μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩
        segment ℝ (x j.castSucc) (x j.succ)) = 0) :
    |(∫ y in Γ_p, f y ∂μHE[1]) - polygonMidpointSum f x| ≤
      (1 / 24 : ℝ) * K * (μHE[1] Γ_p).toReal * polygonMeshSize hm x ^ 2 := by
  let seg : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ segment ℝ (x j.castSucc) (x j.succ)
  have hint : IntegrableOn f (⋃ j : Fin m, seg j) μHE[1] := hcover ▸
    (hf.continuousOn.mono hΓU).integrableOn_of_subset_isCompact
      hΓ_comp hΓ_comp.measurableSet Subset.rfl hΓ_fin.ne
  have hdecomp : ∫ y in Γ_p, f y ∂μHE[1] = ∑ j : Fin m, ∫ y in seg j, f y ∂μHE[1] := by
    rw [← hcover, integral_iUnion_ae
      (fun _ ↦ (measurableSet_segment_euclid _ _).nullMeasurableSet) hdisj hint, tsum_fintype]
  have hseg_sub : ∀ j : Fin m, seg j ⊆ Γ_p := fun j ↦ hcover ▸ subset_iUnion seg j
  rw [hdecomp, polygonMidpointSum_def, ← Finset.sum_sub_distrib]
  calc |∑ j : Fin m, ((∫ y in seg j, f y ∂μHE[1]) -
          f ((1 / 2 : ℝ) • (x j.castSucc + x j.succ)) * ‖x j.succ - x j.castSucc‖)|
      ≤ ∑ j : Fin m, K * ‖x j.succ - x j.castSucc‖ ^ 3 / 24 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [mul_comm (f _)]
          exact abs_integral_segment_sub_midpoint_le hU hf ((hseg_sub j).trans hΓU)
            fun y hy ↦ hK y (hseg_sub j hy))
    _ = ((1 / 24 : ℝ) * K) *
          ∑ j : Fin m, ‖x j.succ - x j.castSucc‖ * ‖x j.succ - x j.castSucc‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ((1 / 24 : ℝ) * K) * (∑ j : Fin m, ‖x j.succ - x j.castSucc‖) *
          polygonMeshSize hm x ^ 2 :=
        sum_weighted_sq_le_one (by positivity) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
          (norm_sub_le_polygonMeshSize hm x)
    _ = (1 / 24 : ℝ) * K * (μHE[1] Γ_p).toReal * polygonMeshSize hm x ^ 2 := by
        rw [← toReal_euclideanHausdorffMeasure_one_iUnion_segment x hcover hdisj]

/-- Uniform $O(h^2)$ composite midpoint convergence on a closed 2D polygon: for any open set
$U \subseteq \mathbb{R}^2$, compact curve $\Gamma_p \subseteq U$ with
$\mu_{\mathrm{HE}}^1 \Gamma_p < \infty$, and $f \in C^2(U)$, there exists a constant $C_1 > 0$
independent of the mesh such that every closed polygonal partition of $\Gamma_p$ satisfies
$|\int_{\Gamma_p} f\,d\mu_{\mathrm{HE}}^1 - \sum_{j = 0}^{m - 1} f(x_{j + 1/2}) \|x_{j + 1} - x_j\||
\le C_1 h^2$. -/
theorem exists_const_abs_integral_sub_polygonMidpointSum_le
    {U Γ_p : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsOpen U) (hΓ_comp : IsCompact Γ_p) (hΓU : Γ_p ⊆ U) (hΓ_fin : μHE[1] Γ_p < ⊤)
    (hf : ContDiffOn ℝ 2 f U) :
    ∃ C₁ > 0, ∀ (m : ℕ) (hm : 0 < m) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
      x (Fin.last m) = x 0 →
      (⋃ j : Fin m, segment ℝ (x j.castSucc) (x j.succ)) = Γ_p →
      (Pairwise fun i j : Fin m ↦
        μHE[1] (segment ℝ (x i.castSucc) (x i.succ) ∩
          segment ℝ (x j.castSucc) (x j.succ)) = 0) →
      |(∫ y in Γ_p, f y ∂μHE[1]) - polygonMidpointSum f x| ≤ C₁ * polygonMeshSize hm x ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := exists_uniform_iteratedFDeriv_bound_one hU hΓ_comp hΓU hf
  refine ⟨(1 / 24 : ℝ) * K * (μHE[1] Γ_p).toReal + 1, ?_, fun m hm x _ hcover hdisj ↦ ?_⟩
  · have hlen : 0 ≤ (μHE[1] Γ_p).toReal := ENNReal.toReal_nonneg; positivity
  · refine (abs_integral_sub_polygonMidpointSum_le_sharp hU hf hΓ_comp hΓU hΓ_fin hK0
      (hK 2 le_rfl) hm x hcover hdisj).trans ?_
    nlinarith [sq_nonneg (polygonMeshSize hm x)]

end Papers.arxiv_2410_10436
