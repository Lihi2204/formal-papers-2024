module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.PlanarBezierPlanarity

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Planar Cubic Bézier Drawings with Optimal Angular Resolution and `O(√n)` Curvature

Formalizes the main planar graph drawing theorem of Section 4 of `arXiv:2410.12083`
(`main.tex` L882–888): every finite `n`-vertex topologically planar simple graph `G` admits a
regular planar cubic Bézier drawing on an `O(n) × O(n)` integer grid (`[0, 16 n] × [0, 8 n]`) with
angular resolution at least `(1 / 5) / G.degree v` at every vertex `v` and curvature at most
`24 * √n` everywhere along every edge.
-/

public section

open scoped Real InnerProductSpace EuclideanSpace
open EuclideanGeometry Set

namespace Papers.arxiv_2410_12083

section CanonicalDrawingConstruction

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-! ### 7. Angular Resolution `≥ (1 / 5) / G.degree v` on `G ≤ T` -/

/-- Exact circular-angle identity: for any nonzero vectors `w₁, w₂ ∈ ℝ²`, the unoriented angle
between `w₁` and `w₂` equals `min |arg w₁ - arg w₂| (2 π - |arg w₁ - arg w₂|)`. -/
private lemma angle_eq_min_abs_arg {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    InnerProductGeometry.angle w₁ w₂ =
      min |(planarToComplex w₁).arg - (planarToComplex w₂).arg|
        (2 * π - |(planarToComplex w₁).arg - (planarToComplex w₂).arg|) := by
  set z₁ := planarToComplex w₁
  set z₂ := planarToComplex w₂
  have hz₁ : z₁ ≠ 0 := fun h ↦ hw₁ (planarToComplex.injective (by simpa [z₁] using h))
  have hz₂ : z₂ ≠ 0 := fun h ↦ hw₂ (planarToComplex.injective (by simpa [z₂] using h))
  have hn₁ : ‖w₁‖ = ‖z₁‖ := (LinearIsometryEquiv.norm_map planarToComplex w₁).symm
  have hn₂ : ‖w₂‖ = ‖z₂‖ := (LinearIsometryEquiv.norm_map planarToComplex w₂).symm
  have hn1_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hn2_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hre₁ : w₁ 0 = ‖z₁‖ * Real.cos z₁.arg := by
    have := Complex.norm_mul_cos_arg z₁; simpa [z₁] using this.symm
  have him₁ : w₁ 1 = ‖z₁‖ * Real.sin z₁.arg := by
    have := Complex.norm_mul_sin_arg z₁; simpa [z₁] using this.symm
  have hre₂ : w₂ 0 = ‖z₂‖ * Real.cos z₂.arg := by
    have := Complex.norm_mul_cos_arg z₂; simpa [z₂] using this.symm
  have him₂ : w₂ 1 = ‖z₂‖ * Real.sin z₂.arg := by
    have := Complex.norm_mul_sin_arg z₂; simpa [z₂] using this.symm
  have hcos : ⟪w₁, w₂⟫_ℝ / (‖w₁‖ * ‖w₂‖) = Real.cos (z₁.arg - z₂.arg) := by
    have hin : ⟪w₁, w₂⟫_ℝ = w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1 := by
      rw [← mkPt_eta w₁, ← mkPt_eta w₂, inner_mkPt]; rfl
    rw [hin, hre₁, him₁, hre₂, him₂, hn₁, hn₂, Real.cos_sub]
    field_simp [hn1_pos.ne', hn2_pos.ne']
  rw [InnerProductGeometry.angle, hcos]
  set d := |z₁.arg - z₂.arg|
  have hd_le : d ≤ 2 * π := by
    have h1 := Complex.neg_pi_lt_arg z₁
    have h2 := Complex.arg_le_pi z₁
    have h3 := Complex.neg_pi_lt_arg z₂
    have h4 := Complex.arg_le_pi z₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcos_d : Real.cos (z₁.arg - z₂.arg) = Real.cos d := (Real.cos_abs _).symm
  rw [hcos_d]
  by_cases hle : d ≤ π
  · rw [min_eq_left (by linarith), Real.arccos_cos (abs_nonneg _) hle]
  · push Not at hle
    rw [min_eq_right (by linarith), show Real.cos d = Real.cos (2 * π - d) by
      rw [Real.cos_two_pi_sub], Real.arccos_cos (by linarith) (by linarith)]

/-- Characterize `Complex.arg` directly from `cos` and `sin` on `(-π, π]`. -/
private lemma arg_eq_of_cos_sin {z : ℂ} {θ : ℝ} (hθ : θ ∈ Ioc (-π) π) (hz : z ≠ 0)
    (hc : Real.cos θ = z.re / ‖z‖) (hs : Real.sin θ = z.im / ‖z‖) : z.arg = θ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have heq : z = (‖z‖ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;>
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, mul_div_cancel₀ _ hn.ne']
  rw [heq, Complex.arg_real_mul _ hn, Complex.arg_cos_add_sin_mul_I hθ]

/-- On the open right half-plane `z.re > 0`, `z.arg = arctan (z.im / z.re)`. -/
private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hre : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hcos : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hne
  have hsin : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, hsin, hcos, div_div_div_cancel_right₀ hn.ne']
  have hsq : z.im ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_pos_of_pos hre]
  have him_lo : -1 < z.im / ‖z‖ := by
    rw [lt_div_iff₀ hn]; nlinarith [norm_nonneg z]
  have him_hi : z.im / ‖z‖ < 1 := by
    rw [div_lt_one hn]; nlinarith [norm_nonneg z]
  have hlo : -(π / 2) < z.arg := by
    rw [Complex.arg_of_re_nonneg hre.le, ← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (by norm_num) him_lo him_hi.le
  have hhi : z.arg < π / 2 := by
    rw [Complex.arg_of_re_nonneg hre.le, ← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin him_lo.le him_hi (by norm_num)
  rw [← htan, Real.arctan_tan hlo hhi]

/-- On the second quadrant (`z.re < 0`, `z.im ≥ 0`), `z.arg = arctan (z.im / z.re) + π`. -/
private lemma arg_eq_arctan_add_pi {z : ℂ} (hre : z.re < 0) (him : 0 ≤ z.im) :
    z.arg = Real.arctan (z.im / z.re) + π := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hpos : 0 < (-z).re := by simp [hre]
  have h1 : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [arg_eq_arctan_of_re_pos hpos]; simp [neg_div_neg_eq]
  have hlo : -(π / 2) < (-z).arg := by rw [h1]; exact Real.neg_pi_div_two_lt_arctan _
  have hhi : (-z).arg ≤ 0 := by
    rw [h1]
    exact (Real.arctan_mono (div_nonpos_of_nonneg_of_nonpos him hre.le)).trans_eq Real.arctan_zero
  have hneg_ne : -z ≠ 0 := neg_ne_zero.mpr hne
  rw [← h1]
  refine arg_eq_of_cos_sin ⟨by linarith [Real.pi_pos], by linarith⟩ hne ?_ ?_
  · rw [Real.cos_add_pi, Complex.cos_arg hneg_ne]; simp [neg_div]
  · rw [Real.sin_add_pi, Complex.sin_arg (-z)]; simp [neg_div]

/-- On the third quadrant (`z.re < 0`, `z.im < 0`), `z.arg = arctan (z.im / z.re) - π`. -/
private lemma arg_eq_arctan_sub_pi {z : ℂ} (hre : z.re < 0) (him : z.im < 0) :
    z.arg = Real.arctan (z.im / z.re) - π := by
  have hne : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hpos : 0 < (-z).re := by simp [hre]
  have h1 : (-z).arg = Real.arctan (z.im / z.re) := by
    rw [arg_eq_arctan_of_re_pos hpos]; simp [neg_div_neg_eq]
  have hlo : 0 < (-z).arg := by rw [h1]; exact Real.arctan_pos.mpr (div_pos_of_neg_of_neg him hre)
  have hhi : (-z).arg < π / 2 := by rw [h1]; exact Real.arctan_lt_pi_div_two _
  have hneg_ne : -z ≠ 0 := neg_ne_zero.mpr hne
  rw [← h1]
  refine arg_eq_of_cos_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hne ?_ ?_
  · rw [Real.cos_sub_pi, Complex.cos_arg hneg_ne]; simp [neg_div]
  · rw [Real.sin_sub_pi, Complex.sin_arg (-z)]; simp [neg_div]

/-- `Complex.arg` bounds for a vector `(x, y)` in each elementary sector. -/
private lemma arg_mem_Ioo_of_pos_pos_lt {w : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < w 1) (hxy : w 1 < w 0) :
    (planarToComplex w).arg ∈ Ioo (0 : ℝ) (π / 4) := by
  have hx : 0 < w 0 := by linarith
  have h1 : (planarToComplex w).arg = Real.arctan (w 1 / w 0) :=
    arg_eq_arctan_of_re_pos (by simpa using hx)
  rw [h1]
  refine ⟨Real.arctan_pos.mpr (div_pos hy hx), ?_⟩
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono ((div_lt_one hx).mpr hxy)

/-- For a `Port R` tangent `P = planarEdgeP B k` with `δ ≤ k ≤ 1 - δ` and `0 < δ ≤ 1/5`,
the angle `arg (planarToComplex P)` lies in `[2/5 * δ, π/4 - 2/5 * δ]`. -/
private lemma arg_planarEdgeP_bounds {B : EuclideanSpace ℝ (Fin 2)} {k δ : ℝ}
    (hb2 : 0 ≤ B 1) (hb0 : 0 < B 0) (hb12 : B 1 ≤ B 0) (hk : k ∈ Ioo (0 : ℝ) 1)
    (hδ1 : δ ≤ k) (hδ2 : δ ≤ 1 - k) :
    (2 / 5 : ℝ) * δ ≤ (planarToComplex (planarEdgeP B k)).arg ∧
      (planarToComplex (planarEdgeP B k)).arg ≤ π / 4 - (2 / 5 : ℝ) * δ := by
  have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hb2 hb0.le
  have hs1 : B 1 / B 0 ≤ 1 := (div_le_one hb0).mpr hb12
  have hPx : 0 < planarEdgeP B k 0 := by rw [planarEdgeP_zero]; nlinarith [hk.1]
  have hPy : 0 < planarEdgeP B k 1 := by rw [planarEdgeP_one]; nlinarith [hk.1, hk.2]
  have hPyx : planarEdgeP B k 1 < planarEdgeP B k 0 := by
    rw [planarEdgeP_zero, planarEdgeP_one]; linarith [hk.1]
  have harg_Ioo := arg_mem_Ioo_of_pos_pos_lt hPy hPyx
  have hP_ne : planarEdgeP B k ≠ 0 := by
    intro h0; have := congrArg (fun p ↦ p 0) h0; simp at this; linarith
  have hlo := planarEdgeBezier_angle_lower_boundary hb2 hb0 hb12 hk
  have hhi := planarEdgeBezier_angle_upper_boundary hb2 hb0 hb12 hk
  have hd : deriv (planarEdgeBezier B k).eval 0 = (3 : ℝ) • planarEdgeP B k := by
    rw [CubicBezier.deriv_eval_zero]; simp [mkPt_zero_zero]
  rw [hd, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 3)] at hlo hhi
  have harg10 : (planarToComplex (mkPt 1 0)).arg = 0 := by
    change (1 : ℂ).arg = 0; exact Complex.arg_one
  have harg11 : (planarToComplex (mkPt 1 1)).arg = π / 4 := by
    rw [arg_eq_arctan_of_re_pos (by simp)]; simp [Real.arctan_one]
  have h10_ne : mkPt 1 0 ≠ 0 := by intro h; have := congrArg (fun p ↦ p 0) h; simp at this
  have h11_ne : mkPt 1 1 ≠ 0 := by intro h; have := congrArg (fun p ↦ p 0) h; simp at this
  have hang_lo := angle_eq_min_abs_arg h10_ne hP_ne
  rw [harg10, zero_sub, abs_neg, abs_of_pos harg_Ioo.1,
    min_eq_left (by linarith [harg_Ioo.2, Real.pi_pos])] at hang_lo
  have hang_hi := angle_eq_min_abs_arg h11_ne hP_ne
  rw [harg11, abs_of_pos (by linarith [harg_Ioo.2]),
    min_eq_left (by linarith [harg_Ioo.1, Real.pi_pos])] at hang_hi
  rw [hang_lo] at hlo; rw [hang_hi] at hhi
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact `arg` transformation under `isoPortL`, `isoPortMR`, `isoPortML`, and negation. -/
private lemma arg_isoPortL {w : EuclideanSpace ℝ (Fin 2)}
    (hw : (planarToComplex w).arg ∈ Ioo (0 : ℝ) (π / 4)) :
    (planarToComplex (isoPortL w)).arg = π - (planarToComplex w).arg := by
  have hz : planarToComplex w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnorm : ‖planarToComplex (isoPortL w)‖ = ‖planarToComplex w‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hneL : planarToComplex (isoPortL w) ≠ 0 := by
    intro h; apply hz; rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  refine arg_eq_of_cos_sin ⟨by linarith [hw.2, Real.pi_pos], by linarith [hw.1]⟩ hneL ?_ ?_
  · rw [Real.cos_pi_sub, Complex.cos_arg hz, hnorm]; simp [isoPortL_zero, neg_div]
  · rw [Real.sin_pi_sub, Complex.sin_arg, hnorm]; simp [isoPortL_one]

private lemma arg_isoPortMR {w : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < w 1) (hxy : w 1 < w 0) :
    (planarToComplex (isoPortMR w)).arg = (planarToComplex w).arg - π / 2 := by
  have hw := arg_mem_Ioo_of_pos_pos_lt hy hxy
  have hz : planarToComplex w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnorm : ‖planarToComplex (isoPortMR w)‖ = ‖planarToComplex w‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hne : planarToComplex (isoPortMR w) ≠ 0 := by
    intro h; apply hz; rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  refine arg_eq_of_cos_sin ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩ hne
    ?_ ?_
  · rw [Real.cos_sub_pi_div_two, Complex.sin_arg, hnorm]; simp [isoPortMR_zero]
  · rw [Real.sin_sub_pi_div_two, Complex.cos_arg hz, hnorm]; simp [isoPortMR_one, neg_div]

private lemma arg_isoPortML {w : EuclideanSpace ℝ (Fin 2)}
    (hy : 0 < w 1) (hxy : w 1 < w 0) :
    (planarToComplex (isoPortML w)).arg = -(π / 2) - (planarToComplex w).arg := by
  have hw := arg_mem_Ioo_of_pos_pos_lt hy hxy
  have hz : planarToComplex w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnorm : ‖planarToComplex (isoPortML w)‖ = ‖planarToComplex w‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  have hne : planarToComplex (isoPortML w) ≠ 0 := by
    intro h; apply hz; rw [← norm_eq_zero, ← hnorm, h, norm_zero]
  refine arg_eq_of_cos_sin ⟨by linarith [hw.2, Real.pi_pos], by linarith [hw.1, Real.pi_pos]⟩ hne
    ?_ ?_
  · rw [show -(π / 2) - (planarToComplex w).arg = -((planarToComplex w).arg + π / 2) by ring,
      Real.cos_neg, Real.cos_add_pi_div_two, Complex.sin_arg, hnorm]
    simp [isoPortML_zero, neg_div]
  · rw [show -(π / 2) - (planarToComplex w).arg = -((planarToComplex w).arg + π / 2) by ring,
      Real.sin_neg, Real.sin_add_pi_div_two, Complex.cos_arg hz, hnorm]
    simp [isoPortML_one, neg_div]

private lemma arg_mem_freeM {w : EuclideanSpace ℝ (Fin 2)} (habs : |w 0| < w 1) :
    (planarToComplex w).arg ∈ Ioo (π / 4) (3 * π / 4) := by
  have hy : 0 < w 1 := lt_of_le_of_lt (abs_nonneg _) habs
  have hlo : -w 1 < w 0 := (abs_lt.mp habs).1
  have hhi : w 0 < w 1 := (abs_lt.mp habs).2
  by_cases hx0 : w 0 = 0
  · have hz : planarToComplex w = (w 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hx0]
    rw [hz, Complex.arg_real_mul _ hy, Complex.arg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · rw [arg_eq_arctan_add_pi (by simpa using hneg) (by simpa using hy.le)]
      simp only [planarToComplex_re, planarToComplex_im]
      have hdiv_lt : w 1 / w 0 < -1 := by
        rw [div_lt_iff_of_neg hneg]; linarith
      have ha_lt : Real.arctan (w 1 / w 0) < -(π / 4) := by
        rw [← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono hdiv_lt
      have ha_gt : -(π / 2) < Real.arctan (w 1 / w 0) := Real.neg_pi_div_two_lt_arctan _
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [arg_eq_arctan_of_re_pos (by simpa using hpos)]
      simp only [planarToComplex_re, planarToComplex_im]
      have hdiv_gt : 1 < w 1 / w 0 := (one_lt_div hpos).mpr hhi
      have ha_gt : π / 4 < Real.arctan (w 1 / w 0) := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono hdiv_gt
      have ha_lt : Real.arctan (w 1 / w 0) < π / 2 := Real.arctan_lt_pi_div_two _
      exact ⟨ha_gt, by linarith [Real.pi_pos]⟩

private lemma arg_mem_freeL {w : EuclideanSpace ℝ (Fin 2)} (hy : w 1 < 0) (hxy : w 0 < w 1) :
    (planarToComplex w).arg ∈ Ioo (-π) (-(3 * π / 4)) := by
  have hx : w 0 < 0 := by linarith
  rw [arg_eq_arctan_sub_pi (by simpa using hx) (by simpa using hy)]
  simp only [planarToComplex_re, planarToComplex_im]
  have hdiv_pos : 0 < w 1 / w 0 := div_pos_of_neg_of_neg hy hx
  have hdiv_lt1 : w 1 / w 0 < 1 := by rw [div_lt_one_of_neg hx]; exact hxy
  have ha_pos : 0 < Real.arctan (w 1 / w 0) := Real.arctan_pos.mpr hdiv_pos
  have ha_lt : Real.arctan (w 1 / w 0) < π / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono hdiv_lt1
  exact ⟨by linarith, by linarith⟩

private lemma arg_mem_freeR {w : EuclideanSpace ℝ (Fin 2)} (hy : w 1 < 0) (hxy : -w 1 < w 0) :
    (planarToComplex w).arg ∈ Ioo (-(π / 4)) 0 := by
  have hx : 0 < w 0 := by linarith
  rw [arg_eq_arctan_of_re_pos (by simpa using hx)]
  simp only [planarToComplex_re, planarToComplex_im]
  have hdiv_neg : w 1 / w 0 < 0 := div_neg_of_neg_of_pos hy hx
  have hdiv_gt : -1 < w 1 / w 0 := by rw [lt_div_iff₀ hx]; linarith
  have ha_neg : Real.arctan (w 1 / w 0) < 0 := Real.arctan_lt_zero.mpr hdiv_neg
  have ha_gt : -(π / 4) < Real.arctan (w 1 / w 0) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_strictMono hdiv_gt
  exact ⟨ha_gt, ha_neg⟩

private lemma arg_smul_pos {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin 2)) :
    (planarToComplex (c • w)).arg = (planarToComplex w).arg := by
  rw [map_smul, Complex.real_smul, Complex.arg_real_mul _ hc]

/-- Classification of the 9 angular sectors around a vertex `w` in `planarBezierDrawing C G`. -/
private inductive EdgeSector
  | baseRight  -- ray 0 (only at v0)
  | portR      -- [δ, π/4 - δ]
  | freeM      -- (π/4, 3π/4) (at most 1 edge)
  | portL      -- [3π/4 + δ, π - δ]
  | baseLeft   -- ray π (only at v1)
  | freeL      -- (-π, -3π/4) (at most 1 edge, never at v0/v1)
  | portML     -- [-3π/4 + δ, -π/2 - δ]
  | portMR     -- [-π/2 + δ, -π/4 - δ]
  | freeR      -- (-π/4, 0) (at most 1 edge, never at v0/v1)
  deriving DecidableEq

/-- Sector classification of an incident edge `(v, u)` at `v` in `planarBezierDrawing C G`. -/
private noncomputable def edgeSectorOf (C : CanonicalOrdering T) (v u : V) : EdgeSector := by
  classical
  let w := C.equiv.symm v
  let a := C.equiv.symm u
  exact
    if w.1 < a.1 then
      if IsLeftEdge C w a then .portR
      else if IsRightEdge C w a then .portL
      else if IsInnerEdge C w a then .freeM
      else .baseRight
    else
      if IsLeftEdge C a w then .freeL
      else if IsRightEdge C a w then .freeR
      else if IsInnerEdge C a w then
        if C.finalShift.x w ≤ C.finalShift.x a then .portMR else .portML
      else .baseLeft

/-- Sector-by-sector `Complex.arg` containment predicate for an edge leaving vertex `v`. -/
private def edgeSectorArgProp {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u : V} (h : G.Adj v u) : Prop :=
  let w := C.equiv.symm v
  let δ : ℝ := (2 / 5 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ)
  let θ := (planarToComplex
    (deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h).eval 0)).arg
  match edgeSectorOf C v u with
  | .baseRight => θ = 0 ∧ w.1 = 0
  | .portR     => θ ∈ Icc δ (π / 4 - δ)
  | .freeM     => θ ∈ Ioo (π / 4) (3 * π / 4)
  | .portL     => θ ∈ Icc (3 * π / 4 + δ) (π - δ)
  | .baseLeft  => θ = π ∧ w.1 = 1
  | .freeL     => θ ∈ Ioo (-π) (-(3 * π / 4)) ∧ 2 ≤ w.1
  | .portML    => θ ∈ Icc (-(3 * π / 4) + δ) (-(π / 2) - δ)
  | .portMR    => θ ∈ Icc (-(π / 2) + δ) (-(π / 4) - δ)
  | .freeR     => θ ∈ Ioo (-(π / 4)) 0 ∧ 2 ≤ w.1

/-- Sector `Complex.arg` bounds for upward edges (`w.1 < a.1`). -/
private lemma planarBezierDrawing_sector_arg_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u : V} (h : G.Adj v u)
    (hlt : (C.equiv.symm v).1 < (C.equiv.symm u).1) :
    edgeSectorArgProp C hGT h := by
  classical
  dsimp only [edgeSectorArgProp]
  set w := C.equiv.symm v
  set a := C.equiv.symm u
  set d := G.degree v
  have hCw : C.equiv w = v := C.equiv.apply_symm_apply v
  have hdeg_w : G.degree (C.equiv w) = d := by rw [hCw]
  set δ : ℝ := (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hT : T.Adj (C.equiv w) (C.equiv a) := by simpa [w, a] using hGT h
  have hreal : G.Adj (C.equiv w) (C.equiv a) := by simpa [w, a] using h
  have hslot_bd : ∀ {S : Finset (Fin C.n)} {lt : Fin C.n → Fin C.n → Prop}
      [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) {x : Fin C.n} (hxS : x ∈ S)
      (hxR : G.Adj (C.equiv w) (C.equiv x)),
      1 / ((d + 1 : ℕ) : ℝ) ≤
        slotParam S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt d x ∧
      1 / ((d + 1 : ℕ) : ℝ) ≤
        1 - slotParam S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt d x := by
    intro S lt _ hirr x hxS hxR
    have hcard : (S.filter fun y ↦ G.Adj (C.equiv w) (C.equiv y)).card ≤ d := by
      simpa [hdeg_w] using portSet_real_card_le_degree C G w S
    obtain ⟨h1, h2⟩ := slotParam_real_bounds S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt
      hirr hcard hxS hxR
    refine ⟨h1, ?_⟩
    have hsub : 1 - (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 / ((d + 1 : ℕ) : ℝ) := by
      field_simp [hd1_pos.ne']; push_cast; ring
    linarith
  have hδ_eq : (2 / 5 : ℝ) * ((d : ℝ) + 1)⁻¹ = δ := by dsimp only [δ]; push_cast; ring
  have hw_eq : C.equiv.symm v = w := rfl
  have ha_eq : C.equiv.symm u = a := rfl
  simp only [edgeSectorOf, CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
  simp only [hw_eq, ha_eq]
  simp only [hlt, ↓reduceIte]
  split_ifs with hL hR hI
  · -- Port R
    obtain ⟨hy, hu, _⟩ := shiftInv_left_geom C hL
    set B := shiftPt C a - shiftPt C w
    have hB1 : 0 ≤ B 1 := by
      have : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a : ℝ) := by exact_mod_cast hy
      simp only [B, PiLp.sub_apply, shiftPt_one]; linarith
    have hBu : B 1 + 4 ≤ B 0 := by
      have : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
      rw [uInt_cast, uInt_cast] at this
      simp only [B, PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith
    have hdir : directedEdgeCurve C G w a =
        (planarEdgeBezier B (paramR C G w a)).mapAffine
          (similarityAffine (shiftPt C w) 1 isoPortR) := directedEdgeCurve_of_left C G hL
    rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul, isoPortR_apply,
      CubicBezier.deriv_eval_zero]
    simp only [planarEdgeBezier_p0, planarEdgeBezier_p1]
    rw [mkPt_zero_zero, sub_zero, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    obtain ⟨hb1, hb2⟩ := hslot_bd (S := portRSet C w) (lt := fun x y ↦ y.1 < x.1)
      (fun _ ↦ lt_irrefl _) (by exact (mem_portRSet_iff _ _ _).mpr hL) hreal
    have hbd := arg_planarEdgeP_bounds hB1 (by linarith) (by linarith)
      (paramR_mem_Ioo C G hL) (by simpa [paramR_eq_slotParam, hdeg_w] using hb1)
      (by simpa [paramR_eq_slotParam, hdeg_w] using hb2)
    exact ⟨by linarith [hbd.1, hδ_eq], by linarith [hbd.2, hδ_eq]⟩
  · -- Port L
    obtain ⟨hy, hu, hv⟩ := shiftInv_right_geom C hR
    set B := isoPortL (shiftPt C a - shiftPt C w)
    have hB0 : B 0 = (C.finalShift.x w : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
    have hB1 : B 1 = (C.finalShift.y a : ℝ) - (C.finalShift.y w : ℝ) := by
      simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt_one]
    have hy' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a : ℝ) := by exact_mod_cast hy
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by exact_mod_cast hv
    rw [vInt_cast, vInt_cast] at hv'
    have hdir : directedEdgeCurve C G w a =
        (planarEdgeBezier B (paramL C G w a)).mapAffine
          (similarityAffine (shiftPt C w) 1 isoPortL) := directedEdgeCurve_of_right C G hR
    rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul, CubicBezier.deriv_eval_zero]
    simp only [planarEdgeBezier_p0, planarEdgeBezier_p1]
    rw [mkPt_zero_zero, sub_zero, isoPortL.map_smul, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    obtain ⟨hb1, hb2⟩ := hslot_bd (S := portLSet C w) (lt := fun x y ↦ y.1 < x.1)
      (fun _ ↦ lt_irrefl _) (by exact (mem_portLSet_iff _ _ _).mpr hR) hreal
    have hbd := arg_planarEdgeP_bounds (B := B) (k := paramL C G w a)
      (by rw [hB1]; linarith) (by rw [hB0]; linarith) (by rw [hB0, hB1]; linarith)
      (paramL_mem_Ioo C G hR) (by simpa [paramL_eq_slotParam, hdeg_w] using hb1)
      (by simpa [paramL_eq_slotParam, hdeg_w] using hb2)
    have hk := paramL_mem_Ioo C G hR
    have hPy : 0 < planarEdgeP B (paramL C G w a) 1 := by
      rw [planarEdgeP_one]
      have := div_nonneg (by rw [hB1]; linarith : 0 ≤ B 1) (by rw [hB0]; linarith : 0 ≤ B 0)
      nlinarith [hk.1, hk.2]
    have hPyx : planarEdgeP B (paramL C G w a) 1 < planarEdgeP B (paramL C G w a) 0 := by
      rw [planarEdgeP_zero, planarEdgeP_one]; linarith [hk.1]
    rw [arg_isoPortL (arg_mem_Ioo_of_pos_pos_lt hPy hPyx)]
    exact ⟨by linarith [hbd.2, hδ_eq], by linarith [hbd.1, hδ_eq]⟩
  · -- Free M
    obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    have hu' : (uInt C.finalShift a : ℝ) + 4 ≤ (uInt C.finalShift w : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift w : ℝ) + 4 ≤ (vInt C.finalShift a : ℝ) := by exact_mod_cast hv
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    by_cases hx : C.finalShift.x a ≤ C.finalShift.x w
    · set B := isoPortMR.symm (shiftPt C w - shiftPt C a)
      have hB0 : B 0 = (C.finalShift.y a : ℝ) - (C.finalShift.y w : ℝ) := by
        simp only [B, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB1 : B 1 = (C.finalShift.x w : ℝ) - (C.finalShift.x a : ℝ) := by
        simp only [B, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
      have hx' : (C.finalShift.x a : ℝ) ≤ (C.finalShift.x w : ℝ) := by exact_mod_cast hx
      have hB1_nn : 0 ≤ B 1 := by rw [hB1]; linarith
      have hBu_ge : B 1 + 4 ≤ B 0 := by rw [hB0, hB1]; linarith
      have hdir : directedEdgeCurve C G w a =
          ((planarEdgeBezier B (paramMR C G a w)).mapAffine
            (similarityAffine (shiftPt C a) 1 isoPortMR)).reverse :=
        directedEdgeCurve_of_inner_right C G hI hx
      rw [hdir, CubicBezier.deriv_eval_reverse, sub_zero, CubicBezier.deriv_mapSimilarity,
        one_smul, CubicBezier.deriv_eval_one]
      simp only [planarEdgeBezier_p2, planarEdgeBezier_p3]
      rw [isoPortMR.map_smul, ← smul_neg, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
      have hk := paramMR_mem_Ioo C G hI hx
      have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hB1_nn (by linarith)
      have hs1 : B 1 / B 0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine arg_mem_freeM ?_
      simp only [PiLp.neg_apply, isoPortMR_zero, isoPortMR_one, neg_neg, PiLp.sub_apply,
        planarEdgeP_zero, planarEdgeP_one, abs_neg]
      rw [abs_lt]
      exact ⟨by nlinarith [hk.1, hk.2, hs0, hs1], by nlinarith [hk.1, hk.2, hs0, hs1]⟩
    · set B := isoPortML (shiftPt C w - shiftPt C a)
      have hB0 : B 0 = (C.finalShift.y a : ℝ) - (C.finalShift.y w : ℝ) := by
        simp only [B, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB1 : B 1 = (C.finalShift.x a : ℝ) - (C.finalShift.x w : ℝ) := by
        simp only [B, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
      have hx' : (C.finalShift.x w : ℝ) < (C.finalShift.x a : ℝ) := by
        exact_mod_cast (not_le.mp hx)
      have hB1_nn : 0 ≤ B 1 := by rw [hB1]; linarith
      have hBu_ge : B 1 + 4 ≤ B 0 := by rw [hB0, hB1]; linarith
      have hdir : directedEdgeCurve C G w a =
          ((planarEdgeBezier B (paramML C G a w)).mapAffine
            (similarityAffine (shiftPt C a) 1 isoPortML)).reverse :=
        directedEdgeCurve_of_inner_left C G hI (not_le.mp hx)
      rw [hdir, CubicBezier.deriv_eval_reverse, sub_zero, CubicBezier.deriv_mapSimilarity,
        one_smul, CubicBezier.deriv_eval_one]
      simp only [planarEdgeBezier_p2, planarEdgeBezier_p3]
      rw [isoPortML.map_smul, ← smul_neg, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
      have hk := paramML_mem_Ioo C G hI (not_le.mp hx)
      have hs0 : 0 ≤ B 1 / B 0 := div_nonneg hB1_nn (by linarith)
      have hs1 : B 1 / B 0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine arg_mem_freeM ?_
      simp only [PiLp.neg_apply, isoPortML_zero, isoPortML_one, neg_neg, PiLp.sub_apply,
        planarEdgeP_zero, planarEdgeP_one]
      rw [abs_lt]
      exact ⟨by nlinarith [hk.1, hk.2, hs0, hs1], by nlinarith [hk.1, hk.2, hs0, hs1]⟩
  · -- Base Right (w = 0, a = 1)
    have hB : IsBaseEdge w a := by
      rcases edge_classify C hlt hT with hB | h1 | h2 | h3
      · exact hB
      · exact absurd h1 hL
      · exact absurd h2 hR
      · exact absurd h3 hI
    have hw0 : w = ⟨0, by omega⟩ := Fin.ext hB.1
    have ha1 : a = ⟨1, by omega⟩ := Fin.ext hB.2
    have hdir : directedEdgeCurve C G w a = CubicBezier.line (shiftPt C w) (shiftPt C a) := by
      exact directedEdgeCurve_of_not_edge C G hL hR hI
    rw [hdir, CubicBezier.deriv_eval_zero]
    have hdL : (3 : ℝ) • ((CubicBezier.line (shiftPt C w) (shiftPt C a)).p1 -
        (CubicBezier.line (shiftPt C w) (shiftPt C a)).p0) =
        (C.finalShift.x a : ℝ) • mkPt 1 0 := by
      apply mkPt_ext
      · simp only [CubicBezier.line_p0, CubicBezier.line_p1, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, shiftPt_zero, mkPt_zero, hw0, C.shiftInv_final.v0_pos.1,
          Nat.cast_zero]; ring
      · simp only [CubicBezier.line_p0, CubicBezier.line_p1, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, shiftPt_one, mkPt_one, hw0, ha1, C.shiftInv_final.v0_pos.2,
          C.shiftInv_final.v1_pos.2, Nat.cast_zero]; ring
    rw [hdL]
    have hxa_pos : (0 : ℝ) < (C.finalShift.x a : ℝ) := by
      rw [ha1, C.shiftInv_final.v1_pos.1]; positivity
    rw [arg_smul_pos hxa_pos]
    exact ⟨by
      rw [show planarToComplex (mkPt 1 0) = 1 by apply Complex.ext <;> simp, Complex.arg_one],
      hB.1⟩

/-- Sector `Complex.arg` bounds for downward edges (`¬ w.1 < a.1`). -/
private lemma planarBezierDrawing_sector_arg_gt {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u : V} (h : G.Adj v u)
    (hlt : ¬ (C.equiv.symm v).1 < (C.equiv.symm u).1) :
    edgeSectorArgProp C hGT h := by
  classical
  dsimp only [edgeSectorArgProp]
  set w := C.equiv.symm v
  set a := C.equiv.symm u
  set d := G.degree v
  have hCw : C.equiv w = v := C.equiv.apply_symm_apply v
  have hdeg_w : G.degree (C.equiv w) = d := by rw [hCw]
  set δ : ℝ := (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hT : T.Adj (C.equiv w) (C.equiv a) := by simpa [w, a] using hGT h
  have hreal : G.Adj (C.equiv w) (C.equiv a) := by simpa [w, a] using h
  have hne_wa : w.1 ≠ a.1 := fun heq ↦ h.ne (C.equiv.symm.injective (Fin.ext heq))
  have hlt' : a.1 < w.1 := lt_of_le_of_ne (not_lt.mp hlt) hne_wa.symm
  have hslot_bd : ∀ {S : Finset (Fin C.n)} {lt : Fin C.n → Fin C.n → Prop}
      [DecidableRel lt] (hirr : ∀ x, ¬ lt x x) {x : Fin C.n} (hxS : x ∈ S)
      (hxR : G.Adj (C.equiv w) (C.equiv x)),
      1 / ((d + 1 : ℕ) : ℝ) ≤
        slotParam S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt d x ∧
      1 / ((d + 1 : ℕ) : ℝ) ≤
        1 - slotParam S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt d x := by
    intro S lt _ hirr x hxS hxR
    have hcard : (S.filter fun y ↦ G.Adj (C.equiv w) (C.equiv y)).card ≤ d := by
      simpa [hdeg_w] using portSet_real_card_le_degree C G w S
    obtain ⟨h1, h2⟩ := slotParam_real_bounds S (fun y ↦ G.Adj (C.equiv w) (C.equiv y)) lt
      hirr hcard hxS hxR
    refine ⟨h1, ?_⟩
    have hsub : 1 - (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 / ((d + 1 : ℕ) : ℝ) := by
      field_simp [hd1_pos.ne']; push_cast; ring
    linarith
  have hδ_eq : (2 / 5 : ℝ) * ((d : ℝ) + 1)⁻¹ = δ := by dsimp only [δ]; push_cast; ring
  have hw_eq : C.equiv.symm v = w := rfl
  have ha_eq : C.equiv.symm u = a := rfl
  simp only [edgeSectorOf, CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
  simp only [hw_eq, ha_eq]
  simp only [hlt, ↓reduceIte]
  split_ifs with hL hR hI hx
  · -- Free L
    obtain ⟨hy, hu, _⟩ := shiftInv_left_geom C hL
    set B := shiftPt C w - shiftPt C a
    have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y w : ℝ) := by exact_mod_cast hy
    have hu' : (uInt C.finalShift a : ℝ) + 4 ≤ (uInt C.finalShift w : ℝ) := by exact_mod_cast hu
    rw [uInt_cast, uInt_cast] at hu'
    have hB0 : B 0 = (C.finalShift.x w : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, PiLp.sub_apply, shiftPt_zero]
    have hB1 : B 1 = (C.finalShift.y w : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, PiLp.sub_apply, shiftPt_one]
    have hB1_ge : 2 ≤ B 1 := by rw [hB1]; linarith
    have hBu_ge : B 1 + 4 ≤ B 0 := by rw [hB0, hB1]; linarith
    have hdir : directedEdgeCurve C G a w =
        (planarEdgeBezier B (paramR C G a w)).mapAffine
          (similarityAffine (shiftPt C a) 1 isoPortR) := directedEdgeCurve_of_left C G hL
    rw [hdir, CubicBezier.deriv_eval_reverse, sub_zero, CubicBezier.deriv_mapSimilarity,
      one_smul, isoPortR_apply, CubicBezier.deriv_eval_one]
    simp only [planarEdgeBezier_p2, planarEdgeBezier_p3]
    rw [← smul_neg, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    have hk := paramR_mem_Ioo C G hL
    have hs0 : 0 ≤ B 1 / B 0 := div_nonneg (by linarith) (by linarith)
    have hs1 : B 1 / B 0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨arg_mem_freeL ?_ ?_, ?_⟩
    · simp only [PiLp.neg_apply, PiLp.sub_apply, planarEdgeP_one]
      nlinarith [hk.1, hk.2, hs0, hs1]
    · simp only [PiLp.neg_apply, PiLp.sub_apply, planarEdgeP_zero, planarEdgeP_one]
      nlinarith [hk.1, hk.2, hs0, hs1]
    · rcases hL with ⟨_, h2⟩ | ⟨h3, _⟩ <;> omega
  · -- Free R
    obtain ⟨hy, hu, hv⟩ := shiftInv_right_geom C hR
    set B := isoPortL (shiftPt C w - shiftPt C a)
    have hB0 : B 0 = (C.finalShift.x a : ℝ) - (C.finalShift.x w : ℝ) := by
      simp only [B, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
    have hB1 : B 1 = (C.finalShift.y w : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortL_one, PiLp.sub_apply, shiftPt_one]
    have hy' : (C.finalShift.y a : ℝ) + 2 ≤ (C.finalShift.y w : ℝ) := by exact_mod_cast hy
    have hv' : (vInt C.finalShift w : ℝ) + 4 ≤ (vInt C.finalShift a : ℝ) := by exact_mod_cast hv
    rw [vInt_cast, vInt_cast] at hv'
    have hB1_ge : 2 ≤ B 1 := by rw [hB1]; linarith
    have hBu_ge : B 1 + 4 ≤ B 0 := by rw [hB0, hB1]; linarith
    have hdir : directedEdgeCurve C G a w =
        (planarEdgeBezier B (paramL C G a w)).mapAffine
          (similarityAffine (shiftPt C a) 1 isoPortL) := directedEdgeCurve_of_right C G hR
    rw [hdir, CubicBezier.deriv_eval_reverse, sub_zero, CubicBezier.deriv_mapSimilarity,
      one_smul, CubicBezier.deriv_eval_one]
    simp only [planarEdgeBezier_p2, planarEdgeBezier_p3]
    rw [isoPortL.map_smul, ← smul_neg, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    have hk := paramL_mem_Ioo C G hR
    have hs0 : 0 ≤ B 1 / B 0 := div_nonneg (by linarith) (by linarith)
    have hs1 : B 1 / B 0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ⟨arg_mem_freeR ?_ ?_, ?_⟩
    · simp only [PiLp.neg_apply, isoPortL_one, PiLp.sub_apply, planarEdgeP_one]
      nlinarith [hk.1, hk.2, hs0, hs1]
    · simp only [PiLp.neg_apply, isoPortL_zero, isoPortL_one, neg_neg, PiLp.sub_apply,
        planarEdgeP_zero, planarEdgeP_one]
      nlinarith [hk.1, hk.2, hs0, hs1]
    · rcases hR with ⟨_, h2⟩ | ⟨h3, _⟩ <;> omega
  · -- Port M-R
    obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    set B := isoPortMR.symm (shiftPt C a - shiftPt C w)
    have hB0 : B 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x a : ℝ) - (C.finalShift.x w : ℝ) := by
      simp only [B, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
    have hu' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by exact_mod_cast hv
    have hx' : (C.finalShift.x w : ℝ) ≤ (C.finalShift.x a : ℝ) := by exact_mod_cast hx
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hdir : directedEdgeCurve C G a w =
        ((planarEdgeBezier B (paramMR C G w a)).mapAffine
          (similarityAffine (shiftPt C w) 1 isoPortMR)).reverse :=
      directedEdgeCurve_of_inner_right C G hI hx
    rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul,
      CubicBezier.deriv_eval_zero]
    simp only [planarEdgeBezier_p0, planarEdgeBezier_p1]
    rw [mkPt_zero_zero, sub_zero, isoPortMR.map_smul, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    obtain ⟨hb1, hb2⟩ := hslot_bd (S := portMRSet C w)
      (lt := fun x y ↦ uInt C.finalShift y < uInt C.finalShift x)
      (fun _ ↦ lt_irrefl _) (by exact (mem_portMRSet_iff _ _ _).mpr ⟨hI, hx⟩) hreal
    have hbd := arg_planarEdgeP_bounds (B := B) (k := paramMR C G w a)
      (by rw [hB1]; linarith) (by rw [hB0]; linarith) (by rw [hB0, hB1]; linarith)
      (paramMR_mem_Ioo C G hI hx) (by simpa [paramMR_eq_slotParam, hdeg_w] using hb1)
      (by simpa [paramMR_eq_slotParam, hdeg_w] using hb2)
    have hk := paramMR_mem_Ioo C G hI hx
    have hPy : 0 < planarEdgeP B (paramMR C G w a) 1 := by
      rw [planarEdgeP_one]
      have := div_nonneg (by rw [hB1]; linarith : 0 ≤ B 1) (by rw [hB0]; linarith : 0 ≤ B 0)
      nlinarith [hk.1, hk.2]
    have hPyx : planarEdgeP B (paramMR C G w a) 1 < planarEdgeP B (paramMR C G w a) 0 := by
      rw [planarEdgeP_zero, planarEdgeP_one]; linarith [hk.1]
    rw [arg_isoPortMR hPy hPyx]
    exact ⟨by linarith [hbd.1, hδ_eq], by linarith [hbd.2, hδ_eq]⟩
  · -- Port M-L
    obtain ⟨hu, hv⟩ := shiftInv_inner_geom C hI
    set B := isoPortML (shiftPt C a - shiftPt C w)
    have hB0 : B 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a : ℝ) := by
      simp only [B, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
    have hB1 : B 1 = (C.finalShift.x w : ℝ) - (C.finalShift.x a : ℝ) := by
      simp only [B, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
    have hu' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a : ℝ) := by exact_mod_cast hu
    have hv' : (vInt C.finalShift a : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by exact_mod_cast hv
    have hx' : (C.finalShift.x a : ℝ) < (C.finalShift.x w : ℝ) := by
      exact_mod_cast (not_le.mp hx)
    rw [uInt_cast, uInt_cast] at hu'; rw [vInt_cast, vInt_cast] at hv'
    have hdir : directedEdgeCurve C G a w =
        ((planarEdgeBezier B (paramML C G w a)).mapAffine
          (similarityAffine (shiftPt C w) 1 isoPortML)).reverse :=
      directedEdgeCurve_of_inner_left C G hI (not_le.mp hx)
    rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul,
      CubicBezier.deriv_eval_zero]
    simp only [planarEdgeBezier_p0, planarEdgeBezier_p1]
    rw [mkPt_zero_zero, sub_zero, isoPortML.map_smul, arg_smul_pos (by norm_num : (0 : ℝ) < 3)]
    obtain ⟨hb1, hb2⟩ := hslot_bd (S := portMLSet C w)
      (lt := fun x y ↦ uInt C.finalShift x < uInt C.finalShift y)
      (fun _ ↦ lt_irrefl _) (by exact (mem_portMLSet_iff _ _ _).mpr ⟨hI, not_le.mp hx⟩) hreal
    have hbd := arg_planarEdgeP_bounds (B := B) (k := paramML C G w a)
      (by rw [hB1]; linarith) (by rw [hB0]; linarith) (by rw [hB0, hB1]; linarith)
      (paramML_mem_Ioo C G hI (not_le.mp hx)) (by simpa [paramML_eq_slotParam, hdeg_w] using hb1)
      (by simpa [paramML_eq_slotParam, hdeg_w] using hb2)
    have hk := paramML_mem_Ioo C G hI (not_le.mp hx)
    have hPy : 0 < planarEdgeP B (paramML C G w a) 1 := by
      rw [planarEdgeP_one]
      have := div_nonneg (by rw [hB1]; linarith : 0 ≤ B 1) (by rw [hB0]; linarith : 0 ≤ B 0)
      nlinarith [hk.1, hk.2]
    have hPyx : planarEdgeP B (paramML C G w a) 1 < planarEdgeP B (paramML C G w a) 0 := by
      rw [planarEdgeP_zero, planarEdgeP_one]; linarith [hk.1]
    rw [arg_isoPortML hPy hPyx]
    exact ⟨by linarith [hbd.2, hδ_eq], by linarith [hbd.1, hδ_eq]⟩
  · -- Base Left (a = 0, w = 1)
    have hB : IsBaseEdge a w := by
      rcases edge_classify C hlt' hT.symm with hB | h1 | h2 | h3
      · exact hB
      · exact absurd h1 hL
      · exact absurd h2 hR
      · exact absurd h3 hI
    have ha0 : a = ⟨0, by omega⟩ := Fin.ext hB.1
    have hw1 : w = ⟨1, by omega⟩ := Fin.ext hB.2
    have hdir : directedEdgeCurve C G a w = CubicBezier.line (shiftPt C a) (shiftPt C w) := by
      exact directedEdgeCurve_of_not_edge C G hL hR hI
    rw [hdir, CubicBezier.deriv_eval_reverse, sub_zero, CubicBezier.deriv_eval_one]
    have hdL : -((3 : ℝ) • ((CubicBezier.line (shiftPt C a) (shiftPt C w)).p3 -
        (CubicBezier.line (shiftPt C a) (shiftPt C w)).p2)) =
        (C.finalShift.x w : ℝ) • mkPt (-1) 0 := by
      apply mkPt_ext
      · simp only [CubicBezier.line_p2, CubicBezier.line_p3, PiLp.neg_apply, PiLp.sub_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPt_zero, mkPt_zero, ha0,
          C.shiftInv_final.v0_pos.1, Nat.cast_zero]; ring
      · simp only [CubicBezier.line_p2, CubicBezier.line_p3, PiLp.neg_apply, PiLp.sub_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, shiftPt_one, mkPt_one, ha0, hw1,
          C.shiftInv_final.v0_pos.2, C.shiftInv_final.v1_pos.2, Nat.cast_zero]; ring
    rw [hdL]
    have hxw_pos : (0 : ℝ) < (C.finalShift.x w : ℝ) := by
      rw [hw1, C.shiftInv_final.v1_pos.1]; positivity
    rw [arg_smul_pos hxw_pos]
    exact ⟨by
      rw [show planarToComplex (mkPt (-1) 0) = -1 by apply Complex.ext <;> simp,
        Complex.arg_neg_one], hB.2⟩

/-- Exact `Complex.arg` sector containment for every incident edge of `planarBezierDrawing C G`. -/
private lemma planarBezierDrawing_sector_arg {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u : V} (h : G.Adj v u) :
    edgeSectorArgProp C hGT h := by
  by_cases hlt : (C.equiv.symm v).1 < (C.equiv.symm u).1
  · exact planarBezierDrawing_sector_arg_lt C hGT h hlt
  · exact planarBezierDrawing_sector_arg_gt C hGT h hlt

/-- Predicate characterizing the allowed `Complex.arg` interval for each of the 9 sectors. -/
private def sectorBound (s : EdgeSector) (w : ℕ) (δ θ : ℝ) : Prop :=
  match s with
  | .baseRight => θ = 0 ∧ w = 0
  | .portR     => θ ∈ Icc δ (π / 4 - δ)
  | .freeM     => θ ∈ Ioo (π / 4) (3 * π / 4)
  | .portL     => θ ∈ Icc (3 * π / 4 + δ) (π - δ)
  | .baseLeft  => θ = π ∧ w = 1
  | .freeL     => θ ∈ Ioo (-π) (-(3 * π / 4)) ∧ 2 ≤ w
  | .portML    => θ ∈ Icc (-(3 * π / 4) + δ) (-(π / 2) - δ)
  | .portMR    => θ ∈ Icc (-(π / 2) + δ) (-(π / 4) - δ)
  | .freeR     => θ ∈ Ioo (-(π / 4)) 0 ∧ 2 ≤ w

/-- Pure real-arithmetic angular separation between two edges in distinct sectors. -/
private lemma angle_ge_of_diff_sector {s₁ s₂ : EdgeSector} {w : ℕ} {δ θ₁ θ₂ : ℝ}
    (hne : s₁ ≠ s₂) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 5)
    (h1 : sectorBound s₁ w δ θ₁) (h2 : sectorBound s₂ w δ θ₂) :
    δ ≤ min |θ₁ - θ₂| (2 * π - |θ₁ - θ₂|) := by
  have hpi : 3 < π := Real.pi_gt_three
  cases s₁ <;> cases s₂ <;> simp only [sectorBound, mem_Icc, mem_Ioo] at h1 h2 <;>
    rcases h1 with ⟨h1a, h1b⟩ <;> (try rcases h1a with ⟨h1a1, h1a2⟩) <;>
    rcases h2 with ⟨h2a, h2b⟩ <;> (try rcases h2a with ⟨h2a1, h2a2⟩) <;>
    first
    | exact absurd rfl hne
    | omega
    | refine le_min (le_abs.mpr (by first | (left; linarith) | (right; linarith)))
        (le_sub_comm.mp (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- Common helper: angular separation of two `planarEdgeBezier` initial tangents under a linear
isometry when their slopes and slot parameters are ordered with gap `1 / (d + 1)`. -/
private lemma angle_port_pair (d : ℕ) (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (B₁ B₂ : EuclideanSpace ℝ (Fin 2)) (k₁ k₂ : ℝ)
    (hb12 : 0 ≤ B₁ 1) (hb10 : 0 < B₁ 0) (hb1l : B₁ 1 ≤ B₁ 0)
    (hb22 : 0 ≤ B₂ 1) (hb20 : 0 < B₂ 0) (hb2l : B₂ 1 ≤ B₂ 0)
    (hk₁ : k₁ ∈ Ioo (0 : ℝ) 1) (hk₂ : k₂ ∈ Ioo (0 : ℝ) 1)
    (hord : (B₁ 1 / B₁ 0 ≤ B₂ 1 / B₂ 0 ∧ k₂ + 1 / ((d + 1 : ℕ) : ℝ) ≤ k₁) ∨
      (B₂ 1 / B₂ 0 ≤ B₁ 1 / B₁ 0 ∧ k₁ + 1 / ((d + 1 : ℕ) : ℝ) ≤ k₂)) :
    (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤
      InnerProductGeometry.angle (L (deriv (planarEdgeBezier B₁ k₁).eval 0))
        (L (deriv (planarEdgeBezier B₂ k₂).eval 0)) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hδ' : (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ) = (2 / 5 : ℝ) * (1 / ((d + 1 : ℕ) : ℝ)) := by ring
  rw [show InnerProductGeometry.angle (L (deriv (planarEdgeBezier B₁ k₁).eval 0))
      (L (deriv (planarEdgeBezier B₂ k₂).eval 0)) =
      InnerProductGeometry.angle (deriv (planarEdgeBezier B₁ k₁).eval 0)
        (deriv (planarEdgeBezier B₂ k₂).eval 0) by
    simp only [InnerProductGeometry.angle, L.inner_map_map, L.norm_map]]
  rcases hord with ⟨hs, hk⟩ | ⟨hs, hk⟩
  · have h := planarEdgeBezier_angle_ge hb12 hb10 hb1l hb22 hb20 hb2l hs
      (Ioo_subset_Icc_self hk₁) (Ioo_subset_Icc_self hk₂) (by linarith [div_pos one_pos hd1_pos])
    exact (show (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ (2 / 5 : ℝ) * (k₁ - k₂) by linarith).trans h
  · rw [InnerProductGeometry.angle_comm]
    have h := planarEdgeBezier_angle_ge hb22 hb20 hb2l hb12 hb10 hb1l hs
      (Ioo_subset_Icc_self hk₂) (Ioo_subset_Icc_self hk₁) (by linarith [div_pos one_pos hd1_pos])
    exact (show (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ (2 / 5 : ℝ) * (k₂ - k₁) by linarith).trans h

/-- Same-sector angular separation for two `Port M-L` edges incident to `v`. -/
private lemma angularResolution_portML {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u₁ u₂ : V}
    (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (hu_ne : u₁ ≠ u₂)
    (hs1 : edgeSectorOf C v u₁ = .portML) (hs2 : edgeSectorOf C v u₂ = .portML) :
    (2 / 5 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ) ≤
      InnerProductGeometry.angle
        (deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0)
        (deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0) := by
  classical
  set w := C.equiv.symm v
  set a₁ := C.equiv.symm u₁
  set a₂ := C.equiv.symm u₂
  set d := G.degree v
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hu_ne (C.equiv.symm.injective h)
  have hCw : C.equiv w = v := C.equiv.apply_symm_apply v
  have hdeg_w : G.degree (C.equiv w) = d := by rw [hCw]
  have hw_eq : C.equiv.symm v = w := rfl
  have ha1_eq : C.equiv.symm u₁ = a₁ := rfl
  have ha2_eq : C.equiv.symm u₂ = a₂ := rfl
  have h1' := hs1; have h2' := hs2
  dsimp only [edgeSectorOf] at h1' h2'
  simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
  by_cases hlt1 : w.1 < a₁.1
  · simp only [hlt1, ↓reduceIte] at h1'; split_ifs at h1'
  · simp only [hlt1, ↓reduceIte] at h1'
    split_ifs at h1' with hL1 hR1 hI1 hx1
    by_cases hlt2 : w.1 < a₂.1
    · simp only [hlt2, ↓reduceIte] at h2'; split_ifs at h2'
    · simp only [hlt2, ↓reduceIte] at h2'
      split_ifs at h2' with hL2 hR2 hI2 hx2
      set B₁ := isoPortML (shiftPt C a₁ - shiftPt C w)
      set B₂ := isoPortML (shiftPt C a₂ - shiftPt C w)
      obtain ⟨hu1, hv1⟩ := shiftInv_inner_geom C hI1
      obtain ⟨hu2, hv2⟩ := shiftInv_inner_geom C hI2
      have hu1' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
        exact_mod_cast hu1
      have hv1' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv1
      have hu2' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
        exact_mod_cast hu2
      have hv2' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv2
      have hx1' : (C.finalShift.x a₁ : ℝ) < (C.finalShift.x w : ℝ) := by
        exact_mod_cast (not_le.mp hx1)
      have hx2' : (C.finalShift.x a₂ : ℝ) < (C.finalShift.x w : ℝ) := by
        exact_mod_cast (not_le.mp hx2)
      rw [uInt_cast, uInt_cast] at hu1' hu2'; rw [vInt_cast, vInt_cast] at hv1' hv2'
      have hB10 : B₁ 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a₁ : ℝ) := by
        simp only [B₁, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB11 : B₁ 1 = (C.finalShift.x w : ℝ) - (C.finalShift.x a₁ : ℝ) := by
        simp only [B₁, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
      have hB20 : B₂ 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a₂ : ℝ) := by
        simp only [B₂, isoPortML_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB21 : B₂ 1 = (C.finalShift.x w : ℝ) - (C.finalShift.x a₂ : ℝ) := by
        simp only [B₂, isoPortML_one, PiLp.sub_apply, shiftPt_zero]; ring
      have hd1 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0 =
          isoPortML (deriv (planarEdgeBezier B₁ (paramML C G w a₁)).eval 0) := by
        simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
        simp only [hw_eq, ha1_eq, hlt1, ↓reduceIte]
        have hdir : directedEdgeCurve C G a₁ w =
            ((planarEdgeBezier B₁ (paramML C G w a₁)).mapAffine
              (similarityAffine (shiftPt C w) 1 isoPortML)).reverse :=
          directedEdgeCurve_of_inner_left C G hI1 (not_le.mp hx1)
        rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul]
      have hd2 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0 =
          isoPortML (deriv (planarEdgeBezier B₂ (paramML C G w a₂)).eval 0) := by
        simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
        simp only [hw_eq, ha2_eq, hlt2, ↓reduceIte]
        have hdir : directedEdgeCurve C G a₂ w =
            ((planarEdgeBezier B₂ (paramML C G w a₂)).mapAffine
              (similarityAffine (shiftPt C w) 1 isoPortML)).reverse :=
          directedEdgeCurve_of_inner_left C G hI2 (not_le.mp hx2)
        rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul]
      rw [hd1, hd2]
      refine angle_port_pair d isoPortML B₁ B₂ (paramML C G w a₁) (paramML C G w a₂)
        (by rw [hB11]; linarith) (by rw [hB10]; linarith) (by rw [hB10, hB11]; linarith)
        (by rw [hB21]; linarith) (by rw [hB20]; linarith) (by rw [hB20, hB21]; linarith)
        (paramML_mem_Ioo C G hI1 (not_le.mp hx1)) (paramML_mem_Ioo C G hI2 (not_le.mp hx2)) ?_
      have ⟨hw3, r₁, hr1p, hr1q, hg1⟩ := hI1
      have ⟨_, r₂, hr2p, hr2q, hg2⟩ := hI2
      have hr_ne : r₁ ≠ r₂ := fun h ↦ ha_ne (Option.some.inj (hg1.symm.trans (h ▸ hg2)))
      rcases lt_or_gt_of_ne hr_ne with hr12 | hr21
      · right
        obtain ⟨hu12, hv12⟩ := step_contour_uv_lt C hw3 hr1p.le hr12 hr2q.le hg1 hg2
        have hgap := slotParam_real_gap (portMLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
          (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h1 h2) d (a := a₁) (b := a₂)
          (by exact (mem_portMLSet_iff _ _ _).mpr ⟨hI1, not_le.mp hx1⟩)
          (by simpa [w, a₁] using h₁) (by simpa [w, a₂] using h₂) (by omega)
        have hu12' : (uInt C.finalShift a₁ : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
          exact_mod_cast hu12
        have hv12' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift a₂ : ℝ) := by
          exact_mod_cast hv12
        rw [uInt_cast, uInt_cast] at hu12'; rw [vInt_cast, vInt_cast] at hv12'
        refine ⟨div_le_div_of_dx_le_dy (by rw [hB21]; linarith) (by rw [hB20]; linarith)
          (by rw [hB20, hB21]; linarith) (by rw [hB10]; linarith)
          (by rw [hB11, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith),
          by simp only [paramML_eq_slotParam, hdeg_w]; linarith [hgap]⟩
      · left
        obtain ⟨hu21, hv21⟩ := step_contour_uv_lt C hw3 hr2p.le hr21 hr1q.le hg2 hg1
        have hgap := slotParam_real_gap (portMLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
          (fun x y ↦ uInt C.finalShift x < uInt C.finalShift y) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h1 h2) d (a := a₂) (b := a₁)
          (by exact (mem_portMLSet_iff _ _ _).mpr ⟨hI2, not_le.mp hx2⟩)
          (by simpa [w, a₂] using h₂) (by simpa [w, a₁] using h₁) (by omega)
        have hu21' : (uInt C.finalShift a₂ : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
          exact_mod_cast hu21
        have hv21' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift a₁ : ℝ) := by
          exact_mod_cast hv21
        rw [uInt_cast, uInt_cast] at hu21'; rw [vInt_cast, vInt_cast] at hv21'
        refine ⟨div_le_div_of_dx_le_dy (by rw [hB11]; linarith) (by rw [hB10]; linarith)
          (by rw [hB10, hB11]; linarith) (by rw [hB20]; linarith)
          (by rw [hB11, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith),
          by simp only [paramML_eq_slotParam, hdeg_w]; linarith [hgap]⟩

/-- Same-sector angular separation for two `Port M-R` edges incident to `v`. -/
private lemma angularResolution_portMR {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) {v u₁ u₂ : V}
    (h₁ : G.Adj v u₁) (h₂ : G.Adj v u₂) (hu_ne : u₁ ≠ u₂)
    (hs1 : edgeSectorOf C v u₁ = .portMR) (hs2 : edgeSectorOf C v u₂ = .portMR) :
    (2 / 5 : ℝ) / ((G.degree v + 1 : ℕ) : ℝ) ≤
      InnerProductGeometry.angle
        (deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0)
        (deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0) := by
  classical
  set w := C.equiv.symm v
  set a₁ := C.equiv.symm u₁
  set a₂ := C.equiv.symm u₂
  set d := G.degree v
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hu_ne (C.equiv.symm.injective h)
  have hCw : C.equiv w = v := C.equiv.apply_symm_apply v
  have hdeg_w : G.degree (C.equiv w) = d := by rw [hCw]
  have hw_eq : C.equiv.symm v = w := rfl
  have ha1_eq : C.equiv.symm u₁ = a₁ := rfl
  have ha2_eq : C.equiv.symm u₂ = a₂ := rfl
  have h1' := hs1; have h2' := hs2
  dsimp only [edgeSectorOf] at h1' h2'
  simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
  by_cases hlt1 : w.1 < a₁.1
  · simp only [hlt1, ↓reduceIte] at h1'; split_ifs at h1'
  · simp only [hlt1, ↓reduceIte] at h1'
    split_ifs at h1' with hL1 hR1 hI1 hx1
    by_cases hlt2 : w.1 < a₂.1
    · simp only [hlt2, ↓reduceIte] at h2'; split_ifs at h2'
    · simp only [hlt2, ↓reduceIte] at h2'
      split_ifs at h2' with hL2 hR2 hI2 hx2
      set B₁ := isoPortMR.symm (shiftPt C a₁ - shiftPt C w)
      set B₂ := isoPortMR.symm (shiftPt C a₂ - shiftPt C w)
      obtain ⟨hu1, hv1⟩ := shiftInv_inner_geom C hI1
      obtain ⟨hu2, hv2⟩ := shiftInv_inner_geom C hI2
      have hu1' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
        exact_mod_cast hu1
      have hv1' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv1
      have hu2' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
        exact_mod_cast hu2
      have hv2' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
        exact_mod_cast hv2
      have hx1' : (C.finalShift.x w : ℝ) ≤ (C.finalShift.x a₁ : ℝ) := by exact_mod_cast hx1
      have hx2' : (C.finalShift.x w : ℝ) ≤ (C.finalShift.x a₂ : ℝ) := by exact_mod_cast hx2
      rw [uInt_cast, uInt_cast] at hu1' hu2'; rw [vInt_cast, vInt_cast] at hv1' hv2'
      have hB10 : B₁ 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a₁ : ℝ) := by
        simp only [B₁, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB11 : B₁ 1 = (C.finalShift.x a₁ : ℝ) - (C.finalShift.x w : ℝ) := by
        simp only [B₁, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
      have hB20 : B₂ 0 = (C.finalShift.y w : ℝ) - (C.finalShift.y a₂ : ℝ) := by
        simp only [B₂, isoPortMR_symm_zero, PiLp.sub_apply, shiftPt_one]; ring
      have hB21 : B₂ 1 = (C.finalShift.x a₂ : ℝ) - (C.finalShift.x w : ℝ) := by
        simp only [B₂, isoPortMR_symm_one, PiLp.sub_apply, shiftPt_zero]
      have hd1 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0 =
          isoPortMR (deriv (planarEdgeBezier B₁ (paramMR C G w a₁)).eval 0) := by
        simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
        simp only [hw_eq, ha1_eq, hlt1, ↓reduceIte]
        have hdir : directedEdgeCurve C G a₁ w =
            ((planarEdgeBezier B₁ (paramMR C G w a₁)).mapAffine
              (similarityAffine (shiftPt C w) 1 isoPortMR)).reverse :=
          directedEdgeCurve_of_inner_right C G hI1 hx1
        rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul]
      have hd2 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0 =
          isoPortMR (deriv (planarEdgeBezier B₂ (paramMR C G w a₂)).eval 0) := by
        simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
        simp only [hw_eq, ha2_eq, hlt2, ↓reduceIte]
        have hdir : directedEdgeCurve C G a₂ w =
            ((planarEdgeBezier B₂ (paramMR C G w a₂)).mapAffine
              (similarityAffine (shiftPt C w) 1 isoPortMR)).reverse :=
          directedEdgeCurve_of_inner_right C G hI2 hx2
        rw [hdir, CubicBezier.reverse_reverse, CubicBezier.deriv_mapSimilarity, one_smul]
      rw [hd1, hd2]
      refine angle_port_pair d isoPortMR B₁ B₂ (paramMR C G w a₁) (paramMR C G w a₂)
        (by rw [hB11]; linarith) (by rw [hB10]; linarith) (by rw [hB10, hB11]; linarith)
        (by rw [hB21]; linarith) (by rw [hB20]; linarith) (by rw [hB20, hB21]; linarith)
        (paramMR_mem_Ioo C G hI1 hx1) (paramMR_mem_Ioo C G hI2 hx2) ?_
      have ⟨hw3, r₁, hr1p, hr1q, hg1⟩ := hI1
      have ⟨_, r₂, hr2p, hr2q, hg2⟩ := hI2
      have hr_ne : r₁ ≠ r₂ := fun h ↦ ha_ne (Option.some.inj (hg1.symm.trans (h ▸ hg2)))
      rcases lt_or_gt_of_ne hr_ne with hr12 | hr21
      · left
        obtain ⟨hu12, hv12⟩ := step_contour_uv_lt C hw3 hr1p.le hr12 hr2q.le hg1 hg2
        have hgap := slotParam_real_gap (portMRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
          (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d (a := a₂) (b := a₁)
          (by exact (mem_portMRSet_iff _ _ _).mpr ⟨hI2, hx2⟩)
          (by simpa [w, a₂] using h₂) (by simpa [w, a₁] using h₁) (by omega)
        have hu12' : (uInt C.finalShift a₁ : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
          exact_mod_cast hu12
        have hv12' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift a₂ : ℝ) := by
          exact_mod_cast hv12
        rw [uInt_cast, uInt_cast] at hu12'; rw [vInt_cast, vInt_cast] at hv12'
        refine ⟨div_le_div_of_dx_le_dy (by rw [hB11]; linarith) (by rw [hB10]; linarith)
          (by rw [hB10, hB11]; linarith) (by rw [hB20]; linarith)
          (by rw [hB11, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith),
          by simp only [paramMR_eq_slotParam, hdeg_w]; linarith [hgap]⟩
      · right
        obtain ⟨hu21, hv21⟩ := step_contour_uv_lt C hw3 hr2p.le hr21 hr1q.le hg2 hg1
        have hgap := slotParam_real_gap (portMRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
          (fun x y ↦ uInt C.finalShift y < uInt C.finalShift x) (fun _ ↦ lt_irrefl _)
          (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d (a := a₁) (b := a₂)
          (by exact (mem_portMRSet_iff _ _ _).mpr ⟨hI1, hx1⟩)
          (by simpa [w, a₁] using h₁) (by simpa [w, a₂] using h₂) (by omega)
        have hu21' : (uInt C.finalShift a₂ : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
          exact_mod_cast hu21
        have hv21' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift a₁ : ℝ) := by
          exact_mod_cast hv21
        rw [uInt_cast, uInt_cast] at hu21'; rw [vInt_cast, vInt_cast] at hv21'
        refine ⟨div_le_div_of_dx_le_dy (by rw [hB21]; linarith) (by rw [hB20]; linarith)
          (by rw [hB20, hB21]; linarith) (by rw [hB10]; linarith)
          (by rw [hB11, hB21]; linarith) (by rw [hB10, hB11, hB20, hB21]; linarith),
          by simp only [paramMR_eq_slotParam, hdeg_w]; linarith [hgap]⟩

/-- Angular resolution theorem for `(planarBezierDrawing C G).mono hGT`: at every vertex `v`,
the angle between any two distinct incident edges of `G` is at least `(1 / 5) / G.degree v`. -/
theorem planarBezierDrawing_angularResolution {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CanonicalOrdering T) (hGT : G ≤ T) :
    ((planarBezierDrawing C G).mono hGT).HasAngularResolution (1 / 5) := by
  classical
  refine ⟨by norm_num, fun v u₁ u₂ h₁ h₂ hu_ne ↦ ?_⟩
  set w := C.equiv.symm v
  set a₁ := C.equiv.symm u₁
  set a₂ := C.equiv.symm u₂
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hu_ne (C.equiv.symm.injective h)
  have hd_pos : 1 ≤ G.degree v := by
    rw [SimpleGraph.degree]
    exact Finset.card_pos.mpr ⟨u₁, by simp [h₁]⟩
  set d := G.degree v
  have hCw : C.equiv w = v := C.equiv.apply_symm_apply v
  have hdeg_w : G.degree (C.equiv w) = d := by rw [hCw]
  set δ : ℝ := (2 / 5 : ℝ) / ((d + 1 : ℕ) : ℝ)
  have hd_cast_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := div_pos (by norm_num) hd1_pos
  have hδ_le_fifth : δ ≤ 1 / 5 := by
    dsimp only [δ]; rw [div_le_iff₀ hd1_pos]
    have : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ d + 1 by omega)
    linarith
  have hδ_ge_goal : (1 / 5 : ℝ) / (d : ℝ) ≤ δ := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hd_cast_pos hd1_pos]
    have : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      linarith
    push_cast; linarith
  have htang_ne : ∀ {u : V} (h : G.Adj v u),
      deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h).eval 0 ≠ 0 := fun h ↦
    (planarBezierDrawing_isRegular C G).mono hGT h 0 (left_mem_Icc.mpr zero_le_one)
  -- Now compare edgeSectorOf C v u₁ and edgeSectorOf C v u₂!
  refine hδ_ge_goal.trans ?_
  by_cases hsame : edgeSectorOf C v u₁ = edgeSectorOf C v u₂
  · -- Same sector! Either impossible (base/free have ≤ 1 edge) or same port sector!
    have hport_pair := angle_port_pair d
    have hw_eq : C.equiv.symm v = w := rfl
    have ha1_eq : C.equiv.symm u₁ = a₁ := rfl
    have ha2_eq : C.equiv.symm u₂ = a₂ := rfl
    -- Check all 9 cases of edgeSectorOf C v u₁ = edgeSectorOf C v u₂
    cases hsec : edgeSectorOf C v u₁
    · -- baseRight: both a₁ = 1 and a₂ = 1, impossible!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1 hR1 hI1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2 hR2 hI2
          have hB1 : IsBaseEdge w a₁ := by
            rcases edge_classify C hlt1 (by simpa [w, a₁] using hGT h₁) with h | h | h | h
            · exact h
            · exact absurd h hL1
            · exact absurd h hR1
            · exact absurd h hI1
          have hB2 : IsBaseEdge w a₂ := by
            rcases edge_classify C hlt2 (by simpa [w, a₂] using hGT h₂) with h | h | h | h
            · exact h
            · exact absurd h hL2
            · exact absurd h hR2
            · exact absurd h hI2
          exact absurd (Fin.ext (hB1.2.trans hB2.2.symm)) ha_ne
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
    · -- portR: compare two Port R edges at w!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2
          set B₁ := shiftPt C a₁ - shiftPt C w
          set B₂ := shiftPt C a₂ - shiftPt C w
          obtain ⟨hy1, hu1, _⟩ := shiftInv_left_geom C hL1
          obtain ⟨hy2, hu2, _⟩ := shiftInv_left_geom C hL2
          have hy1' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₁ : ℝ) := by exact_mod_cast hy1
          have hu1' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₁ : ℝ) := by
            exact_mod_cast hu1
          have hy2' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy2
          have hu2' : (uInt C.finalShift w : ℝ) + 4 ≤ (uInt C.finalShift a₂ : ℝ) := by
            exact_mod_cast hu2
          rw [uInt_cast, uInt_cast] at hu1' hu2'
          have hd1 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0 =
              isoPortR (deriv (planarEdgeBezier B₁ (paramR C G w a₁)).eval 0) := by
            simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
            simp only [hw_eq, ha1_eq, hlt1, ↓reduceIte]
            have hdir : directedEdgeCurve C G w a₁ =
                (planarEdgeBezier B₁ (paramR C G w a₁)).mapAffine
                  (similarityAffine (shiftPt C w) 1 isoPortR) := by
              exact directedEdgeCurve_of_left C G hL1
            rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul]
          have hd2 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0 =
              isoPortR (deriv (planarEdgeBezier B₂ (paramR C G w a₂)).eval 0) := by
            simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
            simp only [hw_eq, ha2_eq, hlt2, ↓reduceIte]
            have hdir : directedEdgeCurve C G w a₂ =
                (planarEdgeBezier B₂ (paramR C G w a₂)).mapAffine
                  (similarityAffine (shiftPt C w) 1 isoPortR) := by
              exact directedEdgeCurve_of_left C G hL2
            rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul]
          rw [hd1, hd2]
          refine hport_pair isoPortR B₁ B₂ (paramR C G w a₁) (paramR C G w a₂)
            (by simp only [B₁, PiLp.sub_apply, shiftPt_one]; linarith)
            (by simp only [B₁, PiLp.sub_apply, shiftPt_zero]; linarith)
            (by simp only [B₁, PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
            (by simp only [B₂, PiLp.sub_apply, shiftPt_one]; linarith)
            (by simp only [B₂, PiLp.sub_apply, shiftPt_zero]; linarith)
            (by simp only [B₂, PiLp.sub_apply, shiftPt_zero, shiftPt_one]; linarith)
            (paramR_mem_Ioo C G hL1) (paramR_mem_Ioo C G hL2) ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha_ne) with hlt_a | hgt_a
          · left
            have hgap := slotParam_real_gap (portRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
              (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d
              (by exact (mem_portRSet_iff _ _ _).mpr hL2)
              (by simpa [w, a₂] using h₂) (by simpa [w, a₁] using h₁)
              hlt_a
            refine ⟨?_, by
              simp only [paramR_eq_slotParam, hdeg_w]; linarith [hgap]⟩
            simpa [B₁, B₂, shiftPt_zero, shiftPt_one] using
              leftEdge_slope_mono C (a₂.1 - a₁.1) a₁ a₂ rfl hlt_a hL1 hL2
          · right
            have hgap := slotParam_real_gap (portRSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
              (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d
              (by exact (mem_portRSet_iff _ _ _).mpr hL1)
              (by simpa [w, a₁] using h₁) (by simpa [w, a₂] using h₂)
              hgt_a
            refine ⟨?_, by
              simp only [paramR_eq_slotParam, hdeg_w]; linarith [hgap]⟩
            simpa [B₁, B₂, shiftPt_zero, shiftPt_one] using
              leftEdge_slope_mono C (a₁.1 - a₂.1) a₂ a₁ rfl hgt_a hL2 hL1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
    · -- freeM: unique by isInnerEdge_unique_top!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1 hR1 hI1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2 hR2 hI2
          exact absurd (isInnerEdge_unique_top C hI1 hI2) ha_ne
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
    · -- portL: compare two Port L edges at w!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1 hR1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2 hR2
          set B₁ := isoPortL (shiftPt C a₁ - shiftPt C w)
          set B₂ := isoPortL (shiftPt C a₂ - shiftPt C w)
          obtain ⟨hy1, _, hv1⟩ := shiftInv_right_geom C hR1
          obtain ⟨hy2, _, hv2⟩ := shiftInv_right_geom C hR2
          have hy1' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₁ : ℝ) := by exact_mod_cast hy1
          have hv1' : (vInt C.finalShift a₁ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
            exact_mod_cast hv1
          have hy2' : (C.finalShift.y w : ℝ) + 2 ≤ (C.finalShift.y a₂ : ℝ) := by exact_mod_cast hy2
          have hv2' : (vInt C.finalShift a₂ : ℝ) + 4 ≤ (vInt C.finalShift w : ℝ) := by
            exact_mod_cast hv2
          rw [vInt_cast, vInt_cast] at hv1' hv2'
          have hB10 : B₁ 0 = (C.finalShift.x w : ℝ) - (C.finalShift.x a₁ : ℝ) := by
            simp only [B₁, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
          have hB11 : B₁ 1 = (C.finalShift.y a₁ : ℝ) - (C.finalShift.y w : ℝ) := by
            simp only [B₁, isoPortL_one, PiLp.sub_apply, shiftPt_one]
          have hB20 : B₂ 0 = (C.finalShift.x w : ℝ) - (C.finalShift.x a₂ : ℝ) := by
            simp only [B₂, isoPortL_zero, PiLp.sub_apply, shiftPt_zero]; ring
          have hB21 : B₂ 1 = (C.finalShift.y a₂ : ℝ) - (C.finalShift.y w : ℝ) := by
            simp only [B₂, isoPortL_one, PiLp.sub_apply, shiftPt_one]
          have hd1 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₁).eval 0 =
              isoPortL (deriv (planarEdgeBezier B₁ (paramL C G w a₁)).eval 0) := by
            simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
            simp only [hw_eq, ha1_eq, hlt1, ↓reduceIte]
            have hdir : directedEdgeCurve C G w a₁ =
                (planarEdgeBezier B₁ (paramL C G w a₁)).mapAffine
                  (similarityAffine (shiftPt C w) 1 isoPortL) := by
              exact directedEdgeCurve_of_right C G hR1
            rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul]
          have hd2 : deriv (((planarBezierDrawing C G).mono hGT).edgeCurve h₂).eval 0 =
              isoPortL (deriv (planarEdgeBezier B₂ (paramL C G w a₂)).eval 0) := by
            simp only [CubicBezierDrawing.mono_edgeCurve, planarBezierDrawing_edgeCurve]
            simp only [hw_eq, ha2_eq, hlt2, ↓reduceIte]
            have hdir : directedEdgeCurve C G w a₂ =
                (planarEdgeBezier B₂ (paramL C G w a₂)).mapAffine
                  (similarityAffine (shiftPt C w) 1 isoPortL) := by
              exact directedEdgeCurve_of_right C G hR2
            rw [hdir, CubicBezier.deriv_mapSimilarity, one_smul]
          rw [hd1, hd2]
          refine hport_pair isoPortL B₁ B₂ (paramL C G w a₁) (paramL C G w a₂)
            (by rw [hB11]; linarith) (by rw [hB10]; linarith) (by rw [hB10, hB11]; linarith)
            (by rw [hB21]; linarith) (by rw [hB20]; linarith) (by rw [hB20, hB21]; linarith)
            (paramL_mem_Ioo C G hR1) (paramL_mem_Ioo C G hR2) ?_
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha_ne) with hlt_a | hgt_a
          · left
            have hgap := slotParam_real_gap (portLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
              (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d
              (by exact (mem_portLSet_iff _ _ _).mpr hR2)
              (by simpa [w, a₂] using h₂) (by simpa [w, a₁] using h₁)
              hlt_a
            refine ⟨?_, by simp only [paramL_eq_slotParam, hdeg_w]; linarith [hgap]⟩
            rw [hB10, hB11, hB20, hB21]
            exact rightEdge_slope_mono C (a₂.1 - a₁.1) a₁ a₂ rfl hlt_a hR1 hR2
          · right
            have hgap := slotParam_real_gap (portLSet C w) (fun x ↦ G.Adj (C.equiv w) (C.equiv x))
              (fun x y ↦ y.1 < x.1) (fun _ ↦ lt_irrefl _) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1) d
              (by exact (mem_portLSet_iff _ _ _).mpr hR1)
              (by simpa [w, a₁] using h₁) (by simpa [w, a₂] using h₂)
              hgt_a
            refine ⟨?_, by simp only [paramL_eq_slotParam, hdeg_w]; linarith [hgap]⟩
            rw [hB10, hB11, hB20, hB21]
            exact rightEdge_slope_mono C (a₁.1 - a₂.1) a₂ a₁ rfl hgt_a hR2 hR1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
    · -- baseLeft: both a₁ = 0 and a₂ = 0!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1 hR1 hI1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2 hR2 hI2
          have hlt1' : a₁.1 < w.1 := lt_of_le_of_ne (not_lt.mp hlt1)
            (fun h ↦ h₁.ne (C.equiv.symm.injective (Fin.ext h.symm)))
          have hlt2' : a₂.1 < w.1 := lt_of_le_of_ne (not_lt.mp hlt2)
            (fun h ↦ h₂.ne (C.equiv.symm.injective (Fin.ext h.symm)))
          have hB1 : IsBaseEdge a₁ w := by
            rcases edge_classify C hlt1' (by simpa [w, a₁] using (hGT h₁).symm) with h | h | h | h
            · exact h
            · exact absurd h hL1
            · exact absurd h hR1
            · exact absurd h hI1
          have hB2 : IsBaseEdge a₂ w := by
            rcases edge_classify C hlt2' (by simpa [w, a₂] using (hGT h₂).symm) with h | h | h | h
            · exact h
            · exact absurd h hL2
            · exact absurd h hR2
            · exact absurd h hI2
          exact absurd (Fin.ext (hB1.1.trans hB2.1.symm)) ha_ne
    · -- freeL: unique left neighbor of w!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2
          rcases hL1 with ⟨h1a, h1b⟩ | ⟨h1b, hget1⟩ <;> rcases hL2 with ⟨h2a, h2b⟩ | ⟨h2b, hget2⟩
          · exact absurd (Fin.ext (h1a.trans h2a.symm)) ha_ne
          · omega
          · omega
          · exact absurd (Option.some.inj (hget1.symm.trans hget2)) ha_ne
    · -- portML: compare two Port M-L inner edges at w!
      exact angularResolution_portML C hGT h₁ h₂ hu_ne hsec (hsame.symm.trans hsec)
    · -- portMR: compare two Port M-R inner edges at w!
      exact angularResolution_portMR C hGT h₁ h₂ hu_ne hsec (hsame.symm.trans hsec)
    · -- freeR: unique right neighbor of w!
      have h1' := hsec; have h2' := hsame.symm.trans hsec
      dsimp only [edgeSectorOf] at h1' h2'
      simp only [hw_eq, ha1_eq] at h1'; simp only [hw_eq, ha2_eq] at h2'
      by_cases hlt1 : w.1 < a₁.1
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1'
      · simp only [hlt1, ↓reduceIte] at h1'
        split_ifs at h1' with hL1 hR1
        by_cases hlt2 : w.1 < a₂.1
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2'
        · simp only [hlt2, ↓reduceIte] at h2'
          split_ifs at h2' with hL2 hR2
          rcases hR1 with ⟨h1a, h1b⟩ | ⟨h1b, hget1⟩ <;> rcases hR2 with ⟨h2a, h2b⟩ | ⟨h2b, hget2⟩
          · exact absurd (Fin.ext (h1a.trans h2a.symm)) ha_ne
          · omega
          · omega
          · exact absurd (Option.some.inj (hget1.symm.trans hget2)) ha_ne
  · -- Different sectors! Pure linear arithmetic on arg intervals in (-π, π]!
    rw [angle_eq_min_abs_arg (htang_ne h₁) (htang_ne h₂)]
    have h1 := planarBezierDrawing_sector_arg C hGT h₁
    have h2 := planarBezierDrawing_sector_arg C hGT h₂
    dsimp only [edgeSectorArgProp] at h1 h2
    exact angle_ge_of_diff_sector (w := w.1) hsame hδ_pos hδ_le_fifth h1 h2

end CanonicalDrawingConstruction

/-! ### 8. Main Planar Cubic Bézier Drawing Theorem (Theorem 4, `main.tex` L882–888) -/

/-- **Theorem 4 of `arXiv:2410.12083`** (`main.tex` L882–888): Every finite `n`-vertex
topologically planar simple graph `G` admits a regular planar drawing using a single cubic Bézier
curve per edge on an `O(n) × O(n)` integer grid (`[0, 16 n] × [0, 8 n]`), with angular resolution
at least `(1 / 5) / G.degree v` at every vertex `v`, and curvature at most `24 √n` everywhere along
every edge. -/
theorem planar_cubicBezier_drawing_theorem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTopologicallyPlanar) :
    ∃ D : CubicBezierDrawing G,
      D.IsPlanar ∧
      D.IsRegular ∧
      D.InIntegerGrid (16 * Fintype.card V) (8 * Fintype.card V) ∧
      D.HasAngularResolution (1 / 5) ∧
      D.HasCurvatureBound (24 * Real.sqrt (Fintype.card V)) := by
  classical
  by_cases hcard3 : 3 ≤ Fintype.card V
  · obtain ⟨T, hGT, ⟨C⟩⟩ :=
      exists_supergraph_canonicalOrdering_of_isTopologicallyPlanar hG
        (by rwa [Nat.card_eq_fintype_card])
    refine ⟨(planarBezierDrawing C G).mono hGT,
      (planarBezierDrawing_isPlanar C G).mono hGT,
      (planarBezierDrawing_isRegular C G).mono hGT,
      (planarBezierDrawing_inIntegerGrid C G).mono hGT,
      planarBezierDrawing_angularResolution C hGT,
      (planarBezierDrawing_curvature C G).mono hGT⟩
  · -- Small-graph case (`|V| ≤ 2`): draw vertices along `(i, 0)` with straight line edges!
    let e := Fintype.equivFin V
    let D : CubicBezierDrawing G :=
      { pos := fun v ↦ mkPt ((e v).1 : ℝ) 0
        edgeCurve := fun u v _ ↦ CubicBezier.line (mkPt ((e u).1 : ℝ) 0) (mkPt ((e v).1 : ℝ) 0)
        p0_eq := fun _ _ _ ↦ rfl
        p3_eq := fun _ _ _ ↦ rfl
        symm_curve := fun u v _ ↦ (CubicBezier.line_reverse _ _).symm }
    have hpos_inj : Function.Injective D.pos := fun u v h ↦ by
      have h0 : ((e u).1 : ℝ) = ((e v).1 : ℝ) := by simpa [D] using congrArg (fun p ↦ p 0) h
      exact e.injective (Fin.ext (by exact_mod_cast h0))
    have hall2 : ∀ u v : V, G.Adj u v → ∀ x : V, x = u ∨ x = v := fun u v h x ↦ by
      by_contra hx; push Not at hx
      have h3 : ({u, v, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hx.2]
        · simp [h.ne, Ne.symm hx.1]
      have := (Finset.card_le_card (Finset.subset_univ ({u, v, x} : Finset V))).trans
        (by rw [Finset.card_univ])
      omega
    refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
    · rw [CubicBezierDrawing.isPlanar_iff, SimpleGraph.isPlanarDrawing_iff]
      refine ⟨planarToComplex.injective.comp hpos_inj, fun u v h ↦ ?_,
        fun u v h ↦ ?_, fun u v h w hw ↦ ?_, fun u v u' v' h h' hne ↦ ?_⟩
      · have hne : D.pos u ≠ D.pos v := fun heq ↦ h.ne (hpos_inj heq)
        exact (CubicBezier.isSimple_line hne).injective_toPath
      · change range (D.edgeCurve h.symm).toPath = range (D.edgeCurve h).toPath
        rw [D.symm_curve h, CubicBezier.range_toPath_reverse]
      · change planarToComplex (D.pos w) ∈ (D.edgeCurve h).toPath '' Ioo (0 : unitInterval) 1 at hw
        rw [CubicBezier.image_Ioo_toPath] at hw
        rcases hw with ⟨p, ⟨t, ht, rfl⟩, hp⟩
        have hpt := planarToComplex.injective hp
        have hne : D.pos u ≠ D.pos v := fun heq ↦ h.ne (hpos_inj heq)
        have hsimp := CubicBezier.isSimple_line hne
        rcases hall2 u v h w with rfl | rfl
        · have ht0 := hsimp ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩
            (hpt.trans (CubicBezier.eval_zero (CubicBezier.line (D.pos w) (D.pos v))).symm)
          linarith [ht.1]
        · have ht1 := hsimp ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩
            (hpt.trans (CubicBezier.eval_one (CubicBezier.line (D.pos u) (D.pos w))).symm)
          linarith [ht.2]
      · exfalso
        rcases hall2 u v h u' with hu' | hu' <;> rcases hall2 u v h v' with hv' | hv' <;>
          rw [hu', hv'] at h' hne
        · exact h'.ne rfl
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · exact h'.ne rfl
    · intro u v h
      exact CubicBezier.isRegular_line (fun heq ↦ h.ne (hpos_inj heq))
    · intro v
      exact ⟨(e v).1, 0, by have := (e v).2; omega, Nat.zero_le _, by simp [D]⟩
    · refine ⟨by norm_num, fun v u₁ u₂ h₁ h₂ hu_ne ↦ ?_⟩
      exfalso
      have h3 : ({v, u₁, u₂} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu_ne]
        · simp [h₁.ne, h₂.ne]
      have := (Finset.card_le_card (Finset.subset_univ ({v, u₁, u₂} : Finset V))).trans
        (by rw [Finset.card_univ])
      omega
    · refine ⟨by positivity, fun u v h t _ ↦ ?_⟩
      rw [CubicBezier.planarCurvature_line_eval]
      positivity

/-- Unconditional non-vacuity witness for Theorem 4 on the non-degenerate 4-vertex planar graph
`K₄ = completeGraph (Fin 4)` (`n = 4`, `deg(v) = 3` for all `v`). -/
theorem planar_cubicBezier_drawing_k4_witness :
    ∃ D : CubicBezierDrawing (SimpleGraph.completeGraph (Fin 4)),
      D.IsPlanar ∧
      D.IsRegular ∧
      D.InIntegerGrid (16 * Fintype.card (Fin 4)) (8 * Fintype.card (Fin 4)) ∧
      D.HasAngularResolution (1 / 5) ∧
      D.HasCurvatureBound (24 * Real.sqrt (Fintype.card (Fin 4))) :=
  planar_cubicBezier_drawing_theorem (SimpleGraph.completeGraph (Fin 4))
    SimpleGraph.isPlanarDrawing_completeGraph_fin4.isTopologicallyPlanar

end Papers.arxiv_2410_12083
