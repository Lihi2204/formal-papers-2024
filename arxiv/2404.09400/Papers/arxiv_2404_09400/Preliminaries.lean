module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HConvex
public import PaperLib.Geometry.Metric.GeodesicConvex

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Preliminaries: Global NPC Spaces, Busemann Curvature, and Reverse Comparison

Formalization of Sections 1–2 (through Theorem 2.2) of Peter Olamide Olanipekun, *Fractional
Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces*
(`arXiv:2404.09400v1`, `main.tex`, lines 117–182):

1. **Classical Hermite--Hadamard inequality and concave reversal (`\eqref{hadaml}`, lines
   117–123)**: automatic interval integrability (`convexOn_intervalIntegrable_Icc`,
   `concaveOn_intervalIntegrable_Icc`) via affine rescaling of
   `ConvexOn.intervalIntegrable_Icc_zero_one`, and the double inequalities
   `hermiteHadamard_convex_Icc` and `hermiteHadamard_concave_Icc`.
2. **Alexandrov nonpositive curvature and Hadamard spaces (lines 130–132)**:
   `IsLocallyNonposAlexandrovCurvature`, the instance
   `instIsLocallyNonposAlexandrovCurvatureOfIsCATZeroSpace`, completeness of the Lorentzian
   hyperboloid `hyperboloidSpace_completeSpace` (with scoped instance
   `instCompleteSpaceHyperboloidSpace`), and concrete Hadamard space witnesses for
   `TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`, real Hilbert spaces, and
   `EuclideanSpace ℝ (Fin 2)`.
3. **Geodesic curves, Busemann curvature hierarchy, and global NPC spaces (Definition 2.1,
   `\eqref{fgt1}`, lines 141–173)**: continuous local geodesic curves `IsLocalGeodesicOn`,
   `isLocalGeodesicOn_of_isGeodesicSegment`, equivalence between convexity of
   `t ↦ dist (γ t) (σ t)` from a common origin and Busemann's midpoint inequality on
   `Metric.IsBusemannSpace` (`isBusemannSpace_iff_two_mul_dist_midpoint_le`,
   `isBusemannSpace_iff_convexOn_dist`), flat and negative Busemann curvature
   inequalities, `isCATZeroSpace_iff_exists_midpoint_cn`, and the three-segment comparison
   principle `catZero_comparison_principle`.
4. **Four-point reverse comparison (Theorem 2.2, lines 176–182)**:
   `four_point_reverse_comparison` and a non-vacuous witness on
   `TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`.

## Main declarations (all in `Papers.arxiv_2404_09400`)

* `convexOn_intervalIntegrable_Icc`, `concaveOn_intervalIntegrable_Icc`,
  `hermiteHadamard_convex_Icc`, `hermiteHadamard_concave_Icc`,
  `hermiteHadamard_convex_concave_Icc_witness`
* `IsLocallyNonposAlexandrovCurvature`, `isLocallyNonposAlexandrovCurvature_def`,
  `isLocallyNonposAlexandrovCurvature_iff`,
  `instIsLocallyNonposAlexandrovCurvatureOfIsCATZeroSpace`,
  `hyperboloidSpace_completeSpace`, `instCompleteSpaceHyperboloidSpace`,
  `hadamard_hyperboloid_fin_two_witness`, `hadamard_hilbert_witness`,
  `hadamard_euclidean_fin_two_witness`
* `IsLocalGeodesicOn`, `isLocalGeodesicOn_def`, `isLocalGeodesicOn_iff`,
  `isLocalGeodesicOn_of_isGeodesicSegment`, `not_isLocalGeodesicOn_abs_sub_half`,
  `isBusemannSpace_iff_two_mul_dist_midpoint_le`,
  `isBusemannSpace_iff_convexOn_dist`,
  `two_mul_dist_midpoint_eq_of_isFlatBusemannSpace`,
  `two_mul_dist_midpoint_lt_of_isBusemannNegCurvatureSpace`,
  `isCATZeroSpace_iff_exists_midpoint_cn`, `catZero_comparison_principle`
* `four_point_reverse_comparison`, `four_point_reverse_comparison_witness`

## Source correspondence

Read against `main.tex` (Sections 1–2, lines 117–182):

* Section 1 (`\eqref{hadaml}`, lines 117–123): `convexOn_intervalIntegrable_Icc`,
  `concaveOn_intervalIntegrable_Icc`, `hermiteHadamard_convex_Icc`, `hermiteHadamard_concave_Icc`,
  `hermiteHadamard_convex_concave_Icc_witness`.
* Section 1 (Alexandrov NPC & Hadamard spaces, lines 130–132):
  `IsLocallyNonposAlexandrovCurvature`,
  `instIsLocallyNonposAlexandrovCurvatureOfIsCATZeroSpace`,
  `hyperboloidSpace_completeSpace`, `hadamard_hyperboloid_fin_two_witness`,
  `hadamard_hilbert_witness`, `hadamard_euclidean_fin_two_witness`.
* Section 2 (Definition 2.1, `\eqref{fgt1}`, lines 141–173): `IsLocalGeodesicOn`,
  `isLocalGeodesicOn_of_isGeodesicSegment`, `not_isLocalGeodesicOn_abs_sub_half`,
  `isBusemannSpace_iff_two_mul_dist_midpoint_le`,
  `isBusemannSpace_iff_convexOn_dist`,
  `two_mul_dist_midpoint_eq_of_isFlatBusemannSpace`,
  `two_mul_dist_midpoint_lt_of_isBusemannNegCurvatureSpace`,
  `isCATZeroSpace_iff_exists_midpoint_cn`, `catZero_comparison_principle`.
* Section 2 (Theorem 2.2, lines 176–182):
  `four_point_reverse_comparison`, `four_point_reverse_comparison_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory Metric PaperLib.Geometry.Hyperbolic Real Set
open scoped Topology ENNReal InnerProductSpace

/-! ### Section 1: Classical Hermite--Hadamard Inequality and Concave Reversal -/

section ClassicalHermiteHadamard

/-- Every convex function `f : ℝ → ℝ` on a closed interval `[a, b]` (`a ≤ b`) is automatically
interval-integrable on `a..b`, obtained by affine rescaling of
`ConvexOn.intervalIntegrable_Icc_zero_one`. -/
theorem convexOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConvexOn ℝ (Icc a b) f) : IntervalIntegrable f volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · let g : ℝ → ℝ := fun t ↦ f ((b - a) * t + a)
    have hmaps : MapsTo (fun t : ℝ ↦ (b - a) * t + a) (Icc (0 : ℝ) 1) (Icc a b) := by
      intro t ht
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
      refine ⟨convex_Icc 0 1, fun u hu v hv c d hc hd hcd ↦ ?_⟩
      have heq : (b - a) * (c * u + d * v) + a =
          c * ((b - a) * u + a) + d * ((b - a) * v + a) := by
        calc (b - a) * (c * u + d * v) + a
            = c * ((b - a) * u) + d * ((b - a) * v) + (c + d) * a := by rw [hcd]; ring
          _ = c * ((b - a) * u + a) + d * ((b - a) * v + a) := by ring
      simpa only [g, smul_eq_mul, heq] using hf.2 (hmaps hu) (hmaps hv) hc hd hcd
    have hg_int : IntervalIntegrable g volume 0 1 := hg_conv.intervalIntegrable_Icc_zero_one
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h1 : IntervalIntegrable (fun x ↦ g ((b - a)⁻¹ * x)) volume 0 (b - a) := by
      have h := hg_int.comp_mul_left (c := (b - a)⁻¹)
      simpa [mul_zero, inv_mul_cancel₀ hne] using h
    have h2 : IntervalIntegrable (fun x ↦ g ((b - a)⁻¹ * (x - a))) volume a b := by
      have h := h1.comp_sub_right a
      simpa [zero_add, sub_add_cancel] using h
    refine h2.congr fun x _ ↦ ?_
    simp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_add_cancel]

/-- Every concave function `f : ℝ → ℝ` on a closed interval `[a, b]` (`a ≤ b`) is automatically
interval-integrable on `a..b`. -/
theorem concaveOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Icc a b) f) : IntervalIntegrable f volume a b := by
  simpa only [neg_neg] using (convexOn_intervalIntegrable_Icc hab hf.neg).neg

/-- **Classical Hermite--Hadamard double inequality** (`\eqref{hadaml}`): for `a < b` and any
convex function `f : ℝ → ℝ` on `[a, b]` (with no extra continuity or integrability hypothesis),
`f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2`. -/
theorem hermiteHadamard_convex_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 :=
  TauCeti.hermiteHadamard_bounds_of_intervalIntegrable hab hf
    (convexOn_intervalIntegrable_Icc hab.le hf)

/-- **Concave reversal of the Hermite--Hadamard double inequality**: for `a < b` and any concave
function `f : ℝ → ℝ` on `[a, b]` (with no extra continuity or integrability hypothesis),
`(f a + f b) / 2 ≤ (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2)`. -/
theorem hermiteHadamard_concave_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) :
    (f a + f b) / 2 ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) := by
  have hneg := hermiteHadamard_convex_Icc hab hf.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

/-- Concrete witness for `hermiteHadamard_convex_Icc` and `hermiteHadamard_concave_Icc` on
`[-1, 2]` with `f(x) = x ^ 2` and `-f(x) = -(x ^ 2)`. -/
theorem hermiteHadamard_convex_concave_Icc_witness :
    (((-1 + 2 : ℝ) / 2) ^ 2 ≤ (2 - (-1 : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..2, x ^ 2 ∧
      (2 - (-1 : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..2, x ^ 2 ≤ ((-1 : ℝ) ^ 2 + 2 ^ 2) / 2) ∧
    ((((-1 : ℝ) ^ 2) * (-1) + -(2 : ℝ) ^ 2) / 2 ≤
        (2 - (-1 : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..2, -(x ^ 2) ∧
      (2 - (-1 : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..2, -(x ^ 2) ≤ -(((-1 + 2 : ℝ) / 2) ^ 2)) := by
  have hconv : ConvexOn ℝ (Icc (-1 : ℝ) 2) (fun x : ℝ ↦ x ^ 2) :=
    (even_two.strictConvexOn_pow two_ne_zero).convexOn.subset (subset_univ _) (convex_Icc _ _)
  have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 2) (fun x : ℝ ↦ -(x ^ 2)) := hconv.neg
  refine ⟨hermiteHadamard_convex_Icc (by norm_num) hconv, ?_⟩
  have hc := hermiteHadamard_concave_Icc (by norm_num) hconc
  simpa [neg_mul] using hc

end ClassicalHermiteHadamard

/-! ### Section 1--2: Alexandrov Nonpositive Curvature and Hadamard Spaces -/

section AlexandrovAndHadamard

/-- A pseudometric geodesic space has **nonpositive Alexandrov curvature** (locally) if around
every point `p ∈ X`, there exists a ball `B(p, δ)` (`δ > 0`) such that for every `x, y ∈ B(p, δ)`
and every geodesic segment `γ` from `x` to `y`, the Bruhat--Tits CN inequality holds at the
midpoint `γ (1 / 2)`:
`dist p (γ (1 / 2)) ^ 2 ≤ (dist p x ^ 2 + dist p y ^ 2) / 2 - dist x y ^ 2 / 4`. -/
class IsLocallyNonposAlexandrovCurvature (X : Type*) [PseudoMetricSpace X] : Prop extends
    TauCeti.IsGeodesicSpace X where
  /-- Local Bruhat--Tits CN midpoint inequality on a ball around every point `p : X`. -/
  exists_dist_sq_le_ball : ∀ p : X, ∃ δ > 0, ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄,
    x ∈ ball p δ → y ∈ ball p δ → TauCeti.IsGeodesicSegment γ x y →
    dist p (γ (1 / 2)) ^ 2 ≤ (dist p x ^ 2 + dist p y ^ 2) / 2 - dist x y ^ 2 / 4

/-- Definitional equality for `IsLocallyNonposAlexandrovCurvature`. -/
theorem isLocallyNonposAlexandrovCurvature_def (X : Type*) [PseudoMetricSpace X] :
    IsLocallyNonposAlexandrovCurvature X =
      (∃ _ : TauCeti.IsGeodesicSpace X, ∀ p : X, ∃ δ > 0, ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄,
        x ∈ ball p δ → y ∈ ball p δ → TauCeti.IsGeodesicSegment γ x y →
        dist p (γ (1 / 2)) ^ 2 ≤ (dist p x ^ 2 + dist p y ^ 2) / 2 - dist x y ^ 2 / 4) := by
  exact propext ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.exists_dist_sq_le_ball⟩,
    fun ⟨_, hcn⟩ ↦ ⟨hcn⟩⟩

/-- Characterization of `IsLocallyNonposAlexandrovCurvature`. -/
@[grind =]
theorem isLocallyNonposAlexandrovCurvature_iff {X : Type*} [PseudoMetricSpace X] :
    IsLocallyNonposAlexandrovCurvature X ↔
      TauCeti.IsGeodesicSpace X ∧ ∀ p : X, ∃ δ > 0, ∀ ⦃x y : X⦄ ⦃γ : ℝ → X⦄,
        x ∈ ball p δ → y ∈ ball p δ → TauCeti.IsGeodesicSegment γ x y →
        dist p (γ (1 / 2)) ^ 2 ≤ (dist p x ^ 2 + dist p y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  ⟨fun h ↦ ⟨h.toIsGeodesicSpace, h.exists_dist_sq_le_ball⟩, fun ⟨_, hcn⟩ ↦ ⟨hcn⟩⟩

/-- Every global NPC (`CAT(0)`) pseudometric space has locally nonpositive Alexandrov curvature. -/
instance (priority := 50) instIsLocallyNonposAlexandrovCurvatureOfIsCATZeroSpace {X : Type*}
    [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X] :
    IsLocallyNonposAlexandrovCurvature X where
  toIsGeodesicSpace := inferInstance
  exists_dist_sq_le_ball p := ⟨1, zero_lt_one, fun _ _ _ _ _ hγ ↦ by
    have hm := hγ.isMetricMidpoint_apply_half
    exact TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half hm.dist_left hm.dist_right p⟩

private lemma dist_spatial_sq_le_cosh_sub_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : ℝ} (hC : 1 ≤ C) {p q : HyperboloidSpace E}
    (hp : (p.toHyperboloid : ℝ × E).1 ≤ C) (hq : (q.toHyperboloid : ℝ × E).1 ≤ C) :
    (1 / (2 * C ^ 2)) *
        ‖(p.toHyperboloid : ℝ × E).2 - (q.toHyperboloid : ℝ × E).2‖ ^ 2 ≤
      2 * (Real.cosh (dist p q) - 1) := by
  set tp := (p.toHyperboloid : ℝ × E).1
  set tq := (q.toHyperboloid : ℝ × E).1
  set xp := (p.toHyperboloid : ℝ × E).2
  set xq := (q.toHyperboloid : ℝ × E).2
  have htp_sq : tp ^ 2 = 1 + ‖xp‖ ^ 2 := p.time_sq
  have htq_sq : tq ^ 2 = 1 + ‖xq‖ ^ 2 := q.time_sq
  have htp_pos : 0 < tp := p.time_pos
  have htq_pos : 0 < tq := q.time_pos
  have hid : ‖xp - xq‖ ^ 2 - (tp - tq) ^ 2 = 2 * (Real.cosh (dist p q) - 1) := by
    have hcosh := HyperboloidSpace.cosh_dist p q
    rw [TauCeti.lorentzForm_apply] at hcosh
    change Real.cosh (dist p q) = -(inner ℝ xp xq - tp * tq) at hcosh
    rw [norm_sub_sq_real]
    linarith
  have hgap_p : 1 / (2 * C) ≤ tp - ‖xp‖ := by
    have hsum : tp + ‖xp‖ ≤ 2 * C := by
      have hxp : ‖xp‖ ≤ tp := by
        nlinarith [htp_sq, norm_nonneg xp, htp_pos]
      linarith
    have hpos : 0 < tp + ‖xp‖ := by linarith [htp_pos, norm_nonneg xp]
    have hmul : (tp - ‖xp‖) * (tp + ‖xp‖) = 1 := by linarith
    calc 1 / (2 * C) ≤ 1 / (tp + ‖xp‖) := one_div_le_one_div_of_le hpos hsum
      _ = tp - ‖xp‖ := by field_simp; linarith
  have hgap_q : 1 / (2 * C) ≤ tq - ‖xq‖ := by
    have hsum : tq + ‖xq‖ ≤ 2 * C := by
      have hxq : ‖xq‖ ≤ tq := by
        nlinarith [htq_sq, norm_nonneg xq, htq_pos]
      linarith
    have hpos : 0 < tq + ‖xq‖ := by linarith [htq_pos, norm_nonneg xq]
    calc 1 / (2 * C) ≤ 1 / (tq + ‖xq‖) := one_div_le_one_div_of_le hpos hsum
      _ = tq - ‖xq‖ := by field_simp; linarith
  have hsum_pos : 0 < tp + tq := add_pos htp_pos htq_pos
  have hsum_le : tp + tq ≤ 2 * C := by linarith
  set θ : ℝ := 1 - 1 / (2 * C ^ 2)
  have hθ_nonneg : 0 ≤ θ := by
    have hC2 : 2 ≤ 2 * C ^ 2 := by nlinarith
    have hinv : 1 / (2 * C ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hC2
    linarith
  have hθ_lt_one : θ < 1 := by
    have hC2 : 0 < 2 * C ^ 2 := by positivity
    linarith [one_div_pos.mpr hC2]
  have hratio : (‖xp‖ + ‖xq‖) / (tp + tq) ≤ θ := by
    rw [div_le_iff₀ hsum_pos]
    have h1 : ‖xp‖ + ‖xq‖ ≤ tp + tq - 1 / C := by
      have h12 : 1 / (2 * C) + 1 / (2 * C) = 1 / C := by ring
      linarith
    have h2 : (tp + tq) / (2 * C ^ 2) ≤ 1 / C := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hθ_mul : θ * (tp + tq) = (tp + tq) - (tp + tq) / (2 * C ^ 2) := by
      dsimp only [θ]; ring
    linarith
  have htime_diff : |tp - tq| ≤ θ * |‖xp‖ - ‖xq‖| := by
    have hprod : (tp - tq) * (tp + tq) = (‖xp‖ - ‖xq‖) * (‖xp‖ + ‖xq‖) := by linarith
    have hdiv : tp - tq = (‖xp‖ - ‖xq‖) * ((‖xp‖ + ‖xq‖) / (tp + tq)) := by
      field_simp [hsum_pos.ne']
      linarith
    rw [hdiv, abs_mul, abs_of_nonneg (div_nonneg (add_nonneg (norm_nonneg xp) (norm_nonneg xq))
      hsum_pos.le), mul_comm |‖xp‖ - ‖xq‖| _]
    exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  have htime_le : |tp - tq| ≤ θ * ‖xp - xq‖ :=
    htime_diff.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le xp xq) hθ_nonneg)
  have htime_sq : (tp - tq) ^ 2 ≤ θ ^ 2 * ‖xp - xq‖ ^ 2 := by
    rw [← sq_abs (tp - tq)]
    nlinarith [abs_nonneg (tp - tq), mul_nonneg hθ_nonneg (norm_nonneg (xp - xq))]
  have hθ_sq : 1 / (2 * C ^ 2) ≤ 1 - θ ^ 2 := by
    have h1 : 1 - θ ^ 2 = (1 - θ) * (1 + θ) := by ring
    have h2 : 1 - θ = 1 / (2 * C ^ 2) := by simp [θ]
    have h3 : 1 ≤ 1 + θ := by linarith
    nlinarith [one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * C ^ 2)]
  have hmul_sq : (1 / (2 * C ^ 2)) * ‖xp - xq‖ ^ 2 ≤ (1 - θ ^ 2) * ‖xp - xq‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hθ_sq (sq_nonneg _)
  linarith

/-- Whenever the underlying real inner product space `E` is complete (a Hilbert space),
`HyperboloidSpace E` is a complete metric space (hence a Hadamard space). -/
theorem hyperboloidSpace_completeSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CompleteSpace (HyperboloidSpace E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu 1 zero_lt_one
  let R : ℝ := ∑ i ∈ Finset.range N, dist HyperboloidSpace.origin (u i) +
    dist HyperboloidSpace.origin (u N) + 1
  have hR_bdd : ∀ n : ℕ, dist HyperboloidSpace.origin (u n) ≤ R := by
    intro n
    rcases lt_or_ge n N with hn | hn
    · have hle : dist HyperboloidSpace.origin (u n) ≤
          ∑ i ∈ Finset.range N, dist HyperboloidSpace.origin (u i) :=
        Finset.single_le_sum (fun i _ ↦ dist_nonneg) (Finset.mem_range.2 hn)
      linarith [dist_nonneg (x := (HyperboloidSpace.origin : HyperboloidSpace E))
        (y := u N)]
    · have htri : dist HyperboloidSpace.origin (u n) ≤
          dist HyperboloidSpace.origin (u N) + dist (u n) (u N) := by
        simpa only [dist_comm (u n) (u N)] using
          dist_triangle HyperboloidSpace.origin (u N) (u n)
      have h1 : dist (u n) (u N) < 1 := hN n hn N le_rfl
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, dist HyperboloidSpace.origin (u i) :=
        Finset.sum_nonneg fun i _ ↦ dist_nonneg
      linarith
  let C : ℝ := Real.cosh R
  have hC : 1 ≤ C := Real.one_le_cosh R
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  have htime_le : ∀ n : ℕ, ((u n).toHyperboloid : ℝ × E).1 ≤ C := fun n ↦ by
    rw [← HyperboloidSpace.cosh_dist_origin_left, Real.cosh_le_cosh,
      abs_of_nonneg dist_nonneg, abs_of_nonneg (dist_nonneg.trans (hR_bdd n))]
    exact hR_bdd n
  have hx_cauchy : CauchySeq (fun n ↦ ((u n).toHyperboloid : ℝ × E).2) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε ^ 2 / (4 * C ^ 2) := by positivity
    have hcosh_tend : Tendsto (fun d : ℝ ↦ Real.cosh d - 1) (𝓝 0) (𝓝 0) := by
      have h0 : Continuous (fun d : ℝ ↦ Real.cosh d - 1) := by fun_prop
      simpa only [Real.cosh_zero, sub_self] using h0.tendsto 0
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhds_nhds.1 hcosh_tend (ε ^ 2 / (4 * C ^ 2)) hε'
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu δ hδ
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    have hdist_lt : dist (u m) (u n) < δ := hM m hm n hn
    have hcosh_lt : Real.cosh (dist (u m) (u n)) - 1 < ε ^ 2 / (4 * C ^ 2) := by
      have hmem := hδ_ball (x := dist (u m) (u n))
        (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hdist_lt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [Real.one_le_cosh (dist (u m) (u n))])]
        at hmem
      exact hmem
    have hbd := dist_spatial_sq_le_cosh_sub_one hC (htime_le m) (htime_le n)
    have hsq : ‖((u m).toHyperboloid : ℝ × E).2 - ((u n).toHyperboloid : ℝ × E).2‖ ^ 2 < ε ^ 2 := by
      have hmul : (1 / (2 * C ^ 2)) *
          ‖((u m).toHyperboloid : ℝ × E).2 - ((u n).toHyperboloid : ℝ × E).2‖ ^ 2 <
            (1 / (2 * C ^ 2)) * ε ^ 2 := by
        calc (1 / (2 * C ^ 2)) *
              ‖((u m).toHyperboloid : ℝ × E).2 - ((u n).toHyperboloid : ℝ × E).2‖ ^ 2
            ≤ 2 * (Real.cosh (dist (u m) (u n)) - 1) := hbd
          _ < 2 * (ε ^ 2 / (4 * C ^ 2)) := by linarith
          _ = (1 / (2 * C ^ 2)) * ε ^ 2 := by ring
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (((u m).toHyperboloid : ℝ × E).2 - ((u n).toHyperboloid : ℝ × E).2)]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  let p₀ : HyperboloidSpace E :=
    HyperboloidSpace.ofHyperboloid (TauCeti.Hyperboloid.parametrization x₀)
  have hp₀_val : (p₀.toHyperboloid : ℝ × E) = (Real.sqrt (1 + ‖x₀‖ ^ 2), x₀) := by
    simp [p₀, TauCeti.Hyperboloid.coe_parametrization]
  have ht_tend : Tendsto (fun n ↦ ((u n).toHyperboloid : ℝ × E).1) atTop
      (𝓝 (Real.sqrt (1 + ‖x₀‖ ^ 2))) := by
    have hcont : Continuous (fun v : E ↦ Real.sqrt (1 + ‖v‖ ^ 2)) := by fun_prop
    refine (hcont.tendsto x₀ |>.comp hx₀).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← (u n).time_sq, Real.sqrt_sq (u n).time_pos.le]
  have hcosh_tend : Tendsto (fun n ↦ Real.cosh (dist (u n) p₀)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n ↦ ((u n).toHyperboloid : ℝ × E).1 * Real.sqrt (1 + ‖x₀‖ ^ 2) -
        inner ℝ ((u n).toHyperboloid : ℝ × E).2 x₀) atTop
        (𝓝 (Real.sqrt (1 + ‖x₀‖ ^ 2) * Real.sqrt (1 + ‖x₀‖ ^ 2) - inner ℝ x₀ x₀)) :=
      (ht_tend.mul tendsto_const_nhds).sub (hx₀.inner tendsto_const_nhds)
    have h1 : Real.sqrt (1 + ‖x₀‖ ^ 2) * Real.sqrt (1 + ‖x₀‖ ^ 2) - inner ℝ x₀ x₀ = 1 := by
      rw [Real.mul_self_sqrt (by positivity), real_inner_self_eq_norm_sq]
      ring
    rw [h1] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [HyperboloidSpace.cosh_dist, TauCeti.lorentzForm_apply, hp₀_val]
    ring
  refine ⟨p₀, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have harc :
      Tendsto (fun n ↦ Real.arcosh (Real.cosh (dist (u n) p₀))) atTop (𝓝 (Real.arcosh 1)) := by
    have hmem : ∀ᶠ n in atTop, Real.cosh (dist (u n) p₀) ∈ Ici (1 : ℝ) :=
      Filter.Eventually.of_forall fun n ↦ Real.one_le_cosh _
    exact (Real.continuousOn_arcosh.continuousWithinAt self_mem_Ici).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcosh_tend hmem)
  simpa only [Real.arcosh_cosh dist_nonneg, Real.arcosh_zero] using harc

/-- Scoped completeness instance for `HyperboloidSpace E` over a real Hilbert space. -/
scoped instance instCompleteSpaceHyperboloidSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : CompleteSpace (HyperboloidSpace E) :=
  hyperboloidSpace_completeSpace

/-- Concrete Hadamard space witness for `HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`:
it is complete, `CAT(0)` (`TauCeti.IsCATZeroSpace`), locally nonpositively curved in the sense of
Alexandrov, and admits an explicit nonconstant unit-speed geodesic segment issuing from
`origin`. -/
theorem hadamard_hyperboloid_fin_two_witness :
    CompleteSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) ∧
      TauCeti.IsCATZeroSpace (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) ∧
      IsLocallyNonposAlexandrovCurvature (HyperboloidSpace (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ γ : ℝ → HyperboloidSpace (EuclideanSpace ℝ (Fin 2)),
        TauCeti.IsGeodesicSegment γ HyperboloidSpace.origin (γ 1) ∧ γ 0 ≠ γ 1 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hmem : ((0 : ℝ), e) ∈
      TauCeti.Hyperboloid.tangent
        (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))).toHyperboloid := by
    rw [TauCeti.Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]
    simp
  have hv : TauCeti.lorentzForm ((0 : ℝ), e) ((0 : ℝ), e) = 1 := by
    rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [e, Fin.sum_univ_two]
  let γ : ℝ → HyperboloidSpace (EuclideanSpace ℝ (Fin 2)) :=
    HyperboloidSpace.geodesicLine HyperboloidSpace.origin ⟨(0, e), hmem⟩ hv
  refine ⟨γ, ⟨HyperboloidSpace.geodesicLine_zero _ _ _, rfl, fun s _ t _ ↦ ?_⟩, fun h ↦ ?_⟩
  · have h01 :
        dist (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) (γ 1) = 1 := by
      simpa [γ, HyperboloidSpace.geodesicLine_zero] using
        HyperboloidSpace.dist_geodesicLine
          (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv 0 1
    rw [h01, mul_one]
    exact HyperboloidSpace.dist_geodesicLine
      (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv s t
  · have hd : dist (γ 0) (γ 1) = 1 := by
      simpa [γ] using HyperboloidSpace.dist_geodesicLine
        (HyperboloidSpace.origin (E := EuclideanSpace ℝ (Fin 2))) ⟨(0, e), hmem⟩ hv 0 1
    rw [h, dist_self] at hd
    norm_num at hd

/-- Concrete Hadamard space witness for any real Hilbert space
`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`. -/
theorem hadamard_hilbert_witness (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    CompleteSpace E ∧ TauCeti.IsCATZeroSpace E ∧ IsLocallyNonposAlexandrovCurvature E :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Concrete Hadamard space witness for the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
theorem hadamard_euclidean_fin_two_witness :
    CompleteSpace (EuclideanSpace ℝ (Fin 2)) ∧
      TauCeti.IsCATZeroSpace (EuclideanSpace ℝ (Fin 2)) ∧
      IsLocallyNonposAlexandrovCurvature (EuclideanSpace ℝ (Fin 2)) ∧
      IsFlatBusemannSpace (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end AlexandrovAndHadamard

/-! ### Section 2 (Definition 2.1): Local Geodesics, Busemann Curvature, and Comparison Principle -/

section LocalGeodesicAndBusemann

/-- A curve `γ : ℝ → X` is a **local geodesic** on `[0, 1]` if `γ` is continuous on `[0, 1]` and
there exists `ε > 0` such that for all `t₁, t₂ ∈ [0, 1]` with `|t₁ - t₂| < ε`, the length
`eVariationOn` of `γ` on the interval between `t₁` and `t₂` equals `edist (γ t₁) (γ t₂)`. -/
def IsLocalGeodesicOn {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    ∃ ε > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| < ε →
      eVariationOn γ (Icc (min t₁ t₂) (max t₁ t₂)) = edist (γ t₁) (γ t₂)

/-- Definitional equality for `IsLocalGeodesicOn`. -/
theorem isLocalGeodesicOn_def {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) :
    IsLocalGeodesicOn γ =
      (ContinuousOn γ (Icc 0 1) ∧
        ∃ ε > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| < ε →
          eVariationOn γ (Icc (min t₁ t₂) (max t₁ t₂)) = edist (γ t₁) (γ t₂)) := (rfl)

/-- Logical characterization of `IsLocalGeodesicOn`. -/
@[grind =]
theorem isLocalGeodesicOn_iff {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} :
    IsLocalGeodesicOn γ ↔
      ContinuousOn γ (Icc 0 1) ∧
        ∃ ε > 0, ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, |t₁ - t₂| < ε →
          eVariationOn γ (Icc (min t₁ t₂) (max t₁ t₂)) = edist (γ t₁) (γ t₂) := Iff.rfl

/-- Every minimizing constant-speed geodesic segment is a local geodesic on `[0, 1]`. -/
theorem isLocalGeodesicOn_of_isGeodesicSegment {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {x y : X} (hγ : TauCeti.IsGeodesicSegment γ x y) : IsLocalGeodesicOn γ := by
  refine ⟨hγ.continuousOn, 1, zero_lt_one, fun t₁ ht₁ t₂ ht₂ _ ↦ ?_⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [min_eq_left h12, max_eq_right h12]
    exact hγ.eVariationOn_eq_edist ht₁ ht₂ h12
  · rw [min_eq_right h21, max_eq_left h21, edist_comm]
    exact hγ.eVariationOn_eq_edist ht₂ ht₁ h21

/-- Negative separation witness for `IsLocalGeodesicOn`: the folded continuous curve
`t ↦ |t - 1 / 2|` on `[0, 1]` is not a local geodesic on `[0, 1]`. -/
theorem not_isLocalGeodesicOn_abs_sub_half :
    ¬ IsLocalGeodesicOn (fun t : ℝ ↦ |t - 1 / 2|) := by
  rintro ⟨_, ε, hε, hloc⟩
  set δ : ℝ := min (ε / 3) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_eps : 2 * δ < ε := by linarith [min_le_left (ε / 3) (1 / 4 : ℝ)]
  set t₁ : ℝ := 1 / 2 - δ
  set t₂ : ℝ := 1 / 2 + δ
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [t₁]; constructor <;> linarith
  have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := by
    dsimp only [t₂]; constructor <;> linarith
  have hdiff : |t₁ - t₂| < ε := by
    rw [show t₁ - t₂ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
    exact hδ_eps
  have hvar := hloc t₁ ht₁ t₂ ht₂ hdiff
  rw [min_eq_left (by linarith : t₁ ≤ t₂), max_eq_right (by linarith : t₁ ≤ t₂)] at hvar
  have hed0 : edist |t₁ - 1 / 2| |t₂ - 1 / 2| = 0 := by
    have heq : |t₁ - 1 / 2| = |t₂ - 1 / 2| := by
      rw [show t₁ - 1 / 2 = -δ by ring, show t₂ - 1 / 2 = δ by ring, abs_neg]
    rw [heq, edist_self]
  have hmid_mem : (1 / 2 : ℝ) ∈ Icc t₁ t₂ := by
    dsimp only [t₁, t₂]; exact ⟨by linarith, by linarith⟩
  have hunion : eVariationOn (fun t : ℝ ↦ |t - 1 / 2|) (Icc t₁ t₂) =
      eVariationOn (fun t : ℝ ↦ |t - 1 / 2|) (Icc t₁ (1 / 2)) +
        eVariationOn (fun t : ℝ ↦ |t - 1 / 2|) (Icc (1 / 2) t₂) := by
    have h := eVariationOn.Icc_add_Icc (fun t : ℝ ↦ |t - 1 / 2|) hmid_mem.1 hmid_mem.2
      (mem_univ (1 / 2 : ℝ))
    simpa [Set.univ_inter] using h.symm
  have hpos1 : edist |(t₁ : ℝ) - 1 / 2| |(1 / 2 : ℝ) - 1 / 2| ≤
      eVariationOn (fun t : ℝ ↦ |t - 1 / 2|) (Icc t₁ (1 / 2)) :=
    eVariationOn.edist_le (fun t : ℝ ↦ |t - 1 / 2|)
      (left_mem_Icc.2 hmid_mem.1) (right_mem_Icc.2 hmid_mem.1)
  have hgt : (0 : ℝ≥0∞) < edist |(t₁ : ℝ) - 1 / 2| |(1 / 2 : ℝ) - 1 / 2| := by
    rw [edist_pos]
    intro heq
    rw [show t₁ - 1 / 2 = -δ by ring, sub_self, abs_zero, abs_neg, abs_of_pos hδ_pos] at heq
    linarith
  have hzero_lt : (0 : ℝ≥0∞) < eVariationOn (fun t : ℝ ↦ |t - 1 / 2|) (Icc t₁ t₂) := by
    rw [hunion]
    exact lt_of_lt_of_le (hgt.trans_le hpos1) le_self_add
  rw [hvar, hed0] at hzero_lt
  exact lt_irrefl 0 hzero_lt

private lemma concat_midpoint_isGeodesicSegment {X : Type*} [PseudoMetricSpace X]
    {x y m : X} {γ₁ γ₂ : ℝ → X}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x m) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ m y) :
    TauCeti.IsGeodesicSegment (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) x y := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hhalf : γ (1 / 2) = m := by simp only [γ, le_rfl, ↓reduceIte]; norm_num [hγ₁.target]
  have hdist_le_half (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hs2 : s ≤ 1 / 2) (ht2 : 1 / 2 ≤ t) : dist (γ s) (γ t) = (t - s) * dist x y := by
    have hs1 : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have ht1 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hγs : γ s = γ₁ (2 * s) := by simp only [γ, hs2, ↓reduceIte]
    have hγt : γ t = γ₂ (2 * t - 1) := by
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · rw [hhalf]; norm_num [hγ₂.source]
      · simp only [γ, not_le.mpr hlt, ↓reduceIte]
    have hd_xs : dist x (γ s) = s * dist x y := by rw [hγs, hγ₁.dist_source_apply hs1, hx]; ring
    have hd_sm : dist (γ s) m = (1 / 2 - s) * dist x y := by
      rw [hγs, hγ₁.dist_apply_target hs1, hx]; ring
    have hd_mt : dist m (γ t) = (t - 1 / 2) * dist x y := by
      rw [hγt, hγ₂.dist_source_apply ht1, hy]; ring
    have hd_ty : dist (γ t) y = (1 - t) * dist x y := by
      rw [hγt, hγ₂.dist_apply_target ht1, hy]; ring
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle (γ s) m (γ t)]
    · linarith [dist_triangle x (γ s) y, dist_triangle (γ s) (γ t) y]
  refine ⟨by norm_num [hγ₁.source], by norm_num [hγ₂.target], fun s hs t ht ↦ ?_⟩
  by_cases hs2 : s ≤ 1 / 2 <;> by_cases ht2 : t ≤ 1 / 2
  · simp only [hs2, ht2, ↓reduceIte]
    rw [hγ₁.dist_eq _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith [ht.1], by linarith⟩, hx,
      show 2 * s - 2 * t = 2 * (s - t) by ring, abs_mul, abs_of_pos two_pos]
    ring
  · rw [hdist_le_half s t hs ht hs2 (le_of_not_ge ht2), abs_of_nonpos (by linarith), neg_sub]
  · rw [dist_comm, hdist_le_half t s ht hs ht2 (le_of_not_ge hs2), abs_of_nonneg (by linarith)]
  · simp only [hs2, ht2, ↓reduceIte]
    rw [hγ₂.dist_eq _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩, hy,
      show 2 * s - 1 - (2 * t - 1) = 2 * (s - t) by ring, abs_mul, abs_of_pos two_pos]
    ring

/-- **Busemann midpoint inequality equivalence**: a geodesic metric space `X` has global
nonpositive curvature in the sense of Busemann (`Metric.IsBusemannSpace X`) if and only
if for all `x, y, z ∈ X` and geodesic segments `γ` from `x` to `y` and `σ` from `x` to `z`,
`2 * dist (γ (1 / 2)) (σ (1 / 2)) ≤ dist y z`. -/
theorem isBusemannSpace_iff_two_mul_dist_midpoint_le {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    IsBusemannSpace X ↔
      ∀ ⦃x y z : X⦄ ⦃γ σ : ℝ → X⦄,
        TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment σ x z →
        2 * dist (γ (1 / 2)) (σ (1 / 2)) ≤ dist y z := by
  refine ⟨fun h x y z γ σ hγ hσ ↦ ?_, fun hmid ↦ ⟨fun {x y z m₁ m₂} hm₁ hm₂ ↦ ?_⟩⟩
  · have hle := h.dist_midpoint_le hγ.isMetricMidpoint_apply_half hσ.isMetricMidpoint_apply_half
    linarith
  · obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z m₁
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m₁ x
    obtain ⟨σ₁, hσ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z m₂
    obtain ⟨σ₂, hσ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment m₂ y
    let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
    let σ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then σ₁ (2 * t) else σ₂ (2 * t - 1)
    have hγ := concat_midpoint_isGeodesicSegment hm₁.dist_left hm₁.dist_right hγ₁ hγ₂
    have hσ := concat_midpoint_isGeodesicSegment hm₂.dist_left hm₂.dist_right hσ₁ hσ₂
    have hγ_half : γ (1 / 2) = m₁ := by simp only [γ, le_rfl, ↓reduceIte]; norm_num [hγ₁.target]
    have hσ_half : σ (1 / 2) = m₂ := by simp only [σ, le_rfl, ↓reduceIte]; norm_num [hσ₁.target]
    have h2 := hmid hγ hσ
    change 2 * dist (γ (1 / 2)) (σ (1 / 2)) ≤ dist x y at h2
    rw [hγ_half, hσ_half] at h2
    linarith

/-- **Busemann distance-convexity equivalence**: a geodesic metric space `X` has global
nonpositive curvature in the sense of Busemann (`Metric.IsBusemannSpace X`) if and only
if for every pair of geodesic segments `γ, σ` sharing a common origin `x`, the distance map
`t ↦ dist (γ t) (σ t)` is convex on `[0, 1]`. -/
theorem isBusemannSpace_iff_convexOn_dist {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    IsBusemannSpace X ↔
      ∀ ⦃x y z : X⦄ ⦃γ σ : ℝ → X⦄,
        TauCeti.IsGeodesicSegment γ x y → TauCeti.IsGeodesicSegment σ x z →
        ConvexOn ℝ (Icc 0 1) (fun t ↦ dist (γ t) (σ t)) := by
  refine ⟨fun _ x y z γ σ hγ hσ ↦ hγ.convexOn_dist_of_isBusemannSpace hσ, fun hconv ↦ ?_⟩
  rw [isBusemannSpace_iff_two_mul_dist_midpoint_le]
  intro x y z γ σ hγ hσ
  have h := (hconv hγ hσ).2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hγ.source, hσ.source, hγ.target, hσ.target,
    dist_self] at h
  linarith

/-- In a flat Busemann space, `2 * dist (γ (1 / 2)) (σ (1 / 2)) = dist y z` holds for any two
geodesic segments sharing an origin `x`. -/
theorem two_mul_dist_midpoint_eq_of_isFlatBusemannSpace {X : Type*} [MetricSpace X]
    [IsFlatBusemannSpace X] {x y z : X} {γ σ : ℝ → X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hσ : TauCeti.IsGeodesicSegment σ x z) :
    2 * dist (γ (1 / 2)) (σ (1 / 2)) = dist y z := by
  have heq := IsFlatBusemannSpace.dist_midpoint_eq hγ.isMetricMidpoint_apply_half
    hσ.isMetricMidpoint_apply_half
  linarith

/-- In a Busemann negative-curvature space, `2 * dist (γ (1 / 2)) (σ (1 / 2)) < dist y z` holds
whenever `x, y, z` are non-collinear (`|dist x y - dist x z| < dist y z < dist x y + dist x z`,
meaning neither geodesic endpoint lies on a geodesic from `x` to the other). -/
theorem two_mul_dist_midpoint_lt_of_isBusemannNegCurvatureSpace {X : Type*}
    [MetricSpace X] [IsBusemannNegCurvatureSpace X] {x y z : X} {γ σ : ℝ → X}
    (h₁ : |dist x y - dist x z| < dist y z) (h₂ : dist y z < dist x y + dist x z)
    (hγ : TauCeti.IsGeodesicSegment γ x y) (hσ : TauCeti.IsGeodesicSegment σ x z) :
    2 * dist (γ (1 / 2)) (σ (1 / 2)) < dist y z := by
  have hlt := IsBusemannNegCurvatureSpace.dist_midpoint_lt h₁ h₂
    hγ.isMetricMidpoint_apply_half hσ.isMetricMidpoint_apply_half
  linarith

/-- In a metric space `X`, `TauCeti.IsCATZeroSpace X` holds if and only if `X` is a geodesic space
and every pair `x₀, x₁ ∈ X` admits a point `y ∈ X` satisfying the Bruhat--Tits CN inequality
`dist p y ^ 2 ≤ (dist p x₀ ^ 2 + dist p x₁ ^ 2) / 2 - dist x₀ x₁ ^ 2 / 4` for all `p ∈ X`. -/
theorem isCATZeroSpace_iff_exists_midpoint_cn {X : Type*} [MetricSpace X] :
    TauCeti.IsCATZeroSpace X ↔
      TauCeti.IsGeodesicSpace X ∧
        ∀ x₀ x₁ : X, ∃ y : X, ∀ p : X,
          dist p y ^ 2 ≤ (dist p x₀ ^ 2 + dist p x₁ ^ 2) / 2 - dist x₀ x₁ ^ 2 / 4 :=
  Metric.isCATZeroSpace_iff_exists_midpoint_cn

/-- **Three-segment comparison principle** in a global NPC (`CAT(0)`) space: along a geodesic
segment `γ` from `x₀` to `x₁`, any `xₜ = γ t` (`t ∈ [0, 1]`) satisfies
`dist x₀ xₜ = t * dist x₀ x₁`, `dist xₜ x₁ = (1 - t) * dist x₀ x₁`, and for every `p : X`,
`dist p xₜ ^ 2 ≤ (1 - t) * dist p x₀ ^ 2 + t * dist p x₁ ^ 2 - t * (1 - t) * dist x₀ x₁ ^ 2`. -/
theorem catZero_comparison_principle {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
    {γ : ℝ → X} {x₀ x₁ : X} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (p : X) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x₀ (γ t) = t * dist x₀ x₁ ∧
      dist (γ t) x₁ = (1 - t) * dist x₀ x₁ ∧
      dist p (γ t) ^ 2 ≤
        (1 - t) * dist p x₀ ^ 2 + t * dist p x₁ ^ 2 - t * (1 - t) * dist x₀ x₁ ^ 2 :=
  ⟨hγ.dist_source_apply ht, hγ.dist_apply_target ht, hγ.dist_sq_le p ht⟩

end LocalGeodesicAndBusemann

/-! ### Section 2 (Theorem 2.2): Four-Point Reverse Comparison -/

section FourPointReverseComparison

/-- **Four-point reverse comparison**: in a global NPC pseudometric space
(`TauCeti.IsCATZeroSpace`), for any `x₀, x₁, y₀, y₁ ∈ X`, geodesic segment `γ` from `x₀` to
`x₁`, and `t ∈ [0, 1]`,
`dist (γ t) y₀ ^ 2 + dist (γ (1 - t)) y₁ ^ 2 ≤ dist x₀ y₀ ^ 2 + dist x₁ y₁ ^ 2 +
2 * t ^ 2 * dist x₀ x₁ ^ 2 + t * (dist y₀ y₁ ^ 2 - dist x₀ x₁ ^ 2) -
t * (dist y₀ y₁ - dist x₀ x₁) ^ 2`. -/
theorem four_point_reverse_comparison {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] {γ : ℝ → X} {x₀ x₁ : X} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁)
    (y₀ y₁ : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) y₀ ^ 2 + dist (γ (1 - t)) y₁ ^ 2 ≤
      dist x₀ y₀ ^ 2 + dist x₁ y₁ ^ 2 + 2 * t ^ 2 * dist x₀ x₁ ^ 2 +
        t * (dist y₀ y₁ ^ 2 - dist x₀ x₁ ^ 2) - t * (dist y₀ y₁ - dist x₀ x₁) ^ 2 :=
  hγ.dist_sq_add_dist_sq_reverse_le y₀ y₁ ht

/-- Non-vacuity witness for `four_point_reverse_comparison` on the curved hyperbolic plane
`HyperboloidSpace (EuclideanSpace ℝ (Fin 2))`. -/
theorem four_point_reverse_comparison_witness :
    let H := HyperboloidSpace (EuclideanSpace ℝ (Fin 2))
    let x₀ : H := HyperboloidSpace.origin
    let x₁ : H := HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![1, 0]))
    let y₀ : H := HyperboloidSpace.origin
    let y₁ : H := HyperboloidSpace.ofHyperboloid
      (TauCeti.Hyperboloid.parametrization (WithLp.toLp 2 ![0, 1]))
    ∃ γ : ℝ → H,
      TauCeti.IsGeodesicSegment γ x₀ x₁ ∧
      dist (γ (1 / 2)) y₀ ^ 2 + dist (γ (1 - 1 / 2)) y₁ ^ 2 ≤
        dist x₀ y₀ ^ 2 + dist x₁ y₁ ^ 2 + 2 * (1 / 2 : ℝ) ^ 2 * dist x₀ x₁ ^ 2 +
          (1 / 2 : ℝ) * (dist y₀ y₁ ^ 2 - dist x₀ x₁ ^ 2) -
          (1 / 2 : ℝ) * (dist y₀ y₁ - dist x₀ x₁) ^ 2 := by
  intro H x₀ x₁ y₀ y₁
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ x₁
  exact ⟨γ, hγ, four_point_reverse_comparison hγ y₀ y₁ ⟨by norm_num, by norm_num⟩⟩

end FourPointReverseComparison

end Papers.arxiv_2404_09400
