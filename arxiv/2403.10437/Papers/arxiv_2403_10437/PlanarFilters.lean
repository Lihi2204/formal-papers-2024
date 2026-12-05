module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, "Boundedness of some
   convolution-type operators on metric measure spaces", arXiv:2403.10437,
   https://arxiv.org/abs/2403.10437v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_10437.Defs
public import Papers.arxiv_2403_10437.AveragingBounds
public import Papers.arxiv_2403_10437.MetricConvBounds

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Planar Image-Processing Filters on Discrete and Continuous Grids

This module formalizes the discrete planar pixel grid
$\mathbb{Z}^2 \subseteq (\mathbb{R}^2, \|\cdot\|_\infty)$ with its $3 \times 3$ Gaussian
smoothing and signed Prewitt edge-detection filters alongside a continuous planar signed gradient
filter on $(\mathbb{R}^2, \|\cdot\|_\infty, \mathrm{volume})$, proved under standard Lean axioms.

## Main declarations

* `planarPixelGrid`, `PlanarPixelSpace`, `planarPixelMeasure`,
  `isMetricMeasure_planarPixelMeasure`, `hasEqualRadiusBesicovitch_planarPixelSpace`,
  `planarPixelMeasure_closedBall_one`, `gaussianPixelFilter`,
  `isClosedAdaptedFilter_gaussianPixelFilter`, `closedFilterConv_gaussianPixelFilter`,
  `prewittPixelFilter`, `posPart_ne_zero_and_negPart_ne_zero_prewittPixelFilter`,
  `isClosedAdaptedFilter_prewittPixelFilter`, and `closedFilterConv_prewittPixelFilter`.
* `planarGradientFilter`, `isTauAdditiveSigned_planarGradientFilter`,
  `isClosedAdaptedFilter_planarGradientFilter`, `planarGradientFilter_pos_halfspace`,
  `planarGradientFilter_neg_halfspace`, `planarGradientFilter_univ`,
  `planarGradientFilter_ne_zero`, `posPart_ne_zero_and_negPart_ne_zero_planarGradientFilter`, and
  `measurable_planarGradientFilter_apply`.

## Source correspondence

* Section 1 discrete planar pixel grid, $3 \times 3$ Gaussian filter, and signed Prewitt filter
  (`arXiv:2403.10437v1`): `PlanarPixelSpace`, `planarPixelMeasure_closedBall_one`,
  `gaussianPixelFilter`, `closedFilterConv_gaussianPixelFilter`, `prewittPixelFilter`,
  `closedFilterConv_prewittPixelFilter`.
* Theorem 2.12 (`\label{constantEbis}`, `arXiv:2403.10437v1`), discrete and continuous planar
  signed filter witnesses: `isClosedAdaptedFilter_gaussianPixelFilter`,
  `isClosedAdaptedFilter_prewittPixelFilter`, `isClosedAdaptedFilter_planarGradientFilter`,
  `measurable_planarGradientFilter_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10437

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma ofReal_max_add_ofReal_max_neg (a : ℝ) :
    ENNReal.ofReal (max a 0) + ENNReal.ofReal (max (-a) 0) = ENNReal.ofReal |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (by linarith), abs_of_nonneg ha, ENNReal.ofReal_zero, add_zero]
  · rw [max_eq_right ha.le, max_eq_left (by linarith), abs_of_neg ha, ENNReal.ofReal_zero, zero_add]

private lemma isFiniteMeasure_withDensity_bounded {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y) [IsFiniteMeasure μ₀] {f : Y → ℝ} {M : ℝ} (hf : ∀ y, f y ≤ M) :
    IsFiniteMeasure (μ₀.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hf y)).trans_lt ?_
  rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ Set.univ)

private lemma jordanDecomposition_signedDensity {Y : Type*} [MeasurableSpace Y]
    (μ₀ : Measure Y) [IsFiniteMeasure μ₀] {w : Y → ℝ} (hw : Measurable w) {M : ℝ}
    (hM : ∀ y, |w y| ≤ M) :
    let μp := μ₀.withDensity fun y ↦ ENNReal.ofReal (max (w y) 0)
    let μn := μ₀.withDensity fun y ↦ ENNReal.ofReal (max (-w y) 0)
    have _ : IsFiniteMeasure μp :=
      isFiniteMeasure_withDensity_bounded μ₀ fun y ↦ max_le ((le_abs_self _).trans (hM y))
        ((abs_nonneg _).trans (hM y))
    have _ : IsFiniteMeasure μn :=
      isFiniteMeasure_withDensity_bounded μ₀ fun y ↦ max_le ((neg_le_abs _).trans (hM y))
        ((abs_nonneg _).trans (hM y))
    let ν : SignedMeasure Y := μp.toSignedMeasure - μn.toSignedMeasure
    ν.toJordanDecomposition.posPart = μp ∧
      ν.toJordanDecomposition.negPart = μn ∧
      ν.totalVariation = μ₀.withDensity (fun y ↦ ENNReal.ofReal |w y|) ∧
      (∀ S : Set Y, MeasurableSet S → ν S = ∫ y in S, w y ∂μ₀) := by
  intro μp μn hfp hfn ν
  let zR : Y → ℝ := fun _ ↦ 0
  have hzR : Measurable zR := measurable_const
  let A : Set Y := {y : Y | w y ≤ 0}
  have hA : MeasurableSet A := measurableSet_le hw hzR
  have hpA : μp A = 0 := by
    rw [withDensity_apply _ hA]
    refine (setLIntegral_eq_zero_iff hA (ENNReal.measurable_ofReal.comp (hw.max hzR))).mpr
      (Eventually.of_forall fun y hy ↦ ?_)
    dsimp only [Function.comp_apply, zR]; change w y ≤ 0 at hy
    rw [max_eq_right hy, ENNReal.ofReal_zero]
  have hnAc : μn Aᶜ = 0 := by
    rw [withDensity_apply _ hA.compl]
    refine (setLIntegral_eq_zero_iff hA.compl
      (ENNReal.measurable_ofReal.comp (hw.neg.max hzR))).mpr
      (Eventually.of_forall fun y hy ↦ ?_)
    dsimp only [Function.comp_apply, Pi.neg_apply, zR]
    have hpos : 0 < w y := not_le.mp hy
    rw [max_eq_right (by linarith : -w y ≤ 0), ENNReal.ofReal_zero]
  let j : JordanDecomposition Y := ⟨μp, μn, ⟨A, hA, hpA, hnAc⟩⟩
  have hjd : ν.toJordanDecomposition = j := SignedMeasure.toJordanDecomposition_eq rfl
  have htv : ν.totalVariation = μ₀.withDensity (fun y ↦ ENNReal.ofReal |w y|) := by
    rw [SignedMeasure.totalVariation, hjd]
    ext S hS
    have hadd := lintegral_add_left (μ := μ₀.restrict S)
      (ENNReal.measurable_ofReal.comp (hw.max hzR)) (fun y ↦ ENNReal.ofReal (max (-w y) 0))
    dsimp only [Function.comp_apply, zR] at hadd
    rw [add_apply, withDensity_apply _ hS, withDensity_apply _ hS, withDensity_apply _ hS, ← hadd]
    exact lintegral_congr fun y ↦ ofReal_max_add_ofReal_max_neg (w y)
  have hw_int : Integrable w μ₀ :=
    Integrable.of_bound hw.aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hM y))
  have ofReal_max_zero : ∀ a : ℝ, ENNReal.ofReal (max a 0) = ENNReal.ofReal a := fun a ↦ by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_eq_zero.mpr h, ENNReal.ofReal_zero]
  have happly : ∀ S : Set Y, MeasurableSet S → ν S = ∫ y in S, w y ∂μ₀ := by
    intro S hS
    have heq := withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hw_int
    have hfp_eq : (fun y ↦ ENNReal.ofReal (max (w y) 0)) = fun y ↦ ENNReal.ofReal (w y) :=
      funext fun y ↦ ofReal_max_zero (w y)
    have hfn_eq : (fun y ↦ ENNReal.ofReal (max (-w y) 0)) = fun y ↦ ENNReal.ofReal (-w y) :=
      funext fun y ↦ ofReal_max_zero (-w y)
    have hν_eq : ν = μ₀.withDensityᵥ w := by
      rw [heq]; dsimp only [ν]
      congr 1
      · ext1 T hT; simp only [μp, hfp_eq, Measure.toSignedMeasure_apply_measurable hT]
      · ext1 T hT; simp only [μn, hfn_eq, Measure.toSignedMeasure_apply_measurable hT]
    rw [hν_eq, withDensityᵥ_apply hw_int hS]
  exact ⟨by rw [hjd], by rw [hjd], htv, happly⟩

/-! ### 2. Discrete planar pixel grid filters ($3 \times 3$ Gaussian and signed Prewitt) -/

/-- The planar integer pixel lattice $\mathbb{Z}^2 \subseteq \mathbb{R}^2$ inside
$(\mathrm{Fin}\,2 \to \mathbb{R}, \|\cdot\|_\infty)$. -/
def planarPixelGrid : Set (Fin 2 → ℝ) := {p | ∃ m n : ℤ, p 0 = m ∧ p 1 = n}

/-- Explicit unfolding of `planarPixelGrid`. -/
theorem planarPixelGrid_def :
    planarPixelGrid = {p : Fin 2 → ℝ | ∃ m n : ℤ, p 0 = m ∧ p 1 = n} := rfl

/-- Membership characterization for `planarPixelGrid`. -/
@[simp, grind =]
theorem mem_planarPixelGrid_iff {p : Fin 2 → ℝ} :
    p ∈ planarPixelGrid ↔ ∃ m n : ℤ, p 0 = m ∧ p 1 = n := Iff.rfl

/-- Subspace of $(\mathrm{Fin}\,2 \to \mathbb{R}, \|\cdot\|_\infty)$ consisting of integer-grid
pixels. -/
abbrev PlanarPixelSpace : Type := ↥planarPixelGrid

/-- Lattice constructor $(m, n) \in \mathbb{Z}^2$ in `PlanarPixelSpace`. -/
def planarPixel (m n : ℤ) : PlanarPixelSpace := ⟨![(m : ℝ), (n : ℝ)], m, n, rfl, rfl⟩

/-- Horizontal coordinate of `planarPixel m n`. -/
@[simp, grind =]
theorem coe_planarPixel_zero (m n : ℤ) : (planarPixel m n : Fin 2 → ℝ) 0 = m := rfl

/-- Vertical coordinate of `planarPixel m n`. -/
@[simp, grind =]
theorem coe_planarPixel_one (m n : ℤ) : (planarPixel m n : Fin 2 → ℝ) 1 = n := rfl

private lemma planarPixel_floor_zero (p : PlanarPixelSpace) : (⌊p.1 0⌋ : ℝ) = p.1 0 := by
  obtain ⟨m, _, hm, _⟩ := p.2; rw [hm, Int.floor_intCast]

private lemma planarPixel_floor_one (p : PlanarPixelSpace) : (⌊p.1 1⌋ : ℝ) = p.1 1 := by
  obtain ⟨_, n, _, hn⟩ := p.2; rw [hn, Int.floor_intCast]

private lemma planarPixel_eta (p : PlanarPixelSpace) : planarPixel ⌊p.1 0⌋ ⌊p.1 1⌋ = p := by
  ext i; fin_cases i
  · exact planarPixel_floor_zero p
  · exact planarPixel_floor_one p

private lemma dist_fin2_eq_max (u v : Fin 2 → ℝ) :
    dist u v = max |u 0 - v 0| |u 1 - v 1| := by
  refine le_antisymm ((dist_pi_le_iff (le_max_of_le_left (abs_nonneg _))).mpr fun i ↦ ?_)
    (max_le (by rw [← Real.dist_eq]; exact dist_le_pi_dist u v 0)
      (by rw [← Real.dist_eq]; exact dist_le_pi_dist u v 1))
  fin_cases i <;> rw [Real.dist_eq]
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma one_le_dist_planarPixel_of_ne {p q : PlanarPixelSpace} (hne : p ≠ q) :
    1 ≤ dist p q := by
  rw [Subtype.dist_eq, dist_fin2_eq_max]
  by_cases h0 : ⌊p.1 0⌋ = ⌊q.1 0⌋
  · have h1 : ⌊p.1 1⌋ ≠ ⌊q.1 1⌋ := fun h1 ↦
      hne (by rw [← planarPixel_eta p, ← planarPixel_eta q, h0, h1])
    refine le_trans ?_ (le_max_right _ _)
    rw [← planarPixel_floor_one p, ← planarPixel_floor_one q]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h1)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← planarPixel_floor_zero p, ← planarPixel_floor_zero q]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h0)

/-- `PlanarPixelSpace` carries the discrete topology. -/
instance instDiscreteTopologyPlanarPixelSpace : DiscreteTopology PlanarPixelSpace := by
  rw [discreteTopology_iff_isOpen_singleton]; intro p
  have hball : Metric.ball p (1 / 2 : ℝ) = {p} := by
    ext q; simp only [Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, fun hq ↦ by rw [hq, dist_self]; norm_num⟩
    by_contra hne; linarith [one_le_dist_planarPixel_of_ne hne]
  rw [← hball]; exact Metric.isOpen_ball

/-- `PlanarPixelSpace` is countable. -/
instance instCountablePlanarPixelSpace : Countable PlanarPixelSpace :=
  Function.Surjective.countable (f := fun z : ℤ × ℤ ↦ planarPixel z.1 z.2) fun p ↦
    ⟨(⌊p.1 0⌋, ⌊p.1 1⌋), planarPixel_eta p⟩

/-- `PlanarPixelSpace` is separable. -/
instance instSeparableSpacePlanarPixelSpace : SeparableSpace PlanarPixelSpace :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Counting measure on `PlanarPixelSpace`. -/
noncomputable def planarPixelMeasure : Measure PlanarPixelSpace := Measure.count

/-- Explicit unfolding of `planarPixelMeasure`. -/
theorem planarPixelMeasure_def : planarPixelMeasure = Measure.count := rfl

private lemma finite_closedBall_planarPixelSpace (x : PlanarPixelSpace) (R : ℝ) :
    (Metric.closedBall x R).Finite := by
  let N : ℤ := ⌈max R 0⌉₊
  let box : Finset (ℤ × ℤ) :=
    Finset.Icc (⌊x.1 0⌋ - N) (⌊x.1 0⌋ + N) ×ˢ Finset.Icc (⌊x.1 1⌋ - N) (⌊x.1 1⌋ + N)
  refine ((box.image fun z : ℤ × ℤ ↦ planarPixel z.1 z.2).finite_toSet).subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_fin2_eq_max] at hy
  have hNR : R ≤ (N : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
  have h0_int : |⌊y.1 0⌋ - ⌊x.1 0⌋| ≤ N := by
    exact_mod_cast (by rw [planarPixel_floor_zero y, planarPixel_floor_zero x]; exact
      ((le_max_left _ _).trans hy).trans hNR : |(⌊y.1 0⌋ : ℝ) - (⌊x.1 0⌋ : ℝ)| ≤ (N : ℝ))
  have h1_int : |⌊y.1 1⌋ - ⌊x.1 1⌋| ≤ N := by
    exact_mod_cast (by rw [planarPixel_floor_one y, planarPixel_floor_one x]; exact
      ((le_max_right _ _).trans hy).trans hNR : |(⌊y.1 1⌋ : ℝ) - (⌊x.1 1⌋ : ℝ)| ≤ (N : ℝ))
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0_int; obtain ⟨h1l, h1u⟩ := abs_le.mp h1_int
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(⌊y.1 0⌋, ⌊y.1 1⌋), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, planarPixel_eta y⟩

/-- `(PlanarPixelSpace, planarPixelMeasure)` is a metric measure space. -/
theorem isMetricMeasure_planarPixelMeasure : IsMetricMeasure planarPixelMeasure := by
  refine ⟨inferInstance, IsTauAdditive.of_separableSpace planarPixelMeasure, fun s _ hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · have hsub : s ⊆ Metric.closedBall x₀ (Metric.diam s + 1) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact (Metric.dist_le_diam_of_mem hs hx₀ hy).trans (by linarith)
    have hfin := (finite_closedBall_planarPixelSpace x₀ (Metric.diam s + 1)).subset hsub
    rw [planarPixelMeasure_def, Measure.count_apply_finite s hfin]; exact ENNReal.natCast_lt_top _

/-- `PlanarPixelSpace` satisfies the equal-radius Besicovitch intersection property with constant
$4$. -/
theorem hasEqualRadiusBesicovitch_planarPixelSpace :
    HasEqualRadiusBesicovitch PlanarPixelSpace 4 :=
  hasEqualRadiusBesicovitch_plane_linf.subtype planarPixelGrid

private def pixelOffsets3 : Finset ℤ := {-1, 0, 1}
private lemma card_pixelOffsets3 : pixelOffsets3.card = 3 := by decide

private lemma mem_pixelOffsets3_iff {d : ℤ} : d ∈ pixelOffsets3 ↔ |d| ≤ 1 := by
  simp only [pixelOffsets3, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro (rfl | rfl | rfl) <;> norm_num, fun h ↦ ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp h; omega

private noncomputable def closedBallOneEquiv (x : PlanarPixelSpace) :
    ↥pixelOffsets3 × ↥pixelOffsets3 ≃ ↥(Metric.closedBall x 1) where
  toFun p := ⟨planarPixel (⌊x.1 0⌋ + p.1.1) (⌊x.1 1⌋ + p.2.1), by
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_fin2_eq_max,
      coe_planarPixel_zero, coe_planarPixel_one]
    have h0 : |((⌊x.1 0⌋ + p.1.1 : ℤ) : ℝ) - x.1 0| ≤ 1 := by
      have hp0 := mem_pixelOffsets3_iff.mp p.1.2
      push_cast; rw [planarPixel_floor_zero x, add_sub_cancel_left]; exact_mod_cast hp0
    have h1 : |((⌊x.1 1⌋ + p.2.1 : ℤ) : ℝ) - x.1 1| ≤ 1 := by
      have hp1 := mem_pixelOffsets3_iff.mp p.2.2
      push_cast; rw [planarPixel_floor_one x, add_sub_cancel_left]; exact_mod_cast hp1
    exact max_le h0 h1⟩
  invFun y :=
    ⟨⟨⌊y.1.1 0⌋ - ⌊x.1 0⌋, mem_pixelOffsets3_iff.mpr (by
        have hy := Metric.mem_closedBall.mp y.2; rw [Subtype.dist_eq, dist_fin2_eq_max] at hy
        exact_mod_cast (by rw [planarPixel_floor_zero y.1, planarPixel_floor_zero x]; exact
          (le_max_left _ _).trans hy : |(⌊y.1.1 0⌋ : ℝ) - (⌊x.1 0⌋ : ℝ)| ≤ 1))⟩,
     ⟨⌊y.1.1 1⌋ - ⌊x.1 1⌋, mem_pixelOffsets3_iff.mpr (by
        have hy := Metric.mem_closedBall.mp y.2; rw [Subtype.dist_eq, dist_fin2_eq_max] at hy
        exact_mod_cast (by rw [planarPixel_floor_one y.1, planarPixel_floor_one x]; exact
          (le_max_right _ _).trans hy : |(⌊y.1.1 1⌋ : ℝ) - (⌊x.1 1⌋ : ℝ)| ≤ 1))⟩⟩
  left_inv p := by ext <;> simp [coe_planarPixel_zero, coe_planarPixel_one]
  right_inv y := by
    apply Subtype.ext; dsimp only; rw [add_sub_cancel, add_sub_cancel]; exact planarPixel_eta y.1

/-- Every unit closed ball in `PlanarPixelSpace` is the $3 \times 3$ pixel square centered at $x$
and has counting measure $9$. -/
theorem planarPixelMeasure_closedBall_one (x : PlanarPixelSpace) :
    planarPixelMeasure (Metric.closedBall x 1) = 9 := by
  let e := closedBallOneEquiv x
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ e
  have hcard : Fintype.card ↥(Metric.closedBall x 1) = 9 := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, card_pixelOffsets3]
  have hfin : (Metric.closedBall x 1).Finite := Set.toFinite _
  rw [planarPixelMeasure_def, Measure.count_apply_finite _ hfin, Set.Finite.card_toFinset, hcard]
  norm_num

/-- One-dimensional binomial stencil weight $w(-1) = 1$, $w(0) = 2$, $w(1) = 1$, and $0$
elsewhere. -/
noncomputable def gaussianAxisWeight (t : ℝ) : ℝ :=
  if t = 0 then 2 else if t = -1 ∨ t = 1 then 1 else 0

/-- Evaluation of `gaussianAxisWeight` at $-1$. -/
@[simp, grind =]
theorem gaussianAxisWeight_neg_one : gaussianAxisWeight (-1) = 1 := by
  norm_num [gaussianAxisWeight]

/-- Evaluation of `gaussianAxisWeight` at $0$. -/
@[simp, grind =]
theorem gaussianAxisWeight_zero : gaussianAxisWeight 0 = 2 := by
  norm_num [gaussianAxisWeight]

/-- Evaluation of `gaussianAxisWeight` at $1$. -/
@[simp, grind =]
theorem gaussianAxisWeight_one : gaussianAxisWeight 1 = 1 := by
  norm_num [gaussianAxisWeight]

private lemma gaussianAxisWeight_nonneg (t : ℝ) : 0 ≤ gaussianAxisWeight t := by
  unfold gaussianAxisWeight; split_ifs <;> norm_num

private lemma gaussianAxisWeight_le_two (t : ℝ) : gaussianAxisWeight t ≤ 2 := by
  unfold gaussianAxisWeight; split_ifs <;> norm_num

private lemma sum_gaussianAxisWeight_pixelOffsets3 :
    ∑ d ∈ pixelOffsets3, gaussianAxisWeight (d : ℝ) = 4 := by
  simp only [pixelOffsets3, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    Int.cast_neg, Int.cast_one, Int.cast_zero,
    gaussianAxisWeight_neg_one, gaussianAxisWeight_zero, gaussianAxisWeight_one]
  norm_num

/-- Two-dimensional $3 \times 3$ Gaussian smoothing weight
$\frac{1}{16} w(y_0 - x_0) w(y_1 - x_1)$, corresponding to the stencil
$\frac{1}{16}\begin{pmatrix} 1 & 2 & 1 \\ 2 & 4 & 2 \\ 1 & 2 & 1 \end{pmatrix}$. -/
noncomputable def gaussianPixelWeight (x y : PlanarPixelSpace) : ℝ :=
  (1 / 16 : ℝ) * gaussianAxisWeight (y.1 0 - x.1 0) * gaussianAxisWeight (y.1 1 - x.1 1)

/-- Pointwise unfolding of `gaussianPixelWeight`. -/
@[simp, grind =]
theorem gaussianPixelWeight_apply (x y : PlanarPixelSpace) :
    gaussianPixelWeight x y =
      (1 / 16 : ℝ) * gaussianAxisWeight (y.1 0 - x.1 0) * gaussianAxisWeight (y.1 1 - x.1 1) := rfl

private lemma gaussianPixelWeight_nonneg (x y : PlanarPixelSpace) : 0 ≤ gaussianPixelWeight x y :=
  mul_nonneg (mul_nonneg (by norm_num) (gaussianAxisWeight_nonneg _)) (gaussianAxisWeight_nonneg _)

private lemma gaussianPixelWeight_le_quarter (x y : PlanarPixelSpace) :
    gaussianPixelWeight x y ≤ 1 / 4 := by
  rw [gaussianPixelWeight_apply]
  nlinarith [gaussianAxisWeight_le_two (y.1 0 - x.1 0), gaussianAxisWeight_le_two (y.1 1 - x.1 1),
    gaussianAxisWeight_nonneg (y.1 0 - x.1 0), gaussianAxisWeight_nonneg (y.1 1 - x.1 1)]

private lemma isFiniteMeasure_count_closedBall_pixel (x : PlanarPixelSpace) :
    IsFiniteMeasure (Measure.count : Measure ↥(Metric.closedBall x 1)) := by
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ (closedBallOneEquiv x)
  infer_instance

/-- The $3 \times 3$ Gaussian smoothing filter (`r = 1`) on `PlanarPixelSpace` with weights
$\frac{1}{16} w(y_0 - x_0) w(y_1 - x_1)$. -/
noncomputable def gaussianPixelFilter (x : PlanarPixelSpace) :
    SignedMeasure ↥(Metric.closedBall x 1) :=
  have _ : IsFiniteMeasure
      ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
        ENNReal.ofReal (gaussianPixelWeight x y.1)) := by
    let _ := isFiniteMeasure_count_closedBall_pixel x
    exact isFiniteMeasure_withDensity_bounded Measure.count fun y ↦
      gaussianPixelWeight_le_quarter x y.1
  ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
    ENNReal.ofReal (gaussianPixelWeight x y.1)).toSignedMeasure

/-- Every measure in `gaussianPixelFilter` is $\tau$-additive. -/
theorem isTauAdditiveSigned_gaussianPixelFilter (x : PlanarPixelSpace) :
    IsTauAdditiveSigned (gaussianPixelFilter x) :=
  IsTauAdditive.of_separableSpace (gaussianPixelFilter x).totalVariation

private lemma count_preimage_closedBall_pixel (x : PlanarPixelSpace) (S : Set PlanarPixelSpace) :
    (Measure.count : Measure ↥(Metric.closedBall x 1))
        ((Subtype.val : ↥(Metric.closedBall x 1) → PlanarPixelSpace) ⁻¹' S) =
      planarPixelMeasure (S ∩ Metric.closedBall x 1) := by
  rw [planarPixelMeasure_def, Measure.count_apply (isOpen_discrete _).measurableSet,
    Measure.count_apply (isOpen_discrete _).measurableSet,
    ← Function.Injective.encard_image Subtype.val_injective,
    image_preimage_eq_inter_range, Subtype.range_coe]

/-- `gaussianPixelFilter` is adapted to `planarPixelMeasure` at radius $1$ with constant $1/4$. -/
theorem isClosedAdaptedFilter_gaussianPixelFilter :
    IsClosedAdaptedFilter planarPixelMeasure 1 gaussianPixelFilter (1 / 4) := by
  refine ⟨by norm_num, fun x y s _ _ ↦ ?_⟩
  let _ := isFiniteMeasure_count_closedBall_pixel x
  let μG : Measure ↥(Metric.closedBall x 1) :=
    Measure.count.withDensity fun z ↦ ENNReal.ofReal (gaussianPixelWeight x z.1)
  have _ : IsFiniteMeasure μG :=
    isFiniteMeasure_withDensity_bounded Measure.count fun z ↦ gaussianPixelWeight_le_quarter x z.1
  let j : JordanDecomposition ↥(Metric.closedBall x 1) :=
    ⟨μG, 0, Measure.MutuallySingular.zero_right⟩
  have hj : gaussianPixelFilter x = j.toSignedMeasure := by
    ext1 T hT; simp [gaussianPixelFilter, JordanDecomposition.toSignedMeasure, j, μG, hT]
  have htv : (gaussianPixelFilter x).totalVariation = μG := by
    rw [SignedMeasure.totalVariation, SignedMeasure.toJordanDecomposition_eq hj]; simp [j]
  let S : Set ↥(Metric.closedBall x 1) :=
    (Subtype.val : ↥(Metric.closedBall x 1) → PlanarPixelSpace) ⁻¹' Metric.closedBall y s
  rw [htv, withDensity_apply _ (isOpen_discrete S).measurableSet]
  calc
    ∫⁻ z in S, ENNReal.ofReal (gaussianPixelWeight x z.1) ∂Measure.count
      ≤ ∫⁻ _z in S, ENNReal.ofReal (1 / 4) ∂Measure.count :=
        setLIntegral_mono measurable_const fun z _ ↦
          ENNReal.ofReal_le_ofReal (gaussianPixelWeight_le_quarter x z.1)
    _ = ENNReal.ofReal (1 / 4) * Measure.count S := setLIntegral_const S _
    _ = ENNReal.ofReal (1 / 4) *
          planarPixelMeasure (Metric.closedBall y s ∩ Metric.closedBall x 1) := by
        rw [count_preimage_closedBall_pixel]

/-- Kernel measurability for `gaussianPixelFilter` on `PlanarPixelSpace`. -/
theorem measurable_gaussianPixelFilter_kernel :
    ∀ A : Set PlanarPixelSpace, MeasurableSet A →
      Measurable (fun x : PlanarPixelSpace ↦
        gaussianPixelFilter x
          ((Subtype.val : ↥(Metric.closedBall x 1) → PlanarPixelSpace) ⁻¹' A)) :=
  fun _ _ ↦ continuous_of_discreteTopology.measurable

/-- Explicit $3 \times 3$ Hadamard sum formula for closed-ball filter convolution with
`gaussianPixelFilter`. -/
theorem closedFilterConv_gaussianPixelFilter (g : PlanarPixelSpace → ℝ) (x : PlanarPixelSpace) :
    closedFilterConv g gaussianPixelFilter x =
      ∑ d₀ ∈ ({-1, 0, 1} : Finset ℤ), ∑ d₁ ∈ ({-1, 0, 1} : Finset ℤ),
        gaussianPixelWeight x (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁)) *
          g (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁)) := by
  let _ := isFiniteMeasure_count_closedBall_pixel x
  have _ : IsFiniteMeasure
      ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
        ENNReal.ofReal (gaussianPixelWeight x y.1)) :=
    isFiniteMeasure_withDensity_bounded Measure.count fun y ↦ gaussianPixelWeight_le_quarter x y.1
  let e := closedBallOneEquiv x
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ e
  rw [closedFilterConv_apply, gaussianPixelFilter, VectorMeasure.integral_mul_toSignedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀
      continuous_of_discreteTopology.measurable.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype Integrable.of_finite, ← e.sum_comp]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have h1 : ∀ y : ↥(Metric.closedBall x 1),
      (ENNReal.ofReal (gaussianPixelWeight x y.1)).toReal = gaussianPixelWeight x y.1 :=
    fun y ↦ ENNReal.toReal_ofReal (gaussianPixelWeight_nonneg x y.1)
  simp_rw [h1]; rw [Fintype.sum_prod_type]
  change (∑ d₀ : ↥pixelOffsets3, ∑ d₁ : ↥pixelOffsets3,
      gaussianPixelWeight x (planarPixel (⌊x.1 0⌋ + d₀.1) (⌊x.1 1⌋ + d₁.1)) *
        g (planarPixel (⌊x.1 0⌋ + d₀.1) (⌊x.1 1⌋ + d₁.1))) =
    ∑ d₀ ∈ pixelOffsets3, ∑ d₁ ∈ pixelOffsets3, _
  rw [← Finset.sum_coe_sort pixelOffsets3 (fun d₀ ↦ ∑ d₁ ∈ pixelOffsets3,
    gaussianPixelWeight x (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁)) *
      g (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁)))]
  refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
  rw [Finset.sum_coe_sort pixelOffsets3 (fun d₁ ↦
    gaussianPixelWeight x (planarPixel (⌊x.1 0⌋ + d₀.1) (⌊x.1 1⌋ + d₁)) *
      g (planarPixel (⌊x.1 0⌋ + d₀.1) (⌊x.1 1⌋ + d₁)))]

/-- Total mass of `gaussianPixelFilter x` on $B^{cl}(x, 1)$ equals $1$. -/
theorem gaussianPixelFilter_univ (x : PlanarPixelSpace) :
    gaussianPixelFilter x Set.univ = 1 := by
  let _ := isFiniteMeasure_count_closedBall_pixel x
  have _ : IsFiniteMeasure
      ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
        ENNReal.ofReal (gaussianPixelWeight x y.1)) :=
    isFiniteMeasure_withDensity_bounded Measure.count fun y ↦ gaussianPixelWeight_le_quarter x y.1
  have hconv := closedFilterConv_gaussianPixelFilter (fun _ ↦ (1 : ℝ)) x
  rw [closedFilterConv_apply, gaussianPixelFilter, VectorMeasure.integral_mul_toSignedMeasure,
    integral_const, smul_eq_mul, mul_one,
    ← Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at hconv
  change gaussianPixelFilter x Set.univ = _ at hconv; rw [hconv]
  have hterm : ∀ d₀ d₁ : ℤ,
      gaussianPixelWeight x (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁)) * 1 =
        (1 / 16 : ℝ) * (gaussianAxisWeight (d₀ : ℝ) * gaussianAxisWeight (d₁ : ℝ)) := fun d₀ d₁ ↦ by
    rw [mul_one, gaussianPixelWeight_apply, coe_planarPixel_zero, coe_planarPixel_one]
    have h0 : ((⌊x.1 0⌋ + d₀ : ℤ) : ℝ) - x.1 0 = (d₀ : ℝ) := by
      push_cast; rw [planarPixel_floor_zero x]; ring
    have h1 : ((⌊x.1 1⌋ + d₁ : ℤ) : ℝ) - x.1 1 = (d₁ : ℝ) := by
      push_cast; rw [planarPixel_floor_one x]; ring
    rw [h0, h1, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  change (1 / 16 : ℝ) * ((∑ d₀ ∈ pixelOffsets3, gaussianAxisWeight (d₀ : ℝ)) *
    (∑ d₁ ∈ pixelOffsets3, gaussianAxisWeight (d₁ : ℝ))) = 1
  rw [sum_gaussianAxisWeight_pixelOffsets3]; norm_num

private lemma abs_prewitt_offset_le_one (x : PlanarPixelSpace) (y : ↥(Metric.closedBall x 1)) :
    |y.1.1 0 - x.1 0| ≤ 1 := by
  have hy := Metric.mem_closedBall.mp y.2; rw [Subtype.dist_eq, dist_fin2_eq_max] at hy
  exact (le_max_left _ _).trans hy

/-- The $3 \times 3$ signed Prewitt horizontal edge-detection filter (`r = 1`) on
`PlanarPixelSpace` with weights $y_0 - x_0 \in \{-1, 0, 1\}$, matching the stencil
$\begin{pmatrix} -1 & 0 & 1 \\ -1 & 0 & 1 \\ -1 & 0 & 1 \end{pmatrix}$. -/
noncomputable def prewittPixelFilter (x : PlanarPixelSpace) :
    SignedMeasure ↥(Metric.closedBall x 1) :=
  have _ : IsFiniteMeasure
      ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
        ENNReal.ofReal (max (y.1.1 0 - x.1 0) 0)) := by
    let _ := isFiniteMeasure_count_closedBall_pixel x
    exact isFiniteMeasure_withDensity_bounded Measure.count fun y ↦
      max_le ((le_abs_self _).trans (abs_prewitt_offset_le_one x y)) zero_le_one
  have _ : IsFiniteMeasure
      ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
        ENNReal.ofReal (max (-(y.1.1 0 - x.1 0)) 0)) := by
    let _ := isFiniteMeasure_count_closedBall_pixel x
    exact isFiniteMeasure_withDensity_bounded Measure.count fun y ↦
      max_le ((neg_le_abs _).trans (abs_prewitt_offset_le_one x y)) zero_le_one
  ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
      ENNReal.ofReal (max (y.1.1 0 - x.1 0) 0)).toSignedMeasure -
    ((Measure.count : Measure ↥(Metric.closedBall x 1)).withDensity fun y ↦
      ENNReal.ofReal (max (-(y.1.1 0 - x.1 0)) 0)).toSignedMeasure

/-- Every measure in `prewittPixelFilter` is $\tau$-additive. -/
theorem isTauAdditiveSigned_prewittPixelFilter (x : PlanarPixelSpace) :
    IsTauAdditiveSigned (prewittPixelFilter x) :=
  IsTauAdditive.of_separableSpace (prewittPixelFilter x).totalVariation

private lemma count_withDensity_ne_zero_of_point {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] [MeasurableSpace Y] [BorelSpace Y] {f : Y → ℝ} (y₀ : Y) (hy₀ : 1 ≤ f y₀) :
    (Measure.count : Measure Y).withDensity (fun y ↦ ENNReal.ofReal (f y)) ≠ 0 := by
  intro h0
  have h1 : (1 : ℝ≥0∞) ≤
      ((Measure.count : Measure Y).withDensity fun y ↦ ENNReal.ofReal (f y)) {y₀} := by
    rw [withDensity_apply _ (isOpen_discrete {y₀}).measurableSet]
    calc
      (1 : ℝ≥0∞) = 1 * Measure.count ({y₀} : Set Y) := by simp
      _ = ∫⁻ _z in ({y₀} : Set Y), 1 ∂Measure.count := (setLIntegral_const _ 1).symm
      _ ≤ ∫⁻ z in ({y₀} : Set Y), ENNReal.ofReal (f z) ∂Measure.count :=
        setLIntegral_mono continuous_of_discreteTopology.measurable fun z hz ↦ by
          rw [mem_singleton_iff.mp hz, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy₀
  simp [h0] at h1

/-- `prewittPixelFilter` is genuinely signed at every pixel $x$: both the positive and negative
parts of its Jordan decomposition are nonzero. -/
theorem posPart_ne_zero_and_negPart_ne_zero_prewittPixelFilter (x : PlanarPixelSpace) :
    (prewittPixelFilter x).toJordanDecomposition.posPart ≠ 0 ∧
      (prewittPixelFilter x).toJordanDecomposition.negPart ≠ 0 := by
  let _ := isFiniteMeasure_count_closedBall_pixel x
  obtain ⟨hpos, hneg, _, _⟩ := jordanDecomposition_signedDensity
    (Measure.count : Measure ↥(Metric.closedBall x 1)) continuous_of_discreteTopology.measurable
    (abs_prewitt_offset_le_one x)
  change (prewittPixelFilter x).toJordanDecomposition.posPart = _ at hpos
  change (prewittPixelFilter x).toJordanDecomposition.negPart = _ at hneg
  rw [hpos, hneg]
  refine ⟨count_withDensity_ne_zero_of_point
      (closedBallOneEquiv x (⟨1, by decide⟩, ⟨0, by decide⟩)) ?_,
    count_withDensity_ne_zero_of_point
      (closedBallOneEquiv x (⟨-1, by decide⟩, ⟨0, by decide⟩)) ?_⟩
  · have hval : ((⌊x.1 0⌋ + 1 : ℤ) : ℝ) - x.1 0 = 1 := by
      push_cast; rw [planarPixel_floor_zero x]; ring
    exact le_trans (by change (1 : ℝ) ≤ ((⌊x.1 0⌋ + 1 : ℤ) : ℝ) - x.1 0; linarith)
      (le_max_left _ _)
  · have hval : ((⌊x.1 0⌋ + (-1 : ℤ) : ℤ) : ℝ) - x.1 0 = -1 := by
      push_cast; rw [planarPixel_floor_zero x]; ring
    exact le_trans (by change (1 : ℝ) ≤ -(((⌊x.1 0⌋ + (-1 : ℤ) : ℤ) : ℝ) - x.1 0); linarith)
      (le_max_left _ _)

/-- `prewittPixelFilter` is adapted to `planarPixelMeasure` at radius $1$ with constant $1$. -/
theorem isClosedAdaptedFilter_prewittPixelFilter :
    IsClosedAdaptedFilter planarPixelMeasure 1 prewittPixelFilter 1 := by
  refine ⟨zero_le_one, fun x y s _ _ ↦ ?_⟩
  let _ := isFiniteMeasure_count_closedBall_pixel x
  obtain ⟨_, _, htv, _⟩ := jordanDecomposition_signedDensity
    (Measure.count : Measure ↥(Metric.closedBall x 1)) continuous_of_discreteTopology.measurable
    (abs_prewitt_offset_le_one x)
  change (prewittPixelFilter x).totalVariation = _ at htv
  let S : Set ↥(Metric.closedBall x 1) :=
    (Subtype.val : ↥(Metric.closedBall x 1) → PlanarPixelSpace) ⁻¹' Metric.closedBall y s
  rw [htv, withDensity_apply _ (isOpen_discrete S).measurableSet]
  calc
    ∫⁻ z in S, ENNReal.ofReal |z.1.1 0 - x.1 0| ∂Measure.count
      ≤ ∫⁻ _z in S, ENNReal.ofReal 1 ∂Measure.count :=
        setLIntegral_mono measurable_const fun z _ ↦
          ENNReal.ofReal_le_ofReal (abs_prewitt_offset_le_one x z)
    _ = ENNReal.ofReal 1 * Measure.count S := setLIntegral_const S _
    _ = ENNReal.ofReal 1 *
          planarPixelMeasure (Metric.closedBall y s ∩ Metric.closedBall x 1) := by
        rw [count_preimage_closedBall_pixel]

/-- Kernel measurability for `prewittPixelFilter` on `PlanarPixelSpace`. -/
theorem measurable_prewittPixelFilter_kernel :
    ∀ A : Set PlanarPixelSpace, MeasurableSet A →
      Measurable (fun x : PlanarPixelSpace ↦
        prewittPixelFilter x
          ((Subtype.val : ↥(Metric.closedBall x 1) → PlanarPixelSpace) ⁻¹' A)) :=
  fun _ _ ↦ continuous_of_discreteTopology.measurable

/-- Explicit $3 \times 3$ horizontal Prewitt difference formula for closed-ball filter convolution
with `prewittPixelFilter`. -/
theorem closedFilterConv_prewittPixelFilter (g : PlanarPixelSpace → ℝ) (x : PlanarPixelSpace) :
    closedFilterConv g prewittPixelFilter x =
      ∑ d₁ ∈ ({-1, 0, 1} : Finset ℤ),
        (g (planarPixel (⌊x.1 0⌋ + 1) (⌊x.1 1⌋ + d₁)) -
          g (planarPixel (⌊x.1 0⌋ - 1) (⌊x.1 1⌋ + d₁))) := by
  let _ := isFiniteMeasure_count_closedBall_pixel x
  let e := closedBallOneEquiv x
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ e
  obtain ⟨hpos, hneg, _, _⟩ := jordanDecomposition_signedDensity
    (Measure.count : Measure ↥(Metric.closedBall x 1)) continuous_of_discreteTopology.measurable
    (abs_prewitt_offset_le_one x)
  change (prewittPixelFilter x).toJordanDecomposition.posPart = _ at hpos
  change (prewittPixelFilter x).toJordanDecomposition.negPart = _ at hneg
  rw [closedFilterConv_eq_sub _ _ Integrable.of_finite, hpos, hneg,
    integral_withDensity_eq_integral_toReal_smul₀
      continuous_of_discreteTopology.measurable.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀
      continuous_of_discreteTopology.measurable.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite,
    ← e.sum_comp, ← e.sum_comp, ← Finset.sum_sub_distrib]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hdiff : ∀ p : ↥pixelOffsets3 × ↥pixelOffsets3,
      (ENNReal.ofReal (max ((e p).1.1 0 - x.1 0) 0)).toReal * g (e p).1 -
        (ENNReal.ofReal (max (-((e p).1.1 0 - x.1 0)) 0)).toReal * g (e p).1 =
        (p.1.1 : ℝ) * g (planarPixel (⌊x.1 0⌋ + p.1.1) (⌊x.1 1⌋ + p.2.1)) := fun p ↦ by
    have h0 : (e p).1.1 0 - x.1 0 = (p.1.1 : ℝ) := by
      change ((⌊x.1 0⌋ + p.1.1 : ℤ) : ℝ) - x.1 0 = (p.1.1 : ℝ)
      push_cast; rw [planarPixel_floor_zero x]; ring
    have he1 : (e p).1 = planarPixel (⌊x.1 0⌋ + p.1.1) (⌊x.1 1⌋ + p.2.1) := rfl
    rw [h0, he1, ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _), ← sub_mul]
    congr 1; rcases le_or_gt 0 (p.1.1 : ℝ) with hp0 | hp0
    · rw [max_eq_left hp0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hp0.le, max_eq_left (by linarith)]; ring
  simp_rw [hdiff]; rw [Fintype.sum_prod_type_right]
  change (∑ d₁ : ↥pixelOffsets3, ∑ d₀ : ↥pixelOffsets3,
      (d₀.1 : ℝ) * g (planarPixel (⌊x.1 0⌋ + d₀.1) (⌊x.1 1⌋ + d₁.1))) = ∑ d₁ ∈ pixelOffsets3, _
  rw [← Finset.sum_coe_sort pixelOffsets3 (fun d₁ ↦
    g (planarPixel (⌊x.1 0⌋ + 1) (⌊x.1 1⌋ + d₁)) -
      g (planarPixel (⌊x.1 0⌋ - 1) (⌊x.1 1⌋ + d₁)))]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.sum_coe_sort pixelOffsets3 (fun d₀ ↦
    (d₀ : ℝ) * g (planarPixel (⌊x.1 0⌋ + d₀) (⌊x.1 1⌋ + d₁.1)))]
  simp only [pixelOffsets3, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  push_cast; ring_nf

/-- Total mass of `prewittPixelFilter x` on $B^{cl}(x, 1)$ vanishes by horizontal antisymmetry. -/
theorem prewittPixelFilter_univ (x : PlanarPixelSpace) :
    prewittPixelFilter x Set.univ = 0 := by
  have _ : Fintype ↥(Metric.closedBall x 1) := Fintype.ofEquiv _ (closedBallOneEquiv x)
  have hconv := closedFilterConv_prewittPixelFilter (fun _ ↦ (1 : ℝ)) x
  rw [closedFilterConv_eq_sub _ _ Integrable.of_finite] at hconv
  have hp_eq : ∫ _y : ↥(Metric.closedBall x 1), (1 : ℝ)
      ∂(prewittPixelFilter x).toJordanDecomposition.posPart -
      ∫ _y : ↥(Metric.closedBall x 1), (1 : ℝ)
      ∂(prewittPixelFilter x).toJordanDecomposition.negPart =
      prewittPixelFilter x Set.univ := by
    conv_rhs => rw [← (prewittPixelFilter x).toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
    simp
  rw [← hp_eq, hconv]; simp

/-! ### 3. Continuous planar signed gradient filter on
$(\mathbb{R}^2, \|\cdot\|_\infty, \mathrm{volume})$ -/

private lemma isFiniteMeasure_comap_closedBall_plane (r : ℝ) (x : Fin 2 → ℝ) :
    IsFiniteMeasure
      ((volume : Measure (Fin 2 → ℝ)).comap
        (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
    image_univ, Subtype.range_coe]
  exact isBoundedFiniteMeasure_iff_closedBall.mp
    (isMetricMeasure_volume_pi_fin 2).isBoundedFiniteMeasure x r

private lemma abs_coord_zero_sub_le_max (r : ℝ) (x : Fin 2 → ℝ)
    (y : ↥(Metric.closedBall x r)) : |y.1 0 - x 0| ≤ max r 0 := by
  have hy := Metric.mem_closedBall.mp y.2; rw [dist_fin2_eq_max] at hy
  exact ((le_max_left _ _).trans hy).trans (le_max_left r 0)

/-- Continuous planar signed gradient filter $d\mu_{x, r}(y) = (y_0 - x_0)\,dy$ on the closed
$\ell_\infty$ ball $B^{cl}(x, r) \subseteq \mathbb{R}^2$ (`Fin 2 → ℝ`), defined as the difference
of the positive and negative density measures with respect to restricted Lebesgue measure. -/
noncomputable def planarGradientFilter (r : ℝ) (x : Fin 2 → ℝ) :
    SignedMeasure ↥(Metric.closedBall x r) :=
  have _ : IsFiniteMeasure
      (((volume : Measure (Fin 2 → ℝ)).comap
          (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)).withDensity fun y ↦
        ENNReal.ofReal (max (y.1 0 - x 0) 0)) := by
    let _ := isFiniteMeasure_comap_closedBall_plane r x
    exact isFiniteMeasure_withDensity_bounded _ fun y ↦
      max_le ((le_abs_self _).trans (abs_coord_zero_sub_le_max r x y)) (le_max_right r 0)
  have _ : IsFiniteMeasure
      (((volume : Measure (Fin 2 → ℝ)).comap
          (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)).withDensity fun y ↦
        ENNReal.ofReal (max (-(y.1 0 - x 0)) 0)) := by
    let _ := isFiniteMeasure_comap_closedBall_plane r x
    exact isFiniteMeasure_withDensity_bounded _ fun y ↦
      max_le ((neg_le_abs _).trans (abs_coord_zero_sub_le_max r x y)) (le_max_right r 0)
  (((volume : Measure (Fin 2 → ℝ)).comap
        (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)).withDensity fun y ↦
      ENNReal.ofReal (max (y.1 0 - x 0) 0)).toSignedMeasure -
    (((volume : Measure (Fin 2 → ℝ)).comap
        (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)).withDensity fun y ↦
      ENNReal.ofReal (max (-(y.1 0 - x 0)) 0)).toSignedMeasure

private lemma measurable_coord_zero_offset (r : ℝ) (x : Fin 2 → ℝ) :
    Measurable (fun y : ↥(Metric.closedBall x r) ↦ y.1 0 - x 0) :=
  ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const |>.measurable

/-- Every signed measure in `planarGradientFilter r` is $\tau$-additive. -/
theorem isTauAdditiveSigned_planarGradientFilter (r : ℝ) (x : Fin 2 → ℝ) :
    IsTauAdditiveSigned (planarGradientFilter r x) :=
  IsTauAdditive.of_separableSpace (planarGradientFilter r x).totalVariation

/-- For $r > 0$, `planarGradientFilter r` is adapted to Lebesgue volume on
$(\mathbb{R}^2, \|\cdot\|_\infty)$ with constant $M = r$. -/
theorem isClosedAdaptedFilter_planarGradientFilter {r : ℝ} (hr : 0 < r) :
    IsClosedAdaptedFilter (volume : Measure (Fin 2 → ℝ)) r (planarGradientFilter r) r := by
  refine ⟨hr.le, fun x y s _ _ ↦ ?_⟩
  let μ₀ : Measure ↥(Metric.closedBall x r) :=
    (volume : Measure (Fin 2 → ℝ)).comap (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)
  let _ : IsFiniteMeasure μ₀ := isFiniteMeasure_comap_closedBall_plane r x
  obtain ⟨_, _, htv, _⟩ := jordanDecomposition_signedDensity μ₀ (measurable_coord_zero_offset r x)
    (abs_coord_zero_sub_le_max r x)
  change (planarGradientFilter r x).totalVariation = _ at htv
  let S : Set ↥(Metric.closedBall x r) :=
    (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' Metric.closedBall y s
  rw [htv, withDensity_apply _
    (Metric.isClosed_closedBall.measurableSet.preimage measurable_subtype_coe)]
  calc
    ∫⁻ z in S, ENNReal.ofReal |z.1 0 - x 0| ∂μ₀
      ≤ ∫⁻ _z in S, ENNReal.ofReal r ∂μ₀ := by
          refine setLIntegral_mono measurable_const fun z _ ↦ ENNReal.ofReal_le_ofReal ?_
          simpa [max_eq_left hr.le] using abs_coord_zero_sub_le_max r x z
    _ = ENNReal.ofReal r * μ₀ S := setLIntegral_const S _
    _ = ENNReal.ofReal r * volume (Metric.closedBall y s ∩ Metric.closedBall x r) := by
        rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
          image_preimage_eq_inter_range, Subtype.range_coe]

private lemma planarGradientFilter_preimage_eq_integral (r : ℝ) (x : Fin 2 → ℝ)
    {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    planarGradientFilter r x
        ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' A) =
      ∫ z : Fin 2 → ℝ,
        (A ∩ Metric.closedBall x r).indicator (fun z ↦ z 0 - x 0) z ∂volume := by
  let μ₀ : Measure ↥(Metric.closedBall x r) :=
    (volume : Measure (Fin 2 → ℝ)).comap (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)
  let _ : IsFiniteMeasure μ₀ := isFiniteMeasure_comap_closedBall_plane r x
  obtain ⟨_, _, _, happly⟩ := jordanDecomposition_signedDensity μ₀
    (measurable_coord_zero_offset r x) (abs_coord_zero_sub_le_max r x)
  change ∀ S, MeasurableSet S → planarGradientFilter r x S = _ at happly
  rw [happly _ (hA.preimage measurable_subtype_coe)]
  let emb : MeasurableEmbedding (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  have hmap : (μ₀.restrict (Subtype.val ⁻¹' A)).map Subtype.val =
      (volume : Measure (Fin 2 → ℝ)).restrict (A ∩ Metric.closedBall x r) := by
    ext E hE
    rw [Measure.map_apply measurable_subtype_coe hE,
      Measure.restrict_apply (hE.preimage measurable_subtype_coe), emb.comap_apply,
      ← preimage_inter, image_preimage_eq_inter_range, Subtype.range_coe,
      Measure.restrict_apply hE, inter_assoc]
  have hint := integral_map_of_stronglyMeasurable (μ := μ₀.restrict (Subtype.val ⁻¹' A))
    measurable_subtype_coe
    (((continuous_apply (0 : Fin 2)).sub
      (continuous_const (y := x 0))).measurable.stronglyMeasurable)
  dsimp only [Pi.sub_apply] at hint
  change ∫ y, (y.1 0 - x 0) ∂(μ₀.restrict (Subtype.val ⁻¹' A)) = _
  rw [← hint, hmap, integral_indicator (hA.inter Metric.isClosed_closedBall.measurableSet)]

private lemma planarGradientFilter_reflect (r : ℝ) (x : Fin 2 → ℝ)
    {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    planarGradientFilter r x
        ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹'
          ((fun z : Fin 2 → ℝ ↦ 2 • x - z) ⁻¹' A)) =
      -planarGradientFilter r x
        ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' A) := by
  have hA' : MeasurableSet ((fun z : Fin 2 → ℝ ↦ 2 • x - z) ⁻¹' A) :=
    hA.preimage (continuous_const.sub continuous_id).measurable
  rw [planarGradientFilter_preimage_eq_integral r x hA',
    planarGradientFilter_preimage_eq_integral r x hA]
  let f : (Fin 2 → ℝ) → ℝ := (A ∩ Metric.closedBall x r).indicator fun z ↦ z 0 - x 0
  have hball_symm : ∀ z : Fin 2 → ℝ,
      2 • x - z ∈ Metric.closedBall x r ↔ z ∈ Metric.closedBall x r := fun z ↦ by
    simp only [Metric.mem_closedBall, dist_eq_norm]
    have hnorm : (2 • x - z) - x = -(z - x) := by ext i; simp [two_smul]; ring
    rw [hnorm, norm_neg]
  have hcomp : ∀ z : Fin 2 → ℝ,
      (((fun w : Fin 2 → ℝ ↦ 2 • x - w) ⁻¹' A ∩ Metric.closedBall x r).indicator
        (fun w ↦ w 0 - x 0)) z = -f (2 • x - z) := fun z ↦ by
    by_cases hz : 2 • x - z ∈ A ∧ z ∈ Metric.closedBall x r
    · have h1 : z ∈ (fun w : Fin 2 → ℝ ↦ 2 • x - w) ⁻¹' A ∩ Metric.closedBall x r := hz
      have h2 : 2 • x - z ∈ A ∩ Metric.closedBall x r := ⟨hz.1, (hball_symm z).mpr hz.2⟩
      dsimp only [f]; rw [indicator_of_mem h1, indicator_of_mem h2]
      simp only [Pi.sub_apply, two_smul, Pi.add_apply]; ring
    · have h1 : z ∉ (fun w : Fin 2 → ℝ ↦ 2 • x - w) ⁻¹' A ∩ Metric.closedBall x r := hz
      have h2 : 2 • x - z ∉ A ∩ Metric.closedBall x r := fun h ↦
        hz ⟨h.1, (hball_symm z).mp h.2⟩
      dsimp only [f]; rw [indicator_of_notMem h1, indicator_of_notMem h2, neg_zero]
  simp_rw [hcomp]
  rw [integral_neg, integral_sub_left_eq_self f volume (2 • x)]

/-- For $r > 0$, `planarGradientFilter r x` assigns strictly positive value to the right half-ball
$\{y \in B^{cl}(x, r) : y_0 > x_0\}$. -/
theorem planarGradientFilter_pos_halfspace {r : ℝ} (hr : 0 < r) (x : Fin 2 → ℝ) :
    0 < planarGradientFilter r x {y : ↥(Metric.closedBall x r) | x 0 < y.1 0} := by
  let μ₀ : Measure ↥(Metric.closedBall x r) :=
    (volume : Measure (Fin 2 → ℝ)).comap (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ)
  let _ : IsFiniteMeasure μ₀ := isFiniteMeasure_comap_closedBall_plane r x
  obtain ⟨hpos, hneg, _, _⟩ := jordanDecomposition_signedDensity μ₀
    (measurable_coord_zero_offset r x) (abs_coord_zero_sub_le_max r x)
  change (planarGradientFilter r x).toJordanDecomposition.posPart = _ at hpos
  change (planarGradientFilter r x).toJordanDecomposition.negPart = _ at hneg
  let S : Set ↥(Metric.closedBall x r) := {y | x 0 < y.1 0}
  have hS : MeasurableSet S :=
    isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val) |>.measurableSet
  have hnS : (planarGradientFilter r x).toJordanDecomposition.negPart S = 0 := by
    rw [hneg, withDensity_apply _ hS]
    refine (setLIntegral_eq_zero_iff hS
      (ENNReal.measurable_ofReal.comp
        ((measurable_coord_zero_offset r x).neg.max measurable_const))).mpr
      (Eventually.of_forall fun y hy ↦ ?_)
    dsimp only [Function.comp_apply, Pi.neg_apply]; change x 0 < y.1 0 at hy
    rw [max_eq_right (by linarith : -(y.1 0 - x 0) ≤ 0), ENNReal.ofReal_zero]
  let B : Set (Fin 2 → ℝ) :=
    Set.univ.pi ![Set.Icc (x 0 + r / 2) (x 0 + r), Set.Icc (x 1 - r) (x 1 + r)]
  have hBsub_ball : B ⊆ Metric.closedBall x r := fun z hz ↦ by
    have hz0 := hz 0 trivial; have hz1 := hz 1 trivial
    rw [Metric.mem_closedBall, dist_fin2_eq_max]
    exact max_le (abs_le.mpr ⟨by linarith [hz0.1], by linarith [hz0.2]⟩)
      (abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩)
  let K : Set ↥(Metric.closedBall x r) := Subtype.val ⁻¹' B
  have hKS : K ⊆ S := fun y hy ↦ by change x 0 < y.1 0; linarith [(hy 0 trivial).1]
  have hKmeas : MeasurableSet K :=
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).preimage
      measurable_subtype_coe
  have hvolB : 0 < volume B := by
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hpS_pos : 0 < (planarGradientFilter r x).toJordanDecomposition.posPart S := by
    calc
      0 < ENNReal.ofReal (r / 2) * volume B :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hr)).ne' hvolB.ne'
      _ = ENNReal.ofReal (r / 2) * μ₀ K := by
        rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet).comap_apply,
          image_preimage_eq_inter_range, Subtype.range_coe,
          inter_eq_self_of_subset_left hBsub_ball]
      _ = ∫⁻ _y in K, ENNReal.ofReal (r / 2) ∂μ₀ := (setLIntegral_const K _).symm
      _ ≤ ∫⁻ y in K, ENNReal.ofReal (max (y.1 0 - x 0) 0) ∂μ₀ :=
        setLIntegral_mono
          (ENNReal.measurable_ofReal.comp
            ((measurable_coord_zero_offset r x).max measurable_const))
          fun y hy ↦ ENNReal.ofReal_le_ofReal
            (le_trans (by linarith [(hy 0 trivial).1]) (le_max_left _ _))
      _ = (planarGradientFilter r x).toJordanDecomposition.posPart K := by
        rw [hpos, withDensity_apply _ hKmeas]
      _ ≤ (planarGradientFilter r x).toJordanDecomposition.posPart S := measure_mono hKS
  conv_rhs => rw [← (planarGradientFilter r x).toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
    Measure.real, Measure.real, hnS, ENNReal.toReal_zero, sub_zero]
  exact ENNReal.toReal_pos hpS_pos.ne' (measure_ne_top _ S)

/-- For $r > 0$, `planarGradientFilter r x` assigns strictly negative value to the left half-ball
$\{y \in B^{cl}(x, r) : y_0 < x_0\}$. -/
theorem planarGradientFilter_neg_halfspace {r : ℝ} (hr : 0 < r) (x : Fin 2 → ℝ) :
    planarGradientFilter r x {y : ↥(Metric.closedBall x r) | y.1 0 < x 0} < 0 := by
  let A : Set (Fin 2 → ℝ) := {z | x 0 < z 0}
  have hA : MeasurableSet A := isOpen_lt continuous_const (continuous_apply 0) |>.measurableSet
  have hset : ({y : ↥(Metric.closedBall x r) | y.1 0 < x 0} : Set ↥(Metric.closedBall x r)) =
      (Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹'
        ((fun z : Fin 2 → ℝ ↦ 2 • x - z) ⁻¹' A) := by
    ext y; simp only [Set.mem_ofPred_eq, mem_preimage, A, Pi.sub_apply, two_smul, Pi.add_apply]
    constructor <;> intro h <;> linarith
  rw [hset, planarGradientFilter_reflect r x hA, neg_lt_zero]
  exact planarGradientFilter_pos_halfspace hr x

/-- Total mass of `planarGradientFilter r x` on $B^{cl}(x, r)$ vanishes by oddness in the
horizontal coordinate. -/
theorem planarGradientFilter_univ (r : ℝ) (x : Fin 2 → ℝ) :
    planarGradientFilter r x Set.univ = 0 := by
  have hrefl := planarGradientFilter_reflect r x MeasurableSet.univ
  simp only [preimage_univ] at hrefl; linarith

/-- For $r > 0$, `planarGradientFilter r x` is nonzero. -/
theorem planarGradientFilter_ne_zero {r : ℝ} (hr : 0 < r) (x : Fin 2 → ℝ) :
    planarGradientFilter r x ≠ 0 := by
  intro h0; have hpos := planarGradientFilter_pos_halfspace hr x; rw [h0] at hpos; simp at hpos

/-- For $r > 0$, both Jordan decomposition parts of `planarGradientFilter r x` are nonzero. -/
theorem posPart_ne_zero_and_negPart_ne_zero_planarGradientFilter {r : ℝ} (hr : 0 < r)
    (x : Fin 2 → ℝ) :
    (planarGradientFilter r x).toJordanDecomposition.posPart ≠ 0 ∧
      (planarGradientFilter r x).toJordanDecomposition.negPart ≠ 0 := by
  have decompose_apply : ∀ (S : Set ↥(Metric.closedBall x r)), MeasurableSet S →
      planarGradientFilter r x S =
        ((planarGradientFilter r x).toJordanDecomposition.posPart S).toReal -
          ((planarGradientFilter r x).toJordanDecomposition.negPart S).toReal := fun S hS ↦ by
    conv_lhs => rw [← (planarGradientFilter r x).toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hS, Measure.toSignedMeasure_apply_measurable hS,
      Measure.real, Measure.real]
  refine ⟨fun hp0 ↦ ?_, fun hn0 ↦ ?_⟩
  · have hpos := planarGradientFilter_pos_halfspace hr x
    rw [decompose_apply {y | x 0 < y.1 0} (isOpen_lt continuous_const
      ((continuous_apply 0).comp continuous_subtype_val)).measurableSet, hp0] at hpos
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, zero_sub] at hpos
    linarith [ENNReal.toReal_nonneg (a :=
      (planarGradientFilter r x).toJordanDecomposition.negPart {y | x 0 < y.1 0})]
  · have hneg := planarGradientFilter_neg_halfspace hr x
    rw [decompose_apply {y | y.1 0 < x 0} (isOpen_lt ((continuous_apply 0).comp
      continuous_subtype_val) continuous_const).measurableSet, hn0] at hneg
    simp only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero] at hneg
    linarith [ENNReal.toReal_nonneg (a :=
      (planarGradientFilter r x).toJordanDecomposition.posPart {y | y.1 0 < x 0})]

/-- Kernel measurability for `planarGradientFilter`: for every Borel set
$A \subseteq \mathbb{R}^2$, $x \mapsto \mu_{x, r}(A \cap B^{cl}(x, r))$ is Borel measurable on
$\mathbb{R}^2$. -/
theorem measurable_planarGradientFilter_apply (r : ℝ) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) :
    Measurable (fun x : Fin 2 → ℝ ↦
      planarGradientFilter r x ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' A)) := by
  let D : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | p.2 ∈ A ∧ dist p.2 p.1 ≤ r}
  have hD : MeasurableSet D :=
    (hA.preimage measurable_snd).inter
      (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  let F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := D.indicator fun p ↦ p.2 0 - p.1 0
  have hF : StronglyMeasurable F :=
    ((((continuous_apply 0).comp continuous_snd).sub
      ((continuous_apply 0).comp continuous_fst)).measurable.indicator hD).stronglyMeasurable
  have hEq : (fun x : Fin 2 → ℝ ↦
      planarGradientFilter r x ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' A)) =
      fun x : Fin 2 → ℝ ↦ ∫ z : Fin 2 → ℝ, F (x, z) ∂volume := by
    ext x; rw [planarGradientFilter_preimage_eq_integral r x hA]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    by_cases hz : z ∈ A ∧ dist z x ≤ r
    · have h1 : (x, z) ∈ D := hz
      have h2 : z ∈ A ∩ Metric.closedBall x r := ⟨hz.1, Metric.mem_closedBall.mpr hz.2⟩
      rw [indicator_of_mem h2, indicator_of_mem h1]
    · have h1 : (x, z) ∉ D := hz
      have h2 : z ∉ A ∩ Metric.closedBall x r := fun h ↦ hz ⟨h.1, Metric.mem_closedBall.mp h.2⟩
      rw [indicator_of_notMem h2, indicator_of_notMem h1]
  rw [hEq]; exact hF.integral_prod_right'.measurable

/-- Quantified kernel measurability for `planarGradientFilter`. -/
theorem measurable_planarGradientFilter_kernel (r : ℝ) :
    ∀ A : Set (Fin 2 → ℝ), MeasurableSet A →
      Measurable (fun x : Fin 2 → ℝ ↦
        planarGradientFilter r x
          ((Subtype.val : ↥(Metric.closedBall x r) → Fin 2 → ℝ) ⁻¹' A)) :=
  fun _ hA ↦ measurable_planarGradientFilter_apply r hA

end Papers.arxiv_2403_10437
