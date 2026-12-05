module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Prochno, Carsten Schütt, Mathias
   Sonnleitner, Elisabeth M. Werner, "Random approximation of convex bodies in Hausdorff
   metric", arXiv:2404.02870v1, https://arxiv.org/abs/2404.02870v1, DOI:
   https://doi.org/10.1007/s00208-025-03186-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02870.PolygonGeometry

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Obtuse-Angle and Regular-Polygon Asymptotics for Random Boundary Approximation

Analytic and combinatorial bounds for the limiting normalized expected Hausdorff distance integral
appearing in random convex-hull boundary approximation of planar polygons
(`2024-04-03_convex-app-hausdorff.tex`):
* **Inclusion-exclusion asymptotic constant `A(Q)`**: `obtuseAsymptoticSum`,
  `polygonObtuseAsymptoticConst`, powerset reformulation `obtuseAsymptoticSum_eq_sum_nonempty`,
  strict positivity `obtuseAsymptoticSum_pos`, and the exact exponential inclusion-exclusion
  integral identity `integral_one_sub_prod_one_sub_exp`.
* **Pointwise wedge bounds for obtuse/right angles (`α ∈ [π / 2, π)`)**:
  `wedgeTail_le_exp_neg_inv_sin`, `wedgeIntercept_le_three_mul_inv_sin`,
  `exp_neg_five_mul_inv_sin_le_wedgeTail`, and the two-sided analytic bounds
  `obtuse_limit_integral_bounds` and `polygon_obtuse_limit_integral_bounds`.
* **Regular `M`-gon evaluation and uniform `log M / M` asymptotics (`4 ≤ M`)**:
  the alternating binomial harmonic identity `sum_alternating_choose_div_eq_harmonic`, the closed
  regular-angle formula `obtuseAsymptoticSum_regular_angles`, explicit sine and harmonic bounds
  (`four_div_le_sin_two_pi_div`, `sin_two_pi_div_le_two_pi_div`, `log_le_harmonic_sum`,
  `harmonic_sum_le_two_mul_log`), uniform explicit-constant and existential bounds
  (`regular_polygon_limit_integral_bounds`, `regular_limit_integral_bounds`,
  `exists_regular_polygon_limit_integral_bounds`), and a concrete non-vacuity witness on the unit
  square `Polygon.regular 4 0 1 0` (`regular_four_asymptotics_witness`).

## Main declarations

* `Papers.arxiv_2404_02870.obtuseAsymptoticSum`,
  `Papers.arxiv_2404_02870.obtuseAsymptoticSum_def`,
  `Papers.arxiv_2404_02870.polygonObtuseAsymptoticConst`,
  `Papers.arxiv_2404_02870.polygonObtuseAsymptoticConst_def`,
  `Papers.arxiv_2404_02870.obtuseAsymptoticSum_eq_sum_nonempty`,
  `Papers.arxiv_2404_02870.integral_one_sub_prod_one_sub_exp`,
  `Papers.arxiv_2404_02870.obtuseAsymptoticSum_pos`,
  `Papers.arxiv_2404_02870.polygonObtuseAsymptoticConst_pos`.
* `Papers.arxiv_2404_02870.wedgeTail_le_exp_neg_inv_sin`,
  `Papers.arxiv_2404_02870.wedgeIntercept_le_three_mul_inv_sin`,
  `Papers.arxiv_2404_02870.exp_neg_five_mul_inv_sin_le_wedgeTail`,
  `Papers.arxiv_2404_02870.obtuse_limit_integral_bounds`,
  `Papers.arxiv_2404_02870.polygon_obtuse_limit_integral_bounds`.
* `Papers.arxiv_2404_02870.sum_alternating_choose_div_eq_harmonic`,
  `Papers.arxiv_2404_02870.obtuseAsymptoticSum_regular_angles`,
  `Papers.arxiv_2404_02870.four_div_le_sin_two_pi_div`,
  `Papers.arxiv_2404_02870.sin_two_pi_div_le_two_pi_div`,
  `Papers.arxiv_2404_02870.log_le_harmonic_sum`,
  `Papers.arxiv_2404_02870.harmonic_sum_le_two_mul_log`,
  `Papers.arxiv_2404_02870.regular_polygon_limit_integral_bounds`,
  `Papers.arxiv_2404_02870.regular_limit_integral_bounds`,
  `Papers.arxiv_2404_02870.exists_regular_polygon_limit_integral_bounds`,
  `Papers.arxiv_2404_02870.regular_four_asymptotics_witness`.

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Corollary 3 (lines 261–273 and proof lines 576–649):
  `obtuseAsymptoticSum`, `polygonObtuseAsymptoticConst`, `obtuseAsymptoticSum_eq_sum_nonempty`,
  `integral_one_sub_prod_one_sub_exp`, `obtuseAsymptoticSum_pos`,
  `polygonObtuseAsymptoticConst_pos`, `wedgeTail_le_exp_neg_inv_sin`,
  `wedgeIntercept_le_three_mul_inv_sin`, `exp_neg_five_mul_inv_sin_le_wedgeTail`,
  `obtuse_limit_integral_bounds`, `polygon_obtuse_limit_integral_bounds`.
* Corollary 4 (lines 277–303):
  `sum_alternating_choose_div_eq_harmonic`, `obtuseAsymptoticSum_regular_angles`,
  `four_div_le_sin_two_pi_div`, `sin_two_pi_div_le_two_pi_div`, `log_le_harmonic_sum`,
  `harmonic_sum_le_two_mul_log`, `regular_polygon_limit_integral_bounds`,
  `regular_limit_integral_bounds`, `exists_regular_polygon_limit_integral_bounds`,
  `regular_four_asymptotics_witness`.
-/

public section

open MeasureTheory Set
open scoped EuclideanGeometry

namespace Papers.arxiv_2404_02870

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Inclusion-exclusion asymptotic constant and exponential integral identity -/

section InclusionExclusion

/-- Inclusion-exclusion asymptotic quantity `A(Q)` for a polygon of perimeter `P` and interior
angles `α : Fin M → ℝ`. -/
noncomputable def obtuseAsymptoticSum {M : ℕ} (P : ℝ) (α : Fin M → ℝ) : ℝ :=
  P * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
    ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹

/-- Definitional unfolding of `obtuseAsymptoticSum`. -/
theorem obtuseAsymptoticSum_def {M : ℕ} (P : ℝ) (α : Fin M → ℝ) :
    obtuseAsymptoticSum P α =
      P * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ := by rfl

@[simp, grind =]
theorem obtuseAsymptoticSum_zero_left {M : ℕ} (α : Fin M → ℝ) :
    obtuseAsymptoticSum 0 α = 0 := by
  rw [obtuseAsymptoticSum_def, zero_mul]

/-- Inclusion-exclusion asymptotic constant `A(Q)` evaluated on a planar polygon `poly`. -/
noncomputable def polygonObtuseAsymptoticConst {M : ℕ} (poly : Polygon E₂ M) : ℝ :=
  obtuseAsymptoticSum poly.perimeter (vertexAngle poly)

/-- Definitional unfolding of `polygonObtuseAsymptoticConst`. -/
theorem polygonObtuseAsymptoticConst_def {M : ℕ} (poly : Polygon E₂ M) :
    polygonObtuseAsymptoticConst poly =
      obtuseAsymptoticSum poly.perimeter (vertexAngle poly) := by rfl

private lemma sum_Icc_powersetCard_eq_sum_nonempty {M : ℕ} (f : Finset (Fin M) → ℝ) :
    ∑ k ∈ Finset.Icc 1 M, ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, f s =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty, f s := by
  have hbi : (Finset.Icc 1 M).biUnion
      (fun k ↦ (Finset.univ : Finset (Fin M)).powersetCard k) =
      (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, Finset.mem_filter, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨k, ⟨hk1, _⟩, rfl⟩ hne
      rw [hne, Finset.card_empty] at hk1
      omega
    · intro hne
      refine ⟨s.card, ⟨Nat.succ_le_of_lt (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hne)), ?_⟩, rfl⟩
      simpa using Finset.card_le_univ s
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ)
      (fun k ↦ (Finset.univ : Finset (Fin M)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  rw [← hbi, Finset.sum_biUnion hdisj]

/-- Reformulation of `obtuseAsymptoticSum` as a single alternating sum over all nonempty subsets
of `Fin M`. -/
theorem obtuseAsymptoticSum_eq_sum_nonempty {M : ℕ} (P : ℝ) (α : Fin M → ℝ) :
    obtuseAsymptoticSum P α =
      P * ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card + 1) * (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ := by
  rw [obtuseAsymptoticSum_def]
  congr 1
  calc ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹
      = ∑ k ∈ Finset.Icc 1 M, ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
          (-1 : ℝ) ^ (s.card + 1) * (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [(Finset.mem_powersetCard.mp hs).2]
    _ = ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (s.card + 1) * (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ :=
        sum_Icc_powersetCard_eq_sum_nonempty _

private lemma one_sub_prod_one_sub {M : ℕ} (f : Fin M → ℝ) :
    1 - ∏ i : Fin M, (1 - f i) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card + 1) * ∏ i ∈ s, f i := by
  have hprod : ∏ i : Fin M, (1 - f i) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset, (-1 : ℝ) ^ s.card * ∏ i ∈ s, f i := by
    calc ∏ i : Fin M, (1 - f i)
        = ∏ i ∈ (Finset.univ : Finset (Fin M)), (1 + -f i) := by simp_rw [sub_eq_add_neg]
      _ = ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset, ∏ i ∈ s, (-f i) :=
          Finset.prod_one_add Finset.univ
      _ = ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset, (-1 : ℝ) ^ s.card * ∏ i ∈ s, f i := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.prod_neg]
  have hsplit : (Finset.univ : Finset (Fin M)).powerset.erase ∅ =
      (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty := by
    ext s; simp [Finset.nonempty_iff_ne_empty]
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin M)).powerset
    (fun s ↦ (-1 : ℝ) ^ s.card * ∏ i ∈ s, f i) (Finset.empty_mem_powerset Finset.univ)
  rw [hsplit] at hsum
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, mul_one] at hsum
  rw [hprod, ← hsum, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [pow_succ]; ring

private lemma one_sub_prod_one_sub_exp_eq_sum {M : ℕ} (a : Fin M → ℝ) (r : ℝ) :
    1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i))) =
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card + 1) * Real.exp ((-(∑ i ∈ s, a i)) * r) := by
  rw [one_sub_prod_one_sub]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

private lemma integrableOn_one_sub_prod_one_sub_exp {M : ℕ} {a : Fin M → ℝ}
    (ha : ∀ i, 0 < a i) :
    IntegrableOn (fun r : ℝ ↦ 1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i)))) (Set.Ioi (0 : ℝ)) := by
  simp_rw [one_sub_prod_one_sub_exp_eq_sum]
  refine integrable_finsetSum _ fun s hs ↦ ?_
  have hne : s.Nonempty := (Finset.mem_filter.mp hs).2
  have hsum_pos : 0 < ∑ i ∈ s, a i := Finset.sum_pos (fun i _ ↦ ha i) hne
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsum_pos) 0).const_mul _

/-- Exact exponential inclusion-exclusion integral identity: for any positive rates
`a : Fin M → ℝ`, `∫ r in Ioi 0, (1 - ∏ i, (1 - exp (-(r * a i))))` equals the alternating
powerset-card sum of `(∑ i ∈ s, a i)⁻¹`. -/
theorem integral_one_sub_prod_one_sub_exp {M : ℕ} {a : Fin M → ℝ} (ha : ∀ i, 0 < a i) :
    ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i)))) =
      ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹ := by
  simp_rw [one_sub_prod_one_sub_exp_eq_sum]
  rw [integral_finsetSum]
  · calc ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
          ∫ r in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (s.card + 1) * Real.exp ((-(∑ i ∈ s, a i)) * r)
        = ∑ s ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
            (-1 : ℝ) ^ (s.card + 1) * (∑ i ∈ s, a i)⁻¹ := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsum_pos : 0 < ∑ i ∈ s, a i :=
            Finset.sum_pos (fun i _ ↦ ha i) (Finset.mem_filter.mp hs).2
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hsum_pos) 0]
          simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
            (-1 : ℝ) ^ (s.card + 1) * (∑ i ∈ s, a i)⁻¹ :=
          (sum_Icc_powersetCard_eq_sum_nonempty _).symm
      _ = ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
            ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [(Finset.mem_powersetCard.mp hs).2]
  · intro s hs
    have hsum_pos : 0 < ∑ i ∈ s, a i :=
      Finset.sum_pos (fun i _ ↦ ha i) (Finset.mem_filter.mp hs).2
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsum_pos) 0).const_mul _

/-- Strict positivity of `obtuseAsymptoticSum P α` whenever `1 ≤ M`, `0 < P`, and every angle
`α i` lies in `(0, π)`. -/
theorem obtuseAsymptoticSum_pos {M : ℕ} (hM : 1 ≤ M) {P : ℝ} (hP : 0 < P)
    {α : Fin M → ℝ} (hα : ∀ i, α i ∈ Set.Ioo 0 Real.pi) :
    0 < obtuseAsymptoticSum P α := by
  let a : Fin M → ℝ := fun i ↦ (Real.sin (α i))⁻¹
  have ha : ∀ i, 0 < a i := fun i ↦
    inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (hα i).1 (hα i).2)
  rw [obtuseAsymptoticSum_def, ← integral_one_sub_prod_one_sub_exp ha]
  refine mul_pos hP ?_
  let i₀ : Fin M := ⟨0, by omega⟩
  have hle : ∫ r in Set.Ioi (0 : ℝ), Real.exp ((-(a i₀)) * r) ≤
      ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i)))) := by
    refine setIntegral_mono_on (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (ha i₀)) 0)
      (integrableOn_one_sub_prod_one_sub_exp ha) measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hfac : ∀ i : Fin M, 0 ≤ 1 - Real.exp (-(r * a i)) ∧
        1 - Real.exp (-(r * a i)) ≤ 1 := fun i ↦ by
      have hexp_pos : 0 < Real.exp (-(r * a i)) := Real.exp_pos _
      have hexp_lt : Real.exp (-(r * a i)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hr_pos (ha i)))
      exact ⟨by linarith, by linarith⟩
    have hprod_le : ∏ i : Fin M, (1 - Real.exp (-(r * a i))) ≤
        1 - Real.exp (-(r * a i₀)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      exact mul_le_of_le_one_right (hfac i₀).1
        (Finset.prod_le_one₀ (fun i _ ↦ (hfac i).1) (fun i _ ↦ (hfac i).2))
    rw [show (-(a i₀)) * r = -(r * a i₀) by ring]
    linarith
  have heval : ∫ r in Set.Ioi (0 : ℝ), Real.exp ((-(a i₀)) * r) = (a i₀)⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (ha i₀)) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  have hpos : 0 < (a i₀)⁻¹ := inv_pos.mpr (ha i₀)
  linarith

/-- Strict positivity of `polygonObtuseAsymptoticConst poly` for every strictly positively convex
planar polygon. -/
theorem polygonObtuseAsymptoticConst_pos {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)}
    {poly : Polygon E₂ M} (hpoly : poly.IsStrictlyPosConvex o) :
    0 < polygonObtuseAsymptoticConst poly := by
  rw [polygonObtuseAsymptoticConst_def]
  exact obtuseAsymptoticSum_pos (by have := hpoly.three_le; omega) (perimeter_pos hpoly)
    (vertexAngle_mem_Ioo hpoly)

end InclusionExclusion

/-! ### 2. Pointwise wedge tail bounds and obtuse-angle limiting integral inequalities -/

section ObtuseBounds

private lemma integrableOn_wedgeExp {α r : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(r * (y + Metric.wedgeIntercept y α))))
      (Set.Ioi (Metric.wedgeThreshold α)) := by
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ Real.exp (-(r * (y + Metric.wedgeIntercept y α))))
      (volume.restrict (Set.Ioi (Metric.wedgeThreshold α))) :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul
        (continuousOn_id.add (Metric.continuousOn_wedgeIntercept hα))).neg)).aestronglyMeasurable
      measurableSet_Ioi
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hh_nonneg : 0 ≤ Metric.wedgeIntercept y α :=
    zero_le_one.trans (Metric.one_le_wedgeIntercept hα hy)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith)

private lemma continuousOn_wedgeTail {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun r : ℝ ↦ ∫ y in Set.Ioi (Metric.wedgeThreshold α),
      Real.exp (-(r * (y + Metric.wedgeIntercept y α)))) (Set.Ioi (0 : ℝ)) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := hr₀
  refine (continuousAt_of_dominated
    (bound := fun y : ℝ ↦ Real.exp ((-(r₀ / 2)) * y)) ?_ ?_
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hr₀_pos)) (Metric.wedgeThreshold α))
    ?_).continuousWithinAt
  · exact Filter.Eventually.of_forall fun r ↦
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul
          (continuousOn_id.add (Metric.continuousOn_wedgeIntercept hα))).neg)).aestronglyMeasurable
        measurableSet_Ioi
  · filter_upwards [Ioi_mem_nhds (half_lt_self hr₀_pos)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := (Metric.wedgeThreshold_pos hα).trans hy
    have hh_nonneg : 0 ≤ Metric.wedgeIntercept y α :=
      zero_le_one.trans (Metric.one_le_wedgeIntercept hα hy)
    have hr_gt : r₀ / 2 < r := hr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Filter.Eventually.of_forall fun y ↦
      (by fun_prop : Continuous fun r : ℝ ↦
        Real.exp (-(r * (y + Metric.wedgeIntercept y α)))).continuousAt

/-- Upper bound on the obtuse/right planar wedge tail integral: for `α ∈ [π / 2, π)` and `r > 0`,
`r * ∫_{y > ℓ_α} exp (-(r * (y + h(y, α)))) dy ≤ exp (-(r * (sin α)⁻¹))`. -/
theorem wedgeTail_le_exp_neg_inv_sin {α r : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 2) Real.pi) (hr : 0 < r) :
    r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) ≤
      Real.exp (-(r * (Real.sin α)⁻¹)) := by
  have hα_oo : α ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hmono : ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) ≤
      ∫ y in Set.Ioi (Metric.wedgeThreshold α), Real.exp ((-r) * y) := by
    refine setIntegral_mono_on (integrableOn_wedgeExp hα_oo hr)
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α))
      measurableSet_Ioi fun y hy ↦ ?_
    have hh_nonneg : 0 ≤ Metric.wedgeIntercept y α :=
      zero_le_one.trans (Metric.one_le_wedgeIntercept hα_oo hy)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heval : ∫ y in Set.Ioi (Metric.wedgeThreshold α), Real.exp ((-r) * y) =
      Real.exp (-(r * (Real.sin α)⁻¹)) / r := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α),
      Metric.wedgeThreshold_of_le hα.1]
    rw [show (-r) * (Real.sin α)⁻¹ = -(r * (Real.sin α)⁻¹) by ring, neg_div_neg_eq]
  calc r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
          Real.exp (-(r * (y + Metric.wedgeIntercept y α)))
      ≤ r * (Real.exp (-(r * (Real.sin α)⁻¹)) / r) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hmono hr.le
    _ = Real.exp (-(r * (Real.sin α)⁻¹)) := mul_div_cancel₀ _ hr.ne'

/-- Pointwise upper bound on the wedge intercept `h(y, α)` for obtuse/right angles
`α ∈ [π / 2, π)` and `y ≥ 2 * (sin α)⁻¹`: `h(y, α) ≤ 3 * (sin α)⁻¹`. -/
theorem wedgeIntercept_le_three_mul_inv_sin {α y : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 2) Real.pi) (hy : 2 * (Real.sin α)⁻¹ ≤ y) :
    Metric.wedgeIntercept y α ≤ 3 * (Real.sin α)⁻¹ := by
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2
  have hinv_pos : 0 < (Real.sin α)⁻¹ := inv_pos.mpr hsin
  have hinv_lt : (Real.sin α)⁻¹ < y := by linarith
  have hy_pos : 0 < y := hinv_pos.trans hinv_lt
  have hsy : 2 ≤ Real.sin α * y := by
    have hmul := mul_le_mul_of_nonneg_left hy hsin.le
    rwa [← mul_assoc, mul_comm (Real.sin α) 2, mul_assoc, mul_inv_cancel₀ hsin.ne', mul_one] at hmul
  have hden_pos : 0 < Real.sin α ^ 2 * y ^ 2 - 1 := by nlinarith
  have hsqrt_le : Real.sqrt (y ^ 2 - 1) ≤ y := by
    have hle : Real.sqrt (y ^ 2 - 1) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_sq hy_pos.le] at hle
  have hcos_ge : -1 ≤ Real.cos α := Real.neg_one_le_cos α
  rw [Metric.wedgeIntercept_of_pi_div_two_le hα.1,
    Metric.div_wedgeDenom_eq_rationalized (Or.inr ⟨hα, hinv_lt⟩) hinv_lt.ne',
    ← div_eq_mul_inv, div_le_div_iff₀ hden_pos hsin]
  have hnum : Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α ≤ Real.sin α * y + 1 := by
    nlinarith
  have h1 : y * (Real.sin α * Real.sqrt (y ^ 2 - 1) - Real.cos α) * Real.sin α ≤
      (Real.sin α * y) * (Real.sin α * y + 1) := by
    have hprod := mul_le_mul_of_nonneg_left hnum (mul_pos hsin hy_pos).le
    linarith
  have h2 : (Real.sin α * y) * (Real.sin α * y + 1) ≤ 3 * (Real.sin α ^ 2 * y ^ 2 - 1) := by
    nlinarith
  exact h1.trans h2

/-- Lower bound on the obtuse/right planar wedge tail integral: for `α ∈ [π / 2, π)` and `r > 0`,
`exp (-(5 * r * (sin α)⁻¹)) ≤ r * ∫_{y > ℓ_α} exp (-(r * (y + h(y, α)))) dy`. -/
theorem exp_neg_five_mul_inv_sin_le_wedgeTail {α r : ℝ}
    (hα : α ∈ Set.Ico (Real.pi / 2) Real.pi) (hr : 0 < r) :
    Real.exp (-(5 * r * (Real.sin α)⁻¹)) ≤
      r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) := by
  have hα_oo : α ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_oo.1 hα_oo.2
  have hinv_pos : 0 < (Real.sin α)⁻¹ := inv_pos.mpr hsin
  have hsub : Set.Ioi (2 * (Real.sin α)⁻¹) ⊆ Set.Ioi (Metric.wedgeThreshold α) := by
    rw [Metric.wedgeThreshold_of_le hα.1]
    exact Set.Ioi_subset_Ioi (by linarith)
  have hint_full := integrableOn_wedgeExp hα_oo hr
  have hint_sub : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(r * (y + Metric.wedgeIntercept y α))))
      (Set.Ioi (2 * (Real.sin α)⁻¹)) :=
    hint_full.mono_set hsub
  have hstep1 : ∫ y in Set.Ioi (2 * (Real.sin α)⁻¹),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) ≤
      ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) :=
    setIntegral_mono_set hint_full
      (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hstep2 : ∫ y in Set.Ioi (2 * (Real.sin α)⁻¹),
        Real.exp (-(r * (3 * (Real.sin α)⁻¹))) * Real.exp ((-r) * y) ≤
      ∫ y in Set.Ioi (2 * (Real.sin α)⁻¹),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) := by
    refine setIntegral_mono_on
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) (2 * (Real.sin α)⁻¹)).const_mul _)
      hint_sub measurableSet_Ioi fun y hy ↦ ?_
    have hh_le : Metric.wedgeIntercept y α ≤ 3 * (Real.sin α)⁻¹ :=
      wedgeIntercept_le_three_mul_inv_sin hα (Set.mem_Ioi.mp hy).le
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heval : ∫ y in Set.Ioi (2 * (Real.sin α)⁻¹),
        Real.exp (-(r * (3 * (Real.sin α)⁻¹))) * Real.exp ((-r) * y) =
      Real.exp (-(5 * r * (Real.sin α)⁻¹)) / r := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) (2 * (Real.sin α)⁻¹),
      neg_div_neg_eq, mul_div_assoc', ← Real.exp_add]
    congr 2
    ring
  calc Real.exp (-(5 * r * (Real.sin α)⁻¹))
      = r * (Real.exp (-(5 * r * (Real.sin α)⁻¹)) / r) := (mul_div_cancel₀ _ hr.ne').symm
    _ ≤ r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
          Real.exp (-(r * (y + Metric.wedgeIntercept y α))) := by
        rw [← heval]
        exact mul_le_mul_of_nonneg_left (hstep2.trans hstep1) hr.le

/-- Two-sided inclusion-exclusion bounds on the limiting normalized Hausdorff-distance integral:
for `0 ≤ P` and obtuse/right angles `α i ∈ [π / 2, π)`, the integral lies between
`(1 / 5) * obtuseAsymptoticSum P α` and `obtuseAsymptoticSum P α`. -/
theorem obtuse_limit_integral_bounds {M : ℕ} {P : ℝ} (hP : 0 ≤ P) {α : Fin M → ℝ}
    (hα : ∀ i, α i ∈ Set.Ico (Real.pi / 2) Real.pi) :
    (1 / 5 : ℝ) * obtuseAsymptoticSum P α ≤
        P * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))))) ∧
      P * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))))) ≤
        obtuseAsymptoticSum P α := by
  let a : Fin M → ℝ := fun i ↦ (Real.sin (α i))⁻¹
  let b : Fin M → ℝ := fun i ↦ 5 * (Real.sin (α i))⁻¹
  have hα_oo : ∀ i, α i ∈ Set.Ioo 0 Real.pi := fun i ↦
    ⟨by linarith [(hα i).1, Real.pi_pos], (hα i).2⟩
  have ha : ∀ i, 0 < a i := fun i ↦
    inv_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (hα_oo i).1 (hα_oo i).2)
  have hb : ∀ i, 0 < b i := fun i ↦ mul_pos (by norm_num) (ha i)
  let g : ℝ → ℝ := fun r ↦ 1 - ∏ i : Fin M,
    (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
      Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))))
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    refine continuousOn_const.sub (continuousOn_finsetProd Finset.univ fun i _ ↦ ?_)
    exact continuousOn_const.sub (continuousOn_id.mul (continuousOn_wedgeTail (hα_oo i)))
  have hpt : ∀ r ∈ Set.Ioi (0 : ℝ),
      1 - ∏ i : Fin M, (1 - Real.exp (-(r * b i))) ≤ g r ∧
        g r ≤ 1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i))) := fun r hr ↦ by
    have hr_pos : 0 < r := hr
    have hlo_fac : ∀ i : Fin M, 0 ≤ 1 - Real.exp (-(r * a i)) := fun i ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ha i]))
    have hmid_fac : ∀ i : Fin M,
        1 - Real.exp (-(r * a i)) ≤
          1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))) := fun i ↦
      sub_le_sub_left (wedgeTail_le_exp_neg_inv_sin (hα i) hr_pos) 1
    have hhi_fac : ∀ i : Fin M,
        1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))) ≤
          1 - Real.exp (-(r * b i)) := fun i ↦ by
      have h := exp_neg_five_mul_inv_sin_le_wedgeTail (hα i) hr_pos
      rw [show -(5 * r * (Real.sin (α i))⁻¹) = -(r * b i) by dsimp [b]; ring] at h
      exact sub_le_sub_left h 1
    have hprod_lo : ∏ i : Fin M, (1 - Real.exp (-(r * a i))) ≤
        ∏ i : Fin M, (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
          Real.exp (-(r * (y + Metric.wedgeIntercept y (α i))))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ hlo_fac i) (fun i _ ↦ hmid_fac i)
    have hprod_hi : ∏ i : Fin M, (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
          Real.exp (-(r * (y + Metric.wedgeIntercept y (α i))))) ≤
        ∏ i : Fin M, (1 - Real.exp (-(r * b i))) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hlo_fac i).trans (hmid_fac i)) (fun i _ ↦ hhi_fac i)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hg_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ g r := fun r hr ↦ by
    have hfac : ∀ i : Fin M, 0 ≤ 1 - Real.exp (-(r * b i)) ∧
        1 - Real.exp (-(r * b i)) ≤ 1 := fun i ↦ by
      have hexp_pos : 0 < Real.exp (-(r * b i)) := Real.exp_pos _
      have hexp_le : Real.exp (-(r * b i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hr, hb i])
      exact ⟨by linarith, by linarith⟩
    have hprod_le : ∏ i : Fin M, (1 - Real.exp (-(r * b i))) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (hfac i).1) (fun i _ ↦ (hfac i).2)
    linarith [(hpt r hr).1]
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_one_sub_prod_one_sub_exp ha).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hg_nonneg r hr)]
    exact (hpt r hr).2
  have hlower_int : ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M, (1 - Real.exp (-(r * b i)))) ≤
      ∫ r in Set.Ioi (0 : ℝ), g r :=
    setIntegral_mono_on (integrableOn_one_sub_prod_one_sub_exp hb) hg_int measurableSet_Ioi
      fun r hr ↦ (hpt r hr).1
  have hupper_int : ∫ r in Set.Ioi (0 : ℝ), g r ≤
      ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M, (1 - Real.exp (-(r * a i)))) :=
    setIntegral_mono_on hg_int (integrableOn_one_sub_prod_one_sub_exp ha) measurableSet_Ioi
      fun r hr ↦ (hpt r hr).2
  have hb_eval : ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M, (1 - Real.exp (-(r * b i)))) =
      (1 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹ := by
    rw [integral_one_sub_prod_one_sub_exp hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, b i)⁻¹ =
        (1 / 5 : ℝ) * ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [b, a]
      rw [← Finset.mul_sum, mul_inv, one_div, mul_comm]
    rw [hinner]
    ring
  rw [obtuseAsymptoticSum_def]
  constructor
  · rw [show (1 / 5 : ℝ) * (P * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹) =
        P * ((1 / 5 : ℝ) * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
          ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, a i)⁻¹) by ring,
      ← hb_eval]
    exact mul_le_mul_of_nonneg_left hlower_int hP
  · rw [← integral_one_sub_prod_one_sub_exp ha]
    exact mul_le_mul_of_nonneg_left hupper_int hP

/-- Polygon-level two-sided inclusion-exclusion bounds for a strictly positively convex planar
polygon whose interior angles are all at least `π / 2`. -/
theorem polygon_obtuse_limit_integral_bounds {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)}
    {poly : Polygon E₂ M} (hpoly : poly.IsStrictlyPosConvex o)
    (hα : ∀ i : Fin M, Real.pi / 2 ≤ vertexAngle poly i) :
    (1 / 5 : ℝ) * polygonObtuseAsymptoticConst poly ≤
        poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ∧
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ≤
        polygonObtuseAsymptoticConst poly := by
  rw [polygonObtuseAsymptoticConst_def]
  exact obtuse_limit_integral_bounds poly.perimeter_nonneg
    fun i ↦ ⟨hα i, (vertexAngle_mem_Ioo hpoly i).2⟩

end ObtuseBounds

/-! ### 3. Alternating harmonic identity and regular `M`-gon uniform asymptotics -/

section RegularAsymptotics

/-- Alternating binomial harmonic identity:
`∑ k ∈ Finset.Icc 1 M, (-1) ^ (k + 1) * Nat.choose M k / k = ∑ k ∈ Finset.Icc 1 M, 1 / k`. -/
theorem sum_alternating_choose_div_eq_harmonic (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (Nat.choose M k : ℝ) / (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp
    have hsplit : ∑ k ∈ Finset.Icc 1 (M + 1),
          (-1 : ℝ) ^ (k + 1) * (Nat.choose (M + 1) k : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 (M + 1), (-1 : ℝ) ^ (k + 1) * (Nat.choose M k : ℝ) / (k : ℝ)) +
          ∑ k ∈ Finset.Icc 1 (M + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose M (k - 1) : ℝ) / (k : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
      rw [Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.cast_add]; ring
    have hfirst : ∑ k ∈ Finset.Icc 1 (M + 1),
          (-1 : ℝ) ^ (k + 1) * (Nat.choose M k : ℝ) / (k : ℝ) =
        ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
      rw [hIcc, Finset.sum_insert hnotmem, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self M),
        Nat.cast_zero, mul_zero, zero_div, zero_add, ih]
    have hsecond : ∑ k ∈ Finset.Icc 1 (M + 1),
          (-1 : ℝ) ^ (k + 1) * (Nat.choose M (k - 1) : ℝ) / (k : ℝ) =
        (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      rw [eq_div_iff hM1, Finset.sum_mul]
      have hterm : ∑ k ∈ Finset.Icc 1 (M + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose M (k - 1) : ℝ) / (k : ℝ) * ((M + 1 : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 (M + 1), (-1 : ℝ) ^ (k + 1) * (Nat.choose (M + 1) k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
        have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have habs : ((M + 1 : ℕ) : ℝ) * (Nat.choose M j : ℝ) =
            (Nat.choose (M + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq M j
        rw [Nat.add_sub_cancel]
        calc (-1 : ℝ) ^ (j + 1 + 1) * (Nat.choose M j : ℝ) / ((j + 1 : ℕ) : ℝ) *
                ((M + 1 : ℕ) : ℝ)
            = (-1 : ℝ) ^ (j + 1 + 1) * (((M + 1 : ℕ) : ℝ) * (Nat.choose M j : ℝ)) /
                ((j + 1 : ℕ) : ℝ) := by ring
          _ = (-1 : ℝ) ^ (j + 1 + 1) *
                ((Nat.choose (M + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) /
                ((j + 1 : ℕ) : ℝ) := by rw [habs]
          _ = (-1 : ℝ) ^ (j + 1 + 1) * (Nat.choose (M + 1) (j + 1) : ℝ) := by
                field_simp [hj0]
      rw [hterm]
      have hbin : (0 : ℝ) = ∑ k ∈ Finset.range (M + 2),
          (-1 : ℝ) ^ k * (Nat.choose (M + 1) k : ℝ) := by
        simpa [neg_add_cancel, zero_pow (Nat.succ_ne_zero M)] using
          add_pow (-1 : ℝ) 1 (M + 1)
      rw [Finset.sum_range_succ'] at hbin
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
      have hshift : ∑ k ∈ Finset.Icc 1 (M + 1),
            (-1 : ℝ) ^ (k + 1) * (Nat.choose (M + 1) k : ℝ) =
          -(∑ j ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (M + 1) (j + 1) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
            Nat.add_sub_cancel j 1⟩
        · intro k hk
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
          rw [Nat.add_sub_cancel, pow_succ]; ring
      linarith
    rw [hsplit, hfirst, hsecond, hIcc, Finset.sum_insert hnotmem, add_comm]

/-- Closed evaluation of `obtuseAsymptoticSum P α` when all angles equal the regular `M`-gon
interior angle `π * (1 - 2 / M)`. -/
theorem obtuseAsymptoticSum_regular_angles {M : ℕ} (P : ℝ) {α : Fin M → ℝ}
    (hα : ∀ i : Fin M, α i = Real.pi * (1 - 2 / (M : ℝ))) :
    obtuseAsymptoticSum P α =
      P * Real.sin (2 * Real.pi / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
  have hsin : ∀ i : Fin M, Real.sin (α i) = Real.sin (2 * Real.pi / (M : ℝ)) := fun i ↦ by
    rw [hα i, show Real.pi * (1 - 2 / (M : ℝ)) = Real.pi - 2 * Real.pi / (M : ℝ) by ring,
      Real.sin_pi_sub]
  rw [obtuseAsymptoticSum_def]
  have hinner : ∀ k ∈ Finset.Icc 1 M,
      ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ =
        (Nat.choose M k : ℝ) * (Real.sin (2 * Real.pi / (M : ℝ)) / (k : ℝ)) := fun k _ ↦ by
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹ = Real.sin (2 * Real.pi / (M : ℝ)) / (k : ℝ) := by
      intro s hs
      simp_rw [hsin]
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul, mul_inv, inv_inv,
        mul_comm, ← div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      nsmul_eq_mul]
  calc P * ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) *
        ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k, (∑ i ∈ s, (Real.sin (α i))⁻¹)⁻¹
      = P * ∑ k ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi / (M : ℝ)) *
          ((-1 : ℝ) ^ (k + 1) * (Nat.choose M k : ℝ) / (k : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hinner k hk]; ring
    _ = P * Real.sin (2 * Real.pi / (M : ℝ)) *
          ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * (Nat.choose M k : ℝ) / (k : ℝ) := by
        rw [← Finset.mul_sum, mul_assoc]
    _ = P * Real.sin (2 * Real.pi / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
        rw [sum_alternating_choose_div_eq_harmonic]

/-- Jordan-inequality lower bound `4 / M ≤ sin (2 * π / M)` for all `4 ≤ M`. -/
theorem four_div_le_sin_two_pi_div {M : ℕ} (hM : 4 ≤ M) :
    4 / (M : ℝ) ≤ Real.sin (2 * Real.pi / (M : ℝ)) := by
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hx0 : 0 ≤ 2 * Real.pi / (M : ℝ) := by positivity
  have hx_le : 2 * Real.pi / (M : ℝ) ≤ Real.pi / 2 :=
    (div_le_div_iff₀ hM_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  have h := Real.mul_le_sin hx0 hx_le
  rwa [show 2 / Real.pi * (2 * Real.pi / (M : ℝ)) = 4 / (M : ℝ) by
    field_simp [Real.pi_pos.ne', hM_pos.ne']; ring] at h

/-- Upper bound `sin (2 * π / M) ≤ 2 * π / M` for every `M : ℕ`. -/
theorem sin_two_pi_div_le_two_pi_div (M : ℕ) :
    Real.sin (2 * Real.pi / (M : ℝ)) ≤ 2 * Real.pi / (M : ℝ) :=
  Real.sin_le (by positivity)

/-- Lower bound `log M ≤ ∑ k ∈ Icc 1 M, 1 / k` for every `1 ≤ M`. -/
theorem log_le_harmonic_sum {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log hM_pos (by push_cast; linarith)
  have h2 := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h2
  simpa only [one_div, Rat.cast_inv, Rat.cast_natCast] using h1.trans h2

/-- Upper bound `∑ k ∈ Icc 1 M, 1 / k ≤ 2 * log M` for every `3 ≤ M`. -/
theorem harmonic_sum_le_two_mul_log {M : ℕ} (hM : 3 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (M : ℝ) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hone_le : (1 : ℝ) ≤ Real.log (M : ℝ) := by
    have hlog := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hM3)
    rwa [Real.log_exp] at hlog
  have hharm := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
  have hharm' : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
    simpa only [one_div, Rat.cast_inv, Rat.cast_natCast] using hharm
  linarith

private lemma regular_angles_limit_integral_bounds {M : ℕ} (hM : 4 ≤ M) {P : ℝ} (hP : 0 ≤ P)
    {α : Fin M → ℝ} (hα : ∀ i : Fin M, α i = Real.pi * (1 - 2 / (M : ℝ))) :
    (4 / 5 : ℝ) * P * (Real.log (M : ℝ) / (M : ℝ)) ≤
        P * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))))) ∧
      P * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (α i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (α i)))))) ≤
        (4 * Real.pi) * P * (Real.log (M : ℝ) / (M : ℝ)) := by
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_pos : (0 : ℝ) < M := by linarith
  have hα_Ico : ∀ i : Fin M, α i ∈ Set.Ico (Real.pi / 2) Real.pi := fun i ↦ by
    rw [hα i]
    have h2M_le : 2 / (M : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hM_pos two_pos).mpr (by linarith)
    have h2M_pos : 0 < 2 / (M : ℝ) := by positivity
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨hlo, hhi⟩ := obtuse_limit_integral_bounds hP hα_Ico
  rw [obtuseAsymptoticSum_regular_angles P hα] at hlo hhi
  have hsin_lo : 4 / (M : ℝ) ≤ Real.sin (2 * Real.pi / (M : ℝ)) :=
    four_div_le_sin_two_pi_div hM
  have hsin_hi : Real.sin (2 * Real.pi / (M : ℝ)) ≤ 2 * Real.pi / (M : ℝ) :=
    sin_two_pi_div_le_two_pi_div M
  have hharm_lo : Real.log (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) :=
    log_le_harmonic_sum (by omega)
  have hharm_hi : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (M : ℝ) :=
    harmonic_sum_le_two_mul_log (by omega)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by linarith)
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi / (M : ℝ)) := le_trans (by positivity) hsin_lo
  have hharm_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := hlog_nn.trans hharm_lo
  constructor
  · have hprod_lo : (4 / (M : ℝ)) * Real.log (M : ℝ) ≤
        Real.sin (2 * Real.pi / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) :=
      mul_le_mul hsin_lo hharm_lo hlog_nn hsin_nn
    have hscale : (4 / 5 : ℝ) * P * (Real.log (M : ℝ) / (M : ℝ)) ≤
        (1 / 5 : ℝ) * (P * Real.sin (2 * Real.pi / (M : ℝ)) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) := by
      rw [show (4 / 5 : ℝ) * P * (Real.log (M : ℝ) / (M : ℝ)) =
          (1 / 5 : ℝ) * (P * ((4 / (M : ℝ)) * Real.log (M : ℝ))) by ring, mul_assoc P]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_lo hP) (by norm_num)
    exact hscale.trans hlo
  · have hprod_hi :
        Real.sin (2 * Real.pi / (M : ℝ)) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤
          (2 * Real.pi / (M : ℝ)) * (2 * Real.log (M : ℝ)) :=
      mul_le_mul hsin_hi hharm_hi hharm_nn (by positivity)
    have hscale : P * Real.sin (2 * Real.pi / (M : ℝ)) *
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤
        (4 * Real.pi) * P * (Real.log (M : ℝ) / (M : ℝ)) := by
      rw [show (4 * Real.pi) * P * (Real.log (M : ℝ) / (M : ℝ)) =
          P * ((2 * Real.pi / (M : ℝ)) * (2 * Real.log (M : ℝ))) by ring, mul_assoc P]
      exact mul_le_mul_of_nonneg_left hprod_hi hP
    exact hhi.trans hscale

/-- Explicit two-sided asymptotic bounds with absolute constants `4 / 5` and `4 * π` for the
limiting integral of every nondegenerate regular `M`-gon (`4 ≤ M`). -/
theorem regular_polygon_limit_integral_bounds {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)}
    {poly : Polygon E₂ M} (hM : 4 ≤ M) (hnd : poly.HasNondegenerateEdges)
    (hreg : poly.IsRegular o) :
    (4 / 5 : ℝ) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤
        poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ∧
      poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
            Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ≤
        (4 * Real.pi) * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) :=
  regular_angles_limit_integral_bounds hM poly.perimeter_nonneg
    (vertexAngle_of_isRegular (by omega) hnd hreg)

/-- Explicit two-sided asymptotic bounds with absolute constants `4 / 5` and `4 * π` specialized
to the canonical regular `M`-gon `Polygon.regular M c r θ₀` (`4 ≤ M`, `0 < r`). -/
theorem regular_limit_integral_bounds {M : ℕ} (hM : 4 ≤ M) (c : E₂) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    (4 / 5 : ℝ) * (Polygon.regular M c r θ₀).perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤
        (Polygon.regular M c r θ₀).perimeter * ∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - t * ∫ y in Set.Ioi
            (Metric.wedgeThreshold (vertexAngle (Polygon.regular M c r θ₀) i)),
            Real.exp (-(t * (y + Metric.wedgeIntercept y
              (vertexAngle (Polygon.regular M c r θ₀) i)))))) ∧
      (Polygon.regular M c r θ₀).perimeter * ∫ t in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
          (1 - t * ∫ y in Set.Ioi
            (Metric.wedgeThreshold (vertexAngle (Polygon.regular M c r θ₀) i)),
            Real.exp (-(t * (y + Metric.wedgeIntercept y
              (vertexAngle (Polygon.regular M c r θ₀) i)))))) ≤
        (4 * Real.pi) * (Polygon.regular M c r θ₀).perimeter * (Real.log (M : ℝ) / (M : ℝ)) :=
  regular_angles_limit_integral_bounds hM (Polygon.regular M c r θ₀).perimeter_nonneg
    (vertexAngle_regular (by omega) c hr θ₀)

/-- Uniform existential asymptotic bounds: there exist absolute constants `0 < c₁ ≤ c₂`
independent of `M` and the polygon such that the limiting integral for every nondegenerate
regular `M`-gon (`4 ≤ M`) is bounded between `c₁ * P * (log M / M)` and
`c₂ * P * (log M / M)`. -/
theorem exists_regular_polygon_limit_integral_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (M : ℕ), 4 ≤ M → ∀ (o : Orientation ℝ E₂ (Fin 2)) (poly : Polygon E₂ M),
        poly.HasNondegenerateEdges → poly.IsRegular o →
          c₁ * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) ≤
              poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
                (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
                  Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ∧
            poly.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin M,
                (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle poly i)),
                  Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle poly i)))))) ≤
              c₂ * poly.perimeter * (Real.log (M : ℝ) / (M : ℝ)) :=
  ⟨4 / 5, 4 * Real.pi, by norm_num, by linarith [Real.two_le_pi],
    fun _ hM _ _ hnd hreg ↦ regular_polygon_limit_integral_bounds hM hnd hreg⟩

/-- Concrete non-vacuity witness on the unit-circumradius square `Polygon.regular 4 0 1 0`:
exact perimeter `4 * √2`, right interior angles `π / 2`, exact constant
`polygonObtuseAsymptoticConst = (25 / 3) * √2 > 0`, and both the obtuse inclusion-exclusion
bounds and the regular `log M / M` asymptotic bounds. -/
theorem regular_four_asymptotics_witness :
    let Q := Polygon.regular 4 (0 : E₂) 1 0
    Q.perimeter = 4 * Real.sqrt 2 ∧
      (∀ i : Fin 4, vertexAngle Q i = Real.pi / 2) ∧
      polygonObtuseAsymptoticConst Q = (25 / 3 : ℝ) * Real.sqrt 2 ∧
      0 < polygonObtuseAsymptoticConst Q ∧
      ((1 / 5 : ℝ) * polygonObtuseAsymptoticConst Q ≤
          Q.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin 4,
            (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle Q i)),
              Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle Q i)))))) ∧
        Q.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin 4,
            (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle Q i)),
              Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle Q i)))))) ≤
          polygonObtuseAsymptoticConst Q) ∧
      ((4 / 5 : ℝ) * Q.perimeter * (Real.log (4 : ℝ) / (4 : ℝ)) ≤
          Q.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin 4,
            (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle Q i)),
              Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle Q i)))))) ∧
        Q.perimeter * ∫ r in Set.Ioi (0 : ℝ), (1 - ∏ i : Fin 4,
            (1 - r * ∫ y in Set.Ioi (Metric.wedgeThreshold (vertexAngle Q i)),
              Real.exp (-(r * (y + Metric.wedgeIntercept y (vertexAngle Q i)))))) ≤
          (4 * Real.pi) * Q.perimeter * (Real.log (4 : ℝ) / (4 : ℝ))) := by
  intro Q
  have hper : Q.perimeter = 4 * Real.sqrt 2 := by
    dsimp [Q]
    rw [Polygon.perimeter_regular (by omega) 0 zero_le_one 0, Nat.cast_ofNat,
      Real.sin_pi_div_four]
    ring
  have hang : ∀ i : Fin 4, vertexAngle Q i = Real.pi / 2 := fun i ↦ by
    dsimp [Q]
    rw [vertexAngle_regular (by omega) 0 zero_lt_one 0 i]
    norm_num
    ring
  have hconst : polygonObtuseAsymptoticConst Q = (25 / 3 : ℝ) * Real.sqrt 2 := by
    rw [polygonObtuseAsymptoticConst_def,
      obtuseAsymptoticSum_regular_angles Q.perimeter
        (vertexAngle_regular (by omega) 0 zero_lt_one 0),
      hper]
    have hsin : Real.sin (2 * Real.pi / ((4 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring, Real.sin_pi_div_two]
    have hharm : ∑ k ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / (k : ℝ) = 25 / 12 := by
      have hset : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
      rw [hset]
      norm_num
    rw [hsin, hharm]
    ring
  have hpos : 0 < polygonObtuseAsymptoticConst Q := by
    rw [hconst]; positivity
  have hcor3 := polygon_obtuse_limit_integral_bounds
    (Polygon.isStrictlyPosConvex_regular (n := 4) (by omega) 0 zero_lt_one 0)
    (fun i ↦ (hang i).ge)
  have hcor4 := regular_limit_integral_bounds (M := 4) le_rfl (0 : E₂) zero_lt_one 0
  rw [Nat.cast_ofNat] at hcor4
  exact ⟨hper, hang, hconst, hpos, hcor3, hcor4⟩

end RegularAsymptotics

end Papers.arxiv_2404_02870
