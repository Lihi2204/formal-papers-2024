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

public import Papers.arxiv_2404_02870.PolygonPointProcess

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Limiting Distribution of the Rescaled Hausdorff Distance on Planar Polygons

Proof of the limiting distribution theorem (Proof of Theorem 1) for the random boundary
polytope `K_n = Convex.randomBoundaryHull n ω` on a strictly positively convex planar polygon
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) M`
(`2024-04-03_convex-app-hausdorff.tex`, Theorem 1):
* **Vertex tail probability and limiting CDF**: `vertexTailProb α r`, agreement with
  `paperWedgeIntercept`, integrability, exponential upper bounds, strict `< 1` bound for `r > 0`,
  continuity on `(0, ∞)`, and the product limiting CDF `polygonLimitCdf poly r`.
* **Monotone step-function sandwich**: uniform-continuity approximation of `vertexTailProb α s`
  from above and below by finite Riemann-Stieltjes step sums over disjoint intervals
  `(z_j, z_{j+1}]` (plus an outer tail `(R, ∞)`), valid for both acute and obtuse angles
  `α ∈ (0, π)`.
* **Distributional convergence (Proof of Theorem 1)**: convergence of
  `ℙ(n * δ_H(poly.hull ℝ, K_n) ≤ r)` to `polygonLimitCdf poly (r / poly.perimeter)` for every
  `r > 0`, in both real-valued (`toReal`) and `ℝ≥0∞` forms, and specialized to perimeter `1`.

## Main declarations

* `Papers.arxiv_2404_02870.vertexTailProb`,
  `Papers.arxiv_2404_02870.vertexTailProb_def`,
  `Papers.arxiv_2404_02870.vertexTailProb_eq_paperWedgeIntercept`,
  `Papers.arxiv_2404_02870.integrableOn_exp_neg_wedge`,
  `Papers.arxiv_2404_02870.vertexTailProb_nonneg`,
  `Papers.arxiv_2404_02870.vertexTailProb_le_exp_neg_mul_wedgeThreshold`,
  `Papers.arxiv_2404_02870.vertexTailProb_le_exp_neg`,
  `Papers.arxiv_2404_02870.vertexTailProb_lt_one`,
  `Papers.arxiv_2404_02870.continuousOn_vertexTailProb`.
* `Papers.arxiv_2404_02870.polygonLimitCdf`,
  `Papers.arxiv_2404_02870.polygonLimitCdf_def`,
  `Papers.arxiv_2404_02870.polygonLimitCdf_nonneg`,
  `Papers.arxiv_2404_02870.polygonLimitCdf_le_one`,
  `Papers.arxiv_2404_02870.one_sub_polygonLimitCdf_le`,
  `Papers.arxiv_2404_02870.continuousOn_polygonLimitCdf`.
* `Papers.arxiv_2404_02870.tendsto_boundarySampleMeasure_hausdorffDist_le_toReal`,
  `Papers.arxiv_2404_02870.tendsto_boundarySampleMeasure_hausdorffDist_le`,
  `Papers.arxiv_2404_02870.tendsto_boundarySampleMeasure_hausdorffDist_le_of_perimeter_eq_one`.

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Theorem 1 and its distributional convergence limit (Proof of Theorem 1, lines 430–565):
  `vertexTailProb`, `polygonLimitCdf`, `tendsto_boundarySampleMeasure_hausdorffDist_le_toReal`,
  `tendsto_boundarySampleMeasure_hausdorffDist_le`,
  `tendsto_boundarySampleMeasure_hausdorffDist_le_of_perimeter_eq_one`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology EuclideanGeometry

namespace Papers.arxiv_2404_02870

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Vertex tail probability and limiting CDF -/

section LimitCdf

/-- Limiting per-vertex exceedance probability
`r * ∫ y in (Metric.wedgeThreshold α, ∞), exp (-r * (y + Metric.wedgeIntercept y α))`. -/
noncomputable def vertexTailProb (α r : ℝ) : ℝ :=
  r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
    Real.exp (-(r * (y + Metric.wedgeIntercept y α)))

/-- Definitional unfolding of `vertexTailProb`. -/
theorem vertexTailProb_def (α r : ℝ) :
    vertexTailProb α r =
      r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) := rfl

/-- `vertexTailProb` agrees with the rationalized `paperWedgeIntercept` integral formula. -/
theorem vertexTailProb_eq_paperWedgeIntercept {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (r : ℝ) :
    vertexTailProb α r =
      r * ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + paperWedgeIntercept y α))) := by
  rw [vertexTailProb_def,
    setIntegral_congr_paperWedgeIntercept hα (fun y w ↦ Real.exp (-(r * (y + w))))]

/-- Integrability of `y ↦ exp (-r * (y + Metric.wedgeIntercept y α))` on
`(Metric.wedgeThreshold α, ∞)` for `α ∈ (0, π)` and `r > 0`. -/
theorem integrableOn_exp_neg_wedge {α r : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(r * (y + Metric.wedgeIntercept y α))))
      (Set.Ioi (Metric.wedgeThreshold α)) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.exp (-(r * (y + Metric.wedgeIntercept y α))))
      (Set.Ioi (Metric.wedgeThreshold α)) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (continuousOn_id.add (Metric.continuousOn_wedgeIntercept hα))).neg)
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hw : 0 ≤ Metric.wedgeIntercept y α :=
    zero_le_one.trans (Metric.one_le_wedgeIntercept hα hy)
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Nonnegativity of `vertexTailProb α r` for `0 ≤ r`. -/
theorem vertexTailProb_nonneg {α r : ℝ} (hr : 0 ≤ r) : 0 ≤ vertexTailProb α r :=
  mul_nonneg hr (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le)

/-- Sharp exponential upper bound `vertexTailProb α r ≤ exp (-r * (Metric.wedgeThreshold α + 1))`
for `α ∈ (0, π)` and `r > 0`. -/
theorem vertexTailProb_le_exp_neg_mul_wedgeThreshold {α r : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (hr : 0 < r) :
    vertexTailProb α r ≤ Real.exp (-(r * (Metric.wedgeThreshold α + 1))) := by
  rw [vertexTailProb_def]
  have hint_dom : IntegrableOn (fun y : ℝ ↦ Real.exp (-r) * Real.exp (-r * y))
      (Set.Ioi (Metric.wedgeThreshold α)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α)).const_mul _
  have hmono : ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α))) ≤
      ∫ y in Set.Ioi (Metric.wedgeThreshold α), Real.exp (-r) * Real.exp (-r * y) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_wedge hα hr) hint_dom measurableSet_Ioi
      fun y hy ↦ ?_
    rw [← Real.exp_add]
    have hw : 1 ≤ Metric.wedgeIntercept y α := Metric.one_le_wedgeIntercept hα hy
    exact Real.exp_le_exp.mpr (by nlinarith)
  have heval : r * ∫ y in Set.Ioi (Metric.wedgeThreshold α), Real.exp (-r) * Real.exp (-r * y) =
      Real.exp (-(r * (Metric.wedgeThreshold α + 1))) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) (Metric.wedgeThreshold α)]
    have hmul : r * (Real.exp (-r) * (-Real.exp (-r * Metric.wedgeThreshold α) / -r)) =
        Real.exp (-r) * Real.exp (-r * Metric.wedgeThreshold α) := by
      field_simp [hr.ne']
    rw [hmul, ← Real.exp_add]
    congr 1; ring
  exact (mul_le_mul_of_nonneg_left hmono hr.le).trans_eq heval

/-- Exponential upper bound `vertexTailProb α r ≤ exp (-r)` for `α ∈ (0, π)` and `0 ≤ r`. -/
theorem vertexTailProb_le_exp_neg {α r : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hr : 0 ≤ r) :
    vertexTailProb α r ≤ Real.exp (-r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [vertexTailProb_def]
  · refine (vertexTailProb_le_exp_neg_mul_wedgeThreshold hα hr_pos).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith [Metric.one_le_wedgeThreshold hα])

/-- Strict `< 1` bound for `vertexTailProb α r` when `α ∈ (0, π)` and `r > 0`. -/
theorem vertexTailProb_lt_one {α r : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hr : 0 < r) :
    vertexTailProb α r < 1 :=
  (vertexTailProb_le_exp_neg hα hr.le).trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))

/-- Continuity of `r ↦ vertexTailProb α r` on `(0, ∞)` for every `α ∈ (0, π)`. -/
theorem continuousOn_vertexTailProb {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    ContinuousOn (fun r : ℝ ↦ vertexTailProb α r) (Set.Ioi 0) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := Set.mem_Ioi.mp hr₀
  have hhalf_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  let s : Set ℝ := Set.Ioi (r₀ / 2)
  have hdom : ContinuousOn (fun r : ℝ ↦ ∫ y in Set.Ioi (Metric.wedgeThreshold α),
        Real.exp (-(r * (y + Metric.wedgeIntercept y α)))) s := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun y : ℝ ↦ Real.exp (-(r₀ / 2) * y)) ?_ ?_
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hhalf_pos) (Metric.wedgeThreshold α)) ?_
    · intro r hr
      exact (integrableOn_exp_neg_wedge hα (hhalf_pos.trans hr)).aestronglyMeasurable
    · intro r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hy_pos : 0 < y := (Metric.wedgeThreshold_pos hα).trans hy
      have hw_nn : 0 ≤ Metric.wedgeIntercept y α :=
        zero_le_one.trans (Metric.one_le_wedgeIntercept hα hy)
      have hr_gt : r₀ / 2 < r := hr
      exact Real.exp_le_exp.mpr (by nlinarith)
    · filter_upwards with y
      fun_prop
  have hcont_at : ContinuousAt (fun r : ℝ ↦ vertexTailProb α r) r₀ := by
    have hs_mem : s ∈ nhds r₀ := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
    exact continuousAt_id.mul (hdom.continuousAt hs_mem)
  exact hcont_at.continuousWithinAt

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Limiting cumulative distribution function
`∏ i : Fin M, (1 - vertexTailProb (vertexAngle poly i) r)` of the normalized Hausdorff distance. -/
noncomputable def polygonLimitCdf (poly : Polygon E₂ M) (r : ℝ) : ℝ :=
  ∏ i : Fin M, (1 - vertexTailProb (vertexAngle poly i) r)

/-- Definitional unfolding of `polygonLimitCdf`. -/
theorem polygonLimitCdf_def (poly : Polygon E₂ M) (r : ℝ) :
    polygonLimitCdf poly r = ∏ i : Fin M, (1 - vertexTailProb (vertexAngle poly i) r) := rfl

/-- Nonnegativity of `polygonLimitCdf poly r` for `0 ≤ r`. -/
theorem polygonLimitCdf_nonneg (hpoly : poly.IsStrictlyPosConvex o) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ polygonLimitCdf poly r := by
  rw [polygonLimitCdf_def]
  refine Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  exact (vertexTailProb_le_exp_neg (vertexAngle_mem_Ioo hpoly i) hr).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))

/-- Upper bound `polygonLimitCdf poly r ≤ 1` for `0 ≤ r`. -/
theorem polygonLimitCdf_le_one (hpoly : poly.IsStrictlyPosConvex o) {r : ℝ} (hr : 0 ≤ r) :
    polygonLimitCdf poly r ≤ 1 := by
  rw [polygonLimitCdf_def]
  refine Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr ?_) (fun i _ ↦ ?_)
  · exact (vertexTailProb_le_exp_neg (vertexAngle_mem_Ioo hpoly i) hr).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  · linarith [vertexTailProb_nonneg (α := vertexAngle poly i) hr]

private lemma one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, (1 - p i) ≤ ∑ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a s)
      have ha1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a s)
      have hprod_le : ∏ i ∈ s, (1 - p i) ≤ 1 := Finset.prod_le_one₀
        (fun i hi ↦ sub_nonneg.mpr (hp1 i (Finset.mem_insert_of_mem hi)))
        (fun i hi ↦ by linarith [hp0 i (Finset.mem_insert_of_mem hi)])
      have hih := ih (fun i hi ↦ hp0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hp1 i (Finset.mem_insert_of_mem hi))
      nlinarith

/-- Exponential upper bound `1 - polygonLimitCdf poly r ≤ M * exp (-r)` for `0 ≤ r`. -/
theorem one_sub_polygonLimitCdf_le (hpoly : poly.IsStrictlyPosConvex o) {r : ℝ} (hr : 0 ≤ r) :
    1 - polygonLimitCdf poly r ≤ (M : ℝ) * Real.exp (-r) := by
  rw [polygonLimitCdf_def]
  have h1 := one_sub_prod_one_sub_le_sum (Finset.univ : Finset (Fin M))
    (p := fun i ↦ vertexTailProb (vertexAngle poly i) r)
    (fun i _ ↦ vertexTailProb_nonneg hr)
    (fun i _ ↦ (vertexTailProb_le_exp_neg (vertexAngle_mem_Ioo hpoly i) hr).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)))
  refine h1.trans ?_
  calc ∑ i : Fin M, vertexTailProb (vertexAngle poly i) r
      ≤ ∑ _i : Fin M, Real.exp (-r) :=
        Finset.sum_le_sum fun i _ ↦ vertexTailProb_le_exp_neg (vertexAngle_mem_Ioo hpoly i) hr
    _ = (M : ℝ) * Real.exp (-r) := by simp

private lemma continuousOn_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `r ↦ polygonLimitCdf poly r` on `(0, ∞)`. -/
theorem continuousOn_polygonLimitCdf (hpoly : poly.IsStrictlyPosConvex o) :
    ContinuousOn (fun r : ℝ ↦ polygonLimitCdf poly r) (Set.Ioi 0) := by
  rw [show (fun r : ℝ ↦ polygonLimitCdf poly r) =
      fun r ↦ ∏ i : Fin M, (1 - vertexTailProb (vertexAngle poly i) r) from rfl]
  exact continuousOn_finset_prod' Finset.univ fun i _ ↦
    continuousOn_const.sub (continuousOn_vertexTailProb (vertexAngle_mem_Ioo hpoly i))

end LimitCdf

/-! ### 2. Monotone step-function sandwich for `vertexTailProb` -/

section StepApprox

private lemma setIntegral_exp_mul_Ioc_eq {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    ∫ y in Set.Ioc a b, Real.exp (-(s * y)) = (Real.exp (-(s * a)) - Real.exp (-(s * b))) / s := by
  have hint_a : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y))) (Set.Ioi a) := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) a
  have hint_b : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y))) (Set.Ioi b) :=
    hint_a.mono_set (Set.Ioi_subset_Ioi hab)
  have hint_ab : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y))) (Set.Ioc a b) :=
    hint_a.mono_set Set.Ioc_subset_Ioi_self
  have hunion : ∫ y in Set.Ioi a, Real.exp (-(s * y)) =
      (∫ y in Set.Ioc a b, Real.exp (-(s * y))) + ∫ y in Set.Ioi b, Real.exp (-(s * y)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hab]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy)
      measurableSet_Ioi hint_ab hint_b
  have heval_a : ∫ y in Set.Ioi a, Real.exp (-(s * y)) = Real.exp (-(s * a)) / s := by
    simpa [neg_mul, neg_div_neg_eq] using integral_exp_mul_Ioi (neg_lt_zero.mpr hs) a
  have heval_b : ∫ y in Set.Ioi b, Real.exp (-(s * y)) = Real.exp (-(s * b)) / s := by
    simpa [neg_mul, neg_div_neg_eq] using integral_exp_mul_Ioi (neg_lt_zero.mpr hs) b
  rw [heval_a, heval_b] at hunion
  linarith [sub_div (Real.exp (-(s * a))) (Real.exp (-(s * b))) s]

private lemma setIntegral_Ioc_grid_sum {N : ℕ} {u : Fin (N + 1) → ℝ}
    (hu : ∀ k : Fin N, u k.castSucc ≤ u k.succ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioc (u 0) (u (Fin.last N)))) :
    ∫ y in Set.Ioc (u 0) (u (Fin.last N)), f y =
      ∑ k : Fin N, ∫ y in Set.Ioc (u k.castSucc) (u k.succ), f y := by
  induction N with
  | zero =>
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      simp [hlast]
  | succ N ih =>
      have hm : Monotone u := Fin.monotone_iff_le_succ.mpr hu
      let u' : Fin (N + 1) → ℝ := fun j ↦ u j.castSucc
      have hu' : ∀ k : Fin N, u' k.castSucc ≤ u' k.succ := fun k ↦ hu k.castSucc
      have h0_le : u 0 ≤ u (Fin.last N).castSucc := hm (Fin.zero_le _)
      have hlast_le : u (Fin.last N).castSucc ≤ u (Fin.last (N + 1)) := hu (Fin.last N)
      have hf1 : IntegrableOn f (Set.Ioc (u 0) (u (Fin.last N).castSucc)) :=
        hf.mono_set (Set.Ioc_subset_Ioc_right hlast_le)
      have hf2 : IntegrableOn f (Set.Ioc (u (Fin.last N).castSucc) (u (Fin.last (N + 1)))) :=
        hf.mono_set (Set.Ioc_subset_Ioc_left h0_le)
      have hsplit : Set.Ioc (u 0) (u (Fin.last (N + 1))) =
          Set.Ioc (u 0) (u (Fin.last N).castSucc) ∪
            Set.Ioc (u (Fin.last N).castSucc) (u (Fin.last (N + 1))) :=
        (Set.Ioc_union_Ioc_eq_Ioc h0_le hlast_le).symm
      rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf1 hf2]
      have hih := ih hu' (by simpa [u', Fin.castSucc_zero] using hf1)
      rw [Fin.sum_univ_castSucc]
      dsimp [u'] at hih
      rw [hih]
      rfl

private lemma sum_telescope_fin {N : ℕ} (g : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (g k.castSucc - g k.succ) = g 0 - g (Fin.last N) := by
  induction N with
  | zero =>
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      simp [hlast]
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      have h := ih (fun j ↦ g j.castSucc)
      change (∑ x : Fin N, (g x.castSucc.castSucc - g x.succ.castSucc)) +
          (g (Fin.last N).castSucc - g (Fin.last (N + 1))) = g 0 - g (Fin.last (N + 1))
      rw [h, Fin.castSucc_zero]
      ring

private lemma mul_setIntegral_exp_neg_add_Ioc_eq {s a b c : ℝ} (hs : 0 < s) (hab : a ≤ b) :
    s * ∫ y in Set.Ioc a b, Real.exp (-(s * (y + c))) =
      Real.exp (-(s * (a + c))) - Real.exp (-(s * (b + c))) := by
  have hfact : ∀ y : ℝ, Real.exp (-(s * (y + c))) =
      Real.exp (-(s * c)) * Real.exp (-(s * y)) := fun y ↦ by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfact]
  rw [integral_const_mul, setIntegral_exp_mul_Ioc_eq hs hab]
  have hmul : s * (Real.exp (-(s * c)) * ((Real.exp (-(s * a)) - Real.exp (-(s * b))) / s)) =
      Real.exp (-(s * c)) * Real.exp (-(s * a)) - Real.exp (-(s * c)) * Real.exp (-(s * b)) := by
    have hs' : s ≠ 0 := hs.ne'
    field_simp [hs']
  rw [hmul, ← Real.exp_add, ← Real.exp_add,
    show -(s * c) + -(s * a) = -(s * (a + c)) by ring,
    show -(s * c) + -(s * b) = -(s * (b + c)) by ring]

private lemma exists_uniform_grid_exp_wedgeIntercept {α s δ : ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (hs : 0 < s) (hδ : 0 < δ) :
    ∃ (ε R : ℝ) (N : ℕ) (u : Fin (N + 1) → ℝ),
      0 < ε ∧ Metric.wedgeThreshold α + ε < R ∧
      Real.exp (-(s * Metric.wedgeThreshold α)) -
          Real.exp (-(s * (Metric.wedgeThreshold α + ε))) < δ / 4 ∧
      Real.exp (-(s * R)) < δ / 4 ∧
      u 0 = Metric.wedgeThreshold α + ε ∧
      u (Fin.last N) = R ∧
      (∀ k : Fin N, u k.castSucc ≤ u k.succ) ∧
      (∀ k : Fin N,
        Real.exp (-(s * Metric.wedgeIntercept (u k.succ) α)) -
          Real.exp (-(s * Metric.wedgeIntercept (u k.castSucc) α)) ≤ δ / 4) := by
  set ℓ : ℝ := Metric.wedgeThreshold α
  have hcont_eps : ContinuousAt (fun t : ℝ ↦ Real.exp (-(s * (ℓ + t)))) 0 := by fun_prop
  have hmem_eps : Set.Ioo (Real.exp (-(s * ℓ)) - δ / 4) (Real.exp (-(s * ℓ)) + δ / 4) ∈
      nhds (Real.exp (-(s * (ℓ + 0)))) := by
    rw [add_zero]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp (hcont_eps.preimage_mem_nhds hmem_eps)
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_bound : Real.exp (-(s * ℓ)) - Real.exp (-(s * (ℓ + ε))) < δ / 4 := by
    have hmem : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith
    linarith [(hε₀_sub hmem).1]
  have hlim_R : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(s * t))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hs tendsto_id))
  obtain ⟨R₀, hR₀⟩ :=
    Filter.eventually_atTop.mp (hlim_R.eventually (Iio_mem_nhds (by positivity : 0 < δ / 4)))
  let R : ℝ := max (ℓ + ε + 1) R₀
  have hR_gt : ℓ + ε < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_bound : Real.exp (-(s * R)) < δ / 4 := hR₀ R (le_max_right _ _)
  let g : ℝ → ℝ := fun y ↦ Real.exp (-(s * Metric.wedgeIntercept y α))
  have hg_cont : ContinuousOn g (Set.Icc (ℓ + ε) R) := by
    have hsub : Set.Icc (ℓ + ε) R ⊆ Set.Ioi ℓ := fun y hy ↦ Set.mem_Ioi.mpr (by linarith [hy.1])
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul ((Metric.continuousOn_wedgeIntercept hα).mono hsub)).neg)
  have hg_uc := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont)
  obtain ⟨η, hη_pos, hη⟩ := hg_uc (δ / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((R - (ℓ + ε)) / η)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hstep_lt : (R - (ℓ + ε)) / (N : ℝ) < η := by
    have hN_gt : (R - (ℓ + ε)) / η < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hη_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
  let u : Fin (N + 1) → ℝ := fun j ↦ (ℓ + ε) + ((j : ℕ) : ℝ) / (N : ℝ) * (R - (ℓ + ε))
  have hu0 : u 0 = ℓ + ε := by simp [u]
  have hu_last : u (Fin.last N) = R := by
    simp only [u, Fin.val_last, div_self hN_pos.ne', one_mul]; ring
  have hu_mono : ∀ k : Fin N, u k.castSucc ≤ u k.succ := fun k ↦ by
    dsimp [u]
    have hle : ((k.castSucc : ℕ) : ℝ) ≤ ((k.succ : ℕ) : ℝ) := by
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hN_pos.le)
        (sub_nonneg.mpr hR_gt.le)) (ℓ + ε)
  have hu_mem : ∀ j : Fin (N + 1), u j ∈ Set.Icc (ℓ + ε) R := fun j ↦ by
    have hm : Monotone u := Fin.monotone_iff_le_succ.mpr hu_mono
    exact ⟨hu0 ▸ hm (Fin.zero_le j), hu_last ▸ hm (Fin.le_last j)⟩
  have hg_diff : ∀ k : Fin N, g (u k.succ) - g (u k.castSucc) ≤ δ / 4 := fun k ↦ by
    have hu_dist : dist (u k.castSucc) (u k.succ) < η := by
      rw [Real.dist_eq]
      have hdiff : u k.castSucc - u k.succ = -((R - (ℓ + ε)) / (N : ℝ)) := by
        dsimp [u]; simp only [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
      rw [hdiff, abs_neg, abs_of_pos (div_pos (sub_pos.mpr hR_gt) hN_pos)]
      exact hstep_lt
    have hdist := hη (u k.castSucc) (hu_mem k.castSucc) (u k.succ) (hu_mem k.succ) hu_dist
    rw [Real.dist_eq] at hdist
    linarith [(abs_le.mp hdist.le).1]
  exact ⟨ε, R, N, u, hε_pos, hR_gt, hε_bound, hR_bound, hu0, hu_last, hu_mono, hg_diff⟩

private lemma step_lower_le_vertexTailProb {α s : ℝ} {N : ℕ} {u : Fin (N + 1) → ℝ}
    {c_low : Fin N → ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hs : 0 < s)
    (hu0 : Metric.wedgeThreshold α < u 0) (hu_mono : ∀ k : Fin N, u k.castSucc ≤ u k.succ)
    (hclow_ge : ∀ (k : Fin N) (y : ℝ), y ∈ Set.Ioc (u k.castSucc) (u k.succ) →
      Metric.wedgeIntercept y α ≤ c_low k) :
    (∑ k : Fin N, (Real.exp (-(s * (u k.castSucc + c_low k))) -
        Real.exp (-(s * (u k.succ + c_low k))))) ≤ vertexTailProb α s := by
  set ℓ : ℝ := Metric.wedgeThreshold α
  let f : ℝ → ℝ := fun y ↦ Real.exp (-(s * (y + Metric.wedgeIntercept y α)))
  have hf_int : IntegrableOn f (Set.Ioi ℓ) := integrableOn_exp_neg_wedge hα hs
  have hm : Monotone u := Fin.monotone_iff_le_succ.mpr hu_mono
  have hf_Ioc : IntegrableOn f (Set.Ioc (u 0) (u (Fin.last N))) :=
    hf_int.mono_set (fun y hy ↦ Set.mem_Ioi.mpr (hu0.trans hy.1))
  have hterm_le : ∀ k : Fin N,
      Real.exp (-(s * (u k.castSucc + c_low k))) - Real.exp (-(s * (u k.succ + c_low k))) ≤
        s * ∫ y in Set.Ioc (u k.castSucc) (u k.succ), f y := fun k ↦ by
    rw [← mul_setIntegral_exp_neg_add_Ioc_eq hs (hu_mono k)]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have hint_const : IntegrableOn (fun y ↦ Real.exp (-(s * (y + c_low k))))
        (Set.Ioc (u k.castSucc) (u k.succ)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hint_fk : IntegrableOn f (Set.Ioc (u k.castSucc) (u k.succ)) :=
      hf_int.mono_set (fun y hy ↦ Set.mem_Ioi.mpr ((hu0.trans_le (hm (Fin.zero_le _))).trans hy.1))
    refine setIntegral_mono_on hint_const hint_fk measurableSet_Ioc fun y hy ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hclow_ge k y hy])
  calc ∑ k : Fin N, (Real.exp (-(s * (u k.castSucc + c_low k))) -
          Real.exp (-(s * (u k.succ + c_low k))))
      ≤ ∑ k : Fin N, s * ∫ y in Set.Ioc (u k.castSucc) (u k.succ), f y :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
    _ = s * ∑ k : Fin N, ∫ y in Set.Ioc (u k.castSucc) (u k.succ), f y :=
        (Finset.mul_sum _ _ _).symm
    _ = s * ∫ y in Set.Ioc (u 0) (u (Fin.last N)), f y := by
        rw [setIntegral_Ioc_grid_sum hu_mono hf_Ioc]
    _ ≤ s * ∫ y in Set.Ioi ℓ, f y := by
        refine mul_le_mul_of_nonneg_left ?_ hs.le
        exact setIntegral_mono_set hf_int (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun y hy ↦ Set.mem_Ioi.mpr (hu0.trans (Set.mem_Ioc.mp hy).1))
    _ = vertexTailProb α s := rfl

private lemma vertexTailProb_le_step_upper {α s R : ℝ} {K : ℕ} {z_up : Fin (K + 1) → ℝ}
    {c_up : Fin K → ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (hs : 0 < s)
    (hR : Metric.wedgeThreshold α ≤ R) (hzup0 : z_up 0 = Metric.wedgeThreshold α)
    (hzup_last : z_up (Fin.last K) = R) (hzup_mono : ∀ k : Fin K, z_up k.castSucc ≤ z_up k.succ)
    (hcup_le : ∀ (k : Fin K) (y : ℝ), y ∈ Set.Ioc (z_up k.castSucc) (z_up k.succ) →
      c_up k ≤ Metric.wedgeIntercept y α) :
    vertexTailProb α s ≤ (∑ k : Fin K,
      (Real.exp (-(s * (z_up k.castSucc + c_up k))) -
        Real.exp (-(s * (z_up k.succ + c_up k))))) + Real.exp (-(s * R)) := by
  set ℓ : ℝ := Metric.wedgeThreshold α
  let f : ℝ → ℝ := fun y ↦ Real.exp (-(s * (y + Metric.wedgeIntercept y α)))
  have hf_int : IntegrableOn f (Set.Ioi ℓ) := integrableOn_exp_neg_wedge hα hs
  have hsplit_top : ∫ y in Set.Ioi ℓ, f y = (∫ y in Set.Ioc ℓ R, f y) + ∫ y in Set.Ioi R, f y := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx.2 hy)
      measurableSet_Ioi (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hR))
  have htail : s * ∫ y in Set.Ioi R, f y ≤ Real.exp (-(s * R)) := by
    have hint_exp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y))) (Set.Ioi R) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) R
    have hmono := setIntegral_mono_on (hf_int.mono_set (Set.Ioi_subset_Ioi hR))
      hint_exp measurableSet_Ioi fun y hy ↦ by
        have hw : 0 ≤ Metric.wedgeIntercept y α :=
          zero_le_one.trans (Metric.one_le_wedgeIntercept hα (hR.trans_lt (Set.mem_Ioi.mp hy)))
        exact Real.exp_le_exp.mpr (by nlinarith)
    have heval : s * ∫ y in Set.Ioi R, Real.exp (-(s * y)) = Real.exp (-(s * R)) := by
      have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hs) R
      simp only [neg_mul] at h
      rw [h]; field_simp [hs.ne']
    exact (mul_le_mul_of_nonneg_left hmono hs.le).trans_eq heval
  have hbody : s * ∫ y in Set.Ioc ℓ R, f y ≤ ∑ k : Fin K,
      (Real.exp (-(s * (z_up k.castSucc + c_up k))) -
        Real.exp (-(s * (z_up k.succ + c_up k)))) := by
    have hIoc_eq : Set.Ioc ℓ R = Set.Ioc (z_up 0) (z_up (Fin.last K)) := by rw [hzup0, hzup_last]
    rw [hIoc_eq, setIntegral_Ioc_grid_sum hzup_mono
        (hf_int.mono_set (by rw [← hIoc_eq]; exact Set.Ioc_subset_Ioi_self)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_setIntegral_exp_neg_add_Ioc_eq hs (hzup_mono k)]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have hint_fk : IntegrableOn f (Set.Ioc (z_up k.castSucc) (z_up k.succ)) :=
      hf_int.mono_set (fun y hy ↦
        lt_of_le_of_lt (hzup0 ▸ Fin.monotone_iff_le_succ.mpr hzup_mono (Fin.zero_le _)) hy.1)
    have hint_const : IntegrableOn (fun y ↦ Real.exp (-(s * (y + c_up k))))
        (Set.Ioc (z_up k.castSucc) (z_up k.succ)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine setIntegral_mono_on hint_fk hint_const measurableSet_Ioc fun y hy ↦ ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hcup_le k y hy])
  rw [vertexTailProb_def, hsplit_top, mul_add]
  exact add_le_add hbody htail

private lemma step_upper_sub_lower_lt {α s δ ε R : ℝ} {N : ℕ} {u : Fin (N + 1) → ℝ}
    (hα : α ∈ Set.Ioo 0 Real.pi) (hs : 0 < s) (hε_pos : 0 < ε) (hδ : 0 < δ)
    (hε_bound : Real.exp (-(s * Metric.wedgeThreshold α)) -
      Real.exp (-(s * (Metric.wedgeThreshold α + ε))) < δ / 4)
    (hR_bound : Real.exp (-(s * R)) < δ / 4)
    (hu0 : u 0 = Metric.wedgeThreshold α + ε) (hu_last : u (Fin.last N) = R)
    (hu_mono : ∀ k : Fin N, u k.castSucc ≤ u k.succ)
    (hg_diff : ∀ k : Fin N,
      Real.exp (-(s * Metric.wedgeIntercept (u k.succ) α)) -
        Real.exp (-(s * Metric.wedgeIntercept (u k.castSucc) α)) ≤ δ / 4) :
    let z_up : Fin (N + 2) → ℝ := Fin.cons (Metric.wedgeThreshold α) u
    let c_low : Fin N → ℝ := fun k ↦ Metric.wedgeIntercept (u k.castSucc) α
    let c_up : Fin (N + 1) → ℝ := Fin.cons 0 (fun k : Fin N ↦ Metric.wedgeIntercept (u k.succ) α)
    ((∑ k : Fin (N + 1), (Real.exp (-(s * (z_up k.castSucc + c_up k))) -
        Real.exp (-(s * (z_up k.succ + c_up k))))) + Real.exp (-(s * R))) -
      (∑ k : Fin N, (Real.exp (-(s * (u k.castSucc + c_low k))) -
        Real.exp (-(s * (u k.succ + c_low k))))) < δ := by
  set ℓ : ℝ := Metric.wedgeThreshold α
  have hℓ_pos : 0 < ℓ := Metric.wedgeThreshold_pos hα
  intro z_up c_low c_up
  rw [Fin.sum_univ_succ]
  have hfirst : Real.exp (-(s * (z_up 0 + c_up 0))) -
      Real.exp (-(s * (z_up (Fin.succ 0) + c_up 0))) =
      Real.exp (-(s * ℓ)) - Real.exp (-(s * (ℓ + ε))) := by
    change Real.exp (-(s * (ℓ + 0))) - Real.exp (-(s * (u 0 + 0))) = _
    rw [hu0, add_zero, add_zero]
  rw [Fin.castSucc_zero, hfirst]
  have hdiff_sum : (∑ k : Fin N, (Real.exp (-(s * (z_up k.succ.castSucc + c_up k.succ))) -
        Real.exp (-(s * (z_up k.succ.succ + c_up k.succ))))) -
      (∑ k : Fin N, (Real.exp (-(s * (u k.castSucc + c_low k))) -
        Real.exp (-(s * (u k.succ + c_low k))))) ≤ δ / 4 := by
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ k : Fin N,
        (Real.exp (-(s * (z_up k.succ.castSucc + c_up k.succ))) -
            Real.exp (-(s * (z_up k.succ.succ + c_up k.succ)))) -
          (Real.exp (-(s * (u k.castSucc + c_low k))) -
            Real.exp (-(s * (u k.succ + c_low k)))) ≤
          (δ / 4) * (Real.exp (-(s * u k.castSucc)) - Real.exp (-(s * u k.succ))) := fun k ↦ by
      have hz1 : z_up k.succ.castSucc = u k.castSucc := rfl
      have hz2 : z_up k.succ.succ = u k.succ := rfl
      have hc2 : c_up k.succ = Metric.wedgeIntercept (u k.succ) α := rfl
      rw [hz1, hz2, hc2]
      have hfac : ∀ a b c : ℝ, Real.exp (-(s * (a + c))) - Real.exp (-(s * (b + c))) =
          (Real.exp (-(s * a)) - Real.exp (-(s * b))) * Real.exp (-(s * c)) := fun a b c ↦ by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1 <;> [congr 1; congr 1] <;> ring
      rw [hfac, hfac, ← mul_sub]
      have hpos_diff : 0 ≤ Real.exp (-(s * u k.castSucc)) - Real.exp (-(s * u k.succ)) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hu_mono k]))
      linarith [mul_le_mul_of_nonneg_left (hg_diff k) hpos_diff]
    calc ∑ k : Fin N, ((Real.exp (-(s * (z_up k.succ.castSucc + c_up k.succ))) -
            Real.exp (-(s * (z_up k.succ.succ + c_up k.succ)))) -
          (Real.exp (-(s * (u k.castSucc + c_low k))) -
            Real.exp (-(s * (u k.succ + c_low k)))))
        ≤ ∑ k : Fin N, (δ / 4) * (Real.exp (-(s * u k.castSucc)) - Real.exp (-(s * u k.succ))) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (δ / 4) * ∑ k : Fin N, (Real.exp (-(s * u k.castSucc)) - Real.exp (-(s * u k.succ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = (δ / 4) * (Real.exp (-(s * (ℓ + ε))) - Real.exp (-(s * R))) := by
          rw [sum_telescope_fin (fun j ↦ Real.exp (-(s * u j))), hu0, hu_last]
      _ ≤ (δ / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : Real.exp (-(s * (ℓ + ε))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have h2 : 0 < Real.exp (-(s * R)) := Real.exp_pos _
          linarith
      _ = δ / 4 := mul_one _
  linarith

private lemma exists_step_approx_vertexTailProb {α s δ : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi)
    (hs : 0 < s) (hδ : 0 < δ) :
    ∃ (N : ℕ) (z_low : Fin (N + 1) → ℝ) (c_low : Fin N → ℝ)
      (z_up : Fin (N + 2) → ℝ) (c_up : Fin (N + 1) → ℝ) (R : ℝ),
      Metric.wedgeThreshold α < z_low 0 ∧
      z_low (Fin.last N) = R ∧
      (∀ k : Fin N, z_low k.castSucc ≤ z_low k.succ) ∧
      (∀ k : Fin N, 0 ≤ c_low k) ∧
      (∀ (k : Fin N) (y : ℝ), y ∈ Set.Ioc (z_low k.castSucc) (z_low k.succ) →
        Metric.wedgeIntercept y α ≤ c_low k) ∧
      z_up 0 = Metric.wedgeThreshold α ∧
      z_up (Fin.last (N + 1)) = R ∧
      (∀ k : Fin (N + 1), z_up k.castSucc ≤ z_up k.succ) ∧
      (∀ k : Fin (N + 1), 0 ≤ c_up k) ∧
      (∀ (k : Fin (N + 1)) (y : ℝ), y ∈ Set.Ioc (z_up k.castSucc) (z_up k.succ) →
        c_up k ≤ Metric.wedgeIntercept y α) ∧
      let S_low := ∑ k : Fin N,
        (Real.exp (-(s * (z_low k.castSucc + c_low k))) -
          Real.exp (-(s * (z_low k.succ + c_low k))))
      let S_up := (∑ k : Fin (N + 1),
        (Real.exp (-(s * (z_up k.castSucc + c_up k))) -
          Real.exp (-(s * (z_up k.succ + c_up k))))) + Real.exp (-(s * R))
      S_low ≤ vertexTailProb α s ∧ vertexTailProb α s ≤ S_up ∧ S_up - S_low < δ := by
  set ℓ : ℝ := Metric.wedgeThreshold α
  obtain ⟨ε, R, N, u, hε_pos, hR_gt, hε_bound, hR_bound, hu0, hu_last, hu_mono, hg_diff⟩ :=
    exists_uniform_grid_exp_wedgeIntercept hα hs hδ
  have hu_ge : ∀ j : Fin (N + 1), ℓ + ε ≤ u j := fun j ↦
    hu0 ▸ Fin.monotone_iff_le_succ.mpr hu_mono (Fin.zero_le j)
  let c_low : Fin N → ℝ := fun k ↦ Metric.wedgeIntercept (u k.castSucc) α
  let z_up : Fin (N + 2) → ℝ := Fin.cons ℓ u
  let c_up : Fin (N + 1) → ℝ := Fin.cons 0 (fun k : Fin N ↦ Metric.wedgeIntercept (u k.succ) α)
  have hclow_nn : ∀ k : Fin N, 0 ≤ c_low k := fun k ↦
    zero_le_one.trans (Metric.one_le_wedgeIntercept hα (by linarith [hu_ge k.castSucc]))
  have hclow_ge : ∀ (k : Fin N) (y : ℝ), y ∈ Set.Ioc (u k.castSucc) (u k.succ) →
      Metric.wedgeIntercept y α ≤ c_low k := fun k y hy ↦
    Metric.antitoneOn_wedgeIntercept hα (Set.mem_Ioi.mpr (by linarith [hu_ge k.castSucc]))
      (Set.mem_Ioi.mpr (by linarith [hu_ge k.castSucc, hy.1])) hy.1.le
  have hzup0 : z_up 0 = ℓ := rfl
  have hzup_last : z_up (Fin.last (N + 1)) = R := by
    have hlast : (Fin.last (N + 1) : Fin (N + 2)) = (Fin.last N).succ := rfl
    dsimp [z_up]; rw [hlast, Fin.cons_succ]; exact hu_last
  have hzup_mono : ∀ k : Fin (N + 1), z_up k.castSucc ≤ z_up k.succ := fun k ↦ by
    refine Fin.cases ?_ (fun j ↦ hu_mono j) k
    change ℓ ≤ u 0; rw [hu0]; linarith
  have hcup_nn : ∀ k : Fin (N + 1), 0 ≤ c_up k := fun k ↦ by
    refine Fin.cases le_rfl (fun j ↦ ?_) k
    exact zero_le_one.trans (Metric.one_le_wedgeIntercept hα (by linarith [hu_ge j.succ]))
  have hcup_le : ∀ (k : Fin (N + 1)) (y : ℝ), y ∈ Set.Ioc (z_up k.castSucc) (z_up k.succ) →
      c_up k ≤ Metric.wedgeIntercept y α := fun k y ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · intro hy; change 0 ≤ Metric.wedgeIntercept y α
      exact zero_le_one.trans (Metric.one_le_wedgeIntercept hα hy.1)
    · intro hy; change Metric.wedgeIntercept (u j.succ) α ≤ Metric.wedgeIntercept y α
      have hy1 : u j.castSucc < y := hy.1
      exact Metric.antitoneOn_wedgeIntercept hα
        (Set.mem_Ioi.mpr (by linarith [hu_ge j.castSucc]))
        (Set.mem_Ioi.mpr (by linarith [hu_ge j.succ])) hy.2
  have hu0_gt : ℓ < u 0 := by rw [hu0]; linarith
  exact ⟨N, u, c_low, z_up, c_up, R, hu0_gt, hu_last, hu_mono, hclow_nn, hclow_ge, hzup0,
    hzup_last, hzup_mono, hcup_nn, hcup_le,
    step_lower_le_vertexTailProb hα hs hu0_gt hu_mono hclow_ge,
    vertexTailProb_le_step_upper hα hs (by linarith) hzup0 hzup_last hzup_mono hcup_le,
    step_upper_sub_lower_lt hα hs hε_pos hδ hε_bound hR_bound hu0 hu_last hu_mono hg_diff⟩

end StepApprox

/-! ### 3. Padding helpers and distributional convergence (Proof of Theorem 1) -/

section DistributionalConvergence

private def padGrid {K : ℕ} (K' : ℕ) (z : Fin (K + 1) → ℝ) : Fin (K' + 1) → ℝ :=
  fun j ↦ z ⟨min j.val K, by omega⟩

private def padConst {K : ℕ} (K' : ℕ) (c : Fin K → ℝ) : Fin K' → ℝ :=
  fun j ↦ if h : j.val < K then c ⟨j.val, h⟩ else 0

private lemma padGrid_zero {K : ℕ} (K' : ℕ) (z : Fin (K + 1) → ℝ) :
    padGrid K' z 0 = z 0 := by
  simp [padGrid]

private lemma padGrid_last {K K' : ℕ} (hK : K ≤ K') (z : Fin (K + 1) → ℝ) :
    padGrid K' z (Fin.last K') = z (Fin.last K) := by
  simp [padGrid, Nat.min_eq_right hK, Fin.last]

private lemma padGrid_mono {K : ℕ} (K' : ℕ) {z : Fin (K + 1) → ℝ}
    (hz : ∀ j : Fin K, z j.castSucc ≤ z j.succ) :
    ∀ j : Fin K', padGrid K' z j.castSucc ≤ padGrid K' z j.succ := fun j ↦
  Fin.monotone_iff_le_succ.mpr hz (show (⟨min j.val K, _⟩ : Fin (K + 1)) ≤ ⟨min (j.val + 1) K, _⟩
    from Fin.mk_le_mk.mpr (min_le_min_right K (Nat.le_succ j.val)))

private lemma padConst_nonneg {K : ℕ} (K' : ℕ) {c : Fin K → ℝ} (hc : ∀ j : Fin K, 0 ≤ c j) :
    ∀ j : Fin K', 0 ≤ padConst K' c j := fun j ↦ by
  dsimp [padConst]; split_ifs with h
  · exact hc ⟨j.val, h⟩
  · exact le_rfl

private lemma sum_pad_exp_diff {K K' : ℕ} (hK : K ≤ K') (z : Fin (K + 1) → ℝ) (c : Fin K → ℝ)
    (a : ℝ) :
    (∑ j : Fin K', (Real.exp (-(a * (padGrid K' z j.castSucc + padConst K' c j))) -
        Real.exp (-(a * (padGrid K' z j.succ + padConst K' c j))))) =
      ∑ j : Fin K, (Real.exp (-(a * (z j.castSucc + c j))) -
        Real.exp (-(a * (z j.succ + c j)))) := by
  let f : Fin K' → ℝ := fun j ↦
    Real.exp (-(a * (padGrid K' z j.castSucc + padConst K' c j))) -
      Real.exp (-(a * (padGrid K' z j.succ + padConst K' c j)))
  let g : Fin K → ℝ := fun j ↦
    Real.exp (-(a * (z j.castSucc + c j))) - Real.exp (-(a * (z j.succ + c j)))
  have hcast : ∀ j : Fin K, f (Fin.castLE hK j) = g j := fun j ↦ by
    dsimp [f, g, padGrid, padConst]
    have hj : j.val < K := j.isLt
    simp only [hj, Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
    rfl
  have hzero : ∀ j : Fin K', j ∉ Finset.univ.image (Fin.castLE hK) → f j = 0 := fun j hj ↦ by
    have hge : K ≤ j.val := by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _,
        Fin.ext rfl⟩)
    dsimp [f, padGrid]
    simp only [Nat.min_eq_right hge, Nat.min_eq_right (hge.trans (Nat.le_succ _)), sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hK)))
      (fun j _ hj ↦ hzero j hj),
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hK h)]
  exact Finset.sum_congr rfl fun j _ ↦ hcast j

private lemma iUnion_wedgeStepBin_pad_eq {M n K K' : ℕ} (poly : Polygon E₂ M) (i : Fin M)
    (hK : K ≤ K') (z : Fin (K + 1) → ℝ) (c : Fin K → ℝ) (scale : ℝ) :
    (⋃ j : Fin K', wedgeStepBin poly n i (scale * padGrid K' z j.castSucc)
        (scale * padGrid K' z j.succ) (scale * padConst K' c j)) =
      ⋃ j : Fin K, wedgeStepBin poly n i (scale * z j.castSucc)
        (scale * z j.succ) (scale * c j) := by
  ext ω
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hlt : j.val < K
    · refine ⟨⟨j.val, hlt⟩, ?_⟩
      dsimp [padGrid, padConst] at hj
      simp only [hlt, ↓reduceDIte, Nat.min_eq_left hlt.le,
        Nat.min_eq_left (Nat.succ_le_of_lt hlt)] at hj
      exact hj
    · have hge : K ≤ j.val := Nat.le_of_not_lt hlt
      dsimp [padGrid] at hj
      simp only [Nat.min_eq_right hge, Nat.min_eq_right (hge.trans (Nat.le_succ _)),
        wedgeStepBin_self, Set.mem_empty_iff_false] at hj
  · rintro ⟨j, hj⟩
    refine ⟨Fin.castLE hK j, ?_⟩
    dsimp [padGrid, padConst]
    have hlt : j.val < K := j.isLt
    simp only [hlt, Nat.min_eq_left hlt.le, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    exact hj

private lemma exists_Ioc_of_mem_Ioc_endpoints {K : ℕ} {z : Fin (K + 1) → ℝ}
    (hz : ∀ j : Fin K, z j.castSucc ≤ z j.succ) {x : ℝ}
    (h0 : z 0 < x) (hlast : x ≤ z (Fin.last K)) :
    ∃ j : Fin K, z j.castSucc < x ∧ x ≤ z j.succ := by
  induction K with
  | zero =>
      have heq : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [heq] at hlast
      linarith
  | succ K ih =>
      by_cases hmid : x ≤ z (Fin.last K).castSucc
      · obtain ⟨j, hj⟩ := ih (z := fun k ↦ z k.castSucc)
          (fun k ↦ hz k.castSucc) (by simpa [Fin.castSucc_zero] using h0) hmid
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last K, lt_of_not_ge hmid, hlast⟩

private lemma abs_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ 1) (hg : ∀ i ∈ s, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hfs_le : |∏ i ∈ s, f i| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
          (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      have hga_le : |g a| ≤ 1 := hg a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
          = |(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by ring_nf
        _ ≤ |(f a - g a) * ∏ i ∈ s, f i| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| :=
            abs_add_le _ _
        _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
            rw [abs_mul, abs_mul]
        _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ s, |f i - g i| := by
            gcongr
        _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

private lemma abs_prod_one_sub_sub_polygonLimitCdf_le (hpoly : poly.IsStrictlyPosConvex o)
    {s η : ℝ} (hs : 0 < s) {a : Fin M → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hdiff : ∀ i, |a i - vertexTailProb (vertexAngle poly i) s| ≤ η) :
    |(∏ i : Fin M, (1 - a i)) - polygonLimitCdf poly s| ≤ (M : ℝ) * η := by
  have hp_abs : ∀ i : Fin M, |1 - vertexTailProb (vertexAngle poly i) s| ≤ 1 := fun i ↦ by
    have h0 := vertexTailProb_nonneg (α := vertexAngle poly i) hs.le
    have h1 := (vertexTailProb_lt_one (vertexAngle_mem_Ioo hpoly i) hs).le
    rw [abs_of_nonneg (by linarith)]; linarith
  have ha_abs : ∀ i : Fin M, |1 - a i| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (by linarith [ha1 i])]; linarith [ha0 i]
  rw [polygonLimitCdf_def]
  refine (abs_prod_sub_prod_le_sum Finset.univ (fun i _ ↦ ha_abs i) (fun i _ ↦ hp_abs i)).trans ?_
  calc ∑ i : Fin M, |(1 - a i) - (1 - vertexTailProb (vertexAngle poly i) s)|
      ≤ ∑ _i : Fin M, η := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show (1 - a i) - (1 - vertexTailProb (vertexAngle poly i) s) =
            -(a i - vertexTailProb (vertexAngle poly i) s) by ring, abs_neg]
        exact hdiff i
    _ = (M : ℝ) * η := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma measureReal_sandwich_of_inter_subset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A G E_low E_up : Set α}
    (hlow : A ∩ G ⊆ E_low) (hup : E_up ∩ G ⊆ A) :
    (μ E_up).toReal - (μ Gᶜ).toReal ≤ (μ A).toReal ∧
      (μ A).toReal ≤ (μ E_low).toReal + (μ Gᶜ).toReal := by
  have hstep : ∀ {X Y : Set α}, X ∩ G ⊆ Y → (μ X).toReal ≤ (μ Y).toReal + (μ Gᶜ).toReal := by
    intro X Y hXY
    have h1 : μ X ≤ μ Y + μ Gᶜ :=
      calc μ X ≤ μ (X ∩ G ∪ Gᶜ) := measure_mono fun ω hω ↦
              (Classical.em (ω ∈ G)).elim (fun hg ↦ Or.inl ⟨hω, hg⟩) Or.inr
        _ ≤ μ (X ∩ G) + μ Gᶜ := measure_union_le _ _
        _ ≤ μ Y + μ Gᶜ := add_le_add (measure_mono hXY) le_rfl
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Y, measure_ne_top μ Gᶜ⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top μ Y) (measure_ne_top μ Gᶜ)] at h2
  exact ⟨by linarith [hstep hup], hstep hlow⟩

private lemma hausdorffDist_le_inter_good_subset_avoid_stepBins
    (hpoly : poly.IsStrictlyPosConvex o) {δ₀ r : ℝ} (hδ₀_pos : 0 < δ₀) (hr : 0 < r)
    {n : ℕ} (hn1 : 1 ≤ n) {Ni : Fin M → ℕ} {K_max : ℕ} (hNi_le : ∀ i, Ni i ≤ K_max)
    {zlowi : ∀ i : Fin M, Fin (Ni i + 1) → ℝ} {clowi : ∀ i : Fin M, Fin (Ni i) → ℝ}
    (hzl0 : ∀ i, Metric.wedgeThreshold (vertexAngle poly i) < zlowi i 0)
    (hzl_mono : ∀ (i : Fin M) (k : Fin (Ni i)), zlowi i k.castSucc ≤ zlowi i k.succ)
    (hcl_ge : ∀ (i : Fin M) (k : Fin (Ni i)) (y : ℝ),
      y ∈ Set.Ioc (zlowi i k.castSucc) (zlowi i k.succ) →
      Metric.wedgeIntercept y (vertexAngle poly i) ≤ clowi i k)
    (hlow_le : ∀ (i : Fin M) (k : Fin (Ni i)),
      (r * zlowi i k.castSucc) / (n : ℝ) ≤ δ₀ ∧
      (r * zlowi i k.succ) / (n : ℝ) ≤ δ₀ ∧
      (r * clowi i k) / (n : ℝ) ≤ δ₀)
    {A : Set (Fin n → E₂)}
    (hA_iff : ∀ ω ∈ goodSampleEvent poly δ₀ n, ω ∈ A ↔
      ∀ i : Fin M, ¬ ((r / (n : ℝ)) * Metric.wedgeThreshold (vertexAngle poly i) <
          minOutDist poly (Set.range ω) δ₀ i ∧
        (r / (n : ℝ)) * Metric.wedgeIntercept
          (minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ))) (vertexAngle poly i) <
          minPrevDist poly (Set.range ω) δ₀ i)) :
    A ∩ goodSampleEvent poly δ₀ n ⊆ ⋂ i : Fin M, (⋃ j : Fin K_max,
      wedgeStepBin poly n i ((r * padGrid K_max (zlowi i) j.castSucc) / (n : ℝ))
        ((r * padGrid K_max (zlowi i) j.succ) / (n : ℝ))
        ((r * padConst K_max (clowi i) j) / (n : ℝ)))ᶜ := by
  have hρ_pos : 0 < r / (n : ℝ) := div_pos hr (Nat.cast_pos.mpr hn1)
  rintro ω ⟨hA, hgood⟩
  have hnot_bad := (hA_iff ω hgood).mp hA
  rw [Set.mem_iInter]
  intro i
  have hpad_i : (⋃ j : Fin K_max, wedgeStepBin poly n i
        ((r * padGrid K_max (zlowi i) j.castSucc) / (n : ℝ))
        ((r * padGrid K_max (zlowi i) j.succ) / (n : ℝ))
        ((r * padConst K_max (clowi i) j) / (n : ℝ))) =
      ⋃ k : Fin (Ni i), wedgeStepBin poly n i ((r / (n : ℝ)) * zlowi i k.castSucc)
        ((r / (n : ℝ)) * zlowi i k.succ) ((r / (n : ℝ)) * clowi i k) := by
    simp_rw [mul_div_right_comm]
    exact iUnion_wedgeStepBin_pad_eq poly i (hNi_le i) (zlowi i) (clowi i) (r / (n : ℝ))
  rw [Set.mem_compl_iff, hpad_i, Set.mem_iUnion, not_exists]
  intro k hk
  obtain ⟨hX_gt, hX_le, hY_gt⟩ := (mem_wedgeStepBin_iff_of_good hpoly hδ₀_pos.le hgood
    (by simpa [mul_div_right_comm] using (hlow_le i k).1)
    (by simpa [mul_div_right_comm] using (hlow_le i k).2.1)
    (by simpa [mul_div_right_comm] using (hlow_le i k).2.2)).mp hk
  have hy_mem : minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ)) ∈
      Set.Ioc (zlowi i k.castSucc) (zlowi i k.succ) :=
    ⟨(lt_div_iff₀' hρ_pos).mpr hX_gt, (div_le_iff₀' hρ_pos).mpr hX_le⟩
  have hℓ_lt : (r / (n : ℝ)) * Metric.wedgeThreshold (vertexAngle poly i) <
      minOutDist poly (Set.range ω) δ₀ i :=
    (mul_lt_mul_of_pos_left ((hzl0 i).trans_le
      (Fin.monotone_iff_le_succ.mpr (hzl_mono i) (Fin.zero_le _))) hρ_pos).trans hX_gt
  have hY_wedge : (r / (n : ℝ)) * Metric.wedgeIntercept
      (minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ))) (vertexAngle poly i) <
      minPrevDist poly (Set.range ω) δ₀ i :=
    (mul_le_mul_of_nonneg_left (hcl_ge i k _ hy_mem) hρ_pos.le).trans_lt hY_gt
  exact hnot_bad i ⟨hℓ_lt, hY_wedge⟩

private lemma avoid_stepBins_and_tail_inter_good_subset_hausdorffDist_le
    (hpoly : poly.IsStrictlyPosConvex o) {δ₀ r : ℝ} (hδ₀_pos : 0 < δ₀) (hr : 0 < r)
    {n : ℕ} (hn1 : 1 ≤ n) {Ni : Fin M → ℕ} {K_max : ℕ}
    (hNi_succ_le : ∀ i, Ni i + 1 ≤ K_max + 1)
    {zupi : ∀ i : Fin M, Fin (Ni i + 2) → ℝ} {cupi : ∀ i : Fin M, Fin (Ni i + 1) → ℝ}
    {Ri : Fin M → ℝ}
    (hzu0 : ∀ i, zupi i 0 = Metric.wedgeThreshold (vertexAngle poly i))
    (hzu_last : ∀ i, zupi i (Fin.last (Ni i + 1)) = Ri i)
    (hzu_mono : ∀ (i : Fin M) (k : Fin (Ni i + 1)), zupi i k.castSucc ≤ zupi i k.succ)
    (hcu_le : ∀ (i : Fin M) (k : Fin (Ni i + 1)) (y : ℝ),
      y ∈ Set.Ioc (zupi i k.castSucc) (zupi i k.succ) →
      cupi i k ≤ Metric.wedgeIntercept y (vertexAngle poly i))
    (hR_le : ∀ i : Fin M, (r * Ri i) / (n : ℝ) ≤ δ₀)
    (hup_le : ∀ (i : Fin M) (k : Fin (Ni i + 1)),
      (r * zupi i k.castSucc) / (n : ℝ) ≤ δ₀ ∧
      (r * zupi i k.succ) / (n : ℝ) ≤ δ₀ ∧
      (r * cupi i k) / (n : ℝ) ≤ δ₀)
    {A : Set (Fin n → E₂)}
    (hA_iff : ∀ ω ∈ goodSampleEvent poly δ₀ n, ω ∈ A ↔
      ∀ i : Fin M, ¬ ((r / (n : ℝ)) * Metric.wedgeThreshold (vertexAngle poly i) <
          minOutDist poly (Set.range ω) δ₀ i ∧
        (r / (n : ℝ)) * Metric.wedgeIntercept
          (minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ))) (vertexAngle poly i) <
          minPrevDist poly (Set.range ω) δ₀ i)) :
    (⋂ i : Fin M, ((⋃ j : Fin (K_max + 1),
      wedgeStepBin poly n i ((r * padGrid (K_max + 1) (zupi i) j.castSucc) / (n : ℝ))
        ((r * padGrid (K_max + 1) (zupi i) j.succ) / (n : ℝ))
        ((r * padConst (K_max + 1) (cupi i) j) / (n : ℝ))) ∪
      vertexAvoidEvent poly n i ((r * Ri i) / (n : ℝ)) 0)ᶜ) ∩ goodSampleEvent poly δ₀ n ⊆ A := by
  have hρ_pos : 0 < r / (n : ℝ) := div_pos hr (Nat.cast_pos.mpr hn1)
  rintro ω ⟨hE, hgood⟩
  rw [hA_iff ω hgood]
  rintro i ⟨hX_gt, hY_gt⟩
  have hEi := Set.mem_iInter.mp hE i
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hEi
  obtain ⟨hnot_bins, hnot_tail⟩ := hEi
  have hX_le_R : minOutDist poly (Set.range ω) δ₀ i ≤ (r * Ri i) / (n : ℝ) := by
    by_contra hgt
    have hprev_pos : 0 < minPrevDist poly (Set.range ω) δ₀ i :=
      (minPrevDist_mem_and_add_mem hpoly (Set.finite_range ω)
        ((mem_goodSampleEvent_iff.mp hgood).2.2 i).2).1.1
    exact hnot_tail ((mem_vertexAvoidEvent_iff_of_good hpoly hgood (hR_le i)
      hδ₀_pos.le).mpr ⟨lt_of_not_ge hgt, hprev_pos⟩)
  have hy_gt : zupi i 0 < minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ)) := by
    rw [hzu0 i]; exact (lt_div_iff₀' hρ_pos).mpr hX_gt
  have hy_le : minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ)) ≤
      zupi i (Fin.last (Ni i + 1)) := by
    rw [hzu_last i, div_le_iff₀' hρ_pos]
    simpa [mul_div_right_comm] using hX_le_R
  obtain ⟨k, hk1, hk2⟩ := exists_Ioc_of_mem_Ioc_endpoints (hzu_mono i) hy_gt hy_le
  have hk_mem : ω ∈ wedgeStepBin poly n i ((r / (n : ℝ)) * zupi i k.castSucc)
      ((r / (n : ℝ)) * zupi i k.succ) ((r / (n : ℝ)) * cupi i k) := by
    rw [mem_wedgeStepBin_iff_of_good hpoly hδ₀_pos.le hgood
      (by simpa [mul_div_right_comm] using (hup_le i k).1)
      (by simpa [mul_div_right_comm] using (hup_le i k).2.1)
      (by simpa [mul_div_right_comm] using (hup_le i k).2.2)]
    refine ⟨(lt_div_iff₀' hρ_pos).mp hk1, (div_le_iff₀' hρ_pos).mp hk2, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hcu_le i k _ ⟨hk1, hk2⟩) hρ_pos.le).trans_lt hY_gt
  have hpad_i : (⋃ j : Fin (K_max + 1), wedgeStepBin poly n i
        ((r * padGrid (K_max + 1) (zupi i) j.castSucc) / (n : ℝ))
        ((r * padGrid (K_max + 1) (zupi i) j.succ) / (n : ℝ))
        ((r * padConst (K_max + 1) (cupi i) j) / (n : ℝ))) =
      ⋃ k : Fin (Ni i + 1), wedgeStepBin poly n i ((r / (n : ℝ)) * zupi i k.castSucc)
        ((r / (n : ℝ)) * zupi i k.succ) ((r / (n : ℝ)) * cupi i k) := by
    simp_rw [mul_div_right_comm]
    exact iUnion_wedgeStepBin_pad_eq poly i (hNi_succ_le i) (zupi i) (cupi i) (r / (n : ℝ))
  exact hnot_bins (hpad_i ▸ Set.mem_iUnion.mpr ⟨k, hk_mem⟩)

/-- Distributional convergence (real-valued form): for any strictly positively convex planar
polygon `poly` and every `r > 0`,
`ℙ(n * δ_H(poly.hull ℝ, K_n) ≤ r) → polygonLimitCdf poly (r / poly.perimeter)` as `n → ∞`. -/
theorem tendsto_boundarySampleMeasure_hausdorffDist_le_toReal
    (hpoly : poly.IsStrictlyPosConvex o) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        {ω : Fin n → E₂ | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ≤ r}).toReal)
      Filter.atTop
      (nhds (polygonLimitCdf poly (r / poly.perimeter))) := by
  have : NeZero M := ⟨by have := hpoly.three_le; omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by have := hpoly.three_le; omega)
  set P : ℝ := poly.perimeter; have hP_pos : 0 < P := perimeter_pos hpoly
  set s : ℝ := r / P; have hs_pos : 0 < s := div_pos hr hP_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀_edge, hloc⟩ := exists_localization_radius hpoly
  rw [Metric.tendsto_atTop]; intro ε hε
  choose Ni zlowi clowi zupi cupi Ri hzl0 _ hzl_mono hcl_nn hcl_ge
    hzu0 hzu_last hzu_mono hcu_nn hcu_le hSlow_le hle_Sup hgap using fun i : Fin M ↦
      exists_step_approx_vertexTailProb (vertexAngle_mem_Ioo hpoly i) hs_pos
        (lt_min (by positivity : 0 < ε / (4 * (M : ℝ)))
          (sub_pos.mpr (vertexTailProb_lt_one (vertexAngle_mem_Ioo hpoly i) hs_pos)))
  let K_max : ℕ := Finset.univ.sup Ni
  have hNi_le : ∀ i : Fin M, Ni i ≤ K_max := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  have hNi_succ_le : ∀ i : Fin M, Ni i + 1 ≤ K_max + 1 := fun i ↦ Nat.add_le_add_right (hNi_le i) 1
  let Z_low : Fin M → Fin (K_max + 1) → ℝ := fun i j ↦ r * padGrid K_max (zlowi i) j
  let C_low : Fin M → Fin K_max → ℝ := fun i j ↦ r * padConst K_max (clowi i) j
  let Z_up : Fin M → Fin (K_max + 2) → ℝ := fun i j ↦ r * padGrid (K_max + 1) (zupi i) j
  let C_up : Fin M → Fin (K_max + 1) → ℝ := fun i j ↦ r * padConst (K_max + 1) (cupi i) j
  let R_scaled : Fin M → ℝ := fun i ↦ r * Ri i
  have hlim_low := tendsto_measureReal_avoid_stepBins hpoly Z_low C_low
    (fun i ↦ mul_nonneg hr.le (by
      rw [padGrid_zero]
      exact (Metric.wedgeThreshold_pos (vertexAngle_mem_Ioo hpoly i)).le.trans (hzl0 i).le))
    (fun i j ↦ mul_le_mul_of_nonneg_left (padGrid_mono K_max (hzl_mono i) j) hr.le)
    (fun i j ↦ mul_nonneg hr.le (padConst_nonneg K_max (hcl_nn i) j))
  have hlim_up := tendsto_measureReal_avoid_stepBins_and_tail hpoly Z_up C_up R_scaled
    (fun i ↦ mul_nonneg hr.le (by
      rw [padGrid_zero, hzu0 i]
      exact (Metric.wedgeThreshold_pos (vertexAngle_mem_Ioo hpoly i)).le))
    (fun i j ↦ mul_le_mul_of_nonneg_left (padGrid_mono (K_max + 1) (hzu_mono i) j) hr.le)
    (fun i j ↦ mul_nonneg hr.le (padConst_nonneg (K_max + 1) (hcu_nn i) j))
    (fun i ↦ mul_le_mul_of_nonneg_left (by rw [padGrid_last (hNi_succ_le i), hzu_last i]) hr.le)
  let S_low_val : Fin M → ℝ := fun i ↦ ∑ k : Fin (Ni i),
    (Real.exp (-(s * (zlowi i k.castSucc + clowi i k))) -
      Real.exp (-(s * (zlowi i k.succ + clowi i k))))
  let S_up_val : Fin M → ℝ := fun i ↦ (∑ k : Fin (Ni i + 1),
    (Real.exp (-(s * (zupi i k.castSucc + cupi i k))) -
      Real.exp (-(s * (zupi i k.succ + cupi i k))))) + Real.exp (-(s * Ri i))
  have harg : ∀ (a b : ℝ), -((r * a + r * b) / P) = -(s * (a + b)) := fun a b ↦ by
    dsimp [s]; ring
  have hL_low_eq : (∏ i : Fin M, (1 - ∑ j : Fin K_max,
        (Real.exp (-((Z_low i j.castSucc + C_low i j) / P)) -
          Real.exp (-((Z_low i j.succ + C_low i j) / P))))) =
      ∏ i : Fin M, (1 - S_low_val i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      congr 1; simp_rw [Z_low, C_low, harg]; exact sum_pad_exp_diff (hNi_le i) (zlowi i) (clowi i) s
  have hL_up_eq : (∏ i : Fin M, (1 - (∑ j : Fin (K_max + 1),
        (Real.exp (-((Z_up i j.castSucc + C_up i j) / P)) -
          Real.exp (-((Z_up i j.succ + C_up i j) / P)))) -
        Real.exp (-(R_scaled i / P)))) =
      ∏ i : Fin M, (1 - S_up_val i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hRarg : -(r * Ri i / P) = -(s * Ri i) := by dsimp [s]; ring
      simp_rw [Z_up, C_up, R_scaled, harg, hRarg]
      rw [sum_pad_exp_diff (hNi_succ_le i) (zupi i) (cupi i) s]; dsimp [S_up_val]; ring
  rw [hL_low_eq] at hlim_low; rw [hL_up_eq] at hlim_up
  have hM_eta : (M : ℝ) * (ε / (4 * (M : ℝ))) = ε / 4 := by field_simp [hM_pos.ne']
  have hprod_low_close : |(∏ i : Fin M, (1 - S_low_val i)) - polygonLimitCdf poly s| ≤ ε / 4 :=
    hM_eta ▸ abs_prod_one_sub_sub_polygonLimitCdf_le hpoly hs_pos
      (fun i ↦ Finset.sum_nonneg fun k _ ↦
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hzl_mono i k])))
      (fun i ↦ (hSlow_le i).trans (vertexTailProb_lt_one (vertexAngle_mem_Ioo hpoly i) hs_pos).le)
      (fun i ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hSlow_le i))]
        linarith [hle_Sup i, (hgap i).trans_le (min_le_left _ _)])
  have hprod_up_close : |(∏ i : Fin M, (1 - S_up_val i)) - polygonLimitCdf poly s| ≤ ε / 4 :=
    hM_eta ▸ abs_prod_one_sub_sub_polygonLimitCdf_le hpoly hs_pos
      (fun i ↦ (vertexTailProb_nonneg hs_pos.le).trans (hle_Sup i))
      (fun i ↦ by linarith [hSlow_le i, (hgap i).trans_le (min_le_right _ _)])
      (fun i ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hle_Sup i))]
        linarith [hSlow_le i, (hgap i).trans_le (min_le_left _ _)])
  have hgood_lim := tendsto_measureReal_goodSampleEvent_compl hpoly hδ₀_pos hδ₀_edge
  have hdiv : ∀ c : ℝ, ∀ᶠ n : ℕ in Filter.atTop, c / (n : ℝ) ≤ δ₀ := fun c ↦
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hδ₀_pos)
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [Filter.eventually_ge_atTop 1,
    Filter.eventually_all.mpr (fun i ↦ hdiv (R_scaled i)),
    Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr fun k ↦
      (hdiv (r * zlowi i k.castSucc)).and ((hdiv (r * zlowi i k.succ)).and (hdiv (r * clowi i k)))),
    Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr fun k ↦
      (hdiv (r * zupi i k.castSucc)).and ((hdiv (r * zupi i k.succ)).and (hdiv (r * cupi i k)))),
    hlim_low.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)),
    hlim_up.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)),
    hgood_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))] with
    n hn1 hR_le hlow_le hup_le hlow_ball hup_ball hgood_ball
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let μ_n := Convex.boundarySampleMeasure (poly.hull ℝ) n
  have : IsProbabilityMeasure μ_n := isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  let A : Set (Fin n → E₂) :=
    {ω | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω) ≤ r}
  have hA_iff : ∀ ω ∈ goodSampleEvent poly δ₀ n, ω ∈ A ↔
      ∀ i : Fin M, ¬ ((r / (n : ℝ)) * Metric.wedgeThreshold (vertexAngle poly i) <
          minOutDist poly (Set.range ω) δ₀ i ∧
        (r / (n : ℝ)) * Metric.wedgeIntercept
          (minOutDist poly (Set.range ω) δ₀ i / (r / (n : ℝ))) (vertexAngle poly i) <
          minPrevDist poly (Set.range ω) δ₀ i) := fun ω hgood ↦ by
    obtain ⟨hfr, hvtx, hhit⟩ := mem_goodSampleEvent_iff.mp hgood
    have hsub : Convex.randomBoundaryHull n ω ⊆ poly.hull ℝ :=
      Convex.randomBoundaryHull_subset_of_range_subset (convex_convexHull ℝ _)
        (hfr.trans ((Set.finite_range poly).isCompact_convexHull ℝ).isClosed.frontier_subset)
    change (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ) (Convex.randomBoundaryHull n ω) ≤ r ↔ _
    rw [← le_div_iff₀' hn_pos, hausdorffDist_hull_le_iff poly (Convex.convex_randomBoundaryHull n ω)
        (Convex.nonempty_randomBoundaryHull n ω) hsub]
    exact forall_congr' fun i ↦ by
      rw [← not_lt, Convex.randomBoundaryHull_def,
        hloc (Set.finite_range ω) hfr hvtx hhit i (div_pos hr hn_pos)]
  have hsub_low := hausdorffDist_le_inter_good_subset_avoid_stepBins hpoly hδ₀_pos hr hn1 hNi_le
    hzl0 hzl_mono hcl_ge hlow_le hA_iff
  have hsub_up := avoid_stepBins_and_tail_inter_good_subset_hausdorffDist_le hpoly hδ₀_pos hr hn1
    hNi_succ_le hzu0 hzu_last hzu_mono hcu_le hR_le hup_le hA_iff
  obtain ⟨hmeas_lower, hmeas_upper⟩ := measureReal_sandwich_of_inter_subset μ_n hsub_low hsub_up
  rw [Real.dist_eq] at hlow_ball hup_ball hgood_ball
  rw [sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hgood_ball
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hup_ball).1, (abs_le.mp hprod_up_close).1],
    by linarith [(abs_lt.mp hlow_ball).2, (abs_le.mp hprod_low_close).2]⟩

/-- Distributional convergence (`ℝ≥0∞` form): for any strictly positively convex planar polygon
`poly` and every `r > 0`,
`boundarySampleMeasure (poly.hull ℝ) n {ω | n * δ_H(poly.hull ℝ, K_n) ≤ r} →
ENNReal.ofReal (polygonLimitCdf poly (r / poly.perimeter))`. -/
theorem tendsto_boundarySampleMeasure_hausdorffDist_le (hpoly : poly.IsStrictlyPosConvex o)
    {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ ↦ Convex.boundarySampleMeasure (poly.hull ℝ) n
        {ω : Fin n → E₂ | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ≤ r})
      Filter.atTop
      (nhds (ENNReal.ofReal (polygonLimitCdf poly (r / poly.perimeter)))) := by
  have hreal := tendsto_boundarySampleMeasure_hausdorffDist_le_toReal hpoly hr
  refine (ENNReal.tendsto_ofReal hreal).congr fun n ↦ ?_
  have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
    isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Unit-perimeter specialization of distributional convergence: when `poly.perimeter = 1`,
`ℙ(n * δ_H(poly.hull ℝ, K_n) ≤ r) → polygonLimitCdf poly r` for every `r > 0`. -/
theorem tendsto_boundarySampleMeasure_hausdorffDist_le_of_perimeter_eq_one
    (hpoly : poly.IsStrictlyPosConvex o) (hP : poly.perimeter = 1) {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        {ω : Fin n → E₂ | (n : ℝ) * Metric.hausdorffDist (poly.hull ℝ)
          (Convex.randomBoundaryHull n ω) ≤ r}).toReal)
      Filter.atTop
      (nhds (polygonLimitCdf poly r)) := by
  simpa [hP] using tendsto_boundarySampleMeasure_hausdorffDist_le_toReal hpoly hr

end DistributionalConvergence

end Papers.arxiv_2404_02870
