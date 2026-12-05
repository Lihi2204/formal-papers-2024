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

public import PaperLib.Geometry.RandomPolytope.BoundarySample
public import Papers.arxiv_2404_02870.PolygonGeometry

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Boundary Point-Process Limits and Vertex-Wedge Step Bins for Planar Polygons

Probabilistic infrastructure for the random boundary polytope
`K_n = Convex.randomBoundaryHull n ω` on a strictly positively convex planar polygon
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) M`
(`2024-04-03_convex-app-hausdorff.tex`, Theorem 1):
* **Boundary measure of half-edges**: measurability and exact uniform boundary measure
  `s / poly.perimeter` of `outHalfEdge poly i s` and `prevHalfEdge poly i s`, together with
  probability-measure instances for `boundaryUniformMeasure` and `boundarySampleMeasure`.
* **Asymptotic independence of vertex-avoidance events**: exact Poisson limit
  `∏ i, exp (-(a i + b i) / P)` for joint rescaled vertex-avoidance events and finite linear
  combinations of products of vertex-avoidance indicators.
* **Good boundary-sample event**: exponentially decaying failure probability
  `≤ 2 * M * (1 - δ₀ / P) ^ n` for the event that all sample points lie on `frontier (poly.hull ℝ)`,
  avoid `poly.vertexSet`, and hit all `2 * M` local half-edges of length `δ₀`, reducing
  `vertexAvoidEvent` and `wedgeStepBin` to strict inequalities on `minOutDist` and `minPrevDist`.
* **Wedge step-bin Poisson convergence**: convergence of joint avoidance probabilities for finite
  disjoint families of rescaled `wedgeStepBin` rectangles (with and without an outer tail event),
  used to sandwich the limiting distribution of `n * δ_H(poly.hull ℝ, K_n)`.

## Main declarations

* `Papers.arxiv_2404_02870.measurableSet_outHalfEdge`,
  `Papers.arxiv_2404_02870.measurableSet_prevHalfEdge`,
  `Papers.arxiv_2404_02870.frontier_hull_pos_and_lt_top`,
  `Papers.arxiv_2404_02870.isProbabilityMeasure_boundaryUniformMeasure_hull`,
  `Papers.arxiv_2404_02870.isProbabilityMeasure_boundarySampleMeasure_hull`,
  `Papers.arxiv_2404_02870.boundaryUniformMeasure_outHalfEdge`,
  `Papers.arxiv_2404_02870.boundaryUniformMeasure_prevHalfEdge`.
* `Papers.arxiv_2404_02870.vertexAvoidEvent`,
  `Papers.arxiv_2404_02870.vertexAvoidEvent_def`,
  `Papers.arxiv_2404_02870.mem_vertexAvoidEvent_iff`,
  `Papers.arxiv_2404_02870.vertexAvoidEvent_eq_pi`,
  `Papers.arxiv_2404_02870.measurableSet_vertexAvoidEvent`.
* `Papers.arxiv_2404_02870.goodSampleEvent`,
  `Papers.arxiv_2404_02870.goodSampleEvent_def`,
  `Papers.arxiv_2404_02870.mem_goodSampleEvent_iff`,
  `Papers.arxiv_2404_02870.measure_goodSampleEvent_compl_le`,
  `Papers.arxiv_2404_02870.tendsto_measureReal_goodSampleEvent_compl`,
  `Papers.arxiv_2404_02870.mem_vertexAvoidEvent_iff_of_good`.
* `Papers.arxiv_2404_02870.wedgeStepBin`,
  `Papers.arxiv_2404_02870.wedgeStepBin_def`,
  `Papers.arxiv_2404_02870.wedgeStepBin_self`,
  `Papers.arxiv_2404_02870.measurableSet_wedgeStepBin`,
  `Papers.arxiv_2404_02870.indicator_wedgeStepBin`,
  `Papers.arxiv_2404_02870.disjoint_wedgeStepBin_of_le`,
  `Papers.arxiv_2404_02870.disjoint_wedgeStepBin_tail`,
  `Papers.arxiv_2404_02870.mem_wedgeStepBin_iff_of_good`,
  `Papers.arxiv_2404_02870.tendsto_measureReal_avoid_stepBins`,
  `Papers.arxiv_2404_02870.tendsto_measureReal_avoid_stepBins_and_tail`.

## Source correspondence

Source paper: `2024-04-03_convex-app-hausdorff.tex`:
* Theorem 1 and its distributional convergence limit (Proof of Theorem 1, lines 470–565):
  `boundaryUniformMeasure_outHalfEdge`, `boundaryUniformMeasure_prevHalfEdge`, `vertexAvoidEvent`,
  `goodSampleEvent`, `measure_goodSampleEvent_compl_le`, `wedgeStepBin`,
  `tendsto_measureReal_avoid_stepBins`, `tendsto_measureReal_avoid_stepBins_and_tail`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology EuclideanGeometry

namespace Papers.arxiv_2404_02870

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Measurability and uniform boundary measure of half-edges -/

section HalfEdgeMeasure

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

@[simp, grind =]
theorem outHalfEdge_of_nonpos (poly : Polygon E₂ M) (i : Fin M) {s : ℝ} (hs : s ≤ 0) :
    outHalfEdge poly i s = ∅ := by
  ext x
  simp only [mem_outHalfEdge_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro t ⟨ht0, hts⟩
  linarith

@[simp, grind =]
theorem prevHalfEdge_of_nonpos (poly : Polygon E₂ M) (i : Fin M) {s : ℝ} (hs : s ≤ 0) :
    prevHalfEdge poly i s = ∅ := by
  ext x
  simp only [mem_prevHalfEdge_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_exists]
  rintro t ⟨ht0, hts⟩
  linarith

/-- Outgoing half-edges are monotone in their length parameter. -/
theorem outHalfEdge_mono (poly : Polygon E₂ M) (i : Fin M) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    outHalfEdge poly i s₁ ⊆ outHalfEdge poly i s₂ := by
  rintro x ⟨t, ⟨ht0, hts⟩, rfl⟩
  exact ⟨t, ⟨ht0, hts.trans h⟩, rfl⟩

/-- Incoming half-edges are monotone in their length parameter. -/
theorem prevHalfEdge_mono (poly : Polygon E₂ M) (i : Fin M) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    prevHalfEdge poly i s₁ ⊆ prevHalfEdge poly i s₂ := by
  rintro x ⟨t, ⟨ht0, hts⟩, rfl⟩
  exact ⟨t, ⟨ht0, hts.trans h⟩, rfl⟩

private lemma measurableSet_ray_Ioc (p : E₂) {u : E₂} (hu : u ≠ 0) (s : ℝ) :
    MeasurableSet {x : E₂ | ∃ t ∈ Set.Ioc 0 s, p + t • u = x} := by
  by_cases hs : s ≤ 0
  · have hemp : {x : E₂ | ∃ t ∈ Set.Ioc 0 s, p + t • u = x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ⟨ht0, hts⟩, _⟩; linarith
    rw [hemp]; exact MeasurableSet.empty
  · have heq : {x : E₂ | ∃ t ∈ Set.Ioc 0 s, p + t • u = x} =
        ((fun t : ℝ ↦ p + t • u) '' Set.Icc 0 s) \ {p} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image, Set.mem_Icc, Set.mem_Ioc,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨ht0, hts⟩, rfl⟩
        refine ⟨⟨t, ⟨ht0.le, hts⟩, rfl⟩, fun hEq ↦ ?_⟩
        have hsmul : t • u = 0 := by simpa using hEq
        exact (smul_eq_zero.mp hsmul).elim ht0.ne' hu
      · rintro ⟨⟨t, ⟨ht0, hts⟩, rfl⟩, hne⟩
        refine ⟨t, ⟨ht0.lt_of_ne' fun ht_eq ↦ hne (by simp [ht_eq]), hts⟩, rfl⟩
    rw [heq]
    have hcont : Continuous (fun t : ℝ ↦ p + t • u) := by fun_prop
    exact (isCompact_Icc.image hcont).isClosed.measurableSet.diff (MeasurableSet.singleton p)

/-- Every outgoing half-edge of a strictly positively convex polygon is Borel measurable. -/
theorem measurableSet_outHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) (s : ℝ) :
    MeasurableSet (outHalfEdge poly i s) :=
  measurableSet_ray_Ioc (poly i)
    (norm_ne_zero_iff.mp (by rw [norm_outUnitVec_eq_one hpoly i]; exact one_ne_zero)) s

/-- Every incoming half-edge of a strictly positively convex polygon is Borel measurable. -/
theorem measurableSet_prevHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M) (s : ℝ) :
    MeasurableSet (prevHalfEdge poly i s) :=
  measurableSet_ray_Ioc (poly i)
    (norm_ne_zero_iff.mp (by rw [norm_prevUnitVec_eq_one hpoly i]; exact one_ne_zero)) s

private lemma finrank_E2_sub_one : Module.finrank ℝ E₂ - 1 = 1 := by
  simp

/-- The 1D Euclidean Hausdorff measure of `frontier (poly.hull ℝ)` is strictly positive and
finite. -/
theorem frontier_hull_pos_and_lt_top (hpoly : poly.IsStrictlyPosConvex o) :
    0 < (μHE[Module.finrank ℝ E₂ - 1] : Measure E₂) (frontier (poly.hull ℝ)) ∧
      (μHE[Module.finrank ℝ E₂ - 1] : Measure E₂) (frontier (poly.hull ℝ)) < ∞ := by
  rw [finrank_E2_sub_one, euclideanHausdorffMeasure_frontier_hull_eq_perimeter hpoly]
  exact ⟨ENNReal.ofReal_pos.mpr (perimeter_pos hpoly), ENNReal.ofReal_lt_top⟩

/-- The uniform boundary measure on `poly.hull ℝ` is a probability measure. -/
theorem isProbabilityMeasure_boundaryUniformMeasure_hull (hpoly : poly.IsStrictlyPosConvex o) :
    IsProbabilityMeasure (Convex.boundaryUniformMeasure (poly.hull ℝ)) :=
  let ⟨hpos, hfin⟩ := frontier_hull_pos_and_lt_top hpoly
  Convex.isProbabilityMeasure_boundaryUniformMeasure hpos hfin

/-- The `n`-fold independent boundary sample measure on `poly.hull ℝ` is a probability measure. -/
theorem isProbabilityMeasure_boundarySampleMeasure_hull (hpoly : poly.IsStrictlyPosConvex o)
    (n : ℕ) : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
  let ⟨hpos, hfin⟩ := frontier_hull_pos_and_lt_top hpoly
  Convex.isProbabilityMeasure_boundarySampleMeasure hpos hfin n

/-- Uniform boundary probability of `outHalfEdge poly i s` equals `ENNReal.ofReal (s / P)` when
`s ≤ poly.edgeLength i`. -/
theorem boundaryUniformMeasure_outHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M)
    {s : ℝ} (hs : s ≤ poly.edgeLength i) :
    Convex.boundaryUniformMeasure (poly.hull ℝ) (outHalfEdge poly i s) =
      ENNReal.ofReal (s / poly.perimeter) := by
  have hP := perimeter_pos hpoly
  rw [Convex.boundaryUniformMeasure_apply (measurableSet_outHalfEdge hpoly i s),
    Set.inter_eq_left.mpr (outHalfEdge_subset_frontier_hull hpoly i hs),
    finrank_E2_sub_one, euclideanHausdorffMeasure_frontier_hull_eq_perimeter hpoly,
    euclideanHausdorffMeasure_outHalfEdge hpoly i s, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hP.le), ENNReal.ofReal_inv_of_pos hP]

/-- Uniform boundary probability of `prevHalfEdge poly i s` equals `ENNReal.ofReal (s / P)` when
`s ≤ poly.edgeLength ((finRotate M).symm i)`. -/
theorem boundaryUniformMeasure_prevHalfEdge (hpoly : poly.IsStrictlyPosConvex o) (i : Fin M)
    {s : ℝ} (hs : s ≤ poly.edgeLength ((finRotate M).symm i)) :
    Convex.boundaryUniformMeasure (poly.hull ℝ) (prevHalfEdge poly i s) =
      ENNReal.ofReal (s / poly.perimeter) := by
  have hP := perimeter_pos hpoly
  rw [Convex.boundaryUniformMeasure_apply (measurableSet_prevHalfEdge hpoly i s),
    Set.inter_eq_left.mpr (prevHalfEdge_subset_frontier_hull hpoly i hs),
    finrank_E2_sub_one, euclideanHausdorffMeasure_frontier_hull_eq_perimeter hpoly,
    euclideanHausdorffMeasure_prevHalfEdge hpoly i s, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hP.le), ENNReal.ofReal_inv_of_pos hP]

end HalfEdgeMeasure

/-! ### 2. Vertex-avoidance events and Poisson-limit asymptotics -/

section VertexAvoidEvent

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Event that none of the `n` boundary sample points lands in `outHalfEdge poly i a` or
`prevHalfEdge poly i b`. -/
def vertexAvoidEvent (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (a b : ℝ) : Set (Fin n → E₂) :=
  {ω | ∀ k : Fin n, ω k ∉ outHalfEdge poly i a ∧ ω k ∉ prevHalfEdge poly i b}

/-- Definitional unfolding of `vertexAvoidEvent`. -/
theorem vertexAvoidEvent_def (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (a b : ℝ) :
    vertexAvoidEvent poly n i a b =
      {ω | ∀ k : Fin n, ω k ∉ outHalfEdge poly i a ∧ ω k ∉ prevHalfEdge poly i b} := rfl

@[simp, grind =]
theorem mem_vertexAvoidEvent_iff {n : ℕ} {i : Fin M} {a b : ℝ} {ω : Fin n → E₂} :
    ω ∈ vertexAvoidEvent poly n i a b ↔
      ∀ k : Fin n, ω k ∉ outHalfEdge poly i a ∧ ω k ∉ prevHalfEdge poly i b := Iff.rfl

/-- Product-cylinder representation of `vertexAvoidEvent`. -/
theorem vertexAvoidEvent_eq_pi (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (a b : ℝ) :
    vertexAvoidEvent poly n i a b =
      Set.univ.pi (fun _ : Fin n ↦ (outHalfEdge poly i a ∪ prevHalfEdge poly i b)ᶜ) := by
  ext ω
  simp [mem_vertexAvoidEvent_iff, Set.mem_pi]

@[simp, grind =]
theorem vertexAvoidEvent_zero_zero (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) :
    vertexAvoidEvent poly n i 0 0 = Set.univ := by
  ext ω
  simp [mem_vertexAvoidEvent_iff]

/-- Avoiding both half-edges of lengths `a` and `b` equals intersecting the two one-sided
avoidance events. -/
theorem vertexAvoidEvent_inter_zero (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (a b : ℝ) :
    vertexAvoidEvent poly n i a 0 ∩ vertexAvoidEvent poly n i 0 b =
      vertexAvoidEvent poly n i a b := by
  ext ω
  simp [mem_vertexAvoidEvent_iff, forall_and]

/-- Vertex-avoidance events are antitone in both half-edge length parameters. -/
theorem vertexAvoidEvent_anti (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    vertexAvoidEvent poly n i a₂ b₂ ⊆ vertexAvoidEvent poly n i a₁ b₁ := by
  intro ω hω k
  exact ⟨fun h ↦ (hω k).1 (outHalfEdge_mono poly i ha h),
    fun h ↦ (hω k).2 (prevHalfEdge_mono poly i hb h)⟩

/-- `vertexAvoidEvent poly n i a b` is measurable for a strictly positively convex polygon. -/
theorem measurableSet_vertexAvoidEvent (hpoly : poly.IsStrictlyPosConvex o) (n : ℕ) (i : Fin M)
    (a b : ℝ) : MeasurableSet (vertexAvoidEvent poly n i a b) := by
  rw [vertexAvoidEvent_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦
    ((measurableSet_outHalfEdge hpoly i a).union (measurableSet_prevHalfEdge hpoly i b)).compl

private lemma tendsto_measureReal_iInter_vertexAvoidEvent (hpoly : poly.IsStrictlyPosConvex o)
    (a b : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        (⋂ i : Fin M, vertexAvoidEvent poly n i (a i / (n : ℝ)) (b i / (n : ℝ)))).toReal)
      Filter.atTop
      (nhds (∏ i : Fin M, Real.exp (-((a i + b i) / poly.perimeter)))) := by
  have : IsProbabilityMeasure (Convex.boundaryUniformMeasure (poly.hull ℝ)) :=
    isProbabilityMeasure_boundaryUniformMeasure_hull hpoly
  obtain ⟨δ₀, hδ₀_pos, hδ₀_edge, -⟩ := exists_localization_radius hpoly
  set P : ℝ := poly.perimeter
  have hP_pos : 0 < P := perimeter_pos hpoly
  set S : ℝ := ∑ i : Fin M, (a i + b i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ add_nonneg (ha i) (hb i)
  have hprod_eq : ∏ i : Fin M, Real.exp (-((a i + b i) / P)) = Real.exp (-(S / P)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hprod_eq]
  have hlim := Real.tendsto_one_add_div_pow_exp (-(S / P))
  refine hlim.congr' ?_
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ S / P ≤ (n : ℝ) ∧ ∀ i : Fin M, a i / (n : ℝ) ≤ δ₀ ∧ b i / (n : ℝ) ≤ δ₀ := by
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, S / P ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (S / P)
    have h3 : ∀ i : Fin M, ∀ᶠ n : ℕ in Filter.atTop, a i / (n : ℝ) ≤ δ₀ := fun i ↦
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds hδ₀_pos)
    have h4 : ∀ i : Fin M, ∀ᶠ n : ℕ in Filter.atTop, b i / (n : ℝ) ≤ δ₀ := fun i ↦
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (Iic_mem_nhds hδ₀_pos)
    filter_upwards [h1, h2, Filter.eventually_all.mpr h3, Filter.eventually_all.mpr h4] with
      n hn1 hnS ha_le hb_le
    exact ⟨hn1, hnS, fun i ↦ ⟨ha_le i, hb_le i⟩⟩
  filter_upwards [hbound_ev] with n ⟨hn1, hnS, hab_le⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let μ := Convex.boundaryUniformMeasure (poly.hull ℝ)
  let U : Set E₂ := ⋃ i : Fin M,
    (outHalfEdge poly i (a i / (n : ℝ)) ∪ prevHalfEdge poly i (b i / (n : ℝ)))
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun i ↦
      (measurableSet_outHalfEdge hpoly i _).union (measurableSet_prevHalfEdge hpoly i _)
  have hset_eq : (⋂ i : Fin M, vertexAvoidEvent poly n i (a i / (n : ℝ)) (b i / (n : ℝ))) =
      Set.univ.pi (fun _ : Fin n ↦ Uᶜ) := by
    ext ω
    simp only [Set.mem_iInter, mem_vertexAvoidEvent_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_compl_iff, U, Set.mem_iUnion, Set.mem_union, not_exists, not_or]
    exact forall_comm
  have hdisj_i : Pairwise fun i j : Fin M ↦
      Disjoint (outHalfEdge poly i (a i / (n : ℝ)) ∪ prevHalfEdge poly i (b i / (n : ℝ)))
        (outHalfEdge poly j (a j / (n : ℝ)) ∪ prevHalfEdge poly j (b j / (n : ℝ))) := by
    intro i j hij
    refine Disjoint.union_left ?_ ?_
    · exact Disjoint.union_right
        (disjoint_outHalfEdge_outHalfEdge hpoly hδ₀_edge (hab_le i).1 (hab_le j).1 hij)
        (disjoint_outHalfEdge_prevHalfEdge hpoly hδ₀_edge (hab_le i).1 (hab_le j).2 i j)
    · exact Disjoint.union_right
        (disjoint_outHalfEdge_prevHalfEdge hpoly hδ₀_edge (hab_le j).1 (hab_le i).2 j i).symm
        (disjoint_prevHalfEdge_prevHalfEdge hpoly hδ₀_edge (hab_le i).2 (hab_le j).2 hij)
  have hμU : μ U = ENNReal.ofReal ((S / P) / (n : ℝ)) := by
    dsimp [U]
    rw [measure_iUnion hdisj_i fun i ↦
      (measurableSet_outHalfEdge hpoly i _).union (measurableSet_prevHalfEdge hpoly i _)]
    rw [tsum_fintype]
    have hterm : ∀ i : Fin M,
        μ (outHalfEdge poly i (a i / (n : ℝ)) ∪ prevHalfEdge poly i (b i / (n : ℝ))) =
          ENNReal.ofReal (((a i + b i) / P) / (n : ℝ)) := fun i ↦ by
      rw [measure_union (disjoint_outHalfEdge_prevHalfEdge hpoly hδ₀_edge
            (hab_le i).1 (hab_le i).2 i i) (measurableSet_prevHalfEdge hpoly i _),
        boundaryUniformMeasure_outHalfEdge hpoly i ((hab_le i).1.trans (by linarith [hδ₀_edge i])),
        boundaryUniformMeasure_prevHalfEdge hpoly i
          ((hab_le i).2.trans (by linarith [hδ₀_edge ((finRotate M).symm i)])),
        ← ENNReal.ofReal_add (by have := ha i; positivity) (by have := hb i; positivity)]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := ha i; have := hb i; positivity]
    congr 1
    dsimp [S]
    rw [Finset.sum_div, Finset.sum_div]
  have hSPn_le1 : (S / P) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hnS
  have h1_nn : 0 ≤ 1 + (-(S / P)) / (n : ℝ) := by rw [neg_div]; linarith
  have hμUc : μ Uᶜ = ENNReal.ofReal (1 + (-(S / P)) / (n : ℝ)) := by
    rw [measure_compl hU_meas (measure_ne_top μ U), measure_univ, hμU,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    congr 1; ring
  rw [hset_eq, Convex.boundarySampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
    show Convex.boundaryUniformMeasure (poly.hull ℝ) = μ from rfl, hμUc,
    ← ENNReal.ofReal_pow h1_nn, ENNReal.toReal_ofReal (pow_nonneg h1_nn n)]

private lemma prod_indicator_eq_indicator_iInter {α ι : Type*} [Fintype ι] (S : ι → Set α) (x : α) :
    (∏ i : ι, (S i).indicator (fun _ ↦ (1 : ℝ)) x) =
      (⋂ i : ι, S i).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ ⋂ i : ι, S i
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (Set.mem_iInter.mp hx i) _
  · rw [Set.indicator_of_notMem hx]
    rw [Set.mem_iInter, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hint : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a ↦ ∑ i ∈ t, f i a) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert y t hy iht =>
        intro hft
        simp only [Finset.sum_insert hy]
        exact (hft y (Finset.mem_insert_self y t)).add
          (iht fun i hi ↦ hft i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [integral_add (hf x (Finset.mem_insert_self x s))
          (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_integral_prod_sum_vertexAvoidEvent {ι : Type*} [Fintype ι]
    (hpoly : poly.IsStrictlyPosConvex o) (w a b : Fin M → ι → ℝ)
    (ha : ∀ i m, 0 ≤ a i m) (hb : ∀ i m, 0 ≤ b i m) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, (∏ i : Fin M, ∑ m : ι, w i m *
          (vertexAvoidEvent poly n i (a i m / (n : ℝ)) (b i m / (n : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) ω)
        ∂Convex.boundarySampleMeasure (poly.hull ℝ) n)
      Filter.atTop
      (nhds (∏ i : Fin M, ∑ m : ι, w i m * Real.exp (-((a i m + b i m) / poly.perimeter)))) := by
  have hlim_eq : (∏ i : Fin M, ∑ m : ι, w i m * Real.exp (-((a i m + b i m) / poly.perimeter))) =
      ∑ f : Fin M → ι, (∏ i : Fin M, w i (f i)) *
        ∏ i : Fin M, Real.exp (-((a i (f i) + b i (f i)) / poly.perimeter)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  rw [hlim_eq]
  have hterm_lim : ∀ f : Fin M → ι,
      Filter.Tendsto
        (fun n : ℕ ↦ (∏ i : Fin M, w i (f i)) *
          (Convex.boundarySampleMeasure (poly.hull ℝ) n
            (⋂ i : Fin M, vertexAvoidEvent poly n i (a i (f i) / (n : ℝ))
              (b i (f i) / (n : ℝ)))).toReal)
        Filter.atTop
        (nhds ((∏ i : Fin M, w i (f i)) *
          ∏ i : Fin M, Real.exp (-((a i (f i) + b i (f i)) / poly.perimeter)))) := fun f ↦
    (tendsto_measureReal_iInter_vertexAvoidEvent hpoly (fun i ↦ a i (f i)) (fun i ↦ b i (f i))
      (fun i ↦ ha i (f i)) (fun i ↦ hb i (f i))).const_mul _
  refine (tendsto_finset_sum' Finset.univ fun f _ ↦ hterm_lim f).congr fun n ↦ ?_
  have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
    isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  have hfun_eq : (fun ω : Fin n → E₂ ↦ ∏ i : Fin M, ∑ m : ι, w i m *
        (vertexAvoidEvent poly n i (a i m / (n : ℝ)) (b i m / (n : ℝ))).indicator
          (fun _ ↦ (1 : ℝ)) ω) =
      fun ω : Fin n → E₂ ↦ ∑ f : Fin M → ι, (∏ i : Fin M, w i (f i)) *
        (⋂ i : Fin M, vertexAvoidEvent poly n i (a i (f i) / (n : ℝ))
          (b i (f i) / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω := by
    funext ω
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_indicator_eq_indicator_iInter]
  rw [hfun_eq, integral_finset_sum']
  · refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hmeas : MeasurableSet (⋂ i : Fin M,
        vertexAvoidEvent poly n i (a i (f i) / (n : ℝ)) (b i (f i) / (n : ℝ))) :=
      MeasurableSet.iInter fun i ↦ measurableSet_vertexAvoidEvent hpoly n i _ _
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one,
      Measure.real_def]
  · intro f _
    have hmeas : MeasurableSet (⋂ i : Fin M,
        vertexAvoidEvent poly n i (a i (f i) / (n : ℝ)) (b i (f i) / (n : ℝ))) :=
      MeasurableSet.iInter fun i ↦ measurableSet_vertexAvoidEvent hpoly n i _ _
    exact ((integrable_const (1 : ℝ)).indicator hmeas).const_mul _

end VertexAvoidEvent

/-! ### 3. Good boundary-sample event and local vertex coordinates -/

section GoodSampleEvent

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Event that all `n` sample points lie on `frontier (poly.hull ℝ)`, avoid all polygon vertices,
and intersect every local outgoing and incoming half-edge of length `δ₀`. -/
def goodSampleEvent (poly : Polygon E₂ M) (δ₀ : ℝ) (n : ℕ) : Set (Fin n → E₂) :=
  {ω | Set.range ω ⊆ frontier (poly.hull ℝ) ∧ Disjoint (Set.range ω) poly.vertexSet ∧
    ∀ i : Fin M, (Set.range ω ∩ outHalfEdge poly i δ₀).Nonempty ∧
      (Set.range ω ∩ prevHalfEdge poly i δ₀).Nonempty}

/-- Definitional unfolding of `goodSampleEvent`. -/
theorem goodSampleEvent_def (poly : Polygon E₂ M) (δ₀ : ℝ) (n : ℕ) :
    goodSampleEvent poly δ₀ n =
      {ω | Set.range ω ⊆ frontier (poly.hull ℝ) ∧ Disjoint (Set.range ω) poly.vertexSet ∧
        ∀ i : Fin M, (Set.range ω ∩ outHalfEdge poly i δ₀).Nonempty ∧
          (Set.range ω ∩ prevHalfEdge poly i δ₀).Nonempty} := rfl

@[simp, grind =]
theorem mem_goodSampleEvent_iff {δ₀ : ℝ} {n : ℕ} {ω : Fin n → E₂} :
    ω ∈ goodSampleEvent poly δ₀ n ↔
      Set.range ω ⊆ frontier (poly.hull ℝ) ∧ Disjoint (Set.range ω) poly.vertexSet ∧
        ∀ i : Fin M, (Set.range ω ∩ outHalfEdge poly i δ₀).Nonempty ∧
          (Set.range ω ∩ prevHalfEdge poly i δ₀).Nonempty := Iff.rfl

/-- Exponential upper bound `2 * M * (1 - δ₀ / P) ^ n` on the failure probability of
`goodSampleEvent`. -/
theorem measure_goodSampleEvent_compl_le (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_edge : ∀ i : Fin M, 2 * δ₀ < poly.edgeLength i) (n : ℕ) :
    Convex.boundarySampleMeasure (poly.hull ℝ) n (goodSampleEvent poly δ₀ n)ᶜ ≤
      ENNReal.ofReal (2 * (M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) := by
  have : IsProbabilityMeasure (Convex.boundaryUniformMeasure (poly.hull ℝ)) :=
    isProbabilityMeasure_boundaryUniformMeasure_hull hpoly
  let μ := Convex.boundaryUniformMeasure (poly.hull ℝ)
  let μ_n := Convex.boundarySampleMeasure (poly.hull ℝ) n
  have hP_pos : 0 < poly.perimeter := perimeter_pos hpoly
  have hδ₀_le_P : δ₀ ≤ poly.perimeter := by
    let i₀ : Fin M := ⟨0, by have := hpoly.three_le; omega⟩
    have h1 : 2 * δ₀ < poly.edgeLength i₀ := hδ₀_edge i₀
    have h2 : poly.edgeLength i₀ ≤ poly.perimeter := by
      rw [Polygon.perimeter_def]
      exact Finset.single_le_sum (fun j _ ↦ poly.edgeLength_nonneg j) (Finset.mem_univ i₀)
    linarith
  have h1_sub_nn : 0 ≤ 1 - δ₀ / poly.perimeter := sub_nonneg.mpr ((div_le_one hP_pos).mpr hδ₀_le_P)
  let B₁ : Set (Fin n → E₂) := {ω | ¬ Set.range ω ⊆ frontier (poly.hull ℝ)}
  let B₂ : Set (Fin n → E₂) := ⋃ k : Fin n, (fun ω : Fin n → E₂ ↦ ω k) ⁻¹' poly.vertexSet
  let B₃ : Set (Fin n → E₂) := ⋃ i : Fin M, Set.univ.pi (fun _ : Fin n ↦ (outHalfEdge poly i δ₀)ᶜ)
  let B₄ : Set (Fin n → E₂) := ⋃ i : Fin M, Set.univ.pi (fun _ : Fin n ↦ (prevHalfEdge poly i δ₀)ᶜ)
  have hsub : (goodSampleEvent poly δ₀ n)ᶜ ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
    intro ω hω
    rw [Set.mem_compl_iff, mem_goodSampleEvent_iff] at hω
    by_cases hfr : Set.range ω ⊆ frontier (poly.hull ℝ)
    · by_cases hvtx : Disjoint (Set.range ω) poly.vertexSet
      · have hmiss : ¬ ∀ i : Fin M, (Set.range ω ∩ outHalfEdge poly i δ₀).Nonempty ∧
            (Set.range ω ∩ prevHalfEdge poly i δ₀).Nonempty := fun h ↦ hω ⟨hfr, hvtx, h⟩
        push Not at hmiss
        obtain ⟨i, hi⟩ := hmiss
        by_cases hout : (Set.range ω ∩ outHalfEdge poly i δ₀).Nonempty
        · refine Or.inr (Set.mem_iUnion.mpr ⟨i, fun k _ hmem ↦ ?_⟩)
          exact Set.notMem_empty (ω k) ((hi hout) ▸ ⟨⟨k, rfl⟩, hmem⟩)
        · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, fun k _ hmem ↦ ?_⟩))
          exact hout ⟨ω k, ⟨k, rfl⟩, hmem⟩
      · rw [Set.not_disjoint_iff] at hvtx
        obtain ⟨_, ⟨k, rfl⟩, hkv⟩ := hvtx
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hkv⟩)))
    · exact Or.inl (Or.inl (Or.inl hfr))
  have hB₁ : μ_n B₁ = 0 :=
    ae_iff.mp (Convex.ae_range_subset_frontier_boundarySampleMeasure (poly.hull ℝ) n)
  have hB₂ : μ_n B₂ = 0 := by
    refine measure_iUnion_null fun k ↦ ?_
    have hvtx_meas : MeasurableSet poly.vertexSet :=
      (Set.finite_range poly).isClosed.measurableSet
    have hmp := MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ μ) k
    change Measure.pi (fun _ : Fin n ↦ μ) ((fun ω : Fin n → E₂ ↦ ω k) ⁻¹' poly.vertexSet) = 0
    rw [hmp.measure_preimage hvtx_meas.nullMeasurableSet]
    rw [show μ = Convex.boundaryUniformMeasure (poly.hull ℝ) from rfl,
      Convex.boundaryUniformMeasure_apply hvtx_meas, finrank_E2_sub_one]
    have hzero : (μHE[1] : Measure E₂) (poly.vertexSet ∩ frontier (poly.hull ℝ)) = 0 :=
      measure_mono_null Set.inter_subset_left (euclideanHausdorffMeasure_vertexSet_eq_zero poly)
    rw [hzero, mul_zero]
  have hB₃ : μ_n B₃ ≤ ENNReal.ofReal ((M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hterm : ∀ i : Fin M,
        μ_n (Set.univ.pi fun _ : Fin n ↦ (outHalfEdge poly i δ₀)ᶜ) =
          ENNReal.ofReal ((1 - δ₀ / poly.perimeter) ^ n) := fun i ↦ by
      rw [show μ_n = Convex.boundarySampleMeasure (poly.hull ℝ) n from rfl,
        Convex.boundarySampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      rw [measure_compl (measurableSet_outHalfEdge hpoly i δ₀) (measure_ne_top _ _), measure_univ,
        boundaryUniformMeasure_outHalfEdge hpoly i (by linarith [hδ₀_edge i]),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
        ← ENNReal.ofReal_pow h1_sub_nn]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  have hB₄ : μ_n B₄ ≤ ENNReal.ofReal ((M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) := by
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hterm : ∀ i : Fin M,
        μ_n (Set.univ.pi fun _ : Fin n ↦ (prevHalfEdge poly i δ₀)ᶜ) =
          ENNReal.ofReal ((1 - δ₀ / poly.perimeter) ^ n) := fun i ↦ by
      rw [show μ_n = Convex.boundarySampleMeasure (poly.hull ℝ) n from rfl,
        Convex.boundarySampleMeasure_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      rw [measure_compl (measurableSet_prevHalfEdge hpoly i δ₀) (measure_ne_top _ _), measure_univ,
        boundaryUniformMeasure_prevHalfEdge hpoly i
          (by linarith [hδ₀_edge ((finRotate M).symm i)]),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
        ← ENNReal.ofReal_pow h1_sub_nn]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  calc μ_n (goodSampleEvent poly δ₀ n)ᶜ
      ≤ μ_n (B₁ ∪ B₂ ∪ B₃ ∪ B₄) := measure_mono hsub
    _ ≤ μ_n B₁ + μ_n B₂ + μ_n B₃ + μ_n B₄ :=
        (measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ = μ_n B₃ + μ_n B₄ := by rw [hB₁, hB₂, add_zero, zero_add]
    _ ≤ ENNReal.ofReal ((M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) +
          ENNReal.ofReal ((M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) := add_le_add hB₃ hB₄
    _ = ENNReal.ofReal (2 * (M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- The failure probability of `goodSampleEvent poly δ₀ n` tends to `0` as `n → ∞`. -/
theorem tendsto_measureReal_goodSampleEvent_compl (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_edge : ∀ i : Fin M, 2 * δ₀ < poly.edgeLength i) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        (goodSampleEvent poly δ₀ n)ᶜ).toReal)
      Filter.atTop (nhds 0) := by
  have hP_pos : 0 < poly.perimeter := perimeter_pos hpoly
  have hδ₀_le_P : δ₀ ≤ poly.perimeter := by
    let i₀ : Fin M := ⟨0, by have := hpoly.three_le; omega⟩
    have h1 : 2 * δ₀ < poly.edgeLength i₀ := hδ₀_edge i₀
    have h2 : poly.edgeLength i₀ ≤ poly.perimeter := by
      rw [Polygon.perimeter_def]
      exact Finset.single_le_sum (fun j _ ↦ poly.edgeLength_nonneg j) (Finset.mem_univ i₀)
    linarith
  have hratio_pos : 0 < δ₀ / poly.perimeter := div_pos hδ₀_pos hP_pos
  have h1_sub_nn : 0 ≤ 1 - δ₀ / poly.perimeter := sub_nonneg.mpr ((div_le_one hP_pos).mpr hδ₀_le_P)
  have h1_sub_lt1 : 1 - δ₀ / poly.perimeter < 1 := by linarith
  have hpow : Filter.Tendsto (fun n : ℕ ↦ 2 * (M : ℝ) * (1 - δ₀ / poly.perimeter) ^ n)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1_sub_nn h1_sub_lt1).const_mul (2 * (M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (measure_goodSampleEvent_compl_le hpoly hδ₀_pos hδ₀_edge n)

/-- On `goodSampleEvent poly δ₀ n`, avoiding `outHalfEdge poly i a` and `prevHalfEdge poly i b`
for `a, b ≤ δ₀` is equivalent to `a < minOutDist` and `b < minPrevDist`. -/
theorem mem_vertexAvoidEvent_iff_of_good (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ} {n : ℕ}
    {ω : Fin n → E₂} (hgood : ω ∈ goodSampleEvent poly δ₀ n) {i : Fin M} {a b : ℝ}
    (ha : a ≤ δ₀) (hb : b ≤ δ₀) :
    ω ∈ vertexAvoidEvent poly n i a b ↔
      a < minOutDist poly (Set.range ω) δ₀ i ∧ b < minPrevDist poly (Set.range ω) δ₀ i := by
  obtain ⟨_, _, hhit⟩ := mem_goodSampleEvent_iff.mp hgood
  obtain ⟨hm_out_mem, hm_out_range⟩ :=
    minOutDist_mem_and_add_mem hpoly (Set.finite_range ω) (hhit i).1
  obtain ⟨hm_prev_mem, hm_prev_range⟩ :=
    minPrevDist_mem_and_add_mem hpoly (Set.finite_range ω) (hhit i).2
  rw [mem_vertexAvoidEvent_iff, forall_and]
  refine and_congr ?_ ?_
  · constructor
    · intro havoid
      by_contra hle
      obtain ⟨k, hk⟩ := hm_out_range
      exact havoid k ⟨minOutDist poly (Set.range ω) δ₀ i,
        ⟨hm_out_mem.1, not_lt.mp hle⟩, hk.symm⟩
    · intro hlt k hmem
      obtain ⟨t, ⟨ht0, hta⟩, htk⟩ := hmem
      have hle : minOutDist poly (Set.range ω) δ₀ i ≤ t := by
        rw [minOutDist_def]
        exact csInf_le ⟨0, fun _ ht ↦ ht.1.1.le⟩ ⟨⟨ht0, hta.trans ha⟩, k, htk.symm⟩
      linarith
  · constructor
    · intro havoid
      by_contra hle
      obtain ⟨k, hk⟩ := hm_prev_range
      exact havoid k ⟨minPrevDist poly (Set.range ω) δ₀ i,
        ⟨hm_prev_mem.1, not_lt.mp hle⟩, hk.symm⟩
    · intro hlt k hmem
      obtain ⟨t, ⟨ht0, htb⟩, htk⟩ := hmem
      have hle : minPrevDist poly (Set.range ω) δ₀ i ≤ t := by
        rw [minPrevDist_def]
        exact csInf_le ⟨0, fun _ ht ↦ ht.1.1.le⟩ ⟨⟨ht0, htb.trans hb⟩, k, htk.symm⟩
      linarith

end GoodSampleEvent

/-! ### 4. Wedge step-bin events and Poisson-limit step-approximation convergence -/

section WedgeStepBin

variable {M : ℕ} {o : Orientation ℝ E₂ (Fin 2)} {poly : Polygon E₂ M}

/-- Rectangular step-bin event at vertex `i`: the sample avoids `outHalfEdge poly i y₁` and
`prevHalfEdge poly i c`, while hitting `outHalfEdge poly i y₂`. -/
def wedgeStepBin (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (y₁ y₂ c : ℝ) : Set (Fin n → E₂) :=
  (vertexAvoidEvent poly n i y₁ 0 \ vertexAvoidEvent poly n i y₂ 0) ∩
    vertexAvoidEvent poly n i 0 c

/-- Definitional unfolding of `wedgeStepBin`. -/
theorem wedgeStepBin_def (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (y₁ y₂ c : ℝ) :
    wedgeStepBin poly n i y₁ y₂ c =
      (vertexAvoidEvent poly n i y₁ 0 \ vertexAvoidEvent poly n i y₂ 0) ∩
        vertexAvoidEvent poly n i 0 c := rfl

@[simp, grind =]
theorem wedgeStepBin_self (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (y c : ℝ) :
    wedgeStepBin poly n i y y c = ∅ := by
  simp [wedgeStepBin_def]

/-- `wedgeStepBin poly n i y₁ y₂ c` is measurable for a strictly positively convex polygon. -/
theorem measurableSet_wedgeStepBin (hpoly : poly.IsStrictlyPosConvex o) (n : ℕ) (i : Fin M)
    (y₁ y₂ c : ℝ) : MeasurableSet (wedgeStepBin poly n i y₁ y₂ c) :=
  ((measurableSet_vertexAvoidEvent hpoly n i y₁ 0).diff
    (measurableSet_vertexAvoidEvent hpoly n i y₂ 0)).inter
    (measurableSet_vertexAvoidEvent hpoly n i 0 c)

private lemma wedgeStepBin_eq_sdiff (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) (y₁ y₂ c : ℝ) :
    wedgeStepBin poly n i y₁ y₂ c =
      vertexAvoidEvent poly n i y₁ c \ vertexAvoidEvent poly n i y₂ c := by
  rw [wedgeStepBin_def, ← vertexAvoidEvent_inter_zero poly n i y₁ c,
    ← vertexAvoidEvent_inter_zero poly n i y₂ c]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  tauto

/-- When `y₁ ≤ y₂`, the indicator of `wedgeStepBin poly n i y₁ y₂ c` is the difference of two
vertex-avoidance indicators. -/
theorem indicator_wedgeStepBin (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) {y₁ y₂ c : ℝ}
    (hy : y₁ ≤ y₂) (ω : Fin n → E₂) :
    (wedgeStepBin poly n i y₁ y₂ c).indicator (fun _ ↦ (1 : ℝ)) ω =
      (vertexAvoidEvent poly n i y₁ c).indicator (fun _ ↦ (1 : ℝ)) ω -
        (vertexAvoidEvent poly n i y₂ c).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [wedgeStepBin_eq_sdiff]
  have hsub : vertexAvoidEvent poly n i y₂ c ⊆ vertexAvoidEvent poly n i y₁ c :=
    vertexAvoidEvent_anti poly n i hy le_rfl
  by_cases h2 : ω ∈ vertexAvoidEvent poly n i y₂ c
  · have h1 : ω ∈ vertexAvoidEvent poly n i y₁ c := hsub h2
    simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
      Set.indicator_of_notMem (show ω ∉ _ \ _ from fun h ↦ h.2 h2)]
  · by_cases h1 : ω ∈ vertexAvoidEvent poly n i y₁ c
    · simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem (show ω ∈ _ \ _ from ⟨h1, h2⟩)]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show ω ∉ _ \ _ from fun h ↦ h1 h.1)]

/-- Step bins whose outgoing intervals satisfy `y₂ ≤ z₁` are disjoint. -/
theorem disjoint_wedgeStepBin_of_le (poly : Polygon E₂ M) (n : ℕ) (i : Fin M)
    {y₁ y₂ z₁ z₂ c₁ c₂ : ℝ} (h : y₂ ≤ z₁) :
    Disjoint (wedgeStepBin poly n i y₁ y₂ c₁) (wedgeStepBin poly n i z₁ z₂ c₂) := by
  rw [Set.disjoint_left]
  intro ω hω₁ hω₂
  rw [wedgeStepBin_def] at hω₁ hω₂
  exact hω₁.1.2 (vertexAvoidEvent_anti poly n i h le_rfl hω₂.1.1)

/-- A step bin with `y₂ ≤ R` is disjoint from the outer tail event `vertexAvoidEvent poly n i R 0`.
-/
theorem disjoint_wedgeStepBin_tail (poly : Polygon E₂ M) (n : ℕ) (i : Fin M) {y₁ y₂ R c : ℝ}
    (h : y₂ ≤ R) :
    Disjoint (wedgeStepBin poly n i y₁ y₂ c) (vertexAvoidEvent poly n i R 0) := by
  rw [Set.disjoint_left]
  intro ω hω₁ hω₂
  rw [wedgeStepBin_def] at hω₁
  exact hω₁.1.2 (vertexAvoidEvent_anti poly n i h le_rfl hω₂)

/-- Characterization of `wedgeStepBin` on `goodSampleEvent poly δ₀ n` in terms of `minOutDist` and
`minPrevDist`. -/
theorem mem_wedgeStepBin_iff_of_good (hpoly : poly.IsStrictlyPosConvex o) {δ₀ : ℝ}
    (hδ₀_nn : 0 ≤ δ₀) {n : ℕ} {ω : Fin n → E₂} (hgood : ω ∈ goodSampleEvent poly δ₀ n)
    {i : Fin M} {y₁ y₂ c : ℝ} (hy₁ : y₁ ≤ δ₀) (hy₂ : y₂ ≤ δ₀) (hc : c ≤ δ₀) :
    ω ∈ wedgeStepBin poly n i y₁ y₂ c ↔
      y₁ < minOutDist poly (Set.range ω) δ₀ i ∧
        minOutDist poly (Set.range ω) δ₀ i ≤ y₂ ∧
        c < minPrevDist poly (Set.range ω) δ₀ i := by
  obtain ⟨_, _, hhit⟩ := mem_goodSampleEvent_iff.mp hgood
  have hout_pos : 0 < minOutDist poly (Set.range ω) δ₀ i :=
    (minOutDist_mem_and_add_mem hpoly (Set.finite_range ω) (hhit i).1).1.1
  have hprev_pos : 0 < minPrevDist poly (Set.range ω) δ₀ i :=
    (minPrevDist_mem_and_add_mem hpoly (Set.finite_range ω) (hhit i).2).1.1
  rw [wedgeStepBin_def, Set.mem_inter_iff, Set.mem_sdiff,
    mem_vertexAvoidEvent_iff_of_good hpoly hgood hy₁ hδ₀_nn,
    mem_vertexAvoidEvent_iff_of_good hpoly hgood hy₂ hδ₀_nn,
    mem_vertexAvoidEvent_iff_of_good hpoly hgood hδ₀_nn hc]
  simp only [hout_pos, hprev_pos, and_true, true_and, not_lt, and_assoc]

private lemma indicator_compl_biUnion_disjoint {α : Type*} {K : ℕ} {B : Fin K → Set α}
    (hdisj : Pairwise fun j k ↦ Disjoint (B j) (B k)) (x : α) :
    ((⋃ j : Fin K, B j)ᶜ).indicator (fun _ ↦ (1 : ℝ)) x =
      1 - ∑ j : Fin K, (B j).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ ⋃ j : Fin K, B j
  · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]
    rw [Finset.sum_eq_single j₀
      (fun j _ hne ↦ Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hne.symm) hj₀) _)
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    rw [Set.indicator_of_mem hj₀, sub_self]
  · rw [Set.indicator_of_mem hx]
    have hsum0 : ∑ j : Fin K, (B j).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
      Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (fun hj ↦ hx (Set.mem_iUnion.mpr ⟨j, hj⟩)) _
    rw [hsum0, sub_zero]

private lemma monotone_of_castSucc_le_succ {K : ℕ} {f : Fin (K + 1) → ℝ}
    (h : ∀ j : Fin K, f j.castSucc ≤ f j.succ) : Monotone f :=
  Fin.monotone_iff_le_succ.mpr h

/-- Poisson-limit convergence of the joint avoidance probability for finite monotone families of
rescaled `wedgeStepBin` rectangles across all vertices. -/
theorem tendsto_measureReal_avoid_stepBins (hpoly : poly.IsStrictlyPosConvex o) {K : ℕ}
    (z : Fin M → Fin (K + 1) → ℝ) (c : Fin M → Fin K → ℝ)
    (hz0 : ∀ i : Fin M, 0 ≤ z i 0)
    (hz_mono : ∀ (i : Fin M) (j : Fin K), z i j.castSucc ≤ z i j.succ)
    (hc : ∀ (i : Fin M) (j : Fin K), 0 ≤ c i j) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        (⋂ i : Fin M, (⋃ j : Fin K,
          wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
            (z i j.succ / (n : ℝ)) (c i j / (n : ℝ)))ᶜ)).toReal)
      Filter.atTop
      (nhds (∏ i : Fin M, (1 - ∑ j : Fin K,
        (Real.exp (-((z i j.castSucc + c i j) / poly.perimeter)) -
          Real.exp (-((z i j.succ + c i j) / poly.perimeter)))))) := by
  let ι := Option (Fin K ⊕ Fin K)
  let w : Fin M → ι → ℝ := fun _ m ↦ match m with
    | none => 1
    | some (Sum.inl _) => -1
    | some (Sum.inr _) => 1
  let a : Fin M → ι → ℝ := fun i m ↦ match m with
    | none => 0
    | some (Sum.inl j) => z i j.castSucc
    | some (Sum.inr j) => z i j.succ
  let b : Fin M → ι → ℝ := fun i m ↦ match m with
    | none => 0
    | some (Sum.inl j) => c i j
    | some (Sum.inr j) => c i j
  have ha_nn : ∀ i m, 0 ≤ a i m := fun i m ↦ match m with
    | none => le_rfl
    | some (Sum.inl j) => (hz0 i).trans (monotone_of_castSucc_le_succ (hz_mono i) (Fin.zero_le _))
    | some (Sum.inr j) => (hz0 i).trans (monotone_of_castSucc_le_succ (hz_mono i) (Fin.zero_le _))
  have hb_nn : ∀ i m, 0 ≤ b i m := fun i m ↦ match m with
    | none => le_rfl
    | some (Sum.inl j) => hc i j
    | some (Sum.inr j) => hc i j
  have hbase := tendsto_integral_prod_sum_vertexAvoidEvent hpoly w a b ha_nn hb_nn
  have hlim_eq : (∏ i : Fin M, ∑ m : ι, w i m * Real.exp (-((a i m + b i m) / poly.perimeter))) =
      ∏ i : Fin M, (1 - ∑ j : Fin K,
        (Real.exp (-((z i j.castSucc + c i j) / poly.perimeter)) -
          Real.exp (-((z i j.succ + c i j) / poly.perimeter)))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, a, b]
    simp only [add_zero, zero_div, neg_zero, Real.exp_zero, mul_one, neg_one_mul, one_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hlim_eq] at hbase
  refine hbase.congr fun n ↦ ?_
  have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
    isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  have hmeas : MeasurableSet (⋂ i : Fin M, (⋃ j : Fin K,
      wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
        (z i j.succ / (n : ℝ)) (c i j / (n : ℝ)))ᶜ) :=
    MeasurableSet.iInter fun i ↦ (MeasurableSet.iUnion fun j ↦
      measurableSet_wedgeStepBin hpoly n i _ _ _).compl
  rw [← Measure.real_def, ← integral_indicator_one hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (∏ i : Fin M, ∑ m : ι, w i m * (vertexAvoidEvent poly n i (a i m / (n : ℝ))
      (b i m / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω) =
    (⋂ i : Fin M, (⋃ j : Fin K, wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
      (z i j.succ / (n : ℝ)) (c i j / (n : ℝ)))ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω
  rw [← prod_indicator_eq_indicator_iInter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdisj : Pairwise fun j k : Fin K ↦
      Disjoint
        (wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
          (z i j.succ / (n : ℝ)) (c i j / (n : ℝ)))
        (wedgeStepBin poly n i (z i k.castSucc / (n : ℝ))
          (z i k.succ / (n : ℝ)) (c i k / (n : ℝ))) := by
    intro j k hjk
    have hm := monotone_of_castSucc_le_succ (hz_mono i)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact disjoint_wedgeStepBin_of_le poly n i
        (div_le_div_of_nonneg_right (hm (Fin.succ_le_castSucc_iff.mpr hlt)) (Nat.cast_nonneg n))
    · exact (disjoint_wedgeStepBin_of_le poly n i
        (div_le_div_of_nonneg_right (hm (Fin.succ_le_castSucc_iff.mpr hgt))
          (Nat.cast_nonneg n))).symm
  rw [indicator_compl_biUnion_disjoint hdisj, Fintype.sum_option, Fintype.sum_sum_type]
  dsimp [w, a, b]
  simp only [zero_div, vertexAvoidEvent_zero_zero, Set.indicator_univ, mul_one, neg_one_mul,
    one_mul]
  have hind : ∀ j : Fin K,
      (wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
        (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω =
      (vertexAvoidEvent poly n i (z i j.castSucc / (n : ℝ)) (c i j / (n : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) ω -
      (vertexAvoidEvent poly n i (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) ω := fun j ↦
    indicator_wedgeStepBin poly n i
      (div_le_div_of_nonneg_right (hz_mono i j) (Nat.cast_nonneg n)) ω
  simp_rw [hind, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Poisson-limit convergence of the joint avoidance probability for finite monotone families of
rescaled `wedgeStepBin` rectangles together with an outer tail event `vertexAvoidEvent (R i / n) 0`.
-/
theorem tendsto_measureReal_avoid_stepBins_and_tail (hpoly : poly.IsStrictlyPosConvex o) {K : ℕ}
    (z : Fin M → Fin (K + 1) → ℝ) (c : Fin M → Fin K → ℝ) (R : Fin M → ℝ)
    (hz0 : ∀ i : Fin M, 0 ≤ z i 0)
    (hz_mono : ∀ (i : Fin M) (j : Fin K), z i j.castSucc ≤ z i j.succ)
    (hc : ∀ (i : Fin M) (j : Fin K), 0 ≤ c i j)
    (hR : ∀ i : Fin M, z i (Fin.last K) ≤ R i) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Convex.boundarySampleMeasure (poly.hull ℝ) n
        (⋂ i : Fin M, ((⋃ j : Fin K,
          wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
            (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))) ∪
          vertexAvoidEvent poly n i (R i / (n : ℝ)) 0)ᶜ)).toReal)
      Filter.atTop
      (nhds (∏ i : Fin M, (1 - (∑ j : Fin K,
        (Real.exp (-((z i j.castSucc + c i j) / poly.perimeter)) -
          Real.exp (-((z i j.succ + c i j) / poly.perimeter)))) -
        Real.exp (-(R i / poly.perimeter))))) := by
  let ι := Option (Option (Fin K ⊕ Fin K))
  let w : Fin M → ι → ℝ := fun _ m ↦ match m with
    | none => 1
    | some none => -1
    | some (some (Sum.inl _)) => -1
    | some (some (Sum.inr _)) => 1
  let a : Fin M → ι → ℝ := fun i m ↦ match m with
    | none => 0
    | some none => R i
    | some (some (Sum.inl j)) => z i j.castSucc
    | some (some (Sum.inr j)) => z i j.succ
  let b : Fin M → ι → ℝ := fun i m ↦ match m with
    | none => 0
    | some none => 0
    | some (some (Sum.inl j)) => c i j
    | some (some (Sum.inr j)) => c i j
  have ha_nn : ∀ i m, 0 ≤ a i m := fun i m ↦ match m with
    | none => le_rfl
    | some none =>
        ((hz0 i).trans (monotone_of_castSucc_le_succ (hz_mono i) (Fin.zero_le _))).trans (hR i)
    | some (some (Sum.inl j)) =>
        (hz0 i).trans (monotone_of_castSucc_le_succ (hz_mono i) (Fin.zero_le _))
    | some (some (Sum.inr j)) =>
        (hz0 i).trans (monotone_of_castSucc_le_succ (hz_mono i) (Fin.zero_le _))
  have hb_nn : ∀ i m, 0 ≤ b i m := fun i m ↦ match m with
    | none => le_rfl
    | some none => le_rfl
    | some (some (Sum.inl j)) => hc i j
    | some (some (Sum.inr j)) => hc i j
  have hbase := tendsto_integral_prod_sum_vertexAvoidEvent hpoly w a b ha_nn hb_nn
  have hlim_eq : (∏ i : Fin M, ∑ m : ι, w i m * Real.exp (-((a i m + b i m) / poly.perimeter))) =
      ∏ i : Fin M, (1 - (∑ j : Fin K,
        (Real.exp (-((z i j.castSucc + c i j) / poly.perimeter)) -
          Real.exp (-((z i j.succ + c i j) / poly.perimeter)))) -
        Real.exp (-(R i / poly.perimeter))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
    dsimp [w, a, b]
    simp only [add_zero, zero_div, neg_zero, Real.exp_zero, mul_one, neg_one_mul, one_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hlim_eq] at hbase
  refine hbase.congr fun n ↦ ?_
  have : IsProbabilityMeasure (Convex.boundarySampleMeasure (poly.hull ℝ) n) :=
    isProbabilityMeasure_boundarySampleMeasure_hull hpoly n
  have hmeas : MeasurableSet (⋂ i : Fin M, ((⋃ j : Fin K,
      wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
        (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))) ∪
      vertexAvoidEvent poly n i (R i / (n : ℝ)) 0)ᶜ) :=
    MeasurableSet.iInter fun i ↦ ((MeasurableSet.iUnion fun j ↦
      measurableSet_wedgeStepBin hpoly n i _ _ _).union
      (measurableSet_vertexAvoidEvent hpoly n i _ _)).compl
  rw [← Measure.real_def, ← integral_indicator_one hmeas]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change (∏ i : Fin M, ∑ m : ι, w i m * (vertexAvoidEvent poly n i (a i m / (n : ℝ))
      (b i m / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω) =
    (⋂ i : Fin M, ((⋃ j : Fin K, wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
      (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))) ∪
      vertexAvoidEvent poly n i (R i / (n : ℝ)) 0)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω
  rw [← prod_indicator_eq_indicator_iInter]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let B : Fin K → Set (Fin n → E₂) := fun j ↦
    wedgeStepBin poly n i (z i j.castSucc / (n : ℝ)) (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))
  let T : Set (Fin n → E₂) := vertexAvoidEvent poly n i (R i / (n : ℝ)) 0
  have hdisj_B : Pairwise fun j k : Fin K ↦ Disjoint (B j) (B k) := by
    intro j k hjk
    have hm := monotone_of_castSucc_le_succ (hz_mono i)
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact disjoint_wedgeStepBin_of_le poly n i
        (div_le_div_of_nonneg_right (hm (Fin.succ_le_castSucc_iff.mpr hlt)) (Nat.cast_nonneg n))
    · exact (disjoint_wedgeStepBin_of_le poly n i
        (div_le_div_of_nonneg_right (hm (Fin.succ_le_castSucc_iff.mpr hgt))
          (Nat.cast_nonneg n))).symm
  have hdisj_BT : Disjoint (⋃ j : Fin K, B j) T := by
    rw [Set.disjoint_iUnion_left]
    intro j
    have hle : z i j.succ ≤ R i :=
      (monotone_of_castSucc_le_succ (hz_mono i) (Fin.le_last j.succ)).trans (hR i)
    exact disjoint_wedgeStepBin_tail poly n i
      (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n))
  have hcompl_ind : (((⋃ j : Fin K, B j) ∪ T)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω =
      1 - (∑ j : Fin K, (B j).indicator (fun _ ↦ (1 : ℝ)) ω) -
        T.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hT : ω ∈ T
    · have hnotB : ω ∉ ⋃ j : Fin K, B j := Set.disjoint_right.mp hdisj_BT hT
      have hB0 : ∑ j : Fin K, (B j).indicator (fun _ ↦ (1 : ℝ)) ω = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          Set.indicator_of_notMem (fun hj ↦ hnotB (Set.mem_iUnion.mpr ⟨j, hj⟩)) _
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Or.inr hT)),
        Set.indicator_of_mem hT, hB0]
      ring
    · have heq : ω ∈ ((⋃ j : Fin K, B j) ∪ T)ᶜ ↔ ω ∈ (⋃ j : Fin K, B j)ᶜ := by
        simp [hT]
      rw [Set.indicator_of_notMem hT, sub_zero, ← indicator_compl_biUnion_disjoint hdisj_B]
      by_cases hB : ω ∈ (⋃ j : Fin K, B j)ᶜ
      · rw [Set.indicator_of_mem (heq.mpr hB), Set.indicator_of_mem hB]
      · rw [Set.indicator_of_notMem (fun h ↦ hB (heq.mp h)), Set.indicator_of_notMem hB]
  change (∑ m : ι, w i m * (vertexAvoidEvent poly n i (a i m / (n : ℝ))
      (b i m / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω) =
    (((⋃ j : Fin K, B j) ∪ T)ᶜ).indicator (fun _ ↦ (1 : ℝ)) ω
  rw [hcompl_ind, Fintype.sum_option, Fintype.sum_option, Fintype.sum_sum_type]
  dsimp [w, a, b, B, T]
  simp only [zero_div, vertexAvoidEvent_zero_zero, Set.indicator_univ, mul_one, neg_one_mul,
    one_mul]
  have hind : ∀ j : Fin K,
      (wedgeStepBin poly n i (z i j.castSucc / (n : ℝ))
        (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))).indicator (fun _ ↦ (1 : ℝ)) ω =
      (vertexAvoidEvent poly n i (z i j.castSucc / (n : ℝ)) (c i j / (n : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) ω -
      (vertexAvoidEvent poly n i (z i j.succ / (n : ℝ)) (c i j / (n : ℝ))).indicator
        (fun _ ↦ (1 : ℝ)) ω := fun j ↦
    indicator_wedgeStepBin poly n i
      (div_le_div_of_nonneg_right (hz_mono i j) (Nat.cast_nonneg n)) ω
  simp_rw [hind, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end WedgeStepBin

end Papers.arxiv_2404_02870
