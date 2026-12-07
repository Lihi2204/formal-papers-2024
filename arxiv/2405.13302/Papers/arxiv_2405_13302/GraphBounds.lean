module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonwoo Kang, Heehyun Park, "Accelerated
   Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation",
   arXiv:2405.13302 (v1), https://arxiv.org/abs/2405.13302v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Papers.arxiv_2405_13302.IntegerMetricBounds

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling

/-!
# Ollivier–Ricci Curvature Lower Bounds on Unweighted and Weighted Graphs

Formalization of Appendix A.3 (`main.tex`, lines 546–588) of Kang and Park
(`arXiv:2405.13302v1`), specializing Theorems 1–2
to locally finite connected simple graphs with unweighted and positive-edge-weighted random walks.

## Main declarations

- `Papers.arxiv_2405_13302.graphNeighborMeasure`,
  `Papers.arxiv_2405_13302.wassersteinEDist_graphNeighborMeasure_eq`,
  `Papers.arxiv_2405_13302.ollivierCurvature_localKernel_graphNeighborMeasure_eq`: bridge
  between `SimpleGraph.neighborUniformMeasure` / `SimpleGraph.ollivierRicci` on `WithGraphMetric G`
  and `SimpleGraph.WithGraphDist`.
- `Papers.arxiv_2405_13302.jostLiuDegreeCurvatureBound`,
  `Papers.arxiv_2405_13302.wassersteinEDist_neighborUniformMeasure_le_jostLiu`,
  `Papers.arxiv_2405_13302.jostLiuDegreeCurvatureBound_le_ollivierRicci`: unweighted graph
  Wasserstein upper bound and Ollivier–Ricci curvature lower bound (`main.tex`, lines 547–558).
- `Papers.arxiv_2405_13302.weightedDegree`, `Papers.arxiv_2405_13302.weightedNeighborMeasure`,
  `Papers.arxiv_2405_13302.weightedGraphWassersteinBound`,
  `Papers.arxiv_2405_13302.weightedGraphCurvatureBound`,
  `Papers.arxiv_2405_13302.wassersteinEDist_weightedNeighborMeasure_le`,
  `Papers.arxiv_2405_13302.weightedGraphCurvatureBound_le_ollivierCurvature`: weighted graph
  Jost–Liu bounds (Theorem 6, `main.tex`, lines 566–577).
- `Papers.arxiv_2405_13302.lazyWeightedGraphCurvatureBound_le_ollivierCurvature`: `α`-lazy
  weighted graph curvature lower bound (Theorem 7, `main.tex`, lines 581–587).

## Source correspondence

- `main.tex`, lines 547–562: `wassersteinEDist_neighborUniformMeasure_le_jostLiu`,
  `jostLiuDegreeCurvatureBound_le_ollivierRicci`.
- Theorem 6 (`main.tex`, lines 566–577):
  `wassersteinEDist_weightedNeighborMeasure_le`, `weightedGraphCurvatureBound_le_ollivierCurvature`.
- Theorem 7 (`main.tex`, lines 581–587):
  `lazyWeightedGraphCurvatureBound_le_ollivierCurvature`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_13302

/-- Discrete measurable space on `SimpleGraph.WithGraphDist` scoped to this namespace. -/
scoped instance instMeasurableSpaceWithGraphDist {V : Type*} (G : SimpleGraph V) :
    MeasurableSpace G.WithGraphDist := ⊤

/-- Every set is measurable in `SimpleGraph.WithGraphDist` under the discrete measurable space. -/
scoped instance instDiscreteMeasurableSpaceWithGraphDist {V : Type*} (G : SimpleGraph V) :
    DiscreteMeasurableSpace G.WithGraphDist := ⟨fun _ ↦ trivial⟩

/-! ### 1. Unweighted Locally Finite Connected Graphs (`main.tex`, lines 547–562) -/

section UnweightedGraphs

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [Fact G.Connected]

/-- Uniform neighbor probability measure transported onto the `MetricSpace` carrier
`G.WithGraphDist`. -/
noncomputable def graphNeighborMeasure (x : G.WithGraphDist) : Measure G.WithGraphDist :=
  (G.degree x.toVert : ℝ≥0∞)⁻¹ •
    ∑ w ∈ G.neighborFinset x.toVert, Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) w)

omit [Fact G.Connected] in
/-- Definitional unfolding for `graphNeighborMeasure`. -/
lemma graphNeighborMeasure_def (x : G.WithGraphDist) :
    graphNeighborMeasure G x =
      (G.degree x.toVert : ℝ≥0∞)⁻¹ •
        ∑ w ∈ G.neighborFinset x.toVert,
          Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) w) := by
  rfl

private lemma measure_finset_sum_apply_graph {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

omit [Fact G.Connected] in
/-- Singleton evaluation of `graphNeighborMeasure`. -/
theorem graphNeighborMeasure_singleton
    (x z : G.WithGraphDist) [Decidable (G.Adj x.toVert z.toVert)] :
    graphNeighborMeasure G x {z} =
      if G.Adj x.toVert z.toVert then (G.degree x.toVert : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [graphNeighborMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply_graph]
  have hterm : ∀ w ∈ G.neighborFinset x.toVert,
      (Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) w)) {z} =
        if w = z.toVert then 1 else 0 := by
    intro w _
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hwz : w = z.toVert
    · subst hwz
      have heq : (SimpleGraph.WithGraphDist.ofVert (Γ := G) z.toVert) = z :=
        SimpleGraph.WithGraphDist.ext rfl
      simp [Set.indicator, heq]
    · have hne : (SimpleGraph.WithGraphDist.ofVert (Γ := G) w) ≠ z :=
        fun h ↦ hwz (congrArg SimpleGraph.WithGraphDist.toVert h)
      simp [Set.indicator, hne, hwz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ z.toVert]
  by_cases hadj : G.Adj x.toVert z.toVert
  · simp [hadj, (G.mem_neighborFinset x.toVert z.toVert).2 hadj]
  · simp [hadj, show z.toVert ∉ G.neighborFinset x.toVert from
      fun h ↦ hadj ((G.mem_neighborFinset x.toVert z.toVert).1 h)]

omit [Fact G.Connected] in
/-- At any vertex of positive degree, `graphNeighborMeasure G x` is a probability measure. -/
theorem isProbabilityMeasure_graphNeighborMeasure {x : G.WithGraphDist}
    (hpos : 0 < G.degree x.toVert) :
    IsProbabilityMeasure (graphNeighborMeasure G x) := by
  refine ⟨?_⟩
  rw [graphNeighborMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply_graph]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)

/-- `graphNeighborMeasure G` is supported on closed unit balls of `G.WithGraphDist`. -/
theorem isUnitBallSupported_graphNeighborMeasure :
    IsUnitBallSupported (graphNeighborMeasure G) := by
  classical
  rw [isUnitBallSupported_def]
  intro x z hgt
  rw [graphNeighborMeasure_singleton]
  have hnadj : ¬ G.Adj x.toVert z.toVert := by
    intro hadj
    have hd1 : dist x z = 1 := by
      change (G.dist x.toVert z.toVert : ℝ) = 1
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
    linarith
  simp [hnadj]

omit [Fact G.Connected] in
/-- `graphNeighborMeasure G` is finitely supported at every vertex of a locally finite graph. -/
theorem isFinitelySupported_graphNeighborMeasure :
    IsFinitelySupported (graphNeighborMeasure G) := by
  classical
  rw [isFinitelySupported_def]
  intro x
  refine ⟨(G.neighborFinset x.toVert).image (SimpleGraph.WithGraphDist.ofVert (Γ := G)), ?_⟩
  rw [graphNeighborMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply_graph]
  have hzero : ∀ w ∈ G.neighborFinset x.toVert,
      (Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) w))
        (((G.neighborFinset x.toVert).image
          (SimpleGraph.WithGraphDist.ofVert (Γ := G)) : Finset G.WithGraphDist) :
            Set G.WithGraphDist)ᶜ = 0 := by
    intro w hw
    have hmem : SimpleGraph.WithGraphDist.ofVert (Γ := G) w ∈
        ((G.neighborFinset x.toVert).image
          (SimpleGraph.WithGraphDist.ofVert (Γ := G)) : Finset G.WithGraphDist) :=
      Finset.mem_image.2 ⟨w, hw, rfl⟩
    rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Finset.mem_coe.2 hmem))]
  rw [Finset.sum_eq_zero hzero, mul_zero]

omit [Fact G.Connected] in
private lemma graphNeighborMeasure_eq_finiteProbMeasure {u : V} (hu : 0 < G.degree u) :
    graphNeighborMeasure G (SimpleGraph.WithGraphDist.ofVert (Γ := G) u) =
      MeasureTheory.finiteProbMeasure
        (fun w : G.neighborFinset u ↦ SimpleGraph.WithGraphDist.ofVert (Γ := G) w.1)
        (fun _ ↦ (G.degree u : ℝ)⁻¹) := by
  rw [graphNeighborMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum,
    ← Finset.sum_coe_sort (G.neighborFinset u)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hu), ENNReal.ofReal_natCast]

omit [Fact G.Connected] in
private lemma neighborUniformMeasure_eq_finiteProbMeasure' {u : V} (hu : 0 < G.degree u) :
    G.neighborUniformMeasure u =
      MeasureTheory.finiteProbMeasure
        (fun w : G.neighborFinset u ↦ SimpleGraph.toGraphMetric G w.1)
        (fun _ ↦ (G.degree u : ℝ)⁻¹) := by
  rw [G.neighborUniformMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum,
    ← Finset.sum_coe_sort (G.neighborFinset u)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hu), ENNReal.ofReal_natCast]

omit [G.LocallyFinite] in
private lemma edist_withGraphDist_eq_withGraphMetric (a b : V) :
    edist (SimpleGraph.WithGraphDist.ofVert (Γ := G) a)
      (SimpleGraph.WithGraphDist.ofVert (Γ := G) b) =
    EDist.edist (SimpleGraph.toGraphMetric G a) (SimpleGraph.toGraphMetric G b) := by
  rw [edist_dist, SimpleGraph.edist_withGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
    SimpleGraph.ofGraphMetric_toGraphMetric]
  change ENNReal.ofReal (G.dist a b : ℝ) = (G.edist a b).toENNReal
  have hr : G.Reachable a b := (Fact.out : G.Connected) a b
  rw [← hr.coe_dist_eq_edist, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

/-- The `1`-Wasserstein distance between `graphNeighborMeasure` laws on `G.WithGraphDist`
coincides with the `1`-Wasserstein distance between `SimpleGraph.neighborUniformMeasure` laws on
`WithGraphMetric G`. -/
theorem wassersteinEDist_graphNeighborMeasure_eq {u v : V} (huv : G.Adj u v) :
    TauCeti.wassersteinEDist 1
        (graphNeighborMeasure G (SimpleGraph.WithGraphDist.ofVert (Γ := G) u))
        (graphNeighborMeasure G (SimpleGraph.WithGraphDist.ofVert (Γ := G) v)) =
      TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v) := by
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have hwu : MeasureTheory.IsWeightVec (fun _ : G.neighborFinset u ↦ (G.degree u : ℝ)⁻¹) :=
    ⟨fun _ ↦ by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hu.ne')⟩
  have hwv : MeasureTheory.IsWeightVec (fun _ : G.neighborFinset v ↦ (G.degree v : ℝ)⁻¹) :=
    ⟨fun _ ↦ by positivity, by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hv.ne')⟩
  rw [graphNeighborMeasure_eq_finiteProbMeasure G hu,
    graphNeighborMeasure_eq_finiteProbMeasure G hv,
    neighborUniformMeasure_eq_finiteProbMeasure' G hu,
    neighborUniformMeasure_eq_finiteProbMeasure' G hv]
  obtain ⟨W₁, hW₁, hW₁_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : G.neighborFinset u ↦ SimpleGraph.WithGraphDist.ofVert (Γ := G) a.1)
    (fun b : G.neighborFinset v ↦ SimpleGraph.WithGraphDist.ofVert (Γ := G) b.1) hwu hwv
  obtain ⟨W₂, hW₂, hW₂_eq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : G.neighborFinset u ↦ SimpleGraph.toGraphMetric G a.1)
    (fun b : G.neighborFinset v ↦ SimpleGraph.toGraphMetric G b.1) hwu hwv
  have hle1 := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : G.neighborFinset u ↦ SimpleGraph.WithGraphDist.ofVert (Γ := G) a.1)
    (fun b : G.neighborFinset v ↦ SimpleGraph.WithGraphDist.ofVert (Γ := G) b.1) hW₂
  have hle2 := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun a : G.neighborFinset u ↦ SimpleGraph.toGraphMetric G a.1)
    (fun b : G.neighborFinset v ↦ SimpleGraph.toGraphMetric G b.1) hW₁
  simp only [ENNReal.toReal_one, ENNReal.rpow_one,
    edist_withGraphDist_eq_withGraphMetric] at hW₁_eq hW₂_eq hle1 hle2
  exact le_antisymm (hle1.trans hW₂_eq.symm.le) (hle2.trans hW₁_eq.symm.le)

/-- Ollivier–Ricci curvature of `localKernel (graphNeighborMeasure G)` matches
`SimpleGraph.ollivierRicci`. -/
theorem ollivierCurvature_localKernel_graphNeighborMeasure_eq {u v : V} (huv : G.Adj u v) :
    ollivierCurvature (localKernel (graphNeighborMeasure G))
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) u)
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) =
      G.ollivierRicci u v := by
  have hd : dist (SimpleGraph.WithGraphDist.ofVert (Γ := G) u)
      (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) = 1 := by
    change (G.dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  rw [ollivierCurvature_localKernel_of_dist_eq_one _ hd,
    wassersteinEDist_graphNeighborMeasure_eq G huv, G.ollivierRicci_of_adj huv]

omit [Fact G.Connected] in
/-- Closed-form Jost–Liu Ollivier–Ricci curvature lower bound on an unweighted graph
(`main.tex`, lines 554–557). -/
noncomputable def jostLiuDegreeCurvatureBound [DecidableEq V] (u v : V) : ℝ :=
  -(posPart (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹ -
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
        max (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹)) -
    (posPart (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹ -
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
        min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹)) +
    ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
      min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹

omit [Fact G.Connected] in
/-- Definitional unfolding for `jostLiuDegreeCurvatureBound`. -/
lemma jostLiuDegreeCurvatureBound_def [DecidableEq V] (u v : V) :
    jostLiuDegreeCurvatureBound G u v =
      -(posPart (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹ -
          ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
            max (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹)) -
        (posPart (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹ -
          ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
            min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹)) +
        ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
          min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
  rfl

/-- **Unweighted Graph Theorem (`main.tex`, lines 547–558, Wasserstein upper bound).**
For adjacent vertices `u, v` in a locally finite connected graph `G`,
`W₁(μ_u, μ_v).toReal ≤ 1 - jostLiuDegreeCurvatureBound G u v`. -/
theorem wassersteinEDist_neighborUniformMeasure_le_jostLiu [DecidableEq V] {u v : V}
    (huv : G.Adj u v) :
    (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal ≤
      1 - jostLiuDegreeCurvatureBound G u v := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  let x := SimpleGraph.WithGraphDist.ofVert (Γ := G) u
  let y := SimpleGraph.WithGraphDist.ofVert (Γ := G) v
  let C : Finset G.WithGraphDist :=
    (G.neighborFinset u ∩ G.neighborFinset v).image (SimpleGraph.WithGraphDist.ofVert (Γ := G))
  have hC : ∀ z : G.WithGraphDist, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1 := by
    intro z
    simp only [C, Finset.mem_image, Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨w, ⟨huw, hvw⟩, rfl⟩
      exact ⟨by change (G.dist u w : ℝ) = 1
                rw [SimpleGraph.dist_eq_one_iff_adj.2 huw, Nat.cast_one],
             by change (G.dist v w : ℝ) = 1
                rw [SimpleGraph.dist_eq_one_iff_adj.2 hvw, Nat.cast_one]⟩
    · rintro ⟨hxz, hyz⟩
      have hxz' : (G.dist u z.toVert : ℝ) = (1 : ℕ) := by simpa using hxz
      have hyz' : (G.dist v z.toVert : ℝ) = (1 : ℕ) := by simpa using hyz
      have huw : G.Adj u z.toVert := SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective hxz')
      have hvw : G.Adj v z.toVert := SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective hyz')
      exact ⟨z.toVert, ⟨huw, hvw⟩, SimpleGraph.WithGraphDist.ext rfl⟩
  let μ : G.WithGraphDist → Measure G.WithGraphDist := fun w ↦
    if hw : 0 < G.degree w.toVert then graphNeighborMeasure G w else Measure.dirac w
  have hμ_prob : ∀ w, IsProbabilityMeasure (μ w) := fun w ↦ by
    dsimp only [μ]
    split_ifs with hw
    · exact isProbabilityMeasure_graphNeighborMeasure G hw
    · infer_instance
  have hμx : μ x = graphNeighborMeasure G x := by simp [μ, x, hu]
  have hμy : μ y = graphNeighborMeasure G y := by simp [μ, y, hv]
  have hμ_supp : IsUnitBallSupported μ := (isUnitBallSupported_def _).2 fun a b hab ↦ by
    dsimp only [μ]
    split_ifs with ha
    · exact (isUnitBallSupported_def _).1 (isUnitBallSupported_graphNeighborMeasure G) a b hab
    · have hne : a ≠ b := fun h ↦ by subst h; simp at hab; linarith
      simp [hne]
  have hμ_fin : IsFinitelySupported μ := (isFinitelySupported_def _).2 fun a ↦ by
    dsimp only [μ]
    split_ifs with ha
    · exact (isFinitelySupported_def _).1 (isFinitelySupported_graphNeighborMeasure G) a
    · exact ⟨{a}, by simp⟩
  have hdxy : dist x y = 1 := by
    change (G.dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  have hbound := wassersteinEDist_le_jostLiuGeneralBound
    (isIntegerMetric_withGraphDist G) μ hμ_supp hμ_fin hdxy hC
  rw [hμx, hμy, wassersteinEDist_graphNeighborMeasure_eq G huv,
    jostLiuGeneralWassersteinBound_def, hμx, hμy] at hbound
  have hμxy : (graphNeighborMeasure G x {y}).toReal = (G.degree u : ℝ)⁻¹ := by
    simp [graphNeighborMeasure_singleton, x, y, huv]
  have hμyx : (graphNeighborMeasure G y {x}).toReal = (G.degree v : ℝ)⁻¹ := by
    simp [graphNeighborMeasure_singleton, x, y, huv.symm]
  have hsum_max : ∑ z ∈ C, max (graphNeighborMeasure G x {z}).toReal
      (graphNeighborMeasure G y {z}).toReal =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
        max (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h)]
    calc ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
          max (graphNeighborMeasure G x {SimpleGraph.WithGraphDist.ofVert (Γ := G) w}).toReal
              (graphNeighborMeasure G y {SimpleGraph.WithGraphDist.ofVert (Γ := G) w}).toReal
        = ∑ _w ∈ G.neighborFinset u ∩ G.neighborFinset v,
            max (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          obtain ⟨huw, hvw⟩ := Finset.mem_inter.1 hw
          simp [graphNeighborMeasure_singleton, x, y,
            (G.mem_neighborFinset u w).1 huw, (G.mem_neighborFinset v w).1 hvw]
      _ = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
            max (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_min : ∑ z ∈ C, min (graphNeighborMeasure G x {z}).toReal
      (graphNeighborMeasure G y {z}).toReal =
      ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
        min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h)]
    calc ∑ w ∈ G.neighborFinset u ∩ G.neighborFinset v,
          min (graphNeighborMeasure G x {SimpleGraph.WithGraphDist.ofVert (Γ := G) w}).toReal
              (graphNeighborMeasure G y {SimpleGraph.WithGraphDist.ofVert (Γ := G) w}).toReal
        = ∑ _w ∈ G.neighborFinset u ∩ G.neighborFinset v,
            min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          obtain ⟨huw, hvw⟩ := Finset.mem_inter.1 hw
          simp [graphNeighborMeasure_singleton, x, y,
            (G.mem_neighborFinset u w).1 huw, (G.mem_neighborFinset v w).1 hvw]
      _ = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) *
            min (G.degree u : ℝ)⁻¹ (G.degree v : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hμxy, hμyx, hsum_max, hsum_min] at hbound
  rw [jostLiuDegreeCurvatureBound_def]
  linarith

/-- **Unweighted Graph Theorem (`main.tex`, lines 553–558, Ollivier–Ricci curvature lower bound).**
For adjacent vertices `u, v` in a locally finite connected graph `G`,
`jostLiuDegreeCurvatureBound G u v ≤ G.ollivierRicci u v`. -/
theorem jostLiuDegreeCurvatureBound_le_ollivierRicci [DecidableEq V] {u v : V} (huv : G.Adj u v) :
    jostLiuDegreeCurvatureBound G u v ≤ G.ollivierRicci u v := by
  rw [G.ollivierRicci_of_adj huv]
  linarith [wassersteinEDist_neighborUniformMeasure_le_jostLiu G huv]

end UnweightedGraphs

/-! ### 2. Weighted Graphs -/

section WeightedGraphs

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] [Fact G.Connected]

omit [Fact G.Connected] in
/-- Weighted vertex degree `d_x = ∑_{y ∼ x} w_{xy}` (`main.tex`, line 106). -/
noncomputable def weightedDegree (w : V → V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, w u v

omit [Fact G.Connected] in
/-- Definitional unfolding for `weightedDegree`. -/
lemma weightedDegree_def (w : V → V → ℝ) (u : V) :
    weightedDegree G w u = ∑ v ∈ G.neighborFinset u, w u v := by rfl

omit [Fact G.Connected] in
/-- When `G.Adj u v` and edge weights are positive, `weightedDegree G w u > 0`. -/
theorem weightedDegree_pos_of_adj {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {u v : V} (huv : G.Adj u v) :
    0 < weightedDegree G w u := by
  rw [weightedDegree_def]
  exact Finset.sum_pos
    (fun y hy ↦ hw.pos ((G.mem_neighborFinset u y).1 hy))
    ⟨v, (G.mem_neighborFinset u v).2 huv⟩

omit [Fact G.Connected] in
/-- Weighted random-walk local probability measure `μ_x(y) = w_{xy} / d_x`
(Eq. (3), `main.tex`, lines 141–146) on `G.WithGraphDist`. -/
noncomputable def weightedNeighborMeasure (w : V → V → ℝ) (x : G.WithGraphDist) :
    Measure G.WithGraphDist :=
  ∑ y ∈ G.neighborFinset x.toVert,
    ENNReal.ofReal (w x.toVert y / weightedDegree G w x.toVert) •
      Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) y)

omit [Fact G.Connected] in
/-- Definitional unfolding for `weightedNeighborMeasure`. -/
lemma weightedNeighborMeasure_def (w : V → V → ℝ) (x : G.WithGraphDist) :
    weightedNeighborMeasure G w x =
      ∑ y ∈ G.neighborFinset x.toVert,
        ENNReal.ofReal (w x.toVert y / weightedDegree G w x.toVert) •
          Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) y) := by
  rfl

omit [Fact G.Connected] in
/-- Singleton evaluation of `weightedNeighborMeasure`. -/
theorem weightedNeighborMeasure_singleton (w : V → V → ℝ) (x z : G.WithGraphDist)
    [Decidable (G.Adj x.toVert z.toVert)] :
    weightedNeighborMeasure G w x {z} =
      if G.Adj x.toVert z.toVert then
        ENNReal.ofReal (w x.toVert z.toVert / weightedDegree G w x.toVert)
      else 0 := by
  classical
  rw [weightedNeighborMeasure_def, measure_finset_sum_apply_graph]
  have hterm : ∀ y ∈ G.neighborFinset x.toVert,
      (ENNReal.ofReal (w x.toVert y / weightedDegree G w x.toVert) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) y)) {z} =
        if y = z.toVert then
          ENNReal.ofReal (w x.toVert z.toVert / weightedDegree G w x.toVert)
        else 0 := by
    intro y _
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hyz : y = z.toVert
    · subst hyz
      have heq : (SimpleGraph.WithGraphDist.ofVert (Γ := G) z.toVert) = z :=
        SimpleGraph.WithGraphDist.ext rfl
      simp [Set.indicator, heq]
    · have hne : (SimpleGraph.WithGraphDist.ofVert (Γ := G) y) ≠ z :=
        fun h ↦ hyz (congrArg SimpleGraph.WithGraphDist.toVert h)
      simp [Set.indicator, hne, hyz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ z.toVert]
  by_cases hadj : G.Adj x.toVert z.toVert
  · simp [hadj, (G.mem_neighborFinset x.toVert z.toVert).2 hadj]
  · simp [hadj, show z.toVert ∉ G.neighborFinset x.toVert from
      fun h ↦ hadj ((G.mem_neighborFinset x.toVert z.toVert).1 h)]

omit [Fact G.Connected] in
/-- At any vertex of positive degree under positive edge weights, `weightedNeighborMeasure G w x`
is a probability measure. -/
theorem isProbabilityMeasure_weightedNeighborMeasure {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    {x : G.WithGraphDist} (hpos : 0 < G.degree x.toVert) :
    IsProbabilityMeasure (weightedNeighborMeasure G w x) := by
  refine ⟨?_⟩
  have hne : (G.neighborFinset x.toVert).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
    exact hpos
  obtain ⟨v₀, hv₀⟩ := hne
  have hd_pos : 0 < weightedDegree G w x.toVert :=
    weightedDegree_pos_of_adj G hw ((G.mem_neighborFinset x.toVert v₀).1 hv₀)
  rw [weightedNeighborMeasure_def, measure_finset_sum_apply_graph]
  have hterm : ∀ y ∈ G.neighborFinset x.toVert,
      (ENNReal.ofReal (w x.toVert y / weightedDegree G w x.toVert) •
        Measure.dirac (SimpleGraph.WithGraphDist.ofVert (Γ := G) y)) Set.univ =
        ENNReal.ofReal (w x.toVert y / weightedDegree G w x.toVert) := by
    intro y _
    simp
  rw [Finset.sum_congr rfl hterm,
    ← ENNReal.ofReal_sum_of_nonneg (fun y hy ↦ div_nonneg
      (hw.nonneg ((G.mem_neighborFinset x.toVert y).1 hy)) hd_pos.le),
    ← Finset.sum_div, ← weightedDegree_def, div_self hd_pos.ne', ENNReal.ofReal_one]

/-- `weightedNeighborMeasure G w` is supported on closed unit balls of `G.WithGraphDist`. -/
theorem isUnitBallSupported_weightedNeighborMeasure (w : V → V → ℝ) :
    IsUnitBallSupported (weightedNeighborMeasure G w) := by
  classical
  rw [isUnitBallSupported_def]
  intro x z hgt
  rw [weightedNeighborMeasure_singleton]
  have hnadj : ¬ G.Adj x.toVert z.toVert := by
    intro hadj
    have hd1 : dist x z = 1 := by
      change (G.dist x.toVert z.toVert : ℝ) = 1
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
    linarith
  simp [hnadj]

omit [Fact G.Connected] in
/-- `weightedNeighborMeasure G w` is finitely supported at every vertex of a locally finite
graph. -/
theorem isFinitelySupported_weightedNeighborMeasure (w : V → V → ℝ) :
    IsFinitelySupported (weightedNeighborMeasure G w) := by
  classical
  rw [isFinitelySupported_def]
  intro x
  refine ⟨(G.neighborFinset x.toVert).image (SimpleGraph.WithGraphDist.ofVert (Γ := G)), ?_⟩
  rw [weightedNeighborMeasure_def, measure_finset_sum_apply_graph]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hmem : SimpleGraph.WithGraphDist.ofVert (Γ := G) y ∈
      ((G.neighborFinset x.toVert).image
        (SimpleGraph.WithGraphDist.ofVert (Γ := G)) : Finset G.WithGraphDist) :=
    Finset.mem_image.2 ⟨y, hy, rfl⟩
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (Finset.measurableSet _).compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.2 (Finset.mem_coe.2 hmem)), mul_zero]

omit [Fact G.Connected] in
/-- Weighted graph Wasserstein upper bound (Theorem 6, `main.tex`, lines 569–570). -/
noncomputable def weightedGraphWassersteinBound [DecidableEq V] (w : V → V → ℝ) (x y : V) : ℝ :=
  1 + (posPart (1 - w x y / weightedDegree G w x - w x y / weightedDegree G w y -
        ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
          max (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y)) +
       posPart (1 - w x y / weightedDegree G w x - w x y / weightedDegree G w y -
        ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
          min (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y)) -
       ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
        min (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y))

omit [Fact G.Connected] in
/-- Definitional unfolding for `weightedGraphWassersteinBound`. -/
lemma weightedGraphWassersteinBound_def [DecidableEq V] (w : V → V → ℝ) (x y : V) :
    weightedGraphWassersteinBound G w x y =
      1 + (posPart (1 - w x y / weightedDegree G w x - w x y / weightedDegree G w y -
            ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
              max (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y)) +
           posPart (1 - w x y / weightedDegree G w x - w x y / weightedDegree G w y -
            ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
              min (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y)) -
           ∑ x₁ ∈ G.neighborFinset x ∩ G.neighborFinset y,
            min (w x₁ x / weightedDegree G w x) (w x₁ y / weightedDegree G w y)) := by
  rfl

omit [Fact G.Connected] in
/-- Weighted graph Ollivier–Ricci curvature lower bound (Theorem 6,
`main.tex`, lines 574–575). -/
noncomputable def weightedGraphCurvatureBound [DecidableEq V] (w : V → V → ℝ) (x y : V) : ℝ :=
  1 - weightedGraphWassersteinBound G w x y

omit [Fact G.Connected] in
/-- Definitional unfolding for `weightedGraphCurvatureBound`. -/
lemma weightedGraphCurvatureBound_def [DecidableEq V] (w : V → V → ℝ) (x y : V) :
    weightedGraphCurvatureBound G w x y = 1 - weightedGraphWassersteinBound G w x y := by rfl

omit [Fact G.Connected] in
private noncomputable def safeWeightedMeasure (w : V → V → ℝ) (z : G.WithGraphDist) :
    Measure G.WithGraphDist := by
  classical
  exact if 0 < G.degree z.toVert then weightedNeighborMeasure G w z else Measure.dirac z

/-- **Theorem 6 (Theorem 6 in Jost–Liu 2014, Wasserstein upper bound).**
For adjacent vertices `x, y` in a locally finite connected graph `G` with positive symmetric edge
weights `w`, `W₁(μ_x, μ_y).toReal ≤ weightedGraphWassersteinBound G w x y`. -/
theorem wassersteinEDist_weightedNeighborMeasure_le [DecidableEq V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u v : V} (huv : G.Adj u v) :
    (TauCeti.wassersteinEDist 1
        (weightedNeighborMeasure G w (SimpleGraph.WithGraphDist.ofVert (Γ := G) u))
        (weightedNeighborMeasure G w (SimpleGraph.WithGraphDist.ofVert (Γ := G) v))).toReal ≤
      weightedGraphWassersteinBound G w u v := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have hdu_pos : 0 < weightedDegree G w u := weightedDegree_pos_of_adj G hw huv
  have hdv_pos : 0 < weightedDegree G w v := weightedDegree_pos_of_adj G hw huv.symm
  let x := SimpleGraph.WithGraphDist.ofVert (Γ := G) u
  let y := SimpleGraph.WithGraphDist.ofVert (Γ := G) v
  let C : Finset G.WithGraphDist :=
    (G.neighborFinset u ∩ G.neighborFinset v).image (SimpleGraph.WithGraphDist.ofVert (Γ := G))
  have hC : ∀ z : G.WithGraphDist, z ∈ C ↔ dist x z = 1 ∧ dist y z = 1 := by
    intro z
    simp only [C, Finset.mem_image, Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨w', ⟨huw, hvw⟩, rfl⟩
      exact ⟨by change (G.dist u w' : ℝ) = 1
                rw [SimpleGraph.dist_eq_one_iff_adj.2 huw, Nat.cast_one],
             by change (G.dist v w' : ℝ) = 1
                rw [SimpleGraph.dist_eq_one_iff_adj.2 hvw, Nat.cast_one]⟩
    · rintro ⟨hxz, hyz⟩
      have hxz' : (G.dist u z.toVert : ℝ) = (1 : ℕ) := by simpa using hxz
      have hyz' : (G.dist v z.toVert : ℝ) = (1 : ℕ) := by simpa using hyz
      have huw : G.Adj u z.toVert := SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective hxz')
      have hvw : G.Adj v z.toVert := SimpleGraph.dist_eq_one_iff_adj.1 (Nat.cast_injective hyz')
      exact ⟨z.toVert, ⟨huw, hvw⟩, SimpleGraph.WithGraphDist.ext rfl⟩
  let μ : G.WithGraphDist → Measure G.WithGraphDist := safeWeightedMeasure G w
  have hμ_prob : ∀ z, IsProbabilityMeasure (μ z) := fun z ↦ by
    dsimp only [μ, safeWeightedMeasure]
    split_ifs with hz
    · exact isProbabilityMeasure_weightedNeighborMeasure G hw hz
    · infer_instance
  have hμx : μ x = weightedNeighborMeasure G w x := by
    simp [μ, safeWeightedMeasure, x, hu]
  have hμy : μ y = weightedNeighborMeasure G w y := by
    simp [μ, safeWeightedMeasure, y, hv]
  have hμ_supp : IsUnitBallSupported μ := (isUnitBallSupported_def _).2 fun a b hab ↦ by
    dsimp only [μ, safeWeightedMeasure]
    split_ifs with ha
    · exact (isUnitBallSupported_def _).1
        (isUnitBallSupported_weightedNeighborMeasure G w) a b hab
    · have hne : a ≠ b := fun h ↦ by subst h; simp at hab; linarith
      simp [hne]
  have hμ_fin : IsFinitelySupported μ := (isFinitelySupported_def _).2 fun a ↦ by
    dsimp only [μ, safeWeightedMeasure]
    split_ifs with ha
    · exact (isFinitelySupported_def _).1
        (isFinitelySupported_weightedNeighborMeasure G w) a
    · exact ⟨{a}, by simp⟩
  have hdxy : dist x y = 1 := by
    change (G.dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  have hbound := wassersteinEDist_le_jostLiuGeneralBound
    (isIntegerMetric_withGraphDist G) μ hμ_supp hμ_fin hdxy hC
  rw [hμx, hμy, jostLiuGeneralWassersteinBound_def, hμx, hμy] at hbound
  have hμxy : (weightedNeighborMeasure G w x {y}).toReal = w u v / weightedDegree G w u := by
    simp [weightedNeighborMeasure_singleton, x, y, huv,
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg huv) hdu_pos.le)]
  have hμyx : (weightedNeighborMeasure G w y {x}).toReal = w u v / weightedDegree G w v := by
    simp [weightedNeighborMeasure_singleton, x, y, huv.symm, hw.symm v u,
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg huv) hdv_pos.le)]
  have hsum_max : ∑ z ∈ C, max (weightedNeighborMeasure G w x {z}).toReal
      (weightedNeighborMeasure G w y {z}).toReal =
      ∑ x₁ ∈ G.neighborFinset u ∩ G.neighborFinset v,
        max (w x₁ u / weightedDegree G w u) (w x₁ v / weightedDegree G w v) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h)]
    refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
    obtain ⟨hux₁, hvx₁⟩ := Finset.mem_inter.1 hx₁
    have hadj_ux₁ := (G.mem_neighborFinset u x₁).1 hux₁
    have hadj_vx₁ := (G.mem_neighborFinset v x₁).1 hvx₁
    simp only [weightedNeighborMeasure_singleton, x, y, hadj_ux₁, hadj_vx₁, ↓reduceIte,
      hw.symm u x₁, hw.symm v x₁,
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg hadj_ux₁.symm) hdu_pos.le),
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg hadj_vx₁.symm) hdv_pos.le)]
  have hsum_min : ∑ z ∈ C, min (weightedNeighborMeasure G w x {z}).toReal
      (weightedNeighborMeasure G w y {z}).toReal =
      ∑ x₁ ∈ G.neighborFinset u ∩ G.neighborFinset v,
        min (w x₁ u / weightedDegree G w u) (w x₁ v / weightedDegree G w v) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg SimpleGraph.WithGraphDist.toVert h)]
    refine Finset.sum_congr rfl fun x₁ hx₁ ↦ ?_
    obtain ⟨hux₁, hvx₁⟩ := Finset.mem_inter.1 hx₁
    have hadj_ux₁ := (G.mem_neighborFinset u x₁).1 hux₁
    have hadj_vx₁ := (G.mem_neighborFinset v x₁).1 hvx₁
    simp only [weightedNeighborMeasure_singleton, x, y, hadj_ux₁, hadj_vx₁, ↓reduceIte,
      hw.symm u x₁, hw.symm v x₁,
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg hadj_ux₁.symm) hdu_pos.le),
      ENNReal.toReal_ofReal (div_nonneg (hw.nonneg hadj_vx₁.symm) hdv_pos.le)]
  rw [hμxy, hμyx, hsum_max, hsum_min] at hbound
  rw [weightedGraphWassersteinBound_def]
  exact hbound

/-- **Theorem 6 (Theorem 6 in Jost–Liu 2014, curvature lower bound).**
For adjacent vertices `u, v` in a locally finite connected graph `G` with positive symmetric edge
weights `w`, `weightedGraphCurvatureBound G w u v` lower-bounds the Ollivier–Ricci curvature
of `weightedNeighborMeasure G w`. -/
theorem weightedGraphCurvatureBound_le_ollivierCurvature [DecidableEq V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u v : V} (huv : G.Adj u v) :
    weightedGraphCurvatureBound G w u v ≤
      ollivierCurvature (localKernel (weightedNeighborMeasure G w))
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) u)
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) := by
  have hd : dist (SimpleGraph.WithGraphDist.ofVert (Γ := G) u)
      (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) = 1 := by
    change (G.dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  rw [weightedGraphCurvatureBound_def, ollivierCurvature_localKernel_of_dist_eq_one _ hd]
  linarith [wassersteinEDist_weightedNeighborMeasure_le G hw huv]

/-- **Theorem 7 (`main.tex`, lines 581–587).**
For `α ∈ [0, 1]` and adjacent vertices `u, v` in a locally finite connected graph `G` with
positive symmetric edge weights `w`, the `α`-lazy weighted random walk satisfies
`(1 - α) * weightedGraphCurvatureBound G w u v ≤ κ^α(u, v)`. -/
theorem lazyWeightedGraphCurvatureBound_le_ollivierCurvature [DecidableEq V] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {u v : V} (huv : G.Adj u v) :
    (1 - α) * weightedGraphCurvatureBound G w u v ≤
      ollivierCurvature (localKernel (lazyMeasure α (weightedNeighborMeasure G w)))
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) u)
        (SimpleGraph.WithGraphDist.ofVert (Γ := G) v) := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  let x := SimpleGraph.WithGraphDist.ofVert (Γ := G) u
  let y := SimpleGraph.WithGraphDist.ofVert (Γ := G) v
  change (1 - α) * weightedGraphCurvatureBound G w u v ≤
    ollivierCurvature (localKernel (lazyMeasure α (weightedNeighborMeasure G w))) x y
  let μ : G.WithGraphDist → Measure G.WithGraphDist := safeWeightedMeasure G w
  have hμ_prob : ∀ z, IsProbabilityMeasure (μ z) := fun z ↦ by
    dsimp only [μ, safeWeightedMeasure]
    split_ifs with hz
    · exact isProbabilityMeasure_weightedNeighborMeasure G hw hz
    · infer_instance
  have hμx : μ x = weightedNeighborMeasure G w x := by
    simp [μ, safeWeightedMeasure, x, hu]
  have hμy : μ y = weightedNeighborMeasure G w y := by
    simp [μ, safeWeightedMeasure, y, hv]
  obtain ⟨Sx, hSx⟩ :=
    (isFinitelySupported_def _).1 (isFinitelySupported_weightedNeighborMeasure G w) x
  obtain ⟨Sy, hSy⟩ :=
    (isFinitelySupported_def _).1 (isFinitelySupported_weightedNeighborMeasure G w) y
  have hSx' : μ x (Sx : Set G.WithGraphDist)ᶜ = 0 := hμx ▸ hSx
  have hSy' : μ y (Sy : Set G.WithGraphDist)ᶜ = 0 := hμy ▸ hSy
  have hdxy : dist x y = 1 := by
    change (G.dist u v : ℝ) = 1
    rw [SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one]
  have hlazy_ge := ollivierCurvature_lazyMeasure_ge hα0 hα1 μ hSx' hSy' hdxy
  have hlazy_eq1 : lazyMeasure α μ x = lazyMeasure α (weightedNeighborMeasure G w) x := by
    simp only [lazyMeasure_def, hμx]
  have hlazy_eq2 : lazyMeasure α μ y = lazyMeasure α (weightedNeighborMeasure G w) y := by
    simp only [lazyMeasure_def, hμy]
  rw [ollivierCurvature_localKernel_of_dist_eq_one
      (lazyMeasure α (weightedNeighborMeasure G w)) hdxy]
  rw [ollivierCurvature_localKernel_of_dist_eq_one (lazyMeasure α μ) hdxy,
    ollivierCurvature_localKernel_of_dist_eq_one μ hdxy,
    hlazy_eq1, hlazy_eq2, hμx, hμy] at hlazy_ge
  have hbase := weightedGraphCurvatureBound_le_ollivierCurvature G hw huv
  change weightedGraphCurvatureBound G w u v ≤
    ollivierCurvature (localKernel (weightedNeighborMeasure G w)) x y at hbase
  rw [ollivierCurvature_localKernel_of_dist_eq_one (weightedNeighborMeasure G w) hdxy] at hbase
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα1
  nlinarith

end WeightedGraphs

end Papers.arxiv_2405_13302
