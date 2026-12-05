module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.FlagHalfspace
public import PaperLib.Topology.Semicontinuity.LevelSetHausdorff
public import Papers.arxiv_2402_08285.Desiderata
public import Papers.arxiv_2402_08285.Gnomonic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuity Properties of the Angular Halfspace Median

Formalization of Section 4.1 (Theorem 9 and Example 2) and Appendices A.9–A.10 of Stanislav Nagy
and Petra Laketa, *Theoretical properties of angular halfspace depth* (`arXiv:2402.08285v1`). For
Example 3 and Section 4.2 (Theorem 10 and its non-smooth counterexample), see
`Papers/arxiv_2402_08285/MeasureContinuity.lean`.

## Main declarations

1. **Donoho's covering--convex-hull lemma**: `donoho_tfae`.
2. **Properties of the angular halfspace median**:
   `one_div_add_one_le_angularHalfspaceMaxDepth`, `nonempty_angularHalfspaceMedian`,
   `isCompact_angularHalfspaceMedian`, `upperSemicontinuous_angularHalfspaceMaxDepth`,
   `continuousAt_angularHalfspaceMaxDepth_of_isSmooth`,
   `angularHalfspaceMaxDepth_le_half_of_isSmooth`,
   `exists_isSmoothSphereMeasure_angularHalfspaceMaxDepth_gt_half_dimOne`,
   `tendsto_mem_angularHalfspaceMedian_of_isSmooth`,
   `tendsto_hausdorffDist_angularHalfspaceMedian_of_singleton`, and
   `tendsto_of_mem_angularHalfspaceMedian_of_singleton`.
3. **Simplex sharpness and asymmetry example**:
   `simplexVertex`, `regularSimplexSphereMeasure`,
   `angularHalfspaceDepth_regularSimplexSphereMeasure`,
   `angularHalfspaceMaxDepth_regularSimplexSphereMeasure`, and
   `regularSimplexSphereMeasure_map_neg_ne`.

## Source correspondence

* `arxiv.tex`:
  - Section 4.1: Theorem 9
    (`\label{theorem:angular depth median continuity}`, lines 485–496) and Example 2
    (`\label{ex:2}`, lines 500–502).
  - Appendices A.9–A.10: Lemma 14 (`\label{lemma:Donoho}`, lines 754–778), proofs of Theorem 9
    (lines 780–791), and Example 2 (`\label{app:ex2}`, lines 792–808).

## Formalization notes

See `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`) for Theorem 9(ii)
(`maxDepth ≤ 1/2` requires `2 ≤ d`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

open ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Sph (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private lemma compactSpace_unitSphere (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (Sph E) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)

private lemma nonempty_unitSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Sph E) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

private lemma measurableSet_sphereEquator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) :
    MeasurableSet (TauCeti.sphereEquator u) := by
  have heq : TauCeti.sphereEquator u = {x : Sph E | ⟪(x : E), u⟫ = 0} := by
    ext x; exact TauCeti.mem_sphereEquator
  rw [heq]
  exact (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

private lemma sum_dirac_apply {α : Type*} [MeasurableSpace α] {ι : Type*} (s : Finset ι)
    (f : ι → α) (S : Set α) :
    (∑ k ∈ s, Measure.dirac (f k)) S = ∑ k ∈ s, Measure.dirac (f k) S := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-! ### 1. Lemma 14: Donoho's Covering--Convex-Hull Equivalence -/

section DonohoLemma

/-- **Lemma 14**: for an open or finite subset `U` of the unit sphere
`Metric.sphere (0 : E) 1`, the origin lies in the convex hull of `U` iff it lies in the convex
hull of the radial cone of `U`, iff the origin halfspaces indexed by the radial cone cover the
sphere, iff the origin halfspaces indexed by `U` cover the sphere. -/
theorem donoho_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {U : Set (Metric.sphere (0 : E) 1)}
    (hU : IsOpen U ∨ U.Finite) : [ (0 : E) ∈ convexHull ℝ (Subtype.val '' U),
      (0 : E) ∈ convexHull ℝ (Metric.posRadialCone (Subtype.val '' U)),
      ∀ x : Metric.sphere (0 : E) 1,
        ∃ r ∈ Metric.posRadialCone (Subtype.val '' U), (x : E) ∈ Metric.originHalfspace r,
      ∀ x : Metric.sphere (0 : E) 1, ∃ u ∈ U, (x : E) ∈ Metric.originHalfspace (u : E) ].TFAE :=
  Convex.donoho_tfae hU

end DonohoLemma

/-! ### 2. Theorem 9: Properties of the Angular Halfspace Median -/

section MedianContinuity

/-- **Theorem 9(i) (lower bound)**: for any probability measure `P` on the unit sphere in
`ℝ^d` (`d ≥ 1`), the maximum angular halfspace depth is at least `1 / (d + 1)`. -/
theorem one_div_add_one_le_angularHalfspaceMaxDepth {d : ℕ} [NeZero d]
    (P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsProbabilityMeasure P] :
    1 / ((d : ℝ) + 1) ≤ angularHalfspaceMaxDepth P := by
  let E := Euc d; let S := Sph E
  by_contra hlt; push Not at hlt
  let c : ℝ := (angularHalfspaceMaxDepth P + 1 / ((d : ℝ) + 1)) / 2
  have hmax_nonneg : 0 ≤ angularHalfspaceMaxDepth P :=
    le_trans (angularHalfspaceDepth_nonneg P (eLast d))
      (le_angularHalfspaceMaxDepth P (eLast d))
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hmax_lt_c : angularHalfspaceMaxDepth P < c := by dsimp [c]; linarith
  have hc_lt : c < 1 / ((d : ℝ) + 1) := by dsimp [c]; linarith
  let U : Set S := {u : S | P.real (Metric.closedHemisphere (u : E)) < c}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.2 fun u hu ↦
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (upperSemicontinuous_hemisphere_prob (P.toProbabilityMeasure, u) c hu)
  have hU_cov : ∀ x : S, ∃ u ∈ U, (x : E) ∈ Metric.originHalfspace (u : E) := by
    intro x
    have hx_lt : angularHalfspaceDepth P x < c :=
      lt_of_le_of_lt (le_angularHalfspaceMaxDepth P x) hmax_lt_c
    rw [angularHalfspaceDepth_def] at hx_lt
    have : Nonempty {u : S // x ∈ Metric.closedHemisphere (u : E)} :=
      ⟨⟨x, Metric.mem_closedHemisphere.2 real_inner_self_nonneg⟩⟩
    obtain ⟨⟨u, hxu⟩, hu_lt⟩ := exists_lt_of_ciInf_lt hx_lt
    exact ⟨u, hu_lt, Metric.mem_originHalfspace.2 (Metric.mem_closedHemisphere.1 hxu)⟩
  have h0_mem : (0 : E) ∈ convexHull ℝ (Subtype.val '' U) :=
    ((donoho_tfae (Or.inl hU_open)).out 4 1).1 hU_cov
  obtain ⟨t, ht_sub, _, ht_card, ht_hull⟩ :=
    Convex.exists_finset_subset_zero_mem_convexHull U h0_mem
  have ht_cov : ∀ x : S, ∃ u ∈ (t : Set S), (x : E) ∈ Metric.originHalfspace (u : E) :=
    ((donoho_tfae (Or.inr t.finite_toSet)).out 1 4).1 ht_hull
  have hunion : (⋃ u ∈ t, Metric.closedHemisphere (u : E)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨u, hut, hxu⟩ := ht_cov x
    exact ⟨u, hut, Metric.mem_closedHemisphere.2 (Metric.mem_originHalfspace.1 hxu)⟩
  have h1 : (1 : ℝ) = P.real (⋃ u ∈ t, Metric.closedHemisphere (u : E)) := by
    rw [hunion, probReal_univ]
  have hsum_ge : 1 ≤ ∑ u ∈ t, P.real (Metric.closedHemisphere (u : E)) := by
    refine le_trans (le_of_eq h1) ?_
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top P _)
      (measure_biUnion_finset_le t fun u ↦ Metric.closedHemisphere (u : E))
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at hle
  have hsum_le : ∑ u ∈ t, P.real (Metric.closedHemisphere (u : E)) ≤ (t.card : ℝ) * c := by
    calc ∑ u ∈ t, P.real (Metric.closedHemisphere (u : E))
        ≤ ∑ _u ∈ t, c := Finset.sum_le_sum fun u hu ↦ le_of_lt (ht_sub hu)
      _ = (t.card : ℝ) * c := by simp
  have hcard_le : (t.card : ℝ) ≤ (d : ℝ) + 1 := by
    have : t.card ≤ d + 1 := by simpa [E, finrank_euclideanSpace_fin] using ht_card
    exact_mod_cast this
  have hprod_lt : ((d : ℝ) + 1) * c < 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc ((d : ℝ) + 1) * c < ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hc_lt hd_pos
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  nlinarith

/-- **Theorem 9(i) (attainment)**: for every probability measure `P` on a finite-dimensional
unit sphere, the angular halfspace median set `angularHalfspaceMedian P` is nonempty. -/
theorem nonempty_angularHalfspaceMedian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] :
    (angularHalfspaceMedian P).Nonempty := by
  have := nonempty_unitSphere E
  have hcomp : IsCompact (Set.univ : Set (Sph E)) :=
    isCompact_iff_isCompact_univ.1 (isCompact_sphere (0 : E) 1)
  have husc : UpperSemicontinuous (angularHalfspaceDepth P) :=
    satisfiesSphericalUSC_iff.1 angularHalfspaceDepth_satisfiesSphericalUSC P
  obtain ⟨x₀, _, hx₀⟩ :=
    (husc.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty hcomp
  refine ⟨x₀, mem_angularHalfspaceMedian.2 ?_⟩
  rw [angularHalfspaceMaxDepth_def]; exact le_antisymm
    (le_ciSup ⟨1, Set.forall_mem_range.2 fun y ↦ angularHalfspaceDepth_le_one P y⟩ x₀)
    (ciSup_le fun y ↦ hx₀ (Set.mem_univ y))

/-- **Theorem 9(i) (compactness)**: for every probability measure `P` on a finite-dimensional
unit sphere, `angularHalfspaceMedian P` is compact. -/
theorem isCompact_angularHalfspaceMedian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P] :
    IsCompact (angularHalfspaceMedian P) := by
  have := compactSpace_unitSphere E
  have husc : UpperSemicontinuous (angularHalfspaceDepth P) :=
    satisfiesSphericalUSC_iff.1 angularHalfspaceDepth_satisfiesSphericalUSC P
  rw [angularHalfspaceMedian_eq_angularHalfspaceRegion, angularHalfspaceRegion_def]
  exact (husc.isClosed_preimage _).isCompact

/-- **Theorem 9(i) (upper semicontinuity)**: `P ↦ angularHalfspaceMaxDepth P` is upper
semicontinuous on `ProbabilityMeasure (Metric.sphere (0 : E) 1)`. -/
theorem upperSemicontinuous_angularHalfspaceMaxDepth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    UpperSemicontinuous (fun P : ProbabilityMeasure (Metric.sphere (0 : E) 1) ↦
      angularHalfspaceMaxDepth (P : Measure (Metric.sphere (0 : E) 1))) := by
  let S := Sph E; have := compactSpace_unitSphere E; have := nonempty_unitSphere E
  intro P₀ b hb
  let b' : ℝ := (angularHalfspaceMaxDepth (P₀ : Measure S) + b) / 2
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have hcover : ∀ x : S, ∃ (U : Set S) (V : Set (ProbabilityMeasure S)),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ P₀ ∈ V ∧
      ∀ y ∈ U, ∀ Q ∈ V, angularHalfspaceDepth (Q : Measure S) y < b' := by
    intro x
    have hlt : angularHalfspaceDepth (P₀ : Measure S) x < b' := by
      have := le_angularHalfspaceMaxDepth (P₀ : Measure S) x; dsimp [b']; linarith
    have hnhds := upperSemicontinuous_angularHalfspaceDepth_prod (x, P₀) b' hlt
    rw [nhds_prod_eq] at hnhds
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := Filter.eventually_prod_iff.1 hnhds
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.1 hU₀
    obtain ⟨V, hV_sub, hV_open, hP₀V⟩ := mem_nhds_iff.1 hV₀
    exact ⟨U, V, hU_open, hV_open, hxU, hP₀V, fun y hy Q hQ ↦ hsub (hU_sub hy) (hV_sub hQ)⟩
  choose U V hU_open hV_open hxU hP₀V hUV using hcover
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩)
  have hW_nhds : (⋂ x ∈ t, V x) ∈ 𝓝 P₀ :=
    (isOpen_biInter_finset fun x _ ↦ hV_open x).mem_nhds (Set.mem_iInter₂.2 fun x _ ↦ hP₀V x)
  filter_upwards [hW_nhds] with Q hQ
  rw [angularHalfspaceMaxDepth_def]
  refine lt_of_le_of_lt (ciSup_le fun y ↦ ?_) hb'_lt
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact le_of_lt (hUV x y hyU Q (Set.mem_iInter₂.1 hQ x hxt))

/-- **Theorem 9(ii) (continuity of `maxDepth`)**: at every smooth probability measure `P₀`,
`P ↦ angularHalfspaceMaxDepth P` is continuous at `P₀`. -/
theorem continuousAt_angularHalfspaceMaxDepth_of_isSmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1))) :
    ContinuousAt (fun P : ProbabilityMeasure (Metric.sphere (0 : E) 1) ↦
      angularHalfspaceMaxDepth (P : Measure (Metric.sphere (0 : E) 1))) P₀ := by
  have := compactSpace_unitSphere E; have := nonempty_unitSphere E
  simp_rw [angularHalfspaceMaxDepth_def]; exact Topology.continuousAt_iSup_of_continuousAt
    (F := fun (P : ProbabilityMeasure (Sph E)) (x : Sph E) ↦
      angularHalfspaceDepth (P : Measure (Sph E)) x)
    fun x ↦ ContinuousAt.comp (g := fun p : Sph E × ProbabilityMeasure (Sph E) ↦
        angularHalfspaceDepth (p.2 : Measure (Sph E)) p.1)
      (f := Prod.swap) (continuousAt_angularHalfspaceDepth_prod_of_isSmooth hP₀ x)
      continuous_swap.continuousAt

/-- **Theorem 9(ii) (`1 / 2` upper bound for `2 ≤ dim E`)**: for any smooth probability
measure `P` on the unit sphere of a space of dimension at least `2`,
`angularHalfspaceMaxDepth P ≤ 1 / 2`. -/
theorem angularHalfspaceMaxDepth_le_half_of_isSmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : IsSmoothSphereMeasure P) : angularHalfspaceMaxDepth P ≤ 1 / 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  obtain ⟨x, hx⟩ := nonempty_angularHalfspaceMedian P
  let K : Submodule ℝ E := Submodule.span ℝ {(x : E)}
  have hx0 : (x : E) ≠ 0 := by
    intro h0; have := norm_eq_of_mem_sphere x; rw [h0, norm_zero] at this; norm_num at this
  have hK_orth_pos : 0 < Module.finrank ℝ Kᗮ := by
    have h1 : Module.finrank ℝ K ≤ 1 := (finrank_span_singleton hx0).le
    have h2 := Submodule.finrank_add_finrank_orthogonal K; linarith
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hK_orth_pos
  obtain ⟨w, hw_ne⟩ := exists_ne (0 : Kᗮ)
  have hw0 : (w : E) ≠ 0 := Subtype.coe_ne_coe.2 hw_ne
  have hxw : ⟪(x : E), (w : E)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _) w.2
  let u : Sph E := ⟨‖(w : E)‖⁻¹ • (w : E), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]⟩
  have hxu : ⟪(x : E), (u : E)⟫ = 0 := by simp [u, real_inner_smul_right, hxw]
  have hle1 := angularHalfspaceDepth_le_measureReal_closedHemisphere P
    (x := x) (u := u) (Metric.mem_closedHemisphere.2 hxu.ge)
  have hle2 := angularHalfspaceDepth_le_measureReal_closedHemisphere P (x := x) (u := -u)
    (by rw [Metric.mem_closedHemisphere, coe_neg_sphere, inner_neg_right, hxu, neg_zero])
  have hunion : Metric.closedHemisphere (u : E) ∪
      Metric.closedHemisphere ((-u : Sph E) : E) = Set.univ := by
    simpa [coe_neg_sphere] using Metric.closedHemisphere_union_neg (u : E)
  have hinter : Metric.closedHemisphere (u : E) ∩
      Metric.closedHemisphere ((-u : Sph E) : E) = TauCeti.sphereEquator (u : E) := by
    simpa [coe_neg_sphere] using Metric.closedHemisphere_inter_neg_eq_sphereEquator (u : E)
  have hadd_enn := measure_union_add_inter (μ := P) (Metric.closedHemisphere (u : E))
    (Metric.isClosed_closedHemisphere ((-u : Sph E) : E)).measurableSet
  rw [hunion, hinter, measure_univ, hP u, add_zero] at hadd_enn
  have hadd := congrArg ENNReal.toReal hadd_enn
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hadd
  simp only [← measureReal_def] at hadd; rw [← mem_angularHalfspaceMedian.1 hx]; linarith

/-- **Dimension `d = 1` counterexample to `maxDepth ≤ 1 / 2`**: on `S⁰ ⊂ ℝ¹`, the Dirac mass
at `eLast 1` is both a probability measure and smooth (`P(u⊥) = 0` for all `u ∈ S⁰`), yet its
maximum angular halfspace depth is `1 > 1 / 2`. -/
theorem exists_isSmoothSphereMeasure_angularHalfspaceMaxDepth_gt_half_dimOne :
    let P : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := Measure.dirac (eLast 1)
    IsProbabilityMeasure P ∧ IsSmoothSphereMeasure P ∧ angularHalfspaceMaxDepth P = 1 ∧
      (1 / 2 : ℝ) < angularHalfspaceMaxDepth P := by
  intro P; have := nonempty_unitSphere (Euc 1)
  have hprob : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  have hsmooth : IsSmoothSphereMeasure P := by
    rw [isSmoothSphereMeasure_iff]; intro u
    have hu_norm := norm_eq_of_mem_sphere u; rw [EuclideanSpace.norm_eq] at hu_norm
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      sq_abs, Finset.sum_singleton] at hu_norm
    have hu0_ne : (u : Euc 1) 0 ≠ 0 := fun h0 ↦ by rw [h0] at hu_norm; norm_num at hu_norm
    have hnot : eLast 1 ∉ TauCeti.sphereEquator (u : Euc 1) := by
      rw [TauCeti.mem_sphereEquator, inner_eLast_left]; exact hu0_ne
    rw [Measure.dirac_apply' _ (measurableSet_sphereEquator _), Set.indicator_of_notMem hnot]
  have hdepth : angularHalfspaceDepth P (eLast 1) = 1 := by
    refine le_antisymm (angularHalfspaceDepth_le_one P (eLast 1)) ?_
    rw [le_angularHalfspaceDepth_iff]
    intro u hu
    rw [measureReal_def,
      Measure.dirac_apply' _ (Metric.isClosed_closedHemisphere _).measurableSet,
      Set.indicator_of_mem hu, Pi.one_apply, ENNReal.toReal_one]
  have hmax : angularHalfspaceMaxDepth P = 1 := by
    rw [angularHalfspaceMaxDepth_def]
    refine le_antisymm (ciSup_le fun x ↦ angularHalfspaceDepth_le_one P x) ?_
    calc (1 : ℝ) = angularHalfspaceDepth P (eLast 1) := hdepth.symm
      _ ≤ _ := le_ciSup ⟨1, Set.forall_mem_range.2
            fun x ↦ angularHalfspaceDepth_le_one P x⟩ (eLast 1)
  exact ⟨hprob, hsmooth, hmax, by linarith⟩

/-- **Theorem 9(ii) (outer semicontinuity of `angularHalfspaceMedian`)**: if `P₀` is smooth,
`P n → P₀` weakly, `x n ∈ angularHalfspaceMedian (P n)`, and a subsequence `x (φ k)` converges
to `x₀`, then `x₀ ∈ angularHalfspaceMedian P₀`. -/
theorem tendsto_mem_angularHalfspaceMedian_of_isSmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    (hP : Tendsto P atTop (𝓝 P₀)) {x : ℕ → Metric.sphere (0 : E) 1}
    (hx : ∀ n : ℕ, x n ∈ angularHalfspaceMedian (P n : Measure (Metric.sphere (0 : E) 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x₀ : Metric.sphere (0 : E) 1}
    (hx_lim : Tendsto (x ∘ φ) atTop (𝓝 x₀)) :
    x₀ ∈ angularHalfspaceMedian (P₀ : Measure (Metric.sphere (0 : E) 1)) := by
  have hP_sub : Tendsto (P ∘ φ) atTop (𝓝 P₀) := hP.comp hφ.tendsto_atTop
  have h1 := tendsto_angularHalfspaceDepth_of_isSmooth hP₀ hx_lim hP_sub
  have h2 := (continuousAt_angularHalfspaceMaxDepth_of_isSmooth hP₀).tendsto.comp hP_sub
  have heq_fn : (fun k ↦ angularHalfspaceDepth ((P ∘ φ) k : Measure (Sph E)) ((x ∘ φ) k)) =
      fun k ↦ angularHalfspaceMaxDepth ((P ∘ φ) k : Measure (Sph E)) :=
    funext fun k ↦ mem_angularHalfspaceMedian.1 (hx (φ k))
  rw [heq_fn] at h1; exact mem_angularHalfspaceMedian.2 (tendsto_nhds_unique h1 h2)

/-- **Theorem 9(iii) (Hausdorff continuity at unique median)**: if `P₀` is smooth,
`angularHalfspaceMedian P₀ = {x₀}`, and `P n → P₀` weakly, then
`Metric.hausdorffDist (angularHalfspaceMedian (P n)) {x₀} → 0`. -/
theorem tendsto_hausdorffDist_angularHalfspaceMedian_of_singleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    {x₀ : Metric.sphere (0 : E) 1}
    (hmed : angularHalfspaceMedian (P₀ : Measure (Metric.sphere (0 : E) 1)) = {x₀})
    (hP : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (angularHalfspaceMedian
        (P n : Measure (Metric.sphere (0 : E) 1))) {x₀}) atTop (𝓝 0) := by
  have := compactSpace_unitSphere E
  refine Metric.tendsto_hausdorffDist_singleton_of_clusterPoints (Eventually.of_forall fun n ↦
      nonempty_angularHalfspaceMedian (P n : Measure (Sph E))) ?_
  intro φ y y₀ hφ hy hy_lim
  have hy₀ := tendsto_mem_angularHalfspaceMedian_of_isSmooth hP₀ (hP.comp hφ.tendsto_atTop) hy
    strictMono_id hy_lim
  rwa [hmed, Set.mem_singleton_iff] at hy₀

/-- **Theorem 9(iii) (convergence of arbitrary median selectors at unique median)**: under the
hypotheses of `tendsto_hausdorffDist_angularHalfspaceMedian_of_singleton`, any sequence
`x n ∈ angularHalfspaceMedian (P n)` converges to `x₀`. -/
theorem tendsto_of_mem_angularHalfspaceMedian_of_singleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {P : ℕ → ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    {P₀ : ProbabilityMeasure (Metric.sphere (0 : E) 1)}
    (hP₀ : IsSmoothSphereMeasure (P₀ : Measure (Metric.sphere (0 : E) 1)))
    {x₀ : Metric.sphere (0 : E) 1}
    (hmed : angularHalfspaceMedian (P₀ : Measure (Metric.sphere (0 : E) 1)) = {x₀})
    (hP : Tendsto P atTop (𝓝 P₀)) {x : ℕ → Metric.sphere (0 : E) 1}
    (hx : ∀ n : ℕ, x n ∈ angularHalfspaceMedian (P n : Measure (Metric.sphere (0 : E) 1))) :
    Tendsto x atTop (𝓝 x₀) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hcomp : IsCompact (Set.univ : Set (Sph E)) :=
    isCompact_iff_isCompact_univ.1 (isCompact_sphere (0 : E) 1)
  obtain ⟨y₀, _, ψ, hψ, hyψ⟩ := hcomp.tendsto_subseq (fun k ↦ Set.mem_univ (x (ns k)))
  have hy₀ := tendsto_mem_angularHalfspaceMedian_of_isSmooth hP₀
    (hP.comp (hns.comp hψ.tendsto_atTop)) (fun k ↦ hx (ns (ψ k))) strictMono_id hyψ
  rw [hmed, Set.mem_singleton_iff] at hy₀; exact ⟨ψ, hy₀ ▸ hyψ⟩

end MedianContinuity

/-! ### 3. Example 2: Regular Simplex Distribution Attaining `1 / (d + 1)` -/

section SimplexExample

/-- The `d + 1` vertices of a regular simplex on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`:
`Fin.castSucc j` gives the `j`-th canonical basis vector `e_{j+1}` and `Fin.last d` gives
`(-1, ..., -1) / √d`. -/
noncomputable def simplexVertex (d : ℕ) [NeZero d] (k : Fin (d + 1)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  Fin.lastCases ⟨(-(Real.sqrt (d : ℝ))⁻¹) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_neg,
        Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      have hnorm : ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ = Real.sqrt (d : ℝ) := by
        rw [EuclideanSpace.norm_eq]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
      rw [hnorm, inv_mul_cancel₀ hd_pos.ne']⟩
    (fun j ↦ ⟨EuclideanSpace.single j 1, by simp⟩) k

@[simp]
theorem coe_simplexVertex_castSucc (d : ℕ) [NeZero d] (j : Fin d) :
    (simplexVertex d (Fin.castSucc j) : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single j 1 := by
  simp [simplexVertex]

@[simp]
theorem coe_simplexVertex_last (d : ℕ) [NeZero d] :
    (simplexVertex d (Fin.last d) : EuclideanSpace ℝ (Fin d)) =
      (-(Real.sqrt (d : ℝ))⁻¹) • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)) := by
  simp [simplexVertex]

private lemma inner_simplexVertex_last (d : ℕ) [NeZero d] (y : Euc d) :
    ⟪y, (simplexVertex d (Fin.last d) : Euc d)⟫ = -(Real.sqrt (d : ℝ))⁻¹ * ∑ j : Fin d, y j := by
  rw [coe_simplexVertex_last, real_inner_smul_right, PiLp.inner_apply]
  congr 1; simp [RCLike.inner_apply]

private lemma zero_mem_convexHull_range_simplexVertex (d : ℕ) [NeZero d] :
    (0 : Euc d) ∈ convexHull ℝ (Subtype.val '' Set.range (simplexVertex d)) := by
  let W : ℝ := (d : ℝ) + Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd_pos
  have hW_pos : 0 < W := by dsimp [W]; linarith
  let w : Fin (d + 1) → ℝ := Fin.lastCases (Real.sqrt (d : ℝ) / W) (fun _ ↦ 1 / W)
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w k := fun k _ ↦ by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) k
    · dsimp [w]; rw [Fin.lastCases_last]; exact div_nonneg (Real.sqrt_nonneg _) hW_pos.le
    · dsimp [w]; rw [Fin.lastCases_castSucc]; exact div_nonneg zero_le_one hW_pos.le
  have hw_sum : ∑ k : Fin (d + 1), w k = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hW_pos.ne']; rfl
  have hw_center : ∑ k : Fin (d + 1), w k • (simplexVertex d k : Euc d) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, coe_simplexVertex_castSucc,
      coe_simplexVertex_last]
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply i, Finset.sum_eq_single i
        (fun j _ hji ↦ by simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
          Pi.single_eq_of_ne hji.symm, smul_eq_mul, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    have hmul : Real.sqrt (d : ℝ) / W * (Real.sqrt (d : ℝ))⁻¹ = 1 / W := by
      field_simp [hW_pos.ne', hsqrt_pos.ne']
    linarith
  have hcm : Finset.univ.centerMass w
      (fun k : Fin (d + 1) ↦ (simplexVertex d k : EuclideanSpace ℝ (Fin d))) = 0 := by
    rw [Finset.centerMass, hw_sum, inv_one, one_smul, hw_center]
  have hmem : Finset.univ.centerMass w
      (fun k : Fin (d + 1) ↦ (simplexVertex d k : EuclideanSpace ℝ (Fin d))) ∈
      convexHull ℝ (Subtype.val '' Set.range (simplexVertex d)) :=
    Finset.centerMass_mem_convexHull Finset.univ hw_nonneg (by linarith)
      fun k _ ↦ ⟨simplexVertex d k, Set.mem_range_self k, rfl⟩
  rwa [hcm] at hmem

/-- **Example 2**: uniform probability measure on the `d + 1` vertices of a
regular simplex on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
noncomputable def regularSimplexSphereMeasure (d : ℕ) [NeZero d] :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (((d : ℝ≥0∞) + 1)⁻¹) • ∑ k : Fin (d + 1), Measure.dirac (simplexVertex d k)

theorem regularSimplexSphereMeasure_def (d : ℕ) [NeZero d] :
    regularSimplexSphereMeasure d =
      (((d : ℝ≥0∞) + 1)⁻¹) • ∑ k : Fin (d + 1), Measure.dirac (simplexVertex d k) := (rfl)

scoped instance instIsProbabilityMeasureRegularSimplexSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (regularSimplexSphereMeasure d) where
  measure_univ := by
    rw [regularSimplexSphereMeasure_def, smul_apply, smul_eq_mul, sum_dirac_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
      Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)

private lemma regularSimplexSphereMeasure_real_apply (d : ℕ) [NeZero d]
    {S : Set (Sph (Euc d))} (hS : MeasurableSet S)
    [DecidablePred fun k : Fin (d + 1) ↦ simplexVertex d k ∈ S] :
    (regularSimplexSphereMeasure d).real S =
      ((Finset.univ.filter fun k : Fin (d + 1) ↦ simplexVertex d k ∈ S).card : ℝ) /
        ((d : ℝ) + 1) := by
  rw [measureReal_def, regularSimplexSphereMeasure_def, smul_apply, smul_eq_mul, sum_dirac_apply]
  have hsum : (∑ k : Fin (d + 1), Measure.dirac (simplexVertex d k) S) =
      ((Finset.univ.filter fun k : Fin (d + 1) ↦ simplexVertex d k ∈ S).card : ℝ≥0∞) := by
    simp [Measure.dirac_apply' _ hS, Set.indicator, Finset.sum_boole]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.natCast_ne_top d) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one, div_eq_inv_mul]

/-- **Example 2 (constant depth `1 / (d + 1)`)**: `regularSimplexSphereMeasure d` has angular
halfspace depth identically equal to `1 / (d + 1)` across the entire unit sphere. -/
theorem angularHalfspaceDepth_regularSimplexSphereMeasure (d : ℕ) [NeZero d]
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    angularHalfspaceDepth (regularSimplexSphereMeasure d) x = 1 / ((d : ℝ) + 1) := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases hall : ∀ j : Fin d, (x : Euc d) j ≤ 0
    · let u := simplexVertex d (Fin.last d)
      have hxu : x ∈ Metric.closedHemisphere (u : Euc d) := by
        rw [Metric.mem_closedHemisphere, inner_simplexVertex_last]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (inv_nonneg.2 (Real.sqrt_nonneg _)))
          (Finset.sum_nonpos fun j _ ↦ hall j)
      have hfilter : (Finset.univ.filter fun k : Fin (d + 1) ↦
          simplexVertex d k ∈ Metric.closedHemisphere (u : Euc d)) = {Fin.last d} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Metric.mem_closedHemisphere]
        refine Fin.lastCases (by simp [u]) (fun j ↦ ?_) k
        simp only [Fin.castSucc_ne_last, iff_false, not_le]; dsimp [u]
        rw [inner_simplexVertex_last, coe_simplexVertex_castSucc, Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [hij]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp only [PiLp.single_apply, ↓reduceIte, mul_one, Left.neg_neg_iff]
        exact inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d)))
      calc angularHalfspaceDepth (regularSimplexSphereMeasure d) x
          ≤ (regularSimplexSphereMeasure d).real (Metric.closedHemisphere (u : Euc d)) :=
            angularHalfspaceDepth_le_measureReal_closedHemisphere _ hxu
        _ = 1 / ((d : ℝ) + 1) := by
            rw [regularSimplexSphereMeasure_real_apply _
              (Metric.isClosed_closedHemisphere _).measurableSet, hfilter]; simp
    · push Not at hall; obtain ⟨j, hj_pos⟩ := hall
      let M : ℝ := ∑ i : Fin d, |(x : Euc d) i| + 1
      have hM_pos : 0 < M := by
        have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
          abs_nonneg ((x : Euc d) i)
        dsimp [M]; linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (NeZero.pos d)
      let ε : ℝ := min (1 / (2 * (d : ℝ))) ((x : Euc d) j / (2 * M))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε_d : (d : ℝ) * ε ≤ 1 / 2 := by
        have hle := min_le_left (1 / (2 * (d : ℝ))) ((x : Euc d) j / (2 * M))
        calc (d : ℝ) * ε ≤ (d : ℝ) * (1 / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hle hd_pos.le
          _ = 1 / 2 := by field_simp [hd_pos.ne']
      have hε_lt_one : ε < 1 := by
        have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 (NeZero.pos d); nlinarith
      have hε_M : ε * M ≤ (x : Euc d) j / 2 := by
        have hle := min_le_right (1 / (2 * (d : ℝ))) ((x : Euc d) j / (2 * M))
        calc ε * M ≤ ((x : Euc d) j / (2 * M)) * M := mul_le_mul_of_nonneg_right hle hM_pos.le
          _ = (x : Euc d) j / 2 := by field_simp [hM_pos.ne']
      let w : Euc d := EuclideanSpace.single j 1 - ε • WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : Euc d ↦ v j) h0; simp [w] at this; linarith
      let u : Sph (Euc d) := ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]⟩
      have hwnorm_pos : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw_ne)
      have hinner_w : ∀ y : Euc d, ⟪y, w⟫ = y j - ε * ∑ i : Fin d, y i := by
        intro y; dsimp [w]
        rw [inner_sub_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul,
          real_inner_smul_right, PiLp.inner_apply]; congr 1; simp [RCLike.inner_apply]
      have hxu : x ∈ Metric.closedHemisphere (u : Euc d) := by
        rw [Metric.mem_closedHemisphere]; change 0 ≤ ⟪(x : Euc d), ‖w‖⁻¹ • w⟫
        rw [real_inner_smul_right, hinner_w]
        have hsum_le : ∑ i : Fin d, (x : Euc d) i ≤ M := by
          have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
            le_abs_self ((x : Euc d) i)
          dsimp [M]; linarith
        exact mul_nonneg hwnorm_pos.le (by nlinarith)
      have hfilter : (Finset.univ.filter fun k : Fin (d + 1) ↦
          simplexVertex d k ∈ Metric.closedHemisphere (u : Euc d)) = {Fin.castSucc j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Metric.mem_closedHemisphere]
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp only [(Fin.castSucc_ne_last j).symm, iff_false, not_le]
          change ⟪(simplexVertex d (Fin.last d) : Euc d), ‖w‖⁻¹ • w⟫ < 0
          rw [real_inner_smul_right, hinner_w, coe_simplexVertex_last]
          simp only [PiLp.smul_apply, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          refine mul_neg_of_pos_of_neg hwnorm_pos ?_
          have hfac : -(Real.sqrt (d : ℝ))⁻¹ - ε * ((d : ℝ) * -(Real.sqrt (d : ℝ))⁻¹) =
              -(Real.sqrt (d : ℝ))⁻¹ * (1 - (d : ℝ) * ε) := by ring
          rw [hfac]; exact mul_neg_of_neg_of_pos
            (neg_neg_iff_pos.2 (inv_pos.2 (Real.sqrt_pos.2 hd_pos))) (by linarith)
        · rw [Fin.castSucc_inj]
          by_cases hij : i = j
          · subst hij; simp only [iff_true]
            change 0 ≤ ⟪(simplexVertex d (Fin.castSucc i) : Euc d), ‖w‖⁻¹ • w⟫
            rw [real_inner_smul_right, hinner_w, coe_simplexVertex_castSucc, Finset.sum_eq_single i
              (fun r _ hri ↦ by simp [hri]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
            simp only [PiLp.single_apply, ↓reduceIte, mul_one]
            exact mul_nonneg hwnorm_pos.le (by linarith)
          · simp only [hij, iff_false, not_le]
            change ⟪(simplexVertex d (Fin.castSucc i) : Euc d), ‖w‖⁻¹ • w⟫ < 0
            rw [real_inner_smul_right, hinner_w, coe_simplexVertex_castSucc, Finset.sum_eq_single i
              (fun r _ hri ↦ by simp [hri]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
            simp [hij, hwnorm_pos, hε_pos]
      calc angularHalfspaceDepth (regularSimplexSphereMeasure d) x
          ≤ (regularSimplexSphereMeasure d).real (Metric.closedHemisphere (u : Euc d)) :=
            angularHalfspaceDepth_le_measureReal_closedHemisphere _ hxu
        _ = 1 / ((d : ℝ) + 1) := by
            rw [regularSimplexSphereMeasure_real_apply _
              (Metric.isClosed_closedHemisphere _).measurableSet, hfilter]; simp
  · rw [le_angularHalfspaceDepth_iff]; intro u _
    have hcov : ∀ y : Sph (Euc d), ∃ r ∈ Set.range (simplexVertex d),
        (y : Euc d) ∈ Metric.originHalfspace (r : Euc d) :=
      ((donoho_tfae (Or.inr (Set.finite_range (simplexVertex d)))).out 1 4).1
        (zero_mem_convexHull_range_simplexVertex d)
    obtain ⟨_, ⟨k, rfl⟩, hku⟩ := hcov u
    rw [Metric.mem_originHalfspace, real_inner_comm] at hku
    have hk_mem : simplexVertex d k ∈ Metric.closedHemisphere (u : Euc d) :=
      Metric.mem_closedHemisphere.2 hku
    rw [regularSimplexSphereMeasure_real_apply _ (Metric.isClosed_closedHemisphere _).measurableSet]
    have hpos : (1 : ℝ) ≤ ((Finset.univ.filter fun r : Fin (d + 1) ↦
        simplexVertex d r ∈ Metric.closedHemisphere (u : Euc d)).card : ℝ) :=
      Nat.one_le_cast.2 (Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_mem⟩⟩)
    exact div_le_div_of_nonneg_right hpos (by positivity)

/-- **Example 2 (maximum depth equality)**: `angularHalfspaceMaxDepth` of
`regularSimplexSphereMeasure d` attains the lower bound `1 / (d + 1)`. -/
theorem angularHalfspaceMaxDepth_regularSimplexSphereMeasure (d : ℕ) [NeZero d] :
    angularHalfspaceMaxDepth (regularSimplexSphereMeasure d) = 1 / ((d : ℝ) + 1) := by
  have := nonempty_unitSphere (Euc d)
  rw [angularHalfspaceMaxDepth_def]
  simp only [angularHalfspaceDepth_regularSimplexSphereMeasure]; exact ciSup_const

private lemma simplexVertex_castSucc_ne_pm_last {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (j : Fin d) (s : ℝ) (hs : s ^ 2 = 1) :
    (simplexVertex d (Fin.castSucc j) : Euc d) ≠ s • (simplexVertex d (Fin.last d) : Euc d) := by
  intro heq
  let i : Fin d := ⟨(j.val + 1) % d, Nat.mod_lt _ (NeZero.pos d)⟩
  have hij : i ≠ j := fun h ↦ by
    have hmod : (j.val + 1) % d = j.val := congrArg Fin.val h
    by_cases hlt : j.val + 1 < d
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have heq_d : j.val + 1 = d := by have := j.isLt; omega
      rw [heq_d, Nat.mod_self] at hmod; omega
  have hcoord := congrArg (fun v : Euc d ↦ v i) heq
  simp only [coe_simplexVertex_castSucc, coe_simplexVertex_last, PiLp.smul_apply, smul_eq_mul,
    mul_one, PiLp.single_apply, hij, ↓reduceIte] at hcoord
  have hsqrt_ne : (Real.sqrt (d : ℝ))⁻¹ ≠ 0 :=
    (inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d)))).ne'
  rcases mul_eq_zero.1 hcoord.symm with hs0 | hneg0
  · rw [hs0] at hs; norm_num at hs
  · exact hsqrt_ne (neg_eq_zero.1 hneg0)

/-- **Example 2 (failure of origin symmetry)**: for `2 ≤ d`, `regularSimplexSphereMeasure d` is
not origin-symmetric. -/
theorem regularSimplexSphereMeasure_map_neg_ne (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    (regularSimplexSphereMeasure d).map Neg.neg ≠ regularSimplexSphereMeasure d := by
  classical
  intro heq
  let v := simplexVertex d (Fin.last d)
  have hneg_meas : Measurable (Neg.neg : Sph (Euc d) → Sph (Euc d)) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable
  have h1 := congrArg (fun μ : Measure (Sph (Euc d)) ↦ μ.real {-v}) heq
  have hlhs : ((regularSimplexSphereMeasure d).map Neg.neg).real {-v} = 1 / ((d : ℝ) + 1) := by
    rw [measureReal_def, Measure.map_apply hneg_meas (measurableSet_singleton _)]
    have hpre : Neg.neg ⁻¹' ({-v} : Set (Sph (Euc d))) = {v} := by ext x; simp
    rw [hpre, ← measureReal_def,
      regularSimplexSphereMeasure_real_apply d (measurableSet_singleton v)]
    have hcard : (Finset.univ.filter fun k : Fin (d + 1) ↦
        simplexVertex d k ∈ ({v} : Set _)).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨Fin.last d, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
        Finset.mem_singleton]
      refine Fin.lastCases (by simp [v]) (fun j ↦ ?_) k
      simp only [Fin.castSucc_ne_last, iff_false]; intro hkv
      have hcoe : (simplexVertex d (Fin.castSucc j) : Euc d) =
          (1 : ℝ) • (simplexVertex d (Fin.last d) : Euc d) := by
        rw [one_smul]; exact congrArg Subtype.val hkv
      exact simplexVertex_castSucc_ne_pm_last hd j 1 (by norm_num) hcoe
    rw [hcard]; simp
  have hrhs : (regularSimplexSphereMeasure d).real {-v} = 0 := by
    rw [regularSimplexSphereMeasure_real_apply d (measurableSet_singleton _)]
    have hcard : (Finset.univ.filter fun k : Fin (d + 1) ↦
        simplexVertex d k ∈ ({-v} : Set _)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hkv; simp only [Set.mem_singleton_iff] at hkv
      refine Fin.lastCases ?_ (fun j ↦ ?_) k hkv
      · intro hlast
        have hcoord := congrArg (fun z : Sph (Euc d) ↦ (z : Euc d) ⟨0, NeZero.pos d⟩) hlast
        simp only [v, coe_simplexVertex_last, coe_neg_sphere, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul, mul_one] at hcoord
        have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d))
        have : (Real.sqrt (d : ℝ))⁻¹ = 0 := by linarith
        exact (inv_pos.2 hsqrt_pos).ne' this
      · intro hcast
        have hcoe : (simplexVertex d (Fin.castSucc j) : Euc d) =
            (-1 : ℝ) • (simplexVertex d (Fin.last d) : Euc d) := by
          rw [neg_one_smul]; exact congrArg Subtype.val hcast
        exact simplexVertex_castSucc_ne_pm_last hd j (-1) (by norm_num) hcoe
    rw [hcard]; simp
  rw [hlhs, hrhs] at h1
  have hpos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  linarith

end SimplexExample
end Papers.arxiv_2402_08285
