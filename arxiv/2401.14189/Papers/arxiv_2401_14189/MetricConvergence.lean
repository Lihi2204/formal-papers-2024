module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2401_14189.Defs

import PaperLib.Analysis.Convex.CompactFrontier

/-!
# Convex Hull Encapsulation, Metric Convergence, and Closest-Point Characterization

Formalization of Section 2, Lemma 4.1, and Lemma 4.2 of Netzer Moriya, *Form Convex Hull to
Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`, `CC11.tex`), including
the repaired zero-residual closest-point characterization (`CC11.tex:265`) and Hausdorff-measure
finiteness for simplices and simplicial surfaces (supporting the unconditional variational theorem
`exists_min_hausdorffArea_admissible_surface` in `ContractionTheorem.lean`).

## Main declarations

- **Section 2 & Lemma 4.1 (Convex hull encapsulation)**:
  - `Papers.arxiv_2401_14189.subset_convexHull_pointCloud`
  - `Papers.arxiv_2401_14189.convex_convexHull_pointCloud`
  - `Papers.arxiv_2401_14189.segment_subset_convexHull_pointCloud`
  - `Papers.arxiv_2401_14189.segment_mem_subset_convexHull_pointCloud`
  - `Papers.arxiv_2401_14189.convexHull_eq_convexCombSet`
  - `Papers.arxiv_2401_14189.convexHull_minimal_enclosing`
  - `Papers.arxiv_2401_14189.interior_disjoint_hullSurface`
  - `Papers.arxiv_2401_14189.extremePoints_subset_hullSurface`
- **Lemma 4.2 (Contraction distance, canonical directed Hausdorff convergence, termination)**:
  - `Papers.arxiv_2401_14189.pointCloudDistSq_nonneg`
  - `Papers.arxiv_2401_14189.pointCloudDistSq_eq_zero_iff_subset_closure`
  - `Papers.arxiv_2401_14189.pointCloudDistSq_eq_zero_iff_subset`
  - `Papers.arxiv_2401_14189.tendsto_pointCloudDistSq_of_antitone`
  - `Papers.arxiv_2401_14189.directedHausdorffDist_finset_eq_zero_iff_subset_closure`
  - `Papers.arxiv_2401_14189.directedHausdorffDist_finset_eq_zero_iff_subset`
  - `Papers.arxiv_2401_14189.tendsto_directedHausdorffDist_iff_tendsto_pointCloudDistSq`
  - `Papers.arxiv_2401_14189.contraction_terminates_of_activeInclusion`
- **Section 2(5) (Repaired closest-point conformance, Hausdorff finiteness & admissibility)**:
  - `Papers.arxiv_2401_14189.subset_iff_forall_exists_closest_zero`
  - `Papers.arxiv_2401_14189.hausdorffMeasure_convexHull_finset_ne_top`
  - `Papers.arxiv_2401_14189.hausdorffMeasure_surfaceOfFacets_ne_top`
  - `Papers.arxiv_2401_14189.IsAdmissiblePointCloudSurface`

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  - Section 2(1) (`CC11.tex:215-217`) &
    `\label{lmm:The convex hull of P, encapsulates all points in P}` (`CC11.tex:327-343`):
    Section 1 below.
  - `\label{lmm:contraction process continues until}` (`CC11.tex:345-405`): Section 2 below.
  - Section 2(5) (`CC11.tex:256-273`): Section 3 below (and `ContractionTheorem.lean`).

## Formalization Notes

Statement discrepancies in `CC11.tex:265, 317, 380, 386, 401` are repaired above (replacing
unconditional strict-decrease convergence to `0` by `contraction_terminates_of_activeInclusion`,
two-sided `Metric.hausdorffDist` by canonical one-sided `Metric.directedHausdorffDist`, and
unconstrained closest points by `subset_iff_forall_exists_closest_zero`); full counterexamples are
proved in `Papers/arxiv_2401_14189/MetricDiscrepancies.lean` and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology

/-! ### 1. Convex hull encapsulation (Section 2 & Lemma 4.1) -/

section Encapsulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every point of the point cloud `P` lies in `convexHull ℝ (P : Set E)`. -/
theorem subset_convexHull_pointCloud (P : Finset E) :
    (P : Set E) ⊆ convexHull ℝ (P : Set E) :=
  subset_convexHull ℝ (P : Set E)

/-- The convex hull of a point cloud `P` is convex. -/
theorem convex_convexHull_pointCloud (P : Finset E) :
    Convex ℝ (convexHull ℝ (P : Set E)) :=
  convex_convexHull ℝ (P : Set E)

/-- For any two points `x, y ∈ convexHull ℝ (P : Set E)`, the closed segment joining them lies
entirely in `convexHull ℝ (P : Set E)`. -/
theorem segment_subset_convexHull_pointCloud {P : Finset E} {x y : E}
    (hx : x ∈ convexHull ℝ (P : Set E)) (hy : y ∈ convexHull ℝ (P : Set E)) :
    segment ℝ x y ⊆ convexHull ℝ (P : Set E) :=
  (convex_convexHull ℝ (P : Set E)).segment_subset hx hy

/-- The closed segment joining any two points `p, q ∈ P` lies in `convexHull ℝ (P : Set E)`. -/
theorem segment_mem_subset_convexHull_pointCloud {P : Finset E} {p q : E}
    (hp : p ∈ P) (hq : q ∈ P) :
    segment ℝ p q ⊆ convexHull ℝ (P : Set E) :=
  segment_subset_convexHull (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)

/-- The convex hull of a finite point cloud coincides with its explicit convex-combination set
`convexCombSet P`. -/
theorem convexHull_eq_convexCombSet (P : Finset E) :
    convexHull ℝ (P : Set E) = convexCombSet P := by
  ext x
  rw [Finset.mem_convexHull', mem_convexCombSet_iff]

/-- The convex hull of `P` is minimal among all convex sets enclosing `P`. -/
theorem convexHull_minimal_enclosing {P : Finset E} {C : Set E}
    (hPC : (P : Set E) ⊆ C) (hC : Convex ℝ C) :
    convexHull ℝ (P : Set E) ⊆ C :=
  convexHull_min hPC hC

end Encapsulation

section HullSurfaceEncapsulation

/-- The interior of the convex hull of `P` is disjoint from `hullSurface P`. -/
theorem interior_disjoint_hullSurface {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (P : Finset E) :
    Disjoint (interior (convexHull ℝ (P : Set E))) (hullSurface P) := by
  rw [Set.disjoint_left]
  intro x hxint hxfr
  rw [mem_hullSurface_iff] at hxfr
  exact hxfr.2 hxint

/-- In a nontrivial real normed space, every extreme point of `convexHull ℝ (P : Set E)` lies on
`hullSurface P`. (Note: `[Nontrivial E]` is needed because in dimension zero `frontier {0} = ∅`.) -/
theorem extremePoints_subset_hullSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (P : Finset E) :
    (convexHull ℝ (P : Set E)).extremePoints ℝ ⊆ hullSurface P := by
  intro x hx
  rw [mem_hullSurface_iff]
  exact Set.extremePoints_subset_frontier (convexHull ℝ (P : Set E)) hx

end HullSurfaceEncapsulation

/-! ### 2. Contraction distance, Hausdorff convergence, and finite termination (Lemma 4.2) -/

section MetricConvergence

variable {E : Type*} [PseudoMetricSpace E]

/-- Sum of squared distances `pointCloudDistSq S P` is always nonnegative. -/
theorem pointCloudDistSq_nonneg (S : Set E) (P : Finset E) :
    0 ≤ pointCloudDistSq S P := by
  rw [pointCloudDistSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For nonempty `S`, `pointCloudDistSq S P = 0` iff every point of `P` lies in `closure S`. -/
theorem pointCloudDistSq_eq_zero_iff_subset_closure {S : Set E} (hS : S.Nonempty) (P : Finset E) :
    pointCloudDistSq S P = 0 ↔ (P : Set E) ⊆ closure S := by
  rw [pointCloudDistSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, ← Metric.mem_closure_iff_infDist_zero hS, Set.subset_def,
    Finset.mem_coe]

/-- For closed nonempty `S`, `pointCloudDistSq S P = 0` iff `(P : Set E) ⊆ S`. -/
theorem pointCloudDistSq_eq_zero_iff_subset {S : Set E} (hSc : IsClosed S) (hS : S.Nonempty)
    (P : Finset E) : pointCloudDistSq S P = 0 ↔ (P : Set E) ⊆ S := by
  rw [pointCloudDistSq_eq_zero_iff_subset_closure hS, hSc.closure_eq]

/-- Any antitone sequence of squared point-cloud distances converges to its infimum (Monotone
Convergence Theorem). -/
theorem tendsto_pointCloudDistSq_of_antitone {S : ℕ → Set E} {P : Finset E}
    (hanti : Antitone (fun k ↦ pointCloudDistSq (S k) P)) :
    Tendsto (fun k ↦ pointCloudDistSq (S k) P) atTop (𝓝 (⨅ k, pointCloudDistSq (S k) P)) :=
  tendsto_atTop_ciInf hanti
    ⟨0, Set.forall_mem_range.mpr fun k ↦ pointCloudDistSq_nonneg (S k) P⟩

/-- For nonempty `S`, the canonical one-sided Hausdorff distance
`Metric.directedHausdorffDist (P : Set E) S` vanishes iff `(P : Set E) ⊆ closure S`. -/
theorem directedHausdorffDist_finset_eq_zero_iff_subset_closure {S : Set E} (hS : S.Nonempty)
    (P : Finset E) :
    Metric.directedHausdorffDist (P : Set E) S = 0 ↔ (P : Set E) ⊆ closure S := by
  rw [← Metric.directedHausdorffDist_closure_right]
  exact Metric.directedHausdorffDist_eq_zero_iff_subset P.finite_toSet.isCompact
    isClosed_closure hS.closure

/-- For closed nonempty `S`, `Metric.directedHausdorffDist (P : Set E) S = 0` iff
`(P : Set E) ⊆ S`. -/
theorem directedHausdorffDist_finset_eq_zero_iff_subset {S : Set E} (hSc : IsClosed S)
    (hS : S.Nonempty) (P : Finset E) :
    Metric.directedHausdorffDist (P : Set E) S = 0 ↔ (P : Set E) ⊆ S :=
  Metric.directedHausdorffDist_eq_zero_iff_subset P.finite_toSet.isCompact hSc hS

private lemma directedHausdorffDist_sq_le_pointCloudDistSq (P : Finset E) (S : Set E) :
    (Metric.directedHausdorffDist (P : Set E) S) ^ 2 ≤ pointCloudDistSq S P := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · simp
  · obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_sup' hP (fun p ↦ Metric.infDist p S)
    rw [directedHausdorffDist_coe_finset_eq_sup' S hP, hp₀_eq, pointCloudDistSq_def]
    exact Finset.single_le_sum (f := fun p ↦ (Metric.infDist p S) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hp₀

private lemma pointCloudDistSq_le_card_mul_directedHausdorffDist_sq (P : Finset E) (S : Set E) :
    pointCloudDistSq S P ≤ (P.card : ℝ) * (Metric.directedHausdorffDist (P : Set E) S) ^ 2 := by
  rw [pointCloudDistSq_def]
  calc ∑ p ∈ P, (Metric.infDist p S) ^ 2
      ≤ ∑ _ ∈ P, (Metric.directedHausdorffDist (P : Set E) S) ^ 2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have h1 : 0 ≤ Metric.infDist p S := Metric.infDist_nonneg
        have h2 : Metric.infDist p S ≤ Metric.directedHausdorffDist (P : Set E) S :=
          Metric.infDist_le_directedHausdorffDist P.finite_toSet.isCompact (Finset.mem_coe.mpr hp)
        nlinarith
    _ = (P.card : ℝ) * (Metric.directedHausdorffDist (P : Set E) S) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The canonical one-sided Hausdorff distance `Metric.directedHausdorffDist (P : Set E) (S k)`
tends to `0` iff `pointCloudDistSq (S k) P` tends to `0`. -/
theorem tendsto_directedHausdorffDist_iff_tendsto_pointCloudDistSq
    {S : ℕ → Set E} (P : Finset E) :
    Tendsto (fun k ↦ Metric.directedHausdorffDist (P : Set E) (S k)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ pointCloudDistSq (S k) P) atTop (𝓝 0) := by
  constructor
  · intro h
    have hupper :
        Tendsto (fun k ↦ (P.card : ℝ) * (Metric.directedHausdorffDist (P : Set E) (S k)) ^ 2)
          atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (h.pow 2) : Tendsto _ _ (𝓝 ((P.card : ℝ) * 0 ^ 2)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ pointCloudDistSq_nonneg (S k) P)
      (fun k ↦ pointCloudDistSq_le_card_mul_directedHausdorffDist_sq P (S k))
  · intro h
    have hsq : Tendsto (fun k ↦ (Metric.directedHausdorffDist (P : Set E) (S k)) ^ 2)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ ↦ sq_nonneg _)
        (fun k ↦ directedHausdorffDist_sq_le_pointCloudDistSq P (S k))
    have hsqrt : Tendsto (fun k ↦ Real.sqrt ((Metric.directedHausdorffDist (P : Set E) (S k)) ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hEq : (fun k ↦ Real.sqrt ((Metric.directedHausdorffDist (P : Set E) (S k)) ^ 2)) =
        (fun k ↦ Metric.directedHausdorffDist (P : Set E) (S k)) :=
      funext fun k ↦ Real.sqrt_sq Metric.directedHausdorffDist_nonneg
    simpa [hEq] using hsqrt

/-- Repaired finite termination for point-cloud surface contraction: whenever an uncaptured step
preserves previously captured cloud points (`P ∩ S k ⊆ S (k + 1)`) and captures at least one new
point `p ∈ P \ S k`, all points of `P` lie on `S m` at some `m ≤ P.card`, where both
`pointCloudDistSq (S m) P` and `Metric.directedHausdorffDist (P : Set E) (S m)` vanish. -/
theorem contraction_terminates_of_activeInclusion
    {P : Finset E} {S : ℕ → Set E}
    (hmono : ∀ k, ¬ ((P : Set E) ⊆ S k) → (P : Set E) ∩ S k ⊆ S (k + 1))
    (hnew : ∀ k, ¬ ((P : Set E) ⊆ S k) → ∃ p ∈ P, p ∉ S k ∧ p ∈ S (k + 1)) :
    ∃ m ≤ P.card, (P : Set E) ⊆ S m ∧ pointCloudDistSq (S m) P = 0 ∧
      Metric.directedHausdorffDist (P : Set E) (S m) = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  have hnot_sub : ∀ k ≤ P.card, ¬ ((P : Set E) ⊆ S k) := fun k hk hsub ↦ by
    have hdist0 : pointCloudDistSq (S k) P = 0 := by
      rw [pointCloudDistSq_def]
      exact Finset.sum_eq_zero fun p hp ↦ by
        rw [Metric.infDist_zero_of_mem (hsub (Finset.mem_coe.mpr hp))]; ring
    have hhd0 : Metric.directedHausdorffDist (P : Set E) (S k) = 0 := by
      rcases P.eq_empty_or_nonempty with rfl | hP
      · simp
      · refine le_antisymm ?_ Metric.directedHausdorffDist_nonneg
        rw [Metric.directedHausdorffDist_le_iff P.finite_toSet.isCompact
          (Finset.coe_nonempty.mpr hP)]
        exact fun p hp ↦ (Metric.infDist_zero_of_mem (hsub hp)).le
    exact hnot k hk hsub hdist0 hhd0
  have hcard : ∀ k ≤ P.card + 1, k ≤ (P.filter (· ∈ S k)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_le : k ≤ P.card := by omega
      have hnsub : ¬ ((P : Set E) ⊆ S k) := hnot_sub k hk_le
      obtain ⟨p, hpP, hp_not, hp_next⟩ := hnew k hnsub
      have hss : P.filter (· ∈ S k) ⊂ P.filter (· ∈ S (k + 1)) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hp_next⟩, fun hmem ↦
            hp_not (Finset.mem_filter.mp hmem).2⟩
        · intro q hq
          obtain ⟨hqP, hqS⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqP, hmono k hnsub ⟨Finset.mem_coe.mpr hqP, hqS⟩⟩
      have hlt : (P.filter (· ∈ S k)).card < (P.filter (· ∈ S (k + 1))).card :=
        Finset.card_lt_card hss
      have hprev := ih (by omega)
      omega
  have hbound : (P.filter (· ∈ S (P.card + 1))).card ≤ P.card := Finset.card_filter_le _ _
  have hge := hcard (P.card + 1) le_rfl
  omega

end MetricConvergence

/-! ### 3. Repaired closest-point conformance and simplex Hausdorff-measure finiteness -/

section VariationalSurface

open scoped ENNReal

/-- Repaired closest-point characterization (`CC11.tex:265`): in a metric space, a surface `S'`
contains every point of `P` if and only if every `p ∈ P` admits a closest point `x ∈ S'` at zero
distance (`dist p x = 0`, which forces `x = p`). -/
theorem subset_iff_forall_exists_closest_zero {E : Type*} [MetricSpace E]
    (P : Finset E) (S' : Set E) :
    (P : Set E) ⊆ S' ↔
      ∀ p ∈ P, ∃ x ∈ S', dist p x = 0 ∧ ∀ y ∈ S', dist p x ≤ dist p y := by
  constructor
  · intro hsub p hp
    exact ⟨p, hsub (Finset.mem_coe.mpr hp), dist_self p, fun y _ ↦ by
      rw [dist_self]
      exact dist_nonneg⟩
  · intro h p hp
    obtain ⟨x, hxS', hdist0, -⟩ := h p (Finset.mem_coe.mp hp)
    rwa [dist_eq_zero.mp hdist0]

/-- In any real normed space, the convex hull of any finite vertex set `V` of cardinality at most
`k + 1` has finite `k`-dimensional Hausdorff measure `μH[(k : ℝ)]`. -/
theorem hausdorffMeasure_convexHull_finset_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) {V : Finset E}
    (hcard : V.card ≤ k + 1) :
    μH[(k : ℝ)] (convexHull ℝ (V : Set E)) ≠ ⊤ := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  · let W : Finset E := V.erase v₀
    have hWcard : W.card ≤ k := by
      have hWeq : W.card = V.card - 1 := Finset.card_erase_of_mem hv₀
      omega
    let e : Fin W.card ≃ W := W.equivFin.symm
    let L : (Fin k → ℝ) →L[ℝ] E :=
      ∑ i : Fin W.card,
        (ContinuousLinearMap.proj (R := ℝ) (Fin.castLE hWcard i)).smulRight ((e i).1 - v₀)
    let φ : (Fin k → ℝ) → E := fun u ↦ v₀ + L u
    have hlip : LipschitzWith ‖L‖₊ φ :=
      ((LipschitzWith.const v₀).add L.lipschitzWith).weaken (by simp)
    let Q : Set (Fin k → ℝ) := Set.Icc 0 1
    have hsub : convexHull ℝ (V : Set E) ⊆ φ '' Q := by
      refine convexHull_min (fun x hx ↦ ?_) ?_
      · by_cases hxv : x = v₀
        · exact ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, by simp [φ, hxv]⟩
        · have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hxv, Finset.mem_coe.mp hx⟩
          let j₀ : Fin W.card := e.symm ⟨x, hxW⟩
          let u : Fin k → ℝ := Pi.single (Fin.castLE hWcard j₀) 1
          refine ⟨u, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
          · by_cases hi : i = Fin.castLE hWcard j₀ <;> simp [u, hi]
          · by_cases hi : i = Fin.castLE hWcard j₀ <;> simp [u, hi]
          · have hLu : L u = x - v₀ := by
              simp only [L, FunLike.coe_sum, Finset.sum_apply,
                ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
              rw [Finset.sum_eq_single j₀]
              · have hej : (e j₀).1 = x := congrArg Subtype.val (e.apply_symm_apply _)
                simp [u, hej]
              · intro i _ hij
                have hne : Fin.castLE hWcard i ≠ Fin.castLE hWcard j₀ := fun hc ↦
                  hij (Fin.castLE_injective hWcard hc)
                simp [u, hne]
              · intro hnot
                exact False.elim (hnot (Finset.mem_univ j₀))
            simp [φ, hLu]
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
        refine ⟨a • u + b • v, (convex_Icc (0 : Fin k → ℝ) 1) hu hv ha hb hab, ?_⟩
        simp only [φ, map_add, map_smul]
        calc v₀ + (a • L u + b • L v)
            = (a + b) • v₀ + (a • L u + b • L v) := by rw [hab, one_smul]
          _ = a • (v₀ + L u) + b • (v₀ + L v) := by module
    have hQ_fin : μH[(k : ℝ)] Q < ⊤ := by
      have hcard_k : ((Fintype.card (Fin k) : ℕ) : ℝ) = (k : ℝ) := by simp
      rw [← hcard_k, MeasureTheory.hausdorffMeasure_pi_real]
      exact isCompact_Icc.measure_lt_top
    have hle :=
      (measure_mono hsub).trans (hlip.hausdorffMeasure_image_le (d := (k : ℝ)) (by positivity) Q)
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hQ_fin)).ne

/-- Every surface `surfaceOfFacets ℱ` assembled from finitely many simplices of at most `k + 1`
vertices has finite `k`-dimensional Hausdorff surface measure `μH[(k : ℝ)]`. -/
theorem hausdorffMeasure_surfaceOfFacets_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) {ℱ : Finset (Set E)}
    (hℱ : ∀ F ∈ ℱ, ∃ V : Finset E, V.card ≤ k + 1 ∧ F = convexHull ℝ (V : Set E)) :
    μH[(k : ℝ)] (surfaceOfFacets ℱ) ≠ ⊤ := by
  rw [surfaceOfFacets_def]
  refine (lt_of_le_of_lt (MeasureTheory.measure_biUnion_finset_le ℱ id) ?_).ne
  rw [ENNReal.sum_lt_top]
  intro F hF
  obtain ⟨V, hVcard, rfl⟩ := hℱ F hF
  exact (hausdorffMeasure_convexHull_finset_ne_top k hVcard).lt_top

/-- A finite facet family `ℱ` is an **admissible point-cloud surface** for `P` (`CC11.tex:264-268`)
if `ℱ` is non-crossing, `surfaceOfFacets ℱ` interpolates `P` (`(P : Set E) ⊆ surfaceOfFacets ℱ`,
equivalent to zero-residual closest points via `subset_iff_forall_exists_closest_zero`) and is
homeomorphic to the unit `(d - 1)`-sphere, and every facet `F ∈ ℱ` is a `(d - 1)`-simplex spanned
by an affinely independent `d`-element subset `V ⊆ P`. -/
def IsAdmissiblePointCloudSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (ℱ : Finset (Set E)) : Prop :=
  IsNonCrossingFacetFamily ℱ ∧
    (P : Set E) ⊆ surfaceOfFacets ℱ ∧
    Nonempty (surfaceOfFacets ℱ ≃ₜ Metric.sphere (0 : E) 1) ∧
    ∀ F ∈ ℱ, ∃ V ⊆ P, V.card = Module.finrank ℝ E ∧
      AffineIndependent ℝ (Subtype.val : V → E) ∧ F = convexHull ℝ (V : Set E)

/-- Definitional unfolding of `IsAdmissiblePointCloudSurface`. -/
theorem isAdmissiblePointCloudSurface_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (ℱ : Finset (Set E)) :
    IsAdmissiblePointCloudSurface P ℱ =
      (IsNonCrossingFacetFamily ℱ ∧
        (P : Set E) ⊆ surfaceOfFacets ℱ ∧
        Nonempty (surfaceOfFacets ℱ ≃ₜ Metric.sphere (0 : E) 1) ∧
        ∀ F ∈ ℱ, ∃ V ⊆ P, V.card = Module.finrank ℝ E ∧
          AffineIndependent ℝ (Subtype.val : V → E) ∧ F = convexHull ℝ (V : Set E)) := by rfl

/-- Characterization of `IsAdmissiblePointCloudSurface`. -/
@[simp, grind =]
theorem isAdmissiblePointCloudSurface_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Finset E} {ℱ : Finset (Set E)} :
    IsAdmissiblePointCloudSurface P ℱ ↔
      IsNonCrossingFacetFamily ℱ ∧
        (P : Set E) ⊆ surfaceOfFacets ℱ ∧
        Nonempty (surfaceOfFacets ℱ ≃ₜ Metric.sphere (0 : E) 1) ∧
        ∀ F ∈ ℱ, ∃ V ⊆ P, V.card = Module.finrank ℝ E ∧
          AffineIndependent ℝ (Subtype.val : V → E) ∧ F = convexHull ℝ (V : Set E) := by rfl

end VariationalSurface

end Papers.arxiv_2401_14189
