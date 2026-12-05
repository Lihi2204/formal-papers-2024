module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.SizingAndRajan

/-!
# Concrete Intended-Domain Protected Delaunay Mesh Witnesses

This module provides concrete non-degenerate mesh witnesses instantiating the net, conforming
pseudo-manifold, protected Delaunay, standard Delaunay, and sizing-function hypotheses under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.02551».acuteTriPoints`,
  `Papers.«arxiv-2412.02551».linearIndependent_acuteTriPoints`,
  `Papers.«arxiv-2412.02551».acuteBenchmarkTriangle`,
  `Papers.«arxiv-2412.02551».exists_planar_protected_delaunay_benchmark`: planar acute-triangle
  joint intended-domain non-vacuity witness in $\mathbb{R}^2$ with $\delta = 1/5 > 0$.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Joint intended-domain non-vacuity benchmark for Section 3 and Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 6. Planar Acute-Triangle Benchmark Witness -/

/-- Vertices $(0, 0), (2, 0), (1, 2)$ of the planar acute-triangle benchmark. -/
def acuteTriPoints : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![2, 0]
  | 2 => WithLp.toLp 2 ![1, 2]

/-- Edge linear independence of `acuteTriPoints`. -/
theorem linearIndependent_acuteTriPoints :
    LinearIndependent ℝ (fun i : Fin 2 ↦ acuteTriPoints i.succ - acuteTriPoints 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
  simp only [Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl,
    acuteTriPoints, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
  fin_cases i
  · exact show g 0 = 0 by linarith
  · exact show g 1 = 0 by linarith

/-- Concrete acute $2$-simplex in $\mathbb{R}^2$ with vertices $(0, 0)$, $(2, 0)$, and $(1, 2)$. -/
noncomputable def acuteBenchmarkTriangle : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 :=
  Affine.Simplex.ofLinearIndependentSubZero acuteTriPoints linearIndependent_acuteTriPoints

private lemma acuteTri_facet_protected_aux {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    {s i₁ i₂ : Fin 3} (hi₁ : i₁ ≠ s) (hi₂ : i₂ ≠ s) (hi₁₂ : i₁ ≠ i₂)
    {z : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R)
    (hz : z = (1 / 2 : ℝ) • K.points i₁ + (1 / 2 : ℝ) • K.points i₂)
    (hd₁ : dist (K.points i₁) z = R) (hd₂ : dist (K.points i₂) z = R)
    (hds : R + (1 / 5 : ℝ) ≤ dist (K.points s) z) :
    IsProtectedFace (simplexVertexSet K) K.closedInterior (1 / 5 : ℝ)
      (simplexFacetVertexSet K s) := by
  have hz_mem : z ∈ K.closedInterior := by
    rw [hz, ← K.closedSimplex_eq_closedInterior]
    exact K.convex_closedSimplex (K.point_mem_closedSimplex i₁) (K.point_mem_closedSimplex i₂)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, hz_mem, R, hR, fun v hv ↦ ?_, fun q hq hnot ↦ ?_⟩
  · obtain ⟨i, his, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
    have hcases : i = i₁ ∨ i = i₂ := by omega
    rcases hcases with rfl | rfl <;> assumption
  · obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hq
    have his : i = s := by
      by_contra hne; exact hnot (mem_simplexFacetVertexSet_iff.mpr ⟨i, hne, rfl⟩)
    exact his ▸ hds

/-- Joint intended-domain non-vacuity benchmark in $\mathbb{R}^2$ instantiating
`IsEpsEtaNet`, `IsPseudoManifoldMesh`, `IsProtectedDelaunayMesh`, `IsStandardDelaunayMesh`,
`IsSizingFunction`, and `SatisfiesSizingConstraint` with $\delta = 1/5 > 0$. -/
theorem exists_planar_protected_delaunay_benchmark :
    let K := acuteBenchmarkTriangle
    let S := simplexVertexSet K
    let Ω := K.closedInterior
    let T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) := {K}
    let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    IsEpsEtaNet S Ω 3 1 ∧
      IsPseudoManifoldMesh S Ω T ∧
      IsProtectedDelaunayMesh S Ω T (1 / 5 : ℝ) ∧
      IsStandardDelaunayMesh S T ∧
      IsSizingFunction D Ω ∧
      SatisfiesSizingConstraint D K (1 - 1 / (simplexDiam K) ^ 2) := by
  intro K S Ω T D
  have hpts : K.points = acuteTriPoints :=
    Affine.Simplex.ofLinearIndependentSubZero_points acuteTriPoints linearIndependent_acuteTriPoints
  have hdist01 : dist (K.points 0) (K.points 1) = 2 := by
    rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [acuteTriPoints]
  have hdist02 : dist (K.points 0) (K.points 2) = Real.sqrt 5 := by
    rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [acuteTriPoints]; norm_num
  have hdist12 : dist (K.points 1) (K.points 2) = Real.sqrt 5 := by
    rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [acuteTriPoints]; norm_num
  have hsqrt5_ge : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt5_le : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hdiam_le_3 : simplexDiam K ≤ 3 := by
    rw [simplexDiam_def, Affine.Simplex.maxEdgeLength_def,
      Affine.Simplex.vertexMaxEdgeLength_le_iff]
    intro i j; fin_cases i <;> fin_cases j
    · simp
    · exact hdist01.le.trans (by norm_num)
    · exact hdist02.le.trans hsqrt5_le
    · rw [dist_comm]; exact hdist01.le.trans (by norm_num)
    · simp
    · exact hdist12.le.trans hsqrt5_le
    · rw [dist_comm]; exact hdist02.le.trans hsqrt5_le
    · rw [dist_comm]; exact hdist12.le.trans hsqrt5_le
    · simp
  have h01_ge : 1 ≤ dist (K.points 0) (K.points 1) := by linarith
  have h10_ge : 1 ≤ dist (K.points 1) (K.points 0) := by rw [dist_comm]; exact h01_ge
  have h02_ge : 1 ≤ dist (K.points 0) (K.points 2) := by linarith
  have h20_ge : 1 ≤ dist (K.points 2) (K.points 0) := by rw [dist_comm]; exact h02_ge
  have h12_ge : 1 ≤ dist (K.points 1) (K.points 2) := by linarith
  have h21_ge : 1 ≤ dist (K.points 2) (K.points 1) := by rw [dist_comm]; exact h12_ge
  have hNet : IsEpsEtaNet S Ω 3 1 := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hp
      exact K.point_mem_closedInterior i
    · intro x hx; refine ⟨K.points 0, point_mem_simplexVertexSet K 0, ?_⟩
      change x ∈ K.closedInterior at hx
      rw [← K.closedSimplex_eq_closedInterior] at hx
      exact (K.dist_le_maxEdgeLength_of_mem_closedSimplex hx
        (K.point_mem_closedSimplex 0)).trans hdiam_le_3
    · intro p hp q hq hpq
      obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hp
      obtain ⟨j, rfl⟩ := mem_simplexVertexSet_iff.mp hq
      have hij : i ≠ j := fun h ↦ hpq (congrArg K.points h)
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact h01_ge
      · exact h02_ge
      · exact h10_ge
      · exact (hij rfl).elim
      · exact h12_ge
      · exact h20_ge
      · exact h21_ge
      · exact (hij rfl).elim
  have hΩ_conv : Ω = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_simplexVertexSet, ← K.closedSimplex_def, K.closedSimplex_eq_closedInterior]
  have hMesh : IsPseudoManifoldMesh S Ω T := by
    refine ⟨Finset.singleton_nonempty K, hΩ_conv, ?_, by simp [T, Ω], ?_, ?_, ?_, ?_⟩
    · refine Finset.ext fun v ↦ ?_
      change v ∈ (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2)); T.biUnion simplexVertexSet) ↔
        v ∈ S
      rw [@Finset.mem_biUnion _ _ T simplexVertexSet (Classical.decEq _)]; simp [T, S]
    · intro K₁ h₁ K₂ h₂ hne
      exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · intro K₁ h₁ K₂ h₂
      rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂, inter_self]
      have hset : ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
          (simplexVertexSet K ∩ simplexVertexSet K : Finset (EuclideanSpace ℝ (Fin 2)))) :
          Set (EuclideanSpace ℝ (Fin 2))) = (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext v
        change v ∈ (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 2))
          (simplexVertexSet K ∩ simplexVertexSet K : Finset (EuclideanSpace ℝ (Fin 2)))) ↔ v ∈ S
        classical
        simp [S]
      rw [hset, ← hΩ_conv]
    · intro K₁ h₁ s; rw [Finset.mem_singleton.mp h₁]; left
      let dP := Classical.decPred
        (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 ↦
          simplexFacetVertexSet K s ⊆ simplexVertexSet K')
      have hfilt : @Finset.filter _
          (fun K' ↦ simplexFacetVertexSet K s ⊆ simplexVertexSet K') dP T = {K} := by
        refine Finset.ext fun K' ↦ ?_
        rw [@Finset.mem_filter _ _ dP, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ simplexFacetVertexSet_subset K s⟩⟩
      change (@Finset.filter _
          (fun K' ↦ simplexFacetVertexSet K s ⊆ simplexVertexSet K') dP T).card = 1
      rw [hfilt, Finset.card_singleton]
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨K, Finset.mem_singleton_self K⟩, fun v ↦ ?_⟩
      have hv : v = ⟨K, Finset.mem_singleton_self K⟩ := Subtype.ext (Finset.mem_singleton.mp v.2)
      rw [hv]
  let c_circ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (3 / 4 : ℝ)]
  have hc_mem : c_circ ∈ Ω := by
    change c_circ ∈ K.closedInterior
    rw [← K.closedSimplex_eq_closedInterior, K.mem_closedSimplex_iff]
    refine ⟨![(5 / 16 : ℝ), 5 / 16, 3 / 8], fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num, ?_⟩
    ext m; rw [Fin.sum_univ_three]
    fin_cases m <;> simp [hpts, acuteTriPoints, c_circ] <;> norm_num
  have hc_dist : ∀ i : Fin 3, dist (K.points i) c_circ = 5 / 4 := fun i ↦ by
    fin_cases i
    · have hsq : ((acuteTriPoints 0).ofLp 0 - c_circ.ofLp 0) ^ 2 +
          ((acuteTriPoints 0).ofLp 1 - c_circ.ofLp 1) ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        simp [acuteTriPoints, c_circ]; norm_num
      rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.zero_eta, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hsq]
      exact Real.sqrt_sq (by norm_num)
    · have hsq : ((acuteTriPoints 1).ofLp 0 - c_circ.ofLp 0) ^ 2 +
          ((acuteTriPoints 1).ofLp 1 - c_circ.ofLp 1) ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        simp [acuteTriPoints, c_circ]; norm_num
      rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.mk_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hsq]
      exact Real.sqrt_sq (by norm_num)
    · have hsq : ((acuteTriPoints 2).ofLp 0 - c_circ.ofLp 0) ^ 2 +
          ((acuteTriPoints 2).ofLp 1 - c_circ.ofLp 1) ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        simp [acuteTriPoints, c_circ]; norm_num
      rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.reduceFinMk, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hsq]
      exact Real.sqrt_sq (by norm_num)
  have h5_le : Real.sqrt 5 ≤ 23 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h13_ge : (7 / 4 : ℝ) ≤ Real.sqrt (13 / 4 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hhalf_5 : Real.sqrt 5 / Real.sqrt 4 = Real.sqrt 5 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h13_div : Real.sqrt 13 / Real.sqrt 4 = Real.sqrt (13 / 4 : ℝ) := by
    rw [← Real.sqrt_div (by norm_num)]
  have hProtSimplex : IsProtectedDelaunaySimplex S Ω (1 / 5 : ℝ) K := by
    refine ⟨⟨c_circ, hc_mem, 5 / 4, by norm_num,
      fun v hv ↦ let ⟨i, hi⟩ := mem_simplexVertexSet_iff.mp hv; hi ▸ hc_dist i,
      fun q hq hnot ↦ (hnot hq).elim⟩, fun s ↦ ?_⟩
    fin_cases s
    · refine acuteTri_facet_protected_aux (i₁ := (1 : Fin 3)) (i₂ := (2 : Fin 3))
        (by decide) (by decide) (by decide) (R := Real.sqrt 5 / 2) (by positivity)
        (z := WithLp.toLp 2 ![(3 / 2 : ℝ), 1])
        (by
          ext m; fin_cases m
          · simp [hpts, acuteTriPoints]; norm_num
          · simp [hpts, acuteTriPoints]) ?_ ?_ ?_
      · have hsq : ((acuteTriPoints 1).ofLp 0 - 3 / 2) ^ 2 +
            ((acuteTriPoints 1).ofLp 1 - 1) ^ 2 = 5 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq,
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
        exact hhalf_5
      · have hsq : ((acuteTriPoints 2).ofLp 0 - 3 / 2) ^ 2 +
            ((acuteTriPoints 2).ofLp 1 - 1) ^ 2 = 5 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq,
          Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5)]
        exact hhalf_5
      · have hsq : ((acuteTriPoints 0).ofLp 0 - 3 / 2) ^ 2 +
            ((acuteTriPoints 0).ofLp 1 - 1) ^ 2 = 13 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [one_div, Fin.isValue, Nat.reduceAdd, Fin.zero_eta, PiLp.sub_apply,
          Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hsq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 13)]
        rw [h13_div]; linarith [h5_le, h13_ge]
    · refine acuteTri_facet_protected_aux (i₁ := (0 : Fin 3)) (i₂ := (2 : Fin 3))
        (by decide) (by decide) (by decide) (R := Real.sqrt 5 / 2) (by positivity)
        (z := WithLp.toLp 2 ![(1 / 2 : ℝ), 1])
        (by ext m; fin_cases m <;> simp [hpts, acuteTriPoints]) ?_ ?_ ?_
      · have hsq : ((acuteTriPoints 0).ofLp 0 - 1 / 2) ^ 2 +
            ((acuteTriPoints 0).ofLp 1 - 1) ^ 2 = 5 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq]
        rw [Real.sqrt_div (by norm_num)]; exact hhalf_5
      · have hsq : ((acuteTriPoints 2).ofLp 0 - 1 / 2) ^ 2 +
            ((acuteTriPoints 2).ofLp 1 - 1) ^ 2 = 5 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs,
          sq_abs, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq]
        rw [Real.sqrt_div (by norm_num)]; exact hhalf_5
      · have hsq : ((acuteTriPoints 1).ofLp 0 - 1 / 2) ^ 2 +
            ((acuteTriPoints 1).ofLp 1 - 1) ^ 2 = 13 / 4 := by simp [acuteTriPoints]; norm_num
        rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Fin.isValue, Nat.reduceAdd, Fin.mk_one, PiLp.sub_apply,
          Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hsq]
        rw [Real.sqrt_div (by norm_num), h13_div]; linarith [h5_le, h13_ge]
    · refine acuteTri_facet_protected_aux (i₁ := (0 : Fin 3)) (i₂ := (1 : Fin 3))
        (by decide) (by decide) (by decide) (R := 1) zero_le_one
        (z := WithLp.toLp 2 ![1, 0])
        (by ext m; fin_cases m <;> simp [hpts, acuteTriPoints]) ?_ ?_ ?_
      · rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [acuteTriPoints]
      · rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [acuteTriPoints]; norm_num
      · rw [hpts, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [acuteTriPoints]; norm_num
  have hProt : IsProtectedDelaunayMesh S Ω T (1 / 5 : ℝ) :=
    ⟨by norm_num, fun K' hK' ↦ (Finset.mem_singleton.mp hK') ▸ hProtSimplex⟩
  have hStd : IsStandardDelaunayMesh S T := fun K' hK' ↦ by
    rw [Finset.mem_singleton.mp hK']
    refine ⟨c_circ, 5 / 4, by norm_num, hc_dist, fun q hq ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hq
    exact (hc_dist i).ge
  have hSzFn : IsSizingFunction D Ω := ⟨fun _ _ ↦ zero_lt_one, by
    have hconst : invSizingSq D = fun _ ↦ (1 : ℝ) := by ext x; simp [D]
    rw [hconst]; exact contDiffOn_const⟩
  exact ⟨hNet, hMesh, hProt, hStd, hSzFn, by simp [D]⟩

end Papers.arxiv_2412_02551
