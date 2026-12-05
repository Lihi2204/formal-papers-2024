module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Regular-Tree Percolation Coupling Bounds for Acyclic Balls and Degree-Bounded Graphs

This module establishes the two finite-depth regular-tree percolation comparison bounds used in
the proof of the main giant-component asymptotic theorem of Diskin--Krivelevich
(`arXiv:2408.04599`):

1. **Exact reach-sphere survival formula and lower bound on acyclic `d`-regular balls**:
   - `Papers.arxiv_2408_04599.reachSphereEvent`: event that `v` reaches
     `G.metricSphere v r` in `G.bondOpenGraph ω`.
   - `Papers.arxiv_2408_04599.bondMeasure_reach_sphere_eq_treeSurvivalIter`: when `G`
     is `d`-regular and `G.induce (G.metricBall v r)` is acyclic (`1 ≤ r`), the reach-sphere
     probability equals `treeSurvivalIter d p (r - 1)`.
   - `treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic`: consequent lower bound
     `treeSurvivalProb d p ≤ P[r + 1 ≤ bondClusterCard G ω v]`.
2. **Universal stochastic domination upper bound via Harris--FKG**:
   - `Papers.arxiv_2408_04599.bondMeasure_clusterCard_gt_le_treeSurvivalIter`: for any
     finite graph `G` of maximum degree `≤ d`, `P[(d + 1) ^ h < bondClusterCard G ω v] ≤
     treeSurvivalIter d p h`.
   - `Papers.arxiv_2408_04599.bondMeasure_clusterCard_ge_le_add_eps`: uniform
     threshold `K` depending only on `d, p, ε` such that `P[K ≤ bondClusterCard G ω v] ≤
     treeSurvivalProb d p + ε`.

## Main declarations

- `Papers.arxiv_2408_04599.reachSphereEvent`, `reachSphereEvent_def`,
  `mem_reachSphereEvent`, `isUpperSet_reachSphereEvent`,
  `reachSphereEvent_subset_clusterCard_ge`.
- `Papers.arxiv_2408_04599.bondMeasure_reach_sphere_succ_eq_treeSurvivalIter`,
  `Papers.arxiv_2408_04599.bondMeasure_reach_sphere_eq_treeSurvivalIter`,
  `Papers.arxiv_2408_04599.treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic`.
- `Papers.arxiv_2408_04599.bondMeasure_clusterCard_gt_le_treeSurvivalIter`,
  `Papers.arxiv_2408_04599.bondMeasure_clusterCard_ge_le_add_eps`.

## Source correspondence

- `main.tex` (Proof of Theorem `\label{th: main}`, lines 307--310):
  `bondMeasure_reach_sphere_eq_treeSurvivalIter`,
  `treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic`,
  `bondMeasure_clusterCard_gt_le_treeSurvivalIter`,
  `bondMeasure_clusterCard_ge_le_add_eps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

open Filter MeasureTheory ProbabilityTheory

/-! ### 1. Probability Helpers on Finite Bernoulli Product Spaces -/

section ProbabilityHelpers

private lemma gwExtinctionIter_mem_Icc (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) :
    gwExtinctionIter d p h ∈ Set.Icc (0 : ℝ) 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [gwExtinctionIter_succ]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have ha0 : 0 ≤ 1 - p + p * gwExtinctionIter d p h := by nlinarith [ih.1]
    exact ⟨pow_nonneg ha0 _, pow_le_one₀ ha0 (by nlinarith [ih.2])⟩

private lemma bernoulliHomMeasure_real_inter_eq_mul_of_dependsOn {ι : Type*} [Finite ι]
    (p : unitInterval) {S T : Set ι} (hST : Disjoint S T) {A B : Set (ι → Bool)}
    (hA : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A))
    (hB : ∀ ω ω', (∀ i ∈ T, ω i = ω' i) → (ω ∈ B ↔ ω' ∈ B)) :
    (bernoulliHomMeasure ι p).real (A ∩ B) =
      (bernoulliHomMeasure ι p).real A * (bernoulliHomMeasure ι p).real B := by
  classical
  let A' : Set (S → Bool) := {f | (fun i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else false) ∈ A}
  let B' : Set (T → Bool) := {g | (fun i ↦ if hi : i ∈ T then g ⟨i, hi⟩ else false) ∈ B}
  have hAeq : A = S.domRestrict ⁻¹' A' := by
    ext ω; exact hA ω (fun i ↦ if hi : i ∈ S then ω i else false) fun i hi ↦ by simp [hi]
  have hBeq : B = T.domRestrict ⁻¹' B' := by
    ext ω; exact hB ω (fun i ↦ if hi : i ∈ T then ω i else false) fun i hi ↦ by simp [hi]
  have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ι ↦ p) hST
  have hmul := hind.measure_inter_preimage_eq_mul A' B'
    (Set.Countable.measurableSet (Set.to_countable A'))
    (Set.Countable.measurableSet (Set.to_countable B'))
  rw [← hAeq, ← hBeq] at hmul
  rw [bernoulliHomMeasure_def, measureReal_def, measureReal_def, measureReal_def, hmul,
    ENNReal.toReal_mul]

private lemma bernoulliHomMeasure_real_biUnion_eq_one_sub_prod {ι α : Type*} [Finite ι]
    (p : unitInterval) (s : Finset α) {S : α → Set ι} {F : α → Set (ι → Bool)}
    (hdisj : (s : Set α).PairwiseDisjoint S)
    (hdep : ∀ j ∈ s, ∀ ω ω', (∀ i ∈ S j, ω i = ω' i) → (ω ∈ F j ↔ ω' ∈ F j)) :
    (bernoulliHomMeasure ι p).real (⋃ j ∈ s, F j) =
      1 - ∏ j ∈ s, (1 - (bernoulliHomMeasure ι p).real (F j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_t := hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hdep_t : ∀ j ∈ t, ∀ ω ω', (∀ i ∈ S j, ω i = ω' i) → (ω ∈ F j ↔ ω' ∈ F j) :=
      fun j hj ↦ hdep j (Finset.mem_insert_of_mem hj)
    have hdisj_at : Disjoint (S a) (⋃ j ∈ t, S j) := by
      rw [Set.disjoint_iUnion_right]; intro j; rw [Set.disjoint_iUnion_right]; intro hj
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hat (h ▸ hj))
    let U : Set (ι → Bool) := ⋃ j ∈ t, F j
    have hmFa : MeasurableSet (F a) := Set.Countable.measurableSet (Set.to_countable _)
    have hmU : MeasurableSet U := Set.Countable.measurableSet (Set.to_countable _)
    have hFa_compl_dep : ∀ ω ω', (∀ i ∈ S a, ω i = ω' i) → (ω ∈ (F a)ᶜ ↔ ω' ∈ (F a)ᶜ) :=
      fun ω ω' hω ↦ not_congr (hdep a (Finset.mem_insert_self a t) ω ω' hω)
    have hU_compl_dep : ∀ ω ω', (∀ i ∈ ⋃ j ∈ t, S j, ω i = ω' i) → (ω ∈ Uᶜ ↔ ω' ∈ Uᶜ) := by
      intro ω ω' hω
      simp only [Set.mem_compl_iff, U, Set.mem_iUnion, exists_prop]
      refine not_congr ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (hdep_t j hj ω ω' fun i hi ↦
        hω i (Set.mem_biUnion hj hi)).mp h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (hdep_t j hj ω ω'
        fun i hi ↦ hω i (Set.mem_biUnion hj hi)).mpr h⟩⟩
    have hinter := bernoulliHomMeasure_real_inter_eq_mul_of_dependsOn p hdisj_at
      hFa_compl_dep hU_compl_dep
    rw [← Set.compl_union, probReal_compl_eq_one_sub (hmFa.union hmU),
      probReal_compl_eq_one_sub hmFa, probReal_compl_eq_one_sub hmU] at hinter
    have hprod_eq : ∏ j ∈ t, (1 - (bernoulliHomMeasure ι p).real (F j)) =
        1 - (bernoulliHomMeasure ι p).real U := by linarith [ih hdisj_t hdep_t]
    rw [Finset.set_biUnion_insert, Finset.prod_insert hat]
    change (bernoulliHomMeasure ι p).real (F a ∪ U) =
      1 - (1 - (bernoulliHomMeasure ι p).real (F a)) *
        ∏ j ∈ t, (1 - (bernoulliHomMeasure ι p).real (F j))
    rw [hprod_eq]; linarith

private lemma bernoulliHomMeasure_real_eval_true_inter_eq_mul {ι : Type*} [Finite ι]
    (p : unitInterval) (e : ι) {S : Set ι} (heS : e ∉ S) {E : Set (ι → Bool)}
    (hdep : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)) :
    (bernoulliHomMeasure ι p).real ({ω | ω e = true} ∩ E) =
      (p : ℝ) * (bernoulliHomMeasure ι p).real E := by
  have he_dep : ∀ ω ω', (∀ i ∈ ({e} : Set ι), ω i = ω' i) →
      (ω ∈ {ω : ι → Bool | ω e = true} ↔ ω' ∈ {ω : ι → Bool | ω e = true}) := by
    intro ω ω' hω; simp only [Set.mem_ofPred_eq, hω e rfl]
  rw [bernoulliHomMeasure_real_inter_eq_mul_of_dependsOn p (Set.disjoint_singleton_left.mpr heS)
    he_dep hdep, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]

end ProbabilityHelpers

/-! ### 2. Exact Reach-Sphere Survival on Acyclic `d`-Regular Balls -/

section AcyclicBallCoupling

/-- Event that vertex `v` reaches the metric sphere `G.metricSphere v r` in the open bond
subgraph `G.bondOpenGraph ω`. -/
def reachSphereEvent {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ u ∈ G.metricSphere v r, (G.bondOpenGraph ω).Reachable v u}

/-- Definitional expansion of `reachSphereEvent`. -/
theorem reachSphereEvent_def {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) :
    reachSphereEvent G v r =
      {ω | ∃ u ∈ G.metricSphere v r, (G.bondOpenGraph ω).Reachable v u} := rfl

/-- Membership characterization of `reachSphereEvent`. -/
@[simp, grind =]
theorem mem_reachSphereEvent {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ)
    (ω : G.edgeSet → Bool) :
    ω ∈ reachSphereEvent G v r ↔
      ∃ u ∈ G.metricSphere v r, (G.bondOpenGraph ω).Reachable v u := Iff.rfl

/-- Reaching the metric sphere is an increasing (upper-set) percolation event. -/
theorem isUpperSet_reachSphereEvent {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) :
    IsUpperSet (reachSphereEvent G v r) :=
  fun _ _ hle ⟨u, hu, hreach⟩ ↦ ⟨u, hu, Reachable.mono (G.bondOpenGraph_mono hle) hreach⟩

private lemma discrete_ivt_of_step_le_add_one {g : ℕ → ℕ} :
    ∀ {N : ℕ}, g 0 = 0 → (∀ i < N, g (i + 1) ≤ g i + 1) → ∀ k ≤ g N, ∃ i ≤ N, g i = k
  | 0, hg0, _, _, hk => ⟨0, le_rfl, by omega⟩
  | N + 1, hg0, hstep, k, hk => by
    by_cases hkN : k ≤ g N
    · obtain ⟨i, hi, hik⟩ :=
        discrete_ivt_of_step_le_add_one hg0 (fun i hi ↦ hstep i (by omega)) k hkN
      exact ⟨i, Nat.le_succ_of_le hi, hik⟩
    · have h := hstep N (Nat.lt_succ_self N)
      exact ⟨N + 1, le_rfl, by omega⟩

/-- Reaching `G.metricSphere v r` in `G.bondOpenGraph ω` guarantees at least `r + 1` vertices in
the open bond cluster of `v`. -/
theorem reachSphereEvent_subset_clusterCard_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) (r : ℕ) :
    reachSphereEvent G v r ⊆ {ω | r + 1 ≤ bondClusterCard G ω v} := by
  classical
  intro ω ⟨u, hu, ⟨p⟩⟩
  have hru : G.dist v u = r := by simp [SimpleGraph.dist, G.mem_metricSphere_iff.mp hu]
  have hstep : ∀ i < p.length, G.dist v (p.getVert (i + 1)) ≤ G.dist v (p.getVert i) + 1 := by
    intro i hi
    have hadj := G.bondOpenGraph_le ω (p.adj_getVert_succ hi)
    have hreach : G.Reachable v (p.getVert i) :=
      ((show (G.bondOpenGraph ω).Reachable v (p.getVert i) from ⟨p.take i⟩)).mono
        (G.bondOpenGraph_le ω)
    have hed : G.edist v (p.getVert (i + 1)) ≤ G.edist v (p.getVert i) + 1 :=
      G.edist_triangle.trans (by rw [edist_eq_one_iff_adj.mpr hadj])
    rw [← hreach.coe_dist_eq_edist, ← (hreach.trans hadj.reachable).coe_dist_eq_edist] at hed
    exact_mod_cast hed
  have hsub : Finset.range (r + 1) ⊆ (bondClusterFinset G ω v).image (G.dist v) := by
    intro k hk
    have hk_le : k ≤ G.dist v (p.getVert p.length) := by
      simpa [hru] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    obtain ⟨i, _, hik⟩ := discrete_ivt_of_step_le_add_one (g := fun i ↦ G.dist v (p.getVert i))
      (by simp) hstep k hk_le
    exact Finset.mem_image.mpr ⟨p.getVert i, (mem_bondClusterFinset G ω v _).mpr ⟨p.take i⟩, hik⟩
  calc r + 1 = (Finset.range (r + 1)).card := (Finset.card_range (r + 1)).symm
    _ ≤ ((bondClusterFinset G ω v).image (G.dist v)).card := Finset.card_le_card hsub
    _ ≤ (bondClusterFinset G ω v).card := Finset.card_image_le
    _ = bondClusterCard G ω v := (bondClusterCard_def G ω v).symm

section TreeSurvivalExact

private def treeSubtreeEdges {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (root u : W) :
    Set T.edgeSet :=
  {e | ∃ x y, x ∈ hT.sector root u ∧ hT.IsChild root x y ∧ e.1 = s(x, y)}

private lemma notMem_treeSubtreeEdges_of_endpoint {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {root u w : W} (hw : hT.IsChild root u w) {e : T.edgeSet} (hu : u ∈ e.1) :
    e ∉ treeSubtreeEdges hT root w := by
  rintro ⟨x, y, hx, hy, he⟩
  rw [he] at hu
  rcases Sym2.mem_iff.mp hu with rfl | rfl
  · exact hT.notMem_sector_of_isChild hw hx
  · exact hT.notMem_sector_of_isChild hw (hT.isAncestor_trans hx hy.isAncestor)

private lemma disjoint_branchEdges {W : Type*} {T : SimpleGraph W} [T.LocallyFinite]
    (hT : T.IsTree) (root u : W) :
    ((hT.childrenFinset root u : Set W)).PairwiseDisjoint fun w ↦
      {e : T.edgeSet | ∃ hw : hT.IsChild root u w,
        e = ⟨s(u, w), T.mem_edgeSet.mpr hw.adj⟩ ∨ e ∈ treeSubtreeEdges hT root w} := by
  intro w₁ hw₁ w₂ hw₂ hne
  rw [Finset.mem_coe, hT.mem_childrenFinset_iff] at hw₁ hw₂
  change Disjoint _ _; rw [Set.disjoint_left]
  rintro e ⟨hw1, h1 | h1⟩ ⟨hw2, h2 | h2⟩
  · have heq : s(u, w₁) = s(u, w₂) := congrArg Subtype.val (h1.symm.trans h2)
    rcases Sym2.eq_iff.mp heq with ⟨_, hww⟩ | ⟨huw, _⟩
    · exact hne hww
    · exact hw2.ne huw
  · exact notMem_treeSubtreeEdges_of_endpoint hT hw₂ (h1 ▸ Sym2.mem_mk_left u w₁) h2
  · exact notMem_treeSubtreeEdges_of_endpoint hT hw₁ (h2 ▸ Sym2.mem_mk_left u w₂) h1
  · obtain ⟨x₁, y₁, hx₁, hy₁, he₁⟩ := h1
    obtain ⟨x₂, y₂, hx₂, hy₂, he₂⟩ := h2
    have hdy₁ := (hT.isChild_iff_adj_and_dist_eq.mp hy₁).2
    have hdy₂ := (hT.isChild_iff_adj_and_dist_eq.mp hy₂).2
    have hx_eq : x₁ = x₂ := by
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨hx, _⟩ | ⟨h12, h21⟩
      · exact hx
      · exfalso; rw [h12, h21] at hdy₁; omega
    subst hx_eq
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hw₁ hw₂ hne) hx₁ hx₂

private def treeReachesDepth {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (root : W) (ω : T.edgeSet → Bool) (u : W) : ℕ → Prop
  | 0 => True
  | h + 1 => ∃ (w : W) (hw : hT.IsChild root u w),
      ω ⟨s(u, w), T.mem_edgeSet.mpr hw.adj⟩ = true ∧ treeReachesDepth hT root ω w h

private lemma treeReachesDepth_dependsOn {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (root : W) :
    ∀ (h : ℕ) (u : W) (ω ω' : T.edgeSet → Bool),
      (∀ e ∈ treeSubtreeEdges hT root u, ω e = ω' e) →
      (treeReachesDepth hT root ω u h ↔ treeReachesDepth hT root ω' u h)
  | 0, _, _, _, _ => Iff.rfl
  | h + 1, u, ω, ω', hω => by
    simp only [treeReachesDepth]
    refine exists₂_congr fun w hw ↦ ?_
    have he_mem : (⟨s(u, w), T.mem_edgeSet.mpr hw.adj⟩ : T.edgeSet) ∈ treeSubtreeEdges hT root u :=
      ⟨u, w, hT.self_mem_sector root u, hw, rfl⟩
    have hsub : treeSubtreeEdges hT root w ⊆ treeSubtreeEdges hT root u :=
      fun _ ⟨x, y, hx, hy, he⟩ ↦ ⟨x, y, hT.isAncestor_trans hw.isAncestor hx, hy, he⟩
    rw [hω _ he_mem, treeReachesDepth_dependsOn hT root h w ω ω' fun e he ↦ hω e (hsub he)]

private lemma uniquePath_eq_cons_of_isChild {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {root u w x : W} (hw : hT.IsChild root u w) (hwx : x ∈ hT.sector root w) :
    hT.uniquePath u x = Walk.cons hw.adj (hT.uniquePath w x) := by
  have hu_not : u ∉ (hT.uniquePath w x).support := by
    intro hu_mem
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwx
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem
    have h3 := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans hw.isAncestor hwx)
    have hdw := (hT.isChild_iff_adj_and_dist_eq.mp hw).2
    omega
  exact (hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath w x).cons hu_not)).symm

private lemma treeReachesDepth_iff_exists_path {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (root : W) :
    ∀ (h : ℕ) (u : W) (ω : T.edgeSet → Bool),
      treeReachesDepth hT root ω u h ↔
        ∃ x ∈ hT.sector root u, T.dist u x = h ∧
          ∀ e ∈ (hT.uniquePath u x).edges, ∃ he : e ∈ T.edgeSet, ω ⟨e, he⟩ = true
  | 0, u, _ =>
    ⟨fun _ ↦ ⟨u, hT.self_mem_sector root u, T.dist_self, fun _ he ↦ by simp at he⟩, fun _ ↦ trivial⟩
  | h + 1, u, ω => by
    constructor
    · rintro ⟨w, hw, hωuw, hrec⟩
      obtain ⟨x, hwx, hdist_wx, hopen_wx⟩ :=
        (treeReachesDepth_iff_exists_path hT root h w ω).mp hrec
      have hux_path := uniquePath_eq_cons_of_isChild hT hw hwx
      refine ⟨x, hT.isAncestor_trans hw.isAncestor hwx, ?_, fun e he ↦ ?_⟩
      · rw [← hT.uniquePath_length_eq_dist u x, hux_path, Walk.length_cons,
          hT.uniquePath_length_eq_dist w x, hdist_wx]
      · rw [hux_path, Walk.edges_cons, List.mem_cons] at he
        exact he.elim (fun h ↦ h ▸ ⟨T.mem_edgeSet.mpr hw.adj, hωuw⟩) (hopen_wx e)
    · rintro ⟨x, hux_sec, hdist_ux, hopen_ux⟩
      have hxu : x ≠ u := fun h ↦ by rw [h, T.dist_self] at hdist_ux; omega
      obtain ⟨w, ⟨huw, hwx⟩, _⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := root)).mp ⟨hux_sec, hxu⟩
      have hux_path := uniquePath_eq_cons_of_isChild hT huw hwx
      have hdist_wx : T.dist w x = h := by
        have hlen := congrArg Walk.length hux_path
        rw [hT.uniquePath_length_eq_dist, Walk.length_cons, hT.uniquePath_length_eq_dist,
          hdist_ux] at hlen
        omega
      refine ⟨w, huw, (hopen_ux s(u, w) (by rw [hux_path, Walk.edges_cons]; simp)).2,
        (treeReachesDepth_iff_exists_path hT root h w ω).mpr ⟨x, hwx, hdist_wx, fun e he ↦
          hopen_ux e (by rw [hux_path, Walk.edges_cons]; exact List.mem_cons_of_mem _ he)⟩⟩

private lemma bondMeasure_treeReachesDepth_step {W : Type*} [Finite W] {T : SimpleGraph W}
    [T.LocallyFinite] (hT : T.IsTree) (root u : W) (d h m : ℕ) (p : unitInterval)
    (hm : (hT.childrenFinset root u).card = m)
    (hih : ∀ w ∈ hT.childrenFinset root u,
      (T.bondMeasure p).real {ω | treeReachesDepth hT root ω w h} =
        1 - gwExtinctionIter d (p : ℝ) h) :
    (T.bondMeasure p).real {ω | treeReachesDepth hT root ω u (h + 1)} =
      1 - (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) ^ m := by
  classical
  let F : W → Set (T.edgeSet → Bool) := fun w ↦
    {ω | ∃ hw : hT.IsChild root u w,
      ω ⟨s(u, w), T.mem_edgeSet.mpr hw.adj⟩ = true ∧ treeReachesDepth hT root ω w h}
  let S : W → Set T.edgeSet := fun w ↦
    {e | ∃ hw : hT.IsChild root u w,
      e = ⟨s(u, w), T.mem_edgeSet.mpr hw.adj⟩ ∨ e ∈ treeSubtreeEdges hT root w}
  have hevent : {ω : T.edgeSet → Bool | treeReachesDepth hT root ω u (h + 1)} =
      ⋃ w ∈ hT.childrenFinset root u, F w := by
    ext ω
    simp only [Set.mem_ofPred_eq, treeReachesDepth, Set.mem_iUnion, exists_prop, F,
      hT.mem_childrenFinset_iff]
    exact ⟨fun ⟨w, hw, h1, h2⟩ ↦ ⟨w, hw, hw, h1, h2⟩, fun ⟨w, _, hw, h1, h2⟩ ↦ ⟨w, hw, h1, h2⟩⟩
  have hdep : ∀ w ∈ hT.childrenFinset root u, ∀ ω ω', (∀ e ∈ S w, ω e = ω' e) →
      (ω ∈ F w ↔ ω' ∈ F w) := fun w _ ω ω' hω ↦ exists_congr fun hw ↦ by
    rw [hω _ ⟨hw, Or.inl rfl⟩,
      treeReachesDepth_dependsOn hT root h w ω ω' fun e he ↦ hω e ⟨hw, Or.inr he⟩]
  rw [hevent, T.bondMeasure_def,
    bernoulliHomMeasure_real_biUnion_eq_one_sub_prod p (hT.childrenFinset root u)
      (disjoint_branchEdges hT root u) hdep]
  have hterm : ∀ w ∈ hT.childrenFinset root u,
      1 - (bernoulliHomMeasure T.edgeSet p).real (F w) =
        1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h := by
    intro w hw
    have hw_ch : hT.IsChild root u w := (hT.mem_childrenFinset_iff).mp hw
    have hF_eq : F w = {ω | ω ⟨s(u, w), T.mem_edgeSet.mpr hw_ch.adj⟩ = true} ∩
        {ω | treeReachesDepth hT root ω w h} := by ext ω; simp [F, hw_ch]
    have hnot := notMem_treeSubtreeEdges_of_endpoint hT hw_ch
      (e := ⟨s(u, w), T.mem_edgeSet.mpr hw_ch.adj⟩) (Sym2.mem_mk_left u w)
    rw [hF_eq, bernoulliHomMeasure_real_eval_true_inter_eq_mul p _ hnot
      (treeReachesDepth_dependsOn hT root h w), ← T.bondMeasure_def, hih w hw]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, hm]

private lemma bondMeasure_treeReachesDepth_internal {W : Type*} [Finite W] {T : SimpleGraph W}
    [T.LocallyFinite] (hT : T.IsTree) (root : W) (d r : ℕ) (p : unitInterval)
    (hdeg : ∀ x : W, T.dist root x < r → T.dist root x ≠ 0 →
      (hT.childrenFinset root x).card = d - 1) :
    ∀ (h : ℕ) (u : W), T.dist root u ≠ 0 → T.dist root u + h ≤ r →
      (T.bondMeasure p).real {ω | treeReachesDepth hT root ω u h} =
        1 - gwExtinctionIter d (p : ℝ) h
  | 0, _, _, _ => by simp [treeReachesDepth]
  | h + 1, u, hu0, hur => by
    rw [bondMeasure_treeReachesDepth_step hT root u d h (d - 1) p (hdeg u (by omega) hu0)
      (fun w hw ↦ by
        have hdw := (hT.isChild_iff_adj_and_dist_eq.mp ((hT.mem_childrenFinset_iff).mp hw)).2
        exact bondMeasure_treeReachesDepth_internal hT root d r p hdeg h w
          (by omega) (by omega)),
      gwExtinctionIter_succ]

end TreeSurvivalExact

section AcyclicBallStructure

private lemma walk_support_subset_metricBall_of_length_le {V : Type*} {G : SimpleGraph V}
    {v u : V} {R : ℕ} (p : G.Walk v u) (hp : p.length ≤ R) :
    ∀ x ∈ p.support, x ∈ G.metricBall v R := by
  classical
  intro x hx; rw [G.mem_metricBall_iff]
  exact (p.takeUntil x hx).edist_le.trans
    (Nat.cast_le.mpr ((p.length_takeUntil_le_length hx).trans hp))

private lemma metricBall_induce_isTree {V : Type*} {G : SimpleGraph V} (v : V) (R : ℕ)
    (hacyc : (G.induce (G.metricBall v R)).IsAcyclic) :
    (G.induce (G.metricBall v R)).IsTree := by
  let root : G.metricBall v R := ⟨v, G.self_mem_metricBall v R⟩
  have hne : Nonempty (G.metricBall v R) := ⟨root⟩
  have hreach : ∀ x : G.metricBall v R, (G.induce (G.metricBall v R)).Reachable root x := by
    intro x
    obtain ⟨p, hp⟩ := G.mem_metricBall_iff_exists_walk.mp x.2
    exact ⟨(p.induce (G.metricBall v R)
      (walk_support_subset_metricBall_of_length_le p hp)).copy rfl (Subtype.ext rfl)⟩
  exact ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩, hacyc⟩

private lemma metricBall_induce_dist_eq {V : Type*} {G : SimpleGraph V} (v : V) (R : ℕ)
    (x : G.metricBall v R) :
    (G.induce (G.metricBall v R)).dist ⟨v, G.self_mem_metricBall v R⟩ x = G.dist v x.1 := by
  have hreach_G : G.Reachable v x.1 :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) x.2)
  obtain ⟨p, _, hp_len⟩ := hreach_G.exists_path_of_dist
  have hle_R : p.length ≤ R :=
    Nat.cast_le.mp (by rw [hp_len, hreach_G.coe_dist_eq_edist]; exact x.2)
  let q0 : (G.induce (G.metricBall v R)).Walk ⟨v, G.self_mem_metricBall v R⟩ x :=
    (p.induce (G.metricBall v R)
      (walk_support_subset_metricBall_of_length_le p hle_R)).copy rfl (Subtype.ext rfl)
  have hq0_len : q0.length = p.length := by
    dsimp only [q0]
    rw [Walk.length_copy, ← Walk.length_map (Embedding.induce (G.metricBall v R)).toHom,
      Walk.map_induce]
    rfl
  have hle1 : (G.induce (G.metricBall v R)).dist ⟨v, G.self_mem_metricBall v R⟩ x ≤ G.dist v x.1 :=
    (SimpleGraph.dist_le q0).trans_eq (hq0_len.trans hp_len)
  have hT_reach : (G.induce (G.metricBall v R)).Reachable ⟨v, G.self_mem_metricBall v R⟩ x := ⟨q0⟩
  have hle2 :
      G.dist v x.1 ≤ (G.induce (G.metricBall v R)).dist ⟨v, G.self_mem_metricBall v R⟩ x := by
    obtain ⟨q, hq_len⟩ := hT_reach.exists_walk_length_eq_dist
    exact (G.dist_le (q.map (Embedding.induce (G.metricBall v R)).toHom)).trans_eq
      ((Walk.length_map _ q).trans hq_len)
  exact le_antisymm hle1 hle2

private lemma metricBall_induce_degree_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {v : V} {R : ℕ} [(G.induce (G.metricBall v R)).LocallyFinite]
    (x : G.metricBall v R) (hx : G.dist v x.1 < R) :
    (G.induce (G.metricBall v R)).degree x = G.degree x.1 := by
  classical
  have hreach_x : G.Reachable v x.1 :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) x.2)
  have hx_ball : x.1 ∈ G.metricBall v (R - 1) := by
    rw [G.mem_metricBall_iff, ← hreach_x.coe_dist_eq_edist]
    exact Nat.cast_le.mpr (by omega)
  have himg : ((G.induce (G.metricBall v R)).neighborFinset x).image Subtype.val =
      G.neighborFinset x.1 := by
    ext z
    simp only [Finset.mem_image, mem_neighborFinset]
    refine ⟨fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy, fun hz ↦ ?_⟩
    have hzB := G.adj_mem_metricBall_succ hx_ball hz
    rw [show R - 1 + 1 = R by omega] at hzB
    exact ⟨⟨z, hzB⟩, hz, rfl⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, ← himg,
    Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_childrenFinset_root {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) (r : ℕ)
    [(G.induce (G.metricBall v (r + 1))).LocallyFinite]
    (hT : (G.induce (G.metricBall v (r + 1))).IsTree) :
    (hT.childrenFinset ⟨v, G.self_mem_metricBall v (r + 1)⟩
      ⟨v, G.self_mem_metricBall v (r + 1)⟩).card = d := by
  let root : G.metricBall v (r + 1) := ⟨v, G.self_mem_metricBall v (r + 1)⟩
  have hch_eq : hT.childrenFinset root root =
      (G.induce (G.metricBall v (r + 1))).neighborFinset root := by
    ext y
    simp only [hT.mem_childrenFinset_iff, hT.isChild_def, mem_neighborFinset,
      hT.isAncestor_root, and_true]
  rw [hch_eq, card_neighborFinset_eq_degree,
    metricBall_induce_degree_eq root (by simp [root]), hd v]

private lemma card_childrenFinset_internal {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) (r : ℕ)
    [(G.induce (G.metricBall v (r + 1))).LocallyFinite]
    (hT : (G.induce (G.metricBall v (r + 1))).IsTree) (x : G.metricBall v (r + 1))
    (hx_lt : (G.induce (G.metricBall v (r + 1))).dist ⟨v, G.self_mem_metricBall v (r + 1)⟩ x <
      r + 1)
    (hx_ne : (G.induce (G.metricBall v (r + 1))).dist ⟨v, G.self_mem_metricBall v (r + 1)⟩ x ≠ 0) :
    (hT.childrenFinset ⟨v, G.self_mem_metricBall v (r + 1)⟩ x).card = d - 1 := by
  classical
  let root : G.metricBall v (r + 1) := ⟨v, G.self_mem_metricBall v (r + 1)⟩
  have hx_ne_root : x ≠ root := fun h ↦ hx_ne (by rw [h, SimpleGraph.dist_self])
  let par : G.metricBall v (r + 1) := hT.treeParent root x
  have hpar_mem : par ∈ (G.induce (G.metricBall v (r + 1))).neighborFinset x :=
    ((G.induce (G.metricBall v (r + 1))).mem_neighborFinset x par).mpr
      (hT.adj_treeParent hx_ne_root).symm
  have hch_eq : hT.childrenFinset root x =
      ((G.induce (G.metricBall v (r + 1))).neighborFinset x).erase par := by
    ext y
    simp only [hT.mem_childrenFinset_iff, Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun hxy ↦ ⟨fun hypar ↦ ?_, hxy.adj⟩, fun ⟨hy_ne, hadj⟩ ↦ ?_⟩
    · rw [hypar] at hxy
      exact hxy.ne (hT.isAncestor_antisymm hxy.isAncestor
        (hT.isChild_treeParent hx_ne_root).isAncestor)
    · rcases hT.adj_iff_isChild_or_isChild.mp hadj with hxy | hyx
      · exact hxy
      · exact absurd ((hT.treeParent_eq_iff hx_ne_root).mpr hyx).symm hy_ne
  rw [hch_eq, Finset.card_erase_of_mem hpar_mem, card_neighborFinset_eq_degree,
    metricBall_induce_degree_eq x (by rwa [← metricBall_induce_dist_eq v (r + 1) x]), hd x.1]

private lemma walk_restrict_to_metricBall_sphere {V : Type*} {G : SimpleGraph V}
    (v : V) (R : ℕ) (ω : G.edgeSet → Bool) :
    ∀ {a b : V}, (G.bondOpenGraph ω).Walk a b → ∀ (ha : a ∈ G.metricBall v R),
      (R : ℕ∞) ≤ G.edist v b →
      ∃ x : G.metricBall v R, G.edist v x.1 = R ∧
        Nonempty (((G.bondOpenGraph ω).induce (G.metricBall v R)).Walk ⟨a, ha⟩ x)
  | a, _, .nil, ha, hb => ⟨⟨a, ha⟩, le_antisymm ha hb, ⟨.nil⟩⟩
  | a, _, @Walk.cons _ _ _ w _ hadj tail, ha, hb => by
    by_cases haR : (R : ℕ∞) ≤ G.edist v a
    · exact ⟨⟨a, ha⟩, le_antisymm ha haR, ⟨.nil⟩⟩
    · have ha_lt : G.edist v a < R := lt_of_not_ge haR
      have hreach_a := reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top R) ha)
      have ha_fin : (G.dist v a : ℕ∞) = G.edist v a := hreach_a.coe_dist_eq_edist
      have hnext : w ∈ G.metricBall v R := by
        rw [G.mem_metricBall_iff]
        calc G.edist v w ≤ G.edist v a + G.edist a w := G.edist_triangle
          _ = (G.dist v a : ℕ∞) + 1 := by
              rw [ha_fin, edist_eq_one_iff_adj.mpr (G.bondOpenGraph_le ω hadj)]
          _ ≤ R := by
              rw [← ha_fin] at ha_lt
              exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp ha_lt)
      obtain ⟨x, hx, ⟨q⟩⟩ := walk_restrict_to_metricBall_sphere v R ω tail hnext hb
      exact ⟨x, hx, ⟨Walk.cons (induce_adj.mpr hadj) q⟩⟩

private lemma induce_edge_mem_G {V : Type*} {G : SimpleGraph V} {s : Set V}
    (e : (G.induce s).edgeSet) : e.1.map Subtype.val ∈ G.edgeSet := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b => simpa [G.mem_edgeSet] using (G.induce s).mem_edgeSet.mp he

private lemma reachSphereEvent_iff_treeReachesDepth {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ)
    (hT : (G.induce (G.metricBall v (r + 1))).IsTree) (ω : G.edgeSet → Bool) :
    ω ∈ reachSphereEvent G v (r + 1) ↔
      treeReachesDepth hT ⟨v, G.self_mem_metricBall v (r + 1)⟩
        (fun e ↦ ω ⟨e.1.map Subtype.val, induce_edge_mem_G e⟩)
        ⟨v, G.self_mem_metricBall v (r + 1)⟩ (r + 1) := by
  classical
  let B := G.metricBall v (r + 1)
  let T := G.induce B
  let root : B := ⟨v, G.self_mem_metricBall v (r + 1)⟩
  let η : T.edgeSet → Bool := fun e ↦ ω ⟨e.1.map Subtype.val, induce_edge_mem_G e⟩
  change ω ∈ reachSphereEvent G v (r + 1) ↔ treeReachesDepth hT root η root (r + 1)
  rw [treeReachesDepth_iff_exists_path hT root]
  constructor
  · rintro ⟨u, hu_sph, ⟨p⟩⟩
    obtain ⟨x, hx_sph, ⟨q⟩⟩ := walk_restrict_to_metricBall_sphere v (r + 1) ω p
      (G.self_mem_metricBall v (r + 1)) (by rw [G.mem_metricSphere_iff.mp hu_sph])
    let qp := q.toPath
    have hle_T : (G.bondOpenGraph ω).induce B ≤ T := fun _ _ hab ↦ G.bondOpenGraph_le ω hab
    have hq_eq : qp.val.map (Hom.ofLE hle_T) = hT.uniquePath root x :=
      hT.uniquePath_eq_of_isPath (qp.isPath.map Function.injective_id)
    refine ⟨x, hT.isAncestor_root root x,
      by rw [metricBall_induce_dist_eq v (r + 1) x]; simp [SimpleGraph.dist, hx_sph], fun e he ↦ ?_⟩
    rw [← hq_eq, Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id] at he
    have he_open := qp.val.edges_subset_edgeSet he
    have he_T : e ∈ T.edgeSet := (hT.uniquePath root x).edges_subset_edgeSet
      (by simpa [← hq_eq, Walk.edges_map] using he)
    refine ⟨he_T, ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, hωab⟩ := (G.bondOpenGraph_adj ω a.1 b.1).mp
        (((G.bondOpenGraph ω).induce B).mem_edgeSet.mp he_open)
      simpa [η] using hωab
  · rintro ⟨x, _, hdist_x, hopen⟩
    have hreach_x :=
      reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top (r + 1)) x.2)
    have hx_sph : x.1 ∈ G.metricSphere v (r + 1) := by
      rw [G.mem_metricSphere_iff, ← hreach_x.coe_dist_eq_edist,
        ← metricBall_induce_dist_eq v (r + 1) x, hdist_x]
    refine ⟨x.1, hx_sph, ⟨((hT.uniquePath root x).transfer ((G.bondOpenGraph ω).induce B)
      fun e he ↦ by
        obtain ⟨heT, hηe⟩ := hopen e he
        induction e using Sym2.ind with
        | _ a b => exact ⟨T.mem_edgeSet.mp heT, by simpa [η] using hηe⟩).map
      (Embedding.induce B).toHom⟩⟩

end AcyclicBallStructure

/-- **Exact reach-sphere survival probability on an acyclic `d`-regular ball** (depth `r + 1`):
if `G` is `d`-regular on a finite vertex type and `G.induce (G.metricBall v (r + 1))` is acyclic,
then the probability that `v` reaches `G.metricSphere v (r + 1)` in `G.bondOpenGraph ω` equals
`treeSurvivalIter d (p : ℝ) r`. -/
theorem bondMeasure_reach_sphere_succ_eq_treeSurvivalIter {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd : G.IsRegularOfDegree d) (p : unitInterval)
    (v : V) (r : ℕ) (hacyc : (G.induce (G.metricBall v (r + 1))).IsAcyclic) :
    (G.bondMeasure p).real (reachSphereEvent G v (r + 1)) = treeSurvivalIter d (p : ℝ) r := by
  classical
  let B := G.metricBall v (r + 1)
  let T := G.induce B
  have instLF : T.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let root : B := ⟨v, G.self_mem_metricBall v (r + 1)⟩
  have hT : T.IsTree := metricBall_induce_isTree v (r + 1) hacyc
  let g : T.edgeSet → G.edgeSet := fun e ↦ ⟨e.1.map Subtype.val, induce_edge_mem_G e⟩
  have hg_inj : Function.Injective g := fun _ _ heq ↦
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
  let E_T : Set (T.edgeSet → Bool) := {η | treeReachesDepth hT root η root (r + 1)}
  have hpre : reachSphereEvent G v (r + 1) = (fun ω e ↦ ω (g e)) ⁻¹' E_T := by
    ext ω; exact reachSphereEvent_iff_treeReachesDepth G v r hT ω
  rw [hpre, G.bondMeasure_def,
    ← map_measureReal_apply (Measurable.of_eval fun e ↦ measurable_pi_apply (g e))
      (Set.Countable.measurableSet (Set.to_countable E_T)),
    map_precomp_bernoulliHomMeasure hg_inj p, ← T.bondMeasure_def]
  have hdeg_int := card_childrenFinset_internal hd v r hT
  have hstep := bondMeasure_treeReachesDepth_step hT root root d r d p
    (card_childrenFinset_root hd v r hT) fun w hw ↦ by
      have hdw := (hT.isChild_iff_adj_and_dist_eq.mp ((hT.mem_childrenFinset_iff).mp hw)).2
      rw [T.dist_self, zero_add] at hdw
      exact bondMeasure_treeReachesDepth_internal hT root d (r + 1) p hdeg_int r w
        (by omega) (by omega)
  simpa [treeSurvivalIter_def] using hstep

/-- **Exact reach-sphere survival probability on an acyclic `d`-regular ball** (depth `r ≥ 1`):
if `G` is `d`-regular on a finite vertex type, `1 ≤ r`, and `G.induce (G.metricBall v r)` is
acyclic, then
`(G.bondMeasure p).real (reachSphereEvent G v r) = treeSurvivalIter d (p : ℝ) (r - 1)`. -/
theorem bondMeasure_reach_sphere_eq_treeSurvivalIter {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd : G.IsRegularOfDegree d) (p : unitInterval)
    (v : V) {r : ℕ} (hr : 1 ≤ r) (hacyc : (G.induce (G.metricBall v r)).IsAcyclic) :
    (G.bondMeasure p).real (reachSphereEvent G v r) = treeSurvivalIter d (p : ℝ) (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simpa using bondMeasure_reach_sphere_succ_eq_treeSurvivalIter G hd p v r' hacyc

/-- **Tree-coupling cluster lower bound on acyclic `d`-regular balls**: for `3 ≤ d`,
`1 / (d - 1) < p < 1`, if `G` is `d`-regular and `G.induce (G.metricBall v r)` is acyclic, then
`treeSurvivalProb d (p : ℝ) ≤ (G.bondMeasure p).real {ω | r + 1 ≤ bondClusterCard G ω v}`. -/
theorem treeSurvivalProb_le_bondMeasure_clusterCard_ge_of_acyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd3 : 3 ≤ d) (hd : G.IsRegularOfDegree d)
    {p : unitInterval} (hp_gt : 1 / ((d : ℝ) - 1) < (p : ℝ)) (hp_lt : (p : ℝ) < 1)
    (v : V) (r : ℕ) (hacyc : (G.induce (G.metricBall v r)).IsAcyclic) :
    treeSurvivalProb d (p : ℝ) ≤ (G.bondMeasure p).real {ω | r + 1 ≤ bondClusterCard G ω v} := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have huniv : {ω : G.edgeSet → Bool | 0 + 1 ≤ bondClusterCard G ω v} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, zero_add]
      exact bondClusterCard_pos G ω v
    rw [huniv, probReal_univ]
    exact (treeSurvivalProb_lt_one hd3 hp_gt hp_lt).le
  · calc treeSurvivalProb d (p : ℝ)
        ≤ treeSurvivalIter d (p : ℝ) (r - 1) := treeSurvivalProb_le_iter hd3 hp_gt hp_lt (r - 1)
      _ = (G.bondMeasure p).real (reachSphereEvent G v r) :=
          (bondMeasure_reach_sphere_eq_treeSurvivalIter G hd p v hr hacyc).symm
      _ ≤ (G.bondMeasure p).real {ω | r + 1 ≤ bondClusterCard G ω v} :=
          measureReal_mono (reachSphereEvent_subset_clusterCard_ge G v r)

end AcyclicBallCoupling

/-! ### 3. Universal Galton--Watson Upper Bound via Harris--FKG -/

section UniversalTreeUpperBound

private def hasAvoidWalk {V : Type*} (G : SimpleGraph V) (A : Set V) (ω : G.edgeSet → Bool)
    (v : V) : ℕ → Prop
  | 0 => True
  | h + 1 => ∃ w ∉ A, (G.bondOpenGraph ω).Adj v w ∧ hasAvoidWalk G (insert v A) ω w h

private lemma isUpperSet_hasAvoidWalk {V : Type*} (G : SimpleGraph V) :
    ∀ (h : ℕ) (A : Set V) (v : V), IsUpperSet {ω | hasAvoidWalk G A ω v h}
  | 0, _, _ => fun _ _ _ _ ↦ trivial
  | h + 1, A, v => fun _ _ hle ⟨w, hwA, hadj, hrec⟩ ↦
    ⟨w, hwA, G.bondOpenGraph_mono hle hadj, isUpperSet_hasAvoidWalk G h (insert v A) w hle hrec⟩

private def outsideEdges {V : Type*} (G : SimpleGraph V) (B : Set V) : Set G.edgeSet :=
  {e | ∀ z ∈ e.1, z ∉ B}

private lemma dependsOn_hasAvoidWalk {V : Type*} (G : SimpleGraph V) :
    ∀ (h : ℕ) (B : Set V) (u : V), u ∉ B →
      ∀ ω ω' : G.edgeSet → Bool, (∀ e ∈ outsideEdges G B, ω e = ω' e) →
        (hasAvoidWalk G B ω u h ↔ hasAvoidWalk G B ω' u h)
  | 0, _, _, _, _, _, _ => Iff.rfl
  | h + 1, B, u, huB, ω, ω', hω => by
    simp only [hasAvoidWalk, bondOpenGraph_adj]
    refine exists_congr fun w ↦ and_congr_right fun hwB ↦ ?_
    by_cases hadj : G.Adj u w
    · have he_out : (⟨s(u, w), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∈ outsideEdges G B := by
        intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      have hw_ins : w ∉ insert u B := by
        simp only [Set.mem_insert_iff, not_or]; exact ⟨hadj.ne.symm, hwB⟩
      have hsub : outsideEdges G (insert u B) ⊆ outsideEdges G B :=
        fun _ he z hz hB ↦ he z hz (Set.mem_insert_of_mem u hB)
      simp only [hadj, exists_true_left]
      rw [hω _ he_out, dependsOn_hasAvoidWalk G h (insert u B) w hw_ins ω ω'
        fun e he ↦ hω e (hsub he)]
    · simp [hadj]

private lemma hasAvoidWalk_of_isPath {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet → Bool) :
    ∀ (h : ℕ) {u x : V} (p : (G.bondOpenGraph ω).Walk u x),
      p.IsPath → h ≤ p.length → ∀ (B : Set V), (∀ z ∈ p.support.tail, z ∉ B) →
      hasAvoidWalk G B ω u h
  | 0, _, _, _, _, _, _, _ => trivial
  | h + 1, u, _, p, hp, hlen, B, hB => by
    cases p with
    | nil => simp at hlen
    | @cons _ w _ hadj tail =>
      have hp' := (Walk.cons_isPath_iff hadj tail).mp hp
      have hB' : ∀ z ∈ tail.support.tail, z ∉ insert u B := fun z hz ↦ by
        simp only [Set.mem_insert_iff, not_or]
        exact ⟨fun hzu ↦ hp'.2 (hzu ▸ List.mem_of_mem_tail hz),
          hB z (by simp [List.mem_of_mem_tail hz])⟩
      exact ⟨w, hB w (by simp [tail.start_mem_support]), hadj,
        hasAvoidWalk_of_isPath G ω h tail hp'.1 (by simpa using hlen) (insert u B) hB'⟩

private lemma bondMeasure_hasAvoidWalk_step {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (d h m : ℕ) (B : Set V) (u : V)
    (hN_card : {w : V | G.Adj u w ∧ w ∉ B}.ncard ≤ m)
    (hih : ∀ w, G.Adj u w → w ∉ B →
      (G.bondMeasure p).real {ω | hasAvoidWalk G (insert u B) ω w h} ≤
        1 - gwExtinctionIter d (p : ℝ) h) :
    (G.bondMeasure p).real {ω | hasAvoidWalk G B ω u (h + 1)} ≤
      1 - (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) ^ m := by
  classical
  let N : Finset V := (G.neighborFinset u).filter fun w ↦ w ∉ B
  have hN_card_eq : N.card = {w : V | G.Adj u w ∧ w ∉ B}.ncard := by
    rw [← Set.ncard_coe_finset N]
    congr 1
    ext w
    simp [N, G.mem_neighborFinset]
  have hN_le : N.card ≤ m := hN_card_eq.le.trans hN_card
  let F : V → Set (G.edgeSet → Bool) := fun w ↦
    {ω | ∃ hw : G.Adj u w, ω ⟨s(u, w), G.mem_edgeSet.mpr hw⟩ = true ∧
      hasAvoidWalk G (insert u B) ω w h}
  have hevent : {ω : G.edgeSet → Bool | hasAvoidWalk G B ω u (h + 1)} = ⋃ w ∈ N, F w := by
    ext ω
    simp only [Set.mem_ofPred_eq, hasAvoidWalk, bondOpenGraph_adj, Set.mem_iUnion, exists_prop,
      F, N, Finset.mem_filter, G.mem_neighborFinset]
    exact ⟨fun ⟨w, hwB, ⟨hadj, hω⟩, hrec⟩ ↦ ⟨w, ⟨hadj, hwB⟩, hadj, hω, hrec⟩,
      fun ⟨w, ⟨_, hwB⟩, hadj, hω, hrec⟩ ↦ ⟨w, hwB, ⟨hadj, hω⟩, hrec⟩⟩
  have hF_upper : ∀ w ∈ N, IsUpperSet (F w) := fun w _ _ _ hle ⟨hadj, hω, hrec⟩ ↦
    ⟨hadj, Bool.eq_true_of_true_le (hω ▸ hle _), isUpperSet_hasAvoidWalk G h _ w hle hrec⟩
  have hfkg := prod_one_sub_le_one_sub_bernoulliProdMeasure_biUnion_of_isUpperSet
    (fun _ : G.edgeSet ↦ p) N hF_upper
    (fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _))
  rw [← bernoulliHomMeasure_def, ← G.bondMeasure_def, ← hevent] at hfkg
  have hterm : ∀ w ∈ N, 1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h ≤
      1 - (G.bondMeasure p).real (F w) := by
    intro w hwN
    obtain ⟨hadj, hwB⟩ := Finset.mem_filter.mp hwN
    rw [G.mem_neighborFinset] at hadj
    have hF_eq : F w = {ω | ω ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩ = true} ∩
        {ω | hasAvoidWalk G (insert u B) ω w h} := by ext ω; simp [F, hadj]
    have hw_ins : w ∉ insert u B := by
      simp only [Set.mem_insert_iff, not_or]; exact ⟨hadj.ne.symm, hwB⟩
    have he_not : (⟨s(u, w), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) ∉
        outsideEdges G (insert u B) := fun hmem ↦
      hmem u (Sym2.mem_mk_left u w) (Set.mem_insert u B)
    rw [hF_eq, G.bondMeasure_def, bernoulliHomMeasure_real_eval_true_inter_eq_mul p _ he_not
      (dependsOn_hasAvoidWalk G h (insert u B) w hw_ins), ← G.bondMeasure_def]
    nlinarith [hih w hadj hwB, p.2.1]
  have hmem_Icc := gwExtinctionIter_mem_Icc d p.2.1 p.2.2 h
  have hbase0 : 0 ≤ 1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h := by
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    nlinarith [p.2.1, hmem_Icc.1]
  have hpow : (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) ^ m ≤
      ∏ w ∈ N, (1 - (G.bondMeasure p).real (F w)) := by
    calc (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) ^ m
        ≤ (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) ^ N.card :=
          pow_le_pow_of_le_one hbase0 (by nlinarith [p.2.1, hmem_Icc.2]) hN_le
      _ = ∏ _w ∈ N, (1 - (p : ℝ) + (p : ℝ) * gwExtinctionIter d (p : ℝ) h) :=
          (Finset.prod_const _).symm
      _ ≤ ∏ w ∈ N, (1 - (G.bondMeasure p).real (F w)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hbase0) hterm
  linarith [hpow.trans hfkg]

private lemma bondMeasure_hasAvoidWalk_le_one_sub_gwExtinctionIter {V : Type*} [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hdeg : ∀ u : V, G.degree u ≤ d)
    (p : unitInterval) :
    ∀ (h : ℕ) (B : Set V) (u : V), u ∉ B → (∃ prev ∈ B, G.Adj u prev) →
      (G.bondMeasure p).real {ω | hasAvoidWalk G B ω u h} ≤
        1 - gwExtinctionIter d (p : ℝ) h
  | 0, _, _, _, _ => by simp [hasAvoidWalk]
  | h + 1, B, u, _, ⟨prev, hprevB, hprev_adj⟩ => by
    classical
    have hN_card : {w : V | G.Adj u w ∧ w ∉ B}.ncard ≤ d - 1 := by
      have hN_eq : ({w : V | G.Adj u w ∧ w ∉ B} : Set V) =
          ↑((G.neighborFinset u).filter fun w ↦ w ∉ B) := by
        ext w; simp [G.mem_neighborFinset]
      have hsub : (G.neighborFinset u).filter (fun w ↦ w ∉ B) ⊆ (G.neighborFinset u).erase prev :=
        fun _ hw ↦ by
          obtain ⟨hadj, hwB⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_erase.mpr ⟨fun h ↦ hwB (h ▸ hprevB), hadj⟩
      rw [hN_eq, Set.ncard_coe_finset]
      calc ((G.neighborFinset u).filter fun w ↦ w ∉ B).card
          ≤ ((G.neighborFinset u).erase prev).card := Finset.card_le_card hsub
        _ = G.degree u - 1 := Finset.card_erase_of_mem ((G.mem_neighborFinset u prev).mpr hprev_adj)
        _ ≤ d - 1 := Nat.sub_le_sub_right (hdeg u) 1
    rw [gwExtinctionIter_succ]
    refine bondMeasure_hasAvoidWalk_step G p d h (d - 1) B u hN_card fun w hadj hwB ↦ ?_
    exact bondMeasure_hasAvoidWalk_le_one_sub_gwExtinctionIter G hdeg p h (insert u B) w
      (by simp only [Set.mem_insert_iff, not_or]; exact ⟨hadj.ne.symm, hwB⟩)
      ⟨u, Set.mem_insert u B, hadj.symm⟩

/-- **Universal tree-coupling cluster upper bound**: for any finite graph `G` with maximum degree
`≤ d`, vertex `v`, and depth `h`, the probability that the open bond cluster of `v` has strictly
more than `(d + 1) ^ h` vertices is at most `treeSurvivalIter d (p : ℝ) h`. -/
theorem bondMeasure_clusterCard_gt_le_treeSurvivalIter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hdeg : ∀ u : V, G.degree u ≤ d)
    (p : unitInterval) (v : V) (h : ℕ) :
    (G.bondMeasure p).real {ω | (d + 1) ^ h < bondClusterCard G ω v} ≤
      treeSurvivalIter d (p : ℝ) h := by
  classical
  have hsub : {ω : G.edgeSet → Bool | (d + 1) ^ h < bondClusterCard G ω v} ⊆
      {ω | hasAvoidWalk G ({v} : Set V) ω v (h + 1)} := by
    intro ω hω
    change (d + 1) ^ h < bondClusterCard G ω v at hω
    have hball_le : ((G.bondOpenGraph ω).metricBall v h).ncard ≤ (d + 1) ^ h :=
      (G.bondOpenGraph ω).ncard_metricBall_le
        (fun u ↦ (SimpleGraph.degree_le_of_le (G.bondOpenGraph_le ω)).trans (hdeg u)) v h
    have hnot_sub : ¬ G.bondCluster ω v ⊆ (G.bondOpenGraph ω).metricBall v h := by
      intro hsub_ball
      have hcard_le := Set.ncard_le_ncard hsub_ball (Set.toFinite _)
      rw [← bondClusterCard_eq_ncard] at hcard_le; omega
    obtain ⟨u, hu_cl, hu_not_ball⟩ := Set.not_subset.mp hnot_sub
    have hreach : (G.bondOpenGraph ω).Reachable v u := (G.mem_bondCluster ω v u).mp hu_cl
    have hlt_edist : (h : ℕ∞) < (G.bondOpenGraph ω).edist v u := by
      simpa [SimpleGraph.mem_metricBall_iff] using hu_not_ball
    obtain ⟨q, hq_isPath, hq_len⟩ := hreach.exists_path_of_dist
    have hlen_ge : h + 1 ≤ q.length := by
      rw [hq_len]; rw [← hreach.coe_dist_eq_edist] at hlt_edist; exact Nat.cast_lt.mp hlt_edist
    have hB : ∀ z ∈ q.support.tail, z ∉ ({v} : Set V) := by
      intro z hz hzv
      rw [Set.mem_singleton_iff] at hzv; subst hzv
      have hnodup := hq_isPath.support_nodup
      cases q with
      | nil => simp at hlen_ge
      | cons _ _ =>
        rw [Walk.support_cons, List.tail_cons] at hz
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hz
    exact hasAvoidWalk_of_isPath G ω (h + 1) q hq_isPath hlen_ge {v} hB
  rw [treeSurvivalIter_def]
  have hN_card : {w : V | G.Adj v w ∧ w ∉ ({v} : Set V)}.ncard ≤ d := by
    calc {w : V | G.Adj v w ∧ w ∉ ({v} : Set V)}.ncard
        ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard (fun _ hw ↦ hw.1) (Set.toFinite _)
      _ = G.degree v := G.ncard_neighborSet v
      _ ≤ d := hdeg v
  refine (measureReal_mono hsub).trans (bondMeasure_hasAvoidWalk_step G p d h d {v} v
    hN_card fun w hadj hw ↦ ?_)
  exact bondMeasure_hasAvoidWalk_le_one_sub_gwExtinctionIter G hdeg p h (insert v {v}) w
    (by simp [hadj.ne.symm]) ⟨v, Set.mem_insert v _, hadj.symm⟩

/-- **Uniform asymptotic tree-coupling upper bound**: for `3 ≤ d`, `1 / (d - 1) < p < 1`, and
`0 < ε`, there exists a threshold `K : ℕ` (depending only on `d, p, ε`) such that for every finite
graph `G` of maximum degree `≤ d` and every vertex `v`,
`(G.bondMeasure p).real {ω | K ≤ bondClusterCard G ω v} ≤ treeSurvivalProb d (p : ℝ) + ε`. -/
theorem bondMeasure_clusterCard_ge_le_add_eps {d : ℕ} (hd : 3 ≤ d) {p : unitInterval}
    (hp_gt : 1 / ((d : ℝ) - 1) < (p : ℝ)) (hp_lt : (p : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      (∀ u : V, G.degree u ≤ d) → ∀ v : V,
        (G.bondMeasure p).real {ω | K ≤ bondClusterCard G ω v} ≤
          treeSurvivalProb d (p : ℝ) + ε := by
  have htend := tendsto_treeSurvivalIter hd hp_gt hp_lt
  obtain ⟨h, hh⟩ :=
    ((tendsto_order.mp htend).2 (treeSurvivalProb d (p : ℝ) + ε) (by linarith)).exists
  refine ⟨(d + 1) ^ h + 1, fun {V} _ G _ hdeg v ↦ ?_⟩
  have hsub : {ω : G.edgeSet → Bool | (d + 1) ^ h + 1 ≤ bondClusterCard G ω v} ⊆
      {ω | (d + 1) ^ h < bondClusterCard G ω v} := fun _ hω ↦ hω
  exact (measureReal_mono hsub).trans
    ((bondMeasure_clusterCard_gt_le_treeSurvivalIter G hdeg p v h).trans hh.le)

end UniversalTreeUpperBound

end Papers.arxiv_2408_04599
