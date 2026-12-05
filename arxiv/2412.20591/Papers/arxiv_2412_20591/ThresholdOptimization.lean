module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20591.MatrixPerturbation
public import Papers.arxiv_2412_20591.VietorisRipsPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimizing Vietoris–Rips Graphs, Ultrametric Zero-Minimizers, and MST Threshold Optimization

Formalization of Conjecture 2.8, Definition 2.9, Remark 3.1, Algorithm 3.4, Theorem 3.5, and
Remark 3.6 from Subsections 2.1 and 3.1 of Patrick Erik Bradley, *Local ultrametric approximation
of graph distance based Laplacian diffusion* (`arXiv:2412.20591v1`), under standard Lean axioms.
For Example 3.2 (Figure 1) and the Algorithm 3.4 counterexample, see
`Papers.arxiv_2412_20591.ExampleFigureOne` and `Papers.arxiv_2412_20591.Alg34Counterexample`.

## Main declarations

* `Papers.arxiv_2412_20591.SufficientUltrametricConditionConjecture`: Conjecture 2.8 asserting
  existence of `ε > 0` and `α > 0` with `‖L_1^{(α)}‖_F < d_min / 6` on all clusters and the
  quotient graph.
* `Papers.arxiv_2412_20591.perturbationRatioObjective` and
  `Papers.arxiv_2412_20591.IsMinimisingVietorisRipsGraph`: Definition 2.9 objective `M(ε)` and
  minimizing Vietoris–Rips graphs.
* `Papers.arxiv_2412_20591.adj_and_weight_eq_weightedDist_of_isUltrametricOn` and
  `Papers.arxiv_2412_20591.phiObjective_eq_zero_iff_of_ultrametric`: Remark 3.1 exact
  characterization of global `Φ(ε) = 0` minimizers on ultrametric graphs.
* `Papers.arxiv_2412_20591.treeThresholds`, `Papers.arxiv_2412_20591.literalAlg34Output`,
  `Papers.arxiv_2412_20591.mstMinimiserOutput`,
  `Papers.arxiv_2412_20591.treeThresholds_length_le`, and
  `Papers.arxiv_2412_20591.phiObjective_le_of_mem_mstMinimiserOutput`: MST threshold extraction,
  literal Algorithm 3.4 loop, and repaired running-minimum MST algorithm guaranteeing global
  optimality over all `ε ≥ 0` in at most `|V| - 1` steps.
* `Papers.arxiv_2412_20591.NonSingletonOptimalClusteringConjecture`: Remark 3.6 conjecture on
  non-singleton optimal Vietoris–Rips clusterings for non-ultrametric graphs.

## Source correspondence

* Conjecture 2.8 (lines 772–779) — `SufficientUltrametricConditionConjecture`
* Definition 2.9 (lines 782–790) — `perturbationRatioObjective`, `IsMinimisingVietorisRipsGraph`
* Remark 3.1 (lines 867–870) — `adj_and_weight_eq_weightedDist_of_isUltrametricOn`,
  `phiObjective_eq_zero_iff_of_ultrametric`
* Algorithm 3.4 (`\label{algorithm}`, lines 913–931) & Theorem 3.5 (lines 933–939) —
  `treeThresholds`, `literalAlg34Output`, `mstMinimiserOutput`, `treeThresholds_length_le`,
  `phiObjective_le_of_mem_mstMinimiserOutput`
* Remark 3.6 (lines 941–943) — `NonSingletonOptimalClusteringConjecture`

## Formalization Notes

In Algorithm 3.4 (`\label{algorithm}`, line 927), comparing `Φ(ε_{k+1})` only against the
immediately preceding `Φ(ε_k)` fails to track the global minimum along `treeThresholds w T`
(refuted explicitly in `Papers.arxiv_2412_20591.Alg34Counterexample`). Comparing against
the running minimum (`mstMinimiserOutput`) achieves global optimality over all `ε ≥ 0` in at
most `|V| - 1` steps (`phiObjective_le_of_mem_mstMinimiserOutput`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_20591

/-! ### Conjecture 2.8 and Definition 2.9: minimizing Vietoris–Rips graphs -/

section MinimisingVietorisRips

/-- Conjecture 2.8: for every finite connected positively weighted simple graph `(G, w)`, there
exist a scale `ε > 0` and exponent `α > 0` such that the subdominant-ultrametric perturbation
matrix `L_1^{(α)} = L_0^{(α)} - L^{(α)}` has Frobenius norm strictly below `d_min / 6` both on
every nontrivial cluster `C` (`Nontrivial C.supp`) of `vietorisRipsGraph (G.weightedDist w) ε`
and on the inter-cluster quotient graph `quotientGraph G w ε` when it has at least two clusters
(`Nontrivial (VrCluster G w ε)`). -/
def SufficientUltrametricConditionConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected)
    (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w),
    ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧
      (∀ C : VrCluster G w ε, Nontrivial C.supp →
        let dC := clusterDist G w ε C
        let L0C := ultrametricPowerLaplacian dC α
        let L1C := distPowerLaplacian dC α - L0C
        let hdC := isFiniteMetricOn_clusterDist hconn hw ε C
        ‖L1C‖ < hermitianMinSpectralGap (isHermitian_ultrametricPowerLaplacian hdC α) / 6) ∧
      (Nontrivial (VrCluster G w ε) →
       let _ : DecidableEq (VrCluster G w ε) := Classical.decEq _
       let dH := quotientDist G w ε
       let L0H := ultrametricPowerLaplacian dH α
       let L1H := distPowerLaplacian dH α - L0H
       let hdH := isFiniteMetricOn_quotientDist hconn hw ε
       ‖L1H‖ < hermitianMinSpectralGap (isHermitian_ultrametricPowerLaplacian hdH α) / 6)

lemma sufficientUltrametricConditionConjecture_def :
    SufficientUltrametricConditionConjecture =
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected)
        (w : V → V → ℝ) (hw : G.IsPosEdgeWeight w),
        ∃ ε α : ℝ, 0 < ε ∧ 0 < α ∧
          (∀ C : VrCluster G w ε, Nontrivial C.supp →
            let dC := clusterDist G w ε C
            let L0C := ultrametricPowerLaplacian dC α
            let L1C := distPowerLaplacian dC α - L0C
            let hdC := isFiniteMetricOn_clusterDist hconn hw ε C
            ‖L1C‖ < hermitianMinSpectralGap (isHermitian_ultrametricPowerLaplacian hdC α) / 6) ∧
          (Nontrivial (VrCluster G w ε) →
           let _ : DecidableEq (VrCluster G w ε) := Classical.decEq _
           let dH := quotientDist G w ε
           let L0H := ultrametricPowerLaplacian dH α
           let L1H := distPowerLaplacian dH α - L0H
           let hdH := isFiniteMetricOn_quotientDist hconn hw ε
           ‖L1H‖ < hermitianMinSpectralGap (isHermitian_ultrametricPowerLaplacian hdH α) / 6)) :=
  rfl

/-- Single-component perturbation ratio `‖L_1^{(α)}‖_F / (d_min / 6)` on a finite index type `n`
(`0` when `L_0^{(α)}` is not Hermitian or has zero minimal spectral gap). -/
noncomputable def singlePerturbationRatio {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → n → ℝ) (α : ℝ) : ℝ := by
  classical
  let L0 := ultrametricPowerLaplacian d α
  let L1 := distPowerLaplacian d α - L0
  exact if hH : L0.IsHermitian then
    let dmin := hermitianMinSpectralGap hH
    if 0 < dmin then ‖L1‖ / (dmin / 6) else 0
  else 0

lemma singlePerturbationRatio_def {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → n → ℝ) (α : ℝ) :
    singlePerturbationRatio d α = by
      classical
      let L0 := ultrametricPowerLaplacian d α
      let L1 := distPowerLaplacian d α - L0
      exact if hH : L0.IsHermitian then
        let dmin := hermitianMinSpectralGap hH
        if 0 < dmin then ‖L1‖ / (dmin / 6) else 0
      else 0 :=
  rfl

/-- Perturbation-ratio objective `M(ε)` of Definition 2.9: sum over all Vietoris–Rips clusters `C`
of `‖L_{1,C}^{(α)}‖_F / (d_min^C / 6)` plus `‖L_{1,H}^{(α)}‖_F / (d_min^H / 6)` (with `0` on
degenerate singletons where `d_min = 0` and `L_1 = 0`). -/
noncomputable def perturbationRatioObjective {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) : ℝ := by
  classical
  exact (∑ C : VrCluster G w ε, singlePerturbationRatio (clusterDist G w ε C) α) +
    singlePerturbationRatio (quotientDist G w ε) α

lemma perturbationRatioObjective_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) :
    perturbationRatioObjective G w ε α = by
      classical
      exact (∑ C : VrCluster G w ε, singlePerturbationRatio (clusterDist G w ε C) α) +
        singlePerturbationRatio (quotientDist G w ε) α :=
  rfl

/-- Definition 2.9: `vietorisRipsGraph (G.weightedDist w) ε` is a minimising Vietoris–Rips graph
at exponent `α` if `0 ≤ ε` and
`perturbationRatioObjective G w ε α ≤ perturbationRatioObjective G w ε' α` for all `0 ≤ ε'`. -/
def IsMinimisingVietorisRipsGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ε' : ℝ, 0 ≤ ε' →
    perturbationRatioObjective G w ε α ≤ perturbationRatioObjective G w ε' α

lemma isMinimisingVietorisRipsGraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) :
    IsMinimisingVietorisRipsGraph G w ε α =
      (0 ≤ ε ∧ ∀ ε' : ℝ, 0 ≤ ε' →
        perturbationRatioObjective G w ε α ≤ perturbationRatioObjective G w ε' α) :=
  rfl

lemma isMinimisingVietorisRipsGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) :
    IsMinimisingVietorisRipsGraph G w ε α ↔
      0 ≤ ε ∧ ∀ ε' : ℝ, 0 ≤ ε' →
        perturbationRatioObjective G w ε α ≤ perturbationRatioObjective G w ε' α :=
  Iff.rfl

end MinimisingVietorisRips

/-! ### Remark 3.1: global zero minimizers on ultrametric graphs -/

section UltrametricRemark

/-- If the graph distance `G.weightedDist w` of a finite connected positively weighted graph is an
ultrametric, then `G` is complete (`G.Adj u v` for all `u ≠ v`) and every edge weight equals the
weighted graph distance (`w u v = G.weightedDist w u v`), because no geodesic simple path can use
two or more strictly positive edges under the strong triangle inequality. -/
theorem adj_and_weight_eq_weightedDist_of_isUltrametricOn {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hultra : IsUltrametricOn (G.weightedDist w)) {u v : V} (huv : u ≠ v) :
    G.Adj u v ∧ w u v = G.weightedDist w u v := by
  let _ : G.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hcomp : CompleteSpace (G.WeightedMetric w hconn hw) := by
    rw [SimpleGraph.completeSpace_weightedMetric_iff_forall_closedBall_finite]
    exact fun _ _ ↦ Set.toFinite _
  obtain ⟨p, hp_path, hp_wt⟩ :=
    SimpleGraph.exists_isPath_weight_eq_weightedDist_of_complete hconn hw hcomp u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj q =>
    cases q with
    | nil =>
      rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero] at hp_wt
      exact ⟨hadj, hp_wt⟩
    | cons hadj2 r =>
      exfalso
      have hzv : z ≠ v := fun h ↦ by
        subst h; exact SimpleGraph.Walk.not_nil_cons (hp_path.of_cons.nil_iff_eq.mpr rfl)
      have hd := hultra.isFiniteMetricOn
      have hduz_pos : 0 < G.weightedDist w u z := hd.pos_of_ne hadj.ne
      have hdzv_pos : 0 < G.weightedDist w z v := hd.pos_of_ne hzv
      have hduz_le : G.weightedDist w u z ≤ w u z :=
        SimpleGraph.weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) hadj
      have hdzv_le : G.weightedDist w z v ≤ (SimpleGraph.Walk.cons hadj2 r).weight w :=
        SimpleGraph.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) (.cons hadj2 r)
      have hmax := hultra.triangle_max u z v
      rw [← hp_wt, SimpleGraph.Walk.weight_cons] at hmax
      rcases max_choice (G.weightedDist w u z) (G.weightedDist w z v) with hm | hm <;> linarith

/-- When `G.weightedDist w` is an ultrametric and `0 ≤ ε`, `phiObjective G w ε = 0` (globally
minimizing `phiObjective`) if and only if the Vietoris–Rips partition has at least two clusters and
every cluster has at least two vertices. -/
theorem phiObjective_eq_zero_iff_of_ultrametric {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hultra : IsUltrametricOn (G.weightedDist w)) {ε : ℝ} (hε : 0 ≤ ε) :
    phiObjective G w ε = 0 ↔
      Nontrivial (VrCluster G w ε) ∧ ∀ C : VrCluster G w ε, Nontrivial C.supp := by
  classical
  have hd := hultra.isFiniteMetricOn
  have hδ_eq : subdominantUltrametric (G.weightedDist w) = G.weightedDist w :=
    (subdominantUltrametric_eq_self_iff_isUltrametricOn hd).mpr hultra
  refine ⟨fun hzero ↦ ?_, fun ⟨hntQ, hntC⟩ ↦ ?_⟩
  · rw [phiObjective_eq] at hzero
    have hsum_nn : 0 ≤ ∑ C : VrCluster G w ε, |clusterAugmentationFactor G w ε C - 1| ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ_sq : |quotientAugmentationFactor G w ε - 1| ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg |quotientAugmentationFactor G w ε - 1|]) (sq_nonneg _)
    have hC_sum : ∑ C : VrCluster G w ε, |clusterAugmentationFactor G w ε C - 1| ^ 2 = 0 := by
      linarith
    have hQ_eq1 : quotientAugmentationFactor G w ε = 1 :=
      sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hQ_sq))
    refine ⟨?_, fun C ↦ ?_⟩
    · by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
      have h0 := quotientAugmentationFactor_of_subsingleton G w ε; linarith
    · have hC_sq : |clusterAugmentationFactor G w ε C - 1| ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hC_sum C (Finset.mem_univ C)
      have hC_eq1 : clusterAugmentationFactor G w ε C = 1 :=
        sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hC_sq))
      by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
      have h0 := clusterAugmentationFactor_of_subsingleton G w ε C; linarith
  · have hC_eq1 : ∀ C : VrCluster G w ε, clusterAugmentationFactor G w ε C = 1 := fun C ↦ by
      let _ : Nontrivial C.supp := hntC C
      have hdist_eq : ∀ x y : C.supp, clusterDist G w ε C x y = G.weightedDist w x.1 y.1 := by
        intro x y; by_cases hxy : x = y
        · subst hxy
          rw [clusterDist_def,
            SimpleGraph.weightedDist_self (fun _ _ h ↦ (isPosEdgeWeight_induce hw C.supp).nonneg h),
            hd.self]
        · obtain ⟨hadj, hw_eq⟩ := adj_and_weight_eq_weightedDist_of_isUltrametricOn hconn hw hultra
            (fun h ↦ hxy (Subtype.ext h))
          refine le_antisymm ((SimpleGraph.weightedDist_adj_le
              (fun _ _ h ↦ (isPosEdgeWeight_induce hw C.supp).nonneg h) hadj).trans_eq hw_eq) ?_
          refine le_csInf
            (let ⟨p⟩ := connected_induce_vrCluster hconn hw ε C x y; ⟨p.weight _, p, rfl⟩)
            fun _ ⟨p, hp⟩ ↦ hp ▸ ?_
          have hwalk : ∀ {a b : C.supp} (q : (G.induce C.supp).Walk a b),
              (q.map (SimpleGraph.Embedding.induce C.supp).toHom).weight w =
                q.weight (fun a b ↦ w a.1 b.1) := by
            intro a b q; induction q with
            | nil => simp
            | cons _ _ ih =>
              simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.weight_cons]
              exact congrArg _ ih
          exact (SimpleGraph.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h)
            (p.map (SimpleGraph.Embedding.induce C.supp).toHom)).trans_eq (hwalk p)
      have hC_ultra : IsUltrametricOn (clusterDist G w ε C) :=
        ⟨isFiniteMetricOn_clusterDist hconn hw ε C, fun x y z ↦ by
          rw [hdist_eq x z, hdist_eq x y, hdist_eq y z]; exact hultra.triangle_max x.1 y.1 z.1⟩
      rw [clusterAugmentationFactor_def]
      exact (dominantAugmentationFactor_eq_one_iff
        (isFiniteMetricOn_clusterDist hconn hw ε C)).mpr hC_ultra
    have hinter_const : ∀ {C₁ C₂ : VrCluster G w ε}, C₁ ≠ C₂ →
        ∀ {u u' v v' : V}, u ∈ C₁.supp → u' ∈ C₁.supp → v ∈ C₂.supp → v' ∈ C₂.supp →
          G.weightedDist w u v = G.weightedDist w u' v' := by
      intro C₁ C₂ hne u u' v v' hu hu' hv hv'
      have huu'_le : G.weightedDist w u u' ≤ ε := by
        have hr := C₁.reachable_of_mem_supp hu hu'
        rwa [vr_reachable_iff_subdominantUltrametric_le hconn hw hε u u', hδ_eq] at hr
      have hvv'_le : G.weightedDist w v v' ≤ ε := by
        have hr := C₂.reachable_of_mem_supp hv hv'
        rwa [vr_reachable_iff_subdominantUltrametric_le hconn hw hε v v', hδ_eq] at hr
      have huv_gt : ε < G.weightedDist w u v := by
        by_contra! hle
        have hr : (vietorisRipsGraph (G.weightedDist w) ε).Reachable u v := by
          rw [vr_reachable_iff_subdominantUltrametric_le hconn hw hε u v, hδ_eq]; exact hle
        exact hne (hu.symm.trans ((SimpleGraph.ConnectedComponent.sound hr).trans hv))
      have heq1 : G.weightedDist w u v = G.weightedDist w u' v := by
        refine le_antisymm ?_ ?_
        · rcases le_max_iff.mp (hultra.triangle_max u u' v) with h1 | h2; · linarith
          · exact h2
        · have hm := hultra.triangle_max u' u v
          rw [hd.symm u' u, max_eq_right (huu'_le.trans huv_gt.le)] at hm; exact hm
      have hu'v_gt : ε < G.weightedDist w u' v := heq1 ▸ huv_gt
      have heq2 : G.weightedDist w u' v = G.weightedDist w u' v' := by
        refine le_antisymm ?_ ?_
        · have hm := hultra.triangle_max u' v' v; rw [hd.symm v' v] at hm
          rcases le_max_iff.mp hm with h1 | h2; · exact h1
          · linarith
        · have hm := hultra.triangle_max u' v v'
          rw [max_eq_left (hvv'_le.trans hu'v_gt.le)] at hm; exact hm
      exact heq1.trans heq2
    have hQ_top : quotientGraph G w ε = ⊤ := by
      ext C₁ C₂; simp only [quotientGraph_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
      obtain ⟨u, hu⟩ := C₁.nonempty_supp; obtain ⟨v, hv⟩ := C₂.nonempty_supp
      have huv : u ≠ v := fun h ↦ hne (hu.symm.trans (h ▸ hv))
      have hadj := (adj_and_weight_eq_weightedDist_of_isUltrametricOn hconn hw hultra huv).1
      exact ⟨u, hu, v, hv, hadj⟩
    let δQ : VrCluster G w ε → VrCluster G w ε → ℝ :=
      fun C₁ C₂ ↦ if C₁ = C₂ then 0 else G.weightedDist w C₁.out C₂.out
    have hQ_wt_eq : quotientEdgeWeight G w ε = δQ := by
      ext C₁ C₂; by_cases hC : C₁ = C₂; · subst hC; simp [δQ]
      · have hadjQ : (quotientGraph G w ε).Adj C₁ C₂ := by rw [hQ_top]; exact hC
        obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_quotientEdgeWeight_of_adj w hadjQ
        have hw_uv := (adj_and_weight_eq_weightedDist_of_isUltrametricOn hconn hw hultra huv.ne).2
        simp only [δQ, hC, ↓reduceIte, ← heq, hw_uv]
        exact hinter_const hC hu C₁.out_eq hv C₂.out_eq
    have hδQ_ultra : IsUltrametricOn δQ := by
      refine isUltrametricOn_of_triangle_max (fun C ↦ by simp [δQ])
        (fun C₁ C₂ hne ↦ ?_) (fun C₁ C₂ ↦ ?_) (fun C₁ C₂ C₃ ↦ ?_)
      · simp only [δQ, hne, ↓reduceIte]
        exact hd.pos_of_ne fun heq ↦ hne (C₁.out_eq.symm.trans (heq ▸ C₂.out_eq))
      · by_cases h : C₁ = C₂; · subst h; rfl
        · simp [δQ, h, Ne.symm h, hd.symm]
      · by_cases h13 : C₁ = C₃
        · subst h13
          have hnn : 0 ≤ δQ C₁ C₂ := by
            by_cases h12 : C₁ = C₂; · subst h12; simp [δQ]
            · simp [δQ, h12, hd.nonneg]
          simpa [δQ] using le_max_of_le_left hnn
        · by_cases h12 : C₁ = C₂; · subst h12; simp [δQ, h13]
          · by_cases h23 : C₂ = C₃; · subst h23; simp [δQ, h13]
            · simp only [δQ, h13, h12, h23, ↓reduceIte]
              exact hultra.triangle_max C₁.out C₂.out C₃.out
    have hQ_dist_eq : quotientDist G w ε = δQ := by
      ext C₁ C₂; rw [quotientDist_def, hQ_top, hQ_wt_eq,
        top_weightedDist_eq_of_isFiniteMetricOn hδQ_ultra.isFiniteMetricOn]
    have hQ_eq1 : quotientAugmentationFactor G w ε = 1 := by
      rw [quotientAugmentationFactor_def, hQ_dist_eq]
      exact (dominantAugmentationFactor_eq_one_iff hδQ_ultra.isFiniteMetricOn).mpr hδQ_ultra
    rw [phiObjective_eq, hQ_eq1]; simp [hC_eq1]

end UltrametricRemark

/-! ### Algorithm 3.4, Theorem 3.5, and Remark 3.6: MST threshold optimization -/

section MstThresholdOptimization

/-- Descending list of distinct edge weights of a tree `T` under symmetric weights `w`. -/
noncomputable def treeThresholds {V : Type*} [Fintype V] (w : V → V → ℝ) (T : SimpleGraph V) :
    List ℝ := by
  classical
  exact ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2).image
    fun p ↦ w p.1 p.2).sort (· ≥ ·)

lemma treeThresholds_def {V : Type*} [Fintype V] (w : V → V → ℝ) (T : SimpleGraph V) :
    treeThresholds w T = by
      classical
      exact ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2).image
        fun p ↦ w p.1 p.2).sort (· ≥ ·) :=
  rfl

/-- Every element of `treeThresholds w T` is the weight `w u v` of some edge `T.Adj u v`. -/
theorem exists_adj_of_mem_treeThresholds {V : Type*} [Fintype V] {w : V → V → ℝ}
    {T : SimpleGraph V} {ε : ℝ} (hε : ε ∈ treeThresholds w T) :
    ∃ u v : V, T.Adj u v ∧ w u v = ε := by
  classical
  rw [treeThresholds_def, Finset.mem_sort, Finset.mem_image] at hε
  obtain ⟨⟨u, v⟩, hp, hw⟩ := hε; exact ⟨u, v, (Finset.mem_filter.mp hp).2, hw⟩

/-- Whenever `T` is a tree on `V`, `treeThresholds w T` has length at most `Fintype.card V - 1`. -/
theorem treeThresholds_length_le {V : Type*} [Fintype V] {w : V → V → ℝ}
    (hw_symm : ∀ u v, w u v = w v u) {T : SimpleGraph V} (hT : T.IsTree) :
    (treeThresholds w T).length ≤ Fintype.card V - 1 := by
  classical
  rw [treeThresholds_def, Finset.length_sort]
  have hsub : ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2).image fun p ↦ w p.1 p.2) ⊆
      T.edgeFinset.image (Sym2.lift ⟨w, hw_symm⟩) := by
    intro r hr; rw [Finset.mem_image] at hr ⊢; obtain ⟨⟨u, v⟩, hp, rfl⟩ := hr
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2, rfl⟩
  have hcard_edges : T.edgeFinset.card + 1 = Fintype.card V := by
    rw [← Set.ncard_coe_finset T.edgeFinset, SimpleGraph.coe_edgeFinset,
      ← Nat.card_eq_fintype_card]
    exact hT.ncard_edgeSet_add_one
  calc ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2).image fun p ↦ w p.1 p.2).card
      ≤ (T.edgeFinset.image (Sym2.lift ⟨w, hw_symm⟩)).card := Finset.card_le_card hsub
    _ ≤ T.edgeFinset.card := Finset.card_image_le
    _ = Fintype.card V - 1 := by omega

/-- Auxiliary consecutive-step loop for literal Algorithm 3.4. -/
noncomputable def literalAlg34Aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) : ℝ → Finset ℝ → List ℝ → Finset ℝ
  | _, S, [] => S
  | prev, S, ε :: rest =>
    if phiObjective G w ε < phiObjective G w prev then literalAlg34Aux G w ε {ε} rest
    else if phiObjective G w ε = phiObjective G w prev then literalAlg34Aux G w ε (insert ε S) rest
    else literalAlg34Aux G w ε S rest

lemma literalAlg34Aux_nil {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (prev : ℝ) (S : Finset ℝ) : literalAlg34Aux G w prev S [] = S := rfl

lemma literalAlg34Aux_cons {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (prev : ℝ) (S : Finset ℝ) (ε : ℝ) (rest : List ℝ) :
    literalAlg34Aux G w prev S (ε :: rest) =
      if phiObjective G w ε < phiObjective G w prev then literalAlg34Aux G w ε {ε} rest
      else if phiObjective G w ε = phiObjective G w prev then
        literalAlg34Aux G w ε (insert ε S) rest
      else literalAlg34Aux G w ε S rest := rfl

/-- Literal output set of Algorithm 3.4 (`\label{algorithm}`, line 927), comparing `Φ(ε_{k+1})`
against the immediately preceding threshold value `Φ(ε_k)` along `treeThresholds w T`. -/
noncomputable def literalAlg34Output {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (T : SimpleGraph V) : Finset ℝ :=
  match treeThresholds w T with
  | [] => {0}
  | ε₀ :: rest => literalAlg34Aux G w ε₀ {ε₀} rest

lemma literalAlg34Output_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (T : SimpleGraph V) :
    literalAlg34Output G w T =
      match treeThresholds w T with
      | [] => {0}
      | ε₀ :: rest => literalAlg34Aux G w ε₀ {ε₀} rest :=
  rfl

/-- Auxiliary running-minimum loop for repaired MST threshold minimization. -/
noncomputable def runningMinAux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) : ℝ → Finset ℝ → List ℝ → Finset ℝ
  | _, S, [] => S
  | bestVal, S, ε :: rest =>
    let v := phiObjective G w ε
    if v < bestVal then runningMinAux G w v {ε} rest
    else if v = bestVal then runningMinAux G w bestVal (insert ε S) rest
    else runningMinAux G w bestVal S rest

lemma runningMinAux_nil {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (bestVal : ℝ) (S : Finset ℝ) : runningMinAux G w bestVal S [] = S := rfl

lemma runningMinAux_cons {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (bestVal : ℝ) (S : Finset ℝ) (ε : ℝ) (rest : List ℝ) :
    runningMinAux G w bestVal S (ε :: rest) =
      if phiObjective G w ε < bestVal then runningMinAux G w (phiObjective G w ε) {ε} rest
      else if phiObjective G w ε = bestVal then runningMinAux G w bestVal (insert ε S) rest
      else runningMinAux G w bestVal S rest := rfl

/-- Repaired MST threshold minimization output (`mstMinimiserOutput G w T`), tracking the running
minimum value of `phiObjective G w` across `treeThresholds w T` (and including `0` if `T` has no
edges). -/
noncomputable def mstMinimiserOutput {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (T : SimpleGraph V) : Finset ℝ :=
  match treeThresholds w T with
  | [] => {0}
  | ε₀ :: rest => runningMinAux G w (phiObjective G w ε₀) {ε₀} rest

lemma mstMinimiserOutput_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (T : SimpleGraph V) :
    mstMinimiserOutput G w T =
      match treeThresholds w T with
      | [] => {0}
      | ε₀ :: rest => runningMinAux G w (phiObjective G w ε₀) {ε₀} rest :=
  rfl

private lemma runningMinAux_spec {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (bestVal : ℝ) (S : Finset ℝ) (hS_ne : S.Nonempty)
    (hS_eq : ∀ s ∈ S, phiObjective G w s = bestVal) (rest : List ℝ) :
    (runningMinAux G w bestVal S rest).Nonempty ∧
      ∀ s ∈ runningMinAux G w bestVal S rest,
        (s ∈ S ∨ s ∈ rest) ∧
        (∀ x ∈ S, phiObjective G w s ≤ phiObjective G w x) ∧
        ∀ ε ∈ rest, phiObjective G w s ≤ phiObjective G w ε := by
  induction rest generalizing bestVal S with
  | nil =>
    refine ⟨hS_ne, fun s hs ↦ ⟨Or.inl hs,
      fun x hx ↦ ((hS_eq s hs).trans (hS_eq x hx).symm).le, fun _ hmem ↦ by cases hmem⟩⟩
  | cons a rest ih =>
    dsimp [runningMinAux]; split_ifs with hlt heq
    · obtain ⟨hne', hspec'⟩ := ih (phiObjective G w a) {a} (Finset.singleton_nonempty a)
        (fun s hs ↦ by rw [Finset.mem_singleton.mp hs])
      refine ⟨hne', fun s hs ↦ ?_⟩; obtain ⟨hmem', hleS', hleR'⟩ := hspec' s hs
      have hsa := hleS' a (Finset.mem_singleton_self a)
      refine ⟨?_, fun x hx ↦ by linarith [hS_eq x hx], fun y hy ↦ ?_⟩
      · rcases hmem' with hm | hm; · exact Or.inr (Finset.mem_singleton.mp hm ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · rcases List.mem_cons.mp hy with hy_eq | hy'; · exact hy_eq ▸ hsa
        · exact hleR' y hy'
    · have hS'_eq : ∀ s ∈ insert a S, phiObjective G w s = bestVal := fun s hs ↦ by
        rcases Finset.mem_insert.mp hs with hs_eq | hs'; · exact hs_eq ▸ heq
        · exact hS_eq s hs'
      obtain ⟨hne', hspec'⟩ := ih bestVal (insert a S) (Finset.insert_nonempty a S) hS'_eq
      refine ⟨hne', fun s hs ↦ ?_⟩; obtain ⟨hmem', hleS', hleR'⟩ := hspec' s hs
      refine ⟨?_, fun x hx ↦ hleS' x (Finset.mem_insert_of_mem hx), fun y hy ↦ ?_⟩
      · rcases hmem' with hm | hm
        · rcases Finset.mem_insert.mp hm with hm_eq | hm'
          · exact Or.inr (hm_eq ▸ List.mem_cons_self)
          · exact Or.inl hm'
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · rcases List.mem_cons.mp hy with hy_eq | hy'
        · exact hy_eq ▸ hleS' a (Finset.mem_insert_self a S)
        · exact hleR' y hy'
    · obtain ⟨hne', hspec'⟩ := ih bestVal S hS_ne hS_eq
      refine ⟨hne', fun s hs ↦ ?_⟩; obtain ⟨hmem', hleS', hleR'⟩ := hspec' s hs
      refine ⟨hmem'.imp_right (List.mem_cons_of_mem _), hleS', fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with hy_eq | hy'
      · obtain ⟨x₀, hx₀⟩ := hS_ne; have hs_le := hleS' x₀ hx₀
        rw [hy_eq]; linarith [hS_eq x₀ hx₀]
      · exact hleR' y hy'

/-- `mstMinimiserOutput G w T` is always nonempty. -/
theorem mstMinimiserOutput_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ)
    (T : SimpleGraph V) : (mstMinimiserOutput G w T).Nonempty := by
  dsimp [mstMinimiserOutput]; cases h : treeThresholds w T with
  | nil => exact Finset.singleton_nonempty 0
  | cons ε₀ rest =>
    exact (runningMinAux_spec G w (phiObjective G w ε₀) {ε₀} (Finset.singleton_nonempty ε₀)
      (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]) rest).1

/-- Every threshold `ε* ∈ mstMinimiserOutput G w T` minimizes `phiObjective G w` over all thresholds
appearing in `treeThresholds w T`. -/
theorem phiObjective_le_of_mem_treeThresholds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (T : SimpleGraph V) {ε_star ε : ℝ}
    (hstar : ε_star ∈ mstMinimiserOutput G w T) (hε : ε ∈ treeThresholds w T) :
    phiObjective G w ε_star ≤ phiObjective G w ε := by
  dsimp [mstMinimiserOutput] at hstar; cases h : treeThresholds w T with
  | nil => rw [h] at hε; cases hε
  | cons ε₀ rest =>
    rw [h] at hstar hε
    have hspec := (runningMinAux_spec G w (phiObjective G w ε₀) {ε₀} (Finset.singleton_nonempty ε₀)
      (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]) rest).2 ε_star hstar
    rcases List.mem_cons.mp hε with hε_eq | hrest
    · exact hε_eq ▸ hspec.2.1 ε₀ (Finset.mem_singleton_self ε₀)
    · exact hspec.2.2 ε hrest

/-- Every element of `mstMinimiserOutput G w T` is nonnegative whenever `hw : G.IsPosEdgeWeight w`
and `T ≤ G`. -/
theorem nonneg_of_mem_mstMinimiserOutput {V : Type*} [Fintype V] {G T : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hTG : T ≤ G) {ε_star : ℝ}
    (hstar : ε_star ∈ mstMinimiserOutput G w T) : 0 ≤ ε_star := by
  dsimp [mstMinimiserOutput] at hstar; cases h : treeThresholds w T with
  | nil => rw [h, Finset.mem_singleton] at hstar; exact hstar ▸ le_rfl
  | cons ε₀ rest =>
    rw [h] at hstar
    have hmem : ε_star ∈ treeThresholds w T := by
      rw [h]
      have hsub := ((runningMinAux_spec G w (phiObjective G w ε₀) {ε₀}
        (Finset.singleton_nonempty ε₀) (fun s hs ↦ by rw [Finset.mem_singleton.mp hs])
        rest).2 ε_star hstar).1
      rcases hsub with hm | hm; · exact Finset.mem_singleton.mp hm ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    obtain ⟨u, v, hadj, rfl⟩ := exists_adj_of_mem_treeThresholds hmem
    exact (hw.pos (hTG hadj)).le

/-- **Global Optimality Theorem (Theorem 3.5, repaired)**: for any minimum spanning tree `T` of a
finite connected positively weighted simple graph `(G, w)`, every `ε* ∈ mstMinimiserOutput G w T`
globally minimizes `phiObjective G w ε` over ALL real thresholds `ε ≥ 0` (not merely over MST
edge weights). -/
theorem phiObjective_le_of_mem_mstMinimiserOutput {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hconn : G.Connected) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hMST : IsMinSpanningTree G w T) {ε_star : ℝ}
    (hstar : ε_star ∈ mstMinimiserOutput G w T) {ε : ℝ} (_hε : 0 ≤ ε) :
    phiObjective G w ε_star ≤ phiObjective G w ε := by
  classical
  have hTG := (isSpanningTree_iff G T |>.mp (isMinSpanningTree_iff G w T |>.mp hMST).1).1
  have hT_tree := (isSpanningTree_iff G T |>.mp (isMinSpanningTree_iff G w T |>.mp hMST).1).2
  let E_le := (Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2 ∧ w p.1 p.2 ≤ ε).image
    fun p ↦ w p.1 p.2
  by_cases hE_ne : E_le.Nonempty
  · let ε' : ℝ := E_le.max' hE_ne
    have hε'_mem_E : ε' ∈ E_le := Finset.max'_mem E_le hE_ne
    have hε'_mem_T : ε' ∈ treeThresholds w T := by
      rw [treeThresholds_def, Finset.mem_sort]; rw [Finset.mem_image] at hε'_mem_E ⊢
      obtain ⟨p, hp, hp_eq⟩ := hε'_mem_E
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩, hp_eq⟩
    have hε'_le : ε' ≤ ε := by
      rw [Finset.mem_image] at hε'_mem_E; obtain ⟨p, hp, hp_eq⟩ := hε'_mem_E
      exact hp_eq ▸ (Finset.mem_filter.mp hp).2.2
    have hT_eq : edgeThresholdGraph T w ε' = edgeThresholdGraph T w ε := by
      ext u v; simp only [edgeThresholdGraph_adj]
      refine ⟨fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, h1.trans hε'_le, h2.trans hε'_le⟩,
        fun ⟨hadj, h1, h2⟩ ↦ ⟨hadj, ?_, ?_⟩⟩
      · exact Finset.le_max' E_le (w u v)
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h1⟩, rfl⟩)
      · exact Finset.le_max' E_le (w v u)
          (Finset.mem_image.mpr ⟨(v, u),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, h2⟩, rfl⟩)
    calc phiObjective G w ε_star ≤ phiObjective G w ε' :=
          phiObjective_le_of_mem_treeThresholds G w T hstar hε'_mem_T
      _ = phiObjective G w ε := phiObjective_congr_of_mst_edgeThreshold_eq hconn hw hMST hT_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hE_ne
    have hT_bot : edgeThresholdGraph T w ε = ⊥ := by
      ext u v; simp only [edgeThresholdGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hadj hle _
      have hmem : w u v ∈ E_le :=
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hle⟩, rfl⟩
      rw [hE_ne] at hmem; exact Finset.notMem_empty _ hmem
    have hT_zero : edgeThresholdGraph T w 0 = ⊥ := by
      ext u v; simp only [edgeThresholdGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
      intro hadj hle _; linarith [hw.pos (hTG hadj)]
    rw [phiObjective_congr_of_mst_edgeThreshold_eq hconn hw hMST (hT_bot.trans hT_zero.symm)]
    cases hthr : treeThresholds w T with
    | nil =>
      dsimp [mstMinimiserOutput] at hstar; rw [hthr, Finset.mem_singleton] at hstar; rw [hstar]
    | cons ε₀ rest =>
      have hε₀_mem : ε₀ ∈ treeThresholds w T := by rw [hthr]; exact List.mem_cons_self
      obtain ⟨u₀, v₀, hadj₀, hw₀⟩ := exists_adj_of_mem_treeThresholds hε₀_mem
      have hT_top : edgeThresholdGraph T w ε₀ = T := by
        ext u v; simp only [edgeThresholdGraph_adj, and_iff_left_iff_imp]; intro hadj
        have hw_mem : w u v ∈ treeThresholds w T := by
          rw [treeThresholds_def, Finset.mem_sort]
          exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        rw [hthr] at hw_mem
        rcases List.mem_cons.mp hw_mem with heq | hrest
        · exact ⟨heq.le, (hw.symm v u).trans_le heq.le⟩
        · have hsorted := (Finset.pairwise_sort
            ((Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2).image fun p ↦ w p.1 p.2) (· ≥ ·))
          rw [← treeThresholds_def, hthr, List.pairwise_cons] at hsorted
          have hle₀ := hsorted.1 (w u v) hrest
          exact ⟨hle₀, (hw.symm v u).trans_le hle₀⟩
      have hvr_conn : (vietorisRipsGraph (G.weightedDist w) ε₀).Connected := by
        let _ : Nonempty V := hconn.nonempty; refine ⟨fun u v ↦ ?_⟩
        rw [vr_reachable_iff_mst_edgeThreshold_reachable hconn hw hMST ε₀ u v, hT_top]
        exact hT_tree.connected u v
      have hcard_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        let _ : Nonempty V := hconn.nonempty; exact_mod_cast Fintype.card_pos (α := V)
      calc phiObjective G w ε_star ≤ phiObjective G w ε₀ :=
            phiObjective_le_of_mem_treeThresholds G w T hstar hε₀_mem
        _ = 1 + |dominantAugmentationFactor (G.weightedDist w) - 1| ^ 2 :=
            phiObjective_of_vr_connected hvr_conn
        _ ≤ (Fintype.card V : ℝ) + |dominantAugmentationFactor (G.weightedDist w) - 1| ^ 2 := by
            linarith
        _ = phiObjective G w 0 := (phiObjective_zero hconn hw).symm

/-- Remark 3.6 conjecture: if the weighted graph distance `G.weightedDist w` of a finite connected
positively weighted simple graph is not an ultrametric, then there exists an optimal threshold
`0 ≤ ε` globally minimizing `phiObjective G w` such that the quotient graph `quotientGraph G w ε`
has at least two clusters and at least one cluster is non-singleton. -/
def NonSingletonOptimalClusteringConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (w : V → V → ℝ), G.IsPosEdgeWeight w →
    ¬ IsUltrametricOn (G.weightedDist w) →
    ∃ ε : ℝ, 0 ≤ ε ∧
      (∀ ε' : ℝ, 0 ≤ ε' → phiObjective G w ε ≤ phiObjective G w ε') ∧
      Nontrivial (VrCluster G w ε) ∧
      ∃ C : VrCluster G w ε, Nontrivial C.supp

lemma nonSingletonOptimalClusteringConjecture_def :
    NonSingletonOptimalClusteringConjecture =
      (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
        ∀ (w : V → V → ℝ), G.IsPosEdgeWeight w →
        ¬ IsUltrametricOn (G.weightedDist w) →
        ∃ ε : ℝ, 0 ≤ ε ∧
          (∀ ε' : ℝ, 0 ≤ ε' → phiObjective G w ε ≤ phiObjective G w ε') ∧
          Nontrivial (VrCluster G w ε) ∧
          ∃ C : VrCluster G w ε, Nontrivial C.supp) :=
  rfl

end MstThresholdOptimization

end Papers.arxiv_2412_20591
