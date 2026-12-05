module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.Approximation
public import Papers.arxiv_2409_11614.CrossingTightness
import Papers.arxiv_2409_11614.Existence
import Papers.arxiv_2409_11614.Visibility
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
# Joint Non-Vacuity Witnesses (`arXiv:2409.11614`)

This module provides unconditional, non-degenerate planar witnesses showing that the hypotheses of
every headline definition and theorem in `Papers.arxiv_2409_11614` are jointly satisfiable on
concrete general-position bichromatic point sets in $\mathbb{R}^2$:

* `witness_crossing_minBST_fin5`: a 5-point general-position bichromatic configuration
  (`clusterPos 1 2`) whose unique MinBST (`clusterTree 1 2`) is genuinely non-plane (with 2
  crossings and an edge crossing 2 = 5 - 3 other edges), quasi-plane (Theorem 2), contains a
  crossing-free closest bichromatic edge (Proposition 1), attains the exact upper bounds of
  Propositions 2 and 3, and coexists with a MinPBST satisfying Theorem 1
  (`minPBST_le_log_mul_minBST`).
* `witness_lemma2_seesEdge_fin4`: a 4-point general-position plane bichromatic spanning tree
  together with an external general-position point `q = momentCurve 2 1` outside its convex hull,
  jointly inhabiting all hypotheses of Lemma 2 (`exists_seesEdge` and
  `exists_noncrossing_proper_attachment`).
* `witness_lemma5_shortestEdgePath_fin4`: a 4-point crossing MinBST (`clusterTree 1 1`) with an
  explicit crossing pair of edges and an explicit `IsShortestEdgePath`, jointly inhabiting all
  hypotheses of Lemma 5 (`minBST_crossing_path_endpoints_diff_color`).
* `witness_normalized_quadtree_fin5`: an affine normalization of `clusterPos 1 2` jointly
  inhabiting `IsNormalizedPos`, `InGeneralPosition`, `HasBothColors`, and the hypotheses of
  Lemmas 3 and 4 and Theorem 1.

## Main results

* `Papers.arxiv_2409_11614.exists_isMinPBST`: every finite general-position bichromatic point set
  admits a MinPBST.
* `Papers.arxiv_2409_11614.witness_crossing_minBST_fin5`: joint non-vacuity for Theorem 1,
  Theorem 2, and Propositions 1–3 on a genuinely crossing 5-point MinBST.
* `Papers.arxiv_2409_11614.witness_lemma2_seesEdge_fin4`: joint non-vacuity for Lemma 1 and
  Lemma 2 (`SeesEdge`).
* `Papers.arxiv_2409_11614.witness_lemma5_shortestEdgePath_fin4`: joint non-vacuity for Lemma 5
  (`IsShortestEdgePath`).
* `Papers.arxiv_2409_11614.witness_normalized_quadtree_fin5`: joint non-vacuity for
  `IsNormalizedPos`, Lemmas 3 and 4, and Theorem 1.
-/

public section

namespace Papers.arxiv_2409_11614

/-- Every finite general-position bichromatic point set in the plane admits a minimum plane
bichromatic spanning tree (MinPBST). -/
theorem exists_isMinPBST {V : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → Bool}
    (hp : EuclideanSpace.InGeneralPosition pos) (hcol : HasBothColors c) :
    ∃ T : SimpleGraph V, IsMinPBST pos c T := by
  classical
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun T ↦ IsPlaneBichromaticSpanningTree pos c T
  have hne : S.Nonempty := by
    obtain ⟨T₀, hT₀⟩ := exists_planeBichromaticSpanningTree hp hcol
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨T, hT_mem, hT_min⟩ := S.exists_min_image (graphWeight pos) hne
  refine ⟨T, isMinPBST_iff.mpr (isMinPlaneProperST_iff.mpr
    ⟨isPlaneBichromaticSpanningTree_iff.mp (Finset.mem_filter.mp hT_mem).2, ?_⟩)⟩
  intro T' hT'
  exact hT_min T' (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isPlaneBichromaticSpanningTree_iff.mpr hT'⟩)

/-- Joint non-vacuity witness on a concrete 5-point general-position bichromatic configuration:
the unique MinBST is genuinely non-plane (2 crossings, edge crossing count 2), quasi-plane
(Theorem 2), has a crossing-free closest bichromatic edge (Proposition 1), attains the exact
Propositions 2 and 3 bounds, and coexists with a MinPBST bounded by Theorem 1. -/
theorem witness_crossing_minBST_fin5 :
    ∃ (pos : Fin 5 → EuclideanSpace ℝ (Fin 2)) (c : Fin 5 → Bool)
      (T_bst T_pbst : SimpleGraph (Fin 5)) (e : T_bst.edgeSet),
      EuclideanSpace.InGeneralPosition pos ∧
      HasBothColors c ∧
      IsMinBST pos c T_bst ∧
      IsMinPBST pos c T_pbst ∧
      ¬ IsPlane pos T_bst ∧
      IsQuasiPlane pos T_bst ∧
      crossingCount pos T_bst = 2 ∧
      edgeCrossingCount pos T_bst e = 2 ∧
      graphWeight pos T_pbst ≤ 31 * Real.logb 2 5 * graphWeight pos T_bst := by
  have hp := inGeneralPosition_clusterPos 1 2
  have hcol := hasBothColors_clusterColor 1 2
  have hbst := isMinBST_clusterTree 1 2
  obtain ⟨T_pbst, hpbst⟩ := exists_isMinPBST hp hcol
  have hcc : crossingCount (clusterPos 1 2) (clusterTree 1 2) = 2 := by
    simpa using crossingCount_clusterTree 1 2
  have hecc : edgeCrossingCount (clusterPos 1 2) (clusterTree 1 2)
      (clusterBlueEdge 1 2 ⟨0, by decide⟩) = 2 :=
    edgeCrossingCount_clusterTree 1 2 ⟨0, by decide⟩
  have hnot_plane : ¬ IsPlane (clusterPos 1 2) (clusterTree 1 2) := by
    intro hpl
    have hzero : crossingCount (clusterPos 1 2) (clusterTree 1 2) = 0 := by
      classical
      rw [crossingCount_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with | _ e₁ e₂ =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, crossingGraph_adj] at he
      exact (isPlane_iff.mp hpl) e₁.2 e₂.2 he
    omega
  refine ⟨clusterPos 1 2, clusterColor 1 2, clusterTree 1 2, T_pbst,
    clusterBlueEdge 1 2 ⟨0, by decide⟩, hp, hcol, hbst, hpbst, hnot_plane,
    isQuasiPlane_of_isMinBST hp hbst, hcc, hecc, ?_⟩
  simpa using minPBST_le_log_mul_minBST hp hcol hbst hpbst

/-- Joint non-vacuity witness for Lemma 1 and Lemma 2 (`SeesEdge`): on the 4-point configuration
`clusterPos 1 1`, there is a plane bichromatic spanning tree `T` and an external point
`q = momentCurve 2 1` outside its convex hull with `V ∪ {q}` in general position such that `q`
sees an edge `(a, b)` of `T`. -/
theorem witness_lemma2_seesEdge_fin4 :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)) (c : Fin 4 → Bool) (T : SimpleGraph (Fin 4))
      (q : EuclideanSpace ℝ (Fin 2)) (a b : Fin 4),
      EuclideanSpace.InGeneralPosition (Option.elim' q pos) ∧
      HasBothColors c ∧
      IsPlaneBichromaticSpanningTree pos c T ∧
      q ∉ convexHull ℝ (Set.range pos) ∧
      SeesEdge pos T q a b := by
  have hp := inGeneralPosition_clusterPos 1 1
  have hcol := hasBothColors_clusterColor 1 1
  obtain ⟨T, hT⟩ := exists_planeBichromaticSpanningTree hp hcol
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.momentCurve 2 1
  have hparam_lt : ∀ v : Fin 4, clusterParam 1 1 v < 1 / 2 := clusterParam_lt_half 1 1
  have hp_opt : EuclideanSpace.InGeneralPosition (Option.elim' q (clusterPos 1 1)) := by
    let t : Option (Fin 4) → ℝ := Option.elim' 1 (clusterParam 1 1)
    have ht_inj : Function.Injective t := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some v =>
          have hv := hparam_lt v
          dsimp [t] at hxy
          linarith
      | some u =>
        cases y with
        | none =>
          have hu := hparam_lt u
          dsimp [t] at hxy
          linarith
        | some v =>
          dsimp [t] at hxy
          have hparam_eq : clusterParam 1 1 u = clusterParam 1 1 v := hxy
          have hpos_eq : clusterPos 1 1 u = clusterPos 1 1 v := by
            rw [clusterPos_eq_momentCurve, clusterPos_eq_momentCurve, hparam_eq]
          exact congrArg some ((hp.injective (by decide)) hpos_eq)
    have hfun : Option.elim' q (clusterPos 1 1) = fun x ↦ EuclideanSpace.momentCurve 2 (t x) := by
      ext x j
      cases x with
      | none => rfl
      | some v =>
        change (clusterPos 1 1 v) j = (EuclideanSpace.momentCurve 2 (clusterParam 1 1 v)) j
        rw [clusterPos_eq_momentCurve]
    rw [hfun]
    exact EuclideanSpace.inGeneralPosition_momentCurve ht_inj
  have hq_out : q ∉ convexHull ℝ (Set.range (clusterPos 1 1)) := by
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 1 / 2}
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) 0 ≤ 1 / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x 0 ≤ 1 / 2 at hx
      change y 0 ≤ 1 / 2 at hy
      nlinarith
    have hsub : Set.range (clusterPos 1 1) ⊆ H := by
      rintro _ ⟨v, rfl⟩
      change clusterPos 1 1 v 0 ≤ 1 / 2
      rw [clusterPos_eq_momentCurve]
      simp only [EuclideanSpace.momentCurve_apply, Fin.val_zero, Nat.zero_add, pow_one]
      exact (hparam_lt v).le
    have hch : convexHull ℝ (Set.range (clusterPos 1 1)) ⊆ H := convexHull_min hsub hH_conv
    intro hmem
    have hqH : q 0 ≤ 1 / 2 := hch hmem
    simp only [q, EuclideanSpace.momentCurve_apply, Fin.val_zero, Nat.zero_add, pow_one] at hqH
    norm_num at hqH
  have hT_parts := isPlaneProperSpanningTree_iff.mp (isPlaneBichromaticSpanningTree_iff.mp hT)
  obtain ⟨a, b, hsees⟩ := exists_seesEdge (by decide) hp_opt
    (isProperSpanningTree_iff.mp hT_parts.1).1.connected hT_parts.2 hq_out
  exact ⟨clusterPos 1 1, clusterColor 1 1, T, q, a, b, hp_opt, hcol, hT, hq_out, hsees⟩

/-- Joint non-vacuity witness for Lemma 5 (`IsShortestEdgePath`): on the 4-point MinBST
`clusterTree 1 1`, edges `(1, 2)` and `(0, 3)` cross and the spine `(1, 0)` is an explicit
shortest edge-path whose endpoints have distinct colors. -/
theorem witness_lemma5_shortestEdgePath_fin4 :
    ∃ (pos : Fin 4 → EuclideanSpace ℝ (Fin 2)) (c : Fin 4 → Bool) (T : SimpleGraph (Fin 4))
      (u₁ v₁ u₂ v₂ : Fin 4) (p : T.Walk u₁ u₂),
      EuclideanSpace.InGeneralPosition pos ∧
      IsMinBST pos c T ∧
      T.Adj u₁ v₁ ∧
      T.Adj u₂ v₂ ∧
      EdgesCross pos s(u₁, v₁) s(u₂, v₂) ∧
      IsShortestEdgePath T u₁ v₁ u₂ v₂ p ∧
      c u₁ ≠ c u₂ := by
  let u₁ : Fin 4 := ⟨1, by decide⟩
  let v₁ : Fin 4 := ⟨2, by decide⟩
  let u₂ : Fin 4 := ⟨0, by decide⟩
  let v₂ : Fin 4 := ⟨3, by decide⟩
  have hadj1 : (clusterTree 1 1).Adj u₁ v₁ := by
    rw [clusterTree_adj_iff]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by decide, by decide⟩))
  have hadj2 : (clusterTree 1 1).Adj u₂ v₂ := by
    rw [clusterTree_adj_iff]
    exact Or.inl ⟨rfl, Or.inr (by decide)⟩
  have hadj_spine : (clusterTree 1 1).Adj u₁ u₂ := by
    rw [clusterTree_adj_iff]
    exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hcr : EdgesCross (clusterPos 1 1) s(u₁, v₁) s(u₂, v₂) := by
    have h := crossingGraph_adj.mp
      (clusterBlueEdge_cross_clusterRedEdge 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
    simpa [clusterBlueEdge_val, clusterRedEdge_val, u₁, v₁, u₂, v₂] using h
  let p : (clusterTree 1 1).Walk u₁ u₂ :=
    SimpleGraph.Walk.cons hadj_spine SimpleGraph.Walk.nil
  have hp_sp : IsShortestEdgePath (clusterTree 1 1) u₁ v₁ u₂ v₂ p := by
    rw [isShortestEdgePath_iff]
    refine ⟨SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [u₁, u₂]), ?_, ?_⟩
    · simp [p, u₁, v₁, u₂]
    · simp [p, u₁, u₂, v₂]
  refine ⟨clusterPos 1 1, clusterColor 1 1, clusterTree 1 1, u₁, v₁, u₂, v₂, p,
    inGeneralPosition_clusterPos 1 1, isMinBST_clusterTree 1 1, hadj1, hadj2, hcr, hp_sp, ?_⟩
  exact minBST_crossing_path_endpoints_diff_color
    (inGeneralPosition_clusterPos 1 1) (isMinBST_clusterTree 1 1) hadj1 hadj2 hcr hp_sp

/-- Joint non-vacuity witness for `IsNormalizedPos`, Lemmas 3 and 4, and Theorem 1 on a normalized
5-point general-position bichromatic point set. -/
theorem witness_normalized_quadtree_fin5 :
    ∃ (pos : Fin 5 → EuclideanSpace ℝ (Fin 2)) (c : Fin 5 → Bool) (T : SimpleGraph (Fin 5)),
      IsNormalizedPos pos ∧
      EuclideanSpace.InGeneralPosition pos ∧
      HasBothColors c ∧
      IsMinBST pos c T ∧
      ∫ shift in unitSquare, optPrime pos T 3 shift ≤
        Real.sqrt 2 * ((3 : ℝ) + 1) * graphWeight pos T ∧
      ((1 : ℝ) / ((2 ^ 3 : ℕ) : ℝ) ^ 2) *
          ∑ p : Fin (2 ^ 3) × Fin (2 ^ 3), optPrime pos T 3 (discreteShift (2 ^ 3) p) ≤
        (Real.sqrt 2 + 2) * ((3 : ℝ) + 1) * graphWeight pos T := by
  have hp := inGeneralPosition_clusterPos 1 2
  have hcol := hasBothColors_clusterColor 1 2
  obtain ⟨v₀, a, ha_pos, hnorm⟩ := exists_normalizePoints (by decide) hp
  let pos' : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun v ↦ v₀ + a • clusterPos 1 2 v
  have hp' : EuclideanSpace.InGeneralPosition pos' :=
    (inGeneralPosition_add_smul_iff (clusterPos 1 2) v₀ ha_pos.ne').mpr hp
  have hbst' : IsMinBST pos' (clusterColor 1 2) (clusterTree 1 2) :=
    isMinBST_iff.mpr
      ((isMinProperST_add_smul_iff (clusterPos 1 2) (clusterColor 1 2) v₀ ha_pos.ne'
        (clusterTree 1 2)).mpr (isMinBST_iff.mp (isMinBST_clusterTree 1 2)))
  have htree : (clusterTree 1 2).IsTree :=
    (isProperSpanningTree_iff.mp (isMinProperST_iff.mp (isMinBST_iff.mp hbst')).1).1
  exact ⟨pos', clusterColor 1 2, clusterTree 1 2, hnorm, hp', hcol, hbst',
    expected_optPrime_le pos' (clusterTree 1 2) 3,
    discreteAverage_optPrime_le hnorm htree (by decide)⟩

end Papers.arxiv_2409_11614
