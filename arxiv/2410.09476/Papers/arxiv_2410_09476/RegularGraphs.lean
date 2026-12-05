module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2410_09476.PhaseBounds

/-!
# Colonization Time Bounds for Regular and Bounded-Degree-Ratio Graphs

This module formalizes Section 3 (*A stronger bound for regular graphs*, including the subsection
*Relaxing the regularity condition*) of Lenka Kopfová and Josef Tkadlec,
*"Colonization times in Moran process on graphs"* (`arXiv:2410.09476v1`).

We establish bridge identities between undirected graph degrees and active directed edges on
`G.toDigraph`, construct an amortized stage-buffer superharmonic potential capturing the interplay
between slow stages (`4 · e_k < d`) and the subsequent `(d + 1) / 2` fast stages (`a_u ≥ deg(u)/4`),
and prove explicit quadratic upper bounds `6 · c · n · (n - 1)` (and `6 · n · (n - 1)` in the
regular case) together with `O(n²)` sequence asymptotics.

## Main declarations

* `Papers.arxiv_2410_09476.toDigraph_outDegree_eq_degree`,
  `activeEdgeCount_eq_sum_activeOutDegree`, `div_card_mul_max_le_continuousGainProb`,
  `ncard_inter_neighborSet_le_activeEdgeCount`,
  `activeOutDegree_toDigraph_insert_add_ncard_inter`, `activeOutDegree_sub_one_le_insert`:
  active-edge and degree bridge lemmas on digraphs and bidirected simple graphs.
* `Papers.arxiv_2410_09476.colonizationTimeFrom_toDigraph_le_of_degree_bounds`,
  `colonizationTime_toDigraph_le_of_degree_bounds`,
  `maxColonizationTime_toDigraph_le_of_degree_bounds`,
  `colonizationTime_toDigraph_le_of_maxDegree_le_mul_minDegree`,
  `maxColonizationTime_toDigraph_le_of_maxDegree_le_mul_minDegree`,
  `maxColonizationTime_toDigraph_isBigO_sq_of_degree_ratio`:
  quadratic colonization-time bounds for connected undirected graphs with bounded degree ratio
  `D ≤ c · d` (`c ≥ 1`).
* `Papers.arxiv_2410_09476.colonizationTimeFrom_toDigraph_le_of_isRegularOfDegree`,
  `colonizationTime_toDigraph_le_of_isRegularOfDegree`,
  `maxColonizationTime_toDigraph_le_of_isRegularOfDegree`,
  `realTime_toDigraph_le_of_isRegularOfDegree`,
  `maxColonizationTime_toDigraph_isBigO_sq_of_isRegular`:
  quadratic colonization-time bounds `6 · n · (n - 1) = O(n²)` for `d`-regular connected undirected
  graphs, uniformly in `d`.

## Source correspondence

* Theorem `\label{thm:regular}` (`T(G_n) = O(n²)` for regular undirected graphs) —
  `arxiv.tex`, lines 396–397, 518–520, and 750–792.
* Relaxed-regularity theorem (`T(G_n) = O(n²)` when `D ≤ c · d`, `c ≥ 1`) —
  `arxiv.tex`, lines 800–823.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter SimpleGraph

section ActiveEdgeAndDegreeBridges

variable {V : Type*}

/-- On the bidirected digraph `G.toDigraph` of a finite simple graph `G`, the directed out-degree
of every vertex coincides with its undirected degree in `G`. -/
theorem toDigraph_outDegree_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : G.toDigraph.outDegree u = G.degree u := by
  rw [Digraph.outDegree_eq_ncard]
  exact G.ncard_neighborSet u

/-- The total number of active directed edges from `M` to `Mᶜ` equals the sum of active out-degrees
over all mutant vertices `u ∈ M`. -/
theorem activeEdgeCount_eq_sum_activeOutDegree [Fintype V] (D : Digraph V) (M : Set V) :
    activeEdgeCount D M = ∑ u : V, M.indicator (activeOutDegree D M) u := by
  classical
  have hcard : (activeEdgeSet D M).ncard =
      (Finset.univ.filter fun e : V × V ↦ e.1 ∈ M ∧ e.2 ∉ M ∧ D.Adj e.1 e.2).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [activeEdgeCount_def, hcard, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ M
  · have hu_card : (Finset.univ.filter fun w : V ↦ w ∉ M ∧ D.Adj u w).card =
        activeOutDegree D M u := by
      rw [activeOutDegree_def, ← Set.ncard_coe_finset]; congr 1; ext w; simp
    simp only [hu, true_and, Set.indicator_of_mem]
    rw [← Finset.card_filter, hu_card]
  · simp [hu]

/-- If every mutant `u ∈ M` has out-degree at most `Dmax > 0`, then `continuousGainProb D M` is at
least `activeEdgeCount D M / (|V| · Dmax)`. -/
theorem div_card_mul_max_le_continuousGainProb [Fintype V] {D : Digraph V} {M : Set V} {Dmax : ℝ}
    (hmax : ∀ u ∈ M, (D.outDegree u : ℝ) ≤ Dmax) (hpos : 0 < Dmax) :
    (activeEdgeCount D M : ℝ) / ((Fintype.card V : ℝ) * Dmax) ≤ continuousGainProb D M := by
  rw [continuousGainProb_eq_sum_activeOutDegree, activeEdgeCount_eq_sum_activeOutDegree,
    Nat.cast_sum]
  have hterm : ∀ u : V,
      ((M.indicator (activeOutDegree D M) u : ℕ) : ℝ) ≤
        Dmax * M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u := by
    intro u
    by_cases hu : u ∈ M
    · simp only [Set.indicator_of_mem hu]
      by_cases hd : D.outDegree u = 0
      · simp [Nat.eq_zero_of_le_zero ((activeOutDegree_le_outDegree D M u).trans_eq hd)]
      · have hd_pos : (0 : ℝ) < D.outDegree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
        calc (activeOutDegree D M u : ℝ)
            = (D.outDegree u : ℝ) * ((activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) := by
              rw [mul_div_cancel₀ _ hd_pos.ne']
          _ ≤ Dmax * ((activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) :=
              mul_le_mul_of_nonneg_right (hmax u hu) (by positivity)
    · simp [hu]
  have hsum : (∑ u : V, ((M.indicator (activeOutDegree D M) u : ℕ) : ℝ)) / Dmax ≤
      ∑ u : V, M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u := by
    rw [div_le_iff₀ hpos, mul_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ hterm u
  calc (∑ u : V, ((M.indicator (activeOutDegree D M) u : ℕ) : ℝ)) / ((Fintype.card V : ℝ) * Dmax)
      = (Fintype.card V : ℝ)⁻¹ *
          ((∑ u : V, ((M.indicator (activeOutDegree D M) u : ℕ) : ℝ)) / Dmax) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    _ ≤ (Fintype.card V : ℝ)⁻¹ *
          ∑ u : V, M.indicator (fun u ↦ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ)) u :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- On an undirected graph `G`, for any resident vertex `z ∉ X`, the number of mutant neighbors of
`z` in `X` does not exceed `activeEdgeCount G.toDigraph X`. -/
theorem ncard_inter_neighborSet_le_activeEdgeCount [Finite V] (G : SimpleGraph V) {X : Set V}
    {z : V} (hz : z ∉ X) :
    (X ∩ G.neighborSet z).ncard ≤ activeEdgeCount G.toDigraph X := by
  rw [activeEdgeCount_def]
  have hinj : Function.Injective (fun u : V ↦ (u, z)) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hsub : (fun u : V ↦ (u, z)) '' (X ∩ G.neighborSet z) ⊆ activeEdgeSet G.toDigraph X := by
    rintro _ ⟨u, ⟨huX, huz⟩, rfl⟩
    exact mem_activeEdgeSet_iff.mpr ⟨huX, hz, huz.symm⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- On an undirected graph `G`, after adding a vertex `z` to the mutant set `X`, the neighbors of
`z` partition into its active resident neighbors in `insert z X` and its neighbors in `X`. -/
theorem activeOutDegree_toDigraph_insert_add_ncard_inter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Set V) (z : V) :
    activeOutDegree G.toDigraph (insert z X) z + (X ∩ G.neighborSet z).ncard = G.degree z := by
  have hdisj : Disjoint (activeOutNeighborSet G.toDigraph (insert z X) z)
      (X ∩ G.neighborSet z) := by
    rw [Set.disjoint_left]
    exact fun w hw₁ hw₂ ↦ (mem_activeOutNeighborSet_iff.mp hw₁).1 (Set.mem_insert_of_mem z hw₂.1)
  have hunion : activeOutNeighborSet G.toDigraph (insert z X) z ∪ (X ∩ G.neighborSet z) =
      G.neighborSet z := by
    ext w
    simp only [Set.mem_union, mem_activeOutNeighborSet_iff, Set.mem_insert_iff, not_or,
      toDigraph_adj, Set.mem_inter_iff, mem_neighborSet]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hadj ↦ ?_⟩
    by_cases hwX : w ∈ X
    · exact Or.inr ⟨hwX, hadj⟩
    · exact Or.inl ⟨⟨(G.ne_of_adj hadj).symm, hwX⟩, hadj⟩
  rw [activeOutDegree_def, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hunion, G.ncard_neighborSet]

/-- Adding a single vertex `z` to the mutant set `X` decreases the active out-degree of any vertex
`u` by at most `1`. -/
theorem activeOutDegree_sub_one_le_insert [Finite V] (D : Digraph V) (X : Set V) (z u : V) :
    activeOutDegree D X u - 1 ≤ activeOutDegree D (insert z X) u := by
  have hsub : activeOutNeighborSet D X u ⊆ insert z (activeOutNeighborSet D (insert z X) u) := by
    intro w hw
    rcases mem_activeOutNeighborSet_iff.mp hw with ⟨hwX, hadj⟩
    by_cases hwz : w = z
    · subst hwz
      exact Set.mem_insert w _
    · exact Set.mem_insert_of_mem z
        (mem_activeOutNeighborSet_iff.mpr ⟨fun h ↦ (Set.mem_insert_iff.mp h).elim hwz hwX, hadj⟩)
  have hle : activeOutDegree D X u ≤ activeOutDegree D (insert z X) u + 1 := by
    rw [activeOutDegree_def, activeOutDegree_def]
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le z _)
  omega

end ActiveEdgeAndDegreeBridges

section BoundedDegreeRatioBounds

variable {V : Type*} [Fintype V]

private def degThreshold (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  (G.degree u + 3) / 4

private noncomputable def vertexCredit (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Set V)
    (u : V) : ℕ :=
  Y.indicator (fun x ↦ activeOutDegree G.toDigraph Y x + 1 - degThreshold G x) u

private noncomputable def stageBuffer (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (Y : Set V) : ℕ :=
  min ((d + 1) / 2) (Finset.univ.sup (vertexCredit G Y))

private noncomputable def degreeRatioPotential (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (c : ℝ) (Y : Set V) : ℝ :=
  6 * c * (Fintype.card V : ℝ) * ((Yᶜ).ncard : ℝ) -
    2 * c * (Fintype.card V : ℝ) * (stageBuffer G d Y : ℝ)

private lemma drift_step_of_uniform_drop {D : Digraph V} {Φ : Set V → ℝ} {Y : Set V} {Δ : ℝ}
    (hdrop : ∀ z : V, z ∉ Y → Δ ≤ Φ Y - Φ (insert z Y))
    (hgain : 1 ≤ continuousGainProb D Y * Δ) :
    1 + ∑ z : V, continuousExpandProb D Y z * Φ (insert z Y) ≤ continuousGainProb D Y * Φ Y := by
  have hsum : continuousGainProb D Y * Δ ≤
      ∑ z : V, continuousExpandProb D Y z * (Φ Y - Φ (insert z Y)) := by
    rw [continuousGainProb_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : z ∈ Y
    · simp [continuousExpandProb_of_mem hz]
    · exact mul_le_mul_of_nonneg_left (hdrop z hz) (continuousExpandProb_nonneg D Y z)
  have hident : ∑ z : V, continuousExpandProb D Y z * (Φ Y - Φ (insert z Y)) =
      continuousGainProb D Y * Φ Y -
        ∑ z : V, continuousExpandProb D Y z * Φ (insert z Y) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← continuousGainProb_def]
  linarith

private lemma degreeRatioPotential_univ {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hmin : ∀ u : V, d ≤ G.degree u) (c : ℝ) :
    degreeRatioPotential G d c Set.univ = 0 := by
  have hcred : ∀ u : V, vertexCredit G Set.univ u = 0 := fun u ↦ by
    have h0 : activeOutDegree G.toDigraph Set.univ u = 0 := by
      rw [activeOutDegree_def]; convert Set.ncard_empty V; ext w; simp
    have hthr : 1 ≤ degThreshold G u := by dsimp only [degThreshold]; have := hmin u; omega
    simp only [vertexCredit, Set.indicator_of_mem (Set.mem_univ u), h0]; omega
  have hsup : Finset.univ.sup (vertexCredit G Set.univ) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ ↦ (hcred u).le)
  simp [degreeRatioPotential, stageBuffer, hsup]

private lemma degreeRatioPotential_sub_insert {G : SimpleGraph V} [DecidableRel G.Adj] (d : ℕ)
    (c : ℝ) {Y : Set V} {z : V} (hz : z ∉ Y) :
    degreeRatioPotential G d c Y - degreeRatioPotential G d c (insert z Y) =
      c * (Fintype.card V : ℝ) *
        (6 + 2 * ((stageBuffer G d (insert z Y) : ℝ) - (stageBuffer G d Y : ℝ))) := by
  have hcast : ((((insert z Y)ᶜ).ncard + 1 : ℕ) : ℝ) = ((Yᶜ).ncard : ℝ) := by
    exact_mod_cast ncard_compl_insert_add_one hz
  have hc : (((insert z Y)ᶜ).ncard : ℝ) = ((Yᶜ).ncard : ℝ) - 1 := by push_cast at hcast; linarith
  dsimp only [degreeRatioPotential]; rw [hc]; ring

private lemma stageBuffer_le_insert_add_one (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (Y : Set V) (z : V) :
    stageBuffer G d Y ≤ stageBuffer G d (insert z Y) + 1 := by
  have hcred : ∀ u : V, vertexCredit G Y u ≤ vertexCredit G (insert z Y) u + 1 := fun u ↦ by
    by_cases hu : u ∈ Y
    · simp only [vertexCredit, Set.indicator_of_mem hu,
        Set.indicator_of_mem (Set.mem_insert_of_mem z hu)]
      have := activeOutDegree_sub_one_le_insert G.toDigraph Y z u; omega
    · simp [vertexCredit, Set.indicator_of_notMem hu]
  have hsup : Finset.univ.sup (vertexCredit G Y) ≤
      Finset.univ.sup (vertexCredit G (insert z Y)) + 1 :=
    Finset.sup_le fun u _ ↦ (hcred u).trans (Nat.add_le_add_right
      (Finset.le_sup (f := vertexCredit G (insert z Y)) (Finset.mem_univ u)) 1)
  dsimp only [stageBuffer]; omega

private lemma step_of_stageBuffer_pos {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {c : ℝ}
    {Y : Set V} (hd : 1 ≤ d) (hmin : ∀ u : V, d ≤ G.degree u) (hc : 1 ≤ c)
    (hbuf : 1 ≤ stageBuffer G d Y) :
    1 + ∑ z : V, continuousExpandProb G.toDigraph Y z *
          degreeRatioPotential G d c (insert z Y) ≤
      continuousGainProb G.toDigraph Y * degreeRatioPotential G d c Y := by
  have hex : ∃ u : V, 1 ≤ vertexCredit G Y u := by
    by_contra! hall
    have h0 : Finset.univ.sup (vertexCredit G Y) ≤ 0 :=
      Finset.sup_le fun u _ ↦ (Nat.lt_one_iff.mp (hall u)).le
    have : stageBuffer G d Y ≤ 0 := (min_le_right _ _).trans h0
    omega
  obtain ⟨u, hu_cred⟩ := hex
  have huY : u ∈ Y := by
    by_contra hu; simp [vertexCredit, Set.indicator_of_notMem hu] at hu_cred
  have : Nonempty V := ⟨u⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg_le : (G.degree u : ℝ) ≤ 4 * (activeOutDegree G.toDigraph Y u : ℝ) := by
    simp only [vertexCredit, Set.indicator_of_mem huY, degThreshold] at hu_cred
    exact_mod_cast (by omega : G.degree u ≤ 4 * activeOutDegree G.toDigraph Y u)
  have hdeg_pos : (0 : ℝ) < G.degree u := by exact_mod_cast hd.trans (hmin u)
  have hquarter : (4 : ℝ)⁻¹ ≤ (activeOutDegree G.toDigraph Y u : ℝ) / (G.degree u : ℝ) := by
    rw [le_div_iff₀ hdeg_pos]; linarith
  have hgain_lb : (Fintype.card V : ℝ)⁻¹ * (4 : ℝ)⁻¹ ≤ continuousGainProb G.toDigraph Y := by
    rw [continuousGainProb_eq_sum_activeOutDegree]
    refine mul_le_mul_of_nonneg_left (hquarter.trans ?_) (by positivity)
    simpa [Set.indicator_of_mem huY, toDigraph_outDegree_eq_degree] using Finset.single_le_sum
      (f := fun x : V ↦ Y.indicator
        (fun x ↦ (activeOutDegree G.toDigraph Y x : ℝ) / (G.toDigraph.outDegree x : ℝ)) x)
      (fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x) (Finset.mem_univ u)
  refine drift_step_of_uniform_drop (Δ := 4 * (Fintype.card V : ℝ)) (fun z hz ↦ ?_) ?_
  · rw [degreeRatioPotential_sub_insert d c hz]
    have hstep : (stageBuffer G d Y : ℝ) ≤ (stageBuffer G d (insert z Y) : ℝ) + 1 := by
      exact_mod_cast stageBuffer_le_insert_add_one G d Y z
    have hcn_ge : (Fintype.card V : ℝ) ≤ c * (Fintype.card V : ℝ) :=
      le_mul_of_one_le_left hn_pos.le hc
    nlinarith [hn_pos.le.trans hcn_ge]
  · have hmul := mul_le_mul_of_nonneg_right hgain_lb
      (show 0 ≤ 4 * (Fintype.card V : ℝ) by positivity)
    have h1 : (Fintype.card V : ℝ)⁻¹ * (4 : ℝ)⁻¹ * (4 * (Fintype.card V : ℝ)) = 1 := by
      field_simp [hn_pos.ne']
    linarith

private lemma step_of_large_activeEdgeCount {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {c : ℝ} {Y : Set V} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hmax : ∀ u : V, (G.degree u : ℝ) ≤ c * (d : ℝ)) (hstart : IsStartingState G.toDigraph Y)
    (hne : Y ≠ Set.univ) (hbuf0 : stageBuffer G d Y = 0)
    (hlarge : d ≤ 4 * activeEdgeCount G.toDigraph Y) :
    1 + ∑ z : V, continuousExpandProb G.toDigraph Y z *
          degreeRatioPotential G d c (insert z Y) ≤
      continuousGainProb G.toDigraph Y * degreeRatioPotential G d c Y := by
  obtain ⟨u₀, _, _⟩ := hstart.exists_isActiveEdge hne
  have : Nonempty V := ⟨u₀⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgain_lb := div_card_mul_max_le_continuousGainProb (D := G.toDigraph) (M := Y)
    (fun u _ ↦ by simpa [toDigraph_outDegree_eq_degree] using hmax u) (by positivity)
  refine drift_step_of_uniform_drop (Δ := 4 * (c * (Fintype.card V : ℝ))) (fun z hz ↦ ?_) ?_
  · rw [degreeRatioPotential_sub_insert d c hz, hbuf0, Nat.cast_zero, sub_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) (stageBuffer G d (insert z Y)),
      show 0 ≤ c * (Fintype.card V : ℝ) by positivity]
  · have hmul := mul_le_mul_of_nonneg_right hgain_lb
      (show 0 ≤ 4 * (c * (Fintype.card V : ℝ)) by positivity)
    have hcast : (d : ℝ) ≤ 4 * (activeEdgeCount G.toDigraph Y : ℝ) := by exact_mod_cast hlarge
    have heq : (activeEdgeCount G.toDigraph Y : ℝ) /
        ((Fintype.card V : ℝ) * (c * (d : ℝ))) * (4 * (c * (Fintype.card V : ℝ))) =
      4 * (activeEdgeCount G.toDigraph Y : ℝ) / (d : ℝ) := by
      field_simp [hn_pos.ne', hd_pos.ne', (zero_lt_one.trans_le hc).ne']
    have hratio : 1 ≤ 4 * (activeEdgeCount G.toDigraph Y : ℝ) / (d : ℝ) :=
      (one_le_div hd_pos).mpr hcast
    linarith

private lemma step_of_small_activeEdgeCount {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {c : ℝ} {Y : Set V} (hd : 1 ≤ d) (hmin : ∀ u : V, d ≤ G.degree u) (hc : 1 ≤ c)
    (hmax : ∀ u : V, (G.degree u : ℝ) ≤ c * (d : ℝ)) (hstart : IsStartingState G.toDigraph Y)
    (hne : Y ≠ Set.univ) (hbuf0 : stageBuffer G d Y = 0)
    (hsmall : 4 * activeEdgeCount G.toDigraph Y < d) :
    1 + ∑ z : V, continuousExpandProb G.toDigraph Y z *
          degreeRatioPotential G d c (insert z Y) ≤
      continuousGainProb G.toDigraph Y * degreeRatioPotential G d c Y := by
  obtain ⟨u₀, w₀, he₀⟩ := hstart.exists_isActiveEdge hne
  have : Nonempty V := ⟨u₀⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have he_pos : 1 ≤ activeEdgeCount G.toDigraph Y := by
    rw [activeEdgeCount_def]
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      ⟨(u₀, w₀), mem_activeEdgeSet_iff.mpr (isActiveEdge_iff.mp he₀)⟩
  have hgain_lb := div_card_mul_max_le_continuousGainProb (D := G.toDigraph) (M := Y)
    (fun u _ ↦ by simpa [toDigraph_outDegree_eq_degree] using hmax u) (by positivity)
  refine drift_step_of_uniform_drop (Δ := (c * (Fintype.card V : ℝ)) * (d : ℝ)) (fun z hz ↦ ?_) ?_
  · have hk_le := ncard_inter_neighborSet_le_activeEdgeCount G hz
    have hpart := activeOutDegree_toDigraph_insert_add_ncard_inter G Y z
    have hcred_z : (d + 1) / 2 ≤ vertexCredit G (insert z Y) z := by
      simp only [vertexCredit, Set.indicator_of_mem (Set.mem_insert z Y), degThreshold]
      have := hmin z; omega
    have hbuf_ins : stageBuffer G d (insert z Y) = (d + 1) / 2 :=
      min_eq_left (hcred_z.trans
        (Finset.le_sup (f := vertexCredit G (insert z Y)) (Finset.mem_univ z)))
    have hm_ge : (d : ℝ) ≤ 2 * (((d + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : d ≤ 2 * ((d + 1) / 2))
    rw [degreeRatioPotential_sub_insert d c hz, hbuf0, hbuf_ins, Nat.cast_zero, sub_zero]
    nlinarith [show 0 ≤ c * (Fintype.card V : ℝ) by positivity]
  · have hmul := mul_le_mul_of_nonneg_right hgain_lb
      (show 0 ≤ (c * (Fintype.card V : ℝ)) * (d : ℝ) by positivity)
    have he_cast : (1 : ℝ) ≤ activeEdgeCount G.toDigraph Y := by exact_mod_cast he_pos
    have heq : (activeEdgeCount G.toDigraph Y : ℝ) /
        ((Fintype.card V : ℝ) * (c * (d : ℝ))) * ((c * (Fintype.card V : ℝ)) * (d : ℝ)) =
      activeEdgeCount G.toDigraph Y := by field_simp [hn_pos.ne', hd_pos.ne', hc_pos.ne']
    linarith

/-- **Colonization time from any starting set under bounded degree ratio.** If `G` is an undirected
graph whose vertex degrees lie in `[d, c · d]` with `c ≥ 1`, then from any starting mutant set `M`
the expected continuous colonization time satisfies `T(G, M) ≤ 6 · c · |V| · |Mᶜ|`. -/
theorem colonizationTimeFrom_toDigraph_le_of_degree_bounds {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Set V} {d : ℕ} {c : ℝ}
    (hstart : IsStartingState G.toDigraph M) (hmin : ∀ u : V, d ≤ G.degree u) (hc : 1 ≤ c)
    (hmax : ∀ u : V, (G.degree u : ℝ) ≤ c * (d : ℝ)) :
    colonizationTimeFrom G.toDigraph M ≤
      6 * c * (Fintype.card V : ℝ) * ((Mᶜ).ncard : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hM : M = Set.univ
    · subst hM; simp
    · obtain ⟨u, _, he⟩ := hstart.exists_isActiveEdge hM
      have hdeg_pos : (1 : ℝ) ≤ G.degree u := by
        exact_mod_cast (isActiveEdge_iff.mp he).2.2.degree_pos_left
      linarith [show (G.degree u : ℝ) ≤ 0 by simpa using hmax u]
  · rw [colonizationTimeFrom_eq_hittingTimeFrom]
    have hle := hittingTimeFrom_le_of_step (B := {Set.univ}) (I := Set.univ)
      (Φ := degreeRatioPotential G d c) rfl hstart trivial
      (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun _ _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB, degreeRatioPotential_univ hd hmin c])
      (fun Y _ hsub hYB ↦ by
        have hY_ne : Y ≠ Set.univ := Set.mem_singleton_iff.not.mp hYB
        have hY_start : IsStartingState G.toDigraph Y := hstart.mono hsub
        rcases Nat.eq_zero_or_pos (stageBuffer G d Y) with hbuf0 | hbuf_pos
        · rcases le_or_gt d (4 * activeEdgeCount G.toDigraph Y) with hlarge | hsmall
          · exact step_of_large_activeEdgeCount hd hc hmax hY_start hY_ne hbuf0 hlarge
          · exact step_of_small_activeEdgeCount hd hmin hc hmax hY_start hY_ne hbuf0 hsmall
        · exact step_of_stageBuffer_pos hd hmin hc hbuf_pos)
    have hbuf_nn : 0 ≤ 2 * c * (Fintype.card V : ℝ) * (stageBuffer G d M : ℝ) := by positivity
    dsimp only [degreeRatioPotential] at hle; linarith

private lemma ncard_compl_singleton_cast (v : V) :
    ((({v} : Set V)ᶜ).ncard : ℝ) = (Fintype.card V : ℝ) - 1 := by
  have : Nonempty V := ⟨v⟩
  have hstep := ncard_compl_insert_add_one (M := (∅ : Set V)) (w := v) (Set.notMem_empty v)
  rw [show insert v (∅ : Set V) = {v} by simp, Set.compl_empty, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hstep
  have hcast : (((({v} : Set V)ᶜ).ncard + 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hstep
  push_cast at hcast; linarith

/-- **Pointwise quadratic bound for connected undirected graphs with bounded degree ratio**:
if `G` is connected and every vertex degree lies in `[d, c · d]` with `c ≥ 1`, then for every
initial mutant vertex `v`, `T(G, v) ≤ 6 · c · n · (n - 1)`. -/
theorem colonizationTime_toDigraph_le_of_degree_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {c : ℝ} (hconn : G.Connected) (hmin : ∀ u : V, d ≤ G.degree u) (hc : 1 ≤ c)
    (hmax : ∀ u : V, (G.degree u : ℝ) ≤ c * (d : ℝ)) (v : V) :
    colonizationTime G.toDigraph v ≤
      6 * c * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rw [colonizationTime_def, ← ncard_compl_singleton_cast v]
  exact colonizationTimeFrom_toDigraph_le_of_degree_bounds
    (isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v)) hmin hc hmax

/-- **Worst-case quadratic bound for connected undirected graphs with bounded degree ratio**:
`T(G) ≤ 6 · c · n · (n - 1)`. -/
theorem maxColonizationTime_toDigraph_le_of_degree_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {c : ℝ} (hconn : G.Connected) (hmin : ∀ u : V, d ≤ G.degree u) (hc : 1 ≤ c)
    (hmax : ∀ u : V, (G.degree u : ℝ) ≤ c * (d : ℝ)) :
    maxColonizationTime G.toDigraph ≤
      6 * c * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hv₀ : IsStartingState G.toDigraph {v₀} :=
    isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v₀)
  rw [maxColonizationTime_def]
  refine csSup_le ⟨colonizationTime G.toDigraph v₀, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  exact colonizationTime_toDigraph_le_of_degree_bounds hconn hmin hc hmax v

/-- **Pointwise quadratic bound in terms of `G.minDegree` and `G.maxDegree`**
(Theorem 5, `arxiv.tex:L804-806`): if `G` is connected, `c ≥ 1`, and
`G.maxDegree ≤ c · G.minDegree`, then `T(G, v) ≤ 6 · c · n · (n - 1)`. -/
theorem colonizationTime_toDigraph_le_of_maxDegree_le_mul_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hconn : G.Connected) (hc : 1 ≤ c)
    (hdeg : (G.maxDegree : ℝ) ≤ c * (G.minDegree : ℝ)) (v : V) :
    colonizationTime G.toDigraph v ≤
      6 * c * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
  colonizationTime_toDigraph_le_of_degree_bounds hconn G.minDegree_le_degree hc
    (fun u ↦ (Nat.cast_le.mpr (G.degree_le_maxDegree u)).trans hdeg) v

/-- **Worst-case quadratic bound in terms of `G.minDegree` and `G.maxDegree`**
(Theorem 5, `arxiv.tex:L804-806`): if `G` is connected, `c ≥ 1`, and
`G.maxDegree ≤ c · G.minDegree`, then `T(G) ≤ 6 · c · n · (n - 1)`. -/
theorem maxColonizationTime_toDigraph_le_of_maxDegree_le_mul_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : ℝ} (hconn : G.Connected) (hc : 1 ≤ c)
    (hdeg : (G.maxDegree : ℝ) ≤ c * (G.minDegree : ℝ)) :
    maxColonizationTime G.toDigraph ≤
      6 * c * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) :=
  maxColonizationTime_toDigraph_le_of_degree_bounds hconn G.minDegree_le_degree hc
    (fun u ↦ (Nat.cast_le.mpr (G.degree_le_maxDegree u)).trans hdeg)

end BoundedDegreeRatioBounds

section RegularGraphBounds

variable {V : Type*} [Fintype V]

/-- **Colonization time from any starting set on a `d`-regular undirected graph**
(`\label{thm:regular}`, `arxiv.tex:L396-397`):
`T(G, M) ≤ 6 · |V| · |Mᶜ|`, uniformly in the regularity degree `d : ℕ`. -/
theorem colonizationTimeFrom_toDigraph_le_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Set V} {d : ℕ} (hstart : IsStartingState G.toDigraph M)
    (hreg : G.IsRegularOfDegree d) :
    colonizationTimeFrom G.toDigraph M ≤
      6 * (Fintype.card V : ℝ) * ((Mᶜ).ncard : ℝ) := by
  simpa using colonizationTimeFrom_toDigraph_le_of_degree_bounds (c := 1) hstart
    (fun u ↦ (hreg u).ge) le_rfl (fun u ↦ by simp [hreg u])

/-- **Pointwise quadratic bound for `d`-regular connected undirected graphs**
(`\label{thm:regular}`, `arxiv.tex:L396-397`): for any `d : ℕ` and any vertex `v` of a connected
`d`-regular graph `G`, `T(G, v) ≤ 6 · n · (n - 1)`. -/
theorem colonizationTime_toDigraph_le_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (v : V) :
    colonizationTime G.toDigraph v ≤
      6 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  simpa using colonizationTime_toDigraph_le_of_degree_bounds (c := 1) hconn
    (fun u ↦ (hreg u).ge) le_rfl (fun u ↦ by simp [hreg u]) v

/-- **Worst-case quadratic bound for `d`-regular connected undirected graphs**
(`\label{thm:regular}`, `arxiv.tex:L396-397`): for any `d : ℕ`, `T(G) ≤ 6 · n · (n - 1)`, with
constant `6` independent of `d`. -/
theorem maxColonizationTime_toDigraph_le_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) :
    maxColonizationTime G.toDigraph ≤
      6 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  simpa using maxColonizationTime_toDigraph_le_of_degree_bounds (c := 1) hconn
    (fun u ↦ (hreg u).ge) le_rfl (fun u ↦ by simp [hreg u])

/-- **Real-time bound for `d`-regular connected undirected graphs** (`arxiv.tex:L492`): for any
`d : ℕ` and vertex `v`, `R(G, v) ≤ 6 · (n - 1)`, uniformly in `d`. -/
theorem realTime_toDigraph_le_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (v : V) :
    realTime G.toDigraph v ≤ 6 * ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := ⟨v⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hv := isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v)
  have hcol := colonizationTime_toDigraph_le_of_isRegularOfDegree hconn hreg v
  rw [colonizationTime_eq_card_mul_realTime hv] at hcol
  have hrhs : (Fintype.card V : ℝ) * (6 * ((Fintype.card V : ℝ) - 1)) =
      6 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by ring
  exact le_of_mul_le_mul_left (hcol.trans_eq hrhs.symm) hn_pos

end RegularGraphBounds

section SequenceAsymptotics

private lemma maxColonizationTime_toDigraph_nonneg_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) : 0 ≤ maxColonizationTime G.toDigraph := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hv₀ := isStartingState_toDigraph_of_connected hconn (Set.singleton_nonempty v₀)
  have hnn : 0 ≤ colonizationTime G.toDigraph v₀ := by
    rw [colonizationTime_def]; exact colonizationTimeFrom_nonneg _ _
  rw [maxColonizationTime_def]
  exact hnn.trans (le_csSup (Set.toFinite _).bddAbove ⟨v₀, hv₀, rfl⟩)

/-- **Sequence asymptotic `T(G_k) = O(|V_k|²)` under bounded degree ratio**
(Theorem 5, `arxiv.tex:L804-806`): for any sequence of connected finite simple graphs `G k`
satisfying `(G k).maxDegree ≤ c · (G k).minDegree` with a uniform constant `c ≥ 1`, the worst-case
colonization time grows as `O(|V_k|²)`. -/
theorem maxColonizationTime_toDigraph_isBigO_sq_of_degree_ratio {V : ℕ → Type*}
    [∀ k, Fintype (V k)] (G : ∀ k : ℕ, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj] {c : ℝ}
    (hconn : ∀ k, (G k).Connected) (hc : 1 ≤ c)
    (hdeg : ∀ k, ((G k).maxDegree : ℝ) ≤ c * ((G k).minDegree : ℝ)) :
    (fun k ↦ maxColonizationTime (G k).toDigraph) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ 2) := by
  refine IsBigO.of_bound (6 * c) (Eventually.of_forall fun k ↦ ?_)
  have hnn := maxColonizationTime_toDigraph_nonneg_of_connected (hconn k)
  have hle := maxColonizationTime_toDigraph_le_of_maxDegree_le_mul_minDegree (hconn k) hc (hdeg k)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (V k))]

/-- **Sequence asymptotic `T(G_k) = O(|V_k|²)` for regular undirected graphs**
(`\label{thm:regular}`, `arxiv.tex:L396-397`, `arxiv.tex:L750-792`): for any sequence of connected
`d_k`-regular finite simple graphs `G k` (where `d_k` may depend arbitrarily on `k`),
`T(G_k) = O(|V_k|²)`. -/
theorem maxColonizationTime_toDigraph_isBigO_sq_of_isRegular {V : ℕ → Type*}
    [∀ k, Fintype (V k)] (G : ∀ k : ℕ, SimpleGraph (V k)) [∀ k, DecidableRel (G k).Adj]
    (d : ℕ → ℕ) (hconn : ∀ k, (G k).Connected)
    (hreg : ∀ k, (G k).IsRegularOfDegree (d k)) :
    (fun k ↦ maxColonizationTime (G k).toDigraph) =O[Filter.atTop]
      (fun k ↦ (Fintype.card (V k) : ℝ) ^ 2) := by
  refine maxColonizationTime_toDigraph_isBigO_sq_of_degree_ratio G (c := 1) hconn le_rfl fun k ↦ ?_
  have : Nonempty (V k) := (hconn k).nonempty
  rw [(hreg k).maxDegree_eq, one_mul]
  exact_mod_cast (G k).le_minDegree_of_forall_le_degree (d k) fun v ↦ (hreg k v).ge

end SequenceAsymptotics

end Papers.arxiv_2410_09476
