module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Melent'ev, "Search for shortest paths
   based on a projective description of unweighted graphs", arXiv:2410.18772,
   https://arxiv.org/abs/2410.18772, DOI: https://doi.org/10.1134/S1995080225610161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2410_18772.Projection

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Refined Projection Algorithm, Shortest-Path Reconstruction, and Demo Graph Verification

This module verifies Section 3.1, Section 3.2, and the 8-vertex mixed graph demonstration
(Fig. 1, Tables 1, 4, and 5) of `arXiv:2410.18772`:

* **Section 3.1 correctness** (`mem_refineIter_frontier_iff`, `mem_refineIter_visited_iff`,
  `mem_refineIter_predRow_iff`, `mem_refinedPredRow_iff`): after `k` steps, the frontier $V_k$
  contains vertices at distance `k`, the blocked-column set $V_A$ contains vertices at distance
  `≤ k`, the forbidden path set $R_{u-x}$ is automatically a subset of $V_A$
  (`forbidden_path_subset_visited`), vertex completeness $|V_A| = |V|$ holds iff
  $\varepsilon(u) \le k$ (`refineIter_visited_card_eq_iff`), and the final row $B(u)$ holds
  precisely the shortest-path predecessors of every reachable vertex.
* **Section 3.2 reconstruction** (`isReconstructedPath_iff_isShortestPath`,
  `sdsp_reconstruction_via_inverse_projection`, `apsp_reconstruction_via_shortestPathMatrix`,
  `extractShortestPath_correct`): backward selection from $B(u)$ (resp. $B_{G^{\mathrm{rev}}}(u)$,
  $\mathrm{SPM}(G)$) recovers precisely all shortest paths for SPSP, SSSP, SDSP, and APSP, and
  deterministic single-path extraction runs in exact step count `dist G u v`.
* **Worked 8-vertex mixed graph** (`demoGraph`, Tables 1, 4, and 5): verified loopless, genuinely
  mixed (both undirected edges and directed arcs), strongly connected, matching Table 4 (`P'(4)`),
  all 64 entries of Table 5 (SPM), and the Section 3.2 shortest-path set
  `(4-5)_δ = {(4,1,2,8,5), (4,3,2,8,5)}`.
-/

public section

namespace Papers.arxiv_2410_18772

section RefinedAlgorithmCorrectness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Joint loop invariant of the §3.1 level-by-level refined projection algorithm
(`paper.md:160-163`). -/
theorem refineIter_invariant (G : Digraph V) [DecidableRel G.Adj] (u : V) (k : ℕ) :
    (∀ v, v ∈ (refineIter G u k).frontier ↔ edist G u v = k) ∧
    (∀ v, v ∈ (refineIter G u k).visited ↔ edist G u v ≤ k) ∧
    (∀ v x, x ∈ (refineIter G u k).predRow v ↔
      edist G u v ≤ k ∧ G.Adj x v ∧ edist G u v = edist G u x + 1) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [refineIter_zero, refineInit_frontier, Finset.mem_singleton, Nat.cast_zero,
        edist_eq_zero_iff, eq_comm]
    · intro v
      rw [refineIter_zero, refineInit_visited, Finset.mem_singleton, Nat.cast_zero,
        le_zero_iff, edist_eq_zero_iff, eq_comm]
    · intro v x
      simp only [refineIter_zero, refineInit_predRow, Finset.notMem_empty, Nat.cast_zero,
        le_zero_iff, edist_eq_zero_iff, false_iff, not_and]
      rintro rfl _ hsum
      have h0 : edist G u u = 0 := edist_self G u
      rw [h0] at hsum
      have : (1 : ℕ∞) ≤ edist G u x + 1 := le_add_self
      rw [← hsum] at this
      exact absurd this (by decide)
  | succ k ih =>
    obtain ⟨hfront, hvis, hpred⟩ := ih
    have hnext : ∀ v, v ∈ (refineIter G u (k + 1)).frontier ↔ edist G u v = (k + 1 : ℕ) := by
      intro v
      simp only [refineIter_succ, refineStep_frontier, Finset.mem_biUnion, Finset.mem_sdiff,
        mem_outNeighbors, hfront, hvis]
      constructor
      · rintro ⟨x, hx, hxv, hvnot⟩
        apply le_antisymm
        · calc
            edist G u v ≤ edist G u x + 1 := edist_le_add_one_of_adj G u hxv
            _ = (k : ℕ∞) + 1 := by rw [hx]
            _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
        · cases hd : edist G u v with
          | top => exact le_top
          | coe d =>
            rw [hd] at hvnot
            have hlt : k < d := by
              by_contra hle
              exact hvnot (by exact_mod_cast Nat.le_of_not_lt hle)
            exact_mod_cast hlt
      · intro hdv
        obtain ⟨x, hxv, hdx⟩ := exists_pred_of_edist_eq_succ hdv
        refine ⟨x, hdx, hxv, ?_⟩
        rw [hdv]
        intro hle
        have hnat : k + 1 ≤ k := by exact_mod_cast hle
        omega
    refine ⟨hnext, ?_, ?_⟩
    · intro v
      rw [refineIter_succ, refineStep_visited, Finset.mem_union, hvis]
      have hnf : v ∈ (refineIter G u (k + 1)).frontier ↔ edist G u v = (k + 1 : ℕ) := hnext v
      rw [refineIter_succ, refineStep_frontier] at hnf
      rw [hnf]
      constructor
      · rintro (hle | heq)
        · exact hle.trans (by exact_mod_cast Nat.le_succ k)
        · exact le_of_eq heq
      · intro hle
        cases hd : edist G u v with
        | top =>
          rw [hd] at hle
          exact False.elim ((ENat.natCast_ne_top (k + 1)) (top_unique hle))
        | coe d =>
          rw [hd] at hle
          have hdle : d ≤ k + 1 := by exact_mod_cast hle
          rcases Nat.lt_or_eq_of_le hdle with hlt | rfl
          · exact Or.inl (by exact_mod_cast Nat.le_of_lt_succ hlt)
          · exact Or.inr rfl
    · intro v x
      have hstep :
          x ∈ (refineIter G u (k + 1)).predRow v ↔
            x ∈ (if v ∈ (refineIter G u (k + 1)).frontier then
              (refineIter G u k).frontier.filter (fun z ↦ G.Adj z v)
            else (refineIter G u k).predRow v) := by
        simp only [refineIter_succ, refineStep_predRow, refineStep_frontier]
      rw [hstep]
      by_cases hvf : v ∈ (refineIter G u (k + 1)).frontier
      · have hdv : edist G u v = (k + 1 : ℕ) := (hnext v).mp hvf
        simp only [hvf, ↓reduceIte, Finset.mem_filter, hfront]
        constructor
        · rintro ⟨hdx, hxv⟩
          refine ⟨le_of_eq hdv, hxv, ?_⟩
          rw [hdv, hdx]
          push_cast
          rfl
        · rintro ⟨_, hxv, hsum⟩
          refine ⟨?_, hxv⟩
          rw [hdv] at hsum
          cases hx : edist G u x with
          | top =>
            rw [hx, top_add] at hsum
            exact False.elim (ENat.natCast_ne_top (k + 1) hsum)
          | coe d =>
            rw [hx] at hsum
            have hnat : k + 1 = d + 1 := by
              have : ((k + 1 : ℕ) : ℕ∞) = ((d + 1 : ℕ) : ℕ∞) := by
                simpa [Nat.cast_add] using hsum
              exact_mod_cast this
            exact_mod_cast (show d = k by omega)
      · have hdv_ne : edist G u v ≠ (k + 1 : ℕ) := fun h ↦ hvf ((hnext v).mpr h)
        simp only [hvf, ↓reduceIte, hpred]
        constructor
        · rintro ⟨hle, hxv, hsum⟩
          exact ⟨hle.trans (by exact_mod_cast Nat.le_succ k), hxv, hsum⟩
        · rintro ⟨hle, hxv, hsum⟩
          refine ⟨?_, hxv, hsum⟩
          cases hd : edist G u v with
          | top =>
            rw [hd] at hle
            exact False.elim (ENat.natCast_ne_top (k + 1) (top_unique hle))
          | coe d =>
            rw [hd] at hle hdv_ne
            have hdle : d ≤ k + 1 := by exact_mod_cast hle
            have hdne : d ≠ k + 1 := fun heq ↦ hdv_ne (by exact_mod_cast heq)
            exact_mod_cast (show d ≤ k by omega)

/-- The `k`-th frontier $V_k$ consists precisely of vertices at distance `k` from `u`. -/
theorem mem_refineIter_frontier_iff (G : Digraph V) [DecidableRel G.Adj] (u : V) (k : ℕ) (v : V) :
    v ∈ (refineIter G u k).frontier ↔ edist G u v = k :=
  (refineIter_invariant G u k).1 v

/-- The blocked-column set $V_A$ after `k` steps consists of vertices at distance `≤ k` from `u`.
-/
theorem mem_refineIter_visited_iff (G : Digraph V) [DecidableRel G.Adj] (u : V) (k : ℕ) (v : V) :
    v ∈ (refineIter G u k).visited ↔ edist G u v ≤ k :=
  (refineIter_invariant G u k).2.1 v

/-- After `k` steps, cell $b_v$ holds all shortest-path predecessors of `v` when `edist u v ≤ k`.
-/
theorem mem_refineIter_predRow_iff (G : Digraph V) [DecidableRel G.Adj] (u : V) (k : ℕ)
    (v x : V) :
    x ∈ (refineIter G u k).predRow v ↔
      edist G u v ≤ k ∧ G.Adj x v ∧ edist G u v = edist G u x + 1 :=
  (refineIter_invariant G u k).2.2 v x

/-- **Forbidden-path redundancy (§3.1, `paper.md:162`)**:
for any refined path `p` at level `k` ending at `x`, every vertex on `p` (i.e. $R_{u-x}$) already
belongs to the blocked-column set $V_A^{(k)}$, so `(N(x) \ V_A) \ R_{u-x} = N(x) \ V_A`. -/
theorem forbidden_path_subset_visited (G : Digraph V) [DecidableRel G.Adj] {u : V} {k : ℕ}
    {p : List V} (hp : p ∈ refinedProjLevelSet G u k) :
    p.toFinset ⊆ (refineIter G u k).visited ∧
      ∀ x : V, (outNeighbors G x \ (refineIter G u k).visited) \ p.toFinset =
        outNeighbors G x \ (refineIter G u k).visited := by
  obtain ⟨hmem, hmin⟩ := mem_refinedProjLevelSet_iff.mp hp
  have hlen := (mem_projLevelSet_iff.mp hmem).2.1
  have hsub : p.toFinset ⊆ (refineIter G u k).visited := by
    intro w hw
    rw [List.mem_toFinset] at hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [mem_refineIter_visited_iff, hmin i hi]
    exact_mod_cast (show i ≤ k by omega)
  refine ⟨hsub, fun x ↦ ?_⟩
  ext y
  simp only [Finset.mem_sdiff]
  exact ⟨fun ⟨h1, _⟩ ↦ h1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, fun hy ↦ h2 (hsub hy)⟩⟩

/-- **Vertex-completeness termination criterion (§3.1, `paper.md:161-162`)**:
the blocked-column count satisfies `|V_A| = |V|` after `k` steps iff `outEccentricity G u ≤ k`
(equivalently, the `k`-level projection `P_k(u)` is vertex-complete). -/
theorem refineIter_visited_card_eq_iff (G : Digraph V) [DecidableRel G.Adj] (u : V) (k : ℕ) :
    (refineIter G u k).visited.card = Fintype.card V ↔ outEccentricity G u ≤ k := by
  rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall, outEccentricity_eq_iSup, iSup_le_iff]
  simp only [mem_refineIter_visited_iff]

/-- **Stabilization after `|V| - 1` steps**: for all `k ≥ |V| - 1`, `visited` and `predRow`
match the final refined projection row `refinedPredRow G u`. -/
theorem refineIter_stabilizes (G : Digraph V) [DecidableRel G.Adj] (u : V) {k : ℕ}
    (hk : Fintype.card V - 1 ≤ k) :
    (refineIter G u k).visited = (refineIter G u (Fintype.card V - 1)).visited ∧
    (refineIter G u k).predRow = refinedPredRow G u := by
  constructor
  · ext v
    simp only [mem_refineIter_visited_iff]
    constructor
    · intro hle
      have hne : edist G u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
      exact edist_le_card_sub_one (edist_ne_top_iff_nonempty.mp hne)
    · intro hle
      exact hle.trans (by exact_mod_cast hk)
  · funext v
    ext x
    change x ∈ (refineIter G u k).predRow v ↔
      x ∈ (refineIter G u (Fintype.card V - 1)).predRow v
    simp only [mem_refineIter_predRow_iff]
    constructor
    · rintro ⟨hle, hxv, hsum⟩
      have hne : edist G u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
      exact ⟨edist_le_card_sub_one (edist_ne_top_iff_nonempty.mp hne), hxv, hsum⟩
    · rintro ⟨hle, hxv, hsum⟩
      exact ⟨hle.trans (by exact_mod_cast hk), hxv, hsum⟩

/-- **Exact characterization of the refined predecessor row $B(u)$ (§3.1, `paper.md:154-168`)**:
`x ∈ refinedPredRow G u v` iff `v` is reachable from `u`, `G.Adj x v`, and
`edist G u v = edist G u x + 1`. -/
theorem mem_refinedPredRow_iff (G : Digraph V) [DecidableRel G.Adj] (u v x : V) :
    x ∈ refinedPredRow G u v ↔
      edist G u v ≠ ⊤ ∧ G.Adj x v ∧ edist G u v = edist G u x + 1 := by
  change x ∈ (refineIter G u (Fintype.card V - 1)).predRow v ↔ _
  rw [mem_refineIter_predRow_iff]
  constructor
  · rintro ⟨hle, hxv, hsum⟩
    exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, hxv, hsum⟩
  · rintro ⟨hne, hxv, hsum⟩
    exact ⟨edist_le_card_sub_one (edist_ne_top_iff_nonempty.mp hne), hxv, hsum⟩

/-- The source cell `B(u)[u]` is always empty (marked `#` in Tables 4 and 5). -/
@[simp]
theorem refinedPredRow_self_eq_empty (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    refinedPredRow G u u = ∅ := by
  ext x
  simp only [mem_refinedPredRow_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ _ hsum
  rw [edist_self] at hsum
  have h1 : (1 : ℕ∞) ≤ edist G u x + 1 := le_add_self
  rw [← hsum] at h1
  exact absurd h1 (by decide)

/-- A cell `B(u)[v]` is nonempty iff `v ≠ u` and `v` is reachable from `u`. -/
theorem refinedPredRow_nonempty_iff (G : Digraph V) [DecidableRel G.Adj] (u v : V) :
    (refinedPredRow G u v).Nonempty ↔ v ≠ u ∧ edist G u v ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hne, _, hsum⟩ := (mem_refinedPredRow_iff G u v x).mp hx
    refine ⟨?_, hne⟩
    rintro rfl
    exact Finset.notMem_empty x (refinedPredRow_self_eq_empty G v ▸ hx)
  · rintro ⟨hvu, hne⟩
    have hcoe : (dist G u v : ℕ∞) = edist G u v := coe_dist_eq_edist hne
    have hpos : 0 < dist G u v := by
      by_contra h0
      have hzero : dist G u v = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero, Nat.cast_zero] at hcoe
      exact hvu (edist_eq_zero_iff.mp hcoe.symm).symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hdv : edist G u v = (k + 1 : ℕ) := by rw [← hcoe, hk]
    obtain ⟨x, hxv, hdx⟩ := exists_pred_of_edist_eq_succ hdv
    refine ⟨x, (mem_refinedPredRow_iff G u v x).mpr ⟨hne, hxv, ?_⟩⟩
    rw [hdv, hdx]
    push_cast
    rfl

end RefinedAlgorithmCorrectness

section PathReconstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem edist_getElem_of_predRow_chain (G : Digraph V) [DecidableRel G.Adj] {u : V}
    {l : List V} (hhead : l.head? = some u)
    (hchain : l.IsChain fun x y ↦ x ∈ refinedPredRow G u y) :
    ∀ (i : ℕ) (hi : i < l.length), edist G u l[i] = i := by
  induction l using List.reverseRecOn with
  | nil => intro i hi; simp at hi
  | append_singleton r y ih =>
    rcases List.eq_nil_or_concat' r with rfl | ⟨r', x, rfl⟩
    · simp only [List.nil_append, List.head?_singleton, Option.some.injEq] at hhead
      subst hhead
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp
    · have hrne : r' ++ [x] ≠ [] := by simp
      have hrhead : (r' ++ [x]).head? = some u := by
        rwa [List.head?_append_of_ne_nil _ hrne] at hhead
      rw [List.isChain_append] at hchain
      have hxy : x ∈ refinedPredRow G u y := hchain.2.2 x (by simp) y (by simp)
      obtain ⟨_, _, hsum⟩ := (mem_refinedPredRow_iff G u y x).mp hxy
      have hih := ih hrhead hchain.1
      intro i hi
      have hrlen : (r' ++ [x]).length = r'.length + 1 := by simp
      by_cases hlt : i < (r' ++ [x]).length
      · rw [List.getElem_append_left hlt]
        exact hih i hlt
      · have hieq : i = (r' ++ [x]).length := by simp at hi; omega
        subst hieq
        have hlast : (r' ++ [x])[r'.length]'(by simp) = x := by simp
        have hxdist : edist G u x = r'.length := by
          rw [← hlast]
          exact hih r'.length (by simp)
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, hsum, hxdist, hrlen]
        push_cast
        rfl

/-- **Exactness of Section 3.2 backward path reconstruction (SSSP & SPSP, `paper.md:201`)**:
a vertex sequence `l` is reconstructed from row $B(u)$ between `u` and `v` iff `l` is a shortest
simple path from `u` to `v` in `G`. -/
theorem isReconstructedPath_iff_isShortestPath (G : Digraph V) [DecidableRel G.Adj]
    (u v : V) (l : List V) :
    IsReconstructedPath (refinedPredRow G u) u v l ↔ IsShortestPath G u v l := by
  constructor
  · intro hrec
    obtain ⟨hu, hv, hch⟩ := isReconstructedPath_iff.mp hrec
    have hlne : l ≠ [] := by intro h; simp [h] at hu
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hlne
    have hdist_elem := edist_getElem_of_predRow_chain G hu hch
    have hch_adj : l.IsChain G.Adj :=
      hch.imp fun _ _ h ↦ ((mem_refinedPredRow_iff G u _ _).mp h).2.1
    have hnd : l.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have h1 := hdist_elem i hi
      have h2 := hdist_elem j hj
      dsimp only at heq
      rw [heq] at h1
      have hcast : (i : ℕ∞) = (j : ℕ∞) := h1.symm.trans h2
      have hnat : i = j := by exact_mod_cast hcast
      exact Fin.ext hnat
    have hlast_elem : l[l.length - 1]'(by omega) = v := by
      rw [List.getLast?_eq_some_getLast hlne, Option.some.injEq] at hv
      simpa [List.getLast_eq_getElem] using hv
    have hed : ((l.length - 1 : ℕ) : ℕ∞) = edist G u v := by
      rw [← hlast_elem]
      exact (hdist_elem (l.length - 1) (by omega)).symm
    exact isShortestPath_iff.mpr ⟨isSimplePath_iff.mpr ⟨hu, hv, hch_adj, hnd⟩, hed⟩
  · intro hshort
    obtain ⟨hsp, _⟩ := isShortestPath_iff.mp hshort
    obtain ⟨hu, hv, hch, _⟩ := isSimplePath_iff.mp hsp
    refine isReconstructedPath_iff.mpr ⟨hu, hv, ?_⟩
    rw [List.isChain_iff_getElem] at hch ⊢
    intro i hi
    have hdi := (bellman_dijkstra_prefix hshort (by omega : i < l.length)).1
    have hdi1 := (bellman_dijkstra_prefix hshort hi).1
    refine (mem_refinedPredRow_iff G u l[i + 1] l[i]).mpr ⟨?_, hch i hi, ?_⟩
    · rw [hdi1]
      exact ENat.natCast_ne_top _
    · rw [hdi, hdi1]
      push_cast
      rfl

/-- **Exactness of SDSP via inverse refined projection (§2, `paper.md:110,124`, §3.2)**:
shortest paths from `v` to destination `u` in `G` correspond via reversal to paths reconstructed
from the inverse projection row `refinedPredRow G.reverse u`. -/
theorem sdsp_reconstruction_via_inverse_projection (G : Digraph V) [DecidableRel G.Adj]
    (u v : V) (l : List V) :
    IsShortestPath G v u l ↔
      IsReconstructedPath (refinedPredRow G.reverse u) u v l.reverse := by
  rw [isReconstructedPath_iff_isShortestPath, isShortestPath_reverse_iff, List.reverse_reverse]

/-- **Exactness of APSP via the Shortest Path Matrix (§3.1 Table 5, §3.2)**:
for every source `u` and target `v`, paths reconstructed from row `u` of `shortestPathMatrix G`
are precisely all shortest paths from `u` to `v`. -/
theorem apsp_reconstruction_via_shortestPathMatrix (G : Digraph V) [DecidableRel G.Adj]
    (u v : V) (l : List V) :
    IsReconstructedPath (shortestPathMatrix G u) u v l ↔ IsShortestPath G u v l :=
  isReconstructedPath_iff_isShortestPath G u v l

/-- Every refined predecessor row `B(u)` admits a deterministic single-predecessor selector
`pred : V → Option V` (§3.2 & §4). -/
theorem exists_isSinglePredSelector (G : Digraph V) [DecidableRel G.Adj] (u : V) :
    ∃ pred : V → Option V, IsSinglePredSelector (refinedPredRow G u) u pred := by
  classical
  let pred : V → Option V := fun v ↦
    if h : (refinedPredRow G u v).Nonempty then some h.choose else none
  refine ⟨pred, isSinglePredSelector_iff.mpr ⟨?_, fun v ↦ ⟨?_, ?_⟩⟩⟩
  · simp [pred]
  · intro hne
    exact ⟨hne.choose, by simp [pred, hne], hne.choose_spec⟩
  · intro hemp
    have hnot : ¬ (refinedPredRow G u v).Nonempty := by simp [hemp]
    simp [pred, hnot]

/-- Correctness and exact step count of fuel-bounded Stage-2 backward path sampling
(`extractPathAux`, `extractPathSteps`). -/
theorem extractPathAux_correct (G : Digraph V) [DecidableRel G.Adj] {u : V}
    {pred : V → Option V} (hpred : IsSinglePredSelector (refinedPredRow G u) u pred)
    {d fuel : ℕ} (hfuel : d ≤ fuel) :
    ∀ v : V, edist G u v = d →
      IsShortestPath G u v (extractPathAux pred fuel v) ∧
        extractPathSteps pred fuel v = d := by
  induction d generalizing fuel with
  | zero =>
    intro v hv
    obtain rfl : u = v := edist_eq_zero_iff.mp hv
    obtain ⟨hnone, _⟩ := isSinglePredSelector_iff.mp hpred
    cases fuel with
    | zero =>
      refine ⟨?_, rfl⟩
      rw [extractPathAux_zero]
      exact (isReconstructedPath_iff_isShortestPath G u u [u]).mp
        (isReconstructedPath_iff.mpr ⟨rfl, rfl, List.isChain_singleton u⟩)
    | succ fuel' =>
      rw [extractPathAux_succ_none hnone, extractPathSteps_succ_none hnone]
      refine ⟨?_, rfl⟩
      exact (isReconstructedPath_iff_isShortestPath G u u [u]).mp
        (isReconstructedPath_iff.mpr ⟨rfl, rfl, List.isChain_singleton u⟩)
  | succ d ih =>
    intro v hv
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hne_top : edist G u v ≠ ⊤ := by rw [hv]; exact ENat.natCast_ne_top _
      have hvu : v ≠ u := by
        rintro rfl
        rw [edist_self] at hv
        have h0 : (0 : ℕ) = d + 1 := by exact_mod_cast hv
        omega
      have hneB : (refinedPredRow G u v).Nonempty :=
        (refinedPredRow_nonempty_iff G u v).mpr ⟨hvu, hne_top⟩
      obtain ⟨p, hp_some, hp_mem⟩ := ((isSinglePredSelector_iff.mp hpred).2 v).1 hneB
      obtain ⟨_, _, hsum⟩ := (mem_refinedPredRow_iff G u v p).mp hp_mem
      have hdp : edist G u p = d := by
        rw [hv] at hsum
        cases hpx : edist G u p with
        | top =>
          rw [hpx, top_add] at hsum
          exact False.elim (ENat.natCast_ne_top (d + 1) hsum)
        | coe m =>
          rw [hpx] at hsum
          have hm : d + 1 = m + 1 := by
            have : ((d + 1 : ℕ) : ℕ∞) = ((m + 1 : ℕ) : ℕ∞) := by
              simpa [Nat.cast_add] using hsum
            exact_mod_cast this
          exact_mod_cast (show m = d by omega)
      obtain ⟨hshort_p, hsteps_p⟩ := ih (by omega : d ≤ fuel') p hdp
      obtain ⟨hp_head, hp_last, hp_ch⟩ :=
        isReconstructedPath_iff.mp ((isReconstructedPath_iff_isShortestPath G u p _).mpr hshort_p)
      rw [extractPathAux_succ_some hp_some, extractPathSteps_succ_some hp_some, hsteps_p]
      refine ⟨(isReconstructedPath_iff_isShortestPath G u v _).mp ?_, rfl⟩
      have hp_ne : extractPathAux pred fuel' p ≠ [] := by intro h; simp [h] at hp_head
      refine isReconstructedPath_iff.mpr ⟨?_, by simp, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hp_ne]
      · rw [List.isChain_append]
        refine ⟨hp_ch, List.isChain_singleton v, ?_⟩
        intro a ha b hb
        rw [hp_last, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        exact hp_mem

/-- **Stage-2 deterministic shortest-path sampling theorem (§3.2 & §4, `paper.md:201,210`)**:
for any reachable target `v` and any single-predecessor selector consistent with $B(u)$,
`extractShortestPath pred v` returns a shortest path from `u` to `v` in exact step count
`dist G u v`. -/
theorem extractShortestPath_correct (G : Digraph V) [DecidableRel G.Adj] {u v : V}
    {pred : V → Option V} (hpred : IsSinglePredSelector (refinedPredRow G u) u pred)
    (hreach : edist G u v ≠ ⊤) :
    IsShortestPath G u v (extractShortestPath pred v) ∧
      extractShortestPathSteps pred v = dist G u v := by
  have hcoe : (dist G u v : ℕ∞) = edist G u v := coe_dist_eq_edist hreach
  have hle : edist G u v ≤ (Fintype.card V - 1 : ℕ) :=
    edist_le_card_sub_one (edist_ne_top_iff_nonempty.mp hreach)
  have hdle : dist G u v ≤ Fintype.card V := by
    rw [← hcoe] at hle
    have hnat : dist G u v ≤ Fintype.card V - 1 := by exact_mod_cast hle
    omega
  exact extractPathAux_correct G hpred hdle v hcoe.symm

end PathReconstruction

section DemoGraphVerification

/-- Boolean adjacency matrix of the 8-vertex mixed graph in Fig. 1 / Table 1 of
`arXiv:2410.18772` (`paper.md:45-54`), with 1-based vertices `1..8` indexed as `0..7 : Fin 8`. -/
@[expose]
def demoAdj (i j : Fin 8) : Bool :=
  match i.val, j.val with
  | 0, 1 | 0, 3 => true
  | 1, 0 | 1, 2 | 1, 6 | 1, 7 => true
  | 2, 1 | 2, 3 => true
  | 3, 0 | 3, 2 => true
  | 4, 2 | 4, 7 => true
  | 5, 3 | 5, 7 => true
  | 6, 7 => true
  | 7, 1 | 7, 4 | 7, 5 | 7, 6 => true
  | _, _ => false

/-- The 8-vertex simple unweighted mixed graph of Fig. 1 / Table 1 (`paper.md:33-58`). -/
abbrev demoGraph : Digraph (Fin 8) :=
  Digraph.mk' demoAdj

/-- The demonstration graph of Fig. 1 is a simple (loopless) mixed graph. -/
theorem demoGraph_isSimpleMixedGraph : IsSimpleMixedGraph demoGraph := by
  refine isSimpleMixedGraph_iff.mpr fun v ↦ ?_
  fin_cases v <;> decide

/-- The demonstration graph is genuinely mixed: it contains undirected edges (e.g. `{1, 2}`,
`{2, 8}`) and all three oriented arcs `(2, 7)`, `(5, 3)`, and `(6, 4)` from Table 1. -/
theorem demoGraph_genuinely_mixed :
    IsUndirectedEdge demoGraph 0 1 ∧ IsUndirectedEdge demoGraph 1 7 ∧
    IsDirectedArc demoGraph 1 6 ∧ IsDirectedArc demoGraph 4 2 ∧
    IsDirectedArc demoGraph 5 3 := by
  refine ⟨isUndirectedEdge_iff.mpr ⟨by decide, by decide⟩,
    isUndirectedEdge_iff.mpr ⟨by decide, by decide⟩,
    isDirectedArc_iff.mpr ⟨by decide, by decide⟩,
    isDirectedArc_iff.mpr ⟨by decide, by decide⟩,
    isDirectedArc_iff.mpr ⟨by decide, by decide⟩⟩

/-- Every vertex of `demoGraph` is reachable from every other vertex (strong connectivity),
verified directly via vertex-completeness of `refineIter` at `k = 4`. -/
theorem demoGraph_stronglyConnected : IsStronglyConnected demoGraph := by
  refine isStronglyConnected_iff.mpr fun u v ↦ ?_
  have hcard : ∀ w : Fin 8, (refineIter demoGraph w 4).visited.card = Fintype.card (Fin 8) := by
    decide
  have hecc : outEccentricity demoGraph u ≤ (4 : ℕ) :=
    (refineIter_visited_card_eq_iff demoGraph u 4).mp (hcard u)
  have hle : edist demoGraph u v ≤ (4 : ℕ) := (edist_le_outEccentricity demoGraph u v).trans hecc
  exact edist_ne_top_iff_nonempty.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 4) hle)

/-- Expected Table 4 row $P'(4)$ (0-indexed source `3 : Fin 8`, `paper.md:170-178`). -/
@[expose]
def demoTable4Row (j : Fin 8) : Finset (Fin 8) :=
  match j.val with
  | 0 => {3}
  | 1 => {0, 2}
  | 2 => {3}
  | 3 => ∅
  | 4 => {7}
  | 5 => {7}
  | 6 => {1}
  | 7 => {1}
  | _ => ∅

/-- **Table 4 verification (`paper.md:170-178`)**: `refinedPredRow demoGraph 3` reproduces every
cell of Table 4 for angle vertex `4` (`3 : Fin 8`). -/
theorem demoGraph_table4 : refinedPredRow demoGraph 3 = demoTable4Row := by
  funext j
  fin_cases j <;> decide

/-- Expected 8×8 Shortest Path Matrix (Table 5, `paper.md:182-197`, 0-indexed `Fin 8`). -/
@[expose]
def demoTable5 (i j : Fin 8) : Finset (Fin 8) :=
  match i.val, j.val with
  | 0, 0 => ∅ | 0, 1 => {0} | 0, 2 => {1, 3} | 0, 3 => {0}
  | 0, 4 => {7} | 0, 5 => {7} | 0, 6 => {1} | 0, 7 => {1}
  | 1, 0 => {1} | 1, 1 => ∅ | 1, 2 => {1} | 1, 3 => {0, 2}
  | 1, 4 => {7} | 1, 5 => {7} | 1, 6 => {1} | 1, 7 => {1}
  | 2, 0 => {1, 3} | 2, 1 => {2} | 2, 2 => ∅ | 2, 3 => {2}
  | 2, 4 => {7} | 2, 5 => {7} | 2, 6 => {1} | 2, 7 => {1}
  | 3, 0 => {3} | 3, 1 => {0, 2} | 3, 2 => {3} | 3, 3 => ∅
  | 3, 4 => {7} | 3, 5 => {7} | 3, 6 => {1} | 3, 7 => {1}
  | 4, 0 => {1, 3} | 4, 1 => {2, 7} | 4, 2 => {4} | 4, 3 => {2}
  | 4, 4 => ∅ | 4, 5 => {7} | 4, 6 => {7} | 4, 7 => {4}
  | 5, 0 => {3} | 5, 1 => {7} | 5, 2 => {3} | 5, 3 => {5}
  | 5, 4 => {7} | 5, 5 => ∅ | 5, 6 => {7} | 5, 7 => {5}
  | 6, 0 => {1} | 6, 1 => {7} | 6, 2 => {1, 4} | 6, 3 => {5}
  | 6, 4 => {7} | 6, 5 => {7} | 6, 6 => ∅ | 6, 7 => {6}
  | 7, 0 => {1} | 7, 1 => {7} | 7, 2 => {1, 4} | 7, 3 => {5}
  | 7, 4 => {7} | 7, 5 => {7} | 7, 6 => {7} | 7, 7 => ∅
  | _, _ => ∅

/-- **Table 5 verification (`paper.md:182-197`)**: `shortestPathMatrix demoGraph` matches all 64
cells of the Shortest Path Matrix in Table 5. -/
theorem demoGraph_table5 : shortestPathMatrix demoGraph = demoTable5 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

/-- **Section 3.2 worked example (`paper.md:201`)**: the shortest paths from vertex `4` (`3`) to
vertex `5` (`4`) in `demoGraph` are precisely `(4, 1, 2, 8, 5)` and `(4, 3, 2, 8, 5)`. -/
theorem demoGraph_shortestPaths_4_to_5 (l : List (Fin 8)) :
    IsShortestPath demoGraph 3 4 l ↔
      l = [3, 0, 1, 7, 4] ∨ l = [3, 2, 1, 7, 4] := by
  rw [← isReconstructedPath_iff_isShortestPath, demoGraph_table4, isReconstructedPath_iff]
  constructor
  · rintro ⟨hu, hv, hch⟩
    -- Unroll from the back using `demoTable4Row`!
    rcases List.eq_nil_or_concat' l with rfl | ⟨l₄, a₄, rfl⟩
    · simp at hv
    simp only [List.getLast?_concat, Option.some.injEq] at hv
    subst hv
    rcases List.eq_nil_or_concat' l₄ with rfl | ⟨l₃, a₃, rfl⟩
    · simp at hu
    rw [List.isChain_append] at hch
    have h34 : a₃ ∈ demoTable4Row 4 := hch.2.2 a₃ (by simp) 4 (by simp)
    have ha₃ : a₃ = 7 := by
      have : a₃ ∈ ({7} : Finset (Fin 8)) := h34
      exact Finset.mem_singleton.mp this
    subst ha₃
    have hch3 := hch.1
    rcases List.eq_nil_or_concat' l₃ with rfl | ⟨l₂, a₂, rfl⟩
    · simp at hu
    rw [List.isChain_append] at hch3
    have h23 : a₂ ∈ demoTable4Row 7 := hch3.2.2 a₂ (by simp) 7 (by simp)
    have ha₂ : a₂ = 1 := by
      have : a₂ ∈ ({1} : Finset (Fin 8)) := h23
      exact Finset.mem_singleton.mp this
    subst ha₂
    have hch2 := hch3.1
    rcases List.eq_nil_or_concat' l₂ with rfl | ⟨l₁, a₁, rfl⟩
    · simp at hu
    rw [List.isChain_append] at hch2
    have h12 : a₁ ∈ demoTable4Row 1 := hch2.2.2 a₁ (by simp) 1 (by simp)
    have ha₁ : a₁ = 0 ∨ a₁ = 2 := by
      have : a₁ ∈ ({0, 2} : Finset (Fin 8)) := h12
      simpa using this
    have hch1 := hch2.1
    rcases List.eq_nil_or_concat' l₁ with rfl | ⟨l₀, a₀, rfl⟩
    · rcases ha₁ with rfl | rfl <;> simp at hu
    rw [List.isChain_append] at hch1
    have h01 : a₀ ∈ demoTable4Row a₁ := hch1.2.2 a₀ (by simp) a₁ (by simp)
    have ha₀ : a₀ = 3 := by
      rcases ha₁ with rfl | rfl
      · have : a₀ ∈ ({3} : Finset (Fin 8)) := h01
        exact Finset.mem_singleton.mp this
      · have : a₀ ∈ ({3} : Finset (Fin 8)) := h01
        exact Finset.mem_singleton.mp this
    subst ha₀
    have hch0 := hch1.1
    rcases List.eq_nil_or_concat' l₀ with rfl | ⟨l_pre, a_pre, rfl⟩
    · rcases ha₁ with rfl | rfl
      · left; rfl
      · right; rfl
    · rw [List.isChain_append] at hch0
      have hbad : a_pre ∈ demoTable4Row 3 := hch0.2.2 a_pre (by simp) 3 (by simp)
      exact False.elim (Finset.notMem_empty a_pre hbad)
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl, by decide⟩
    · exact ⟨rfl, rfl, by decide⟩

/-- Exact out-eccentricity of vertex `4` (`3 : Fin 8`) in `demoGraph` is `4`, and diameter is `4`.
-/
theorem demoGraph_eccentricity_and_diameter :
    outEccentricity demoGraph 3 = (4 : ℕ) ∧ ediameter demoGraph = (4 : ℕ) := by
  have hle4 : ∀ u : Fin 8, outEccentricity demoGraph u ≤ (4 : ℕ) := by
    intro u
    rw [← refineIter_visited_card_eq_iff]
    fin_cases u <;> decide
  have hge4 : (4 : ℕ∞) ≤ edist demoGraph 3 4 := by
    have hshort : IsShortestPath demoGraph 3 4 [3, 0, 1, 7, 4] :=
      (demoGraph_shortestPaths_4_to_5 _).mpr (Or.inl rfl)
    have hed := hshort.edist_eq
    simpa using le_of_eq hed
  have hecc3 : outEccentricity demoGraph 3 = (4 : ℕ) :=
    le_antisymm (hle4 3) (hge4.trans (edist_le_outEccentricity demoGraph 3 4))
  refine ⟨hecc3, le_antisymm ?_ ?_⟩
  · rw [ediameter_eq_iSup]
    exact iSup_le hle4
  · rw [ediameter_eq_iSup, ← hecc3]
    exact le_iSup (fun u ↦ outEccentricity demoGraph u) 3

end DemoGraphVerification

end Papers.arxiv_2410_18772
