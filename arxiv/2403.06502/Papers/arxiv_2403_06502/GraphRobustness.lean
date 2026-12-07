module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v2), https://arxiv.org/abs/2403.06502v2, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06502.Algorithms
import Mathlib.Order.Interval.Finset.Fin

/-!
# Graph Robustness, Complete-Graph Tolerance, and Distance Filtering Bounds

This module establishes the graph-theoretic resilience properties and distance-filtering ball
invariance bounds of Kuwaranancharoen, Xin, and Sundaram (`arXiv:2403.06502v2`), including:

1. Loopless invariance of `r`-reachability and `r`-robustness, and regular-agent cardinality lower
   bounds (`|ℛ| ≥ 2F + 1 ≥ 2`) under `(2F + 1)`-robustness and the `F`-local adversary model.
2. Rootedness of `1`-robust finite nonempty digraphs and subgraphs obtained by removing at most
   `(2d + 1)F` incoming edges per vertex (`lem: rooted subgraph`).
3. Exact `r`-robustness threshold `r ≤ ⌊(N + 1) / 2⌋` on complete digraphs and the resulting
   maximum local Byzantine tolerance formulas `F ≤ ⌊(N - 1) / (2(2d + 1))⌋` and
   `F ≤ ⌊(N - 1) / 4⌋`.
4. Regular-neighbor domination under upper/lower `F`-trimming, local ball preservation of the
   intermediate state `z_i[k]` relative to the current auxiliary estimate `y_i[k]`
   (`lem: dist to curr aux`), and the inexact auxiliary bound relative to any reference point
   `y[∞]` (`prop: aux inexact`).

## Main declarations

- `Papers.arxiv_2403_06502.ncard_compl_ge_of_isRRobust_isFLocal`,
  `Papers.arxiv_2403_06502.two_le_ncard_compl_of_isRRobust_isFLocal`: regular-set cardinality
  lower bounds.
- `Papers.arxiv_2403_06502.isRooted_of_isRRobust_one`,
  `Papers.arxiv_2403_06502.isRRobust_sub_of_remove_inEdges`,
  `Papers.arxiv_2403_06502.isRooted_of_remove_inEdges`,
  `Papers.arxiv_2403_06502.isRooted_of_le_inDegree_sub_le`: rootedness from robustness after
  per-vertex incoming-edge removal.
- `Papers.arxiv_2403_06502.completeDigraph_isRRobust_iff`,
  `Papers.arxiv_2403_06502.completeDigraph_dmm_tolerance_iff`,
  `Papers.arxiv_2403_06502.completeDigraph_df_tolerance_iff`,
  `Papers.arxiv_2403_06502.loopless_completeDigraph_isRRobust_iff`,
  `Papers.arxiv_2403_06502.loopless_completeDigraph_dmm_tolerance_iff`,
  `Papers.arxiv_2403_06502.loopless_completeDigraph_df_tolerance_iff`: complete-digraph
  robustness and maximum adversary tolerance characterizations.
- `Papers.arxiv_2403_06502.exists_regular_le_of_isUpperTrim`,
  `Papers.arxiv_2403_06502.exists_regular_ge_of_isLowerTrim`,
  `Papers.arxiv_2403_06502.exists_regular_dist_bound_of_isDistFilteredSet`: regular-neighbor
  domination after `F`-trimming and distance filtering.
- `Papers.arxiv_2403_06502.norm_z_sub_y_le_of_isDMMStep`,
  `Papers.arxiv_2403_06502.norm_z_sub_y_le_of_isDFStep`,
  `Papers.arxiv_2403_06502.norm_z_sub_yInf_le_of_isDMMStep`,
  `Papers.arxiv_2403_06502.norm_z_sub_yInf_le_of_isDFStep`: intermediate-state distance bounds.

## Source correspondence

- `contents/sec-result.tex`: `lem: rooted subgraph`, `lem: dist to curr aux`, and
  `prop: aux inexact`.
- `contents/sec-supp_proof_conv.tex`: proof of `prop: aux inexact`.
- `contents/sec-discussion.tex`: maximum Byzantine tolerance formulas on the complete graph.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

/-! ### Loopless invariance and regular-set cardinality bounds -/

section RegularCardinality

variable {V : Type*}

/-- Deleting self-loops does not change `r`-reachability of any vertex subset `S`, because a vertex
`i ∈ S` can never belong to `G.inNeighborSet i \ S`. -/
theorem isRReachable_loopless_iff {G : Digraph V} {r : ℕ} {S : Set V} :
    IsRReachable G.loopless r S ↔ IsRReachable G r S := by
  simp only [isRReachable_iff]
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have heq : G.loopless.inNeighborSet i \ S = G.inNeighborSet i \ S := by
    ext u
    simp only [Set.mem_sdiff, Digraph.mem_inNeighborSet_iff, Digraph.loopless_adj]
    exact ⟨fun ⟨⟨hadj, _⟩, huS⟩ ↦ ⟨hadj, huS⟩,
      fun ⟨hadj, huS⟩ ↦ ⟨⟨hadj, fun hui ↦ huS (hui ▸ hi)⟩, huS⟩⟩
  rw [heq]

/-- Deleting self-loops preserves and reflects `r`-robustness of any directed graph. -/
theorem isRRobust_loopless_iff {G : Digraph V} {r : ℕ} :
    IsRRobust G.loopless r ↔ IsRRobust G r := by
  simp only [isRRobust_iff, isRReachable_loopless_iff]

/-- In any finite network with at least two vertices that is `(2F + 1)`-robust and has an `F`-local
adversary set `A` with nonempty regular complement `Aᶜ`, there are at least `2F + 1` regular
vertices. -/
theorem ncard_compl_ge_of_isRRobust_isFLocal [Fintype V] {G : Digraph V} {A : Set V} {F : ℕ}
    (hcard : 2 ≤ Fintype.card V) (hRob : IsRRobust G (2 * F + 1))
    (hFLoc : IsFLocal G A F) (hR : Aᶜ.Nonempty) :
    2 * F + 1 ≤ Aᶜ.ncard := by
  have hRob' := isRRobust_iff.mp hRob
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [Set.compl_empty]
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hcard
    have hdisj : Disjoint ({u} : Set V) {v} := Set.disjoint_singleton.mpr huv
    rcases hRob' {u} {v} hdisj (Set.singleton_nonempty u) (Set.singleton_nonempty v) with h1 | h2
    · obtain ⟨w, _, hw⟩ := isRReachable_iff.mp h1
      exact hw.trans (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ)
    · obtain ⟨w, _, hw⟩ := isRReachable_iff.mp h2
      exact hw.trans (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ)
  · rcases hRob' Aᶜ A disjoint_compl_left hR hA with h1 | h2
    · exfalso
      obtain ⟨i, hi, hreach⟩ := isRReachable_iff.mp h1
      have hdiff : G.inNeighborSet i \ Aᶜ = G.inNeighborSet i ∩ A := Set.sdiff_compl
      rw [hdiff] at hreach
      have hle : (G.inNeighborSet i ∩ A).ncard ≤ F := isFLocal_iff.mp hFLoc i hi
      omega
    · obtain ⟨a, _, hreach⟩ := isRReachable_iff.mp h2
      have hsub : G.inNeighborSet a \ A ⊆ Aᶜ := fun u hu ↦ hu.2
      exact hreach.trans (Set.ncard_le_ncard hsub (Set.toFinite Aᶜ))

/-- Under `(2F + 1)`-robustness with `F > 0` and an `F`-local adversary set `A` whose regular
complement `Aᶜ` is nonempty, there are at least two regular vertices. -/
theorem two_le_ncard_compl_of_isRRobust_isFLocal [Fintype V] {G : Digraph V} {A : Set V} {F : ℕ}
    (hcard : 2 ≤ Fintype.card V) (hF : 0 < F) (hRob : IsRRobust G (2 * F + 1))
    (hFLoc : IsFLocal G A F) (hR : Aᶜ.Nonempty) :
    2 ≤ Aᶜ.ncard := by
  have hge := ncard_compl_ge_of_isRRobust_isFLocal hcard hRob hFLoc hR
  omega

end RegularCardinality

/-! ### Rootedness from robustness and incoming-edge removal -/

section RootedSubgraph

variable {V : Type*}

/-- Every finite nonempty `1`-robust directed graph is rooted. -/
theorem isRooted_of_isRRobust_one [Finite V] [Nonempty V] {G : Digraph V} (hRob : IsRRobust G 1) :
    IsRooted G := by
  have := Fintype.ofFinite V
  let anc : V → Set V := fun v ↦ {u : V | Relation.ReflTransGen G.Adj u v}
  have hanc_self : ∀ v : V, v ∈ anc v := fun _ ↦ Relation.ReflTransGen.refl
  have hnot_reach : ∀ v : V, ¬ IsRReachable G 1 (anc v) := by
    intro v hv
    obtain ⟨u, hu, hcard⟩ := isRReachable_iff.mp hv
    have hempty : G.inNeighborSet u \ anc v = ∅ := by
      ext w
      simp only [Set.mem_sdiff, Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro hw
      exact Relation.ReflTransGen.head hw hu
    rw [hempty, Set.ncard_empty] at hcard
    omega
  obtain ⟨r, _, hr_min⟩ :=
    Finset.exists_min_image Finset.univ (fun v : V ↦ (anc v).ncard) Finset.univ_nonempty
  refine isRooted_iff.mpr ⟨r, isRootedAt_iff_reflTransGen.mpr fun x ↦ ?_⟩
  have hnot_disj : ¬ Disjoint (anc r) (anc x) := fun hdisj ↦ by
    rcases isRRobust_iff.mp hRob (anc r) (anc x) hdisj ⟨r, hanc_self r⟩ ⟨x, hanc_self x⟩ with
      h1 | h2
    · exact hnot_reach r h1
    · exact hnot_reach x h2
  obtain ⟨z, hzr, hzx⟩ := Set.not_disjoint_iff.mp hnot_disj
  have hsub : anc z ⊆ anc r := fun w hwz ↦ hwz.trans hzr
  have heq : anc z = anc r :=
    Set.eq_of_subset_of_ncard_le hsub (hr_min z (Finset.mem_univ z)) (Set.toFinite (anc r))
  have hrz : r ∈ anc z := heq ▸ hanc_self r
  exact hrz.trans hzx

/-- If `G` is `r`-robust and at most `k` incoming edges are removed at each vertex when passing to
`G'`, then `G'` is `(r - k)`-robust. -/
theorem isRRobust_sub_of_remove_inEdges [Finite V] {G G' : Digraph V} {r k : ℕ}
    (hRob : IsRRobust G r) (hrem : ∀ v : V, (G.inNeighborSet v \ G'.inNeighborSet v).ncard ≤ k) :
    IsRRobust G' (r - k) := by
  refine isRRobust_iff.mpr fun S₁ S₂ hdisj h₁ h₂ ↦ ?_
  have hstep : ∀ S : Set V, IsRReachable G r S → IsRReachable G' (r - k) S := by
    intro S hS
    obtain ⟨i, hi, hcard⟩ := isRReachable_iff.mp hS
    refine isRReachable_iff.mpr ⟨i, hi, ?_⟩
    have hsub : G.inNeighborSet i \ S ⊆
        (G'.inNeighborSet i \ S) ∪ (G.inNeighborSet i \ G'.inNeighborSet i) := by
      intro u ⟨huG, huS⟩
      by_cases huG' : u ∈ G'.inNeighborSet i
      · exact Or.inl ⟨huG', huS⟩
      · exact Or.inr ⟨huG, huG'⟩
    have hle1 : (G.inNeighborSet i \ S).ncard ≤
        ((G'.inNeighborSet i \ S) ∪ (G.inNeighborSet i \ G'.inNeighborSet i)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 : ((G'.inNeighborSet i \ S) ∪ (G.inNeighborSet i \ G'.inNeighborSet i)).ncard ≤
        (G'.inNeighborSet i \ S).ncard + (G.inNeighborSet i \ G'.inNeighborSet i).ncard :=
      Set.ncard_union_le _ _
    have hrem_i := hrem i
    omega
  exact (isRRobust_iff.mp hRob S₁ S₂ hdisj h₁ h₂).imp (hstep S₁) (hstep S₂)

/-- If a finite nonempty directed graph `G` is `((2d + 1)F + 1)`-robust and `G'` removes at most
`(2d + 1)F` incoming edges from each vertex of `G`, then `G'` is rooted. -/
theorem isRooted_of_remove_inEdges [Finite V] [Nonempty V] {G G' : Digraph V} {d F : ℕ}
    (hRob : IsRRobust G ((2 * d + 1) * F + 1))
    (hrem : ∀ v : V, (G.inNeighborSet v \ G'.inNeighborSet v).ncard ≤ (2 * d + 1) * F) :
    IsRooted G' := by
  have hRob' := isRRobust_sub_of_remove_inEdges hRob hrem
  have hsub : (2 * d + 1) * F + 1 - (2 * d + 1) * F = 1 := by omega
  rw [hsub] at hRob'
  exact isRooted_of_isRRobust_one hRob'

/-- Spanning-subgraph degree formulation of rootedness under incoming-edge removal: if `G' ≤ G`
decreases each vertex's indegree by at most `(2d + 1)F` and `G` is `((2d + 1)F + 1)`-robust, then
`G'` is rooted. -/
theorem isRooted_of_le_inDegree_sub_le [Fintype V] [Nonempty V] {G G' : Digraph V} {d F : ℕ}
    (hRob : IsRRobust G ((2 * d + 1) * F + 1)) (hle : G' ≤ G)
    (hdeg : ∀ v : V, G.inDegree v - G'.inDegree v ≤ (2 * d + 1) * F) :
    IsRooted G' := by
  refine isRooted_of_remove_inEdges hRob fun v ↦ ?_
  have hsub : G'.inNeighborSet v ⊆ G.inNeighborSet v := fun _ hu ↦ hle hu
  rw [Set.ncard_sdiff hsub (Set.toFinite _), ← Digraph.inDegree_eq_ncard,
    ← Digraph.inDegree_eq_ncard]
  exact hdeg v

end RootedSubgraph

/-! ### Complete digraph robustness and maximum tolerance -/

section CompleteDigraph

variable {V : Type*} [Fintype V]

/-- On a finite vertex type `V` with `|V| ≥ 2`, the complete digraph is `r`-robust if and only if
`r ≤ ⌊(|V| + 1) / 2⌋`. -/
theorem completeDigraph_isRRobust_iff (hcard : 2 ≤ Fintype.card V) {r : ℕ} :
    IsRRobust (Digraph.completeDigraph V) r ↔ r ≤ (Fintype.card V + 1) / 2 := by
  set N := Fintype.card V
  constructor
  · intro hRob
    let e : V ≃ Fin N := Fintype.equivFin V
    let k : ℕ := (N + 1) / 2
    have hkN : k < N := by omega
    have hk_pos : 0 < k := by omega
    let S₁ : Set V := e.symm '' (↑(Finset.Iio (⟨k, hkN⟩ : Fin N)) : Set (Fin N))
    have hS₁_card : S₁.ncard = k := by
      rw [Set.ncard_image_of_injective _ e.symm.injective, Set.ncard_coe_finset, Fin.card_Iio]
    have hS₁c_card : S₁ᶜ.ncard = N - k := by
      have hsum : S₁.ncard + S₁ᶜ.ncard = N := by
        simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S₁
      omega
    have hS₁_ne : S₁.Nonempty :=
      ⟨e.symm ⟨0, by omega⟩, ⟨0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_Iio.mpr hk_pos), rfl⟩
    have hS₁c_ne : S₁ᶜ.Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite S₁ᶜ)]
      omega
    rcases isRRobust_iff.mp hRob S₁ S₁ᶜ disjoint_compl_right hS₁_ne hS₁c_ne with h1 | h2
    · obtain ⟨i, _, hreach⟩ := isRReachable_iff.mp h1
      have heq : (Digraph.completeDigraph V).inNeighborSet i \ S₁ = S₁ᶜ := by
        ext u
        simp [Digraph.inNeighborSet_def]
      rw [heq, hS₁c_card] at hreach
      omega
    · obtain ⟨i, _, hreach⟩ := isRReachable_iff.mp h2
      have heq : (Digraph.completeDigraph V).inNeighborSet i \ S₁ᶜ = S₁ := by
        ext u
        simp [Digraph.inNeighborSet_def]
      rw [heq, hS₁_card] at hreach
      exact hreach
  · intro hr
    refine isRRobust_iff.mpr fun S₁ S₂ hdisj h₁ h₂ ↦ ?_
    have hsum : S₁.ncard + S₂.ncard ≤ N := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂)]
      have huniv : (Set.univ : Set V).ncard = N := by
        simpa only [Nat.card_eq_fintype_card] using (Set.ncard_univ V)
      exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq huniv
    have hhalf : S₁.ncard ≤ N / 2 ∨ S₂.ncard ≤ N / 2 := by omega
    rcases hhalf with hle₁ | hle₂
    · left
      obtain ⟨i, hi⟩ := h₁
      refine isRReachable_iff.mpr ⟨i, hi, ?_⟩
      have heq : (Digraph.completeDigraph V).inNeighborSet i \ S₁ = S₁ᶜ := by
        ext u
        simp [Digraph.inNeighborSet_def]
      have hcompl : S₁.ncard + S₁ᶜ.ncard = N := by
        simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S₁
      rw [heq]
      omega
    · right
      obtain ⟨i, hi⟩ := h₂
      refine isRReachable_iff.mpr ⟨i, hi, ?_⟩
      have heq : (Digraph.completeDigraph V).inNeighborSet i \ S₂ = S₂ᶜ := by
        ext u
        simp [Digraph.inNeighborSet_def]
      have hcompl : S₂.ncard + S₂ᶜ.ncard = N := by
        simpa only [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S₂
      rw [heq]
      omega

/-- Maximum local adversary tolerance `F ≤ ⌊(|V| - 1) / (2(2d + 1))⌋` for `((2d + 1)F + 1)`-robust
complete digraphs on `|V| ≥ 2` vertices. -/
theorem completeDigraph_dmm_tolerance_iff (hcard : 2 ≤ Fintype.card V) {d F : ℕ} :
    IsRRobust (Digraph.completeDigraph V) ((2 * d + 1) * F + 1) ↔
      F ≤ (Fintype.card V - 1) / (2 * (2 * d + 1)) := by
  rw [completeDigraph_isRRobust_iff hcard]
  have hm_pos : 0 < 2 * d + 1 := by omega
  have hdiv : (Fintype.card V - 1) / (2 * (2 * d + 1)) = ((Fintype.card V - 1) / 2) / (2 * d + 1) :=
    (Nat.div_div_eq_div_mul (Fintype.card V - 1) 2 (2 * d + 1)).symm
  rw [hdiv, Nat.le_div_iff_mul_le hm_pos, mul_comm F (2 * d + 1)]
  omega

/-- Maximum local adversary tolerance `F ≤ ⌊(|V| - 1) / 4⌋` for `(2F + 1)`-robust complete digraphs
on `|V| ≥ 2` vertices. -/
theorem completeDigraph_df_tolerance_iff (hcard : 2 ≤ Fintype.card V) {F : ℕ} :
    IsRRobust (Digraph.completeDigraph V) (2 * F + 1) ↔ F ≤ (Fintype.card V - 1) / 4 := by
  rw [completeDigraph_isRRobust_iff hcard]
  omega

/-- On `|V| ≥ 2` vertices, the loopless complete digraph `(Digraph.completeDigraph V).loopless` is
`r`-robust if and only if `r ≤ ⌊(|V| + 1) / 2⌋`. -/
theorem loopless_completeDigraph_isRRobust_iff (hcard : 2 ≤ Fintype.card V) {r : ℕ} :
    IsRRobust (Digraph.completeDigraph V).loopless r ↔ r ≤ (Fintype.card V + 1) / 2 :=
  isRRobust_loopless_iff.trans (completeDigraph_isRRobust_iff hcard)

/-- Maximum local adversary tolerance `F ≤ ⌊(|V| - 1) / (2(2d + 1))⌋` on the loopless complete
digraph with `|V| ≥ 2` vertices. -/
theorem loopless_completeDigraph_dmm_tolerance_iff (hcard : 2 ≤ Fintype.card V) {d F : ℕ} :
    IsRRobust (Digraph.completeDigraph V).loopless ((2 * d + 1) * F + 1) ↔
      F ≤ (Fintype.card V - 1) / (2 * (2 * d + 1)) :=
  isRRobust_loopless_iff.trans (completeDigraph_dmm_tolerance_iff hcard)

/-- Maximum local adversary tolerance `F ≤ ⌊(|V| - 1) / 4⌋` on the loopless complete digraph with
`|V| ≥ 2` vertices. -/
theorem loopless_completeDigraph_df_tolerance_iff (hcard : 2 ≤ Fintype.card V) {F : ℕ} :
    IsRRobust (Digraph.completeDigraph V).loopless (2 * F + 1) ↔ F ≤ (Fintype.card V - 1) / 4 :=
  isRRobust_loopless_iff.trans (completeDigraph_df_tolerance_iff hcard)

end CompleteDigraph

/-! ### Regular-neighbor domination and distance-filtering bounds -/

section DistanceFilterBounds

variable {V : Type*}

/-- General regular-dominator property of upper `F`-trimming: for a regular agent `i ∈ Aᶜ` under an
`F`-local adversary set `A`, if `U ⊆ 𝒩_i^{\mathrm{in}} ∪ {i}`, `rem` is an upper `F`-trim of `U`
relative to `val i`, and `S ⊆ U \ rem` is nonempty, then some regular vertex
`r ∈ {i} ∪ (𝒩_i^{\mathrm{in}} ∩ Aᶜ)` upper-bounds `val` across all `j ∈ S`. -/
theorem exists_regular_le_of_isUpperTrim [Finite V] {G : Digraph V} {A : Set V} {F : ℕ}
    {U : Set V} {val : V → ℝ} {i : V} {rem S : Set V}
    (hFLoc : IsFLocal G A F) (hi : i ∈ Aᶜ) (hU : U ⊆ inClosedNeighborhood G i)
    (hTrim : IsUpperTrim U val i F rem) (hS : S ⊆ U \ rem) (hSne : S.Nonempty) :
    ∃ r ∈ insert i (G.inNeighborSet i ∩ Aᶜ), ∀ j ∈ S, val j ≤ val r := by
  classical
  obtain ⟨_, _, hTrim_lt, hTrim_dom⟩ := isUpperTrim_iff.mp hTrim
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨j₀, hj₀_mem, hj₀_max⟩ :=
    Finset.exists_max_image hSfin.toFinset val (hSfin.toFinset_nonempty.mpr hSne)
  have hj₀S : j₀ ∈ S := hSfin.mem_toFinset.mp hj₀_mem
  have hmax : ∀ j ∈ S, val j ≤ val j₀ := fun j hj ↦ hj₀_max j (hSfin.mem_toFinset.mpr hj)
  by_cases hle : val j₀ ≤ val i
  · exact ⟨i, Set.mem_insert i _, fun j hj ↦ (hmax j hj).trans hle⟩
  · push Not at hle
    obtain ⟨hj₀U, hj₀_nrem⟩ := hS hj₀S
    have hj₀_nbhd : j₀ = i ∨ G.Adj j₀ i := mem_inClosedNeighborhood_iff.mp (hU hj₀U)
    by_cases hj₀R : j₀ ∈ Aᶜ
    · have hj₀_ins : j₀ ∈ insert i (G.inNeighborSet i ∩ Aᶜ) := by
        rcases hj₀_nbhd with rfl | hj₀_in
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ ⟨hj₀_in, hj₀R⟩
      exact ⟨j₀, hj₀_ins, hmax⟩
    · have hj₀A : j₀ ∈ A := Set.notMem_compl_iff.mp hj₀R
      have hj₀_ne : j₀ ≠ i := fun hji ↦ hi (hji ▸ hj₀A)
      have hj₀_in : j₀ ∈ G.inNeighborSet i := by
        rcases hj₀_nbhd with rfl | hin
        · exact absurd rfl hj₀_ne
        · exact hin
      have hcard_F : F ≤ rem.ncard := by
        by_contra hlt
        push Not at hlt
        exact hj₀_nrem (hTrim_lt hlt ⟨hj₀U, hle⟩)
      have hrem_in : rem ⊆ G.inNeighborSet i := by
        intro q hq
        obtain ⟨hqU, hqi⟩ := hTrim.subset_diff_singleton hq
        rcases mem_inClosedNeighborhood_iff.mp (hU hqU) with rfl | hqin
        · exact absurd rfl hqi
        · exact hqin
      have hnot_sub_A : ¬ rem ⊆ A := by
        intro hsubA
        have hins : insert j₀ rem ⊆ G.inNeighborSet i ∩ A := by
          intro q hq
          rcases Set.mem_insert_iff.mp hq with rfl | hqrem
          · exact ⟨hj₀_in, hj₀A⟩
          · exact ⟨hrem_in hqrem, hsubA hqrem⟩
        have hnc1 : (insert j₀ rem).ncard = rem.ncard + 1 :=
          Set.ncard_insert_of_notMem hj₀_nrem (Set.toFinite rem)
        have hnc2 : (insert j₀ rem).ncard ≤ (G.inNeighborSet i ∩ A).ncard :=
          Set.ncard_le_ncard hins (Set.toFinite _)
        have hfloc_i := isFLocal_iff.mp hFLoc i hi
        omega
      obtain ⟨r, hr_rem, hr_notA⟩ := Set.not_subset.mp hnot_sub_A
      have hr_ins : r ∈ insert i (G.inNeighborSet i ∩ Aᶜ) :=
        Set.mem_insert_of_mem i ⟨hrem_in hr_rem, hr_notA⟩
      have hj₀_le_r : val j₀ ≤ val r := hTrim_dom r hr_rem j₀ ⟨hj₀U, hj₀_nrem⟩
      exact ⟨r, hr_ins, fun j hj ↦ (hmax j hj).trans hj₀_le_r⟩

/-- Dual regular-minorant property of lower `F`-trimming: some regular vertex
`r ∈ {i} ∪ (𝒩_i^{\mathrm{in}} ∩ Aᶜ)` lower-bounds `val` across all `j ∈ S`. -/
theorem exists_regular_ge_of_isLowerTrim [Finite V] {G : Digraph V} {A : Set V} {F : ℕ}
    {U : Set V} {val : V → ℝ} {i : V} {rem S : Set V}
    (hFLoc : IsFLocal G A F) (hi : i ∈ Aᶜ) (hU : U ⊆ inClosedNeighborhood G i)
    (hTrim : IsLowerTrim U val i F rem) (hS : S ⊆ U \ rem) (hSne : S.Nonempty) :
    ∃ r ∈ insert i (G.inNeighborSet i ∩ Aᶜ), ∀ j ∈ S, val r ≤ val j := by
  obtain ⟨r, hr, hle⟩ := exists_regular_le_of_isUpperTrim hFLoc hi hU
    (isLowerTrim_iff_isUpperTrim_neg.mp hTrim) hS hSne
  exact ⟨r, hr, fun j hj ↦ neg_le_neg_iff.mp (hle j hj)⟩

/-- After distance-based filtering at a regular agent `i ∈ Aᶜ` under an `F`-local adversary set `A`,
every surviving vector in `Vdist` lies at distance from `yi` at most `‖xk r - yi‖` for some regular
vertex `r ∈ {i} ∪ (𝒩_i^{\mathrm{in}} ∩ Aᶜ)`. -/
theorem exists_regular_dist_bound_of_isDistFilteredSet [Finite V] {d : ℕ} {G : Digraph V}
    {A : Set V} {F : ℕ} {yi : EuclideanSpace ℝ (Fin d)} {xk : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk : V → V → EuclideanSpace ℝ (Fin d)} {i : V} {Vdist : Set V}
    (hFLoc : IsFLocal G A F) (hi : i ∈ Aᶜ)
    (hDist : IsDistFilteredSet G F yi (receivedVec A xk xAdvk i) i Vdist) :
    ∃ r ∈ insert i (G.inNeighborSet i ∩ Aᶜ),
      ∀ j ∈ Vdist, ‖receivedVec A xk xAdvk i j - yi‖ ≤ ‖xk r - yi‖ := by
  have hi_mem : i ∈ Vdist := hDist.self_mem
  obtain ⟨rem, hrem, hVdist_eq⟩ := isDistFilteredSet_iff.mp hDist
  obtain ⟨r, hr_ins, hr_bound⟩ := exists_regular_le_of_isUpperTrim hFLoc hi Set.Subset.rfl hrem
    hVdist_eq.le ⟨i, hi_mem⟩
  have hrR : r ∈ Aᶜ := by
    rcases Set.mem_insert_iff.mp hr_ins with rfl | ⟨_, hrA⟩
    · exact hi
    · exact hrA
  refine ⟨r, hr_ins, fun j hj ↦ ?_⟩
  simpa only [receivedVec_of_notMem hrR] using hr_bound j hj

variable [Fintype V]

/-- Convex-combination norm bound relative to a center `yi`. -/
private lemma norm_weighted_avg_sub_le {d : ℕ} {ω Ri : ℝ} {S : Set V} {wx : V → ℝ}
    {xRecv : V → EuclideanSpace ℝ (Fin d)} {yi z : EuclideanSpace ℝ (Fin d)}
    (hw : IsSupportedWeight ω S wx) (hz : z = ∑ j : V, wx j • xRecv j)
    (hbound : ∀ j ∈ S, ‖xRecv j - yi‖ ≤ Ri) :
    ‖z - yi‖ ≤ Ri := by
  obtain ⟨hw_nonneg, _, hw_sum, _⟩ := isSupportedWeight_iff.mp hw
  have hyi_sum : ∑ j : V, wx j • yi = yi := by
    rw [← Finset.sum_smul, hw_sum, one_smul]
  have hsub : z - yi = ∑ j : V, wx j • (xRecv j - yi) := by
    calc
      z - yi = (∑ j : V, wx j • xRecv j) - ∑ j : V, wx j • yi := by rw [hz, hyi_sum]
      _ = ∑ j : V, (wx j • xRecv j - wx j • yi) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ j : V, wx j • (xRecv j - yi) :=
        Finset.sum_congr rfl fun j _ ↦ (smul_sub (wx j) (xRecv j) yi).symm
  rw [hsub]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    ∑ j : V, ‖wx j • (xRecv j - yi)‖ ≤ ∑ j : V, wx j * Ri := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ S
      · rw [norm_smul_of_nonneg (hw_nonneg j)]
        exact mul_le_mul_of_nonneg_left (hbound j hj) (hw_nonneg j)
      · rw [hw.eq_zero_of_notMem hj, zero_smul, norm_zero, zero_mul]
    _ = (∑ j : V, wx j) * Ri := (Finset.sum_mul Finset.univ wx Ri).symm
    _ = Ri := by rw [hw_sum, one_mul]

/-- Local ball preservation around `yk i` for Simultaneous Distance-MinMax Filtering Dynamics: if
every regular neighbor `j ∈ {i} ∪ (𝒩_i^{\mathrm{in}} ∩ Aᶜ)` satisfies `‖xk j - yk i‖ ≤ Ri`, then the
intermediate state `zk i` satisfies `‖zk i - yk i‖ ≤ Ri`. -/
theorem norm_z_sub_y_le_of_isDMMStep {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {ηk : ℝ} {F : ℕ} {ω : ℝ}
    {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} {i : V} {Ri : ℝ}
    (hFLoc : IsFLocal G A F)
    (hStep : IsDMMStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk)
    (hi : i ∈ Aᶜ) (hR : ∀ j ∈ insert i (G.inNeighborSet i ∩ Aᶜ), ‖xk j - yk i‖ ≤ Ri) :
    ‖zk i - yk i‖ ≤ Ri := by
  obtain ⟨⟨Vdist, Vmm, wx, hDist, hMm, hw, hzk⟩, _, _⟩ := (isDMMStep_iff.mp hStep).2 i hi
  obtain ⟨r, hr_ins, hr_bound⟩ := exists_regular_dist_bound_of_isDistFilteredSet hFLoc hi hDist
  exact norm_weighted_avg_sub_le hw hzk fun j hj ↦
    (hr_bound j (hMm.subset_dist hj)).trans (hR r hr_ins)

/-- Local ball preservation around `yk i` for Simultaneous Distance Filtering Dynamics: if every
regular neighbor `j ∈ {i} ∪ (𝒩_i^{\mathrm{in}} ∩ Aᶜ)` satisfies `‖xk j - yk i‖ ≤ Ri`, then the
intermediate state `zk i` satisfies `‖zk i - yk i‖ ≤ Ri`. -/
theorem norm_z_sub_y_le_of_isDFStep {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {ηk : ℝ} {F : ℕ} {ω : ℝ}
    {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} {i : V} {Ri : ℝ}
    (hFLoc : IsFLocal G A F)
    (hStep : IsDFStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk)
    (hi : i ∈ Aᶜ) (hR : ∀ j ∈ insert i (G.inNeighborSet i ∩ Aᶜ), ‖xk j - yk i‖ ≤ Ri) :
    ‖zk i - yk i‖ ≤ Ri := by
  obtain ⟨⟨Vdist, wx, hDist, hw, hzk⟩, _, _⟩ := (isDFStep_iff.mp hStep).2 i hi
  obtain ⟨r, hr_ins, hr_bound⟩ := exists_regular_dist_bound_of_isDistFilteredSet hFLoc hi hDist
  exact norm_weighted_avg_sub_le hw hzk fun j hj ↦ (hr_bound j hj).trans (hR r hr_ins)

/-- Inexact auxiliary distance bound for Simultaneous Distance-MinMax Filtering Dynamics relative
to any reference vector `yInf`. -/
theorem norm_z_sub_yInf_le_of_isDMMStep {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {ηk : ℝ} {F : ℕ} {ω : ℝ}
    {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} {i : V}
    (hFLoc : IsFLocal G A F)
    (hStep : IsDMMStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk)
    (hi : i ∈ Aᶜ) (yInf : EuclideanSpace ℝ (Fin d)) :
    ‖zk i - yInf‖ ≤ sSup ((fun j : V ↦ ‖xk j - yInf‖) '' Aᶜ) + 2 * ‖yk i - yInf‖ := by
  set M := sSup ((fun j : V ↦ ‖xk j - yInf‖) '' Aᶜ)
  have hzy : ‖zk i - yk i‖ ≤ M + ‖yk i - yInf‖ := by
    refine norm_z_sub_y_le_of_isDMMStep hFLoc hStep hi fun j hj ↦ ?_
    have hjR : j ∈ Aᶜ := by
      rcases Set.mem_insert_iff.mp hj with rfl | ⟨_, hjA⟩
      · exact hi
      · exact hjA
    have hj_le : ‖xk j - yInf‖ ≤ M :=
      le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hjR)
    have htri : ‖xk j - yk i‖ ≤ ‖xk j - yInf‖ + ‖yk i - yInf‖ := by
      calc
        ‖xk j - yk i‖ = ‖(xk j - yInf) - (yk i - yInf)‖ := by abel_nf
        _ ≤ ‖xk j - yInf‖ + ‖yk i - yInf‖ := norm_sub_le _ _
    linarith
  have htri2 : ‖zk i - yInf‖ ≤ ‖zk i - yk i‖ + ‖yk i - yInf‖ := by
    calc
      ‖zk i - yInf‖ = ‖(zk i - yk i) + (yk i - yInf)‖ := by abel_nf
      _ ≤ ‖zk i - yk i‖ + ‖yk i - yInf‖ := norm_add_le _ _
  linarith

/-- Inexact auxiliary distance bound for Simultaneous Distance Filtering Dynamics relative to any
reference vector `yInf`. -/
theorem norm_z_sub_yInf_le_of_isDFStep {d : ℕ} {G : Digraph V} {A : Set V}
    {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {ηk : ℝ} {F : ℕ} {ω : ℝ}
    {xk zk gk yk xNext yNext : V → EuclideanSpace ℝ (Fin d)}
    {xAdvk yAdvk : V → V → EuclideanSpace ℝ (Fin d)} {i : V}
    (hFLoc : IsFLocal G A F)
    (hStep : IsDFStep G A f ηk F ω xk zk gk yk xNext yNext xAdvk yAdvk)
    (hi : i ∈ Aᶜ) (yInf : EuclideanSpace ℝ (Fin d)) :
    ‖zk i - yInf‖ ≤ sSup ((fun j : V ↦ ‖xk j - yInf‖) '' Aᶜ) + 2 * ‖yk i - yInf‖ := by
  set M := sSup ((fun j : V ↦ ‖xk j - yInf‖) '' Aᶜ)
  have hzy : ‖zk i - yk i‖ ≤ M + ‖yk i - yInf‖ := by
    refine norm_z_sub_y_le_of_isDFStep hFLoc hStep hi fun j hj ↦ ?_
    have hjR : j ∈ Aᶜ := by
      rcases Set.mem_insert_iff.mp hj with rfl | ⟨_, hjA⟩
      · exact hi
      · exact hjA
    have hj_le : ‖xk j - yInf‖ ≤ M :=
      le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ hjR)
    have htri : ‖xk j - yk i‖ ≤ ‖xk j - yInf‖ + ‖yk i - yInf‖ := by
      calc
        ‖xk j - yk i‖ = ‖(xk j - yInf) - (yk i - yInf)‖ := by abel_nf
        _ ≤ ‖xk j - yInf‖ + ‖yk i - yInf‖ := norm_sub_le _ _
    linarith
  have htri2 : ‖zk i - yInf‖ ≤ ‖zk i - yk i‖ + ‖yk i - yInf‖ := by
    calc
      ‖zk i - yInf‖ = ‖(zk i - yk i) + (yk i - yInf)‖ := by abel_nf
      _ ≤ ‖zk i - yk i‖ + ‖yk i - yInf‖ := norm_add_le _ _
  linarith

end DistanceFilterBounds

end Papers.arxiv_2403_06502
