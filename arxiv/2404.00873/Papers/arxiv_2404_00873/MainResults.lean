module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhao, Xiao-Dong Zhang, "Localized
   version of hypergraph Erdős-Gallai Theorem", arXiv:2404.00873,
   https://arxiv.org/abs/2404.00873v1, DOI: https://doi.org/10.1016/j.disc.2024.114293. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2404_00873.GraphLocalized
public import Papers.arxiv_2404_00873.ShortPathGoodSet
public import Papers.arxiv_2404_00873.LongPathGoodSet
public import Papers.arxiv_2404_00873.SmallUniformPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized Hypergraph Erdős–Gallai Theorem, Extremal Characterizations, and Corollaries

This module formalizes the localized hypergraph Erdős–Gallai inequality, the complete equality
characterizations for connected and general finite $r$-uniform hypergraphs ($r \ge 3$), the
resulting upper bounds on the Berge-path extremal numbers $\mathrm{ex}_r(n, \mathcal{BP}_k)$, and
concrete intended-domain witnesses for Kai Zhao and Xiao-Dong Zhang, *Localized version of
hypergraph Erdős-Gallai Theorem* (`arXiv:2404.00873`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00873.localizedHypergraphWeightSum`,
  `Papers.arxiv_2404_00873.localizedHypergraphWeightSum_eq_sum_toFinset`,
  `Papers.arxiv_2404_00873.localizedHypergraphWeightSum_toHypergraph`: the localized hyperedge
  weight sum $\sum_{e \in E(\mathcal{H})} 1 / f_r(p_{\mathcal{H}}(e))$ and its finite-sum bridges
  on `Hypergraph V` and `TauCeti.UniformHypergraph r V`.
- `Papers.arxiv_2404_00873.localized_erdos_gallai_connected`,
  `Papers.arxiv_2404_00873.localized_erdos_gallai`,
  `Papers.arxiv_2404_00873.uniform_localized_erdos_gallai_connected`,
  `Papers.arxiv_2404_00873.uniform_localized_erdos_gallai`: the localized Erdős–Gallai
  inequality $\sum_{e \in E(\mathcal{H})} 1 / f_r(p_{\mathcal{H}}(e)) \le n$ for connected and
  general finite $r$-uniform hypergraphs ($r \ge 3$).
- `Papers.arxiv_2404_00873.goodSets_eq_singleton_vertexSet_of_eq`,
  `Papers.arxiv_2404_00873.eq_complete_iff_card_edges_eq_choose`,
  `Papers.arxiv_2404_00873.localized_erdos_gallai_connected_eq_iff`,
  `Papers.arxiv_2404_00873.uniform_localized_erdos_gallai_connected_eq_iff`: unique good-set
  rigidity $\mathcal{S}_r(\mathcal{H}) = \{V(\mathcal{H})\}$ and the connected extremal
  characterization.
- `Papers.arxiv_2404_00873.localized_erdos_gallai_eq_iff`,
  `Papers.arxiv_2404_00873.uniform_localized_erdos_gallai_eq_iff`,
  `Papers.arxiv_2404_00873.localized_erdos_gallai_verbatim_equality_counterexample`: sharp
  componentwise equality characterization for general finite $r$-uniform hypergraphs and the
  `Fin 4` isolated-vertex counterexample.
- `Papers.arxiv_2404_00873.bergeExtremalNumber_pathGraph_le_short`,
  `Papers.arxiv_2404_00873.bergeExtremalNumber_pathGraph_le_short_of_lt`,
  `Papers.arxiv_2404_00873.bergeExtremalNumber_pathGraph_le_long`,
  `Papers.arxiv_2404_00873.bergeExtremalNumber_pathGraph_le_long_of_le`,
  `Papers.arxiv_2404_00873.gyori_katona_lemons_short`,
  `Papers.arxiv_2404_00873.gyori_katona_lemons_long`,
  `Papers.arxiv_2404_00873.davoodi_gyori_methuku_tompkins`: upper bounds on
  $\mathrm{ex}_r(n, \mathcal{BP}_k)$ across short, critical, and long Berge-path regimes.
- `Papers.arxiv_2404_00873.witness_fin4_branch_one_and_strict`,
  `Papers.arxiv_2404_00873.witness_fin5_branch_two`: intended-domain joint non-vacuity witnesses
  on `Fin 4` and `Fin 5`.

## Source correspondence

- `main.tex`, Section 1, Theorem 1.4 (`\label{th1}`, L102–107):
  `gyori_katona_lemons_short`, `gyori_katona_lemons_long`.
- `main.tex`, Section 1, Theorem 1.5 (`\label{th0}`, L111–114):
  `davoodi_gyori_methuku_tompkins`.
- `main.tex`, Section 2, Theorem 2.1 (`\label{th3conn}`, L173–185)
  and Section 4 proof (L688–813, including Claim L768): `localized_erdos_gallai_connected`,
  `uniform_localized_erdos_gallai_connected`, `goodSets_eq_singleton_vertexSet_of_eq`,
  `localized_erdos_gallai_connected_eq_iff`, `uniform_localized_erdos_gallai_connected_eq_iff`.
- `main.tex`, Section 2, Corollary 2.2 (`\label{th3}`, L190–217):
  `localized_erdos_gallai`, `uniform_localized_erdos_gallai`, `localized_erdos_gallai_eq_iff`,
  `uniform_localized_erdos_gallai_eq_iff`,
  `localized_erdos_gallai_verbatim_equality_counterexample`.
- `main.tex`, Section 2, Corollary 2.3 (`\label{cor3}`, L219–239):
  `bergeExtremalNumber_pathGraph_le_short`, `bergeExtremalNumber_pathGraph_le_long`.

## Formalization Notes

- In `main.tex`, Corollary 2.2 (`\label{th3}`, L197–216), the
  componentwise equality characterization invokes Theorem 2.1 on each connected component
  $\mathcal{C}_i$ (L206–210) without explicitly recording Theorem 2.1's standing order condition
  $|V(\mathcal{C}_i)| \ge r$ (which excludes isolated vertices). An isolated vertex forms a
  singleton component $\mathcal{C} = \{v\}$ of order $1 \ne r + 1$ on which $E(\mathcal{C}) =
  \emptyset$ has size $0 = \binom{1}{r}$, vacuously satisfying condition (ii) while contributing
  $0 < 1 = |V(\mathcal{C})|$ to $\sum_{e \in E(\mathcal{H})} 1 / f_r(p_{\mathcal{H}}(e))$. On
  `Fin 4` with $r = 3$, the $3$-uniform hypergraph with sole hyperedge $\{0, 1, 2\}$ has
  components $\{0, 1, 2\}$ and $\{3\}$, both satisfying condition (ii), while its localized weight
  sum is $3 \ne 4$ (`localized_erdos_gallai_verbatim_equality_counterexample`). Including
  $r \le |V(\mathcal{C})|$ on each component yields the sharp necessary and sufficient condition
  (`localized_erdos_gallai_eq_iff`, `uniform_localized_erdos_gallai_eq_iff`).
-/

public section

namespace Papers.arxiv_2404_00873

open Finset Hypergraph
open scoped Finset

/-! ### Localized hyperedge weight sum and finite-sum bridges -/

section WeightSum

variable {V : Type*}

/-- The localized hyperedge weight sum `∑_{e ∈ E(H)} 1 / f_r(p_H(e))` of a hypergraph `H`. -/
noncomputable def localizedHypergraphWeightSum (r : ℕ) (H : Hypergraph V) : ℝ :=
  ∑' e : E(H), (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e.1)

/-- Definitional unfolding of `localizedHypergraphWeightSum`. -/
lemma localizedHypergraphWeightSum_def (r : ℕ) (H : Hypergraph V) :
    localizedHypergraphWeightSum r H =
      ∑' e : E(H), (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e.1) := by rfl

/-- For a hypergraph `H` with finitely many hyperedges, `localizedHypergraphWeightSum r H` equals
the finite sum over `hE.toFinset`. -/
theorem localizedHypergraphWeightSum_eq_sum_toFinset (r : ℕ) {H : Hypergraph V}
    (hE : E(H).Finite) :
    localizedHypergraphWeightSum r H =
      ∑ e ∈ hE.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) := by
  rw [localizedHypergraphWeightSum_def]
  let _ : Fintype E(H) := hE.fintype
  rw [tsum_fintype]
  exact Finset.sum_bij (fun (e : E(H)) _ ↦ e.1) (fun e _ ↦ hE.mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, hE.mem_toFinset.mp he⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- On any `r`-uniform hypergraph `H : TauCeti.UniformHypergraph r V`, the localized weight sum of
`H.toHypergraph` equals the finite sum over `H.edges`. -/
@[simp]
theorem localizedHypergraphWeightSum_toHypergraph {r : ℕ} (H : TauCeti.UniformHypergraph r V) :
    localizedHypergraphWeightSum r H.toHypergraph =
      ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) := by
  classical
  have hE : E(H.toHypergraph).Finite := by
    rw [H.toHypergraph_edgeSet]
    exact (H.edges.finite_toSet.image fun f : Finset V ↦ (f : Set V)).subset fun _ he ↦ by
      rcases he with ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE]
  symm
  refine Finset.sum_bij (fun (f : Finset V) _ ↦ (f : Set V))
    (fun f hf ↦ hE.mem_toFinset.mpr (H.coe_mem_toHypergraph_edgeSet.mpr hf))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
    (fun f _ ↦ by rw [uniformEdgeBergePathWeight_apply])
  rcases H.toHypergraph_edgeSet ▸ hE.mem_toFinset.mp he with ⟨f, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

end WeightSum

/-! ### Private component, vertex-deletion, and path-extension structural helpers -/

section StructuralHelpers

variable {V : Type*}

private lemma induce_component_vertexSet {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    V(H.induce C) = C := by
  rw [induce_vertexSet, Set.inter_eq_right.mpr (H.subset_vertexSet_of_mem_components hC)]

private lemma induce_component_order {H : Hypergraph V} {C : Set V} (hC : C ∈ H.components) :
    (H.induce C).order = C.ncard := by
  rw [order_def, induce_component_vertexSet hC]

private lemma induce_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (X : Set V) :
    (H.induce X).IsUniform r :=
  fun e he ↦ hu e (mem_induce_edgeSet_iff.mp he).1

private lemma induce_component_isConnected {H : Hypergraph V} {C : Set V}
    (hC : C ∈ H.components) : (H.induce C).IsConnected := by
  have hVC : V(H.induce C) = C := induce_component_vertexSet hC
  rw [isConnected_def, hVC]
  refine ⟨H.nonempty_of_mem_components hC, fun u hu v hv ↦ ?_⟩
  have hreach : H.VertReachable u v := by
    rw [← H.mem_componentOf_iff, H.componentOf_eq_of_mem_components hC hu]; exact hv
  obtain ⟨_, _, hrel⟩ := (H.vertReachable_def u v).mp hreach
  have hstep : ∀ {x : V}, Relation.ReflTransGen H.Adj u x → (H.induce C).VertReachable u x := by
    intro x hux
    induction hux with
    | refl => exact VertReachable.refl (hVC.symm ▸ hu)
    | @tail x y _ hadj ih =>
      obtain ⟨e, he, hx, hy⟩ := hadj
      have hxC : x ∈ C := hVC ▸ VertReachable.mem_right ih
      have heC : e ⊆ C := H.componentOf_eq_of_mem_components hC hxC ▸
        H.subset_componentOf_of_mem_edgeSet he hx
      exact VertReachable.trans ih
        (VertReachable.of_mem_edgeSet (mem_induce_edgeSet_iff.mpr ⟨he, heC⟩) hx hy)
  exact hstep hrel

private lemma order_eq_sum_components {H : Hypergraph V} (hV : V(H).Finite) :
    H.order = ∑ C ∈ (H.finite_components hV).toFinset, C.ncard := by
  classical
  let hCfin := H.finite_components hV
  let part : Set V → Finset V := fun C ↦ hV.toFinset.filter (· ∈ C)
  have hdisj : (hCfin.toFinset : Set (Set V)).PairwiseDisjoint part := fun C₁ hC₁ C₂ hC₂ hne ↦ by
    have hd := H.pairwiseDisjoint_components (hCfin.mem_toFinset.mp hC₁)
      (hCfin.mem_toFinset.mp hC₂) hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp hd (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  have hunion : hCfin.toFinset.biUnion part = hV.toFinset := by
    ext x; simp only [part, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨_, _, hxV, _⟩ ↦ hxV,
      fun hxV ↦ ⟨H.componentOf x, H.componentOf_mem_components hxV, hxV,
        H.mem_componentOf_self hxV⟩⟩
  rw [order_def, Set.ncard_eq_toFinset_card V(H) hV, ← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCV := H.subset_vertexSet_of_mem_components (hCfin.mem_toFinset.mp hC)
  have hcoe : ((part C : Finset V) : Set V) = C := by
    ext x; simp only [part, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hCV hx, hx⟩⟩
  rw [← Set.ncard_coe_finset, hcoe]

private lemma localizedHypergraphWeightSum_eq_sum_components (r : ℕ) {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    localizedHypergraphWeightSum r H =
      ∑ C ∈ (H.finite_components hV).toFinset, localizedHypergraphWeightSum r (H.induce C) := by
  classical
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  let hCfin := H.finite_components hV
  let partE : Set V → Finset (Set V) := fun C ↦ hE.toFinset.filter (· ⊆ C)
  have hdisj : (hCfin.toFinset : Set (Set V)).PairwiseDisjoint partE :=
    fun C₁ hC₁ C₂ hC₂ hneC ↦ by
      have hd := H.pairwiseDisjoint_components (hCfin.mem_toFinset.mp hC₁)
        (hCfin.mem_toFinset.mp hC₂) hneC
      exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
        obtain ⟨heE, hsub₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨x, hxe⟩ := hne e (hE.mem_toFinset.mp heE)
        exact Set.disjoint_left.mp hd (hsub₁ hxe) ((Finset.mem_filter.mp he₂).2 hxe)
  have hunion : hCfin.toFinset.biUnion partE = hE.toFinset := by
    ext e; simp only [partE, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨_, _, heE, _⟩ ↦ heE, fun heE ↦ ?_⟩
    obtain ⟨x, hxe⟩ := hne e heE
    exact ⟨H.componentOf x, H.componentOf_mem_components (H.mem_vertexSet_of_mem_edgeSet heE hxe),
      heE, H.subset_componentOf_of_mem_edgeSet heE hxe⟩
  rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE, ← hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCmem : C ∈ H.components := hCfin.mem_toFinset.mp hC
  have hEC : E(H.induce C).Finite :=
    (H.induce C).finite_edgeSet_of_finite_vertexSet (hV.subset (H.isSubhypergraph_induce C).1)
  have hset_eq : partE C = hEC.toFinset := by
    ext e; simp [partE, mem_induce_edgeSet_iff]
  rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEC, hset_eq]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heC : e ∈ E(H.induce C) := hEC.mem_toFinset.mp he
  rw [edgeBergePathWeight_induce_component hV hCmem heC (hne e (mem_induce_edgeSet_iff.mp heC).1)]

private lemma localizedHypergraphWeightSum_eq_zero_of_order_lt {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform r) (hlt : H.order < r) :
    localizedHypergraphWeightSum r H = 0 := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hemp : hE.toFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    have heE : e ∈ E(H) := hE.mem_toFinset.mp he
    have hle := Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet heE) hV
    rw [hu.ncard_eq heE, ← order_def] at hle; omega
  rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE, hemp, Finset.sum_empty]

private lemma two_le_maxBergePathLength_of_order_gt {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected) (hgt : r < H.order) :
    2 ≤ maxBergePathLength H := by
  classical
  obtain ⟨u₁, hu₁V, u₂, hu₂V, hu₁₂⟩ := (Set.one_lt_ncard hV).mp (by rw [← order_def]; omega)
  obtain ⟨_, hreach⟩ := isConnected_iff_exists_isPath.mp hconn
  obtain ⟨w₀, _⟩ := hreach hu₁V hu₂V
  have hw₀_pos : 0 < w₀.edges.length := by rw [w₀.length_edges]; exact w₀.length_pos_of_ne hu₁₂
  let e₁ : Set V := w₀.edges[0]'hw₀_pos
  have he₁ : e₁ ∈ E(H) := w₀.mem_edgeSet_of_mem_edges (List.getElem_mem hw₀_pos)
  have hnot_sub : ¬ (V(H) ⊆ e₁) := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (hu.finite_of_mem he₁)
    rw [hu.ncard_eq he₁, ← order_def] at hle; omega
  obtain ⟨z, hzV, hze₁⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨a, hae₁⟩ := (hu.hasNonemptyEdges (by omega)) e₁ he₁
  obtain ⟨p, hp⟩ := hreach (H.mem_vertexSet_of_mem_edgeSet he₁ hae₁) hzV
  obtain ⟨v₁, hv₁_e₁, q, _, _, hq_only⟩ :=
    hp.exists_suffix_disjoint_tail ⟨a, p.start_mem_vertices, hae₁⟩
  cases q with
  | nil => exact absurd hv₁_e₁ hze₁
  | @cons _ v₂ _ e₂ he₂ hv₁_e₂ hv₂_e₂ hne₁₂ q' =>
    have hv₂_not_e₁ : v₂ ∉ e₁ := fun hv₂_e₁ ↦
      hne₁₂ (hq_only v₂ (List.mem_cons_of_mem _ q'.start_mem_vertices) hv₂_e₁).symm
    have he₁₂ : e₁ ≠ e₂ := fun hEq ↦ hv₂_not_e₁ (hEq ▸ hv₂_e₂)
    obtain ⟨b₁, hb₁, b₂, hb₂, hbne⟩ :=
      (Set.one_lt_ncard (hu.finite_of_mem he₁)).mp (by rw [hu.ncard_eq he₁]; omega)
    obtain ⟨u₀, hu₀_e₁, hu₀_ne_v₁⟩ : ∃ u₀ ∈ e₁, u₀ ≠ v₁ :=
      if hb₁v : b₁ = v₁ then ⟨b₂, hb₂, fun h ↦ hbne (hb₁v.trans h.symm)⟩ else ⟨b₁, hb₁, hb₁v⟩
    have hu₀_ne_v₂ : u₀ ≠ v₂ := fun hEq ↦ hv₂_not_e₁ (hEq ▸ hu₀_e₁)
    let w₂ : H.Walk u₀ v₂ :=
      Walk.cons e₁ he₁ hu₀_e₁ hv₁_e₁ hu₀_ne_v₁ (Walk.single e₂ he₂ hv₁_e₂ hv₂_e₂ hne₁₂)
    have hw₂ : w₂.IsPath := by
      rw [Walk.isPath_iff]
      simp [w₂, Walk.vertices_cons, Walk.vertices_single, Walk.edges_cons, Walk.edges_single,
        hu₀_ne_v₁, hu₀_ne_v₂, hne₁₂, he₁₂]
    simpa [w₂, Walk.length_cons, Walk.length_single] using
      Walk.IsPath.length_le_maxBergePathLength hw₂ hV

private lemma goodSet_deleteVerts_step {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hk1 : 1 ≤ maxBergePathLength H)
    {S : Set V} (hS : S ∈ goodSets r H)
    (hIH : localizedHypergraphWeightSum r (deleteVerts H S) ≤ ((deleteVerts H S).order : ℝ)) :
    localizedHypergraphWeightSum r H ≤ (H.order : ℝ) ∧
      (localizedHypergraphWeightSum r H = (H.order : ℝ) →
        localizedHypergraphWeightSum r (deleteVerts H S) = ((deleteVerts H S).order : ℝ) ∧
        ∀ e ∈ E(deleteVerts H S),
          edgeBergePathWeight H e = edgeBergePathWeight (deleteVerts H S) e) := by
  classical
  obtain ⟨hSV, _, hwS, hcardS⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hS)
  let H' := deleteVerts H S
  have hV' : V(H').Finite := finite_vertexSet_deleteVerts hV S
  have hu' : H'.IsUniform r := isUniform_deleteVerts hu S
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hE' : E(H').Finite := H'.finite_edgeSet_of_finite_vertexSet hV'
  have hN : (incEdgesSet H S).Finite := finite_incEdgesSet hV S
  have hdisjF : Disjoint hE'.toFinset hN.toFinset :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
      Set.disjoint_left.mp (disjoint_deleteVerts_edgeSet_incEdgesSet H S)
        (hE'.mem_toFinset.mp he₁) (hN.mem_toFinset.mp he₂)
  have hunionF : hE'.toFinset ∪ hN.toFinset = hE.toFinset := by
    ext e; dsimp only [H']
    simp only [Finset.mem_union, Set.Finite.mem_toFinset, ← Set.mem_union,
      edgeSet_eq_deleteVerts_union_incEdgesSet]
  have hsplit :
      localizedHypergraphWeightSum r H =
        (∑ e ∈ hE'.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e)) +
          ∑ e ∈ hN.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) := by
    rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE, ← hunionF, Finset.sum_union hdisjF]
  have hfk_pos : 0 < edgeWeightFn r (maxBergePathLength H) := edgeWeightFn_pos hr hk1
  have hsumN :
      (∑ e ∈ hN.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e)) ≤
        (S.ncard : ℝ) := by
    have hcongr : ∀ e ∈ hN.toFinset,
        (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) =
          (1 : ℝ) / edgeWeightFn r (maxBergePathLength H) :=
      fun e he ↦ by rw [hwS e (hN.mem_toFinset.mp he)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hN, mul_one_div, div_le_iff₀ hfk_pos, mul_comm]
    exact hcardS
  have hterm_le : ∀ e ∈ hE'.toFinset,
      (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) ≤
        (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H' e) := fun e he ↦ by
    have he' : e ∈ E(H') := hE'.mem_toFinset.mp he
    have h1' : 1 ≤ edgeBergePathWeight H' e :=
      one_le_edgeBergePathWeight hV' he' (by rw [hu'.ncard_eq he']; omega)
    exact one_div_le_one_div_of_le (edgeWeightFn_pos hr h1') (edgeWeightFn_mono hr h1'
      (edgeBergePathWeight_mono_of_isSubhypergraph (isSubhypergraph_deleteVerts H S) hV e))
  have hsumH' :
      (∑ e ∈ hE'.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e)) ≤
        localizedHypergraphWeightSum r H' := by
    rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE']; exact Finset.sum_le_sum hterm_le
  have hS_le : S.ncard ≤ H.order := order_def H ▸ Set.ncard_le_ncard hSV hV
  have hord : (H'.order : ℝ) + (S.ncard : ℝ) = (H.order : ℝ) := by
    rw [order_deleteVerts hV hSV, Nat.cast_sub hS_le, sub_add_cancel]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have heq_H' : localizedHypergraphWeightSum r H' = (H'.order : ℝ) := by linarith
  have heq_sum :
      (∑ e ∈ hE'.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e)) =
        ∑ e ∈ hE'.toFinset, (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H' e) := by
    rw [← localizedHypergraphWeightSum_eq_sum_toFinset r hE']; linarith
  refine ⟨heq_H', fun e he' ↦ ?_⟩
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp heq_sum e (hE'.mem_toFinset.mpr he')
  have h1' : 1 ≤ edgeBergePathWeight H' e :=
    one_le_edgeBergePathWeight hV' he' (by rw [hu'.ncard_eq he']; omega)
  have h1 : 1 ≤ edgeBergePathWeight H e :=
    h1'.trans (edgeBergePathWeight_mono_of_isSubhypergraph (isSubhypergraph_deleteVerts H S) hV e)
  have hf_eq : edgeWeightFn r (edgeBergePathWeight H e) =
      edgeWeightFn r (edgeBergePathWeight H' e) := by
    simpa only [one_div, inv_inj] using hterm_eq
  exact (edgeWeightFn_strictMonoOn hr).injOn h1 h1' hf_eq

private lemma exists_boundary_edge_of_mem_components_deleteVerts {H : Hypergraph V}
    (hconn : H.IsConnected) {S : Set V} (hSV : S ⊆ V(H)) (hSne : S.Nonempty)
    {C : Set V} (hC : C ∈ (deleteVerts H S).components) :
    ∃ h ∈ E(H), ∃ u₀ ∈ h ∩ C, ∃ v₀ ∈ h ∩ S, True := by
  let H' := deleteVerts H S
  obtain ⟨c₀, hc₀C⟩ := H'.nonempty_of_mem_components hC
  have hCV' : C ⊆ V(H') := H'.subset_vertexSet_of_mem_components hC
  have hc₀V : c₀ ∈ V(H) := (deleteVerts_vertexSet H S ▸ hCV' hc₀C).1
  obtain ⟨s₀, hs₀S⟩ := hSne
  obtain ⟨_, hreach⟩ := isConnected_iff_exists_isPath.mp hconn
  obtain ⟨p, hp⟩ := hreach hc₀V (hSV hs₀S)
  obtain ⟨u₀, hu₀C, q, _, _, hq_only⟩ :=
    hp.exists_suffix_disjoint_tail ⟨c₀, p.start_mem_vertices, hc₀C⟩
  cases q with
  | nil => exact absurd hs₀S (deleteVerts_vertexSet H S ▸ hCV' hu₀C).2
  | @cons _ w _ h hh hu₀_h hw_h hne q' =>
    have hnot_disj : ¬ Disjoint h S := fun hdisj ↦ by
      have hh' : h ∈ E(H') := mem_deleteVerts_edgeSet_iff.mpr ⟨hh, hdisj⟩
      have hhC : h ⊆ C := H'.componentOf_eq_of_mem_components hC hu₀C ▸
        H'.subset_componentOf_of_mem_edgeSet hh' hu₀_h
      exact hne (hq_only w (List.mem_cons_of_mem _ q'.start_mem_vertices) (hhC hw_h)).symm
    obtain ⟨v₀, hv₀_h, hv₀_S⟩ := Set.not_disjoint_iff.mp hnot_disj
    exact ⟨h, hh, u₀, ⟨hu₀_h, hu₀C⟩, v₀, ⟨hv₀_h, hv₀_S⟩, trivial⟩

private lemma false_of_boundary_extension {H : Hypergraph V} (hV : V(H).Finite)
    {S C h : Set V} {u₀ v₀ y : V} (hh : h ∈ E(H)) (hu₀_h : u₀ ∈ h) (hv₀_h : v₀ ∈ h)
    (hv₀_S : v₀ ∈ S) (hC : C ∈ (deleteVerts H S).components)
    (P_C : ((deleteVerts H S).induce C).Walk u₀ y) (hPC : P_C.IsPath)
    {e₀ : Set V} (he₀_edges : e₀ ∈ P_C.edges)
    (hw_eq : edgeBergePathWeight H e₀ = edgeBergePathWeight (deleteVerts H S) e₀)
    (hw_le : edgeBergePathWeight ((deleteVerts H S).induce C) e₀ ≤ P_C.length) : False := by
  let H' := deleteVerts H S
  let H_C := H'.induce C
  have hsubH : H_C.IsSubhypergraph H :=
    (H'.isSubhypergraph_induce C).trans (isSubhypergraph_deleteVerts H S)
  have hCV' : C ⊆ V(H') := H'.subset_vertexSet_of_mem_components hC
  have hv₀_not_C : v₀ ∉ C := fun hv₀C ↦ (deleteVerts_vertexSet H S ▸ hCV' hv₀C).2 hv₀_S
  have hv₀_ne_u₀ : v₀ ≠ u₀ := fun hEq ↦
    hv₀_not_C (hEq ▸ (induce_component_vertexSet hC ▸ P_C.start_mem))
  let P_H : H.Walk u₀ y := P_C.ofSubhypergraph hsubH
  have hv₀_not_vert : v₀ ∉ P_H.vertices := by
    rw [P_C.vertices_ofSubhypergraph hsubH]
    exact fun hmem ↦ hv₀_not_C (induce_component_vertexSet hC ▸
      P_C.mem_vertexSet_of_mem_vertices hmem)
  have hh_not_edges : h ∉ P_H.edges := by
    rw [P_C.edges_ofSubhypergraph hsubH]
    intro hmem
    have hh' : h ∈ E(H') := (mem_induce_edgeSet_iff.mp (P_C.mem_edgeSet_of_mem_edges hmem)).1
    exact Set.disjoint_left.mp (mem_deleteVerts_edgeSet_iff.mp hh').2 hv₀_h hv₀_S
  let Q : H.Walk v₀ y := Walk.cons h hh hv₀_h hu₀_h hv₀_ne_u₀ P_H
  have hPH : P_H.IsPath := hPC.ofSubhypergraph hsubH
  have hQ : Q.IsPath := Walk.isPath_iff.mpr ⟨by simp [Q, hv₀_not_vert, hPH.1],
    by simp [Q, hh_not_edges, hPH.2]⟩
  have he₀_C : e₀ ∈ E(H_C) := P_C.mem_edgeSet_of_mem_edges he₀_edges
  obtain ⟨x, _, _, _, _, hxe₀, _⟩ := P_C.exists_mem_vertices_of_mem_edges he₀_edges
  have hcomp_wt :=
    edgeBergePathWeight_induce_component (finite_vertexSet_deleteVerts hV S) hC he₀_C ⟨x, hxe₀⟩
  have hlen_le := Walk.IsPath.length_le_edgeBergePathWeight hQ hV
    (by simp [Q, P_H, he₀_edges] : e₀ ∈ Q.edges)
  simp only [Q, P_H, Walk.length_cons, Walk.length_ofSubhypergraph] at hlen_le
  omega

end StructuralHelpers

/-! ### Localized hypergraph Erdős–Gallai inequality -/

section Inequality

variable {V : Type*}

private lemma sum_components_le_order {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r) (hV : V(H).Finite)
    (hu : H.IsUniform r)
    (hconn_bound : ∀ {G : Hypergraph V}, V(G).Finite → G.IsUniform r → G.IsConnected →
      r ≤ G.order → G.order ≤ H.order → localizedHypergraphWeightSum r G ≤ (G.order : ℝ)) :
    localizedHypergraphWeightSum r H ≤ (H.order : ℝ) := by
  rw [localizedHypergraphWeightSum_eq_sum_components r hV (hu.hasNonemptyEdges (by omega)),
    order_eq_sum_components hV, Nat.cast_sum]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  have hCm : C ∈ H.components := (H.finite_components hV).mem_toFinset.mp hC
  have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
  have huC : (H.induce C).IsUniform r := induce_isUniform hu C
  have hordC : (H.induce C).order = C.ncard := induce_component_order hCm
  by_cases hlt : C.ncard < r
  · rw [localizedHypergraphWeightSum_eq_zero_of_order_lt hVC huC (hordC ▸ hlt)]; positivity
  · have hle_n : (H.induce C).order ≤ H.order :=
      hordC.trans_le
        (order_def H ▸ Set.ncard_le_ncard (H.subset_vertexSet_of_mem_components hCm) hV)
    exact hordC ▸ hconn_bound hVC huC (induce_component_isConnected hCm)
      (hordC ▸ Nat.le_of_not_lt hlt) hle_n

/-- Connected localized hypergraph Erdős–Gallai inequality on `Hypergraph V`: for every finite
connected `r`-uniform hypergraph `H` with `3 ≤ r ≤ H.order`,
`localizedHypergraphWeightSum r H ≤ H.order`. -/
theorem localized_erdos_gallai_connected {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hn : r ≤ H.order) (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected) :
    localizedHypergraphWeightSum r H ≤ (H.order : ℝ) := by
  suffices h : ∀ (n : ℕ) {G : Hypergraph V}, V(G).Finite → G.IsUniform r → G.IsConnected →
      r ≤ n → G.order = n → localizedHypergraphWeightSum r G ≤ (n : ℝ) from
    h H.order hV hu hconn hn rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hVG huG hconnG hrn hord
    have hEG : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet hVG
    rcases eq_or_lt_of_le hrn with hr_eq | hgt
    · have hsize : G.size ≤ 1 := by simpa [hord, ← hr_eq] using size_le_choose_order hVG huG
      rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEG]
      have hcongr : ∀ e ∈ hEG.toFinset,
          (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight G e) = (r : ℝ) := fun e he ↦ by
        have heE : e ∈ E(G) := hEG.mem_toFinset.mp he
        have h1 : 1 ≤ edgeBergePathWeight G e :=
          one_le_edgeBergePathWeight hVG heE (by rw [huG.ncard_eq heE]; omega)
        have hle1 : edgeBergePathWeight G e ≤ 1 := by
          rw [edgeBergePathWeight_def]
          obtain ⟨a, ha, b, hb, hab⟩ :=
            (Set.one_lt_ncard (huG.finite_of_mem heE)).mp (by rw [huG.ncard_eq heE]; omega)
          exact csSup_le ⟨1, a, b, Walk.single e heE ha hb hab,
            Walk.isPath_single e heE ha hb hab, by simp, by simp⟩ fun _ ⟨_, _, w, hw, _, hk⟩ ↦
              hk ▸ (Walk.IsPath.length_le_size hw hVG).trans hsize
        rw [le_antisymm hle1 h1, edgeWeightFn_one, one_div_one_div]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card E(G) hEG, ← size_def, ← hr_eq]
      have hsizeR : (G.size : ℝ) ≤ 1 := by exact_mod_cast hsize
      nlinarith
    · have hk2 : 2 ≤ maxBergePathLength G :=
        two_le_maxBergePathLength_of_order_gt (by omega) hVG huG hconnG (hord ▸ hgt)
      obtain ⟨S, hS⟩ : (goodSets r G).Nonempty := by
        rcases le_or_gt (maxBergePathLength G) r with hkr | hrk
        · exact nonempty_goodSets_of_le hVG hr huG hconnG (by omega) hkr
        · exact nonempty_goodSets_of_gt hVG hr hrk huG hconnG
      obtain ⟨hSV, hSne, -, -⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hS)
      have hS_pos : 0 < S.ncard := Set.Nonempty.ncard_pos (hVG.subset hSV) hSne
      have hlt' : (deleteVerts G S).order < n := by rw [order_deleteVerts hVG hSV]; omega
      have hIH :
          localizedHypergraphWeightSum r (deleteVerts G S) ≤ ((deleteVerts G S).order : ℝ) :=
        sum_components_le_order hr (finite_vertexSet_deleteVerts hVG S)
          (isUniform_deleteVerts huG S)
          fun {K} hVK huK hconnK hrK hleK ↦ ih K.order (by omega) hVK huK hconnK hrK rfl
      exact hord ▸ (goodSet_deleteVerts_step hr hVG huG (by omega) hS hIH).1

/-- Localized hypergraph Erdős–Gallai inequality on `Hypergraph V`: for every finite `r`-uniform
hypergraph `H` with `3 ≤ r`, `localizedHypergraphWeightSum r H ≤ H.order`. -/
theorem localized_erdos_gallai {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r) (hV : V(H).Finite)
    (hu : H.IsUniform r) :
    localizedHypergraphWeightSum r H ≤ (H.order : ℝ) :=
  sum_components_le_order hr hV hu fun hVG huG hconnG hrG _ ↦
    localized_erdos_gallai_connected hr hrG hVG huG hconnG

/-- Connected localized hypergraph Erdős–Gallai inequality on `TauCeti.UniformHypergraph r V`
(`3 ≤ r ≤ Fintype.card V`). -/
theorem uniform_localized_erdos_gallai_connected {r : ℕ} [Fintype V] (hr : 3 ≤ r)
    (hn : r ≤ Fintype.card V) (H : TauCeti.UniformHypergraph r V)
    (hconn : H.toHypergraph.IsConnected) :
    ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) ≤
      (Fintype.card V : ℝ) := by
  have hord : H.toHypergraph.order = Fintype.card V := by
    rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa [localizedHypergraphWeightSum_toHypergraph, hord] using
    localized_erdos_gallai_connected hr (hord.symm ▸ hn) (Set.toFinite _) H.isUniform_toHypergraph
      hconn

/-- Localized hypergraph Erdős–Gallai inequality on `TauCeti.UniformHypergraph r V`: for every
finite `r`-uniform hypergraph `H` (`3 ≤ r`),
`∑_{e ∈ H.edges} 1 / f_r(p_H(e)) ≤ Fintype.card V`. -/
theorem uniform_localized_erdos_gallai {r : ℕ} [Fintype V] (hr : 3 ≤ r)
    (H : TauCeti.UniformHypergraph r V) :
    ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) ≤
      (Fintype.card V : ℝ) := by
  have hord : H.toHypergraph.order = Fintype.card V := by
    rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa [localizedHypergraphWeightSum_toHypergraph, hord] using
    localized_erdos_gallai hr (Set.toFinite _) H.isUniform_toHypergraph

end Inequality

/-! ### Extremal equality characterizations (connected and general) and counterexample -/

section EqualityCharacterization

variable {V : Type*}

private lemma sum_eq_order_of_extremal_branch {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hn : r ≤ H.order) (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hbranch :
      (H.order = r + 1 ∧ ((1 ≤ H.size ∧ H.size ≤ r - 1) ∨ H.size = r + 1)) ∨
        (H.order ≠ r + 1 ∧ IsCompleteUniform H r)) :
    localizedHypergraphWeightSum r H = (H.order : ℝ) := by
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have hcomplete_case :
      IsCompleteUniform H r → localizedHypergraphWeightSum r H = (H.order : ℝ) :=
    fun hc ↦ by
      rcases eq_or_lt_of_le hn with hord_eq | hlt
      · obtain ⟨hsize, -, hw⟩ := isCompleteUniform_order_eq (by omega) hV hc hord_eq.symm
        rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE]
        have hcongr : ∀ e ∈ hE.toFinset,
            (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) = (r : ℝ) := fun e he ↦ by
          rw [hw e (hE.mem_toFinset.mp he), edgeWeightFn_one, one_div_one_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card E(H) hE, ← size_def, hsize, ← hord_eq]; ring
      · obtain ⟨-, -, -, hw⟩ := isCompleteUniform_of_lt_order (by omega) hV hc hlt
        have hsize : H.size = H.order.choose r :=
          (isCompleteUniform_iff_size_eq_choose hV hu).mp hc
        rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE]
        have hcongr : ∀ e ∈ hE.toFinset,
            (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) =
              (r : ℝ) / (((H.order - 1).choose (r - 1) : ℕ) : ℝ) := fun e he ↦ by
          rw [hw e (hE.mem_toFinset.mp he), edgeWeightFn_of_ge (by omega) (by omega), one_div_div]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          ← Set.ncard_eq_toFinset_card E(H) hE, ← size_def, hsize]
        have hmul : H.order * (H.order - 1).choose (r - 1) = H.order.choose r * r := by
          have h := Nat.add_one_mul_choose_eq (H.order - 1) (r - 1)
          rwa [show H.order - 1 + 1 = H.order by omega, show r - 1 + 1 = r by omega] at h
        have hmulR : (H.order : ℝ) * (((H.order - 1).choose (r - 1) : ℕ) : ℝ) =
            ((H.order.choose r : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hmul
        have hch_pos : 0 < (H.order - 1).choose (r - 1) := Nat.choose_pos (by omega)
        rw [mul_div_assoc', div_eq_iff (by positivity)]; linarith
  rcases hbranch with ⟨hord_succ, ⟨_, hsize_le⟩ | hsize_succ⟩ | ⟨_, hc⟩
  · have hsize_ge2 : 2 ≤ H.size :=
      two_le_size_of_isConnected_of_order_gt (by omega) hV hu hconn (by omega)
    rw [localizedHypergraphWeightSum_eq_sum_toFinset r hE]
    have hcongr : ∀ e ∈ hE.toFinset,
        (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight H e) =
          ((r : ℝ) + 1) / (H.size : ℝ) := fun e he ↦ by
      rw [edgeBergePathWeight_eq_size_of_order_eq_succ hr hV hu hord_succ (by omega)
        (hE.mem_toFinset.mp he), edgeWeightFn_of_lt (by omega) (by omega), one_div_div]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card E(H) hE, ← size_def, hord_succ, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ (by positivity)]
  · refine hcomplete_case ((isCompleteUniform_iff_size_eq_choose hV hu).mpr ?_)
    rw [hord_succ, Nat.choose_succ_self_right, hsize_succ]
  · exact hcomplete_case hc

private lemma not_goodSet_ncard_lt_of_ih {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (hk1 : 1 ≤ maxBergePathLength H) (heq : localizedHypergraphWeightSum r H = (H.order : ℝ))
    (ih : ∀ {G : Hypergraph V}, V(G).Finite → G.IsUniform r → G.IsConnected →
      r ≤ G.order → G.order < H.order →
      localizedHypergraphWeightSum r G = (G.order : ℝ) →
      (G.order = r + 1 ∧ ((1 ≤ G.size ∧ G.size ≤ r - 1) ∨ G.size = r + 1)) ∨
        (G.order ≠ r + 1 ∧ IsCompleteUniform G r))
    {S : Set V} (hS : S ∈ goodSets r H) (hltS : S.ncard < H.order) : False := by
  classical
  obtain ⟨hSV, hSne, -, -⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hS)
  let H' := deleteVerts H S
  have hV' : V(H').Finite := finite_vertexSet_deleteVerts hV S
  have hu' : H'.IsUniform r := isUniform_deleteVerts hu S
  obtain ⟨heq_H', hw_eq⟩ :=
    (goodSet_deleteVerts_step hr hV hu hk1 hS (localized_erdos_gallai hr hV' hu')).2 heq
  have hord_H' : 0 < H'.order := by rw [order_deleteVerts hV hSV]; omega
  obtain ⟨x₀, hx₀⟩ : V(H').Nonempty := Set.nonempty_of_ncard_ne_zero (order_def H' ▸ hord_H'.ne')
  let C : Set V := H'.componentOf x₀
  have hC : C ∈ H'.components := H'.componentOf_mem_components hx₀
  let hCfin := H'.finite_components hV'
  have hsum_comp :
      ∑ D ∈ hCfin.toFinset, localizedHypergraphWeightSum r (H'.induce D) =
        ∑ D ∈ hCfin.toFinset, (D.ncard : ℝ) := by
    rw [← localizedHypergraphWeightSum_eq_sum_components r hV' (hu'.hasNonemptyEdges (by omega)),
      heq_H', order_eq_sum_components hV', Nat.cast_sum]
  have hle_comp : ∀ D ∈ hCfin.toFinset,
      localizedHypergraphWeightSum r (H'.induce D) ≤ (D.ncard : ℝ) := fun D hD ↦ by
    have hDm : D ∈ H'.components := hCfin.mem_toFinset.mp hD
    simpa [induce_component_order hDm] using
      localized_erdos_gallai hr (hV'.subset (H'.isSubhypergraph_induce D).1)
        (induce_isUniform hu' D)
  have heq_C : localizedHypergraphWeightSum r (H'.induce C) = (C.ncard : ℝ) :=
    (Finset.sum_eq_sum_iff_of_le hle_comp).mp hsum_comp C (hCfin.mem_toFinset.mpr hC)
  let H_C := H'.induce C
  have hVC : V(H_C).Finite := hV'.subset (H'.isSubhypergraph_induce C).1
  have huC : H_C.IsUniform r := induce_isUniform hu' C
  have hconnC : H_C.IsConnected := induce_component_isConnected hC
  have hordC_eq : H_C.order = C.ncard := induce_component_order hC
  have hC_pos : 0 < C.ncard :=
    Set.Nonempty.ncard_pos (hV'.subset (H'.subset_vertexSet_of_mem_components hC))
      (H'.nonempty_of_mem_components hC)
  have hEC_ne : E(H_C).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hEC : E(H_C).Finite := H_C.finite_edgeSet_of_finite_vertexSet hVC
    rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEC, show hEC.toFinset = ∅ by simp [hemp],
      Finset.sum_empty] at heq_C
    have : (0 : ℝ) < (C.ncard : ℝ) := by exact_mod_cast hC_pos
    linarith
  have hr_le_C : r ≤ H_C.order := by
    obtain ⟨e, he⟩ := hEC_ne
    have hle := Set.ncard_le_ncard (H_C.subset_vertexSet_of_mem_edgeSet he) hVC
    rwa [huC.ncard_eq he, ← order_def] at hle
  have hC_lt_n : H_C.order < H.order := by
    have hle' : C.ncard ≤ H'.order :=
      order_def H' ▸ Set.ncard_le_ncard (H'.subset_vertexSet_of_mem_components hC) hV'
    have hS_pos : 0 < S.ncard := Set.Nonempty.ncard_pos (hV.subset hSV) hSne
    rw [hordC_eq]; rw [order_deleteVerts hV hSV] at hle'; omega
  obtain ⟨h, hh, u₀, ⟨hu₀_h, hu₀_C⟩, v₀, ⟨hv₀_h, hv₀_S⟩, -⟩ :=
    exists_boundary_edge_of_mem_components_deleteVerts hconn hSV hSne hC
  have hu₀_VC : u₀ ∈ V(H_C) := (induce_component_vertexSet hC).symm ▸ hu₀_C
  rcases ih hVC huC hconnC hr_le_C hC_lt_n (hordC_eq ▸ heq_C) with
    ⟨hord_succ, ⟨hsz1, hsz_le⟩ | hsz_succ⟩ | ⟨_, hcC⟩
  · obtain ⟨y, P_C, hPC, hPC_len⟩ :=
      exists_isPath_start_length_eq_size_of_isConnected hVC huC hconnC hord_succ hsz1
        (by omega) hu₀_VC
    have hsz2 := two_le_size_of_isConnected_of_order_gt (by omega) hVC huC hconnC (by omega)
    have hpos : 0 < P_C.edges.length := by rw [P_C.length_edges]; omega
    let e₀ := P_C.edges[0]'hpos
    have he₀_edges : e₀ ∈ P_C.edges := List.getElem_mem hpos
    have he₀_EC : e₀ ∈ E(H_C) := P_C.mem_edgeSet_of_mem_edges he₀_edges
    have hwC := edgeBergePathWeight_eq_size_of_order_eq_succ hr hVC huC hord_succ
      (by omega) he₀_EC
    exact false_of_boundary_extension hV hh hu₀_h hv₀_h hv₀_S hC P_C hPC he₀_edges
      (hw_eq e₀ (mem_induce_edgeSet_iff.mp he₀_EC).1) (hwC.trans hPC_len.symm).le
  · have hcC : IsCompleteUniform H_C r := by
      rw [isCompleteUniform_iff_size_eq_choose hVC huC, hord_succ, Nat.choose_succ_self_right]
      exact hsz_succ
    obtain ⟨-, hham, -, hwC⟩ := isCompleteUniform_of_lt_order (by omega) hVC hcC (by omega)
    obtain ⟨y, P_C, hPC, hPC_len, -⟩ := hham u₀ hu₀_VC
    have hpos : 0 < P_C.edges.length := by rw [P_C.length_edges]; omega
    let e₀ := P_C.edges[0]'hpos
    have he₀_edges : e₀ ∈ P_C.edges := List.getElem_mem hpos
    have he₀_EC : e₀ ∈ E(H_C) := P_C.mem_edgeSet_of_mem_edges he₀_edges
    exact false_of_boundary_extension hV hh hu₀_h hv₀_h hv₀_S hC P_C hPC he₀_edges
      (hw_eq e₀ (mem_induce_edgeSet_iff.mp he₀_EC).1) ((hwC e₀ he₀_EC).trans hPC_len.symm).le
  · rcases eq_or_lt_of_le hr_le_C with hord_r | hlt_r
    · obtain ⟨_, _, hwC⟩ := isCompleteUniform_order_eq (by omega) hVC hcC hord_r.symm
      have he₀_EC : V(H_C) ∈ E(H_C) :=
        (isCompleteUniform_iff.mp hcC).2 V(H_C) Set.Subset.rfl hVC (order_def H_C ▸ hord_r.symm)
      obtain ⟨a, ha, b, hb, hab⟩ :=
        (Set.one_lt_ncard hVC).mp (by rw [← order_def, ← hord_r]; omega)
      obtain ⟨y, hy, hyu⟩ : ∃ y ∈ V(H_C), u₀ ≠ y :=
        if hau : u₀ = a then ⟨b, hb, hau ▸ hab⟩ else ⟨a, ha, hau⟩
      let P_C : H_C.Walk u₀ y := Walk.single V(H_C) he₀_EC hu₀_VC hy hyu
      have hw1 : edgeBergePathWeight H_C V(H_C) ≤ P_C.length := by
        rw [hwC V(H_C) he₀_EC]; simp [P_C]
      exact false_of_boundary_extension hV hh hu₀_h hv₀_h hv₀_S hC P_C
        (Walk.isPath_single V(H_C) he₀_EC hu₀_VC hy hyu) (by simp [P_C])
        (hw_eq V(H_C) (mem_induce_edgeSet_iff.mp he₀_EC).1) hw1
    · obtain ⟨-, hham, -, hwC⟩ := isCompleteUniform_of_lt_order (by omega) hVC hcC hlt_r
      obtain ⟨y, P_C, hPC, hPC_len, -⟩ := hham u₀ hu₀_VC
      have hpos : 0 < P_C.edges.length := by rw [P_C.length_edges]; omega
      let e₀ := P_C.edges[0]'hpos
      have he₀_edges : e₀ ∈ P_C.edges := List.getElem_mem hpos
      have he₀_EC : e₀ ∈ E(H_C) := P_C.mem_edgeSet_of_mem_edges he₀_edges
      exact false_of_boundary_extension hV hh hu₀_h hv₀_h hv₀_S hC P_C hPC he₀_edges
        (hw_eq e₀ (mem_induce_edgeSet_iff.mp he₀_EC).1) ((hwC e₀ he₀_EC).trans hPC_len.symm).le

/-- Connected equality characterization on `Hypergraph V`: for a finite connected `r`-uniform
hypergraph `H` with `3 ≤ r ≤ H.order`, `localizedHypergraphWeightSum r H = H.order` holds if and
only if either `H.order = r + 1` with `H.size ∈ [1, r - 1] ∪ {r + 1}`, or `H.order ≠ r + 1` and
`IsCompleteUniform H r`. -/
theorem localized_erdos_gallai_connected_eq_iff {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hn : r ≤ H.order) (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected) :
    localizedHypergraphWeightSum r H = (H.order : ℝ) ↔
      (H.order = r + 1 ∧ ((1 ≤ H.size ∧ H.size ≤ r - 1) ∨ H.size = r + 1)) ∨
        (H.order ≠ r + 1 ∧ IsCompleteUniform H r) := by
  refine ⟨?_, sum_eq_order_of_extremal_branch hr hn hV hu hconn⟩
  suffices h : ∀ (n : ℕ) {G : Hypergraph V}, V(G).Finite → G.IsUniform r → G.IsConnected →
      r ≤ n → G.order = n → localizedHypergraphWeightSum r G = (n : ℝ) →
      (G.order = r + 1 ∧ ((1 ≤ G.size ∧ G.size ≤ r - 1) ∨ G.size = r + 1)) ∨
        (G.order ≠ r + 1 ∧ IsCompleteUniform G r) from
    fun heq ↦ h H.order hV hu hconn hn rfl heq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G hVG huG hconnG hrn hord heq
    have hEG : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet hVG
    rcases eq_or_lt_of_le hrn with hr_eq | hgt_r
    · right
      refine ⟨by omega, (isCompleteUniform_iff_size_eq_choose hVG huG).mpr ?_⟩
      have hsize_le : G.size ≤ 1 := by simpa [hord, ← hr_eq] using size_le_choose_order hVG huG
      have hneE : E(G).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEG,
          show hEG.toFinset = ∅ by simp [hemp], Finset.sum_empty] at heq
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        linarith
      have hsize_pos : 1 ≤ G.size := size_def G ▸ Set.Nonempty.ncard_pos hEG hneE
      rw [hord, ← hr_eq, Nat.choose_self]; omega
    · rcases eq_or_lt_of_le (by omega : r + 1 ≤ n) with hr1_eq | hge_r2
      · left
        refine ⟨hord.trans hr1_eq.symm, ?_⟩
        have hsz2 := two_le_size_of_isConnected_of_order_gt (by omega) hVG huG hconnG (by omega)
        have hsz_le : G.size ≤ r + 1 := by
          simpa [hord, ← hr1_eq, Nat.choose_succ_self_right] using size_le_choose_order hVG huG
        have hne_r : G.size ≠ r := fun hsz_r ↦ by
          rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEG] at heq
          have hcongr : ∀ e ∈ hEG.toFinset,
              (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight G e) = 1 := fun e he ↦ by
            rw [edgeBergePathWeight_eq_size_of_order_eq_succ hr hVG huG (hord.trans hr1_eq.symm)
              hsz_r.le (hEG.mem_toFinset.mp he), hsz_r, edgeWeightFn_self (by omega), div_one]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card E(G) hEG, ← size_def, hsz_r, mul_one] at heq
          have hr_eq_n : r = n := Nat.cast_inj.mp heq
          omega
        rcases eq_or_lt_of_le hsz_le with hEq | hlt'
        · exact Or.inr hEq
        · exact Or.inl ⟨by omega, by omega⟩
      · have hk2 : 2 ≤ maxBergePathLength G :=
          two_le_maxBergePathLength_of_order_gt (by omega) hVG huG hconnG (by omega)
        have hS_eq_V : ∀ {S : Set V}, S ∈ goodSets r G → S = V(G) := fun {S} hS ↦ by
          obtain ⟨hSV, -, -, -⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hS)
          by_contra hneV
          have hltS : S.ncard < G.order :=
            lt_of_le_of_ne (order_def G ▸ Set.ncard_le_ncard hSV hVG) fun hEq ↦
              hneV (Set.eq_of_subset_of_ncard_le hSV (order_def G ▸ hEq.symm.le) hVG)
          exact not_goodSet_ncard_lt_of_ih hr hVG huG hconnG (by omega) (hord.symm ▸ heq)
            (fun hVH huH hconnH hrH hltH heqH ↦
              ih _ (hord ▸ hltH) hVH huH hconnH hrH rfl heqH) hS hltS
        set k := maxBergePathLength G
        obtain ⟨S₀, hS₀⟩ : (goodSets r G).Nonempty := by
          rcases le_or_gt k r with hkr | hrk
          · exact nonempty_goodSets_of_le hVG hr huG hconnG (by omega) hkr
          · exact nonempty_goodSets_of_gt hVG hr hrk huG hconnG
        have hV_good : V(G) ∈ goodSets r G := hS_eq_V hS₀ ▸ hS₀
        obtain ⟨-, -, hwV, -⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hV_good)
        have hincV : incEdgesSet G V(G) = E(G) :=
          incEdgesSet_vertexSet (huG.hasNonemptyEdges (by omega))
        have hsize_eq : (G.size : ℝ) = edgeWeightFn r k * (n : ℝ) := by
          have hsum_eq := heq
          rw [localizedHypergraphWeightSum_eq_sum_toFinset r hEG] at hsum_eq
          have hcongr : ∀ e ∈ hEG.toFinset,
              (1 : ℝ) / edgeWeightFn r (edgeBergePathWeight G e) = (1 : ℝ) / edgeWeightFn r k :=
            fun e he ↦ by rw [hwV e (hincV.symm ▸ hEG.mem_toFinset.mp he)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card E(G) hEG, ← size_def, mul_one_div,
            div_eq_iff (edgeWeightFn_pos hr (by omega)).ne'] at hsum_eq
          linarith
        have hrk : r < k := by
          by_contra hle_r
          have hkr : k ≤ r := Nat.le_of_not_lt hle_r
          obtain ⟨S, _, _, _, hSgood, hScase⟩ :=
            exists_shortPath_goodSet_cases hVG hr huG hconnG (rfl : maxBergePathLength G = k)
              (by omega) hkr
          rw [hS_eq_V (mem_goodSets_iff.mpr hSgood), shortPathGoodSetCase_iff, hincV, ← order_def,
            ← size_def, hord] at hScase
          rcases hScase with ⟨_, _, _⟩ | ⟨hk_r, _, hsz_le⟩ | ⟨hk1, hk_lt, _, hsz_le⟩ | ⟨_, _⟩
          · omega
          · change k = r at hk_r
            rw [hk_r, edgeWeightFn_self (by omega), one_mul] at hsize_eq
            have hsz_n : G.size = n := Nat.cast_inj.mp hsize_eq
            omega
          · rw [edgeWeightFn_of_lt hk1 hk_lt, div_mul_eq_mul_div,
              eq_div_iff (by positivity)] at hsize_eq
            have h1 : (G.size : ℝ) * ((r : ℝ) + 1) ≤ (k : ℝ) * ((r : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hsz_le) (by positivity)
            have h2 : (k : ℝ) * ((r : ℝ) + 1) < (k : ℝ) * (n : ℝ) :=
              mul_lt_mul_of_pos_left (by exact_mod_cast hge_r2) (by positivity)
            linarith
          · omega
        obtain ⟨S, hS, hlt_or_eq⟩ :=
          exists_longPath_goodSet hVG hr hrk huG hconnG (rfl : maxBergePathLength G = k)
        have hn_eq_k1 : n = k + 1 := by
          rcases hlt_or_eq with hltS | hord_k1
          · rw [hS_eq_V hS, ← order_def] at hltS; omega
          · omega
        right
        refine ⟨by omega, (isCompleteUniform_iff_size_eq_choose hVG huG).mpr ?_⟩
        rw [edgeWeightFn_of_ge (by omega) (by omega), hn_eq_k1] at hsize_eq
        have hmul : (k + 1) * k.choose (r - 1) = (k + 1).choose r * r := by
          have h := Nat.add_one_mul_choose_eq k (r - 1)
          rwa [show r - 1 + 1 = r by omega] at h
        have hmulR : ((k + 1 : ℕ) : ℝ) * ((k.choose (r - 1) : ℕ) : ℝ) =
            (((k + 1).choose r : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hmul
        have hrhs : (((k.choose (r - 1) : ℕ) : ℝ) / (r : ℝ)) * ((k + 1 : ℕ) : ℝ) =
            (((k + 1).choose r : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; linarith
        rw [hrhs] at hsize_eq
        rw [hord, hn_eq_k1]
        exact Nat.cast_inj.mp hsize_eq

/-- Unique good-set rigidity at connected equality: for any finite connected `r`-uniform
hypergraph `H` with `3 ≤ r ≤ H.order` attaining `localizedHypergraphWeightSum r H = H.order`,
the family of good vertex subsets satisfies `goodSets r H = {V(H)}`. -/
theorem goodSets_eq_singleton_vertexSet_of_eq {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hn : r ≤ H.order) (hV : V(H).Finite) (hu : H.IsUniform r) (hconn : H.IsConnected)
    (heq : localizedHypergraphWeightSum r H = (H.order : ℝ)) :
    goodSets r H = {V(H)} := by
  have hsub : goodSets r H ⊆ {V(H)} := fun S hS ↦ by
    obtain ⟨hSV, hSne, hwS, hcardS⟩ := isGoodSet_iff.mp (mem_goodSets_iff.mp hS)
    rw [Set.mem_singleton_iff]
    by_contra hneV
    have hltS : S.ncard < H.order :=
      lt_of_le_of_ne (order_def H ▸ Set.ncard_le_ncard hSV hV) fun hEq ↦
        hneV (Set.eq_of_subset_of_ncard_le hSV (order_def H ▸ hEq.symm.le) hV)
    rcases eq_or_lt_of_le hn with hord_r | hgt_r
    · have hc : IsCompleteUniform H r := by
        rcases (localized_erdos_gallai_connected_eq_iff hr hn hV hu hconn).mp heq with
          ⟨h1, _⟩ | ⟨_, hc⟩
        · omega
        · exact hc
      obtain ⟨_, -, hw1⟩ := isCompleteUniform_order_eq (by omega) hV hc hord_r.symm
      have hVE : V(H) ∈ E(H) :=
        (isCompleteUniform_iff.mp hc).2 V(H) Set.Subset.rfl hV (order_def H ▸ hord_r.symm)
      obtain ⟨x, hxS⟩ := hSne
      have hV_in_N : V(H) ∈ incEdgesSet H S := mem_incEdgesSet_iff.mpr ⟨hVE, x, hSV hxS, hxS⟩
      have hk1 : maxBergePathLength H = 1 := (hwS V(H) hV_in_N).symm.trans (hw1 V(H) hVE)
      have hN_pos : 1 ≤ (incEdgesSet H S).ncard :=
        Set.Nonempty.ncard_pos (finite_incEdgesSet hV S) ⟨V(H), hV_in_N⟩
      rw [hk1, edgeWeightFn_one, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hcardS
      have hN1 : (1 : ℝ) * (r : ℝ) ≤ ((incEdgesSet H S).ncard : ℝ) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hN_pos) (by positivity)
      have hltR : (S.ncard : ℝ) < (r : ℝ) := by exact_mod_cast (hord_r.symm ▸ hltS)
      linarith
    · have hk2 : 2 ≤ maxBergePathLength H :=
        two_le_maxBergePathLength_of_order_gt (by omega) hV hu hconn hgt_r
      exact not_goodSet_ncard_lt_of_ih hr hV hu hconn (by omega) heq
        (fun hVG huG hconnG hrG _ heqG ↦
          (localized_erdos_gallai_connected_eq_iff hr hrG hVG huG hconnG).mp heqG) hS hltS
  rcases eq_or_lt_of_le hn with hord_r | hgt_r
  · refine Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ?_)
    have hc : IsCompleteUniform H r := by
      rcases (localized_erdos_gallai_connected_eq_iff hr hn hV hu hconn).mp heq with
        ⟨h1, _⟩ | ⟨_, hc⟩
      · omega
      · exact hc
    obtain ⟨hsize1, -, hw1⟩ := isCompleteUniform_order_eq (by omega) hV hc hord_r.symm
    have hVE : V(H) ∈ E(H) :=
      (isCompleteUniform_iff.mp hc).2 V(H) Set.Subset.rfl hV (order_def H ▸ hord_r.symm)
    have hmax1 : maxBergePathLength H = 1 := by
      refine le_antisymm ?_
        (one_le_maxBergePathLength_of_edgeSet_nonempty hV ⟨V(H), hVE⟩
          fun e he ↦ by rw [hu.ncard_eq he]; omega)
      rw [maxBergePathLength_def]
      obtain ⟨u₀, hu₀⟩ := ((isConnected_def H).mp hconn).1
      exact csSup_le ⟨0, u₀, u₀, Walk.nil hu₀, Walk.isPath_nil hu₀, rfl⟩
        fun _ ⟨_, _, w, hw, hk⟩ ↦ hk ▸ (Walk.IsPath.length_le_size hw hV).trans hsize1.le
    rw [mem_goodSets_iff, isGoodSet_iff]
    refine ⟨Set.Subset.rfl, ((isConnected_def H).mp hconn).1,
      fun e he ↦ (hw1 e (incEdgesSet_subset_edgeSet H V(H) he)).trans hmax1.symm, ?_⟩
    rw [incEdgesSet_vertexSet (hu.hasNonemptyEdges (by omega)), ← size_def, hsize1, ← order_def,
      ← hord_r, hmax1, edgeWeightFn_one,
      one_div_mul_cancel (show (r : ℝ) ≠ 0 by positivity)]
    norm_num
  · have hk2 : 2 ≤ maxBergePathLength H :=
      two_le_maxBergePathLength_of_order_gt (by omega) hV hu hconn hgt_r
    obtain ⟨S, hS⟩ : (goodSets r H).Nonempty := by
      rcases le_or_gt (maxBergePathLength H) r with hkr | hrk
      · exact nonempty_goodSets_of_le hV hr hu hconn (by omega) hkr
      · exact nonempty_goodSets_of_gt hV hr hrk hu hconn
    exact Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hsub hS) ▸ hS))

/-- An `r`-uniform hypergraph `H` on a finite vertex type `V` equals `complete r V` if and only if
`H.edges.card = (Fintype.card V).choose r`. -/
theorem eq_complete_iff_card_edges_eq_choose {r : ℕ} [Fintype V]
    {H : TauCeti.UniformHypergraph r V} :
    H = TauCeti.UniformHypergraph.complete r V ↔ H.edges.card = (Fintype.card V).choose r := by
  rw [← isCompleteUniform_toHypergraph_iff,
    isCompleteUniform_iff_size_eq_choose (Set.toFinite _) H.isUniform_toHypergraph,
    H.toHypergraph_size, order_def, H.toHypergraph_vertexSet, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Connected equality characterization on `TauCeti.UniformHypergraph r V`: for `3 ≤ r ≤ |V|` and
`H.toHypergraph.IsConnected`, the localized hyperedge weight sum equals `Fintype.card V` if and
only if either `Fintype.card V = r + 1` with `H.edges.card ∈ [1, r - 1] ∪ {r + 1}`, or
`Fintype.card V ≠ r + 1` and `H = TauCeti.UniformHypergraph.complete r V`. -/
theorem uniform_localized_erdos_gallai_connected_eq_iff {r : ℕ} [Fintype V] (hr : 3 ≤ r)
    (hn : r ≤ Fintype.card V) {H : TauCeti.UniformHypergraph r V}
    (hconn : H.toHypergraph.IsConnected) :
    (∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) =
      (Fintype.card V : ℝ)) ↔
      (Fintype.card V = r + 1 ∧ ((1 ≤ H.edges.card ∧ H.edges.card ≤ r - 1) ∨
        H.edges.card = r + 1)) ∨
        (Fintype.card V ≠ r + 1 ∧ H = TauCeti.UniformHypergraph.complete r V) := by
  have hord : H.toHypergraph.order = Fintype.card V := by
    rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [← localizedHypergraphWeightSum_toHypergraph, ← hord,
    localized_erdos_gallai_connected_eq_iff hr (hord.symm ▸ hn) (Set.toFinite _)
      H.isUniform_toHypergraph hconn,
    hord, H.toHypergraph_size, isCompleteUniform_toHypergraph_iff]

/-- Componentwise equality characterization on `Hypergraph V` for arbitrary finite `r`-uniform
hypergraphs (`3 ≤ r`): `localizedHypergraphWeightSum r H = H.order` holds if and only if every
connected component `C ∈ H.components` satisfies `r ≤ C.ncard` and the connected extremal
dichotomy on `H.induce C`. -/
theorem localized_erdos_gallai_eq_iff {H : Hypergraph V} {r : ℕ} (hr : 3 ≤ r)
    (hV : V(H).Finite) (hu : H.IsUniform r) :
    localizedHypergraphWeightSum r H = (H.order : ℝ) ↔
      ∀ C ∈ H.components,
        r ≤ C.ncard ∧
          ((C.ncard = r + 1 ∧
            ((1 ≤ (H.induce C).size ∧ (H.induce C).size ≤ r - 1) ∨
              (H.induce C).size = r + 1)) ∨
            (C.ncard ≠ r + 1 ∧ IsCompleteUniform (H.induce C) r)) := by
  let hCfin := H.finite_components hV
  rw [localizedHypergraphWeightSum_eq_sum_components r hV (hu.hasNonemptyEdges (by omega)),
    order_eq_sum_components hV, Nat.cast_sum]
  have hle_comp : ∀ C ∈ hCfin.toFinset,
      localizedHypergraphWeightSum r (H.induce C) ≤ (C.ncard : ℝ) := fun C hC ↦ by
    have hCm : C ∈ H.components := hCfin.mem_toFinset.mp hC
    simpa [induce_component_order hCm] using
      localized_erdos_gallai hr (hV.subset (H.isSubhypergraph_induce C).1) (induce_isUniform hu C)
  rw [Finset.sum_eq_sum_iff_of_le hle_comp]
  constructor
  · intro hall C hC
    have heqC := hall C (hCfin.mem_toFinset.mpr hC)
    have hVC : V(H.induce C).Finite := hV.subset (H.isSubhypergraph_induce C).1
    have huC : (H.induce C).IsUniform r := induce_isUniform hu C
    have hC_pos : 0 < C.ncard :=
      Set.Nonempty.ncard_pos (hV.subset (H.subset_vertexSet_of_mem_components hC))
        (H.nonempty_of_mem_components hC)
    have hrC : r ≤ C.ncard := by
      by_contra hlt; push Not at hlt
      rw [localizedHypergraphWeightSum_eq_zero_of_order_lt hVC huC
        (induce_component_order hC ▸ hlt)] at heqC
      have : (0 : ℝ) < (C.ncard : ℝ) := by exact_mod_cast hC_pos
      linarith
    have hordC := induce_component_order hC
    exact ⟨hrC, by simpa [hordC] using
      (localized_erdos_gallai_connected_eq_iff hr (hordC.symm ▸ hrC) hVC huC
        (induce_component_isConnected hC)).mp (hordC ▸ heqC)⟩
  · intro hall C hC
    have hCm : C ∈ H.components := hCfin.mem_toFinset.mp hC
    obtain ⟨hrC, hbrC⟩ := hall C hCm
    have hordC := induce_component_order hCm
    rw [← hordC]
    exact (localized_erdos_gallai_connected_eq_iff hr (hordC.symm ▸ hrC)
      (hV.subset (H.isSubhypergraph_induce C).1) (induce_isUniform hu C)
      (induce_component_isConnected hCm)).mpr (by simpa [hordC] using hbrC)

/-- Componentwise equality characterization on `TauCeti.UniformHypergraph r V` (`3 ≤ r`):
`∑_{e ∈ H.edges} 1 / f_r(p_H(e)) = Fintype.card V` holds if and only if every connected component
`C ∈ H.toHypergraph.components` satisfies `r ≤ C.ncard` and the connected extremal dichotomy on
`H.toHypergraph.induce C`. -/
theorem uniform_localized_erdos_gallai_eq_iff {r : ℕ} [Fintype V] (hr : 3 ≤ r)
    {H : TauCeti.UniformHypergraph r V} :
    (∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) =
      (Fintype.card V : ℝ)) ↔
      ∀ C ∈ H.toHypergraph.components,
        r ≤ C.ncard ∧
          ((C.ncard = r + 1 ∧
            ((1 ≤ (H.toHypergraph.induce C).size ∧ (H.toHypergraph.induce C).size ≤ r - 1) ∨
              (H.toHypergraph.induce C).size = r + 1)) ∨
            (C.ncard ≠ r + 1 ∧ IsCompleteUniform (H.toHypergraph.induce C) r)) := by
  have hord : H.toHypergraph.order = Fintype.card V := by
    rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [← localizedHypergraphWeightSum_toHypergraph, ← hord,
    localized_erdos_gallai_eq_iff hr (Set.toFinite _) H.isUniform_toHypergraph]

/-- Counterexample showing why `r ≤ C.ncard` (excluding isolated vertices) is essential in the
componentwise equality characterization: on `Fin 4` with `r = 3`, the single-edge hypergraph
`{{0, 1, 2}}` has components `{0, 1, 2}` and `{3}`, every component `C` satisfies `C.ncard ≠ 4`
and `IsCompleteUniform (H.toHypergraph.induce C) 3`, yet the localized weight sum is `3 ≠ 4`. -/
theorem localized_erdos_gallai_verbatim_equality_counterexample :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin 4),
      (∀ C ∈ H.toHypergraph.components,
        C.ncard ≠ 4 ∧ IsCompleteUniform (H.toHypergraph.induce C) 3) ∧
      ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H e) = 3 ∧
      (3 : ℝ) ≠ (Fintype.card (Fin 4) : ℝ) := by
  let e₀ : Finset (Fin 4) := {0, 1, 2}
  let H : TauCeti.UniformHypergraph 3 (Fin 4) := { edges := {e₀}, edge_card := by decide }
  have he₀_mem : (e₀ : Set (Fin 4)) ∈ E(H.toHypergraph) :=
    H.coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_singleton_self e₀)
  have hE_eq : E(H.toHypergraph) = {(e₀ : Set (Fin 4))} := by
    ext e; rw [H.toHypergraph_edgeSet]; simp [H]
  have h3_not_reach : ∀ x : Fin 4, H.toHypergraph.VertReachable 3 x → x = 3 := by
    intro x hreach
    obtain ⟨w⟩ := vertReachable_iff_exists_walk.mp hreach
    cases w with
    | nil => rfl
    | cons f hf h3f _ _ _ =>
      rw [hE_eq, Set.mem_singleton_iff] at hf; subst hf
      change (3 : Fin 4) ∈ (e₀ : Set (Fin 4)) at h3f; simp [e₀] at h3f
  refine ⟨H, ?_, ?_, by norm_num⟩
  · intro C hC
    obtain ⟨u, _, rfl⟩ := H.toHypergraph.mem_components_iff.mp hC
    by_cases hu3 : u = 3
    · subst hu3
      have hC_eq : H.toHypergraph.componentOf 3 = {3} := by
        ext x; rw [H.toHypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
        exact ⟨h3_not_reach x, fun h ↦ h ▸ VertReachable.refl (by simp)⟩
      rw [hC_eq, Set.ncard_singleton]
      refine ⟨by decide, (isCompleteUniform_iff_size_eq_choose (Set.toFinite _)
        (induce_isUniform H.isUniform_toHypergraph {3})).mpr ?_⟩
      have hemp : E(H.toHypergraph.induce {3}) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          obtain ⟨heE, hsub⟩ := mem_induce_edgeSet_iff.mp he
          rw [hE_eq, Set.mem_singleton_iff] at heE; subst heE
          have h0 := hsub (show (0 : Fin 4) ∈ (e₀ : Set (Fin 4)) by decide)
          simp at h0
      have hord1 : (H.toHypergraph.induce {3}).order = 1 := by
        rw [order_def, induce_vertexSet, H.toHypergraph_vertexSet, Set.univ_inter,
          Set.ncard_singleton]
      rw [size_def, hemp, Set.ncard_empty, hord1]; decide
    · have hue₀ : u ∈ (e₀ : Set (Fin 4)) := by fin_cases u <;> simp_all [e₀]
      have hC_eq : H.toHypergraph.componentOf u = (e₀ : Set (Fin 4)) := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_)
          (H.toHypergraph.subset_componentOf_of_mem_edgeSet he₀_mem hue₀)
        rw [H.toHypergraph.mem_componentOf_iff] at hx
        by_contra hxe₀
        have hx3 : x = 3 := by fin_cases x <;> simp_all [e₀]
        subst hx3; exact hu3 (h3_not_reach u hx.symm)
      have hc_e₀ : e₀.card = 3 := by decide
      rw [hC_eq, Set.ncard_coe_finset, hc_e₀]
      refine ⟨by decide, (isCompleteUniform_iff_size_eq_choose (Set.toFinite _)
        (induce_isUniform H.isUniform_toHypergraph (e₀ : Set (Fin 4)))).mpr ?_⟩
      have hsing : E(H.toHypergraph.induce (e₀ : Set (Fin 4))) = {(e₀ : Set (Fin 4))} := by
        ext e; rw [mem_induce_edgeSet_iff, hE_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl; exact Set.Subset.rfl
      have hord3 : (H.toHypergraph.induce (e₀ : Set (Fin 4))).order = 3 := by
        rw [order_def, induce_vertexSet, H.toHypergraph_vertexSet, Set.univ_inter,
          Set.ncard_coe_finset, hc_e₀]
      rw [size_def, hsing, Set.ncard_singleton, hord3]; decide
  · change ∑ e ∈ ({e₀} : Finset (Finset (Fin 4))),
        (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H e) = 3
    rw [Finset.sum_singleton, uniformEdgeBergePathWeight_apply]
    have hsz1 : H.toHypergraph.size = 1 := by rw [H.toHypergraph_size]; decide
    have hw1 : edgeBergePathWeight H.toHypergraph (e₀ : Set (Fin 4)) = 1 := by
      refine le_antisymm ?_
        (one_le_edgeBergePathWeight (Set.toFinite _) he₀_mem
          (by rw [Set.ncard_coe_finset]; decide))
      rw [edgeBergePathWeight_def]
      refine csSup_le ⟨1, 0, 1,
        Walk.single (e₀ : Set (Fin 4)) he₀_mem (by decide) (by decide) (by decide),
        Walk.isPath_single _ _ _ _ _, by simp, by simp⟩ fun _ ⟨_, _, w, hw, _, hk⟩ ↦
          hk ▸ (Walk.IsPath.length_le_size hw (Set.toFinite _)).trans hsz1.le
    rw [hw1, edgeWeightFn_one]; norm_num

end EqualityCharacterization

/-! ### Berge-path extremal number corollaries (`r = 2` and `3 ≤ r`) -/

section BergeExtremalCorollaries

private lemma bergeExtremalNumber_pathGraph_attained (r n k : ℕ) (hk : 1 ≤ k) :
    ∃ H : TauCeti.UniformHypergraph r (Fin n),
      H.IsBergeFree (SimpleGraph.pathGraph (k + 1)) ∧
      H.edges.card =
        TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) := by
  have hemp_free : (TauCeti.UniformHypergraph.empty r (Fin n)).IsBergeFree
      (SimpleGraph.pathGraph (k + 1)) := by
    rw [isBergeFree_pathGraph_iff_isBergePathFree,
      Hypergraph.isBergePathFree_iff_not_exists_length_eq]
    rintro ⟨_, _, w, _, hlen⟩
    have hpos : 0 < w.edges.length := by rw [w.length_edges]; omega
    rcases TauCeti.UniformHypergraph.toHypergraph_edgeSet _ ▸
      w.mem_edgeSet_of_mem_edges (List.getElem_mem hpos) with ⟨_, hf, _⟩
    simp [TauCeti.UniformHypergraph.edges_empty] at hf
  rw [TauCeti.UniformHypergraph.bergeExtremalNumber_def]
  exact Nat.sSup_mem (s := {m | ∃ H : TauCeti.UniformHypergraph r (Fin n),
      H.IsBergeFree (SimpleGraph.pathGraph (k + 1)) ∧ H.edges.card = m})
    ⟨0, TauCeti.UniformHypergraph.empty r (Fin n), hemp_free,
      by simp [TauCeti.UniformHypergraph.edges_empty]⟩
    ⟨n.choose r, fun _ ⟨H, _, hm⟩ ↦ hm ▸ by simpa using H.card_edges_le⟩

private lemma card_edges_le_mul_edgeWeightFn_of_isBergeFree {r n k : ℕ} (hr : 3 ≤ r)
    (hk : 2 ≤ k) (hn : 1 ≤ n) {H : TauCeti.UniformHypergraph r (Fin n)}
    (hfree : H.IsBergeFree (SimpleGraph.pathGraph (k + 1))) :
    (H.edges.card : ℝ) ≤ (n : ℝ) * edgeWeightFn r (k - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfk_pos : 0 < edgeWeightFn r (k - 1) := edgeWeightFn_pos hr (by omega)
  have hsum_le := uniform_localized_erdos_gallai hr H
  rw [Fintype.card_fin] at hsum_le
  have hterm_ge : ∀ e ∈ H.edges,
      (1 : ℝ) / edgeWeightFn r (k - 1) ≤
        (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) := fun e he ↦ by
    rw [uniformEdgeBergePathWeight_apply]
    have heE : (e : Set (Fin n)) ∈ E(H.toHypergraph) := H.coe_mem_toHypergraph_edgeSet.mpr he
    have h2 : 2 ≤ (e : Set (Fin n)).ncard := by
      rw [Set.ncard_coe_finset, H.edge_card e he]; omega
    have h1 := one_le_edgeBergePathWeight (Set.toFinite _) heE h2
    have hle : edgeBergePathWeight H.toHypergraph (e : Set (Fin n)) ≤ k - 1 := by
      obtain ⟨u, v, w, hw, _, hlen⟩ :=
        exists_isPath_length_eq_edgeBergePathWeight (Set.toFinite _) heE h2
      by_contra hgt
      have hge_k : k ≤ w.length := by rw [hlen]; omega
      exact (Hypergraph.isBergePathFree_iff_not_exists_length_eq.mp
        (isBergeFree_pathGraph_iff_isBergePathFree.mp hfree))
        ⟨u, w.getVert k, w.take k hge_k, hw.take k hge_k, Walk.length_take w k hge_k⟩
    exact one_div_le_one_div_of_le (edgeWeightFn_pos hr h1) (edgeWeightFn_mono hr h1 hle)
  have hsum1 : (H.edges.card : ℝ) * ((1 : ℝ) / edgeWeightFn r (k - 1)) ≤
      ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn r (uniformEdgeBergePathWeight H e) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_ge
  have hlow : (H.edges.card : ℝ) / edgeWeightFn r (k - 1) ≤ (n : ℝ) := by
    rw [div_eq_mul_one_div]; exact hsum1.trans hsum_le
  have hdiv_n : ((H.edges.card : ℝ) / (n : ℝ)) ≤ edgeWeightFn r (k - 1) := by
    rw [div_le_iff₀ hn_pos]; exact (div_le_iff₀ hfk_pos).mp hlow |>.trans_eq (mul_comm _ _)
  exact (div_le_iff₀ hn_pos).mp hdiv_n |>.trans_eq (mul_comm _ _)

private def sym2ToFinset {α : Type*} [DecidableEq α] : Sym2 α → Finset α :=
  Sym2.lift ⟨fun u v ↦ {u, v}, fun u v ↦ Finset.pair_comm u v⟩

private lemma bergeExtremalNumber_two_le_extremalNumber (n k : ℕ) (hk_pos : 1 ≤ k) :
    TauCeti.UniformHypergraph.bergeExtremalNumber 2 n (SimpleGraph.pathGraph (k + 1)) ≤
      SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) := by
  obtain ⟨H, hfree, hcard⟩ := bergeExtremalNumber_pathGraph_attained 2 n k hk_pos
  rw [← hcard]
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H.edges
      symm := ⟨fun u v h ↦ ⟨h.1.symm, Finset.pair_comm u v ▸ h.2⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ H.edges))
  have hGfree : (SimpleGraph.pathGraph (k + 1)).Free G := by
    rintro ⟨f⟩
    have hinj : Function.Injective f := f.injective
    rw [TauCeti.UniformHypergraph.isBergeFree_def,
      TauCeti.UniformHypergraph.containsBerge_iff] at hfree
    apply hfree
    refine ⟨⟨f.toEmbedding, ⟨fun e ↦ ⟨sym2ToFinset (α := Fin n) (Sym2.map f e.1), ?_⟩, ?_⟩, ?_⟩⟩
    · rcases e with ⟨e₀, he₀⟩
      refine Sym2.ind (fun a b hab ↦ ?_) e₀ he₀
      exact (f.toHom.map_adj hab : G.Adj (f a) (f b)).2
    · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ hEq
      have hEq' :
          sym2ToFinset (α := Fin n) (Sym2.map f e₁) =
            sym2ToFinset (α := Fin n) (Sym2.map f e₂) := Subtype.mk.inj hEq
      refine Subtype.ext ?_
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          change ({f a₁, f b₁} : Finset (Fin n)) = {f a₂, f b₂} at hEq'
          have hm1 : f a₁ ∈ ({f a₂, f b₂} : Finset (Fin n)) :=
            hEq' ▸ Finset.mem_insert_self _ _
          have hm2 : f b₁ ∈ ({f a₂, f b₂} : Finset (Fin n)) :=
            hEq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hm3 : f a₂ ∈ ({f a₁, f b₁} : Finset (Fin n)) :=
            hEq'.symm ▸ Finset.mem_insert_self _ _
          have hm4 : f b₂ ∈ ({f a₁, f b₁} : Finset (Fin n)) :=
            hEq'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hm1 hm2 hm3 hm4
          rw [Sym2.eq_iff]
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · rcases hm4 with rfl | rfl <;> tauto
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · rcases hm3 with rfl | rfl <;> tauto
    · rintro ⟨e₀, _⟩
      intro w hw
      induction e₀ using Sym2.ind with
      | _ a b =>
        change f w ∈ ({f a, f b} : Finset (Fin n))
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp
  have hsub : H.edges ⊆ G.edgeFinset.image (sym2ToFinset (α := Fin n)) := fun e he ↦ by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
    exact Finset.mem_image.mpr ⟨s(u, v), G.mem_edgeFinset.mpr ⟨huv, he⟩, rfl⟩
  have hex_le := SimpleGraph.card_edgeFinset_le_extremalNumber hGfree
  rw [Fintype.card_fin] at hex_le
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hex_le

private lemma bergeExtremalNumber_zero_vertices {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.bergeExtremalNumber r 0 (SimpleGraph.pathGraph (k + 1)) = 0 := by
  obtain ⟨H, _, hcard⟩ := bergeExtremalNumber_pathGraph_attained r 0 k hk
  have hle : H.edges.card ≤ (0 : ℕ).choose r := by simpa using H.card_edges_le
  rw [Nat.choose_eq_zero_of_lt hr] at hle
  omega

private lemma bergeExtremalNumber_pathGraph_le_long_of_pos {n r k : ℕ} (hr : 3 ≤ r + 1)
    (hrk : r + 1 ≤ k) (hn1 : 1 ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * ((k.choose r : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le (by omega : 2 ≤ r) with hr2 | hr3
  · subst hr2
    have hle_ex :
        (TauCeti.UniformHypergraph.bergeExtremalNumber 2 n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
          (SimpleGraph.extremalNumber n (SimpleGraph.pathGraph (k + 1)) : ℝ) := by
      exact_mod_cast bergeExtremalNumber_two_le_extremalNumber n k (by omega : 1 ≤ k)
    have heg := erdos_gallai_graph (n := n) (k := k) (by omega : 1 ≤ k)
    have hch2 : 2 * k.choose 2 = k * (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (k - 1) 1
      rw [show k - 1 + 1 = k by omega, Nat.choose_one_right] at h; linarith
    have hch2R : (2 : ℝ) * ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hc : ((2 * k.choose 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast hch2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_one] at hc; exact hc
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hrhs : (n : ℝ) / 2 * ((k : ℝ) - 1) = (n : ℝ) / (k : ℝ) * ((k.choose 2 : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by norm_num) hk_pos.ne']
      nlinarith
    linarith
  · obtain ⟨H, hfree, hcard⟩ := bergeExtremalNumber_pathGraph_attained r n k (by omega : 1 ≤ k)
    rw [← hcard]
    have hle := card_edges_le_mul_edgeWeightFn_of_isBergeFree hr3 (by omega : 2 ≤ k) hn1 hfree
    rw [edgeWeightFn_of_ge (by omega : 2 ≤ r) (by omega : r ≤ k - 1)] at hle
    have hmul : k * (k - 1).choose (r - 1) = k.choose r * r := by
      have h := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
      rwa [show k - 1 + 1 = k by omega, show r - 1 + 1 = r by omega] at h
    have hmulR : (k : ℝ) * (((k - 1).choose (r - 1) : ℕ) : ℝ) =
        ((k.choose r : ℕ) : ℝ) * (r : ℝ) := by exact_mod_cast hmul
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hrhs : (n : ℝ) * ((((k - 1).choose (r - 1) : ℕ) : ℝ) / (r : ℝ)) =
        (n : ℝ) / (k : ℝ) * ((k.choose r : ℕ) : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff hr_pos.ne' hk_pos.ne']; nlinarith
    linarith

/-- Short Berge-path extremal bound (`2 < k ≤ r ≤ n`):
`ex_r(n, BP_k) ≤ (n / (r + 1)) * (k - 1)`. -/
theorem bergeExtremalNumber_pathGraph_le_short {n r k : ℕ} (hk : 2 < k) (hkr : k ≤ r)
    (hrn : r ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / ((r : ℝ) + 1) * ((k : ℝ) - 1) := by
  obtain ⟨H, hfree, hcard⟩ := bergeExtremalNumber_pathGraph_attained r n k (by omega)
  rw [← hcard]
  have hle := card_edges_le_mul_edgeWeightFn_of_isBergeFree (by omega : 3 ≤ r)
    (by omega : 2 ≤ k) (by omega : 1 ≤ n) hfree
  rw [edgeWeightFn_of_lt (by omega : 1 < k - 1) (by omega : k - 1 < r),
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hle
  linarith [show (n : ℝ) * (((k : ℝ) - 1) / ((r : ℝ) + 1)) =
    (n : ℝ) / ((r : ℝ) + 1) * ((k : ℝ) - 1) by ring]

/-- Short Berge-path extremal bound for arbitrary vertex count `n : ℕ`: whenever `2 < k ≤ r`,
`ex_r(n, BP_k) ≤ (n / (r + 1)) * (k - 1)`. -/
theorem bergeExtremalNumber_pathGraph_le_short_of_lt {n r k : ℕ} (hk : 2 < k) (hkr : k ≤ r) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / ((r : ℝ) + 1) * ((k : ℝ) - 1) := by
  by_cases hrn : r ≤ n
  · exact bergeExtremalNumber_pathGraph_le_short hk hkr hrn
  · obtain ⟨H, _, hcard⟩ := bergeExtremalNumber_pathGraph_attained r n k (by omega)
    have hle : H.edges.card ≤ n.choose r := by simpa using H.card_edges_le
    rw [Nat.choose_eq_zero_of_lt (by omega : n < r)] at hle
    have h0 : H.edges.card = 0 := by omega
    rw [← hcard, h0, Nat.cast_zero]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact mul_nonneg (by positivity) (by linarith)

/-- Long Berge-path extremal bound (`3 ≤ r + 1 ≤ k ≤ n`):
`ex_r(n, BP_k) ≤ (n / k) * k.choose r`. -/
theorem bergeExtremalNumber_pathGraph_le_long {n r k : ℕ} (hr : 3 ≤ r + 1)
    (hrk : r + 1 ≤ k) (hkn : k ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * ((k.choose r : ℕ) : ℝ) :=
  bergeExtremalNumber_pathGraph_le_long_of_pos hr hrk (by omega)

/-- Long Berge-path extremal bound for arbitrary vertex count `n : ℕ`: whenever `3 ≤ r + 1 ≤ k`,
`ex_r(n, BP_k) ≤ (n / k) * k.choose r`. -/
theorem bergeExtremalNumber_pathGraph_le_long_of_le {n r k : ℕ} (hr : 3 ≤ r + 1)
    (hrk : r + 1 ≤ k) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * ((k.choose r : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [bergeExtremalNumber_zero_vertices (by omega) (by omega)]; simp
  · exact bergeExtremalNumber_pathGraph_le_long_of_pos hr hrk hn_pos

/-- Győri–Katona–Lemons theorem in the short Berge-path regime (`2 < k ≤ r ≤ n`):
`ex_r(n, BP_k) ≤ (n / (r + 1)) * (k - 1)`. -/
theorem gyori_katona_lemons_short {n r k : ℕ} (hk : 2 < k) (hkr : k ≤ r) (hrn : r ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / ((r : ℝ) + 1) * ((k : ℝ) - 1) :=
  bergeExtremalNumber_pathGraph_le_short hk hkr hrn

/-- Győri–Katona–Lemons theorem in the strictly long Berge-path regime (`3 ≤ r + 1 < k ≤ n`):
`ex_r(n, BP_k) ≤ (n / k) * k.choose r`. -/
theorem gyori_katona_lemons_long {n r k : ℕ} (hr : 3 ≤ r + 1) (hrk : r + 1 < k) (hkn : k ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) / (k : ℝ) * ((k.choose r : ℕ) : ℝ) :=
  bergeExtremalNumber_pathGraph_le_long hr hrk.le hkn

/-- Davoodi–Győri–Methuku–Tompkins theorem in the critical Berge-path regime
(`3 ≤ r + 1 = k ≤ n`): `ex_r(n, BP_k) ≤ n`. -/
theorem davoodi_gyori_methuku_tompkins {n r k : ℕ} (hr : 3 ≤ r + 1) (hkr : k = r + 1)
    (hkn : k ≤ n) :
    (TauCeti.UniformHypergraph.bergeExtremalNumber r n (SimpleGraph.pathGraph (k + 1)) : ℝ) ≤
      (n : ℝ) := by
  have hle := bergeExtremalNumber_pathGraph_le_long hr (by omega) hkn
  subst hkr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 1)
  rw [Nat.choose_succ_self_right, div_mul_cancel₀ _ hr1_pos.ne'] at hle
  exact hle

end BergeExtremalCorollaries

/-! ### Intended-domain joint non-vacuity witnesses on `Fin 4` and `Fin 5` -/

section NonVacuityWitnesses

/-- Concrete `Fin 4` (`r = 3`) witnesses: the connected `2`-edge `3`-uniform hypergraph
`{{0, 1, 2}, {1, 2, 3}}` attains equality `= 4` via the `(r + 1)`-vertex non-complete branch,
while the connected `3`-edge `3`-uniform hypergraph `{{0, 1, 2}, {1, 2, 3}, {2, 0, 3}}` satisfies
the strict inequality `3 < 4`. -/
theorem witness_fin4_branch_one_and_strict :
    (∃ H₁ : TauCeti.UniformHypergraph 3 (Fin 4),
      H₁.toHypergraph.IsConnected ∧
      H₁.edges.card = 2 ∧
      H₁ ≠ TauCeti.UniformHypergraph.complete 3 (Fin 4) ∧
      ∑ e ∈ H₁.edges, (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H₁ e) =
        (Fintype.card (Fin 4) : ℝ)) ∧
    (∃ H₂ : TauCeti.UniformHypergraph 3 (Fin 4),
      H₂.toHypergraph.IsConnected ∧
      H₂.edges.card = 3 ∧
      ∑ e ∈ H₂.edges, (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H₂ e) = 3 ∧
      (3 : ℝ) < (Fintype.card (Fin 4) : ℝ)) := by
  let a₁ : Finset (Fin 4) := {0, 1, 2}
  let a₂ : Finset (Fin 4) := {1, 2, 3}
  let a₃ : Finset (Fin 4) := {2, 0, 3}
  let H₁ : TauCeti.UniformHypergraph 3 (Fin 4) := { edges := {a₁, a₂}, edge_card := by decide }
  let H₂ : TauCeti.UniformHypergraph 3 (Fin 4) :=
    { edges := {a₁, a₂, a₃}, edge_card := by decide }
  have hconn_of_a₁_a₂ : ∀ {H : TauCeti.UniformHypergraph 3 (Fin 4)},
      a₁ ∈ H.edges → a₂ ∈ H.edges → H.toHypergraph.IsConnected := fun {H} ha₁ ha₂ ↦ by
    have he₁ : (a₁ : Set (Fin 4)) ∈ E(H.toHypergraph) := H.coe_mem_toHypergraph_edgeSet.mpr ha₁
    have he₂ : (a₂ : Set (Fin 4)) ∈ E(H.toHypergraph) := H.coe_mem_toHypergraph_edgeSet.mpr ha₂
    have hreach1 : ∀ x : Fin 4, H.toHypergraph.VertReachable 1 x := fun x ↦ by
      fin_cases x
      · exact VertReachable.of_mem_edgeSet he₁ (by decide) (by decide)
      · exact VertReachable.refl (by simp)
      · exact VertReachable.of_mem_edgeSet he₁ (by decide) (by decide)
      · exact VertReachable.of_mem_edgeSet he₂ (by decide) (by decide)
    exact (isConnected_def _).mpr ⟨⟨0, by simp⟩, fun u _ v _ ↦ (hreach1 u).symm.trans (hreach1 v)⟩
  have hconn₁ : H₁.toHypergraph.IsConnected := hconn_of_a₁_a₂ (by decide) (by decide)
  have hconn₂ : H₂.toHypergraph.IsConnected := hconn_of_a₁_a₂ (by decide) (by decide)
  have hcard₁ : H₁.edges.card = 2 := by decide
  have hcard₂ : H₂.edges.card = 3 := by decide
  refine ⟨⟨H₁, hconn₁, hcard₁, ?_, ?_⟩, ⟨H₂, hconn₂, hcard₂, ?_, by norm_num⟩⟩
  · rw [Ne, eq_complete_iff_card_edges_eq_choose, hcard₁]; decide
  · exact (uniform_localized_erdos_gallai_connected_eq_iff (by decide) (by decide) hconn₁).mpr
      (Or.inl ⟨by decide, Or.inl ⟨by omega, by omega⟩⟩)
  · have hord₂ : H₂.toHypergraph.order = 3 + 1 := by
      rw [order_def, H₂.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hsz₂ : H₂.toHypergraph.size = 3 := H₂.toHypergraph_size.trans hcard₂
    have hcongr : ∀ e ∈ H₂.edges,
        (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H₂ e) = 1 := fun e he ↦ by
      rw [uniformEdgeBergePathWeight_apply,
        edgeBergePathWeight_eq_size_of_order_eq_succ (by decide) (Set.toFinite _)
          H₂.isUniform_toHypergraph hord₂ (by omega) (H₂.coe_mem_toHypergraph_edgeSet.mpr he),
        hsz₂, edgeWeightFn_self (by decide), div_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard₂]; ring

/-- Concrete `Fin 5` (`r = 3`) witness: `TauCeti.UniformHypergraph.complete 3 (Fin 5)` is
connected, has `10` hyperedges, and attains equality `= 5` via the complete-hypergraph branch. -/
theorem witness_fin5_branch_two :
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
    H.toHypergraph.IsConnected ∧
      H.edges.card = 10 ∧
      Fintype.card (Fin 5) ≠ 3 + 1 ∧
      ∑ e ∈ H.edges, (1 : ℝ) / edgeWeightFn 3 (uniformEdgeBergePathWeight H e) =
        (Fintype.card (Fin 5) : ℝ) := by
  let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
  have hc : IsCompleteUniform H.toHypergraph 3 := isCompleteUniform_toHypergraph_iff.mpr rfl
  have hord : H.toHypergraph.order = 5 := by
    rw [order_def, H.toHypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have hconn : H.toHypergraph.IsConnected :=
    (isCompleteUniform_of_lt_order (by decide) (Set.toFinite _) hc (by omega)).1
  refine ⟨hconn, ?_, by decide, ?_⟩
  · rw [TauCeti.UniformHypergraph.card_edges_complete]; decide
  · exact (uniform_localized_erdos_gallai_connected_eq_iff (by decide) (by decide) hconn).mpr
      (Or.inr ⟨by decide, rfl⟩)

end NonVacuityWitnesses

end Papers.arxiv_2404_00873
