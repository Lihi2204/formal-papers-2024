module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, Darko Dimitrov, Martin
   Knor, and Riste Škrekovski, "Some results on $\sigma_{t}$-irregularity", arXiv:2411.04881 (v1),
   https://arxiv.org/abs/2411.04881. Original paper copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SeagullPacking.CompleteSplit
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph

/-!
# $\sigma_t$-Irregularity Bridges, Tree Extremality, and Extremal Graph Families

Core definitions, recalled identities, tree extremality propositions, and structural graph families
for the formalization of *Some results on $\sigma_t$-irregularity* (`arXiv:2411.04881v1`) by
Slobodan Filipovski, Darko Dimitrov, Martin Knor, and Riste Škrekovski:

1. **Irregularity bridges onto canonical `SimpleGraph` invariants**: Réti's IRV index `irvIndex`
   ($\mathrm{IRV}(G) = |V|^2\,\mathrm{Var}(G)$) and its exact coincidence with
   `SimpleGraph.sigmaTotalIrregularity` ($\sigma_t(G)$), the explicit edge-count variance formula
   for `SimpleGraph.degreeVariance`, the forgotten/second-Zagreb decomposition
   $\sigma(G) = F(G) - 2 M_2(G)$ for `SimpleGraph.sigmaIrregularity`, and the non-edge decomposition
   expressing $\sigma_t(G) - \sigma(G)$ over distinct non-adjacent vertex pairs.
2. **Recalled identities and tree extremality**: exact first-Zagreb identity
   $\sigma_t(G) = |V|\,M_1(G) - 4\,|E(G)|^2$, closed-form evaluations on `SimpleGraph.starGraph`
   and `SimpleGraph.pathGraph`, and sharp maximization and minimization of $\sigma_t$ over finite
   trees by star graphs and path graphs.
3. **Complete split graphs, generalized complete $k$-partite graphs, and maximum-degree counts**:
   API and closed form $\sigma_t(S_{a,b}) = a b (b - 1)^2$ on canonical
   `SimpleGraph.completeSplitGraph a b` and isomorphism-invariant predicate `IsCompleteSplitGraph`
   bridged to `SimpleGraph.IsSplitGraph`, generalized complete $k$-partite predicates
   `IsGeneralizedCompleteKPartite` and `IsGeneralizedCompleteMultipartite` bridged to induced
   subgraph regularity and `SimpleGraph.IsCompleteMultipartite`, and maximum-degree vertex count
   `maxDegreeCard`.

## Main declarations

- **Irregularity and Zagreb bridges**: `Papers.arxiv_2411_04881.degreeVariance_eq_sum_sub_div`,
  `Papers.arxiv_2411_04881.irvIndex`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_irvIndex`,
  `Papers.arxiv_2411_04881.sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_sigmaIrregularity_add_compl`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`,
  `Papers.arxiv_2411_04881.Connected.sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`.
- **Star and path evaluations and tree extremality**:
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_starGraph`,
  `Papers.arxiv_2411_04881.sigmaIrregularity_starGraph`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_le_starGraph_of_isTree`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_starGraph_iff_of_isTree`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_pathGraph_le_of_isTree`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_pathGraph_iff_of_isTree`.
- **Complete split graphs**: `Papers.arxiv_2411_04881.connected_completeSplitGraph`,
  `Papers.arxiv_2411_04881.isSplitGraph_completeSplitGraph`,
  `Papers.arxiv_2411_04881.sigmaTotalIrregularity_completeSplitGraph`,
  `Papers.arxiv_2411_04881.IsCompleteSplitGraph`,
  `Papers.arxiv_2411_04881.IsCompleteSplitGraph.isSplitGraph`,
  `Papers.arxiv_2411_04881.IsCompleteSplitGraph.nonempty_iso_completeSplitGraph`,
  `Papers.arxiv_2411_04881.IsCompleteSplitGraph.sigmaTotalIrregularity_eq`.
- **Generalized complete multipartite graphs and maximum-degree multiplicity**:
  `Papers.arxiv_2411_04881.IsGeneralizedCompleteKPartite`,
  `Papers.arxiv_2411_04881.isGeneralizedCompleteKPartite_iff_finset_isRegular`,
  `Papers.arxiv_2411_04881.IsGeneralizedCompleteMultipartite`,
  `Papers.arxiv_2411_04881.isGeneralizedCompleteMultipartite_of_isCompleteMultipartite`,
  `Papers.arxiv_2411_04881.maxDegreeCard`,
  `Papers.arxiv_2411_04881.maxDegreeCard_lt_card_iff_not_isRegular`.

## Source correspondence

- Section 1 (Eqs. (1), (3), (4), Propositions 1–3, `arXiv:2411.04881v1`):
  `degreeVariance_eq_sum_sub_div`, `irvIndex`, `sigmaTotalIrregularity_eq_irvIndex`,
  `sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex`,
  `sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`,
  `Connected.sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`,
  `sigmaTotalIrregularity_le_starGraph_of_isTree`,
  `sigmaTotalIrregularity_pathGraph_le_of_isTree`.
- Section 3 (`S_{a,b}` complete split graphs, `arXiv:2411.04881v1`): `IsCompleteSplitGraph`,
  `sigmaTotalIrregularity_completeSplitGraph`, `IsCompleteSplitGraph.sigmaTotalIrregularity_eq`.
- Section 4 (`k` vertices of maximum degree $\Delta$, `arXiv:2411.04881v1`): `maxDegreeCard`,
  `one_le_maxDegreeCard`, `maxDegreeCard_lt_card_iff_not_isRegular`.
- Section 5 (Proposition 23, generalized complete $k$-partite graphs, `arXiv:2411.04881v1`):
  `sigmaTotalIrregularity_eq_sigmaIrregularity_add_compl`, `IsGeneralizedCompleteKPartite`,
  `IsGeneralizedCompleteMultipartite`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2411_04881

/-! ### 1. Irregularity and Zagreb Bridges on Canonical `SimpleGraph` Carriers -/

section IrregularityBridges
variable {V W : Type*}

/-- Formula expressing `G.degreeVariance` directly in terms of `2 * #G.edgeFinset / |V|`. -/
theorem degreeVariance_eq_sum_sub_div [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeVariance =
      (∑ u : V, ((G.degree u : ℝ) - 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) ^ 2) /
        (Fintype.card V : ℝ) := by
  rw [G.degreeVariance_def, G.averageDegree_def]

/-- The **IRV irregularity index** $\mathrm{IRV}(G) = |V|^2 \cdot \mathrm{Var}(G)$ introduced by
Réti. -/
noncomputable def irvIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (Fintype.card V : ℝ) ^ 2 * G.degreeVariance

/-- Definitional expansion of `irvIndex`. -/
theorem irvIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    irvIndex G = (Fintype.card V : ℝ) ^ 2 * G.degreeVariance := by rfl

/-- The IRV index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =] theorem irvIndex_bot [Fintype V] : irvIndex (⊥ : SimpleGraph V) = 0 := by
  simp [irvIndex_def]

/-- Graph isomorphisms preserve `irvIndex`. -/
theorem irvIndex_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : irvIndex G = irvIndex H := by
  rw [irvIndex_def, irvIndex_def, e.degreeVariance_eq, Fintype.card_congr e.toEquiv]

/-- Exact coincidence $\sigma_t(G) = \mathrm{IRV}(G)$ of the sigma total irregularity
`SimpleGraph.sigmaTotalIrregularity` and Réti's IRV index `irvIndex`. -/
theorem sigmaTotalIrregularity_eq_irvIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity = irvIndex G := by
  rw [irvIndex_def, G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance]

/-- Exact algebraic decomposition $\sigma(G) = F(G) - 2 M_2(G)$ expressing
`SimpleGraph.sigmaIrregularity` in terms of the forgotten topological index and the second Zagreb
index. -/
theorem sigmaIrregularity_eq_forgottenIndex_sub_two_mul_secondZagrebIndex [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaIrregularity = G.forgottenIndex - 2 * G.secondZagrebIndex := by
  have h : G.sigmaIrregularity + 2 * G.secondZagrebIndex = G.forgottenIndex := by
    rw [G.sigmaIrregularity_def, G.secondZagrebIndex_def, G.forgottenIndex_def,
      ← G.edgeDegreeSum_mul_left 2, ← G.edgeDegreeSum_add]
    exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  linarith

/-- Decomposition of `G.sigmaTotalIrregularity` into `G.sigmaIrregularity` plus the squared degree
differences over distinct non-adjacent vertex pairs `(⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset`.
-/
theorem sigmaTotalIrregularity_eq_sigmaIrregularity_add_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity = G.sigmaIrregularity +
      ∑ p ∈ (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩ p := by
  rw [G.sigmaTotalIrregularity_eq_sum_top_edgeFinset, G.sigmaIrregularity_eq_sum_edgeFinset]
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  linarith [Finset.sum_sdiff hsub
    (f := Sym2.lift ⟨fun u v ↦ ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2, fun _ _ ↦ by ring⟩)]

end IrregularityBridges

/-! ### 2. First-Zagreb Identity, Star and Path Evaluations, and Tree Extremality -/

section ZagrebAndTrees
variable {V : Type*}

/-- Exact identity $\sigma_t(G) = |V|\,M_1(G) - 4\,|E(G)|^2$ valid for every finite simple graph
`G`. -/
theorem sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalIrregularity =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 := by
  cases isEmpty_or_nonempty V
  · have hE : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦
      e.ind fun u _ ↦ IsEmpty.elim ‹IsEmpty V› u
    rw [G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, Fintype.card_eq_zero, hE]
    simp
  · rw [G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance, sq, mul_assoc,
      G.card_mul_degreeVariance_eq_firstZagrebIndex_sub]
    have havg := G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
    calc (Fintype.card V : ℝ) * (G.firstZagrebIndex - (Fintype.card V : ℝ) * G.averageDegree ^ 2)
        = (Fintype.card V : ℝ) * G.firstZagrebIndex -
            (G.averageDegree * (Fintype.card V : ℝ)) ^ 2 := by ring
      _ = (Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 := by
          rw [havg]; ring

/-- Connected-graph specialization of `sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub`:
$\sigma_t(G) = |V|\,M_1(G) - 4\,|E(G)|^2$. -/
theorem Connected.sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (_hG : G.Connected) :
    G.sigmaTotalIrregularity =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 :=
  Papers.arxiv_2411_04881.sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub G

private lemma one_le_degree_of_connected_of_nontrivial [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 1 ≤ G.degree u := by
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact (hvu rfl).elim
  | cons hadj _ => exact hadj.degree_pos_left

private def isoOfEq {G H : SimpleGraph V} (h : G = H) : G ≃g H where
  toEquiv := Equiv.refl V
  map_rel_iff' := by simp [h]

private lemma firstZagrebIndex_starGraph [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).firstZagrebIndex =
      ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [(SimpleGraph.starGraph r).firstZagrebIndex_eq_sum_degree_sq,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r), SimpleGraph.degree_starGraph_center,
    Finset.sum_congr rfl fun u hu ↦ by
      rw [SimpleGraph.degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hu)],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Closed-form $\sigma_t$-irregularity of the star graph `SimpleGraph.starGraph r`:
$\sigma_t(S_n) = (n - 1)(n - 2)^2$. -/
theorem sigmaTotalIrregularity_starGraph [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).sigmaTotalIrregularity =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hedge : (#(SimpleGraph.starGraph r).edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have htree := (SimpleGraph.isTree_starGraph r).card_edgeFinset
    have heq : #(SimpleGraph.starGraph r).edgeFinset = Fintype.card V - 1 := by omega
    rw [heq, Nat.cast_sub hn, Nat.cast_one]
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, firstZagrebIndex_starGraph, hedge]
  ring

/-- Closed-form $\sigma$-irregularity of the star graph `SimpleGraph.starGraph r`:
$\sigma(S_n) = (n - 1)(n - 2)^2$. -/
theorem sigmaIrregularity_starGraph [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).sigmaIrregularity =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ 2 := by
  rw [SimpleGraph.sigmaIrregularity_starGraph_eq_sigmaTotalIrregularity,
    sigmaTotalIrregularity_starGraph]

/-- For `2 ≤ n`, the $\sigma_t$-irregularity of `SimpleGraph.pathGraph n` equals `2 * n - 4`. -/
theorem sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).sigmaTotalIrregularity = 2 * (n : ℝ) - 4 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [SimpleGraph.sigmaTotalIrregularity_pathGraph_of_le_two le_rfl]; norm_num
  · rw [SimpleGraph.sigmaTotalIrregularity_pathGraph_of_three_le hn3]; ring

private lemma eq_starGraph_of_isTree_of_degree_eq_card_sub_one [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {c : V}
    (hc : T.degree c = Fintype.card V - 1) : T = SimpleGraph.starGraph c := by
  classical
  have hsub : T.neighborFinset c ⊆ Finset.univ.erase c := fun v hv ↦
    Finset.mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset c v).mp hv)).symm, Finset.mem_univ v⟩
  have hcard : #(Finset.univ.erase c) ≤ #(T.neighborFinset c) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ,
      T.card_neighborFinset_eq_degree, hc]
  have heq : T.neighborFinset c = Finset.univ.erase c :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have huniv : T.IsUniversal c := fun v hvc ↦
    (T.mem_neighborFinset c v).mp
      (by rw [heq]; exact Finset.mem_erase.mpr ⟨hvc.symm, Finset.mem_univ v⟩)
  exact SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
    hT.isAcyclic.cliqueFree_three

private lemma sum_tree_star_gap [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∑ u : V, ((T.degree u : ℝ) - 1) * ((Fintype.card V : ℝ) - 1 - (T.degree u : ℝ)) =
      ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) - T.firstZagrebIndex := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hdeg : (∑ u : V, (T.degree u : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (∑ u : V, (T.degree u : ℝ)) = 2 * (#T.edgeFinset : ℝ) := by
      exact_mod_cast T.sum_degrees_eq_twice_card_edges
    have h2 : #T.edgeFinset = Fintype.card V - 1 := by have := hT.card_edgeFinset; omega
    rw [h1, h2, Nat.cast_sub hn, Nat.cast_one]
  have hcongr : ∑ u : V, ((T.degree u : ℝ) - 1) * ((Fintype.card V : ℝ) - 1 - (T.degree u : ℝ)) =
      ∑ u : V, (((Fintype.card V : ℝ) * (T.degree u : ℝ) - (T.degree u : ℝ) ^ 2) -
        ((Fintype.card V : ℝ) - 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← T.firstZagrebIndex_eq_sum_degree_sq, hdeg]
  ring

/-- Among all trees on a finite vertex type `V`, the star graph `SimpleGraph.starGraph r` maximizes
the $\sigma_t$-irregularity. -/
theorem sigmaTotalIrregularity_le_starGraph_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.sigmaTotalIrregularity ≤ (SimpleGraph.starGraph r).sigmaTotalIrregularity := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases eq_or_lt_of_le hn with hn1 | hn2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.symm.le
    have hT0 : T.degree r = Fintype.card V - 1 := by
      rw [T.degree_eq_zero_of_subsingleton r, ← hn1]
    have hiso := isoOfEq (eq_starGraph_of_isTree_of_degree_eq_card_sub_one hT hT0)
    rw [hiso.sigmaTotalIrregularity_eq]
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
    have hnn : 0 ≤ ∑ u : V,
        ((T.degree u : ℝ) - 1) * ((Fintype.card V : ℝ) - 1 - (T.degree u : ℝ)) :=
      Finset.sum_nonneg fun u _ ↦ by
        have h1 : (1 : ℝ) ≤ (T.degree u : ℝ) := by
          exact_mod_cast one_le_degree_of_connected_of_nontrivial hT.connected u
        have h2 : (T.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
          have hlt := Nat.le_sub_one_of_lt (T.degree_lt_card_verts u)
          rw [← Nat.cast_one, ← Nat.cast_sub hn]
          exact_mod_cast hlt
        exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
    rw [sum_tree_star_gap hT] at hnn
    have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hc := hT.card_edgeFinset
      have heq : #T.edgeFinset = Fintype.card V - 1 := by omega
      rw [heq, Nat.cast_sub hn, Nat.cast_one]
    rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hedge,
      sigmaTotalIrregularity_starGraph]
    have hmul : (Fintype.card V : ℝ) * T.firstZagrebIndex ≤
        (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

/-- A tree `T` on `V` attains `T.sigmaTotalIrregularity = (starGraph r).sigmaTotalIrregularity` if
and only if `T` equals `SimpleGraph.starGraph c` for some center `c : V`. -/
theorem sigmaTotalIrregularity_eq_starGraph_iff_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.sigmaTotalIrregularity = (SimpleGraph.starGraph r).sigmaTotalIrregularity ↔
      ∃ c : V, T = SimpleGraph.starGraph c := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  swap
  · rw [(isoOfEq hc).sigmaTotalIrregularity_eq, sigmaTotalIrregularity_starGraph,
      sigmaTotalIrregularity_starGraph]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rcases lt_or_ge (Fintype.card V) 3 with hnlt | hn3
  · rcases eq_or_lt_of_le hn with hn1 | hn2
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.symm.le
      refine ⟨r, eq_starGraph_of_isTree_of_degree_eq_card_sub_one hT ?_⟩
      rw [T.degree_eq_zero_of_subsingleton r, ← hn1]
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
      have h1 := one_le_degree_of_connected_of_nontrivial hT.connected r
      have h2 := T.degree_lt_card_verts r
      exact ⟨r, eq_starGraph_of_isTree_of_degree_eq_card_sub_one hT (by omega)⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hc := hT.card_edgeFinset
      have he : #T.edgeFinset = Fintype.card V - 1 := by omega
      rw [he, Nat.cast_sub hn, Nat.cast_one]
    rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hedge,
      sigmaTotalIrregularity_starGraph] at heq
    have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hM1 : T.firstZagrebIndex = ((Fintype.card V : ℝ) - 1) * (Fintype.card V : ℝ) := by
      nlinarith
    have hgap0 : ∑ u : V,
        ((T.degree u : ℝ) - 1) * ((Fintype.card V : ℝ) - 1 - (T.degree u : ℝ)) = 0 := by
      rw [sum_tree_star_gap hT, hM1, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ by
      have h1 : (1 : ℝ) ≤ (T.degree u : ℝ) := by
        exact_mod_cast one_le_degree_of_connected_of_nontrivial hT.connected u
      have h2 : (T.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
        have hlt := Nat.le_sub_one_of_lt (T.degree_lt_card_verts u)
        rw [← Nat.cast_one, ← Nat.cast_sub hn]
        exact_mod_cast hlt
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)] at hgap0
    by_contra! hnostar
    have hall1 : ∀ u : V, T.degree u = 1 := fun u ↦ by
      rcases mul_eq_zero.mp (hgap0 u (Finset.mem_univ u)) with hu1 | hun
      · exact Nat.cast_injective (R := ℝ) (by simpa using sub_eq_zero.mp hu1)
      · exfalso
        have hdu : T.degree u = Fintype.card V - 1 := by
          apply Nat.cast_injective (R := ℝ)
          rw [Nat.cast_sub hn, Nat.cast_one]
          linarith
        exact hnostar u (eq_starGraph_of_isTree_of_degree_eq_card_sub_one hT hdu)
    have hsum1 : ∑ u : V, T.degree u = Fintype.card V := by simp [hall1]
    have hsum2 := T.sum_degrees_eq_twice_card_edges
    have hc := hT.card_edgeFinset
    omega

private lemma nat_sub_one_mul_sub_two_nonneg (d : ℕ) :
    0 ≤ ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  rcases le_or_gt d 1 with hd1 | hd2
  · have h1 : (d : ℝ) - 1 ≤ 0 := by
      have : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
  · have hd2' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    exact mul_nonneg (by linarith) (by linarith)

private lemma sum_tree_path_gap [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) =
      T.firstZagrebIndex - (4 * (Fintype.card V : ℝ) - 6) := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hdeg : (∑ u : V, (T.degree u : ℝ)) = 2 * ((Fintype.card V : ℝ) - 1) := by
    have h1 : (∑ u : V, (T.degree u : ℝ)) = 2 * (#T.edgeFinset : ℝ) := by
      exact_mod_cast T.sum_degrees_eq_twice_card_edges
    have h2 : #T.edgeFinset = Fintype.card V - 1 := by have := hT.card_edgeFinset; omega
    rw [h1, h2, Nat.cast_sub hn, Nat.cast_one]
  have hcongr : ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) =
      ∑ u : V, (((T.degree u : ℝ) ^ 2 - 3 * (T.degree u : ℝ)) + 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← T.firstZagrebIndex_eq_sum_degree_sq, hdeg]
  ring

/-- Among all trees on `|V|` vertices, the path graph `SimpleGraph.pathGraph (Fintype.card V)`
minimizes the $\sigma_t$-irregularity. -/
theorem sigmaTotalIrregularity_pathGraph_le_of_isTree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (SimpleGraph.pathGraph (Fintype.card V)).sigmaTotalIrregularity ≤ T.sigmaTotalIrregularity := by
  rcases le_or_gt (Fintype.card V) 1 with hn1 | hn2
  · rw [SimpleGraph.sigmaTotalIrregularity_pathGraph_of_le_two (by omega)]
    exact T.sigmaTotalIrregularity_nonneg
  · have hnn : 0 ≤ ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) :=
      Finset.sum_nonneg fun u _ ↦ nat_sub_one_mul_sub_two_nonneg (T.degree u)
    rw [sum_tree_path_gap hT] at hnn
    have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hc := hT.card_edgeFinset
      have heq : #T.edgeFinset = Fintype.card V - 1 := by omega
      rw [heq, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four (by omega),
      sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hedge]
    have hmul : (Fintype.card V : ℝ) * (4 * (Fintype.card V : ℝ) - 6) ≤
        (Fintype.card V : ℝ) * T.firstZagrebIndex :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith

/-- A tree `T` on `V` attains the path lower bound
`T.sigmaTotalIrregularity = (pathGraph |V|).sigmaTotalIrregularity` if and only if `T` is isomorphic
to `SimpleGraph.pathGraph (Fintype.card V)`. -/
theorem sigmaTotalIrregularity_eq_pathGraph_iff_of_isTree [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.sigmaTotalIrregularity = (SimpleGraph.pathGraph (Fintype.card V)).sigmaTotalIrregularity ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.sigmaTotalIrregularity_eq⟩
  rcases le_or_gt (Fintype.card V) 1 with hn1 | hn2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    exact hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by simp
  · have hedge : (#T.edgeFinset : ℝ) = (Fintype.card V : ℝ) - 1 := by
      have hc := hT.card_edgeFinset
      have he : #T.edgeFinset = Fintype.card V - 1 := by omega
      rw [he, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
    rw [sigmaTotalIrregularity_pathGraph_eq_two_mul_sub_four (by omega),
      sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub, hedge] at heq
    have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hM1 : T.firstZagrebIndex = 4 * (Fintype.card V : ℝ) - 6 := by nlinarith
    have hgap0 : ∑ u : V, ((T.degree u : ℝ) - 1) * ((T.degree u : ℝ) - 2) = 0 := by
      rw [sum_tree_path_gap hT, hM1, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ nat_sub_one_mul_sub_two_nonneg (T.degree u))] at hgap0
    refine hT.nonempty_iso_pathGraph_of_degree_le_two fun u ↦ ?_
    rcases mul_eq_zero.mp (hgap0 u (Finset.mem_univ u)) with hu1 | hu2
    · have : (T.degree u : ℝ) = 1 := by linarith
      have hdu : T.degree u = 1 := by exact_mod_cast this
      omega
    · have : (T.degree u : ℝ) = 2 := by linarith
      have hdu : T.degree u = 2 := by exact_mod_cast this
      omega

end ZagrebAndTrees

/-! ### 3. Complete Split Graphs $S_{a,b}$ and `IsCompleteSplitGraph` -/

section CompleteSplitGraph

/-- Every `SimpleGraph.completeSplitGraph a b` satisfies the canonical predicate
`SimpleGraph.IsSplitGraph`. -/
theorem isSplitGraph_completeSplitGraph (a b : ℕ) :
    (SimpleGraph.completeSplitGraph a b).IsSplitGraph := by
  rw [SimpleGraph.isSplitGraph_iff]
  refine ⟨{x : Fin a ⊕ Fin b | x.isLeft}, ?_, ?_⟩
  · intro u hu v _ hne
    exact (SimpleGraph.completeSplitGraph_adj a b u v).mpr ⟨hne, Or.inl hu⟩
  · intro u hu v hv _ hadj
    rcases (SimpleGraph.completeSplitGraph_adj a b u v).mp hadj with ⟨_, hlt⟩
    rcases hlt with h | h
    · exact hu h
    · exact hv h

/-- For `1 ≤ a`, the canonical complete split graph `SimpleGraph.completeSplitGraph a b` is
connected. -/
theorem connected_completeSplitGraph {a b : ℕ} (ha : 1 ≤ a) :
    (SimpleGraph.completeSplitGraph a b).Connected :=
  SimpleGraph.Connected.of_isUniversal (v := (Sum.inl ⟨0, ha⟩ : Fin a ⊕ Fin b))
    fun _ hw ↦ (SimpleGraph.completeSplitGraph_adj a b _ _).mpr ⟨hw, Or.inl rfl⟩

/-- Every clique vertex `Sum.inl i` of `SimpleGraph.completeSplitGraph a b` has degree
`a + b - 1`. -/
theorem degree_completeSplitGraph_inl {a b : ℕ} (i : Fin a) :
    (SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) = a + b - 1 := by
  rw [← (SimpleGraph.completeSplitGraph a b).card_neighborFinset_eq_degree]
  have heq : (SimpleGraph.completeSplitGraph a b).neighborFinset (Sum.inl i) =
      Finset.univ.erase (Sum.inl i) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    rw [SimpleGraph.completeSplitGraph_adj]
    exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, Or.inl rfl⟩⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Every independent-set vertex `Sum.inr j` of `SimpleGraph.completeSplitGraph a b` has degree
`a`. -/
theorem degree_completeSplitGraph_inr {a b : ℕ} (j : Fin b) :
    (SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) = a := by
  rw [← (SimpleGraph.completeSplitGraph a b).card_neighborFinset_eq_degree]
  have heq : (SimpleGraph.completeSplitGraph a b).neighborFinset (Sum.inr j) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    rcases v with i | j' <;> simp
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Closed-form $\sigma_t$-irregularity of `SimpleGraph.completeSplitGraph a b`:
$\sigma_t(S_{a,b}) = a b (b - 1)^2$. -/
theorem sigmaTotalIrregularity_completeSplitGraph (a b : ℕ) :
    (SimpleGraph.completeSplitGraph a b).sigmaTotalIrregularity =
      (a : ℝ) * (b : ℝ) * ((b : ℝ) - 1) ^ 2 := by
  have h2 := (SimpleGraph.completeSplitGraph a b).two_mul_sigmaTotalIrregularity_eq_sum_pairs
  rw [Fintype.sum_sum_type] at h2
  have hcast : ∀ i : Fin a,
      (((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℕ) : ℝ) =
        (a : ℝ) + (b : ℝ) - 1 := fun i ↦ by
    rw [degree_completeSplitGraph_inl i, Nat.cast_sub (by have := i.2; omega : 1 ≤ a + b),
      Nat.cast_add, Nat.cast_one]
  have hnat : ∀ j : Fin b,
      (((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℕ) : ℝ) = (a : ℝ) :=
    fun j ↦ by rw [degree_completeSplitGraph_inr j]
  have hsumC : ∑ i : Fin a, ∑ v : Fin a ⊕ Fin b,
      (((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℝ) -
        ((SimpleGraph.completeSplitGraph a b).degree v : ℝ)) ^ 2 =
      (a : ℝ) * (b : ℝ) * ((b : ℝ) - 1) ^ 2 := by
    have hinner : ∀ i : Fin a, ∑ v : Fin a ⊕ Fin b,
        (((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℝ) -
          ((SimpleGraph.completeSplitGraph a b).degree v : ℝ)) ^ 2 =
        (b : ℝ) * ((b : ℝ) - 1) ^ 2 := fun i ↦ by
      have hs1 : ∑ i' : Fin a,
          (((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℝ) -
            ((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i') : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by rw [hcast i, hcast i']; ring
      have hs2 : ∑ j : Fin b,
          (((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℝ) -
            ((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℝ)) ^ 2 =
          (b : ℝ) * ((b : ℝ) - 1) ^ 2 := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ ((b : ℝ) - 1) ^ 2)
          (fun j _ ↦ by rw [hcast i, hnat j]; ring),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fintype.sum_sum_type, hs1, hs2, zero_add]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsumI : ∑ j : Fin b, ∑ v : Fin a ⊕ Fin b,
      (((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℝ) -
        ((SimpleGraph.completeSplitGraph a b).degree v : ℝ)) ^ 2 =
      (a : ℝ) * (b : ℝ) * ((b : ℝ) - 1) ^ 2 := by
    have hinner : ∀ j : Fin b, ∑ v : Fin a ⊕ Fin b,
        (((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℝ) -
          ((SimpleGraph.completeSplitGraph a b).degree v : ℝ)) ^ 2 =
        (a : ℝ) * ((b : ℝ) - 1) ^ 2 := fun j ↦ by
      have hs1 : ∑ i : Fin a,
          (((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℝ) -
            ((SimpleGraph.completeSplitGraph a b).degree (Sum.inl i) : ℝ)) ^ 2 =
          (a : ℝ) * ((b : ℝ) - 1) ^ 2 := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ ((b : ℝ) - 1) ^ 2)
          (fun i _ ↦ by rw [hnat j, hcast i]; ring),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs2 : ∑ j' : Fin b,
          (((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j) : ℝ) -
            ((SimpleGraph.completeSplitGraph a b).degree (Sum.inr j') : ℝ)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by rw [hnat j, hnat j']; ring
      rw [Fintype.sum_sum_type, hs1, hs2, add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsumC, hsumI] at h2
  linarith

/-- Unsimplified degree-difference form of `sigmaTotalIrregularity_completeSplitGraph`:
$\sigma_t(S_{a,b}) = a b ((a + b) - 1 - a)^2$. -/
theorem sigmaTotalIrregularity_completeSplitGraph_eq_add_sub (a b : ℕ) :
    (SimpleGraph.completeSplitGraph a b).sigmaTotalIrregularity =
      (a : ℝ) * (b : ℝ) * ((a + b : ℝ) - 1 - (a : ℝ)) ^ 2 := by
  rw [sigmaTotalIrregularity_completeSplitGraph]
  ring

/-- Isomorphism-invariant predicate asserting that `G` is a finite **complete split graph** with
clique size `a` and independent-set size `b`. Explicit `C.Finite ∧ I.Finite` guards prevent
infinite-set `Set.ncard = 0` junk values. -/
def IsCompleteSplitGraph {V : Type*} (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ C I : Set V, C.Finite ∧ I.Finite ∧ Disjoint C I ∧ C ∪ I = Set.univ ∧
    C.ncard = a ∧ I.ncard = b ∧ G.IsClique C ∧ G.IsIndepSet I ∧
    ∀ u ∈ C, ∀ v ∈ I, G.Adj u v

/-- Definitional expansion of `IsCompleteSplitGraph`. -/
theorem isCompleteSplitGraph_def {V : Type*} (G : SimpleGraph V) (a b : ℕ) :
    IsCompleteSplitGraph G a b ↔
      ∃ C I : Set V, C.Finite ∧ I.Finite ∧ Disjoint C I ∧ C ∪ I = Set.univ ∧
        C.ncard = a ∧ I.ncard = b ∧ G.IsClique C ∧ G.IsIndepSet I ∧
        ∀ u ∈ C, ∀ v ∈ I, G.Adj u v := by rfl

@[simp, grind =] theorem isCompleteSplitGraph_iff {V : Type*} (G : SimpleGraph V) (a b : ℕ) :
    IsCompleteSplitGraph G a b ↔
      ∃ C I : Set V, C.Finite ∧ I.Finite ∧ Disjoint C I ∧ C ∪ I = Set.univ ∧
        C.ncard = a ∧ I.ncard = b ∧ G.IsClique C ∧ G.IsIndepSet I ∧
        ∀ u ∈ C, ∀ v ∈ I, G.Adj u v := by rfl

/-- Every complete split graph satisfies the canonical predicate `SimpleGraph.IsSplitGraph`. -/
theorem IsCompleteSplitGraph.isSplitGraph {V : Type*} {G : SimpleGraph V} {a b : ℕ}
    (hG : IsCompleteSplitGraph G a b) : G.IsSplitGraph := by
  obtain ⟨C, I, -, -, _, huniv, -, -, hC, hI, -⟩ := hG
  rw [SimpleGraph.isSplitGraph_iff]
  refine ⟨C, hC, ?_⟩
  have hsub : Cᶜ ⊆ I := fun x hx ↦
    (huniv ▸ Set.mem_univ x : x ∈ C ∪ I).resolve_left hx
  exact hI.mono hsub

/-- The canonical graph `SimpleGraph.completeSplitGraph a b` satisfies `IsCompleteSplitGraph`. -/
theorem isCompleteSplitGraph_completeSplitGraph (a b : ℕ) :
    IsCompleteSplitGraph (SimpleGraph.completeSplitGraph a b) a b := by
  refine ⟨Set.range (Sum.inl : Fin a → Fin a ⊕ Fin b),
    Set.range (Sum.inr : Fin b → Fin a ⊕ Fin b),
    Set.toFinite _, Set.toFinite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    cases h
  · ext u
    rcases u with i | j <;> simp
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ hne
    exact (SimpleGraph.completeSplitGraph_adj_inl_inl a b i i').mpr
      (fun h ↦ hne (congrArg Sum.inl h))
  · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ _ hadj
    exact SimpleGraph.completeSplitGraph_adj_inr_inr a b j j' hadj
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact SimpleGraph.completeSplitGraph_adj_inl_inr a b i j

/-- Every finite graph `G` satisfying `IsCompleteSplitGraph G a b` is isomorphic to
`SimpleGraph.completeSplitGraph a b`. -/
theorem IsCompleteSplitGraph.nonempty_iso_completeSplitGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} {a b : ℕ} (hG : IsCompleteSplitGraph G a b) :
    Nonempty (G ≃g SimpleGraph.completeSplitGraph a b) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C, I, -, -, hdisj, huniv, hCa, hIb, hC, hI, hCI⟩ := hG
  have hmemI : ∀ x : V, x ∉ C → x ∈ I := fun x hx ↦
    (huniv ▸ Set.mem_univ x : x ∈ C ∪ I).resolve_left hx
  have hcardC : Fintype.card C = a := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hCa]
  have hcardI : Fintype.card I = b := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hIb]
  let eC : C ≃ Fin a := Fintype.equivFinOfCardEq hcardC
  let eI : I ≃ Fin b := Fintype.equivFinOfCardEq hcardI
  let eCI : V ≃ C ⊕ I :=
    { toFun := fun x ↦ if hx : x ∈ C then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hmemI x hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by dsimp; split_ifs <;> rfl
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [Set.disjoint_right.mp hdisj hx] }
  let e : V ≃ Fin a ⊕ Fin b := eCI.trans (Equiv.sumCongr eC eI)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  rw [SimpleGraph.completeSplitGraph_adj]
  simp only [ne_eq, e.injective.eq_iff]
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
  · have hex : (e x).isLeft = true := by simp [e, eCI, hx]
    simp only [hex, true_or, and_true]
    exact ⟨fun hne ↦ hC hx hy hne, G.ne_of_adj⟩
  · have hex : (e x).isLeft = true := by simp [e, eCI, hx]
    have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp [hex, hne, hCI x hx y (hmemI y hy)]
  · have hey : (e y).isLeft = true := by simp [e, eCI, hy]
    have hne : x ≠ y := fun h ↦ hx (h.symm ▸ hy)
    simp [hey, hne, (hCI y hy x (hmemI x hx)).symm]
  · have hex : (e x).isLeft = false := by simp [e, eCI, hx]
    have hey : (e y).isLeft = false := by simp [e, eCI, hy]
    simp only [hex, hey, Bool.false_eq_true, or_self, and_false, false_iff]
    intro hadj
    exact hI (hmemI x hx) (hmemI y hy) (G.ne_of_adj hadj) hadj

/-- Every finite graph `G` satisfying `IsCompleteSplitGraph G a b` has
$\sigma_t(G) = a b (b - 1)^2$. -/
theorem IsCompleteSplitGraph.sigmaTotalIrregularity_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : ℕ} (hG : IsCompleteSplitGraph G a b) :
    G.sigmaTotalIrregularity = (a : ℝ) * (b : ℝ) * ((b : ℝ) - 1) ^ 2 := by
  obtain ⟨e⟩ := hG.nonempty_iso_completeSplitGraph
  rw [e.sigmaTotalIrregularity_eq, sigmaTotalIrregularity_completeSplitGraph]

end CompleteSplitGraph

/-! ### 4. Generalized Complete $k$-Partite Graphs and Maximum-Degree Multiplicity -/

section GeneralizedCompleteMultipartite
variable {V : Type*}

/-- A graph `G` is a **generalized complete $k$-partite graph** if `V` partitions into `k` finite
nonempty pairwise disjoint parts `P i` such that each part induces a regular subgraph and vertices
in distinct parts are always adjacent. Explicit `(∀ i, (P i).Finite)` guards prevent infinite-set
`Set.ncard = 0` junk values. -/
def IsGeneralizedCompleteKPartite (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set V,
    (∀ i, (P i).Finite) ∧
    (∀ i, (P i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧
    (∀ i, ∃ r : ℕ, ∀ u ∈ P i, Set.ncard {v ∈ P i | G.Adj u v} = r) ∧
    (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v)

/-- Definitional expansion of `IsGeneralizedCompleteKPartite`. -/
theorem isGeneralizedCompleteKPartite_def (G : SimpleGraph V) (k : ℕ) :
    IsGeneralizedCompleteKPartite G k ↔
      ∃ P : Fin k → Set V,
        (∀ i, (P i).Finite) ∧
        (∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        (∀ i, ∃ r : ℕ, ∀ u ∈ P i, Set.ncard {v ∈ P i | G.Adj u v} = r) ∧
        (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v) := by rfl

@[simp, grind =] theorem isGeneralizedCompleteKPartite_iff (G : SimpleGraph V) (k : ℕ) :
    IsGeneralizedCompleteKPartite G k ↔
      ∃ P : Fin k → Set V,
        (∀ i, (P i).Finite) ∧
        (∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        (∀ i, ∃ r : ℕ, ∀ u ∈ P i, Set.ncard {v ∈ P i | G.Adj u v} = r) ∧
        (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v) := by rfl

/-- For a finite subset `S : Set V` (`[Fintype S]`) and `u ∈ S`, `Set.ncard {v ∈ S | G.Adj u v}`
equals the degree `(G.induce S).degree ⟨u, hu⟩` in the induced subgraph `G.induce S`. -/
theorem ncard_adj_inter_eq_degree_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype S] {u : V} (hu : u ∈ S) :
    Set.ncard {v ∈ S | G.Adj u v} = (G.induce S).degree ⟨u, hu⟩ := by
  have himg : Subtype.val '' ((G.induce S).neighborSet ⟨u, hu⟩) = {v ∈ S | G.Adj u v} := by
    ext v
    exact ⟨fun ⟨⟨w, hw⟩, hadj, hvw⟩ ↦ hvw ▸ ⟨hw, hadj⟩,
      fun ⟨hv, hadj⟩ ↦ ⟨⟨v, hv⟩, hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.coe_injective, SimpleGraph.ncard_neighborSet]

/-- Equivalence on finite vertex types characterizing `IsGeneralizedCompleteKPartite G k` via a
`Finset` partition whose induced subgraphs `(G.induce (P i : Set V))` satisfy
`SimpleGraph.IsRegular`. -/
theorem isGeneralizedCompleteKPartite_iff_finset_isRegular [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsGeneralizedCompleteKPartite G k ↔
      ∃ P : Fin k → Finset V,
        (∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (∀ v : V, ∃ i, v ∈ P i) ∧
        (∀ i, (G.induce (P i : Set V)).IsRegular) ∧
        (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun ⟨P, _, hne, hdisj, huniv, hreg, hadj⟩ ↦ ?_,
    fun ⟨P, hne, hdisj, huniv, hreg, hadj⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ (P i).toFinset, fun i ↦ Set.toFinset_nonempty.mpr (hne i),
      fun i j hij ↦ Set.disjoint_toFinset.mpr (hdisj hij), ?_, ?_, ?_⟩
    · intro u
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by rw [huniv]; trivial)
      exact ⟨i, Set.mem_toFinset.mpr hi⟩
    · intro i
      obtain ⟨r, hr⟩ := hreg i
      refine ⟨r, fun ⟨u, hu⟩ ↦ ?_⟩
      have huP : u ∈ P i := by simpa using hu
      have hdeg := ncard_adj_inter_eq_degree_induce G ((P i).toFinset : Set V) hu
      simp only [Finset.mem_coe, Set.mem_toFinset] at hdeg
      exact hdeg.symm.trans (hr u huP)
    · intro i j hij u hu v hv
      exact hadj i j hij u (Set.mem_toFinset.mp hu) v (Set.mem_toFinset.mp hv)
  · refine ⟨fun i ↦ (P i : Set V), fun i ↦ Finset.finite_toSet (P i),
      fun i ↦ Finset.coe_nonempty.mpr (hne i),
      fun i j hij ↦ Finset.disjoint_coe.mpr (hdisj hij), ?_, ?_, ?_⟩
    · ext u
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
      exact huniv u
    · intro i
      obtain ⟨r, hr⟩ := hreg i
      exact ⟨r, fun u hu ↦ (ncard_adj_inter_eq_degree_induce G (P i : Set V) hu).trans (hr ⟨u, hu⟩)⟩
    · intro i j hij u hu v hv
      exact hadj i j hij u hu v hv

/-- Existential wrapper asserting that `G` is a **generalized complete $k$-partite graph** for some
`k : ℕ`. -/
def IsGeneralizedCompleteMultipartite (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, IsGeneralizedCompleteKPartite G k

/-- Definitional expansion of `IsGeneralizedCompleteMultipartite`. -/
theorem isGeneralizedCompleteMultipartite_def (G : SimpleGraph V) :
    IsGeneralizedCompleteMultipartite G ↔ ∃ k : ℕ, IsGeneralizedCompleteKPartite G k := by rfl

@[simp, grind =] theorem isGeneralizedCompleteMultipartite_iff (G : SimpleGraph V) :
    IsGeneralizedCompleteMultipartite G ↔ ∃ k : ℕ, IsGeneralizedCompleteKPartite G k := by rfl

/-- Every finite complete multipartite graph (`SimpleGraph.IsCompleteMultipartite`) is a generalized
complete multipartite graph (its independent color classes induce `0`-regular subgraphs). -/
theorem isGeneralizedCompleteMultipartite_of_isCompleteMultipartite [Finite V] {G : SimpleGraph V}
    (hG : G.IsCompleteMultipartite) : IsGeneralizedCompleteMultipartite G := by
  classical
  have := Fintype.ofFinite V
  let r : V → V → Prop := fun u v ↦ u = v ∨ ¬ G.Adj u v
  have heqv : Equivalence r :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun e ↦ Or.inl e.symm) (fun hn ↦ Or.inr fun ha ↦ hn ha.symm)
      trans := fun {u v w} huv hvw ↦ by
        rcases huv with rfl | huv
        · exact hvw
        · rcases hvw with rfl | hvw
          · exact Or.inr huv
          · by_cases huw : u = w
            · exact Or.inl huw
            · exact Or.inr (hG.trans u v w huv hvw) }
  let s : Setoid V := ⟨r, heqv⟩
  let Q := Quotient s
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  refine ⟨Fintype.card Q, fun i ↦ {v : V | Quotient.mk s v = e i},
    fun _ ↦ Set.toFinite _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := Quotient.exists_rep (e i)
    exact ⟨v, hv⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro v hvi hvj
    exact hij (e.injective (hvi.symm.trans hvj))
  · ext v
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨e.symm (Quotient.mk s v), (e.apply_symm_apply _).symm⟩
  · intro i
    refine ⟨0, fun u hu ↦ ?_⟩
    have hempty : {v : V | v ∈ {w : V | Quotient.mk s w = e i} ∧ G.Adj u v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv hadj
      have hrel : r u v := Quotient.exact (hu.trans hv.symm)
      rcases hrel with rfl | hnadj
      · exact G.loopless.irrefl u hadj
      · exact hnadj hadj
    rw [hempty, Set.ncard_empty]
  · intro i j hij u hu v hv
    by_contra hnadj
    have hrel : r u v := Or.inr hnadj
    have heq : Quotient.mk s u = Quotient.mk s v := Quotient.sound hrel
    exact hij (e.injective (hu.symm.trans (heq.trans hv)))

end GeneralizedCompleteMultipartite

section MaxDegreeCard
variable {V W : Type*}

/-- Number of vertices $k = |\{v \in V \mid d(v) = \Delta(G)\}|$ attaining `G.maxDegree`. -/
def maxDegreeCard [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree)

/-- Definitional expansion of `maxDegreeCard`. -/
theorem maxDegreeCard_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegreeCard G = #(Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) := by rfl

/-- In `⊥`, every vertex attains the maximum degree `0`. -/
@[simp, grind =] theorem maxDegreeCard_bot [Fintype V] :
    maxDegreeCard (⊥ : SimpleGraph V) = Fintype.card V := by simp [maxDegreeCard_def]

/-- The number of maximum-degree vertices is at most `Fintype.card V`. -/
theorem maxDegreeCard_le_card [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegreeCard G ≤ Fintype.card V := (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Every nonempty finite simple graph has at least one vertex of maximum degree. -/
theorem one_le_maxDegreeCard [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ maxDegreeCard G := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm⟩⟩

/-- All vertices of `G` attain `G.maxDegree` if and only if `G` is regular. -/
theorem maxDegreeCard_eq_card_iff_isRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxDegreeCard G = Fintype.card V ↔ G.IsRegular := by
  rw [maxDegreeCard_def, Finset.card_eq_iff_eq_univ, SimpleGraph.isRegular_iff]
  have hall : (Finset.univ.filter fun v : V ↦ G.degree v = G.maxDegree) = Finset.univ ↔
      ∀ v : V, G.degree v = G.maxDegree := by simp [Finset.ext_iff]
  rw [hall]
  cases isEmpty_or_nonempty V
  · exact ⟨fun _ ↦ ⟨0, IsEmpty.elim ‹IsEmpty V›⟩, fun _ v ↦ IsEmpty.elim ‹IsEmpty V› v⟩
  · exact ⟨fun h ↦ ⟨G.maxDegree, h⟩, fun ⟨d, hd⟩ v ↦ (hd v).trans hd.maxDegree_eq.symm⟩

/-- Strictly fewer than `|V|` vertices attain `G.maxDegree` if and only if `G` is not regular. -/
theorem maxDegreeCard_lt_card_iff_not_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : maxDegreeCard G < Fintype.card V ↔ ¬ G.IsRegular := by
  rw [← maxDegreeCard_eq_card_iff_isRegular]; have := maxDegreeCard_le_card G; omega

/-- Graph isomorphisms preserve `maxDegreeCard`. -/
theorem maxDegreeCard_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : maxDegreeCard G = maxDegreeCard H := by
  rw [maxDegreeCard_def, maxDegreeCard_def]
  refine Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩)
  · rw [e.degree_eq v, (Finset.mem_filter.mp hv).2, e.maxDegree_eq]
  · rw [e.symm.degree_eq w, (Finset.mem_filter.mp hw).2, e.symm.maxDegree_eq]

end MaxDegreeCard

end Papers.arxiv_2411_04881
