module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng and Zixiang Xu,
"Bollobás-Erdős-Tuza conjecture for graphs with no induced K_{s,t}",
arXiv:2405.18264 (v1), https://arxiv.org/abs/2405.18264v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Tactic.FinCases

/-!
# Linear Clique Number in Dense Induced-$C_4$-Free Graphs

This module formalizes Section 3.1 of Xinbu Cheng and Zixiang Xu,
*Bollobás–Erdős–Tuza conjecture for graphs with no induced $K_{s,t}$* (`arXiv:2405.18264v2`),
giving a self-contained dependent-random-choice proof of the Gyárfás–Hubenko–Solymosi / Holmsen
theorem that every $n$-vertex induced-$C_4$-free simple graph with at least $\alpha \binom{n}{2}$
edges ($\alpha > 0$) contains a clique of size at least $\beta n$ for an explicit constant
$\beta > 0$ (specifically $\beta = \alpha^2 / 128$ when $\alpha \le 1$).

## Main declarations

- `SimpleGraph.IsInducedSubgraphFree.isClique_commonNeighbors_of_not_adj`: in an induced-$C_4$-free
  graph, the common neighborhood $N(u) \cap N(v)$ of any two distinct non-adjacent vertices forms a
  clique.
- `SimpleGraph.IsInducedSubgraphFree.ncard_commonNeighbors_le_cliqueNum_of_not_adj`: in a finite
  induced-$C_4$-free graph, $|N(u) \cap N(v)| \le \omega(G)$ for any missing edge $\{u, v\}$.
- `SimpleGraph.IsInducedSubgraphFree.add_choose_two_le_natCard_compl_edgeSet`: if an
  induced-$C_4$-free graph has a matching of size $s$ in the complement of an induced subgraph
  $G[U]$, then $G[U]$ has at least $s + \binom{s}{2}$ missing edges.
- `SimpleGraph.card_neighborFinset_add_one_le_cliqueNum_add_two_mul`: for any maximal matching of
  missing edges inside $N(x)$ of size $s$, $|N(x)| + 1 \le \omega(G) + 2s$.
- `SimpleGraph.IsInducedSubgraphFree.exists_missingEdge_matching_neighborFinset`: combined maximal
  missing-edge matching bounds inside $U = N(x)$ for finite induced-$C_4$-free graphs.
- `SimpleGraph.IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four` and
  `SimpleGraph.IsInducedSubgraphFree.mul_natCard_le_cliqueNum_of_cycleGraph_four`: quantitative
  linear clique bound $(\alpha^2 / 128) |V(G)| \le \omega(G)$ for $\alpha \in (0, 1]$.
- `SimpleGraph.exists_pos_cliqueNum_ge_of_isInducedSubgraphFree_cycleGraph_four` and
  `SimpleGraph.exists_pos_cliqueNum_ge_of_natCard_edgeSet_cycleGraph_four`: existential linear
  clique-number theorem for dense induced-$C_4$-free graphs (with and without `DecidableRel`).
- `SimpleGraph.IsChordal.isInducedSubgraphFree_cycleGraph_four` and
  `SimpleGraph.twoCliqueEight_isInducedSubgraphFree_dense_ne_top`: chordal bridge and
  concrete non-empty, non-complete 8-vertex witness $K_4 \sqcup K_4$ verifying joint consistency of
  all hypotheses.

## Source correspondence

- `main.tex` (`arXiv:2405.18264v2`), Section 3.1:
  - `\label{thm:CliqueC4Free}` and its dependent-random-choice proof:
    `SimpleGraph.IsInducedSubgraphFree.isClique_commonNeighbors_of_not_adj`,
    `SimpleGraph.IsInducedSubgraphFree.add_choose_two_le_natCard_compl_edgeSet`,
    `SimpleGraph.card_neighborFinset_add_one_le_cliqueNum_add_two_mul`,
    `SimpleGraph.IsInducedSubgraphFree.exists_missingEdge_matching_neighborFinset`,
    `SimpleGraph.IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four`,
    `SimpleGraph.IsInducedSubgraphFree.mul_natCard_le_cliqueNum_of_cycleGraph_four`,
    `SimpleGraph.exists_pos_cliqueNum_ge_of_isInducedSubgraphFree_cycleGraph_four`,
    `SimpleGraph.exists_pos_cliqueNum_ge_of_natCard_edgeSet_cycleGraph_four`.

-/

@[expose] public section

namespace Papers.arxiv_2405_18264

open SimpleGraph

/-! ### 1. Induced $4$-Cycles and Common Neighborhoods of Missing Edges -/

section CommonNeighbors

variable {V : Type*} {G : SimpleGraph V}

private def cycleGraphFourEmbeddingOfVertices {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃) : cycleGraph 4 ↪g G where
  toFun := fun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  inj' i j hij := by
    by_contra hne
    have hne01 := G.ne_of_adj h01
    have hne12 := G.ne_of_adj h12
    have hne23 := G.ne_of_adj h23
    have hne30 := G.ne_of_adj h30
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | exact hne rfl
      | exact hne01 hij | exact hne01 hij.symm
      | exact hne12 hij | exact hne12 hij.symm
      | exact hne23 hij | exact hne23 hij.symm
      | exact hne30 hij | exact hne30 hij.symm
      | exact hne02 hij | exact hne02 hij.symm
      | exact hne13 hij | exact hne13 hij.symm
  map_rel_iff' {i j} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h ↦ hn02 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h ↦ hn13 h.symm
    fin_cases i <;> fin_cases j <;> dsimp
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h01⟩
    · exact ⟨fun h ↦ (hn02 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h03⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h10⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h12⟩
    · exact ⟨fun h ↦ (hn13 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hn20 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h21⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h23⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h30⟩
    · exact ⟨fun h ↦ (hn31 h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ h32⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩

private lemma not_cycle_four_of_isInducedSubgraphFree
    (hG : G.IsInducedSubgraphFree (cycleGraph 4)) {v₀ v₁ v₂ v₃ : V}
    (hne02 : v₀ ≠ v₂) (hne13 : v₁ ≠ v₃)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃) : False :=
  ((isInducedSubgraphFree_iff G (cycleGraph 4)).mp hG).false
    (cycleGraphFourEmbeddingOfVertices hne02 hne13 h01 h12 h23 h30 hn02 hn13)

/-- In an induced-$C_4$-free simple graph, the common neighborhood $N(u) \cap N(v)$ of any two
distinct non-adjacent vertices $u$ and $v$ is a clique. -/
theorem IsInducedSubgraphFree.isClique_commonNeighbors_of_not_adj
    (hG : G.IsInducedSubgraphFree (cycleGraph 4)) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsClique (G.neighborSet u ∩ G.neighborSet v) := by
  intro w₁ hw₁ w₂ hw₂ hw₁₂
  by_contra hnw
  exact not_cycle_four_of_isInducedSubgraphFree hG huv hw₁₂
    hw₁.1 hw₁.2.symm hw₂.2 hw₂.1.symm hnadj hnw

/-- In a finite induced-$C_4$-free simple graph, the number of common neighbors of any two distinct
non-adjacent vertices is at most the clique number $\omega(G)$. -/
theorem IsInducedSubgraphFree.ncard_commonNeighbors_le_cliqueNum_of_not_adj [Finite V]
    (hG : G.IsInducedSubgraphFree (cycleGraph 4)) {u v : V}
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G.neighborSet u ∩ G.neighborSet v).ncard ≤ G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcl : G.IsClique ((G.neighborSet u ∩ G.neighborSet v).toFinset : Set V) := by
    simpa using IsInducedSubgraphFree.isClique_commonNeighbors_of_not_adj hG huv hnadj
  rw [Set.ncard_eq_toFinset_card']
  exact hcl.card_le_cliqueNum

end CommonNeighbors

/-! ### 2. Maximal Missing-Edge Matchings Inside Neighborhoods -/

section MissingEdgeMatching

private lemma eq_of_mem_of_mem_matching_edgeSet {W : Type*} {H : SimpleGraph W} {M : Subgraph H}
    (hM : M.IsMatching) {e₁ e₂ : Sym2 W} (he₁ : e₁ ∈ M.edgeSet) (he₂ : e₂ ∈ M.edgeSet)
    {v : W} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  have hadj₁ : M.Adj v (Sym2.Mem.other hv₁) := by
    rw [← M.mem_edgeSet, Sym2.other_spec hv₁]; exact he₁
  have hadj₂ : M.Adj v (Sym2.Mem.other hv₂) := by
    rw [← M.mem_edgeSet, Sym2.other_spec hv₂]; exact he₂
  rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hM.eq_of_adj_left hadj₁ hadj₂]

private lemma exists_cross_missing_edge_of_matching {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (cycleGraph 4)) {U : Set V}
    {M : Subgraph (G.induce U)ᶜ} (hM : M.IsMatching)
    (p : {q : Sym2 M.edgeSet // ¬ q.IsDiag}) :
    ∃ f : ↑((G.induce U)ᶜ.edgeSet \ M.edgeSet),
      ∃ e₁ e₂ : M.edgeSet, p.1 = s(e₁, e₂) ∧ ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, f.1 = s(u, v) := by
  obtain ⟨q, hq⟩ := p
  induction q using Sym2.ind with
  | _ e₁ e₂ =>
    have he₁₂ : e₁ ≠ e₂ := by simpa [Sym2.mk_isDiag_iff] using hq
    have he₁_ne : e₁.1 ≠ e₂.1 := Subtype.coe_ne_coe.mpr he₁₂
    obtain ⟨e₁_val, he₁_mem⟩ := e₁
    obtain ⟨e₂_val, he₂_mem⟩ := e₂
    induction e₁_val using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂_val using Sym2.ind with
      | _ a₂ b₂ =>
        have ha₁b₁ : (G.induce U)ᶜ.Adj a₁ b₁ := M.adj_sub he₁_mem
        have ha₂b₂ : (G.induce U)ᶜ.Adj a₂ b₂ := M.adj_sub he₂_mem
        have hcross : ∃ u ∈ (s(a₁, b₁) : Sym2 ↑U), ∃ v ∈ (s(a₂, b₂) : Sym2 ↑U),
            ¬ G.Adj u.1 v.1 := by
          by_contra! hall
          exact not_cycle_four_of_isInducedSubgraphFree hG
            (Subtype.coe_ne_coe.mpr ha₁b₁.1) (Subtype.coe_ne_coe.mpr ha₂b₂.1)
            (hall a₁ (Sym2.mem_mk_left _ _) a₂ (Sym2.mem_mk_left _ _))
            (hall b₁ (Sym2.mem_mk_right _ _) a₂ (Sym2.mem_mk_left _ _)).symm
            (hall b₁ (Sym2.mem_mk_right _ _) b₂ (Sym2.mem_mk_right _ _))
            (hall a₁ (Sym2.mem_mk_left _ _) b₂ (Sym2.mem_mk_right _ _)).symm
            ha₁b₁.2 ha₂b₂.2
        obtain ⟨u, hu, v, hv, hnuv⟩ := hcross
        have huv_ne : u ≠ v := fun huv ↦ he₁_ne <|
          eq_of_mem_of_mem_matching_edgeSet hM he₁_mem he₂_mem hu (huv ▸ hv)
        have hf_edge : s(u, v) ∈ (G.induce U)ᶜ.edgeSet := ⟨huv_ne, hnuv⟩
        have hf_notM : s(u, v) ∉ M.edgeSet := fun hfM ↦ he₁_ne <|
          (eq_of_mem_of_mem_matching_edgeSet hM he₁_mem hfM hu (Sym2.mem_mk_left u v)).trans
            (eq_of_mem_of_mem_matching_edgeSet hM hfM he₂_mem (Sym2.mem_mk_right u v) hv)
        exact ⟨⟨s(u, v), hf_edge, hf_notM⟩, ⟨s(a₁, b₁), he₁_mem⟩, ⟨s(a₂, b₂), he₂_mem⟩,
          rfl, u, hu, v, hv, rfl⟩

/-- If $G$ is induced-$C_4$-free and $M$ is a matching of missing edges inside a finite vertex
subset $U \subseteq V$, then $U$ spans at least $s + \binom{s}{2}$ missing edges of $G$, where
$s = |E(M)|$. -/
theorem IsInducedSubgraphFree.add_choose_two_le_natCard_compl_edgeSet {V : Type*}
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (cycleGraph 4)) (U : Set V) [Finite U]
    {M : Subgraph (G.induce U)ᶜ} (hM : M.IsMatching) :
    Nat.card M.edgeSet + (Nat.card M.edgeSet).choose 2 ≤ Nat.card (G.induce U)ᶜ.edgeSet := by
  classical
  have : Fintype U := Fintype.ofFinite U
  let H : SimpleGraph U := (G.induce U)ᶜ
  let φ : {q : Sym2 M.edgeSet // ¬ q.IsDiag} → ↑(H.edgeSet \ M.edgeSet) :=
    fun p ↦ (exists_cross_missing_edge_of_matching hG hM p).choose
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hφ
    obtain ⟨e₁, e₂, hp₁, u₁, hu₁, v₁, hv₁, hf₁⟩ :=
      (exists_cross_missing_edge_of_matching hG hM p₁).choose_spec
    obtain ⟨e₁', e₂', hp₂, u₂, hu₂, v₂, hv₂, hf₂⟩ :=
      (exists_cross_missing_edge_of_matching hG hM p₂).choose_spec
    have hsym : (s(u₁, v₁) : Sym2 U) = s(u₂, v₂) :=
      hf₁.symm.trans ((congrArg Subtype.val hφ).trans hf₂)
    apply Subtype.ext
    rw [hp₁, hp₂]
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : e₁ = e₁' := Subtype.ext <|
        eq_of_mem_of_mem_matching_edgeSet hM e₁.2 e₁'.2 hu₁ hu₂
      have h2 : e₂ = e₂' := Subtype.ext <|
        eq_of_mem_of_mem_matching_edgeSet hM e₂.2 e₂'.2 hv₁ hv₂
      rw [h1, h2]
    · have h1 : e₁ = e₂' := Subtype.ext <|
        eq_of_mem_of_mem_matching_edgeSet hM e₁.2 e₂'.2 hu₁ hv₂
      have h2 : e₂ = e₁' := Subtype.ext <|
        eq_of_mem_of_mem_matching_edgeSet hM e₂.2 e₁'.2 hv₁ hu₂
      rw [h1, h2, Sym2.eq_swap]
  have hchoose_le : (Fintype.card M.edgeSet).choose 2 ≤ Fintype.card ↑(H.edgeSet \ M.edgeSet) := by
    rw [← Sym2.card_subtype_not_diag]
    exact Fintype.card_le_of_injective φ hφ_inj
  have hunion : M.edgeSet.toFinset ∪ (H.edgeSet \ M.edgeSet).toFinset = H.edgeFinset := by
    ext e
    simp only [Finset.mem_union, Set.mem_toFinset, Set.mem_sdiff, mem_edgeFinset]
    exact ⟨fun h ↦ h.elim (fun hm ↦ M.edgeSet_subset hm) And.left,
      fun he ↦ em (e ∈ M.edgeSet) |>.imp_right fun hnm ↦ ⟨he, hnm⟩⟩
  have hdisj : Disjoint M.edgeSet.toFinset (H.edgeSet \ M.edgeSet).toFinset := by
    rw [Finset.disjoint_left]
    intro e hm hdiff
    exact (Set.mem_toFinset.mp hdiff).2 (Set.mem_toFinset.mp hm)
  have hcard_eq : Fintype.card M.edgeSet + Fintype.card ↑(H.edgeSet \ M.edgeSet) =
      Fintype.card H.edgeSet := by
    rw [← Set.toFinset_card, ← Set.toFinset_card, ← Finset.card_union_of_disjoint hdisj,
      hunion, H.edgeFinset_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  dsimp only [H] at hchoose_le hcard_eq
  omega

private lemma card_verts_eq_two_mul_card_edgeSet {W : Type*} {H : SimpleGraph W}
    {M : Subgraph H} (hM : M.IsMatching) [Fintype M.verts] [Fintype M.edgeSet] :
    Fintype.card M.verts = 2 * Fintype.card M.edgeSet := by
  classical
  have hsum : Fintype.card M.verts = 2 * M.coe.edgeFinset.card := by
    have h1 := M.coe.sum_degrees_eq_twice_card_edges
    have h2 : (Finset.univ : Finset M.verts).card * 1 = 2 * M.coe.edgeFinset.card :=
      (Finset.sum_const_nat fun v _ ↦ by
        convert degree_eq_one_iff_existsUnique_adj.mpr ?_
        obtain ⟨w, hw, huniq⟩ := hM v.2
        exact ⟨⟨w, M.edge_vert hw.symm⟩, hw,
          fun ⟨y, _⟩ hvy ↦ Subtype.ext (huniq y hvy)⟩).symm.trans h1
    simpa using h2
  let eEquiv : M.coe.edgeSet ≃ M.edgeSet :=
    { toFun := fun e ↦ ⟨Sym2.map Subtype.val e.1, by
        obtain ⟨q, hq⟩ := e
        induction q using Sym2.ind with
        | _ a b => exact hq⟩
      invFun := fun e ↦ ⟨Sym2.pmap (fun w hw ↦ (⟨w, hw⟩ : M.verts)) e.1
        (fun w hw ↦ M.mem_verts_of_mem_edge e.2 hw), by
        obtain ⟨q, hq⟩ := e
        induction q using Sym2.ind with
        | _ a b => exact hq⟩
      left_inv := fun ⟨q, _⟩ ↦ by
        induction q using Sym2.ind with
        | _ a b => rfl
      right_inv := fun ⟨q, _⟩ ↦ by
        induction q using Sym2.ind with
        | _ a b => rfl }
  rw [hsum, M.coe.edgeFinset_card, Fintype.card_congr eEquiv]

private lemma not_adj_of_maximal_isMatching {W : Type*} {H : SimpleGraph W} {M : Subgraph H}
    (hM : Maximal Subgraph.IsMatching M) {a b : W} (ha : a ∉ M.verts) (hb : b ∉ M.verts) :
    ¬ H.Adj a b := by
  intro hab
  let M' : Subgraph H := M ⊔ H.subgraphOfAdj hab
  have hdisj : Disjoint M.support (H.subgraphOfAdj hab).support := by
    rw [hM.prop.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj hab).support_eq_verts,
      subgraphOfAdj_verts, Set.disjoint_right]
    rintro w (rfl | rfl)
    · exact ha
    · exact hb
  have hM'_match : M'.IsMatching := hM.prop.sup (Subgraph.IsMatching.subgraphOfAdj hab) hdisj
  have hlt : M < M' := lt_of_le_of_ne le_sup_left fun heq ↦ by
    have ha' : a ∈ M'.verts := Or.inr (by simp)
    exact ha (heq ▸ ha')
  exact hM.not_prop_of_gt hlt hM'_match

/-- For any finite graph $G$, any vertex $x \in V(G)$, and any maximal matching $M$ of missing
edges inside $N(x)$, the unmatched neighbors of $x$ together with $x$ form a clique in $G$,
yielding $|N(x)| + 1 \le \omega(G) + 2 |E(M)|$. -/
theorem card_neighborFinset_add_one_le_cliqueNum_add_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (x : V)
    {M : Subgraph (G.induce (G.neighborSet x))ᶜ} (hM : Maximal Subgraph.IsMatching M) :
    (G.neighborFinset x).card + 1 ≤ G.cliqueNum + 2 * Nat.card M.edgeSet := by
  classical
  let U : Set V := G.neighborSet x
  let K₀ : Finset U := M.vertsᶜ.toFinset
  let S : Finset V := insert x (K₀.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hx_not_mem : x ∉ K₀.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ hux
    have hux_adj : G.Adj x u.1 := u.2
    rw [hux] at hux_adj
    exact G.loopless.irrefl x hux_adj
  have hS_card : S.card = K₀.card + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_map]
  have hS_clique : G.IsClique (S : Set V) := by
    intro u hu v hv huv
    simp only [S, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, K₀, Set.mem_toFinset,
      Set.mem_compl_iff] at hu hv
    rcases hu with rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | ⟨b, hb, rfl⟩
    · exact (huv rfl).elim
    · exact b.2
    · exact a.2.symm
    · have hab_ne : a ≠ b := fun h ↦ huv (congrArg Subtype.val h)
      by_contra hnadj
      exact not_adj_of_maximal_isMatching hM ha hb ⟨hab_ne, hnadj⟩
  have hS_le : S.card ≤ G.cliqueNum := hS_clique.card_le_cliqueNum
  have hpart : K₀.card + Fintype.card M.verts = (G.neighborFinset x).card := by
    have h1 : (M.verts.toFinset)ᶜ.card + M.verts.toFinset.card = Fintype.card U :=
      Finset.card_compl_add_card M.verts.toFinset
    have hU : Fintype.card U = (G.neighborFinset x).card :=
      (G.card_neighborSet_eq_degree x).trans (G.card_neighborFinset_eq_degree x).symm
    rwa [← Set.toFinset_compl, Set.toFinset_card M.verts, hU] at h1
  have hM_verts : Fintype.card M.verts = 2 * Nat.card M.edgeSet := by
    rw [Nat.card_eq_fintype_card]
    exact card_verts_eq_two_mul_card_edgeSet hM.prop
  omega

/-- In any finite induced-$C_4$-free simple graph $G$, for every vertex $x$ there exists a
nonnegative integer $s$ (the size of a maximal matching of missing edges inside
$U = G.\mathrm{neighborFinset}\,x$) such that $U$ contains at least $s + \binom{s}{2}$ missing
edges and $|U| + 1 \le \omega(G) + 2s$. -/
theorem IsInducedSubgraphFree.exists_missingEdge_matching_neighborFinset {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsInducedSubgraphFree (cycleGraph 4)) (x : V) :
    ∃ s : ℕ,
      s + s.choose 2 ≤ Nat.card (G.induce (G.neighborFinset x : Set V))ᶜ.edgeSet ∧
      (G.neighborFinset x).card + 1 ≤ G.cliqueNum + 2 * s := by
  have hbot : (⊥ : Subgraph (G.induce (G.neighborSet x))ᶜ).IsMatching := by
    intro v hv; exact hv.elim
  obtain ⟨M, -, hM⟩ := Finite.exists_le_maximal hbot
  refine ⟨Nat.card M.edgeSet, ?_, card_neighborFinset_add_one_le_cliqueNum_add_two_mul x hM⟩
  rw [coe_neighborFinset]
  exact IsInducedSubgraphFree.add_choose_two_le_natCard_compl_edgeSet hG (G.neighborSet x) hM.prop

end MissingEdgeMatching

/-! ### 3. Dependent-Random-Choice Linear Clique Bound (`β = α ^ 2 / 128`) -/

section QuantitativeCliqueBound

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
  omega

private lemma two_mul_add_choose_two (s : ℕ) : 2 * (s + s.choose 2) = s * (s + 1) := by
  rw [Nat.mul_add, two_mul_choose_two]
  rcases s with _ | s
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
        fun hne ↦ (em (G.Adj u v)).imp_right fun hn ↦ ⟨hne, hn⟩⟩
  rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
    hunion, card_edgeFinset_top_eq_card_choose_two]

private lemma sum_natCard_compl_edgeSet_neighborSet_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℝ}
    (hB : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ) ≤ B) :
    (∑ x : V, (Nat.card (G.induce (G.neighborSet x))ᶜ.edgeSet : ℝ)) ≤
      ((Fintype.card V).choose 2 - G.edgeFinset.card : ℝ) * B := by
  classical
  have hfilter : ∀ x : V, Nat.card (G.induce (G.neighborSet x))ᶜ.edgeSet =
      (Gᶜ.edgeFinset.filter (fun e ↦ ∀ w ∈ e, G.Adj x w)).card := by
    intro x
    rw [Nat.card_eq_fintype_card, ← (G.induce (G.neighborSet x))ᶜ.edgeFinset_card]
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset]
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨⟨Subtype.coe_ne_coe.mpr he.1, he.2⟩, ?_⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact a.2
        · exact b.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      rcases he with ⟨he_compl, hx_adj⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ G.neighborSet x := hx_adj u (Sym2.mem_mk_left u v)
        have hv : v ∈ G.neighborSet x := hx_adj v (Sym2.mem_mk_right u v)
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        rw [mem_edgeFinset]
        exact ⟨fun h ↦ he_compl.1 (congrArg Subtype.val h), he_compl.2⟩
  have hboole1 : ∀ x : V, (Gᶜ.edgeFinset.filter (fun e ↦ ∀ w ∈ e, G.Adj x w)).card =
      ∑ e ∈ Gᶜ.edgeFinset, (if ∀ w ∈ e, G.Adj x w then (1 : ℕ) else 0) :=
    fun x ↦ Finset.card_filter (fun e ↦ ∀ w ∈ e, G.Adj x w) Gᶜ.edgeFinset
  have hboole2 : ∀ e : Sym2 V, (Finset.univ.filter (fun x : V ↦ ∀ w ∈ e, G.Adj x w)).card =
      ∑ x : V, (if ∀ w ∈ e, G.Adj x w then (1 : ℕ) else 0) :=
    fun e ↦ Finset.card_filter (fun x : V ↦ ∀ w ∈ e, G.Adj x w) Finset.univ
  have hsum_eq :
      (∑ x : V, Nat.card (G.induce (G.neighborSet x))ᶜ.edgeSet) =
        ∑ e ∈ Gᶜ.edgeFinset, (Finset.univ.filter (fun x : V ↦ ∀ w ∈ e, G.Adj x w)).card := by
    simp_rw [hfilter, hboole1, hboole2]
    exact Finset.sum_comm
  have hterm_le : ∀ e ∈ Gᶜ.edgeFinset,
      ((Finset.univ.filter (fun x : V ↦ ∀ w ∈ e, G.Adj x w)).card : ℝ) ≤ B := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hset : Finset.univ.filter (fun x : V ↦ ∀ w ∈ s(u, v), G.Adj x w) =
          (G.neighborSet u ∩ G.neighborSet v).toFinset := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, forall_eq_or_imp,
          forall_eq, Set.mem_toFinset, Set.mem_inter_iff, mem_neighborSet]
        rw [G.adj_comm x u, G.adj_comm x v]
      rw [hset, ← Set.ncard_eq_toFinset_card']
      exact hB u v he.1 he.2
  have h1 : (∑ x : V, (Nat.card (G.induce (G.neighborSet x))ᶜ.edgeSet : ℝ)) ≤
      (Gᶜ.edgeFinset.card : ℝ) * B := by
    rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
    calc ∑ e ∈ Gᶜ.edgeFinset, ((Finset.univ.filter (fun x : V ↦ ∀ w ∈ e, G.Adj x w)).card : ℝ)
        ≤ ∑ e ∈ Gᶜ.edgeFinset, B := Finset.sum_le_sum hterm_le
      _ = (Gᶜ.edgeFinset.card : ℝ) * B := by simp
  have hcompl_eq : (Gᶜ.edgeFinset.card : ℝ) = ((Fintype.card V).choose 2 : ℝ) -
      (G.edgeFinset.card : ℝ) := by
    have hadd : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) =
        ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast card_edgeFinset_add_compl G
    linarith
  rwa [hcompl_eq] at h1

/-- **Quantitative linear clique bound for dense induced-$C_4$-free graphs.** If $G$ is a finite
induced-$C_4$-free simple graph on $n$ vertices with at least $\alpha \binom{n}{2}$ edges for
$\alpha \in (0, 1]$, then $\omega(G) \ge (\alpha^2 / 128) n$. -/
theorem IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsInducedSubgraphFree (cycleGraph 4))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (he : α * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    (α ^ 2 / 128) * (Fintype.card V : ℝ) ≤ (G.cliqueNum : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [hn0]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn_pos) with hn1 | hn2
  · have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
    have hcl1 : (1 : ℝ) ≤ (G.cliqueNum : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
    have hn1_r : (n : ℝ) = 1 := by exact_mod_cast hn1.symm
    rw [hn1_r]
    nlinarith [sq_nonneg (1 - α)]
  rcases eq_or_lt_of_le hα₁ with rfl | hα_lt
  · have hle : G.edgeFinset.card ≤ n.choose 2 := G.card_edgeFinset_le_card_choose_two
    have hge : n.choose 2 ≤ G.edgeFinset.card := by
      exact_mod_cast (by linarith : (n.choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    have heq_edges : G.edgeFinset.card = n.choose 2 := le_antisymm hle hge
    have hcompl_zero : Gᶜ.edgeFinset.card = 0 := by
      have hadd : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 :=
        card_edgeFinset_add_compl G
      omega
    have hG_top : G = ⊤ := compl_inj_iff.mp <| by
      simpa using edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcompl_zero)
    subst hG_top
    rw [cliqueNum_top, Nat.card_eq_fintype_card]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  let β : ℝ := α ^ 2 / 128
  have hβ_pos : 0 < β := by positivity
  by_cases hpair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      β * (n : ℝ) ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)
  · obtain ⟨u, v, huv, hnadj, hcn⟩ := hpair
    exact hcn.trans <| by
      exact_mod_cast
        IsInducedSubgraphFree.ncard_commonNeighbors_le_cliqueNum_of_not_adj hG huv hnadj
  · push Not at hpair
    have hB : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ) ≤ β * (n : ℝ) :=
      fun u v huv hnadj ↦ (hpair u v huv hnadj).le
    have hchoose_r : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
      have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hn_pos, Nat.cast_one] at hcast
      exact hcast
    have hsum_deg : α * (n : ℝ) * ((n : ℝ) - 1) ≤ ∑ x : V, (G.degree x : ℝ) := by
      have hdeg2 : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      nlinarith
    let Y : V → ℕ := fun x ↦ Nat.card (G.induce (G.neighborSet x))ᶜ.edgeSet
    have hsum_Y : (∑ x : V, (Y x : ℝ)) ≤
        (1 - α) * (n.choose 2 : ℝ) * (β * (n : ℝ)) := by
      have h1 := sum_natCard_compl_edgeSet_neighborSet_le G hB
      have hcompl_le : ((n.choose 2 : ℝ) - (G.edgeFinset.card : ℝ)) ≤
          (1 - α) * (n.choose 2 : ℝ) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcompl_le (by positivity))
    let W : V → ℝ := fun x ↦
      β * (1 - α) * (n : ℝ) * ((G.degree x : ℝ) - α * ((n : ℝ) - 1) / 2) - α * (Y x : ℝ)
    have hsum_W : 0 ≤ ∑ x : V, W x := by
      have hW_expand : (∑ x : V, W x) =
          β * (1 - α) * (n : ℝ) * ((∑ x : V, (G.degree x : ℝ)) -
            (n : ℝ) * (α * ((n : ℝ) - 1) / 2)) - α * (∑ x : V, (Y x : ℝ)) := by
        simp only [W, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rfl
      rw [hW_expand]
      have hterm1 : β * (1 - α) * (n : ℝ) * (α * (n : ℝ) * ((n : ℝ) - 1) / 2) ≤
          β * (1 - α) * (n : ℝ) * ((∑ x : V, (G.degree x : ℝ)) -
            (n : ℝ) * (α * ((n : ℝ) - 1) / 2)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        have : 0 < 1 - α := sub_pos.mpr hα_lt
        positivity
      have hterm2 : α * (∑ x : V, (Y x : ℝ)) ≤
          α * ((1 - α) * (n.choose 2 : ℝ) * (β * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_Y hα₀.le
      have hchoose_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
      have hident : α * ((1 - α) * (n.choose 2 : ℝ) * (β * (n : ℝ))) =
          β * (1 - α) * (n : ℝ) * (α * (n : ℝ) * ((n : ℝ) - 1) / 2) := by
        rw [hchoose_eq]; ring
      linarith
    have hV_nonempty : (Finset.univ : Finset V).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hn_pos)
    obtain ⟨x, -, hxW⟩ : ∃ x ∈ (Finset.univ : Finset V), 0 ≤ W x := by
      by_contra! hall_neg
      obtain ⟨x₀, hx₀⟩ := hV_nonempty
      have herase : ∑ y ∈ Finset.univ.erase x₀, W y ≤ 0 :=
        Finset.sum_nonpos fun y hy ↦ (hall_neg y (Finset.mem_univ y)).le
      have hsplit : W x₀ + ∑ y ∈ Finset.univ.erase x₀, W y = ∑ y : V, W y :=
        Finset.add_sum_erase Finset.univ W hx₀
      linarith [hall_neg x₀ hx₀]
    have hC_pos : 0 < β * (1 - α) * (n : ℝ) := by
      have : 0 < 1 - α := sub_pos.mpr hα_lt
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      positivity
    set u : ℝ := (G.degree x : ℝ)
    have hu_nonneg : 0 ≤ u := Nat.cast_nonneg _
    have hY_nonneg : 0 ≤ (Y x : ℝ) := Nat.cast_nonneg _
    have hu_half : α * ((n : ℝ) - 1) / 2 ≤ u := by
      have hmul_nonneg : 0 ≤ β * (1 - α) * (n : ℝ) * (u - α * ((n : ℝ) - 1) / 2) := by
        dsimp [W] at hxW; nlinarith
      have hsub_nonneg : 0 ≤ u - α * ((n : ℝ) - 1) / 2 :=
        nonneg_of_mul_nonneg_right hmul_nonneg hC_pos
      linarith
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hu_lower : α * (n : ℝ) ≤ 4 * u := by nlinarith
    have hY_upper : 128 * (Y x : ℝ) ≤ α * (n : ℝ) * u := by
      have h1 : α * (Y x : ℝ) ≤ β * (1 - α) * (n : ℝ) * u := by
        have hn1_pos : 0 ≤ α * ((n : ℝ) - 1) / 2 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by linarith
          positivity
        have hstep : β * (1 - α) * (n : ℝ) * (u - α * ((n : ℝ) - 1) / 2) ≤
            β * (1 - α) * (n : ℝ) * u :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
        dsimp [W] at hxW
        linarith
      have h2 : β * (1 - α) * (n : ℝ) * u ≤ β * (n : ℝ) * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (by nlinarith : β * (1 - α) ≤ β) (Nat.cast_nonneg n)) hu_nonneg
      have h3 : α * (128 * (Y x : ℝ)) ≤ α * (α * (n : ℝ) * u) := by
        dsimp [β] at h1 h2; nlinarith
      exact le_of_mul_le_mul_left h3 hα₀
    obtain ⟨s, hs_edges, hs_clique⟩ :=
      IsInducedSubgraphFree.exists_missingEdge_matching_neighborFinset hG x
    rw [coe_neighborFinset] at hs_edges
    rw [card_neighborFinset_eq_degree] at hs_clique
    by_cases hs_small : 4 * (s : ℝ) ≤ u
    · have hs_cl_r : u + 1 ≤ (G.cliqueNum : ℝ) + 2 * (s : ℝ) := by
        have hcast : (G.degree x : ℝ) + 1 ≤ (G.cliqueNum : ℝ) + 2 * (s : ℝ) := by
          exact_mod_cast hs_clique
        exact hcast
      have hα2_le : α ^ 2 * (n : ℝ) ≤ α * (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      linarith
    · push Not at hs_small
      have hs_quad_nat : s * (s + 1) ≤ 2 * Y x := by
        rw [← two_mul_add_choose_two]
        exact Nat.mul_le_mul_left 2 hs_edges
      have hs_quad : (s : ℝ) * ((s : ℝ) + 1) ≤ 2 * (Y x : ℝ) := by exact_mod_cast hs_quad_nat
      have h4u : α * (n : ℝ) * u ≤ 4 * u * u :=
        mul_le_mul_of_nonneg_right hu_lower hu_nonneg
      exfalso
      nlinarith [sq_nonneg (4 * (s : ℝ) - u)]

/-- `DecidableRel`-free quantitative linear clique bound on arbitrary finite vertex types: every
finite induced-$C_4$-free graph $G$ with $|E(G)| \ge \alpha \binom{|V(G)|}{2}$ ($\alpha \in (0, 1]$)
satisfies $\omega(G) \ge (\alpha^2 / 128) |V(G)|$. -/
theorem IsInducedSubgraphFree.mul_natCard_le_cliqueNum_of_cycleGraph_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (cycleGraph 4))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (he : α * ((Nat.card V).choose 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ)) :
    (α ^ 2 / 128) * (Nat.card V : ℝ) ≤ (G.cliqueNum : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at he ⊢
  rw [Nat.card_eq_fintype_card, G.card_edgeSet] at he
  exact IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four hG hα₀ hα₁ he

/-- For every $\alpha > 0$, there exists $\beta > 0$ such that every finite induced-$C_4$-free
simple graph $G$ with at least $\alpha \binom{|V(G)|}{2}$ edges has clique number at least
$\beta |V(G)|$. -/
theorem exists_pos_cliqueNum_ge_of_isInducedSubgraphFree_cycleGraph_four {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsInducedSubgraphFree (cycleGraph 4) →
      α * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      β * (Fintype.card V : ℝ) ≤ (G.cliqueNum : ℝ) := by
  let α' : ℝ := min α 1
  have hα'₀ : 0 < α' := lt_min hα zero_lt_one
  have hα'₁ : α' ≤ 1 := min_le_right α 1
  refine ⟨α' ^ 2 / 128, by positivity, ?_⟩
  intro V instFV G instDec hG he
  have he' : α' * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left α 1) (Nat.cast_nonneg _)).trans he
  exact IsInducedSubgraphFree.mul_card_le_cliqueNum_of_cycleGraph_four hG hα'₀ hα'₁ he'

/-- `DecidableRel`-free existential linear clique bound for dense finite induced-$C_4$-free simple
graphs using `Nat.card` on vertices and `G.edgeSet`. -/
theorem exists_pos_cliqueNum_ge_of_natCard_edgeSet_cycleGraph_four {α : ℝ} (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (cycleGraph 4) →
      α * ((Nat.card V).choose 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) →
      β * (Nat.card V : ℝ) ≤ (G.cliqueNum : ℝ) := by
  let α' : ℝ := min α 1
  have hα'₀ : 0 < α' := lt_min hα zero_lt_one
  have hα'₁ : α' ≤ 1 := min_le_right α 1
  refine ⟨α' ^ 2 / 128, by positivity, ?_⟩
  intro V instFV G hG he
  have he' : α' * ((Nat.card V).choose 2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left α 1) (Nat.cast_nonneg _)).trans he
  exact IsInducedSubgraphFree.mul_natCard_le_cliqueNum_of_cycleGraph_four hG hα'₀ hα'₁ he'

end QuantitativeCliqueBound

/-! ### 4. Chordal Bridge and Non-Vacuity Witness -/

section Witness

/-- Every chordal simple graph is induced-$C_4$-free. -/
theorem IsChordal.isInducedSubgraphFree_cycleGraph_four {V : Type*} {G : SimpleGraph V}
    (hG : G.IsChordal) : G.IsInducedSubgraphFree (cycleGraph 4) := by
  rw [isInducedSubgraphFree_iff]
  exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hG) 4 le_rfl

/-- Concrete non-degenerate, non-complete 8-vertex graph ($K_4 \sqcup K_4$ on `Fin 8`) witnessing
that all hypotheses of the dense induced-$C_4$-free linear clique bound hold simultaneously on a
non-empty, non-complete graph with edge density $3 / 7 > 1 / 3$ and clique number $4$. -/
theorem twoCliqueEight_isInducedSubgraphFree_dense_ne_top :
    let G : SimpleGraph (Fin 8) := SimpleGraph.fromRel (fun i j ↦ i.val < 4 ↔ j.val < 4)
    G ≠ ⊥ ∧ G ≠ ⊤ ∧
    G.IsInducedSubgraphFree (cycleGraph 4) ∧
    (3 / 7 : ℝ) * ((Fintype.card (Fin 8)).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) ∧
    G.cliqueNum = 4 := by
  intro G
  have hne_bot : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  have hne_top : G ≠ ⊤ := fun h ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 8)).Adj 0 4 := by decide
    rw [← h] at hadj
    exact absurd hadj (by decide)
  let iso : (⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4)) ≃g G :=
    { toEquiv := finSumFinEquiv
      map_rel_iff' := by
        rintro (a | a) (b | b) <;>
          simp [G, SimpleGraph.fromRel_adj, finSumFinEquiv, Fin.ext_iff] }
  have hc4 : G.IsInducedSubgraphFree (cycleGraph 4) :=
    (iso.isInducedSubgraphFree_iff_left (cycleGraph 4)).mp
      (IsChordal.isInducedSubgraphFree_cycleGraph_four (isChordal_top.sum isChordal_top))
  have hedges : G.edgeFinset.card = 12 := by decide
  have hcl : G.cliqueNum = 4 := by
    rw [← cliqueNum_congr iso, cliqueNum_sum, cliqueNum_top, Nat.card_fin, max_self]
  have hc2 : (8 : ℕ).choose 2 = 28 := by decide
  refine ⟨hne_bot, hne_top, hc4, ?_, hcl⟩
  rw [hedges, Fintype.card_fin, hc2]
  norm_num

end Witness

end Papers.arxiv_2405_18264
