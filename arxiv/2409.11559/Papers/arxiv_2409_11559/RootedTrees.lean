module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs

import Mathlib.Tactic.Ring

/-!
# Decorated Rooted Trees: Centrality, Ancestor Order, Path Determinants, and Multiplicities

This module formalizes central `0`-cells, connected subsets, the root-induced partial order on
$\mathcal{V} \cup \mathcal{A}$, determinant sign propagation along comparable paths, and
multiplicity monotonicity and connectedness in decorated rooted trees under standard Lean axioms,
following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.SatisfiesPlus`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsCentral`,
  `Papers.arxiv_2409_11559.DecoratedTree.centralCells`: condition $(+)$ on non-nil walks,
  central `0`-cells, and the finite set $\mathrm{Cent}(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.IsConnectedSubset`,
  `Papers.arxiv_2409_11559.DecoratedTree.isConnectedSubset_vertices`,
  `Papers.arxiv_2409_11559.DecoratedTree.isConnectedSubset_isCentral`,
  `Papers.arxiv_2409_11559.DecoratedTree.isConnectedSubset_centralCells`: path-connected subsets
  of $\mathcal{V} \cup \mathcal{A}$ and connectedness of $\mathcal{V}$ and
  $\mathrm{Cent}(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.isRoot_iff_isCentral`: characterization of roots via
  centrality and unit incident decorations.
* `Papers.arxiv_2409_11559.RootedTree.ancestorLE`,
  `Papers.arxiv_2409_11559.RootedTree.ancestorLT`,
  `Papers.arxiv_2409_11559.RootedTree.cellPartialOrder`: the root-induced partial order on
  $\mathcal{V} \cup \mathcal{A}$.
* `Papers.arxiv_2409_11559.DecoratedTree.HasNegativeDets`,
  `Papers.arxiv_2409_11559.DecoratedTree.HasPositiveDets`,
  `Papers.arxiv_2409_11559.DecoratedTree.HasNonzeroDets`: edge determinant sign conditions on
  vertex-vertex edges.
* `Papers.arxiv_2409_11559.RootedTree.pathDet_neg_of_hasNegativeDets`,
  `Papers.arxiv_2409_11559.RootedTree.pathDet_pos_of_hasPositiveDets`: preservation of negative
  and positive determinants along comparable vertex paths.
* `Papers.arxiv_2409_11559.RootedTree.linear_path_mult_det_le_zero`,
  `Papers.arxiv_2409_11559.RootedTree.linear_path_mult_det_lt_zero`: nonpositivity and strict
  negativity of the $2 \times 2$ multiplicity determinant along increasing linear paths.
* `Papers.arxiv_2409_11559.RootedTree.mult_lt_zero_of_lt`,
  `Papers.arxiv_2409_11559.RootedTree.mult_le_zero_of_lt`,
  `Papers.arxiv_2409_11559.RootedTree.mult_lt_zero_of_le_of_exists_lt_arrow`,
  `Papers.arxiv_2409_11559.RootedTree.isConnectedSubset_mult_nonneg`,
  `Papers.arxiv_2409_11559.RootedTree.isConnectedSubset_mult_pos`: propagation of nonpositive
  and negative multiplicities and connectedness of $\{v \in \mathcal{V} \mid N_v \ge 0\}$ and
  $\{v \in \mathcal{V} \mid N_v > 0\}$.

## Source correspondence

* Condition $(+)$, central elements, and $\mathrm{Cent}(\mathcal{T})$ —
  `DecoratedTree.SatisfiesPlus`, `DecoratedTree.IsCentral`, `DecoratedTree.centralCells`
* Connected subsets of $\mathcal{V} \cup \mathcal{A}$, connectedness of $\mathcal{V}$, and
  connectedness of $\mathrm{Cent}(\mathcal{T})$ — `DecoratedTree.IsConnectedSubset`,
  `DecoratedTree.isConnectedSubset_vertices`, `DecoratedTree.isConnectedSubset_isCentral`,
  `DecoratedTree.isConnectedSubset_centralCells`
* Centrality characterization of roots — `DecoratedTree.isRoot_iff_isCentral`
* Partial order on $\mathcal{V} \cup \mathcal{A}$ in a decorated rooted tree —
  `RootedTree.ancestorLE`, `RootedTree.ancestorLT`, `RootedTree.cellPartialOrder`
* Negative, positive, and nonzero edge determinants — `DecoratedTree.HasNegativeDets`,
  `DecoratedTree.HasPositiveDets`, `DecoratedTree.HasNonzeroDets`
* Sign of $\det(\gamma_{v, w})$ for comparable vertices —
  `RootedTree.pathDet_neg_of_hasNegativeDets`, `RootedTree.pathDet_pos_of_hasPositiveDets`
* Multiplicity determinants along linear paths —
  `RootedTree.linear_path_mult_det_le_zero`, `RootedTree.linear_path_mult_det_lt_zero`
* Multiplicity propagation and connectedness of nonnegative/positive multiplicity loci —
  `RootedTree.mult_lt_zero_of_lt`, `RootedTree.mult_le_zero_of_lt`,
  `RootedTree.mult_lt_zero_of_le_of_exists_lt_arrow`,
  `RootedTree.isConnectedSubset_mult_nonneg`, `RootedTree.isConnectedSubset_mult_pos`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

/-! ### Walk and integer product helpers -/

section Helpers

private theorem eq_of_length_eq_zero {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (h : p.length = 0) : x = y := by
  have hnil : p.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp h
  cases hnil
  rfl

private theorem one_le_prod_int {ι : Type*} (s : Finset ι) (g : ι → ℤ)
    (hg : ∀ i ∈ s, 1 ≤ g i) : 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem eq_firstEdge_of_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X}
    (he : e ∈ p.edges) (hx : x ∈ e) : e = s(x, p.snd) := by
  cases p with
  | nil => exact (hnil .nil).elim
  | cons hadj q =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · simp
    · exfalso
      have hx_not : x ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp).2
      rw [← Sym2.other_spec hx] at hq
      exact hx_not (q.fst_mem_support_of_mem_edges hq)

private theorem fst_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(x, p.snd) ∈ p.edges :=
  p.edge_firstDart hnil ▸ List.mem_map_of_mem (p.firstDart_mem_darts hnil)

private theorem last_edge_mem_edges {X : Type*} {G : SimpleGraph X} {x y : X}
    (p : G.Walk x y) (hnil : ¬p.Nil) : s(p.penultimate, y) ∈ p.edges :=
  p.edge_lastDart hnil ▸ List.mem_map_of_mem (p.lastDart_mem_darts hnil)

private theorem mem_edges_iff_eq_lastEdge_of_isPath {X : Type*} {G : SimpleGraph X} {x y : X}
    {p : G.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) {e : Sym2 X} (hy : y ∈ e) :
    e ∈ p.edges ↔ e = s(p.penultimate, y) := by
  constructor
  · intro he
    have hrev : e ∈ p.reverse.edges := by simpa using he
    have heq := eq_firstEdge_of_mem_edges hp.reverse (by simp [hnil]) hrev hy
    rw [p.snd_reverse, Sym2.eq_swap] at heq
    exact heq
  · rintro rfl
    exact last_edge_mem_edges p hnil

private theorem penultimate_append_of_not_nil {X : Type*} {G : SimpleGraph X} {x y z : X}
    (p₁ : G.Walk x y) {p₂ : G.Walk y z} (hnil₂ : ¬p₂.Nil) :
    (p₁.append p₂).penultimate = p₂.penultimate := by
  induction p₁ with
  | nil => simp
  | cons h₁ q ih =>
    cases q with
    | nil =>
      cases p₂ with
      | nil => exact (hnil₂ .nil).elim
      | cons h₂ r =>
        simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
          SimpleGraph.Walk.penultimate_cons_cons]
    | cons h₃ s =>
      rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.penultimate_cons_cons, ← SimpleGraph.Walk.cons_append]
      exact ih hnil₂

end Helpers

/-! ### Central `0`-cells, connected subsets, and root characterization -/

namespace DecoratedTree

section CentralAndConnected

variable {V A : Type u} [Fintype V] [Fintype A]

/-- On a tree, every `0`-cell on $\gamma_{x_1, x_n}$ lies on either $\gamma_{x_1, z}$ or
$\gamma_{x_n, z}$. -/
theorem mem_support_uniquePath_left_or_right (T : DecoratedTree V A) {x₁ xₙ w : V ⊕ A}
    (hw : w ∈ (T.uniquePath x₁ xₙ).support) (z : V ⊕ A) :
    w ∈ (T.uniquePath x₁ z).support ∨ w ∈ (T.uniquePath xₙ z).support := by
  classical
  let r : T.graph.Walk x₁ xₙ := (T.uniquePath x₁ z).append (T.uniquePath z xₙ)
  have hr_eq : T.uniquePath x₁ xₙ = r.toPath.1 := T.uniquePath_eq_of_isPath r.toPath.2
  rw [hr_eq] at hw
  have hsub : w ∈ r.support := SimpleGraph.Walk.support_toPath_subset_support r hw
  rw [SimpleGraph.Walk.mem_support_append_iff] at hsub
  rcases hsub with h1 | h2
  · exact Or.inl h1
  · right
    rw [← T.uniquePath_reverse z xₙ, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact h2

/-- Appending two paths in a decorated tree remains a path whenever the first edge of the second
path does not belong to the first path. -/
theorem append_isPath_of_firstEdge_notMem (T : DecoratedTree V A) {x y z : V ⊕ A}
    {p₁ : T.graph.Walk x y} {p₂ : T.graph.Walk y z} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hnil₂ : ¬p₂.Nil) (hnot : s(y, p₂.snd) ∉ p₁.edges) :
    (p₁.append p₂).IsPath := by
  rw [T.isAcyclic.isPath_iff_isChain p₁] at hp₁
  rw [T.isAcyclic.isPath_iff_isChain p₂] at hp₂
  rw [T.isAcyclic.isPath_iff_isChain (p₁.append p₂), SimpleGraph.Walk.edges_append]
  refine List.isChain_append.mpr ⟨hp₁, hp₂, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  have hmem₁ : e₁ ∈ p₁.edges := List.mem_of_mem_getLast? he₁
  cases p₂ with
  | nil => exact hnil₂ .nil
  | cons hadj q =>
    rw [SimpleGraph.Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he₂
    subst he₂
    rw [SimpleGraph.Walk.snd_cons] at hnot
    exact hnot (heq ▸ hmem₁)

/-- Factorization $Q^*(h_1 :: \gamma') = Q(h_1 :: \gamma', x_1)\, Q^*(\gamma')$ for a path
starting with edge $h_1 : x_0 \sim x_1$ followed by a non-nil path $\gamma'$. -/
theorem pathQStar_cons_of_isPath (T : DecoratedTree V A) {x₀ x₁ xₙ : V ⊕ A}
    (h₁ : T.graph.Adj x₀ x₁) {γ' : T.graph.Walk x₁ xₙ}
    (hp : (SimpleGraph.Walk.cons h₁ γ').IsPath) (hnil' : ¬γ'.Nil) :
    T.pathQStar (.cons h₁ γ') = T.pathBigQ (.cons h₁ γ') x₁ * T.pathQStar γ' := by
  classical
  let γ : T.graph.Walk x₀ xₙ := .cons h₁ γ'
  obtain ⟨hp', hx₀_not⟩ := (SimpleGraph.Walk.cons_isPath_iff h₁ γ').mp hp
  have hlen_pos : 0 < γ'.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil'
  have hIoo : Finset.Ioo 0 γ.length = insert 1 ((Finset.Ioo 0 γ'.length).image (· + 1)) := by
    ext k
    simp only [γ, SimpleGraph.Walk.length_cons, Finset.mem_Ioo, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨hk0, hkl⟩
      rcases eq_or_ne k 1 with rfl | hne1
      · exact Or.inl rfl
      · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨j, ⟨hj0, hjl⟩, rfl⟩) <;> omega
  rw [T.pathQStar_def, hIoo, Finset.prod_insert (by simp),
    Finset.prod_image (fun a _ b _ h ↦ Nat.succ_injective h), T.pathQStar_def]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioo] at hj
    have hget : γ.getVert (j + 1) = γ'.getVert j := γ'.getVert_cons_succ h₁
    rw [hget, T.pathBigQ_def, T.pathBigQ_def]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext ε
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, SimpleGraph.Walk.edges_cons,
      List.mem_cons]
    have hne_e₁ : ε.1 ≠ s(x₀, x₁) := fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ ε.2.2) with h_x₀ | h_x₁
      · exact hx₀_not (h_x₀ ▸ γ'.getVert_mem_support j)
      · have h0 : γ'.getVert j = γ'.getVert 0 := h_x₁.trans γ'.getVert_zero.symm
        have hinj := @List.Nodup.getElem_inj_iff _ _ hp'.support_nodup j
          (by rw [SimpleGraph.Walk.length_support]; omega) 0 (by simp)
        rw [γ'.support_getElem_eq_getVert, γ'.support_getElem_eq_getVert] at hinj
        exact hj.1.ne' (hinj.mp h0)
    exact ⟨fun h hm ↦ h (Or.inr hm), fun h hm ↦ hm.elim hne_e₁ h⟩

/-- Condition $(+)$ on a non-nil walk `p` ending at `y`: every edge $e \neq \{w_{n-1}, y\}$
incident to `y` satisfies $q(e, y) \ge 1$, and at most one such edge satisfies $q(e, y) > 1$. -/
def SatisfiesPlus (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (_hnil : ¬p.Nil) : Prop :=
  (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hy : y ∈ e),
    e ≠ s(p.penultimate, y) → 1 ≤ T.incDec he hy) ∧
  ∀ (e₁ e₂ : Sym2 (V ⊕ A)) (he₁ : e₁ ∈ T.graph.edgeSet) (he₂ : e₂ ∈ T.graph.edgeSet)
    (hy₁ : y ∈ e₁) (hy₂ : y ∈ e₂),
    e₁ ≠ s(p.penultimate, y) → e₂ ≠ s(p.penultimate, y) →
    1 < T.incDec he₁ hy₁ → 1 < T.incDec he₂ hy₂ → e₁ = e₂

theorem satisfiesPlus_iff (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.SatisfiesPlus p hnil ↔
      (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hy : y ∈ e),
        e ≠ s(p.penultimate, y) → 1 ≤ T.incDec he hy) ∧
      ∀ (e₁ e₂ : Sym2 (V ⊕ A)) (he₁ : e₁ ∈ T.graph.edgeSet) (he₂ : e₂ ∈ T.graph.edgeSet)
        (hy₁ : y ∈ e₁) (hy₂ : y ∈ e₂),
        e₁ ≠ s(p.penultimate, y) → e₂ ≠ s(p.penultimate, y) →
        1 < T.incDec he₁ hy₁ → 1 < T.incDec he₂ hy₂ → e₁ = e₂ :=
  Iff.rfl

/-- Neighbor-indexed characterization of `SatisfiesPlus`. -/
theorem satisfiesPlus_iff_adj (T : DecoratedTree V A) {x y : V ⊕ A}
    (p : T.graph.Walk x y) (hnil : ¬p.Nil) :
    T.SatisfiesPlus p hnil ↔
      (∀ (z : V ⊕ A) (hz : T.graph.Adj y z), z ≠ p.penultimate → 1 ≤ T.adjDec hz) ∧
      ∀ (z₁ z₂ : V ⊕ A) (hz₁ : T.graph.Adj y z₁) (hz₂ : T.graph.Adj y z₂),
        z₁ ≠ p.penultimate → z₂ ≠ p.penultimate →
        1 < T.adjDec hz₁ → 1 < T.adjDec hz₂ → z₁ = z₂ := by
  rw [satisfiesPlus_iff]
  have hne_edge : ∀ {z : V ⊕ A} (hz : T.graph.Adj y z),
      s(y, z) ≠ s(p.penultimate, y) ↔ z ≠ p.penultimate := fun {z} hz ↦ by
    refine ⟨fun hne hzp ↦ hne (hzp ▸ Sym2.eq_swap), fun hne heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨hy_pen, _⟩ | ⟨_, hz_pen⟩
    · exact (p.adj_penultimate hnil).ne hy_pen.symm
    · exact hne hz_pen
  constructor
  · rintro ⟨hge, huniq⟩
    refine ⟨fun z hz hne ↦ ?_, fun z₁ z₂ hz₁ hz₂ hne₁ hne₂ hlt₁ hlt₂ ↦ ?_⟩
    · rw [← T.incDec_mk hz]
      exact hge s(y, z) (T.graph.mem_edgeSet.mpr hz) (Sym2.mem_mk_left y z)
        ((hne_edge hz).mpr hne)
    · have hlt₁' : 1 < T.incDec (T.graph.mem_edgeSet.mpr hz₁) (Sym2.mem_mk_left y z₁) := by
        rw [T.incDec_mk]; exact hlt₁
      have hlt₂' : 1 < T.incDec (T.graph.mem_edgeSet.mpr hz₂) (Sym2.mem_mk_left y z₂) := by
        rw [T.incDec_mk]; exact hlt₂
      have heq := huniq s(y, z₁) s(y, z₂) (T.graph.mem_edgeSet.mpr hz₁)
        (T.graph.mem_edgeSet.mpr hz₂) (Sym2.mem_mk_left y z₁) (Sym2.mem_mk_left y z₂)
        ((hne_edge hz₁).mpr hne₁) ((hne_edge hz₂).mpr hne₂) hlt₁' hlt₂'
      rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨hyz₂, _⟩
      · exact h12
      · exact (hz₂.ne hyz₂).elim
  · rintro ⟨hge, huniq⟩
    refine ⟨fun e he hy hne ↦ ?_, fun e₁ e₂ he₁ he₂ hy₁ hy₂ hne₁ hne₂ hlt₁ hlt₂ ↦ ?_⟩
    · have hz : T.graph.Adj y (Sym2.Mem.other hy) :=
        T.graph.mem_edgeSet.mp ((Sym2.other_spec hy).symm ▸ he)
      have hz_ne : Sym2.Mem.other hy ≠ p.penultimate :=
        (hne_edge hz).mp ((Sym2.other_spec hy).symm ▸ hne)
      rw [T.incDec_eq_adjDec_other he hy]
      exact hge _ hz hz_ne
    · have hz₁ : T.graph.Adj y (Sym2.Mem.other hy₁) :=
        T.graph.mem_edgeSet.mp ((Sym2.other_spec hy₁).symm ▸ he₁)
      have hz₂ : T.graph.Adj y (Sym2.Mem.other hy₂) :=
        T.graph.mem_edgeSet.mp ((Sym2.other_spec hy₂).symm ▸ he₂)
      have h1 : Sym2.Mem.other hy₁ ≠ p.penultimate :=
        (hne_edge hz₁).mp ((Sym2.other_spec hy₁).symm ▸ hne₁)
      have h2 : Sym2.Mem.other hy₂ ≠ p.penultimate :=
        (hne_edge hz₂).mp ((Sym2.other_spec hy₂).symm ▸ hne₂)
      rw [T.incDec_eq_adjDec_other he₁ hy₁] at hlt₁
      rw [T.incDec_eq_adjDec_other he₂ hy₂] at hlt₂
      have hz_eq := huniq _ _ hz₁ hz₂ h1 h2 hlt₁ hlt₂
      rw [← Sym2.other_spec hy₁, ← Sym2.other_spec hy₂, hz_eq]

/-- For a non-nil path `p`, condition $(+)$ can equivalently be phrased over incident edges not
belonging to `p.edges`. -/
theorem satisfiesPlus_iff_notMem_edges (T : DecoratedTree V A) {x y : V ⊕ A}
    {p : T.graph.Walk x y} (hp : p.IsPath) (hnil : ¬p.Nil) :
    T.SatisfiesPlus p hnil ↔
      (∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hy : y ∈ e),
        e ∉ p.edges → 1 ≤ T.incDec he hy) ∧
      ∀ (e₁ e₂ : Sym2 (V ⊕ A)) (he₁ : e₁ ∈ T.graph.edgeSet) (he₂ : e₂ ∈ T.graph.edgeSet)
        (hy₁ : y ∈ e₁) (hy₂ : y ∈ e₂),
        e₁ ∉ p.edges → e₂ ∉ p.edges →
        1 < T.incDec he₁ hy₁ → 1 < T.incDec he₂ hy₂ → e₁ = e₂ := by
  rw [satisfiesPlus_iff]
  refine and_congr
    (forall₃_congr fun e _ hy ↦ imp_congr_left (not_congr
      (mem_edges_iff_eq_lastEdge_of_isPath hp hnil hy).symm))
    (forall₂_congr fun e₁ e₂ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun hy₁ hy₂ ↦
      imp_congr (not_congr (mem_edges_iff_eq_lastEdge_of_isPath hp hnil hy₁).symm)
        (imp_congr_left (not_congr (mem_edges_iff_eq_lastEdge_of_isPath hp hnil hy₂).symm)))

/-- Two non-nil walks ending at `y` with the same penultimate `0`-cell have the same
`SatisfiesPlus` status. -/
theorem satisfiesPlus_congr_penultimate (T : DecoratedTree V A) {x₁ x₂ y : V ⊕ A}
    {p₁ : T.graph.Walk x₁ y} {p₂ : T.graph.Walk x₂ y} (hnil₁ : ¬p₁.Nil) (hnil₂ : ¬p₂.Nil)
    (hpen : p₁.penultimate = p₂.penultimate) :
    T.SatisfiesPlus p₁ hnil₁ ↔ T.SatisfiesPlus p₂ hnil₂ := by
  rw [satisfiesPlus_iff, satisfiesPlus_iff, hpen]

/-- Every non-nil walk ending at an arrow satisfies $(+)$. -/
theorem satisfiesPlus_inr (T : DecoratedTree V A) {x : V ⊕ A} {α : A}
    (p : T.graph.Walk x (.inr α)) (hnil : ¬p.Nil) :
    T.SatisfiesPlus p hnil := by
  rw [satisfiesPlus_iff]
  refine ⟨fun e he hα _ ↦ by simp, fun e₁ e₂ he₁ _ hα₁ _ _ _ hlt₁ _ ↦ ?_⟩
  rw [T.incDec_inr α he₁ hα₁] at hlt₁
  exact (lt_irrefl (1 : ℤ) hlt₁).elim

/-- A `0`-cell $x \in \mathcal{V} \cup \mathcal{A}$ is *central* if for every
$v \in \mathcal{V} \setminus \{x\}$, the path $\gamma_{x, v}$ satisfies $(+)$. -/
def IsCentral (T : DecoratedTree V A) (x : V ⊕ A) : Prop :=
  ∀ (v : V) (hne : x ≠ .inl v),
    T.SatisfiesPlus (T.uniquePath x (.inl v)) (SimpleGraph.Walk.not_nil_of_ne hne)

theorem isCentral_iff (T : DecoratedTree V A) (x : V ⊕ A) :
    T.IsCentral x ↔
      ∀ (v : V) (hne : x ≠ .inl v),
        T.SatisfiesPlus (T.uniquePath x (.inl v)) (SimpleGraph.Walk.not_nil_of_ne hne) :=
  Iff.rfl

/-- The finite set $\mathrm{Cent}(\mathcal{T}) = \{x \in \mathcal{V} \cup \mathcal{A} \mid
x \text{ is central}\}$ of central `0`-cells of `T`. -/
noncomputable def centralCells (T : DecoratedTree V A) : Finset (V ⊕ A) :=
  (Set.toFinite {x : V ⊕ A | T.IsCentral x}).toFinset

@[simp, grind =]
theorem mem_centralCells {T : DecoratedTree V A} {x : V ⊕ A} :
    x ∈ T.centralCells ↔ T.IsCentral x := by
  simp [centralCells]

@[simp]
theorem coe_centralCells (T : DecoratedTree V A) :
    (T.centralCells : Set (V ⊕ A)) = {x : V ⊕ A | T.IsCentral x} := by
  ext x
  simp

/-- A subset $S \subseteq \mathcal{V} \cup \mathcal{A}$ is *connected* if every path
$(x_0, \dots, x_n)$ in `T` with $x_0, x_n \in S$ satisfies $x_i \in S$ for all $0 < i < n$. -/
def IsConnectedSubset (T : DecoratedTree V A) (S : Set (V ⊕ A)) : Prop :=
  ∀ ⦃x₀ xₙ : V ⊕ A⦄ (p : T.graph.Walk x₀ xₙ), p.IsPath → x₀ ∈ S → xₙ ∈ S →
    ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∈ S

theorem isConnectedSubset_iff (T : DecoratedTree V A) (S : Set (V ⊕ A)) :
    T.IsConnectedSubset S ↔
      ∀ ⦃x₀ xₙ : V ⊕ A⦄ (p : T.graph.Walk x₀ xₙ), p.IsPath → x₀ ∈ S → xₙ ∈ S →
        ∀ i : ℕ, 0 < i → i < p.length → p.getVert i ∈ S :=
  Iff.rfl

/-- Characterization of `IsConnectedSubset` via the support of `uniquePath`. -/
theorem isConnectedSubset_iff_uniquePath (T : DecoratedTree V A) (S : Set (V ⊕ A)) :
    T.IsConnectedSubset S ↔
      ∀ ⦃x₀ xₙ : V ⊕ A⦄, x₀ ∈ S → xₙ ∈ S → ∀ y ∈ (T.uniquePath x₀ xₙ).support, y ∈ S := by
  rw [isConnectedSubset_iff]
  constructor
  · intro h x₀ xₙ hx₀ hxₙ y hy
    let p := T.uniquePath x₀ xₙ
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hy
    rw [p.support_getElem_eq_getVert] at hi_eq
    rw [p.length_support] at hi_len
    subst hi_eq
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa [p] using hx₀
    · rcases eq_or_ne i p.length with rfl | hil
      · simpa [p] using hxₙ
      · exact h p (T.uniquePath_isPath x₀ xₙ) hx₀ hxₙ i (Nat.pos_of_ne_zero hi0) (by omega)
  · intro h x₀ xₙ p hp hx₀ hxₙ i _ _
    have heq : T.uniquePath x₀ xₙ = p := T.uniquePath_eq_of_isPath hp
    exact h hx₀ hxₙ (p.getVert i) (heq ▸ p.getVert_mem_support i)

/-- The set $\mathcal{V}$ of vertices is connected in every decorated tree. -/
theorem isConnectedSubset_vertices (T : DecoratedTree V A) :
    T.IsConnectedSubset (Set.range Sum.inl) := by
  intro x₀ xₙ p hp _ _ i hi₀ hi
  obtain ⟨v, hv⟩ := T.exists_inl_getVert_of_isPath hp hi₀ hi
  exact ⟨v, hv.symm⟩

/-- For any decorated tree $\mathcal{T}$, the set of central `0`-cells is connected. -/
theorem isConnectedSubset_isCentral (T : DecoratedTree V A) :
    T.IsConnectedSubset {x : V ⊕ A | T.IsCentral x} := by
  intro x₁ xₙ p hp hx₁ hxₙ i hi₀ hi
  let w := p.getVert i
  have hp_eq : T.uniquePath x₁ xₙ = p := T.uniquePath_eq_of_isPath hp
  have hw_supp : w ∈ (T.uniquePath x₁ xₙ).support := hp_eq ▸ p.getVert_mem_support i
  have hw_ne_x₁ : w ≠ x₁ := by
    intro heq
    have h0 : p.getVert i = p.getVert 0 := heq.trans p.getVert_zero.symm
    have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup i
      (by rw [p.length_support]; omega) 0 (by simp)
    rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
    exact hi₀.ne' (hinj.mp h0)
  have hw_ne_xₙ : w ≠ xₙ := by
    intro heq
    have hn : p.getVert i = p.getVert p.length := heq.trans p.getVert_length.symm
    have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup i
      (by rw [p.length_support]; omega) p.length (by rw [p.length_support]; omega)
    rw [p.support_getElem_eq_getVert, p.support_getElem_eq_getVert] at hinj
    exact hi.ne (hinj.mp hn)
  rw [Set.mem_ofPred_eq, isCentral_iff]
  intro y hwy
  have hnil_w : ¬(T.uniquePath w (.inl y)).Nil := SimpleGraph.Walk.not_nil_of_ne hwy
  have hstep : ∀ {u : V ⊕ A}, T.IsCentral u → w ≠ u →
      w ∈ (T.uniquePath u (.inl y)).support →
      T.SatisfiesPlus (T.uniquePath w (.inl y)) hnil_w := by
    intro u hu hwu hw_uy
    have huy : u ≠ .inl y := by
      rintro rfl
      rw [T.uniquePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_uy
      exact hwu hw_uy
    have hnil_u : ¬(T.uniquePath u (.inl y)).Nil := SimpleGraph.Walk.not_nil_of_ne huy
    have happ := T.uniquePath_append_of_mem_support hw_uy
    have hpen : (T.uniquePath w (.inl y)).penultimate =
        (T.uniquePath u (.inl y)).penultimate := by
      rw [← happ]
      exact (penultimate_append_of_not_nil (T.uniquePath u w) hnil_w).symm
    exact (T.satisfiesPlus_congr_penultimate hnil_w hnil_u hpen).mpr (hu y huy)
  rcases T.mem_support_uniquePath_left_or_right hw_supp (.inl y) with hw₁ | hw₂
  · exact hstep hx₁ hw_ne_x₁ hw₁
  · exact hstep hxₙ hw_ne_xₙ hw₂

/-- Connectedness of $\mathrm{Cent}(\mathcal{T})$ viewed as a coercion of `centralCells`. -/
theorem isConnectedSubset_centralCells (T : DecoratedTree V A) :
    T.IsConnectedSubset (T.centralCells : Set (V ⊕ A)) := by
  rw [T.coe_centralCells]
  exact T.isConnectedSubset_isCentral

/-- A vertex $v_0 \in \mathcal{V}$ is a root of `T` if and only if $v_0$ is central and
$q(e, v_0) = 1$ for every edge $e$ incident to $v_0$. -/
theorem isRoot_iff_isCentral (T : DecoratedTree V A) (v₀ : V) :
    T.IsRoot v₀ ↔
      T.IsCentral (.inl v₀) ∧
        ∀ (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet) (hv₀ : Sum.inl v₀ ∈ e),
          T.incDec he hv₀ = 1 := by
  rw [T.isRoot_iff, T.isPseudoRoot_iff, T.isCentral_iff]
  constructor
  · rintro ⟨⟨hroot_one, huniq⟩, hge⟩
    refine ⟨fun v hne ↦ ?_, hroot_one⟩
    have hv : v ≠ v₀ := fun heq ↦ hne (heq ▸ rfl)
    rw [T.satisfiesPlus_iff_notMem_edges (T.uniquePath_isPath (.inl v₀) (.inl v))
      (SimpleGraph.Walk.not_nil_of_ne hne)]
    refine ⟨hge v hv, fun e₁ e₂ he₁ he₂ hv₁ hv₂ hm₁ hm₂ hlt₁ hlt₂ ↦ ?_⟩
    exact huniq v hv e₁ e₂ he₁ he₂ hv₁ hv₂ hm₁ hm₂ (ne_of_gt hlt₁) (ne_of_gt hlt₂)
  · rintro ⟨hcent, hroot_one⟩
    refine ⟨⟨hroot_one, fun v hv e₁ e₂ he₁ he₂ hv₁ hv₂ hm₁ hm₂ hne₁ hne₂ ↦ ?_⟩,
      fun v hv e he hv_mem hm ↦ ?_⟩
    · have hne : (Sum.inl v₀ : V ⊕ A) ≠ .inl v := Sum.inl_injective.ne hv.symm
      obtain ⟨hge, huniq⟩ := (T.satisfiesPlus_iff_notMem_edges
        (T.uniquePath_isPath (.inl v₀) (.inl v))
        (SimpleGraph.Walk.not_nil_of_ne hne)).mp (hcent v hne)
      have hge₁ := hge e₁ he₁ hv₁ hm₁
      have hge₂ := hge e₂ he₂ hv₂ hm₂
      exact huniq e₁ e₂ he₁ he₂ hv₁ hv₂ hm₁ hm₂
        (lt_of_le_of_ne hge₁ hne₁.symm) (lt_of_le_of_ne hge₂ hne₂.symm)
    · have hne : (Sum.inl v₀ : V ⊕ A) ≠ .inl v := Sum.inl_injective.ne hv.symm
      exact ((T.satisfiesPlus_iff_notMem_edges (T.uniquePath_isPath (.inl v₀) (.inl v))
        (SimpleGraph.Walk.not_nil_of_ne hne)).mp (hcent v hne)).1 e he hv_mem hm

end CentralAndConnected

/-! ### Edge determinant sign conditions -/

section DeterminantSigns

variable {V A : Type u} [Fintype V] [Fintype A]

/-- A decorated tree has *negative determinants* if $\det(e) < 0$ for every edge $e = \{x, y\}$
with $x, y \in \mathcal{V}$. -/
def HasNegativeDets (T : DecoratedTree V A) : Prop :=
  ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), T.adjDet h < 0

/-- A decorated tree has *positive determinants* if $\det(e) > 0$ for every edge $e = \{x, y\}$
with $x, y \in \mathcal{V}$. -/
def HasPositiveDets (T : DecoratedTree V A) : Prop :=
  ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), 0 < T.adjDet h

/-- A decorated tree has *nonzero determinants* if $\det(e) \neq 0$ for every edge $e = \{x, y\}$
with $x, y \in \mathcal{V}$. -/
def HasNonzeroDets (T : DecoratedTree V A) : Prop :=
  ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), T.adjDet h ≠ 0

theorem hasNegativeDets_iff (T : DecoratedTree V A) :
    T.HasNegativeDets ↔ ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), T.adjDet h < 0 :=
  Iff.rfl

theorem hasPositiveDets_iff (T : DecoratedTree V A) :
    T.HasPositiveDets ↔ ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), 0 < T.adjDet h :=
  Iff.rfl

theorem hasNonzeroDets_iff (T : DecoratedTree V A) :
    T.HasNonzeroDets ↔ ∀ (x y : V) (h : T.graph.Adj (.inl x) (.inl y)), T.adjDet h ≠ 0 :=
  Iff.rfl

theorem hasNegativeDets_iff_edgeDet (T : DecoratedTree V A) :
    T.HasNegativeDets ↔
      ∀ (x y : V) (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet),
        e = s(.inl x, .inl y) → T.edgeDet he < 0 := by
  rw [hasNegativeDets_iff]
  constructor
  · rintro h x y e he rfl
    rw [T.edgeDet_mk (T.graph.mem_edgeSet.mp he)]
    exact h x y (T.graph.mem_edgeSet.mp he)
  · intro h x y hadj
    rw [← T.edgeDet_mk hadj]
    exact h x y s(.inl x, .inl y) (T.graph.mem_edgeSet.mpr hadj) rfl

theorem hasPositiveDets_iff_edgeDet (T : DecoratedTree V A) :
    T.HasPositiveDets ↔
      ∀ (x y : V) (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet),
        e = s(.inl x, .inl y) → 0 < T.edgeDet he := by
  rw [hasPositiveDets_iff]
  constructor
  · rintro h x y e he rfl
    rw [T.edgeDet_mk (T.graph.mem_edgeSet.mp he)]
    exact h x y (T.graph.mem_edgeSet.mp he)
  · intro h x y hadj
    rw [← T.edgeDet_mk hadj]
    exact h x y s(.inl x, .inl y) (T.graph.mem_edgeSet.mpr hadj) rfl

theorem hasNonzeroDets_iff_edgeDet (T : DecoratedTree V A) :
    T.HasNonzeroDets ↔
      ∀ (x y : V) (e : Sym2 (V ⊕ A)) (he : e ∈ T.graph.edgeSet),
        e = s(.inl x, .inl y) → T.edgeDet he ≠ 0 := by
  rw [hasNonzeroDets_iff]
  constructor
  · rintro h x y e he rfl
    rw [T.edgeDet_mk (T.graph.mem_edgeSet.mp he)]
    exact h x y (T.graph.mem_edgeSet.mp he)
  · intro h x y hadj
    rw [← T.edgeDet_mk hadj]
    exact h x y s(.inl x, .inl y) (T.graph.mem_edgeSet.mpr hadj) rfl

theorem HasNegativeDets.hasNonzeroDets {T : DecoratedTree V A} (h : T.HasNegativeDets) :
    T.HasNonzeroDets :=
  fun x y hadj ↦ ne_of_lt (h x y hadj)

theorem HasPositiveDets.hasNonzeroDets {T : DecoratedTree V A} (h : T.HasPositiveDets) :
    T.HasNonzeroDets :=
  fun x y hadj ↦ ne_of_gt (h x y hadj)

end DeterminantSigns

end DecoratedTree

/-! ### Ancestor partial order, path determinants, and multiplicity consequences -/

namespace RootedTree

section AncestorOrder

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The root of a decorated rooted tree is central. -/
theorem isCentral_root (R : RootedTree V A) : R.tree.IsCentral (.inl R.root) :=
  ((R.tree.isRoot_iff_isCentral R.root).mp R.is_root).1

/-- Every edge incident to the root has decoration `1` near the root. -/
@[simp, grind =]
theorem incDec_root (R : RootedTree V A) {e : Sym2 (V ⊕ A)}
    (he : e ∈ R.tree.graph.edgeSet) (hroot : Sum.inl R.root ∈ e) :
    R.tree.incDec he hroot = 1 :=
  R.is_root.1.1 e he hroot

@[simp, grind =]
theorem adjDec_root (R : RootedTree V A) {y : V ⊕ A}
    (h : R.tree.graph.Adj (.inl R.root) y) :
    R.tree.adjDec h = 1 :=
  R.incDec_root (R.tree.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left _ y)

/-- Ancestor-or-equal relation $x \le y$ on $\mathcal{V} \cup \mathcal{A}$ in a decorated rooted
tree `R`, holding when `x` belongs to $\gamma_{v_0, y}$. -/
def ancestorLE (R : RootedTree V A) (x y : V ⊕ A) : Prop :=
  x ∈ (R.tree.uniquePath (.inl R.root) y).support

/-- Strict ancestor relation $x < y$ on $\mathcal{V} \cup \mathcal{A}$ in a decorated rooted
tree `R`, holding when $x \neq y$ and `x` belongs to $\gamma_{v_0, y}$. -/
def ancestorLT (R : RootedTree V A) (x y : V ⊕ A) : Prop :=
  x ≠ y ∧ x ∈ (R.tree.uniquePath (.inl R.root) y).support

theorem ancestorLE_iff (R : RootedTree V A) (x y : V ⊕ A) :
    R.ancestorLE x y ↔ x ∈ (R.tree.uniquePath (.inl R.root) y).support :=
  Iff.rfl

theorem ancestorLT_iff (R : RootedTree V A) (x y : V ⊕ A) :
    R.ancestorLT x y ↔ x ≠ y ∧ x ∈ (R.tree.uniquePath (.inl R.root) y).support :=
  Iff.rfl

theorem ancestorLT.ne {R : RootedTree V A} {x y : V ⊕ A} (h : R.ancestorLT x y) : x ≠ y :=
  h.1

theorem ancestorLT.ancestorLE {R : RootedTree V A} {x y : V ⊕ A} (h : R.ancestorLT x y) :
    R.ancestorLE x y :=
  h.2

theorem ancestorLT_iff_of_ne (R : RootedTree V A) {x y : V ⊕ A} (hxy : x ≠ y) :
    R.ancestorLT x y ↔ x ∈ (R.tree.uniquePath (.inl R.root) y).support := by
  simp [ancestorLT_iff, hxy]

theorem ancestorLT_iff_le_and_ne (R : RootedTree V A) (x y : V ⊕ A) :
    R.ancestorLT x y ↔ R.ancestorLE x y ∧ x ≠ y :=
  and_comm

theorem ancestorLE_refl (R : RootedTree V A) (x : V ⊕ A) : R.ancestorLE x x :=
  (R.tree.uniquePath (.inl R.root) x).end_mem_support

theorem ancestorLE_trans (R : RootedTree V A) {x y z : V ⊕ A}
    (hxy : R.ancestorLE x y) (hyz : R.ancestorLE y z) :
    R.ancestorLE x z := by
  rw [ancestorLE_iff] at hxy hyz ⊢
  rw [← R.tree.uniquePath_append_of_mem_support hyz, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl hxy

theorem ancestorLE_antisymm (R : RootedTree V A) {x y : V ⊕ A}
    (hxy : R.ancestorLE x y) (hyx : R.ancestorLE y x) :
    x = y := by
  have h₁ := congrArg SimpleGraph.Walk.length (R.tree.uniquePath_append_of_mem_support hxy)
  have h₂ := congrArg SimpleGraph.Walk.length (R.tree.uniquePath_append_of_mem_support hyx)
  rw [SimpleGraph.Walk.length_append] at h₁ h₂
  exact eq_of_length_eq_zero (p := R.tree.uniquePath x y) (by omega)

theorem ancestorLT_iff_le_not_ge (R : RootedTree V A) (x y : V ⊕ A) :
    R.ancestorLT x y ↔ R.ancestorLE x y ∧ ¬R.ancestorLE y x := by
  rw [ancestorLT_iff_le_and_ne]
  exact and_congr_right fun hxy ↦ ⟨fun hne hyx ↦ hne (R.ancestorLE_antisymm hxy hyx),
    fun hnot heq ↦ hnot (heq ▸ R.ancestorLE_refl x)⟩

theorem ancestorLT_irrefl (R : RootedTree V A) (x : V ⊕ A) : ¬R.ancestorLT x x :=
  fun h ↦ h.ne rfl

theorem ancestorLT_of_le_of_lt (R : RootedTree V A) {x y z : V ⊕ A}
    (hxy : R.ancestorLE x y) (hyz : R.ancestorLT y z) :
    R.ancestorLT x z := by
  rw [ancestorLT_iff_le_not_ge] at hyz ⊢
  exact ⟨R.ancestorLE_trans hxy hyz.1, fun hzx ↦ hyz.2 (R.ancestorLE_trans hzx hxy)⟩

theorem ancestorLT_of_lt_of_le (R : RootedTree V A) {x y z : V ⊕ A}
    (hxy : R.ancestorLT x y) (hyz : R.ancestorLE y z) :
    R.ancestorLT x z := by
  rw [ancestorLT_iff_le_not_ge] at hxy ⊢
  exact ⟨R.ancestorLE_trans hxy.1 hyz, fun hzx ↦ hxy.2 (R.ancestorLE_trans hyz hzx)⟩

theorem ancestorLT_trans (R : RootedTree V A) {x y z : V ⊕ A}
    (hxy : R.ancestorLT x y) (hyz : R.ancestorLT y z) :
    R.ancestorLT x z :=
  R.ancestorLT_of_le_of_lt hxy.ancestorLE hyz

theorem ancestorLE_of_lt (R : RootedTree V A) {x y : V ⊕ A} (hxy : R.ancestorLT x y) :
    R.ancestorLE x y :=
  hxy.ancestorLE

/-- The partial order structure on $\mathcal{V} \cup \mathcal{A}$ induced by the root of `R`,
defined explicitly rather than registered as a global `PartialOrder (V ⊕ A)` instance. -/
@[expose, instance_reducible]
def cellPartialOrder (R : RootedTree V A) : PartialOrder (V ⊕ A) where
  le := R.ancestorLE
  lt := R.ancestorLT
  le_refl := R.ancestorLE_refl
  le_trans _ _ _ := R.ancestorLE_trans
  lt_iff_le_not_ge := R.ancestorLT_iff_le_not_ge
  le_antisymm _ _ := R.ancestorLE_antisymm

theorem cellPartialOrder_le (R : RootedTree V A) : R.cellPartialOrder.le = R.ancestorLE :=
  rfl

theorem cellPartialOrder_lt (R : RootedTree V A) : R.cellPartialOrder.lt = R.ancestorLT :=
  rfl

/-- The root $v_0$ satisfies $v_0 \le y$ for every $y \in \mathcal{V} \cup \mathcal{A}$. -/
theorem root_le (R : RootedTree V A) (y : V ⊕ A) : R.ancestorLE (.inl R.root) y :=
  (R.tree.uniquePath (.inl R.root) y).start_mem_support

theorem le_root_iff (R : RootedTree V A) {x : V ⊕ A} :
    R.ancestorLE x (.inl R.root) ↔ x = .inl R.root :=
  ⟨fun hx ↦ R.ancestorLE_antisymm hx (R.root_le x), fun h ↦ h ▸ R.ancestorLE_refl _⟩

theorem not_lt_root (R : RootedTree V A) (x : V ⊕ A) : ¬R.ancestorLT x (.inl R.root) :=
  fun hx ↦ hx.ne (R.le_root_iff.mp hx.ancestorLE)

theorem lt_isRoot_iff (R : RootedTree V A) {y : V ⊕ A} :
    R.ancestorLT (.inl R.root) y ↔ y ≠ .inl R.root :=
  ⟨fun h ↦ h.ne.symm, fun h ↦ ⟨h.symm, R.root_le y⟩⟩

/-- No arrow can be a strict ancestor of another `0`-cell. -/
theorem not_ancestorLT_of_inr (R : RootedTree V A) (α : A) (y : V ⊕ A) :
    ¬R.ancestorLT (.inr α) y := by
  rintro ⟨hne, hmem⟩
  rcases R.tree.eq_endpoints_of_inr_mem_support
      (R.tree.uniquePath_isPath (.inl R.root) y) hmem with h1 | h2
  · exact Sum.inl_ne_inr h1.symm
  · exact hne h2

/-- Any two adjacent `0`-cells in a decorated rooted tree are strictly comparable. -/
theorem adj_ancestorLT_or_symm (R : RootedTree V A) {x y : V ⊕ A}
    (h : R.tree.graph.Adj x y) :
    R.ancestorLT x y ∨ R.ancestorLT y x := by
  rcases R.tree.adj_uniquePath_dichotomy h (.inl R.root) with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
  · right
    refine ⟨h.symm.ne, ?_⟩
    rw [← R.tree.uniquePath_reverse x (.inl R.root), SimpleGraph.Walk.support_reverse,
      List.mem_reverse, hwalk, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem x (SimpleGraph.Walk.start_mem_support _)
  · left
    refine ⟨h.ne, ?_⟩
    rw [← R.tree.uniquePath_reverse y (.inl R.root), SimpleGraph.Walk.support_reverse,
      List.mem_reverse, hwalk, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem y (SimpleGraph.Walk.start_mem_support _)

/-- Every `0`-cell `z` on $\gamma_{x, y}$ for $x \le y$ satisfies $x \le z$ and $z \le y$. -/
theorem ancestorLE_of_mem_uniquePath_of_le (R : RootedTree V A) {x y z : V ⊕ A}
    (hxy : R.ancestorLE x y) (hz : z ∈ (R.tree.uniquePath x y).support) :
    R.ancestorLE x z ∧ R.ancestorLE z y := by
  have happ_zy := R.tree.uniquePath_append_of_mem_support hz
  have happ_ry := R.tree.uniquePath_append_of_mem_support hxy
  rw [← happ_zy, SimpleGraph.Walk.append_assoc] at happ_ry
  have hp_rz : ((R.tree.uniquePath (.inl R.root) x).append (R.tree.uniquePath x z)).IsPath :=
    (happ_ry.symm ▸ R.tree.uniquePath_isPath (.inl R.root) y).of_append_left
  have hrz_eq := R.tree.uniquePath_eq_of_isPath hp_rz
  refine ⟨?_, ?_⟩
  · rw [ancestorLE_iff, hrz_eq, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inl (SimpleGraph.Walk.end_mem_support _)
  · rw [ancestorLE_iff, ← happ_ry, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (SimpleGraph.Walk.start_mem_support _)

/-- Every `0`-cell `w` on the unique path $\gamma_{x_0, x_n}$ between arbitrary $x_0, x_n$
satisfies $w \le x_0$ or $w \le x_n$. -/
theorem ancestorLE_left_or_right_of_mem_uniquePath (R : RootedTree V A) {x₀ xₙ w : V ⊕ A}
    (hw : w ∈ (R.tree.uniquePath x₀ xₙ).support) :
    R.ancestorLE w x₀ ∨ R.ancestorLE w xₙ := by
  rcases R.tree.mem_support_uniquePath_left_or_right hw (.inl R.root) with h1 | h2
  · left
    rw [ancestorLE_iff, ← R.tree.uniquePath_reverse x₀ (.inl R.root),
      SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact h1
  · right
    rw [ancestorLE_iff, ← R.tree.uniquePath_reverse xₙ (.inl R.root),
      SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact h2

private theorem ancestorLT_inl_induction_aux (R : RootedTree V A)
    {P : ∀ (v w : V), R.ancestorLT (.inl v) (.inl w) → Prop}
    (h_adj : ∀ {v w : V}, R.tree.graph.Adj (.inl v) (.inl w) →
      ∀ (hvw : R.ancestorLT (.inl v) (.inl w)), P v w hvw)
    (h_step : ∀ {v v₁ w : V} (hadj₁ : R.tree.graph.Adj (.inl v) (.inl v₁))
      (hvv₁ : R.ancestorLT (.inl v) (.inl v₁)) (hv₁w : R.ancestorLT (.inl v₁) (.inl w))
      (hvw : R.ancestorLT (.inl v) (.inl w)),
      R.tree.uniquePath (.inl v) (.inl w) =
        .cons hadj₁ (R.tree.uniquePath (.inl v₁) (.inl w)) →
      P v v₁ hvv₁ → P v₁ w hv₁w → P v w hvw) :
    ∀ (n : ℕ) {v w : V} (hvw : R.ancestorLT (.inl v) (.inl w)),
      (R.tree.uniquePath (.inl v) (.inl w)).length = n → P v w hvw
  | 0, _, _, hvw, hlen => (hvw.ne (eq_of_length_eq_zero hlen)).elim
  | 1, v, w, hvw, hlen => by
    rcases hγ : R.tree.uniquePath (.inl v) (.inl w) with _ | ⟨hadj, q⟩
    · simp at hlen
    · have hq_len : q.length = 0 := by
        have h := congrArg SimpleGraph.Walk.length hγ
        rw [hlen, SimpleGraph.Walk.length_cons] at h
        omega
      rcases SimpleGraph.Walk.length_eq_zero_iff.mp hq_len with ⟨⟩
      exact h_adj hadj hvw
  | n + 2, v, w, hvw, hlen => by
    have hp := R.tree.uniquePath_isPath (.inl v) (.inl w)
    have hnil : ¬(R.tree.uniquePath (.inl v) (.inl w)).Nil :=
      SimpleGraph.Walk.not_nil_of_ne hvw.ne
    obtain ⟨v₁, hv₁_eq⟩ := R.tree.exists_inl_getVert_of_isPath hp zero_lt_one
      (by rw [hlen]; omega)
    have hadj₁ : R.tree.graph.Adj (.inl v) (.inl v₁) :=
      hv₁_eq ▸ (R.tree.uniquePath (.inl v) (.inl w)).adj_snd hnil
    have hsupp₁ : Sum.inl v₁ ∈ (R.tree.uniquePath (.inl v) (.inl w)).support :=
      hv₁_eq ▸ (R.tree.uniquePath (.inl v) (.inl w)).getVert_mem_support 1
    have hγ_eq : R.tree.uniquePath (.inl v) (.inl w) =
        .cons hadj₁ (R.tree.uniquePath (.inl v₁) (.inl w)) := by
      have happ := (R.tree.uniquePath_append_of_mem_support hsupp₁).symm
      rw [R.tree.uniquePath_adj hadj₁, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.nil_append] at happ
      exact happ
    have hlen' : (R.tree.uniquePath (.inl v₁) (.inl w)).length = n + 1 := by
      have h := congrArg SimpleGraph.Walk.length hγ_eq
      rw [SimpleGraph.Walk.length_cons, hlen] at h
      omega
    have hv₁w_ne : (Sum.inl v₁ : V ⊕ A) ≠ .inl w := by
      intro heq
      cases Sum.inl.inj heq
      have h0 := hlen'
      rw [R.tree.uniquePath_self, SimpleGraph.Walk.length_nil] at h0
      omega
    have hvv₁ : R.ancestorLT (.inl v) (.inl v₁) :=
      ⟨hadj₁.ne, (R.ancestorLE_of_mem_uniquePath_of_le hvw.ancestorLE hsupp₁).1⟩
    have hv₁w : R.ancestorLT (.inl v₁) (.inl w) :=
      ⟨hv₁w_ne, (R.ancestorLE_of_mem_uniquePath_of_le hvw.ancestorLE hsupp₁).2⟩
    exact h_step hadj₁ hvv₁ hv₁w hvw hγ_eq (h_adj hadj₁ hvv₁)
      (ancestorLT_inl_induction_aux R h_adj h_step (n + 1) hv₁w hlen')

/-- Induction along the unique path $\gamma_{v, w}$ between vertices $v < w$. -/
private theorem ancestorLT_inl_induction (R : RootedTree V A)
    {P : ∀ (v w : V), R.ancestorLT (.inl v) (.inl w) → Prop}
    (h_adj : ∀ {v w : V}, R.tree.graph.Adj (.inl v) (.inl w) →
      ∀ (hvw : R.ancestorLT (.inl v) (.inl w)), P v w hvw)
    (h_step : ∀ {v v₁ w : V} (hadj₁ : R.tree.graph.Adj (.inl v) (.inl v₁))
      (hvv₁ : R.ancestorLT (.inl v) (.inl v₁)) (hv₁w : R.ancestorLT (.inl v₁) (.inl w))
      (hvw : R.ancestorLT (.inl v) (.inl w)),
      R.tree.uniquePath (.inl v) (.inl w) =
        .cons hadj₁ (R.tree.uniquePath (.inl v₁) (.inl w)) →
      P v v₁ hvv₁ → P v₁ w hv₁w → P v w hvw)
    {v w : V} (hvw : R.ancestorLT (.inl v) (.inl w)) :
    P v w hvw :=
  ancestorLT_inl_induction_aux R h_adj h_step _ hvw rfl

end AncestorOrder

/-! ### Positivity along upward paths and signs of path determinants -/

section PathDeterminantSigns

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Every edge `e` incident to `u` and not lying on $\gamma_{v_0, u}$ satisfies
$q(e, u) \ge 1$. -/
theorem one_le_incDec_of_notMem_rootPath (R : RootedTree V A) {u : V ⊕ A}
    {e : Sym2 (V ⊕ A)} (he : e ∈ R.tree.graph.edgeSet) (hu : u ∈ e)
    (hnot : e ∉ (R.tree.uniquePath (.inl R.root) u).edges) :
    1 ≤ R.tree.incDec he hu := by
  rcases u with v | α
  · rcases eq_or_ne v R.root with rfl | hne
    · rw [R.incDec_root he hu]
    · exact R.is_root.2 v hne e he hu hnot
  · rw [R.tree.incDec_inr α he hu]

/-- When $x < y$, the starting decoration $q(\gamma_{x, y}, x)$ is strictly positive. -/
theorem pathStartDec_pos_of_ancestorLT (R : RootedTree V A) {x y : V ⊕ A}
    (hxy : R.ancestorLT x y) :
    0 < R.tree.pathStartDec (R.tree.uniquePath x y) (SimpleGraph.Walk.not_nil_of_ne hxy.ne) := by
  let γ := R.tree.uniquePath x y
  let p₀ := R.tree.uniquePath (.inl R.root) x
  have hnil : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hxy.ne
  have happ : p₀.append γ = R.tree.uniquePath (.inl R.root) y :=
    R.tree.uniquePath_append_of_mem_support hxy.ancestorLE
  have hnodup : (p₀.edges ++ γ.edges).Nodup := by
    rw [← SimpleGraph.Walk.edges_append]
    exact (happ ▸ R.tree.uniquePath_isPath (.inl R.root) y).edges_nodup
  have hnot_p₀ : s(x, γ.snd) ∉ p₀.edges := fun hm ↦
    (List.disjoint_of_nodup_append hnodup) hm (fst_edge_mem_edges γ hnil)
  rw [R.tree.pathStartDec_def, ← R.tree.incDec_mk (γ.adj_snd hnil)]
  exact lt_of_lt_of_le zero_lt_one (R.one_le_incDec_of_notMem_rootPath
    (R.tree.graph.mem_edgeSet.mpr (γ.adj_snd hnil)) (Sym2.mem_mk_left x γ.snd) hnot_p₀)

/-- When $x \le y$, every `0`-cell $u \neq x$ on $\gamma_{x, y}$ satisfies
$1 \le Q(\gamma_{x, y}, u)$. -/
theorem one_le_pathBigQ_of_ancestorLE (R : RootedTree V A) {x y u : V ⊕ A}
    (hxy : R.ancestorLE x y) (hu_supp : u ∈ (R.tree.uniquePath x y).support) (hux : u ≠ x) :
    1 ≤ R.tree.pathBigQ (R.tree.uniquePath x y) u := by
  classical
  let γ := R.tree.uniquePath x y
  let p₀ := R.tree.uniquePath (.inl R.root) x
  let γ₁ := R.tree.uniquePath x u
  let γ₂ := R.tree.uniquePath u y
  have hnil₁ : ¬γ₁.Nil := SimpleGraph.Walk.not_nil_of_ne hux.symm
  have happ_γ : γ₁.append γ₂ = γ := R.tree.uniquePath_append_of_mem_support hu_supp
  have happ_ry : p₀.append γ = R.tree.uniquePath (.inl R.root) y :=
    R.tree.uniquePath_append_of_mem_support hxy
  have hp_ru : (p₀.append γ₁).IsPath := by
    have hp_full : ((p₀.append γ₁).append γ₂).IsPath := by
      rw [← SimpleGraph.Walk.append_assoc, happ_γ, happ_ry]
      exact R.tree.uniquePath_isPath (.inl R.root) y
    exact hp_full.of_append_left
  have hru_eq : R.tree.uniquePath (.inl R.root) u = p₀.append γ₁ :=
    R.tree.uniquePath_eq_of_isPath hp_ru
  have hnil_ru : ¬(p₀.append γ₁).Nil := by
    intro hnil
    have hlen0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hnil
    rw [SimpleGraph.Walk.length_append] at hlen0
    exact hnil₁ (SimpleGraph.Walk.length_eq_zero_iff.mp (by omega))
  rw [R.tree.pathBigQ_def]
  apply one_le_prod_int
  intro ε hε
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hε
  refine R.one_le_incDec_of_notMem_rootPath ε.2.1 ε.2.2 fun hm ↦ hε ?_
  rw [hru_eq, mem_edges_iff_eq_lastEdge_of_isPath hp_ru hnil_ru ε.2.2,
    penultimate_append_of_not_nil p₀ hnil₁] at hm
  rw [hm, ← R.tree.uniquePath_append_of_mem_support hu_supp, SimpleGraph.Walk.edges_append]
  exact List.mem_append_left _ (last_edge_mem_edges γ₁ hnil₁)

/-- When $x < y$, the terminal complementary decoration $Q(\gamma_{x, y}, y)$ is strictly
positive. -/
theorem pathBigQ_end_pos_of_ancestorLT (R : RootedTree V A) {x y : V ⊕ A}
    (hxy : R.ancestorLT x y) :
    0 < R.tree.pathBigQ (R.tree.uniquePath x y) y :=
  lt_of_lt_of_le zero_lt_one (R.one_le_pathBigQ_of_ancestorLE hxy.ancestorLE
    (SimpleGraph.Walk.end_mem_support _) hxy.ne.symm)

/-- When $x \le y$, the interior complementary product $Q^*(\gamma_{x, y})$ satisfies
$1 \le Q^*(\gamma_{x, y})$. -/
theorem one_le_pathQStar_of_ancestorLE (R : RootedTree V A) {x y : V ⊕ A}
    (hxy : R.ancestorLE x y) :
    1 ≤ R.tree.pathQStar (R.tree.uniquePath x y) := by
  have hp := R.tree.uniquePath_isPath x y
  rw [R.tree.pathQStar_def]
  apply one_le_prod_int
  intro i hi
  rw [Finset.mem_Ioo] at hi
  have hne : (R.tree.uniquePath x y).getVert i ≠ x := by
    intro heq
    have h0 : (R.tree.uniquePath x y).getVert i = (R.tree.uniquePath x y).getVert 0 :=
      heq.trans (R.tree.uniquePath x y).getVert_zero.symm
    have hinj := @List.Nodup.getElem_inj_iff _ _ hp.support_nodup i
      (by rw [SimpleGraph.Walk.length_support]; omega) 0 (by simp)
    rw [SimpleGraph.Walk.support_getElem_eq_getVert,
      SimpleGraph.Walk.support_getElem_eq_getVert] at hinj
    exact hi.1.ne' (hinj.mp h0)
  exact R.one_le_pathBigQ_of_ancestorLE hxy ((R.tree.uniquePath x y).getVert_mem_support i) hne

private theorem step_pathDet_identity (R : RootedTree V A) {v v₁ w : V}
    (hadj₁ : R.tree.graph.Adj (.inl v) (.inl v₁))
    (hγ_eq : R.tree.uniquePath (.inl v) (.inl w) =
      .cons hadj₁ (R.tree.uniquePath (.inl v₁) (.inl w)))
    (hnil : ¬(R.tree.uniquePath (.inl v) (.inl w)).Nil)
    (hnil' : ¬(R.tree.uniquePath (.inl v₁) (.inl w)).Nil) :
    let γ := R.tree.uniquePath (.inl v) (.inl w)
    let γ' := R.tree.uniquePath (.inl v₁) (.inl w)
    R.tree.pathStartDec γ' hnil' * R.tree.pathDet γ hnil =
      R.tree.pathStartDec γ hnil * R.tree.pathDet γ' hnil' +
        R.tree.pathBigQ γ (.inl v₁) * R.tree.pathQStar γ' ^ 2 *
          R.tree.pathBigQ γ (.inl w) * R.tree.adjDet hadj₁ := by
  classical
  let γ := R.tree.uniquePath (.inl v) (.inl w)
  let γ' := R.tree.uniquePath (.inl v₁) (.inl w)
  have hp : γ.IsPath := R.tree.uniquePath_isPath (.inl v) (.inl w)
  have hp' : γ'.IsPath := R.tree.uniquePath_isPath (.inl v₁) (.inl w)
  obtain ⟨_, hv_not⟩ := (SimpleGraph.Walk.cons_isPath_iff hadj₁ γ').mp (hγ_eq ▸ hp)
  have hq : R.tree.pathStartDec γ hnil = R.tree.adjDec hadj₁ := by
    rw [R.tree.pathStartDec_def]
    exact R.tree.adjDec_congr rfl (by simp [γ, hγ_eq]) _ _
  have hpen : γ.penultimate = γ'.penultimate := by
    have happ : (SimpleGraph.Walk.cons hadj₁ .nil).append γ' = γ := by
      simpa [γ] using hγ_eq.symm
    rw [← happ]
    exact penultimate_append_of_not_nil (.cons hadj₁ .nil) hnil'
  have hq' : R.tree.pathEndDec γ hnil = R.tree.pathEndDec γ' hnil' := by
    rw [R.tree.pathEndDec_def, R.tree.pathEndDec_def]
    exact R.tree.adjDec_congr rfl hpen _ _
  have hQ : R.tree.pathBigQ γ (.inl v) = R.tree.adjBigQ hadj₁ := by
    rw [R.tree.pathBigQ_start_eq_adjBigQ hp hnil]
    have hgen : ∀ (z : V ⊕ A) (hz : R.tree.graph.Adj (.inl v) z), z = .inl v₁ →
        R.tree.adjBigQ hz = R.tree.adjBigQ hadj₁ := by rintro z hz rfl; rfl
    exact hgen _ _ (by simp [γ, hγ_eq])
  have hQ' : R.tree.pathBigQ γ' (.inl w) = R.tree.pathBigQ γ (.inl w) := by
    rw [R.tree.pathBigQ_end_eq_adjBigQ hp' hnil', R.tree.pathBigQ_end_eq_adjBigQ hp hnil]
    have hgen : ∀ (z₁ z₂ : V ⊕ A) (hz₁ : R.tree.graph.Adj (.inl w) z₁)
        (hz₂ : R.tree.graph.Adj (.inl w) z₂), z₁ = z₂ →
        R.tree.adjBigQ hz₁ = R.tree.adjBigQ hz₂ := by rintro z₁ z₂ hz₁ hz₂ rfl; rfl
    exact hgen _ _ _ _ hpen.symm
  have hQs : R.tree.pathQStar γ = R.tree.pathBigQ γ (.inl v₁) * R.tree.pathQStar γ' := by
    change R.tree.pathQStar (R.tree.uniquePath (.inl v) (.inl w)) =
      R.tree.pathBigQ (R.tree.uniquePath (.inl v) (.inl w)) (.inl v₁) * R.tree.pathQStar γ'
    rw [hγ_eq]
    exact R.tree.pathQStar_cons_of_isPath hadj₁ (hγ_eq ▸ hp) hnil'
  have hedges : γ.edges = s(.inl v, .inl v₁) :: γ'.edges := by
    change (R.tree.uniquePath (.inl v) (.inl w)).edges = _
    rw [hγ_eq, SimpleGraph.Walk.edges_cons]
  let E₁ : Finset { ε : Sym2 (V ⊕ A) // ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } :=
    (Set.toFinite { ε : { ε : Sym2 (V ⊕ A) // ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } |
      ε.1 ∉ γ.edges }).toFinset
  have hQ₁_split : R.tree.adjBigQ hadj₁.symm =
      R.tree.pathStartDec γ' hnil' * R.tree.pathBigQ γ (.inl v₁) := by
    rw [← R.tree.bigQ_mk hadj₁.symm, R.tree.bigQ_def, R.tree.pathBigQ_def,
      R.tree.pathStartDec_def]
    let e₂ : { ε : Sym2 (V ⊕ A) // ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } :=
      ⟨s(.inl v₁, γ'.snd), R.tree.graph.mem_edgeSet.mpr (γ'.adj_snd hnil'),
        Sym2.mem_mk_left _ _⟩
    have he₂_not : e₂ ∉ E₁ := by
      simp [E₁, e₂, hedges, fst_edge_mem_edges γ' hnil']
    have hset : (Set.toFinite { ε : { ε : Sym2 (V ⊕ A) //
        ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } |
        ε.1 ≠ s(.inl v₁, .inl v) }).toFinset = insert e₂ E₁ := by
      ext ε
      simp only [E₁, e₂, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Subtype.ext_iff, hedges, List.mem_cons]
      constructor
      · intro hne
        by_cases hmem : ε.1 ∈ γ'.edges
        · exact Or.inl (eq_firstEdge_of_mem_edges hp' hnil' hmem ε.2.2)
        · exact Or.inr fun hm ↦ hm.elim (fun heq ↦ hne (heq.trans Sym2.eq_swap)) hmem
      · rintro (h_eq | hnot)
        · rw [h_eq]
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hv_not (h2 ▸ List.mem_of_mem_tail (γ'.snd_mem_tail_support hnil'))
          · exact hadj₁.ne h1.symm
        · exact fun heq ↦ hnot (Or.inl (heq.trans Sym2.eq_swap))
    rw [hset, Finset.prod_insert he₂_not]
    congr 1
  have hQ'_start : R.tree.pathBigQ γ' (.inl v₁) =
      R.tree.adjDec hadj₁.symm * R.tree.pathBigQ γ (.inl v₁) := by
    rw [R.tree.pathBigQ_def, R.tree.pathBigQ_def]
    let e₁ : { ε : Sym2 (V ⊕ A) // ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } :=
      ⟨s(.inl v₁, .inl v), R.tree.graph.mem_edgeSet.mpr hadj₁.symm, Sym2.mem_mk_left _ _⟩
    have he₁_not : e₁ ∉ E₁ := by
      simp [E₁, e₁, hedges, Sym2.eq_swap]
    have hset : (Set.toFinite { ε : { ε : Sym2 (V ⊕ A) //
        ε ∈ R.tree.graph.edgeSet ∧ Sum.inl v₁ ∈ ε } |
        ε.1 ∉ γ'.edges }).toFinset = insert e₁ E₁ := by
      ext ε
      simp only [E₁, e₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Subtype.ext_iff, hedges, List.mem_cons]
      constructor
      · intro hnot
        by_cases heq : ε.1 = s(.inl v, .inl v₁)
        · exact Or.inl (heq.trans Sym2.eq_swap)
        · exact Or.inr fun hm ↦ hm.elim heq hnot
      · rintro (h_eq | hnot)
        · rw [h_eq, Sym2.eq_swap]
          exact fun hm ↦ hv_not (γ'.fst_mem_support_of_mem_edges hm)
        · exact fun hm ↦ hnot (Or.inr hm)
    rw [hset, Finset.prod_insert he₁_not]
    congr 1
  dsimp only
  rw [R.tree.pathDet_def, R.tree.pathDet_def, R.tree.adjDet_def, hq, hq', hQ, hQ', hQs,
    hQ₁_split, hQ'_start]
  ring

private theorem pathDet_neg_of_lt (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    {v w : V} (hvw : R.ancestorLT (.inl v) (.inl w)) :
    R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne hvw.ne) < 0 := by
  refine R.ancestorLT_inl_induction
    (P := fun v w hvw ↦ R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne hvw.ne) < 0)
    (fun {v w} hadj hvw ↦ ?_) (fun {v v₁ w} hadj₁ _ hv₁w hvw hγ_eq _ hD' ↦ ?_) hvw
  · have hgen : ∀ (p : R.tree.graph.Walk (.inl v) (.inl w)) (hp : ¬p.Nil),
        p = .cons hadj .nil → R.tree.pathDet p hp < 0 := by
      rintro p hp rfl; rw [R.tree.pathDet_adj]; exact hneg v w hadj
    exact hgen _ _ (R.tree.uniquePath_adj hadj)
  · let γ := R.tree.uniquePath (.inl v) (.inl w)
    let γ' := R.tree.uniquePath (.inl v₁) (.inl w)
    have hnil : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hvw.ne
    have hnil' : ¬γ'.Nil := SimpleGraph.Walk.not_nil_of_ne hv₁w.ne
    have hid := R.step_pathDet_identity hadj₁ hγ_eq hnil hnil'
    dsimp only at hid
    have hv₁_supp : Sum.inl v₁ ∈ γ.support := by
      change Sum.inl v₁ ∈ (R.tree.uniquePath (.inl v) (.inl w)).support
      rw [hγ_eq, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ γ'.start_mem_support
    have hb_pos := R.pathStartDec_pos_of_ancestorLT hv₁w
    have hq_pos := R.pathStartDec_pos_of_ancestorLT hvw
    have hQ₁_pos : 0 < R.tree.pathBigQ γ (.inl v₁) := lt_of_lt_of_le zero_lt_one
      (R.one_le_pathBigQ_of_ancestorLE hvw.ancestorLE hv₁_supp hadj₁.symm.ne)
    have hQs_pos : 0 < R.tree.pathQStar γ' ^ 2 :=
      pow_pos (lt_of_lt_of_le zero_lt_one (R.one_le_pathQStar_of_ancestorLE hv₁w.ancestorLE)) 2
    have hQ'_pos := R.pathBigQ_end_pos_of_ancestorLT hvw
    have hc_pos := mul_pos (mul_pos hQ₁_pos hQs_pos) hQ'_pos
    have hprod_neg : R.tree.pathStartDec γ' hnil' * R.tree.pathDet γ hnil < 0 := by
      rw [hid]
      exact add_neg (mul_neg_of_pos_of_neg hq_pos hD')
        (mul_neg_of_pos_of_neg hc_pos (hneg v v₁ hadj₁))
    by_contra! hnonneg
    exact not_le_of_gt hprod_neg (mul_nonneg (le_of_lt hb_pos) hnonneg)

private theorem pathDet_pos_of_lt (R : RootedTree V A) (hpos : R.tree.HasPositiveDets)
    {v w : V} (hvw : R.ancestorLT (.inl v) (.inl w)) :
    0 < R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne hvw.ne) := by
  refine R.ancestorLT_inl_induction
    (P := fun v w hvw ↦ 0 < R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne hvw.ne))
    (fun {v w} hadj hvw ↦ ?_) (fun {v v₁ w} hadj₁ _ hv₁w hvw hγ_eq _ hD' ↦ ?_) hvw
  · have hgen : ∀ (p : R.tree.graph.Walk (.inl v) (.inl w)) (hp : ¬p.Nil),
        p = .cons hadj .nil → 0 < R.tree.pathDet p hp := by
      rintro p hp rfl; rw [R.tree.pathDet_adj]; exact hpos v w hadj
    exact hgen _ _ (R.tree.uniquePath_adj hadj)
  · let γ := R.tree.uniquePath (.inl v) (.inl w)
    let γ' := R.tree.uniquePath (.inl v₁) (.inl w)
    have hnil : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hvw.ne
    have hnil' : ¬γ'.Nil := SimpleGraph.Walk.not_nil_of_ne hv₁w.ne
    have hid := R.step_pathDet_identity hadj₁ hγ_eq hnil hnil'
    dsimp only at hid
    have hv₁_supp : Sum.inl v₁ ∈ γ.support := by
      change Sum.inl v₁ ∈ (R.tree.uniquePath (.inl v) (.inl w)).support
      rw [hγ_eq, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ γ'.start_mem_support
    have hb_pos := R.pathStartDec_pos_of_ancestorLT hv₁w
    have hq_pos := R.pathStartDec_pos_of_ancestorLT hvw
    have hQ₁_pos : 0 < R.tree.pathBigQ γ (.inl v₁) := lt_of_lt_of_le zero_lt_one
      (R.one_le_pathBigQ_of_ancestorLE hvw.ancestorLE hv₁_supp hadj₁.symm.ne)
    have hQs_pos : 0 < R.tree.pathQStar γ' ^ 2 :=
      pow_pos (lt_of_lt_of_le zero_lt_one (R.one_le_pathQStar_of_ancestorLE hv₁w.ancestorLE)) 2
    have hQ'_pos := R.pathBigQ_end_pos_of_ancestorLT hvw
    have hc_pos := mul_pos (mul_pos hQ₁_pos hQs_pos) hQ'_pos
    have hprod_pos : 0 < R.tree.pathStartDec γ' hnil' * R.tree.pathDet γ hnil := by
      rw [hid]
      exact add_pos (mul_pos hq_pos hD') (mul_pos hc_pos (hpos v v₁ hadj₁))
    by_contra! hnonpos
    exact not_le_of_gt hprod_pos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb_pos) hnonpos)

/-- If a decorated rooted tree `R` has negative determinants and $v, w \in \mathcal{V}$ satisfy
$v < w$ or $w < v$, then $\det(\gamma_{v, w}) < 0$. -/
theorem pathDet_neg_of_hasNegativeDets (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    {v w : V} (hcmp : R.ancestorLT (.inl v) (.inl w) ∨ R.ancestorLT (.inl w) (.inl v)) :
    R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne (hcmp.elim (fun h ↦ h.ne) (fun h ↦ h.ne.symm))) < 0 := by
  rcases hcmp with hvw | hwv
  · exact R.pathDet_neg_of_lt hneg hvw
  · have hrev := (R.tree.uniquePath_reverse (.inl w) (.inl v)).symm
    have hgen : ∀ (p : R.tree.graph.Walk (.inl v) (.inl w)) (hp : ¬p.Nil),
        p = (R.tree.uniquePath (.inl w) (.inl v)).reverse → R.tree.pathDet p hp < 0 := by
      rintro p hp rfl
      rw [R.tree.pathDet_reverse _ (SimpleGraph.Walk.not_nil_of_ne hwv.ne)]
      exact R.pathDet_neg_of_lt hneg hwv
    exact hgen _ _ hrev

/-- If a decorated rooted tree `R` has positive determinants and $v, w \in \mathcal{V}$ satisfy
$v < w$ or $w < v$, then $\det(\gamma_{v, w}) > 0$. -/
theorem pathDet_pos_of_hasPositiveDets (R : RootedTree V A) (hpos : R.tree.HasPositiveDets)
    {v w : V} (hcmp : R.ancestorLT (.inl v) (.inl w) ∨ R.ancestorLT (.inl w) (.inl v)) :
    0 < R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl w))
      (SimpleGraph.Walk.not_nil_of_ne (hcmp.elim (fun h ↦ h.ne) (fun h ↦ h.ne.symm))) := by
  rcases hcmp with hvw | hwv
  · exact R.pathDet_pos_of_lt hpos hvw
  · have hrev := (R.tree.uniquePath_reverse (.inl w) (.inl v)).symm
    have hgen : ∀ (p : R.tree.graph.Walk (.inl v) (.inl w)) (hp : ¬p.Nil),
        p = (R.tree.uniquePath (.inl w) (.inl v)).reverse → 0 < R.tree.pathDet p hp := by
      rintro p hp rfl
      rw [R.tree.pathDet_reverse _ (SimpleGraph.Walk.not_nil_of_ne hwv.ne)]
      exact R.pathDet_pos_of_lt hpos hwv
    exact hgen _ _ hrev

end PathDeterminantSigns

/-! ### Multiplicity determinants and connectedness of multiplicity loci -/

section MultiplicityConsequences

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem ancestorLT_of_mem_arrowDir_firstEdge (R : RootedTree V A) {v v' : V}
    (hvv' : R.ancestorLT (.inl v) (.inl v')) {α : A}
    (hα : α ∈ R.tree.arrowDir (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd)) :
    R.ancestorLT (.inl v) (.inr α) := by
  let γ := R.tree.uniquePath (.inl v) (.inl v')
  let p₀ := R.tree.uniquePath (.inl R.root) (.inl v)
  let q := R.tree.uniquePath (.inl v) (.inr α)
  have hnil_γ : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hvv'.ne
  have hnil_q : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
  have happ_rv' : p₀.append γ = R.tree.uniquePath (.inl R.root) (.inl v') :=
    R.tree.uniquePath_append_of_mem_support hvv'.ancestorLE
  have hnodup : (p₀.edges ++ γ.edges).Nodup := by
    rw [← SimpleGraph.Walk.edges_append]
    exact (happ_rv' ▸ R.tree.uniquePath_isPath (.inl R.root) (.inl v')).edges_nodup
  have hnot_p₀ : s(.inl v, γ.snd) ∉ p₀.edges := fun hm ↦
    (List.disjoint_of_nodup_append hnodup) hm (fst_edge_mem_edges γ hnil_γ)
  have he_eq : s(.inl v, γ.snd) = s(.inl v, q.snd) :=
    eq_firstEdge_of_mem_edges (R.tree.uniquePath_isPath (.inl v) (.inr α)) hnil_q
      (R.tree.mem_arrowDir.mp hα).2 (Sym2.mem_mk_left _ _)
  have hp_rα : (p₀.append q).IsPath :=
    R.tree.append_isPath_of_firstEdge_notMem (R.tree.uniquePath_isPath (.inl R.root) (.inl v))
      (R.tree.uniquePath_isPath (.inl v) (.inr α)) hnil_q (he_eq ▸ hnot_p₀)
  refine ⟨Sum.inl_ne_inr, ?_⟩
  rw [R.tree.uniquePath_eq_of_isPath hp_rα, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (SimpleGraph.Walk.end_mem_support _)

private theorem mem_arrowDir_firstEdge_of_ancestorLT (R : RootedTree V A) {v v' : V}
    (hvv' : R.ancestorLT (.inl v) (.inl v')) {α : A}
    (hα_nz : α ∈ R.tree.nonZeroArrows) (hv'α : R.ancestorLT (.inl v') (.inr α)) :
    α ∈ R.tree.arrowDir (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd) := by
  let γ := R.tree.uniquePath (.inl v) (.inl v')
  let p₀ := R.tree.uniquePath (.inl R.root) (.inl v)
  let q' := R.tree.uniquePath (.inl v') (.inr α)
  have hnil_γ : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hvv'.ne
  have happ₁ := R.tree.uniquePath_append_of_mem_support hvv'.ancestorLE
  have happ₂ := R.tree.uniquePath_append_of_mem_support hv'α.ancestorLE
  rw [← happ₁, ← SimpleGraph.Walk.append_assoc] at happ₂
  have hp_vα : (γ.append q').IsPath :=
    (happ₂.symm ▸ R.tree.uniquePath_isPath (.inl R.root) (.inr α)).of_append_right
  rw [R.tree.mem_arrowDir]
  refine ⟨hα_nz, ?_⟩
  rw [R.tree.uniquePath_eq_of_isPath hp_vα, SimpleGraph.Walk.edges_append]
  exact List.mem_append_left _ (fst_edge_mem_edges γ hnil_γ)

private theorem xHatVal_pos_of_mem_arrowDir_firstEdge (R : RootedTree V A)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V} (hvv' : R.ancestorLT (.inl v) (.inl v'))
    {α : A} (hα : α ∈ R.tree.arrowDir (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd)) :
    0 < R.tree.xHatVal (.inl v) α (R.tree.ne_inr_of_mem_arrowDir hα) := by
  have hvα : R.ancestorLT (.inl v) (.inr α) := R.ancestorLT_of_mem_arrowDir_firstEdge hvv' hα
  have hf_pos : 0 < R.tree.f α := lt_of_le_of_ne (hf α)
    (R.tree.mem_nonZeroArrows.mp (R.tree.mem_arrowDir.mp hα).1).symm
  have hQs_pos : 0 < R.tree.pathQStar (R.tree.uniquePath (.inl v) (.inr α)) :=
    lt_of_lt_of_le zero_lt_one (R.one_le_pathQStar_of_ancestorLE hvα.ancestorLE)
  rw [R.tree.xHatVal_eq_f_mul_pathQStar]
  exact mul_pos hf_pos hQs_pos

/-- Suppose `R` has negative determinants and nonnegative arrow decorations $f(\mathcal{A})
\subseteq \mathbb{N}$. For vertices $v < v'$ joined by a linear path $\gamma = \gamma_{v, v'}$,
we have $q(\gamma, v) N_{v'} - Q(\gamma, v') N_v \le 0$. -/
theorem linear_path_mult_det_le_zero (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V} (hvv' : R.ancestorLT (.inl v) (.inl v'))
    (hlin : R.tree.IsLinearPath (R.tree.uniquePath (.inl v) (.inl v'))) :
    R.tree.pathStartDec (R.tree.uniquePath (.inl v) (.inl v'))
        (SimpleGraph.Walk.not_nil_of_ne hvv'.ne) * R.tree.mult (.inl v') -
      R.tree.pathBigQ (R.tree.uniquePath (.inl v) (.inl v')) (.inl v') * R.tree.mult (.inl v) ≤
        0 := by
  rw [R.tree.linear_path_mult_det (R.tree.isZeroCell_inl v) (R.tree.isZeroCell_inl v')
    hvv'.ne hlin]
  have hdet_neg : R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl v'))
      (SimpleGraph.Walk.not_nil_of_ne hvv'.ne) < 0 :=
    R.pathDet_neg_of_hasNegativeDets hneg (Or.inl hvv')
  have hp_nonneg : 0 ≤ R.tree.pVal (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd) := by
    rw [R.tree.pVal_def]
    exact Finset.sum_nonneg fun α _ ↦ le_of_lt (R.xHatVal_pos_of_mem_arrowDir_firstEdge hf hvv' α.2)
  exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hdet_neg) hp_nonneg

/-- Suppose `R` has negative determinants and nonnegative arrow decorations $f(\mathcal{A})
\subseteq \mathbb{N}$. For vertices $v < v'$ joined by a linear path $\gamma = \gamma_{v, v'}$, if
there exists $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$ with $v' < \alpha$, then
$q(\gamma, v) N_{v'} - Q(\gamma, v') N_v < 0$. -/
theorem linear_path_mult_det_lt_zero (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V} (hvv' : R.ancestorLT (.inl v) (.inl v'))
    (hlin : R.tree.IsLinearPath (R.tree.uniquePath (.inl v) (.inl v')))
    (harrow : ∃ α ∈ R.tree.nonZeroArrows, R.ancestorLT (.inl v') (.inr α)) :
    R.tree.pathStartDec (R.tree.uniquePath (.inl v) (.inl v'))
        (SimpleGraph.Walk.not_nil_of_ne hvv'.ne) * R.tree.mult (.inl v') -
      R.tree.pathBigQ (R.tree.uniquePath (.inl v) (.inl v')) (.inl v') * R.tree.mult (.inl v) <
        0 := by
  rw [R.tree.linear_path_mult_det (R.tree.isZeroCell_inl v) (R.tree.isZeroCell_inl v')
    hvv'.ne hlin]
  have hdet_neg : R.tree.pathDet (R.tree.uniquePath (.inl v) (.inl v'))
      (SimpleGraph.Walk.not_nil_of_ne hvv'.ne) < 0 :=
    R.pathDet_neg_of_hasNegativeDets hneg (Or.inl hvv')
  obtain ⟨α₀, hα₀_nz, hv'α₀⟩ := harrow
  have hmem : α₀ ∈ R.tree.arrowDir (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd) :=
    R.mem_arrowDir_firstEdge_of_ancestorLT hvv' hα₀_nz hv'α₀
  have hp_pos : 0 < R.tree.pVal (.inl v)
      s(.inl v, (R.tree.uniquePath (.inl v) (.inl v')).snd) := by
    rw [R.tree.pVal_def]
    exact Finset.sum_pos (fun α _ ↦ R.xHatVal_pos_of_mem_arrowDir_firstEdge hf hvv' α.2)
      ⟨⟨α₀, hmem⟩, Finset.mem_attach _ _⟩
  exact mul_neg_of_neg_of_pos hdet_neg hp_pos

private theorem adj_isLinearPath_uniquePath (R : RootedTree V A) {v v' : V}
    (hadj : R.tree.graph.Adj (.inl v) (.inl v')) :
    R.tree.IsLinearPath (R.tree.uniquePath (.inl v) (.inl v')) := by
  rw [R.tree.uniquePath_adj hadj]
  exact R.tree.isLinearPath_adj hadj

/-- In a decorated rooted tree with negative determinants and $f(\mathcal{A}) \subseteq \mathbb{N}$,
if $v < v'$ and $N_v < 0$, then $N_{v'} < 0$. -/
theorem mult_lt_zero_of_lt (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V} (hvv' : R.ancestorLT (.inl v) (.inl v'))
    (hmv : R.tree.mult (.inl v) < 0) :
    R.tree.mult (.inl v') < 0 := by
  refine R.ancestorLT_inl_induction
    (P := fun v v' _ ↦ R.tree.mult (.inl v) < 0 → R.tree.mult (.inl v') < 0)
    (fun {v v'} hadj hvv' hmv ↦ ?_)
    (fun _ _ _ _ _ ih₁ ih₂ hmv ↦ ih₂ (ih₁ hmv)) hvv' hmv
  have hdet := R.linear_path_mult_det_le_zero hneg hf hvv' (R.adj_isLinearPath_uniquePath hadj)
  have hq_pos := R.pathStartDec_pos_of_ancestorLT hvv'
  have hQ_pos := R.pathBigQ_end_pos_of_ancestorLT hvv'
  have hprod_lt := lt_of_le_of_lt (sub_nonpos.mp hdet) (mul_neg_of_pos_of_neg hQ_pos hmv)
  by_contra! hnonneg
  exact not_le_of_gt hprod_lt (mul_nonneg (le_of_lt hq_pos) hnonneg)

/-- In a decorated rooted tree with negative determinants and $f(\mathcal{A}) \subseteq \mathbb{N}$,
if $v < v'$ and $N_v \le 0$, then $N_{v'} \le 0$. -/
theorem mult_le_zero_of_lt (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V} (hvv' : R.ancestorLT (.inl v) (.inl v'))
    (hmv : R.tree.mult (.inl v) ≤ 0) :
    R.tree.mult (.inl v') ≤ 0 := by
  refine R.ancestorLT_inl_induction
    (P := fun v v' _ ↦ R.tree.mult (.inl v) ≤ 0 → R.tree.mult (.inl v') ≤ 0)
    (fun {v v'} hadj hvv' hmv ↦ ?_)
    (fun _ _ _ _ _ ih₁ ih₂ hmv ↦ ih₂ (ih₁ hmv)) hvv' hmv
  have hdet := R.linear_path_mult_det_le_zero hneg hf hvv' (R.adj_isLinearPath_uniquePath hadj)
  have hq_pos := R.pathStartDec_pos_of_ancestorLT hvv'
  have hQ_pos := R.pathBigQ_end_pos_of_ancestorLT hvv'
  have hprod_le :=
    le_trans (sub_nonpos.mp hdet) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQ_pos) hmv)
  by_contra! hpos
  exact not_lt_of_ge hprod_le (mul_pos hq_pos hpos)

/-- In a decorated rooted tree with negative determinants and $f(\mathcal{A}) \subseteq \mathbb{N}$,
if $v < v'$, $N_v \le 0$, and there exists $\alpha \in \mathcal{A} \setminus \mathcal{A}_0$ with
$v' < \alpha$, then $N_{v'} < 0$. -/
theorem mult_lt_zero_of_le_of_exists_lt_arrow (R : RootedTree V A)
    (hneg : R.tree.HasNegativeDets) (hf : ∀ α : A, 0 ≤ R.tree.f α) {v v' : V}
    (hvv' : R.ancestorLT (.inl v) (.inl v')) (hmv : R.tree.mult (.inl v) ≤ 0)
    (harrow : ∃ α ∈ R.tree.nonZeroArrows, R.ancestorLT (.inl v') (.inr α)) :
    R.tree.mult (.inl v') < 0 := by
  let γ := R.tree.uniquePath (.inl v) (.inl v')
  have hp : γ.IsPath := R.tree.uniquePath_isPath (.inl v) (.inl v')
  have hnil : ¬γ.Nil := SimpleGraph.Walk.not_nil_of_ne hvv'.ne
  have hlen_pos : 0 < γ.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hnil
  obtain ⟨u, hu_eq⟩ : ∃ u : V, γ.penultimate = .inl u := by
    rcases eq_or_ne (γ.length - 1) 0 with h0 | hpos
    · exact ⟨v, by rw [SimpleGraph.Walk.penultimate, h0, SimpleGraph.Walk.getVert_zero]⟩
    · exact R.tree.exists_inl_getVert_of_isPath hp (Nat.pos_of_ne_zero hpos) (by omega)
  have hadj_last : R.tree.graph.Adj (.inl u) (.inl v') := hu_eq ▸ γ.adj_penultimate hnil
  have hu_supp : Sum.inl u ∈ γ.support := hu_eq ▸ γ.getVert_mem_support (γ.length - 1)
  have hvu : R.ancestorLE (.inl v) (.inl u) :=
    (R.ancestorLE_of_mem_uniquePath_of_le hvv'.ancestorLE hu_supp).1
  have huv' : R.ancestorLT (.inl u) (.inl v') :=
    ⟨hadj_last.ne, (R.ancestorLE_of_mem_uniquePath_of_le hvv'.ancestorLE hu_supp).2⟩
  have hmu : R.tree.mult (.inl u) ≤ 0 := by
    rcases eq_or_ne u v with rfl | hne
    · exact hmv
    · exact R.mult_le_zero_of_lt hneg hf ⟨Sum.inl_injective.ne hne.symm, hvu⟩ hmv
  have hdet := R.linear_path_mult_det_lt_zero hneg hf huv'
    (R.adj_isLinearPath_uniquePath hadj_last) harrow
  have hq_pos := R.pathStartDec_pos_of_ancestorLT huv'
  have hQ_pos := R.pathBigQ_end_pos_of_ancestorLT huv'
  have hprod_lt : R.tree.pathStartDec (R.tree.uniquePath (.inl u) (.inl v'))
      (SimpleGraph.Walk.not_nil_of_ne huv'.ne) * R.tree.mult (.inl v') < 0 :=
    lt_of_lt_of_le (sub_neg.mp hdet) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQ_pos) hmu)
  by_contra! hnonneg
  exact not_le_of_gt hprod_lt (mul_nonneg (le_of_lt hq_pos) hnonneg)

/-- In a decorated rooted tree with negative determinants and $f(\mathcal{A}) \subseteq \mathbb{N}$,
the subset $\{v \in \mathcal{V} \mid N_v \ge 0\}$ is connected. -/
theorem isConnectedSubset_mult_nonneg (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) :
    R.tree.IsConnectedSubset {x : V ⊕ A | ∃ v : V, x = .inl v ∧ 0 ≤ R.tree.mult (.inl v)} := by
  rintro x₀ xₙ p hp ⟨v₀, rfl, hmv₀⟩ ⟨vₙ, rfl, hmvₙ⟩ i hi₀ hi
  obtain ⟨u, hu⟩ := R.tree.exists_inl_getVert_of_isPath hp hi₀ hi
  rw [hu]
  refine ⟨u, rfl, ?_⟩
  have hp_eq : R.tree.uniquePath (.inl v₀) (.inl vₙ) = p := R.tree.uniquePath_eq_of_isPath hp
  have hu_supp : Sum.inl u ∈ (R.tree.uniquePath (.inl v₀) (.inl vₙ)).support :=
    hp_eq ▸ hu ▸ p.getVert_mem_support i
  have hstep : ∀ {w : V}, 0 ≤ R.tree.mult (.inl w) → R.ancestorLE (.inl u) (.inl w) →
      0 ≤ R.tree.mult (.inl u) := by
    intro w hmw huw
    rcases eq_or_ne u w with rfl | hne
    · exact hmw
    · by_contra! hlt
      exact not_lt_of_ge hmw (R.mult_lt_zero_of_lt hneg hf ⟨Sum.inl_injective.ne hne, huw⟩ hlt)
  rcases R.ancestorLE_left_or_right_of_mem_uniquePath hu_supp with h1 | h2
  · exact hstep hmv₀ h1
  · exact hstep hmvₙ h2

/-- In a decorated rooted tree with negative determinants and $f(\mathcal{A}) \subseteq \mathbb{N}$,
the subset $\{v \in \mathcal{V} \mid N_v > 0\}$ is connected. -/
theorem isConnectedSubset_mult_pos (R : RootedTree V A) (hneg : R.tree.HasNegativeDets)
    (hf : ∀ α : A, 0 ≤ R.tree.f α) :
    R.tree.IsConnectedSubset {x : V ⊕ A | ∃ v : V, x = .inl v ∧ 0 < R.tree.mult (.inl v)} := by
  rintro x₀ xₙ p hp ⟨v₀, rfl, hmv₀⟩ ⟨vₙ, rfl, hmvₙ⟩ i hi₀ hi
  obtain ⟨u, hu⟩ := R.tree.exists_inl_getVert_of_isPath hp hi₀ hi
  rw [hu]
  refine ⟨u, rfl, ?_⟩
  have hp_eq : R.tree.uniquePath (.inl v₀) (.inl vₙ) = p := R.tree.uniquePath_eq_of_isPath hp
  have hu_supp : Sum.inl u ∈ (R.tree.uniquePath (.inl v₀) (.inl vₙ)).support :=
    hp_eq ▸ hu ▸ p.getVert_mem_support i
  have hstep : ∀ {w : V}, 0 < R.tree.mult (.inl w) → R.ancestorLE (.inl u) (.inl w) →
      0 < R.tree.mult (.inl u) := by
    intro w hmw huw
    rcases eq_or_ne u w with rfl | hne
    · exact hmw
    · by_contra! hle
      exact not_le_of_gt hmw (R.mult_le_zero_of_lt hneg hf ⟨Sum.inl_injective.ne hne, huw⟩ hle)
  rcases R.ancestorLE_left_or_right_of_mem_uniquePath hu_supp with h1 | h2
  · exact hstep hmv₀ h1
  · exact hstep hmvₙ h2

end MultiplicityConsequences

end RootedTree

end Papers.arxiv_2409_11559
