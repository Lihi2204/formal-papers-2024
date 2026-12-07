module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15227.CographicTocyclotope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# The $K_4$ Tocyclotope, the Flow Space Bijection, and Stanley's Graphic Acyclotope Theorem

Formalization of the $K_4$ ($3$-permutahedron) Ehrhart example and dual-forest counterexample,
Lemma `\label{lem:flow_space}` (*Tocyclotopes and the Flow Space*), and Stanley's graphic
acyclotope Ehrhart theorem (Introduction, line 317) from Eleon Bach, Matthias Beck, and Sophie
Rehberg, *Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v2`, lines 317, 505, 516–558) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_15227.k4Graph`, `Papers.arxiv_2409_15227.k4StarGraph`,
  `Papers.arxiv_2409_15227.k4StarGraph_isTree`, `Papers.arxiv_2409_15227.k4SpanningTree`,
  `Papers.arxiv_2409_15227.k4Orientation`,
  `Papers.arxiv_2409_15227.completeGraph_four_tocyclotope_ehrCount`,
  `Papers.arxiv_2409_15227.k4_dual_forest_card_counterexample`: explicit calculation
  $\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_{K_4}^\triangle)}(t) = 16 t^3 + 15 t^2 + 6 t + 1$
  for the $3$-permutahedron and $K_4$ counterexample to the $m - k$ dual-forest size in line 505.
- `Papers.arxiv_2409_15227.cographicMatrix_col_ne_zero_of_not_isBridge`,
  `Papers.arxiv_2409_15227.cographicMatrix_bijOn_flowSpace_of_connected`,
  `Papers.arxiv_2409_15227.cographicMatrix_bijOn_flowSpace`,
  `Papers.arxiv_2409_15227.flowSpaceEquiv`: linear isomorphism from the flow space
  $\ker(\mathbf{A}_G)$ onto $\mathbb{R}^{m - n + 1}$.
- `Papers.arxiv_2409_15227.graphicAcyclotope`,
  `Papers.arxiv_2409_15227.linearIndependent_cols_simpleGraph_incidenceMatrix_iff`,
  `Papers.arxiv_2409_15227.ehrCount_graphicAcyclotope`,
  `Papers.arxiv_2409_15227.ehrCount_graphicAcyclotope_eq_of_orientation`: Stanley's graphic
  acyclotope Ehrhart theorem showing $\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_G)}(t) =
  \sum_{j=0}^{|V|-1} f_j t^j$, where $f_j$ counts edge-forests of size $j$ in $G$.

## Formalization Notes

In `\label{thm:cographicehrhart}` (`arXiv:2409.15227v2`, line 505), the prose states that $d_k$
equals the number of forests of size $m - k$ in $G^\Delta$; `k4_dual_forest_card_counterexample`
exhibits on the self-dual tetrahedron graph $K_4 \cong K_4^\Delta$ ($m = 6$, $k = 1$) that
$d_1 = 6$ equals the number of forests of size $k = 1$, whereas the number of forests of size
$m - k = 5$ in $K_4$ is $0 \neq 6$.
-/

public section

open Set Matrix
open scoped Graph Matrix

namespace Papers.arxiv_2409_15227

/-! ### 1. The $K_4$ Tocyclotope (3-Permutahedron) and Dual-Forest Erratum Counterexample -/

section CompleteGraphFour

/-- The complete graph $K_4$ on `Fin 4`. -/
abbrev k4Graph : SimpleGraph (Fin 4) := ⊤

/-- The spanning star tree at vertex `0` in $K_4$. -/
def k4StarGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Proof that `k4StarGraph` is a tree. -/
theorem k4StarGraph_isTree : k4StarGraph.IsTree := by
  refine ⟨⟨fun u v ↦ ?_⟩, SimpleGraph.isAcyclic_iff_forall_isBridge.mpr fun e he ↦ ?_⟩
  · have h0 (x : Fin 4) : k4StarGraph.Reachable 0 x :=
      if hx : 0 = x then hx ▸ SimpleGraph.Reachable.refl 0
      else SimpleGraph.Adj.reachable ⟨hx, Or.inl rfl⟩
    exact (h0 u).symm.trans (h0 v)
  · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      suffices h : ∀ b : Fin 4, 0 ≠ b → k4StarGraph.IsBridge s(0, b) by
        rcases he.2 with rfl | rfl <;> [exact h v he.1; (rw [Sym2.eq_swap]; exact h u he.1.symm)]
      intro b hab; rw [SimpleGraph.isBridge_iff]; rintro ⟨w⟩
      have hno {x y : Fin 4} (huv : (k4StarGraph.deleteEdges {s(0, b)}).Adj x y) : y ≠ b := by
        rintro rfl; have h1 := SimpleGraph.deleteEdges_adj.mp huv
        rcases h1.1.2 with rfl | rfl <;> [exact h1.2 rfl; exact hab rfl]
      have hwalk {x y : Fin 4} (p : (k4StarGraph.deleteEdges {s(0, b)}).Walk x y) :
          x ≠ b → y ≠ b := by
        induction p with
        | nil => exact id
        | @cons _ _ _ h _ ih => exact fun _ ↦ ih (hno h)
      exact hwalk w hab rfl

/-- Standard spanning tree of $K_4$ given by the star at `0`. -/
def k4SpanningTree : k4Graph.SpanningTree where
  toSimpleGraph := k4StarGraph
  le _ _ h := h.1
  isTree := k4StarGraph_isTree

/-- Standard orientation of `Graph.ofSimpleGraph k4Graph`. -/
noncomputable def k4Orientation : (Graph.ofSimpleGraph k4Graph).Orientation :=
  Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph k4Graph)

private lemma k4_edgeFinset_card : k4Graph.edgeFinset.card = 6 := by
  have heq : k4Graph.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
    ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide
  rw [heq]; decide

private lemma k4_exists_cut_of_not_connected {J : Finset (Sym2 (Fin 4))}
    (hnot : ¬ (k4Graph.deleteEdges (J : Set (Sym2 (Fin 4)))).Connected) :
    ∃ S : Finset (Fin 4), 0 < S.card ∧ S.card < 4 ∧
      S.card * (4 - S.card) ≤ J.card ∧ ∀ a ∈ S, ∀ b ∉ S, s(a, b) ∈ J := by
  classical
  let H := k4Graph.deleteEdges (J : Set (Sym2 (Fin 4)))
  obtain ⟨u, v, hnu⟩ : ∃ u v : Fin 4, ¬ H.Reachable u v := by
    by_contra hall; push Not at hall; exact hnot ⟨hall⟩
  let S : Finset (Fin 4) := Finset.univ.filter fun w : Fin 4 ↦ H.Reachable u w
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
  have hvS : v ∉ S := fun hv ↦ hnu (Finset.mem_filter.mp hv).2
  have hcross (a) (ha : a ∈ S) (b) (hb : b ∉ S) : s(a, b) ∈ J := by
    by_contra hnotJ
    have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp ha).2.trans
      (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hnotJ⟩).reachable⟩)
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
  have hSc_pos : 0 < (Finset.univ \ S).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
  have hSc_eq : (Finset.univ \ S).card = 4 - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  let f : Fin 4 × Fin 4 → Sym2 (Fin 4) := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn f (S ×ˢ (Finset.univ \ S) : Finset _) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact absurd h₁.1 h₂.2]
  have hsub : (S ×ˢ (Finset.univ \ S)).image f ⊆ J := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_product, Finset.mem_sdiff] at hab; exact hcross a hab.1 b hab.2.2
  have hprod_le : S.card * (Finset.univ \ S).card ≤ J.card := by
    rw [← Finset.card_product, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact ⟨S, hS_pos, by omega, hSc_eq ▸ hprod_le, hcross⟩

private lemma k4_connected_deleteEdges_of_card_le_two {J : Finset (Sym2 (Fin 4))}
    (hJ : J.card ≤ 2) : (k4Graph.deleteEdges (J : Set (Sym2 (Fin 4)))).Connected := by
  by_contra hnot
  obtain ⟨S, hpos, hlt, hprod, -⟩ := k4_exists_cut_of_not_connected hnot
  rcases Nat.lt_or_ge S.card 2 with h1 | h1
  · have : S.card = 1 := by omega
    rw [this] at hprod; omega
  · rcases Nat.lt_or_ge (4 - S.card) 2 with h2 | h2
    · have : S.card = 3 := by omega
      rw [this] at hprod; omega
    · have := Nat.mul_le_mul h1 h2; omega

private lemma k4_connected_deleteEdges_card_three_iff {J : Finset (Sym2 (Fin 4))}
    (hcard : J.card = 3) :
    (k4Graph.deleteEdges (J : Set (Sym2 (Fin 4)))).Connected ↔
      ∀ v : Fin 4, J ≠ k4Graph.incidenceFinset v := by
  classical
  refine ⟨fun hconn v hv ↦ ?_, fun hnotstar ↦ ?_⟩
  · subst hv
    obtain ⟨w, hw⟩ : ∃ w : Fin 4, w ≠ v := ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact hw rfl
    | @cons _ u _ hadj _ =>
      have hadj' := SimpleGraph.deleteEdges_adj.mp hadj
      exact hadj'.2 (SimpleGraph.mem_incidenceFinset.mpr
        ((SimpleGraph.mem_incidenceSet k4Graph v u).mpr hadj'.1))
  · by_contra hnot
    obtain ⟨S, hpos, hlt, hprod, hcross⟩ := k4_exists_cut_of_not_connected hnot
    have hcut {A : Finset (Fin 4)} {w : Fin 4} (hA : A = {w})
        (hcr : ∀ a ∈ A, ∀ b ∉ A, s(a, b) ∈ J) : False := by
      have hinc : k4Graph.incidenceFinset w ⊆ J := fun e he ↦ by
        rw [SimpleGraph.mem_incidenceFinset] at he
        induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mk'_mem_incidenceSet_iff] at he
          rcases he.2 with hwa | hwb
          · subst hwa; exact hcr w (hA ▸ Finset.mem_singleton_self w) b
              (fun hb ↦ he.1.ne (Finset.mem_singleton.mp (hA ▸ hb)).symm)
          · subst hwb; rw [Sym2.eq_swap]; exact hcr w (hA ▸ Finset.mem_singleton_self w) a
              (fun ha ↦ he.1.ne (Finset.mem_singleton.mp (hA ▸ ha)))
      have hinc_card : (k4Graph.incidenceFinset w).card = 3 := by fin_cases w <;> decide
      exact hnotstar w (Finset.eq_of_subset_of_card_le hinc (by omega)).symm
    have hSc : (Finset.univ \ S).card = 4 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    have hsplit : S.card = 1 ∨ (Finset.univ \ S).card = 1 := by
      rcases Nat.lt_or_ge S.card 2 with h1 | h1
      · left; omega
      · rcases Nat.lt_or_ge (4 - S.card) 2 with h2 | h2
        · right; omega
        · have := Nat.mul_le_mul h1 h2; omega
    rcases hsplit with hS1 | hSc1
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hS1; exact hcut hw hcross
    · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hSc1
      exact hcut hw fun a ha b hb ↦ by
        rw [Sym2.eq_swap]; exact hcross b (by simpa using hb) a (Finset.mem_sdiff.mp ha).2

private lemma k4_card_spanningComplement_le_two {k : ℕ} (hk : k ≤ 2) :
    (spanningComplementOfCard k4Graph k).card = Nat.choose 6 k := by
  have heq : spanningComplementOfCard k4Graph k = k4Graph.edgeFinset.powersetCard k := by
    ext J; simp only [mem_spanningComplementOfCard_iff, Finset.mem_powersetCard, Finset.subset_iff,
      SimpleGraph.mem_edgeFinset]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, h2, k4_connected_deleteEdges_of_card_le_two (h2 ▸ hk)⟩⟩
  rw [heq, Finset.card_powersetCard, k4_edgeFinset_card]

/-- **Ehrhart Polynomial of the $K_4$ Tocyclotope (3-Permutahedron)**:
$\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_{K_4}^\triangle)}(t) = 16 t^3 + 15 t^2 + 6 t + 1$. -/
theorem completeGraph_four_tocyclotope_ehrCount (t : ℕ) :
    LatticePolytope.ehrCount
        (cographicTocyclotope k4Graph k4Orientation k4SpanningTree 0) t =
      16 * t ^ 3 + 15 * t ^ 2 + 6 * t + 1 := by
  have hm6 : k4Graph.edgeSet.ncard = 6 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, k4_edgeFinset_card]
  rw [ehrCount_cographicTocyclotope k4Graph k4Orientation k4SpanningTree 0 t, hm6, Fintype.card_fin]
  have hrange : (6 : ℕ) - 4 + 2 = 4 := rfl
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : (spanningComplementOfCard k4Graph 0).card = 1 := by
    rw [k4_card_spanningComplement_le_two (by omega)]; decide
  have h1 : (spanningComplementOfCard k4Graph 1).card = 6 := by
    rw [k4_card_spanningComplement_le_two (by omega)]; decide
  have h2 : (spanningComplementOfCard k4Graph 2).card = 15 := by
    rw [k4_card_spanningComplement_le_two (by omega)]; decide
  have h3 : (spanningComplementOfCard k4Graph 3).card = 16 := by
    classical
    let stars : Finset (Finset (Sym2 (Fin 4))) :=
      Finset.univ.image (fun v ↦ k4Graph.incidenceFinset v)
    have hsub : stars ⊆ k4Graph.edgeFinset.powersetCard 3 := fun J hJ ↦ by
      rcases Finset.mem_image.mp hJ with ⟨v, _, rfl⟩
      exact Finset.mem_powersetCard.mpr ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.incidenceSet_subset k4Graph v (SimpleGraph.mem_incidenceFinset.mp he)),
        by fin_cases v <;> decide⟩
    have hstars_card : stars.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> first | rfl | exact absurd huv (by decide)),
        Finset.card_univ, Fintype.card_fin]
    have heq : spanningComplementOfCard k4Graph 3 = k4Graph.edgeFinset.powersetCard 3 \ stars := by
      ext J; simp only [mem_spanningComplementOfCard_iff, Finset.mem_sdiff, Finset.mem_powersetCard,
        Finset.subset_iff, SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and,
        not_exists, stars]
      exact ⟨fun ⟨hJG, hJ3, hconn⟩ ↦ ⟨⟨hJG, hJ3⟩, fun v hv ↦
        (k4_connected_deleteEdges_card_three_iff hJ3).mp hconn v hv.symm⟩,
        fun ⟨⟨hJG, hJ3⟩, hnv⟩ ↦ ⟨hJG, hJ3,
          (k4_connected_deleteEdges_card_three_iff hJ3).mpr fun v hv ↦ hnv v hv.symm⟩⟩
    rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, k4_edgeFinset_card,
      hstars_card]; decide
  rw [h0, h1, h2, h3]; ring

/-- Counterexample on the self-dual tetrahedron graph $K_4$ ($m = 6$ edges): at $k = 1$,
`k4Graph` has $6$ spanning-set complements of size $1$ and $6$ forests of size $1$, whereas the
number of forests of size $6 - 1 = 5$ in $K_4$ is $0 \neq 6$. -/
theorem k4_dual_forest_card_counterexample :
    k4Graph.edgeSet.ncard = 6 ∧
      (spanningComplementOfCard k4Graph 1).card = 6 ∧
      (forestSubsetsOfCard k4Graph (6 - 1)).card = 0 ∧
      (spanningComplementOfCard k4Graph 1).card ≠
        (forestSubsetsOfCard k4Graph (6 - 1)).card ∧
      (forestSubsetsOfCard k4Graph 1).card = 6 := by
  classical
  have hm : k4Graph.edgeSet.ncard = 6 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, k4_edgeFinset_card]
  have hd1 : (spanningComplementOfCard k4Graph 1).card = 6 := by
    rw [k4_card_spanningComplement_le_two (by omega)]; decide
  have hf5 : (forestSubsetsOfCard k4Graph (6 - 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro F hF; obtain ⟨hFG, hcard, hacyc⟩ := (mem_forestSubsetsOfCard_iff k4Graph).mp hF
    let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 4)))
    have hFsub : F ⊆ k4Graph.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hFG he)
    let D : Finset (Sym2 (Fin 4)) := k4Graph.edgeFinset \ F
    have hH_eq : H = k4Graph.deleteEdges (D : Set (Sym2 (Fin 4))) := by
      ext u v; simp only [H, D, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, ne_eq,
        SimpleGraph.deleteEdges_adj, Finset.coe_sdiff, Set.mem_sdiff, SimpleGraph.coe_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact ⟨fun ⟨h, hne⟩ ↦ ⟨hne, fun ⟨_, hnF⟩ ↦ hnF h⟩,
        fun ⟨hne, hnot⟩ ↦ ⟨by by_contra hnF; exact hnot ⟨hne, hnF⟩, hne⟩⟩
    have hH_conn : H.Connected := hH_eq ▸ k4_connected_deleteEdges_of_card_le_two (by
      rw [Finset.card_sdiff_of_subset hFsub, k4_edgeFinset_card, hcard]; omega)
    have hH_edges : H.edgeFinset = F := by
      ext e; simp only [H, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, k4Graph.not_isDiag_of_mem_edgeSet (hFG h)⟩⟩
    have htree_card := SimpleGraph.IsTree.card_edgeFinset ⟨hH_conn, hacyc⟩
    rw [hH_edges, hcard, Fintype.card_fin] at htree_card; omega
  have hf1 : (forestSubsetsOfCard k4Graph 1).card = 6 := by
    have heq : forestSubsetsOfCard k4Graph 1 = k4Graph.edgeFinset.powersetCard 1 := by
      ext F; simp only [mem_forestSubsetsOfCard_iff, Finset.mem_powersetCard, Finset.subset_iff,
        SimpleGraph.mem_edgeFinset]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hFG, hcard⟩ ↦ ⟨hFG, hcard, ?_⟩⟩
      obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
      intro e he; induction e using Sym2.ind with | _ u v =>
        have hadj := (SimpleGraph.mem_edgeSet _).mp he
        rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩; cases p with
        | nil => exact hadj.ne rfl
        | @cons _ w _ hstep _ =>
          obtain ⟨hw, hne⟩ := SimpleGraph.deleteEdges_adj.mp hstep
          have h1 : s(u, v) = e₀ :=
            Finset.mem_singleton.mp ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
          have h2 : s(u, w) = e₀ :=
            Finset.mem_singleton.mp ((SimpleGraph.fromEdgeSet_adj _).mp hw).1
          exact hne (Set.mem_singleton_iff.mpr (h2.trans h1.symm))
    rw [heq, Finset.card_powersetCard, k4_edgeFinset_card]; decide
  exact ⟨hm, hd1, hf5, by omega, hf1⟩

end CompleteGraphFour

/-! ### 2. The Flow Space Bijection -/

section FlowSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If an edge of `G` is not a bridge, its column in `cographicMatrix` is nonzero. -/
theorem cographicMatrix_col_ne_zero_of_not_isBridge (G : SimpleGraph V)
    (hG : G.Connected) (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V)
    (c : NonTreeEdge G T ⊕ TreeEdge G T)
    (hnb : ¬ G.IsBridge (edgePartitionEquiv G T c).1) :
    (cographicMatrix G o T v₀).col c ≠ 0 := by
  have hdel := hG.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hli := (linearIndependent_cols_cographicMatrix_iff G o T v₀ {c}).mpr
    (by simpa [Set.image_singleton] using hdel)
  intro hz; apply LinearIndepOn.ne_zero hli (Set.mem_singleton c)
  ext r; exact by simpa [Matrix.col_apply] using congrFun hz r

/-- On any finite connected simple graph `G`, `(cographicMatrixOnEdges G o T v₀).map Int.cast`
maps the flow space `ker (o.incidenceMatrix ℝ).mulVecLin` bijectively onto `NonTreeEdge G T → ℝ`.
-/
theorem cographicMatrix_bijOn_flowSpace_of_connected (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Set.BijOn ((cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → ℝ)).mulVecLin
      (LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin) Set.univ := by
  classical
  let _ : Fintype (NonTreeEdge G T) := Fintype.ofFinite _
  let A_G := o.incidenceMatrix ℝ
  let C_R := (cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → ℝ)
  have hAC : A_G * C_Rᵀ = 0 := by
    have h0 := congrArg (Matrix.map · (Int.castRingHom ℝ))
      (incidenceMatrix_mul_cographicMatrixOnEdges_transpose G o T v₀)
    have ht : (cographicMatrixOnEdges G o T v₀)ᵀ.map (Int.castRingHom ℝ) = C_Rᵀ := rfl
    rw [Matrix.map_mul, o.map_incidenceMatrix (Int.castRingHom ℝ), ht] at h0
    simpa using h0
  have hx_eq {x : E(Graph.ofSimpleGraph G) → ℝ} (hx : A_G *ᵥ x = 0) :
      C_Rᵀ *ᵥ (fun r ↦ x r.1) = x := by
    let M : Matrix E(Graph.ofSimpleGraph G) Unit ℝ := Matrix.of fun e _ ↦ x e
    have hM : A_G * M = 0 := by
      ext v _; simpa [M, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hx v
    have hmul := cographicMatrixOnEdges_transpose_mul_submatrix G o T v₀ hM
    ext e; simpa [C_R, M, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (congrFun hmul e) ()
  let φ : LinearMap.ker A_G.mulVecLin →ₗ[ℝ] (NonTreeEdge G T → ℝ) :=
    C_R.mulVecLin.comp (LinearMap.ker A_G.mulVecLin).subtype
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; rintro ⟨x, hx⟩ hφx; ext e
    have hx' : C_Rᵀ *ᵥ (fun r ↦ x r.1) = x := hx_eq (LinearMap.mem_ker.mp hx)
    have hCx : C_R *ᵥ x = 0 := hφx
    have hdot : x ⬝ᵥ x = 0 := by
      calc x ⬝ᵥ x = x ⬝ᵥ (C_Rᵀ *ᵥ fun r ↦ x r.1) := by nth_rw 2 [← hx']
        _ = (C_R *ᵥ x) ⬝ᵥ fun r ↦ x r.1 := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = 0 := by rw [hCx, zero_dotProduct]
    have hsq : ∑ e' : E(Graph.ofSimpleGraph G), (x e') ^ 2 = 0 := by
      simpa [dotProduct, sq] using hdot
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq e
      (Finset.mem_univ e))
  let ψ : (NonTreeEdge G T → ℝ) ≃ₗ[ℝ] LinearMap.ker A_G.mulVecLin :=
    { toFun := fun y ↦ ⟨C_Rᵀ *ᵥ y, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hAC,
          Matrix.zero_mulVec]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Matrix.mulVec_smul _ _ _)
      invFun := fun x r ↦ x.1 r.1
      left_inv := fun y ↦ by
        ext r; simp [C_R, Matrix.mulVec, dotProduct, cographicMatrixOnEdges_apply_inl]
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hx_eq (LinearMap.mem_ker.mp hx)) }
  have hφ_bij : Function.Bijective φ :=
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ψ.symm.finrank_eq).mp hφ_inj⟩
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun x₁ hx₁ x₂ hx₂ heq ↦
    congrArg Subtype.val (hφ_bij.1 (a₁ := ⟨x₁, hx₁⟩) (a₂ := ⟨x₂, hx₂⟩) heq), fun y _ ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hφ_bij.2 y; exact ⟨x, hx, rfl⟩

/-- **Flow Space Bijection**: for any finite, connected, bridgeless
simple graph $G$, `(cographicMatrixOnEdges G o T v₀).map Int.cast` maps the flow space
$\ker(\mathbf{A}_G)$ bijectively onto $\mathbb{R}^{m - n + 1}$, and every column of
$\mathbf{A}_G^\triangle$ is nonzero. -/
theorem cographicMatrix_bijOn_flowSpace (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)]
    (hG : G.Connected) (hbridge : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    Set.BijOn ((cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → ℝ)).mulVecLin
         (LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin) Set.univ ∧
      ∀ e : E(Graph.ofSimpleGraph G), (cographicMatrixOnEdges G o T v₀).col e ≠ 0 := by
  refine ⟨cographicMatrix_bijOn_flowSpace_of_connected G o T v₀, fun e he0 ↦ ?_⟩
  let c := (edgePartitionEquiv G T).symm e
  have hnb : ¬ G.IsBridge (edgePartitionEquiv G T c).1 :=
    hbridge _ (by simpa [c, Graph.edgeSet_ofSimpleGraph] using e.2)
  apply cographicMatrix_col_ne_zero_of_not_isBridge G hG o T v₀ c hnb
  ext r; simpa [cographicMatrixOnEdges_def, c] using congrFun he0 r

/-- Packaged `ℝ`-linear equivalence between the flow space `ker (o.incidenceMatrix ℝ).mulVecLin`
and `NonTreeEdge G T → ℝ` induced by `cographicMatrixOnEdges G o T v₀`. -/
noncomputable def flowSpaceEquiv (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (T : G.SpanningTree) (v₀ : V) :
    LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin ≃ₗ[ℝ] (NonTreeEdge G T → ℝ) :=
  let φ : LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin →ₗ[ℝ] (NonTreeEdge G T → ℝ) :=
    ((cographicMatrixOnEdges G o T v₀).map (Int.cast : ℤ → ℝ)).mulVecLin.comp
      (LinearMap.ker (o.incidenceMatrix ℝ).mulVecLin).subtype
  have hbij := cographicMatrix_bijOn_flowSpace_of_connected G o T v₀
  LinearEquiv.ofBijective φ
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ heq ↦ Subtype.ext (hbij.injOn hx hy heq),
      fun y ↦ by obtain ⟨x, hx, rfl⟩ := hbij.2.2 (Set.mem_univ y); exact ⟨⟨x, hx⟩, rfl⟩⟩

end FlowSpace

/-! ### 3. Stanley's Graphic Acyclotope Theorem (`arXiv:2409.15227v2`, Introduction line 317) -/

section GraphicAcyclotope

/-- The graphic acyclotope $\mathcal{Z}(\mathbf{A}_G) \subseteq \mathbb{R}^{V(G)}$ generated by the
columns of the oriented vertex--edge incidence matrix `o.incidenceMatrix ℤ`. -/
noncomputable def graphicAcyclotope {V : Type*} (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)] (o : (Graph.ofSimpleGraph G).Orientation) :
    Set (V(Graph.ofSimpleGraph G) → ℝ) :=
  Matrix.zonotope ((o.incidenceMatrix ℤ).map Int.cast)

/-- Definitional unfolding of `graphicAcyclotope`. -/
theorem graphicAcyclotope_def {V : Type*} (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)] (o : (Graph.ofSimpleGraph G).Orientation) :
    graphicAcyclotope G o = Matrix.zonotope ((o.incidenceMatrix ℤ).map Int.cast) := by rfl

private lemma walk_exists_incidence_combination {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (S : Set E(Graph.ofSimpleGraph G))
    (e₀ : E(Graph.ofSimpleGraph G)) {a b : V}
    (p : ((SimpleGraph.fromEdgeSet (Subtype.val '' S)).deleteEdges {e₀.1}).Walk a b) :
    ∃ y : E(Graph.ofSimpleGraph G) → ℝ, (∀ e ∉ S, y e = 0) ∧ y e₀ = 0 ∧
      ∀ w : V(Graph.ofSimpleGraph G), (o.incidenceMatrix ℝ *ᵥ y) w =
        (if w.1 = a then 1 else 0) - (if w.1 = b then 1 else 0) := by
  classical
  induction p with
  | nil => exact ⟨0, fun _ _ ↦ rfl, rfl, fun w ↦ by simp⟩
  | @cons x u b hxu _ ih =>
    obtain ⟨yq, hyq_supp, hyq_e₀, hyq_mul⟩ := ih
    obtain ⟨hxuH, hxu_ne⟩ := SimpleGraph.deleteEdges_adj.mp hxu
    obtain ⟨⟨e₁, he₁S, he₁_eq⟩, hxu_neq⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hxuH
    have he₁_ne : e₁ ≠ e₀ :=
      fun h ↦ hxu_ne (Set.mem_singleton_iff.mpr (he₁_eq.symm.trans (h ▸ rfl)))
    have hlink_xu : (Graph.ofSimpleGraph G).IsLink e₁.1 x u :=
      (Graph.ofSimpleGraph_isLink G e₁.1 x u).mpr ⟨he₁_eq, e₁.2⟩
    let s : ℝ := if (o.tail e₁).1 = x then 1 else -1
    refine ⟨yq + Pi.single e₁ s, fun e he ↦ ?_, ?_, fun w ↦ ?_⟩
    · simp [hyq_supp e he, Pi.single_eq_of_ne (fun h : e = e₁ ↦ he (h ▸ he₁S))]
    · simp [hyq_e₀, Pi.single_eq_of_ne he₁_ne.symm]
    · have hsingle : (o.incidenceMatrix ℝ *ᵥ Pi.single e₁ s) w = o.incidenceMatrix ℝ w e₁ * s := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e₁
          (fun e _ he ↦ by simp [Pi.single_eq_of_ne he])
          (fun h ↦ (h (Finset.mem_univ e₁)).elim), Pi.single_eq_same]
      have hstep : o.incidenceMatrix ℝ w e₁ * s =
          (if w.1 = x then 1 else 0) - (if w.1 = u then 1 else 0) := by
        rw [o.incidenceMatrix_apply]
        rcases hlink_xu.eq_and_eq_or_eq_and_eq (o.isLink e₁) with ⟨hx_tl, hu_hd⟩ | ⟨hx_hd, hu_tl⟩
        · have htl : (o.tail e₁ = w) ↔ w.1 = x :=
            ⟨fun h ↦ h ▸ hx_tl.symm, fun h ↦ Subtype.ext (hx_tl.symm.trans h.symm)⟩
          have hhd : (o.head e₁ = w) ↔ w.1 = u :=
            ⟨fun h ↦ h ▸ hu_hd.symm, fun h ↦ Subtype.ext (hu_hd.symm.trans h.symm)⟩
          simp only [s, hx_tl.symm, ↓reduceIte, mul_one, if_congr htl rfl rfl, if_congr hhd rfl rfl]
        · have hne_tl : (o.tail e₁).1 ≠ x := hu_tl ▸ hxu_neq.symm
          have htl : (o.tail e₁ = w) ↔ w.1 = u :=
            ⟨fun h ↦ h ▸ hu_tl.symm, fun h ↦ Subtype.ext (hu_tl.symm.trans h.symm)⟩
          have hhd : (o.head e₁ = w) ↔ w.1 = x :=
            ⟨fun h ↦ h ▸ hx_hd.symm, fun h ↦ Subtype.ext (hx_hd.symm.trans h.symm)⟩
          simp only [s, hne_tl, ↓reduceIte, if_congr htl rfl rfl, if_congr hhd rfl rfl]
          ring
      rw [Matrix.mulVec_add, Pi.add_apply, hyq_mul w, hsingle, hstep]; ring

/-- **Graphic Independence Criterion**: a subset `S` of columns of `o.incidenceMatrix ℝ` is
`ℝ`-linearly independent if and only if the corresponding edge subset forms a forest in `G`. -/
theorem linearIndependent_cols_simpleGraph_incidenceMatrix_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) [Finite E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (S : Set E(Graph.ofSimpleGraph G)) :
    LinearIndepOn ℝ (o.incidenceMatrix ℝ).col S ↔
      (SimpleGraph.fromEdgeSet (Subtype.val '' S)).IsAcyclic := by
  classical
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let _ : Fintype V(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let J : Set (Sym2 V) := Subtype.val '' S
  let H := SimpleGraph.fromEdgeSet J
  rw [linearIndepOn_col_iff_mulVec_eq_zero, SimpleGraph.isAcyclic_iff_forall_isBridge]
  refine ⟨fun hker e_sym heH ↦ ?_, fun hbridge x hx_supp hx_ker ↦ funext fun e₀ ↦ ?_⟩
  · rw [SimpleGraph.edgeSet_fromEdgeSet] at heH
    obtain ⟨⟨e₀, he₀S, rfl⟩, -⟩ := heH
    have hlink₀ := (Graph.ofSimpleGraph_isLink G e₀.1 _ _).mp (o.isLink e₀)
    rw [hlink₀.1, SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    rw [← hlink₀.1] at p
    obtain ⟨yq, hyq_supp, hyq_e₀, hyq_mul⟩ := walk_exists_incidence_combination G o S e₀ p
    let x : E(Graph.ofSimpleGraph G) → ℝ := yq - Pi.single e₀ 1
    have hx_supp : ∀ e ∉ S, x e = 0 := fun e he ↦ by
      simp [x, hyq_supp e he, Pi.single_eq_of_ne (fun h : e = e₀ ↦ he (h ▸ he₀S))]
    have hx_ker : o.incidenceMatrix ℝ *ᵥ x = 0 := funext fun w ↦ by
      have hsingle : (o.incidenceMatrix ℝ *ᵥ Pi.single e₀ 1) w = o.incidenceMatrix ℝ w e₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e₀
          (fun e _ he ↦ by simp [Pi.single_eq_of_ne he])
          (fun h ↦ (h (Finset.mem_univ e₀)).elim), Pi.single_eq_same, mul_one]
      have htl : (o.tail e₀ = w) ↔ w.1 = (o.tail e₀).1 := Subtype.ext_iff.trans eq_comm
      have hhd : (o.head e₀ = w) ↔ w.1 = (o.head e₀).1 := Subtype.ext_iff.trans eq_comm
      rw [Matrix.mulVec_sub, Pi.sub_apply, hyq_mul w, hsingle, o.incidenceMatrix_apply,
        if_congr htl rfl rfl, if_congr hhd rfl rfl, sub_self, Pi.zero_apply]
    have hx0 := congrFun (hker x hx_supp hx_ker) e₀
    simp [x, hyq_e₀] at hx0
  · by_cases he₀S : e₀ ∈ S
    · have he₀H : e₀.1 ∈ H.edgeSet := by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨⟨e₀, he₀S, rfl⟩, G.not_isDiag_of_mem_edgeSet e₀.2⟩
      have hlink₀ := (Graph.ofSimpleGraph_isLink G e₀.1 _ _).mp (o.isLink e₀)
      have hbr := hbridge he₀H
      rw [hlink₀.1, SimpleGraph.isBridge_iff, ← hlink₀.1] at hbr
      let f : V(Graph.ofSimpleGraph G) → ℝ :=
        fun w ↦ if (H.deleteEdges {e₀.1}).Reachable (o.tail e₀).1 w.1 then 1 else 0
      have hdot : (f ᵥ* o.incidenceMatrix ℝ) ⬝ᵥ x = 0 := by
        rw [← Matrix.dotProduct_mulVec, hx_ker, dotProduct_zero]
      rw [dotProduct, Finset.sum_eq_single e₀
        (fun e _ he_ne ↦ by
          by_cases heS : e ∈ S
          · have hlink := (Graph.ofSimpleGraph_isLink G e.1 _ _).mp (o.isLink e)
            have he_neq : e.1 ≠ e₀.1 := fun h ↦ he_ne (Subtype.ext h)
            have hadj : (H.deleteEdges {e₀.1}).Adj (o.tail e).1 (o.head e).1 :=
              SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.fromEdgeSet_adj _).mpr
                ⟨hlink.1 ▸ ⟨e, heS, rfl⟩, (G.mem_edgeSet.mp (hlink.1 ▸ e.2)).ne⟩,
                fun hmem ↦ he_neq (hlink.1.trans (Set.mem_singleton_iff.mp hmem))⟩
            have hf_eq : f (o.tail e) = f (o.head e) :=
              if_congr ⟨fun hr ↦ hr.trans hadj.reachable,
                fun hr ↦ hr.trans hadj.symm.reachable⟩ rfl rfl
            rw [o.vecMul_incidenceMatrix_apply, hf_eq, sub_self, zero_mul]
          · rw [hx_supp e heS, mul_zero])
        (fun h ↦ (h (Finset.mem_univ e₀)).elim), o.vecMul_incidenceMatrix_apply] at hdot
      have hft : f (o.tail e₀) = 1 := by simp [f]
      have hfh : f (o.head e₀) = 0 := by
        dsimp only [f]
        split_ifs with hr
        · exact False.elim (hbr hr)
        · rfl
      rw [hft, hfh, sub_zero, one_mul] at hdot
      exact hdot
    · exact hx_supp e₀ he₀S

private lemma card_forest_le_card_pred {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Finite E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) {F : Finset (Sym2 V)}
    (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hacyc : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    F.card ≤ Fintype.card V - 1 := by
  classical
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let root : V(Graph.ofSimpleGraph G) := ⟨v₀, Set.mem_univ v₀⟩
    let S : Set E(Graph.ofSimpleGraph G) := {e | e.1 ∈ F}
    have hJS : Subtype.val '' S = (F : Set (Sym2 V)) := by
      ext e; simp only [Set.mem_image, S, Set.mem_ofPred_eq, Finset.mem_coe]
      exact ⟨fun ⟨e', he', hval⟩ ↦ hval ▸ he', fun he ↦ ⟨⟨e, hFG he⟩, he, rfl⟩⟩
    have hli : LinearIndepOn ℝ (o.incidenceMatrix ℝ).col S :=
      (linearIndependent_cols_simpleGraph_incidenceMatrix_iff G o S).mpr (hJS ▸ hacyc)
    have hli_red : LinearIndepOn ℝ (o.reducedIncidenceMatrix root ℝ).col S := by
      rw [linearIndepOn_col_iff_mulVec_eq_zero] at hli ⊢
      intro x hx_supp hx_red
      refine hli x hx_supp (funext fun w ↦ ?_)
      by_cases hw : w = root
      · subst hw
        have hsum : ∑ u : V(Graph.ofSimpleGraph G), (o.incidenceMatrix ℝ *ᵥ x) u = 0 := by
          simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun e _ ↦ by
            rw [← Finset.sum_mul, o.sum_incidenceMatrix_col, zero_mul]
        have herase : ∑ u ∈ Finset.univ.erase root, (o.incidenceMatrix ℝ *ᵥ x) u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            simpa [Matrix.mulVec, dotProduct, Graph.Orientation.reducedIncidenceMatrix_apply] using
              congrFun hx_red ⟨u, (Finset.mem_erase.mp hu).1⟩
        rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ root), herase, add_zero] at hsum
      · simpa [Matrix.mulVec, dotProduct, Graph.Orientation.reducedIncidenceMatrix_apply] using
          congrFun hx_red ⟨w, hw⟩
    let _ : Fintype S := Fintype.ofFinite S
    have hcard_le := hli_red.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard_le
    have hcardV : Fintype.card V(Graph.ofSimpleGraph G) = Fintype.card V :=
      Fintype.card_congr (Equiv.Set.univ V)
    have hcardS : Fintype.card S = F.card :=
      (Fintype.card_congr
        { toFun := fun (e : S) ↦ (⟨e.1.1, e.2⟩ : ↥F)
          invFun := fun (e : ↥F) ↦ (⟨⟨e.1, hFG e.2⟩, e.2⟩ : S)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }).trans (Fintype.card_coe F)
    omega
  · rw [not_nonempty_iff] at hV
    have hF0 : F = ∅ := Finset.eq_empty_of_isEmpty F
    simp [hF0]

/-- Tight-degree form of Stanley's graphic acyclotope Ehrhart theorem holding for arbitrary finite
vertex types `V` (including `V = ∅`). -/
theorem ehrCount_graphicAcyclotope_tight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (t : ℕ) :
    LatticePolytope.ehrCount (graphicAcyclotope G o) t =
      ∑ j ∈ Finset.range (Fintype.card V - 1 + 1), (forestSubsetsOfCard G j).card * t ^ j := by
  classical
  let n := Fintype.card V(Graph.ofSimpleGraph G)
  let m := Fintype.card E(Graph.ofSimpleGraph G)
  let eRow : V(Graph.ofSimpleGraph G) ≃ Fin n := Fintype.equivFin _
  let eCol : E(Graph.ofSimpleGraph G) ≃ Fin m := Fintype.equivFin _
  let A := (o.incidenceMatrix ℤ).reindex eRow eCol
  let toEdge : Fin m → Sym2 V := fun j ↦ (eCol.symm j).1
  have htoEdge_inj : Function.Injective toEdge := fun _ _ h ↦
    eCol.symm.injective (Subtype.ext h)
  have hmem_indep (F : Finset (Fin m)) :
      F ∈ A.indepColSubsets ↔
        (SimpleGraph.fromEdgeSet
          ((F.image toEdge : Finset (Sym2 V)) : Set (Sym2 V))).IsAcyclic := by
    let S : Set E(Graph.ofSimpleGraph G) := eCol.symm '' (F : Set (Fin m))
    have hJS : ((F.image toEdge : Finset (Sym2 V)) : Set (Sym2 V)) = Subtype.val '' S := by
      ext e; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, S, toEdge]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ ⟨eCol.symm j, ⟨j, hj, rfl⟩, hje⟩,
        fun ⟨c, ⟨j, hj, hje⟩, hce⟩ ↦ ⟨j, hj, hje ▸ hce⟩⟩
    let eFS : F ≃ S :=
      { toFun := fun j ↦ ⟨eCol.symm j.1, j.1, j.2, rfl⟩
        invFun := fun c ↦ ⟨eCol c.1, by
          rcases c.2 with ⟨j, hj, hje⟩
          exact (by rw [← hje, Equiv.apply_symm_apply] : eCol c.1 = j) ▸ hj⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.apply_symm_apply _ _)
        right_inv := fun _ ↦ Subtype.ext (Equiv.symm_apply_apply _ _) }
    let fLin : (V(Graph.ofSimpleGraph G) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ eRow.symm
    have hmap : (o.incidenceMatrix ℤ).map (Int.cast : ℤ → ℝ) = o.incidenceMatrix ℝ :=
      o.map_incidenceMatrix (Int.castRingHom ℝ)
    have hcomp : (fun j : F ↦ fun i : Fin n ↦ (A i j.1 : ℝ)) = fLin.toLinearMap ∘
        fun j : F ↦ fun v : V(Graph.ofSimpleGraph G) ↦
          o.incidenceMatrix ℝ v (eCol.symm j.1) := by
      ext j i; simp [A, fLin, ← hmap]
    rw [Matrix.mem_indepColSubsets_iff, hJS,
      ← linearIndependent_cols_simpleGraph_incidenceMatrix_iff G o S,
      LinearIndepOn, ← linearIndependent_equiv eFS]
    change LinearIndependent ℝ (fun j : F ↦ fun i : Fin n ↦ (A i j.1 : ℝ)) ↔
      LinearIndependent ℝ ((fun c : S ↦ (o.incidenceMatrix ℝ).col c.1) ∘ eFS)
    rw [hcomp, fLin.toLinearMap.linearIndependent_iff fLin.ker]; rfl
  rw [graphicAcyclotope_def, ehrCount_zonotope_reindex eRow eCol (o.incidenceMatrix ℤ) t]
  change LatticePolytope.ehrCount (Matrix.zonotope (A.map Int.cast)) t = _
  rw [LatticePolytope.ehrCount_zonotope_eq_sum]
  have hTU : A.IsTotallyUnimodular := (isTotallyUnimodular_incidenceMatrix G o).reindex eRow eCol
  have hsum1 : (∑ F ∈ A.indepColSubsets, A.submatrixMinorGcd F * t ^ F.card) =
      ∑ F ∈ A.indepColSubsets, t ^ F.card := Finset.sum_congr rfl fun F hF ↦ by
    rw [submatrixMinorGcd_eq_one_of_isTotallyUnimodular hTU hF, one_mul]
  rw [hsum1]
  let allForests : Finset (Finset (Sym2 V)) := Finset.univ.filter fun J : Finset (Sym2 V) ↦
    (J : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (J : Set (Sym2 V))).IsAcyclic
  have hsum2 : (∑ F ∈ A.indepColSubsets, t ^ F.card) = ∑ J ∈ allForests, t ^ J.card := by
    refine Finset.sum_bij (fun F _ ↦ F.image toEdge) ?_
      (fun _ _ _ _ h ↦ Finset.image_injective htoEdge_inj h) ?_
      (fun F _ ↦ by rw [Finset.card_image_of_injective F htoEdge_inj])
    · intro F hF
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_, (hmem_indep F).mp hF⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨j, _, rfl⟩
      exact (eCol.symm j).2
    · intro J hJ; obtain ⟨_, hJG, hacyc⟩ := Finset.mem_filter.mp hJ
      let F : Finset (Fin m) := Finset.univ.filter fun j ↦ toEdge j ∈ J
      have hFJ : F.image toEdge = J := by
        ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, F]
        refine ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun he ↦ ?_⟩
        let j : Fin m := eCol ⟨e, hJG he⟩
        exact ⟨j, by simpa [toEdge, j] using he, by simp [toEdge, j]⟩
      exact ⟨F, (hmem_indep F).mpr (by rwa [hFJ]), hFJ⟩
  rw [hsum2]
  have hmaps : ∀ J ∈ allForests, J.card ∈ Finset.range (Fintype.card V - 1 + 1) := fun J hJ ↦ by
    obtain ⟨_, hJG, hacyc⟩ := Finset.mem_filter.mp hJ
    have hle := card_forest_le_card_pred G o hJG hacyc
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun J ↦ t ^ J.card)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : allForests.filter (fun J ↦ J.card = j) = forestSubsetsOfCard G j := by
    ext J; simp only [allForests, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_forestSubsetsOfCard_iff]; tauto
  rw [hfilt, Finset.sum_congr rfl (fun J hJ ↦ by rw [((mem_forestSubsetsOfCard_iff G).mp hJ).2.1]),
    Finset.sum_const, smul_eq_mul]

/-- **Stanley's Graphic Acyclotope Ehrhart Theorem** (`arXiv:2409.15227v2`, Introduction line 317):
for any finite nonempty simple graph $G = (V, E)$ and orientation $o$, the Ehrhart polynomial of
the graphic acyclotope $\mathcal{Z}(\mathbf{A}_G)$ equals $\sum_{j=0}^{|V|-1} f_j t^j$, where $f_j$
is the number of edge-forests in $G$ with $j$ edges. -/
theorem ehrCount_graphicAcyclotope {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o : (Graph.ofSimpleGraph G).Orientation) (t : ℕ) :
    LatticePolytope.ehrCount (graphicAcyclotope G o) t =
      ∑ j ∈ Finset.range (Fintype.card V), (forestSubsetsOfCard G j).card * t ^ j := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [ehrCount_graphicAcyclotope_tight G o t, Nat.sub_add_cancel hpos]

/-- The Ehrhart polynomial of the graphic acyclotope $\mathcal{Z}(\mathbf{A}_G)$ is independent of
the chosen orientation `o` of `G`. -/
theorem ehrCount_graphicAcyclotope_eq_of_orientation {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype E(Graph.ofSimpleGraph G)]
    (o₁ o₂ : (Graph.ofSimpleGraph G).Orientation) (t : ℕ) :
    LatticePolytope.ehrCount (graphicAcyclotope G o₁) t =
      LatticePolytope.ehrCount (graphicAcyclotope G o₂) t := by
  classical
  let _ := Fintype.ofFinite V
  rw [ehrCount_graphicAcyclotope_tight G o₁ t, ehrCount_graphicAcyclotope_tight G o₂ t]

end GraphicAcyclotope

end Papers.arxiv_2409_15227
