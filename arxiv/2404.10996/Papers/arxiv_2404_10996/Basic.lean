module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Foundational Definitions and $\tilde{\mathcal{G}}_3$ Infrastructure for $\{C_3, C_4\}$-Free Graphs

This module develops the foundational graph-theoretic predicates, minimum-degree and tree
containment lemmas, and isomorphism-class finiteness infrastructure for the formalization of Egawa
and Furuya, *Forbidden subgraphs generating a finite set of graphs with minimum degree three and
large girth* (`arXiv:2404.10996`), on `SimpleGraph` carriers under standard Lean axioms:

- **$\{C_3, C_4\}$-freeness and girth at least five**: `IsC3C4Free`, its equivalences with
  `(5 : ℕ∞) ≤ G.egirth`, triangle-freeness plus subsingleton common neighborhoods, independent
  neighborhoods, and explicit 3-cycle/4-cycle adjacency exclusions, together with induced-subgraph
  hereditarity and common-neighbor cardinality bounds (`IsC3C4Free.ncard_neighborSet_inter_le_one`).
- **Minimum degree helpers and tree containment**: equivalences between minimum degree bounds and
  pointwise `degree` / `neighborSet` cardinalities, distinct neighbor extraction from lower bounds
  on `(G.neighborSet u).ncard` and `G.minDegree`, and the equivalence between subgraph containment
  `T₁ ⊑ T₂` and induced subgraph containment `T₁ ⊴ T₂` when `T₁` is connected and `T₂` is acyclic.
- **The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ and finiteness up to isomorphism**:
  `IsInG3Tilde`, the vertex count `finGraphIsoOrder` on `SimpleGraph.FinGraphIso`, the class
  set `g3TildeClasses`, the finiteness predicate `IsG3TildeFinite`, its characterizations via
  uniform vertex-count bounds (`isG3TildeFinite_iff_exists_card_bound` and
  `isG3TildeFinite_iff_exists_fin_bound`), and monotonicity under induced subgraph containment.

## Main declarations

- `IsC3C4Free`, `isC3C4Free_iff_five_le_egirth`,
  `isC3C4Free_iff_cliqueFree_and_subsingleton_inter`,
  `isC3C4Free_iff_isIndepSet_neighborSet_and_subsingleton_inter`, `isC3C4Free_iff_forall_adj`,
  `isC3C4Free_iff_of_iso`, `isC3C4Free_of_isContained`, `isC3C4Free_of_isIndContained`,
  `IsC3C4Free.ncard_neighborSet_inter_le_one`.
- `le_minDegree_iff`, `le_minDegree_iff_ncard_neighborSet`, `three_le_ncard_neighborSet_iff_degree`,
  `three_le_minDegree_iff`, `three_le_minDegree_iff_ncard_neighborSet`,
  `three_le_ncard_neighborSet_of_minDegree`, `exists_adj_ne_of_two_le_ncard`,
  `exists_adj_ne_ne_of_three_le_ncard`, `exists_two_adj_ne_of_three_le_ncard`,
  `exists_adj_ne_of_two_le_minDegree`, `exists_adj_ne_ne_of_three_le_minDegree`,
  `exists_two_adj_ne_of_three_le_minDegree`.
- `isIndContained_of_isContained_of_isAcyclic`,
  `isContained_iff_isIndContained_of_connected_of_isAcyclic`.
- `IsInG3Tilde`, `isInG3Tilde_iff_minDegree`, `isInG3Tilde_iff_of_iso`,
  `isInG3Tilde_iff_of_iso_right`, `isInG3Tilde_mono_of_isIndContained`, `finGraphIsoOrder`,
  `g3TildeClasses`, `IsG3TildeFinite`, `isG3TildeFinite_iff_exists_fin_bound`,
  `isG3TildeFinite_iff_exists_card_bound`, `not_isG3TildeFinite_of_forall_exists_natCard_gt`,
  `g3TildeClasses_mono_of_isIndContained`, `isG3TildeFinite_of_isIndContained`,
  `isG3TildeFinite_iff_of_iso`.

## Source correspondence

- Section 1: induced containment $H \prec G$, tree subgraph vs. induced-subgraph
  equivalence, and the family $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ up to isomorphism.
- Section 3: neighborhood independence and common-neighbor bound
  $|N_G(u) \cap N_G(v)| \le 1$ in $\{C_3, C_4\}$-free graphs.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### $\{C_3, C_4\}$-freeness and basic neighborhood properties -/

section IsC3C4Free

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is $\{C_3, C_4\}$-free if it contains neither $C_3$ nor $C_4$ as an induced
subgraph. -/
def IsC3C4Free (G : SimpleGraph V) : Prop :=
  ¬ (cycleGraph 3 ⊴ G) ∧ ¬ (cycleGraph 4 ⊴ G)

theorem isC3C4Free_def (G : SimpleGraph V) :
    IsC3C4Free G ↔ ¬ (cycleGraph 3 ⊴ G) ∧ ¬ (cycleGraph 4 ⊴ G) :=
  Iff.rfl

@[simp, grind =]
theorem isC3C4Free_iff :
    IsC3C4Free G ↔ ¬ (cycleGraph 3 ⊴ G) ∧ ¬ (cycleGraph 4 ⊴ G) :=
  Iff.rfl

private lemma cycleGraph_three_isIndContained_iff :
    cycleGraph 3 ⊴ G ↔ ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f 2, f.map_rel_iff.mpr (by decide), f.map_rel_iff.mpr (by decide),
      f.map_rel_iff.mpr (by decide)⟩
  · rintro ⟨u, v, w, huv, hvw, huw⟩
    refine ⟨{ toFun := ![u, v, w], inj' := ?_, map_rel_iff' := ?_ }⟩
    · have huv_ne : u ≠ v := huv.ne
      have hvw_ne : v ≠ w := hvw.ne
      have huw_ne : u ≠ w := huw.ne
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    · intro i j
      change G.Adj (![u, v, w] i) (![u, v, w] j) ↔ (cycleGraph 3).Adj i j
      fin_cases i <;> fin_cases j <;> dsimp <;>
        first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true huv (by decide) | exact iff_of_true huv.symm (by decide)
        | exact iff_of_true hvw (by decide) | exact iff_of_true hvw.symm (by decide)
        | exact iff_of_true huw (by decide) | exact iff_of_true huw.symm (by decide)

private lemma cycleGraph_four_isIndContained_of_common_neighbors
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    cycleGraph 4 ⊴ G := by
  have hnuv : ¬ G.Adj u v := hno3 u x v hux hvx.symm
  have hnxy : ¬ G.Adj x y := hno3 x u y hux.symm huy
  refine ⟨{ toFun := ![u, x, v, y], inj' := ?_, map_rel_iff' := ?_ }⟩
  · have hux_ne : u ≠ x := hux.ne; have huy_ne : u ≠ y := huy.ne
    have hvx_ne : v ≠ x := hvx.ne; have hvy_ne : v ≠ y := hvy.ne
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i j
    change G.Adj (![u, x, v, y] i) (![u, x, v, y] j) ↔ (cycleGraph 4).Adj i j
    fin_cases i <;> fin_cases j <;> dsimp <;>
      first
      | exact iff_of_false (G.loopless.irrefl _) (by decide)
      | exact iff_of_true hux (by decide) | exact iff_of_true hux.symm (by decide)
      | exact iff_of_true huy (by decide) | exact iff_of_true huy.symm (by decide)
      | exact iff_of_true hvx (by decide) | exact iff_of_true hvx.symm (by decide)
      | exact iff_of_true hvy (by decide) | exact iff_of_true hvy.symm (by decide)
      | exact iff_of_false hnuv (by decide)
      | exact iff_of_false (fun h : G.Adj v u ↦ hnuv h.symm) (by decide)
      | exact iff_of_false hnxy (by decide)
      | exact iff_of_false (fun h : G.Adj y x ↦ hnxy h.symm) (by decide)

/-- Characterization of $\{C_3, C_4\}$-freeness directly in terms of forbidden 3-vertex and
4-vertex adjacency patterns. -/
theorem isC3C4Free_iff_forall_adj :
    IsC3C4Free G ↔
      (∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) ∧
        (∀ u v x y : V, u ≠ v → x ≠ y → G.Adj u x → G.Adj u y → G.Adj v x → ¬ G.Adj v y) := by
  rw [isC3C4Free_iff, cycleGraph_three_isIndContained_iff]
  constructor
  · rintro ⟨h3, h4⟩
    have hno3 : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w :=
      fun u v w huv hvw huw ↦ h3 ⟨u, v, w, huv, hvw, huw⟩
    exact ⟨hno3, fun u v x y huv hxy hux huy hvx hvy ↦
      h4 (cycleGraph_four_isIndContained_of_common_neighbors hno3 huv hxy hux huy hvx hvy)⟩
  · rintro ⟨hno3, hno4⟩
    refine ⟨fun ⟨u, v, w, huv, hvw, huw⟩ ↦ hno3 u v w huv hvw huw, fun ⟨f⟩ ↦ ?_⟩
    exact hno4 (f 0) (f 2) (f 1) (f 3) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))

private lemma cliqueFree_three_iff_forall_adj :
    G.CliqueFree 3 ↔ ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
  classical
  refine ⟨fun hcf u v w huv hvw huw ↦ hcf {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩),
    fun hno3 s hs ↦ ?_⟩
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
  exact hno3 u v w huv hvw huw

private lemma subsingleton_inter_iff_forall_adj :
    (∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Subsingleton) ↔
      ∀ u v x y : V, u ≠ v → x ≠ y → G.Adj u x → G.Adj u y → G.Adj v x → ¬ G.Adj v y := by
  constructor
  · intro hsub u v x y huv hxy hux huy hvx hvy
    exact hxy (hsub u v huv ⟨hux, hvx⟩ ⟨huy, hvy⟩)
  · intro hno4 u v huv x hx y hy
    by_contra hxy
    exact hno4 u v x y huv hxy hx.1 hy.1 hx.2 hy.2

/-- A simple graph is $\{C_3, C_4\}$-free if and only if it is triangle-free and every pair of
distinct vertices has at most one common neighbor. -/
theorem isC3C4Free_iff_cliqueFree_and_subsingleton_inter :
    IsC3C4Free G ↔
      G.CliqueFree 3 ∧ ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Subsingleton := by
  rw [isC3C4Free_iff_forall_adj, cliqueFree_three_iff_forall_adj, subsingleton_inter_iff_forall_adj]

/-- A simple graph is $\{C_3, C_4\}$-free if and only if every vertex neighborhood is an
independent set and every pair of distinct vertices has at most one common neighbor. -/
theorem isC3C4Free_iff_isIndepSet_neighborSet_and_subsingleton_inter :
    IsC3C4Free G ↔
      (∀ u : V, G.IsIndepSet (G.neighborSet u)) ∧
        ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Subsingleton := by
  rw [isC3C4Free_iff_forall_adj, subsingleton_inter_iff_forall_adj]
  refine and_congr_left' ⟨fun hno3 u x hx y hy _ hxy ↦ hno3 x u y hx.symm hy hxy, ?_⟩
  intro hind u v w huv hvw huw
  exact hind v huv.symm hvw huw.ne huw

/-- A simple graph is $\{C_3, C_4\}$-free if and only if every cycle in it has length at least
five. -/
theorem isC3C4Free_iff_forall_isCycle_five_le_length :
    IsC3C4Free G ↔ ∀ (a : V) (w : G.Walk a a), w.IsCycle → 5 ≤ w.length := by
  constructor
  · intro hG a w hw
    obtain ⟨hno3, hno4⟩ := isC3C4Free_iff_forall_adj.mp hG
    have h3 : 3 ≤ w.length := hw.three_le_length
    by_contra! hlt
    have h34 : w.length = 3 ∨ w.length = 4 := by omega
    rcases h34 with hlen | hlen
    · obtain ⟨f⟩ := (cycleGraph_isContained_iff (by decide : 2 < 3)).mpr ⟨a, w, hw, hlen⟩
      exact hno3 (f 0) (f 1) (f 2) (f.toHom.map_adj (by decide))
        (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
    · obtain ⟨f⟩ := (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, w, hw, hlen⟩
      exact hno4 (f 0) (f 2) (f 1) (f 3) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.toHom.map_adj (by decide))
        (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
        (f.toHom.map_adj (by decide))
  · intro hcyc
    rw [isC3C4Free_iff]
    refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
    · have h5 := hcyc (f 0) ((cycleGraph.cycle 0).map f.toHom)
        (cycleGraph.isCycle_cycle.map f.injective)
      simp at h5
    · have h5 := hcyc (f 0) ((cycleGraph.cycle 1).map f.toHom)
        (cycleGraph.isCycle_cycle.map f.injective)
      simp at h5

/-- A simple graph is $\{C_3, C_4\}$-free if and only if its extended girth is at least $5$. -/
theorem isC3C4Free_iff_five_le_egirth :
    IsC3C4Free G ↔ (5 : ℕ∞) ≤ G.egirth := by
  rw [isC3C4Free_iff_forall_isCycle_five_le_length, le_egirth]
  refine forall_congr' fun a ↦ forall_congr' fun w ↦ imp_congr_right fun _ ↦ ?_
  exact_mod_cast Iff.rfl

/-- Graph isomorphisms preserve $\{C_3, C_4\}$-freeness. -/
theorem isC3C4Free_iff_of_iso (e : G ≃g H) : IsC3C4Free G ↔ IsC3C4Free H := by
  rw [isC3C4Free_iff_five_le_egirth, isC3C4Free_iff_five_le_egirth, e.egirth_eq]

/-- Any graph contained in a $\{C_3, C_4\}$-free graph is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_of_isContained (h : H ⊑ G) (hG : IsC3C4Free G) : IsC3C4Free H := by
  rw [isC3C4Free_iff_five_le_egirth] at hG ⊢
  exact hG.trans h.egirth_le

/-- Induced subgraph containment transfers $\{C_3, C_4\}$-freeness downward. -/
theorem isC3C4Free_of_isIndContained (h : H ⊴ G) (hG : IsC3C4Free G) : IsC3C4Free H :=
  isC3C4Free_of_isContained h.isContained hG

/-- Spanning subgraphs of a $\{C_3, C_4\}$-free graph are $\{C_3, C_4\}$-free. -/
theorem IsC3C4Free.anti {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (hG₂ : IsC3C4Free G₂) :
    IsC3C4Free G₁ :=
  isC3C4Free_of_isContained (IsContained.of_le hle) hG₂

/-- Every induced subgraph of a $\{C_3, C_4\}$-free graph is $\{C_3, C_4\}$-free. -/
theorem IsC3C4Free.induce (hG : IsC3C4Free G) (s : Set V) : IsC3C4Free (G.induce s) :=
  isC3C4Free_of_isIndContained (Embedding.induce s).isIndContained hG

/-- A $\{C_3, C_4\}$-free graph is triangle-free. -/
theorem IsC3C4Free.cliqueFree_three (hG : IsC3C4Free G) : G.CliqueFree 3 :=
  (isC3C4Free_iff_cliqueFree_and_subsingleton_inter.mp hG).1

/-- In a $\{C_3, C_4\}$-free graph, two vertices with a common neighbor are non-adjacent. -/
theorem IsC3C4Free.not_adj_of_adj_adj (hG : IsC3C4Free G) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj u w :=
  (isC3C4Free_iff_forall_adj.mp hG).1 u v w huv hvw

/-- In a $\{C_3, C_4\}$-free graph, two distinct vertices cannot share two distinct common
neighbors. -/
theorem IsC3C4Free.not_adj_of_common_neighbors (hG : IsC3C4Free G) {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y) (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) :
    ¬ G.Adj v y :=
  (isC3C4Free_iff_forall_adj.mp hG).2 u v x y huv hxy hux huy hvx

/-- In a $\{C_3, C_4\}$-free graph, any two common neighbors of two distinct vertices are equal. -/
theorem IsC3C4Free.eq_of_common_neighbors (hG : IsC3C4Free G) {u v x y : V}
    (huv : u ≠ v) (hux : G.Adj u x) (huy : G.Adj u y) (hvx : G.Adj v x) (hvy : G.Adj v y) :
    x = y :=
  by_contra fun hxy ↦ hG.not_adj_of_common_neighbors huv hxy hux huy hvx hvy

/-- In a $\{C_3, C_4\}$-free graph, every vertex neighborhood is an independent set. -/
theorem IsC3C4Free.isIndepSet_neighborSet (hG : IsC3C4Free G) (u : V) :
    G.IsIndepSet (G.neighborSet u) :=
  (isC3C4Free_iff_isIndepSet_neighborSet_and_subsingleton_inter.mp hG).1 u

/-- In a $\{C_3, C_4\}$-free graph, the intersection of neighborhoods of any two distinct vertices
is a subsingleton. -/
theorem IsC3C4Free.subsingleton_neighborSet_inter (hG : IsC3C4Free G) {u v : V} (huv : u ≠ v) :
    (G.neighborSet u ∩ G.neighborSet v).Subsingleton :=
  (isC3C4Free_iff_cliqueFree_and_subsingleton_inter.mp hG).2 u v huv

/-- In a $\{C_3, C_4\}$-free graph, any two distinct vertices have at most one common neighbor as
measured by `Set.ncard`. -/
theorem IsC3C4Free.ncard_neighborSet_inter_le_one (hG : IsC3C4Free G) {u v : V} (huv : u ≠ v) :
    (G.neighborSet u ∩ G.neighborSet v).ncard ≤ 1 := by
  rcases (hG.subsingleton_neighborSet_inter huv).eq_empty_or_singleton with heq | ⟨w, heq⟩ <;>
    simp [heq]

end IsC3C4Free

/-! ### Minimum degree helpers and tree containment equivalence -/

section MinDegreeAndTrees

/-- In a nonempty finite graph, the minimum degree is at least `k` if and only if every vertex has
degree at least `k`. -/
theorem le_minDegree_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} : k ≤ G.minDegree ↔ ∀ v : V, k ≤ G.degree v :=
  ⟨fun hk v ↦ hk.trans (G.minDegree_le_degree v), G.le_minDegree_of_forall_le_degree k⟩

/-- In a nonempty finite graph, the minimum degree is at least `k` if and only if every vertex
neighborhood has `Set.ncard` at least `k`. -/
theorem le_minDegree_iff_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] {k : ℕ} :
    k ≤ G.minDegree ↔ ∀ v : V, k ≤ (G.neighborSet v).ncard := by
  simp_rw [le_minDegree_iff, ncard_neighborSet]

/-- For a locally finite vertex, having neighborhood `Set.ncard` at least `3` is equivalent to
having degree at least `3`. -/
theorem three_le_ncard_neighborSet_iff_degree {V : Type*} {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] : 3 ≤ (G.neighborSet v).ncard ↔ 3 ≤ G.degree v := by
  rw [G.ncard_neighborSet v]

/-- In a nonempty finite graph, `3 ≤ G.minDegree` holds if and only if every vertex has degree at
least `3`. -/
theorem three_le_minDegree_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] : 3 ≤ G.minDegree ↔ ∀ v : V, 3 ≤ G.degree v := le_minDegree_iff

/-- In a nonempty finite graph, `3 ≤ G.minDegree` holds if and only if every vertex neighborhood
has `Set.ncard` at least `3`. -/
theorem three_le_minDegree_iff_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] :
    3 ≤ G.minDegree ↔ ∀ v : V, 3 ≤ (G.neighborSet v).ncard := le_minDegree_iff_ncard_neighborSet

/-- In a finite graph with `3 ≤ G.minDegree`, every vertex neighborhood has `Set.ncard` at least
`3`. -/
theorem three_le_ncard_neighborSet_of_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 ≤ G.minDegree) (v : V) : 3 ≤ (G.neighborSet v).ncard := by
  rw [G.ncard_neighborSet v]; exact h.trans (G.minDegree_le_degree v)

/-- If a vertex `u` has `(G.neighborSet u).ncard ≥ 2`, then for any vertex `x` there exists a
neighbor of `u` distinct from `x`. -/
theorem exists_adj_ne_of_two_le_ncard {V : Type*} {G : SimpleGraph V} {u : V}
    (h : 2 ≤ (G.neighborSet u).ncard) (x : V) : ∃ y : V, G.Adj u y ∧ y ≠ x := by
  by_contra! hsub
  have hle : (G.neighborSet u).ncard ≤ ({x} : Set V).ncard :=
    Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hsub y hy)) (Set.finite_singleton x)
  rw [Set.ncard_singleton] at hle; omega

/-- If a vertex `u` has `(G.neighborSet u).ncard ≥ 3`, then for any two vertices `x` and `y` there
exists a neighbor of `u` distinct from both `x` and `y`. -/
theorem exists_adj_ne_ne_of_three_le_ncard {V : Type*} {G : SimpleGraph V} {u : V}
    (h : 3 ≤ (G.neighborSet u).ncard) (x y : V) : ∃ z : V, G.Adj u z ∧ z ≠ x ∧ z ≠ y := by
  by_contra! hsub
  have hfin : ({x, y} : Set V).Finite := (Set.finite_singleton y).insert x
  have hle : (G.neighborSet u).ncard ≤ ({x, y} : Set V).ncard := by
    refine Set.ncard_le_ncard (fun z hz ↦ ?_) hfin
    by_cases hzx : z = x
    · subst hzx; exact Set.mem_insert z {y}
    · exact Set.mem_insert_of_mem x (Set.mem_singleton_iff.mpr (hsub z hz hzx))
  have hpair : ({x, y} : Set V).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by simp)
  omega

/-- If a vertex `u` has `(G.neighborSet u).ncard ≥ 3`, then for any vertex `x` there exist two
distinct neighbors of `u` both distinct from `x`. -/
theorem exists_two_adj_ne_of_three_le_ncard {V : Type*} {G : SimpleGraph V} {u : V}
    (h : 3 ≤ (G.neighborSet u).ncard) (x : V) :
    ∃ y z : V, y ≠ z ∧ G.Adj u y ∧ y ≠ x ∧ G.Adj u z ∧ z ≠ x := by
  obtain ⟨y, huy, hyx⟩ := exists_adj_ne_of_two_le_ncard (Nat.le_of_succ_le h) x
  obtain ⟨z, huz, hzx, hzy⟩ := exists_adj_ne_ne_of_three_le_ncard h x y
  exact ⟨y, z, hzy.symm, huy, hyx, huz, hzx⟩

/-- In a finite graph with `2 ≤ G.minDegree`, every vertex `u` has a neighbor distinct from any
given vertex `x`. -/
theorem exists_adj_ne_of_two_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 2 ≤ G.minDegree) (u x : V) : ∃ y : V, G.Adj u y ∧ y ≠ x := by
  refine exists_adj_ne_of_two_le_ncard ?_ x
  rw [G.ncard_neighborSet u]; exact h.trans (G.minDegree_le_degree u)

/-- In a finite graph with `3 ≤ G.minDegree`, every vertex `u` has a neighbor distinct from any
two given vertices `x` and `y`. -/
theorem exists_adj_ne_ne_of_three_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 ≤ G.minDegree) (u x y : V) :
    ∃ z : V, G.Adj u z ∧ z ≠ x ∧ z ≠ y :=
  exists_adj_ne_ne_of_three_le_ncard (three_le_ncard_neighborSet_of_minDegree h u) x y

/-- In a finite graph with `3 ≤ G.minDegree`, every vertex `u` has two distinct neighbors both
distinct from any given vertex `x`. -/
theorem exists_two_adj_ne_of_three_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 ≤ G.minDegree) (u x : V) :
    ∃ y z : V, y ≠ z ∧ G.Adj u y ∧ y ≠ x ∧ G.Adj u z ∧ z ≠ x :=
  exists_two_adj_ne_of_three_le_ncard (three_le_ncard_neighborSet_of_minDegree h u) x

/-- Any subgraph copy of a connected graph inside an acyclic graph is automatically an induced
subgraph copy. -/
theorem isIndContained_of_isContained_of_isAcyclic {U W : Type*}
    {T₁ : SimpleGraph U} {T₂ : SimpleGraph W}
    (hconn : T₁.Connected) (hacyc : T₂.IsAcyclic) (hsub : T₁ ⊑ T₂) : T₁ ⊴ T₂ := by
  classical
  obtain ⟨f⟩ := hsub
  refine ⟨{ toFun := f, inj' := f.injective, map_rel_iff' := ?_ }⟩
  intro x y
  refine ⟨fun hxy₂ ↦ ?_, fun hxy₁ ↦ f.toHom.map_adj hxy₁⟩
  obtain ⟨p, hp⟩ := (hconn x y).some.toPath
  have hpmap : (p.map f.toHom).IsPath := hp.map f.injective
  have heq : (⟨p.map f.toHom, hpmap⟩ : T₂.Path (f x) (f y)) = Path.singleton hxy₂ :=
    (hacyc.subsingleton_path (f x) (f y)).elim _ _
  exact p.adj_of_length_eq_one (by simpa using congrArg (fun q : T₂.Path _ _ ↦ q.1.length) heq)

/-- When `T₁` is connected and `T₂` is acyclic, subgraph containment `T₁ ⊑ T₂` is equivalent to
induced subgraph containment `T₁ ⊴ T₂`. -/
theorem isContained_iff_isIndContained_of_connected_of_isAcyclic {U W : Type*}
    {T₁ : SimpleGraph U} {T₂ : SimpleGraph W} (hconn : T₁.Connected) (hacyc : T₂.IsAcyclic) :
    T₁ ⊑ T₂ ↔ T₁ ⊴ T₂ :=
  ⟨isIndContained_of_isContained_of_isAcyclic hconn hacyc, IsIndContained.isContained⟩

end MinDegreeAndTrees

/-! ### The family $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ and finiteness up to isomorphism -/

section G3Tilde

/-- Membership predicate `IsInG3Tilde G H` asserting that `G` is a finite connected
$\{C_3, C_4, H\}$-free simple graph in which every vertex has at least three neighbors, matching
$G \in \tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
def IsInG3Tilde {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Finite V ∧ G.Connected ∧ IsC3C4Free G ∧ ¬ (H ⊴ G) ∧ ∀ v : V, 3 ≤ (G.neighborSet v).ncard

theorem isInG3Tilde_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsInG3Tilde G H ↔
      Finite V ∧ G.Connected ∧ IsC3C4Free G ∧ ¬ (H ⊴ G) ∧ ∀ v : V, 3 ≤ (G.neighborSet v).ncard :=
  Iff.rfl

@[simp, grind =]
theorem isInG3Tilde_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsInG3Tilde G H ↔
      Finite V ∧ G.Connected ∧ IsC3C4Free G ∧ ¬ (H ⊴ G) ∧ ∀ v : V, 3 ≤ (G.neighborSet v).ncard :=
  Iff.rfl

theorem IsInG3Tilde.finite {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInG3Tilde G H) : Finite V := h.1

theorem IsInG3Tilde.connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInG3Tilde G H) : G.Connected := h.2.1

theorem IsInG3Tilde.nonempty {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInG3Tilde G H) : Nonempty V := h.connected.nonempty

theorem IsInG3Tilde.isC3C4Free {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInG3Tilde G H) : IsC3C4Free G := h.2.2.1

theorem IsInG3Tilde.not_isIndContained {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsInG3Tilde G H) : ¬ (H ⊴ G) := h.2.2.2.1

theorem IsInG3Tilde.three_le_ncard_neighborSet {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : IsInG3Tilde G H) (v : V) :
    3 ≤ (G.neighborSet v).ncard := h.2.2.2.2 v

private lemma iso_ncard_neighborSet_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (a : V₁) :
    (G₁.neighborSet a).ncard = (G₂.neighborSet (e a)).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext b
  simp only [Set.mem_image, mem_neighborSet]
  exact ⟨fun ⟨a', ha', hab⟩ ↦ hab ▸ e.map_rel_iff.mpr ha',
    fun hb ↦ ⟨e.symm b, by simpa using e.symm.map_rel_iff.mpr hb, by simp⟩⟩

/-- Congruence of `IsInG3Tilde` under graph isomorphisms in both arguments. -/
theorem isInG3Tilde_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    IsInG3Tilde G₁ H₁ ↔ IsInG3Tilde G₂ H₂ := by
  have hind : (H₁ ⊴ G₁) ↔ (H₂ ⊴ G₂) :=
    ⟨fun ⟨f⟩ ↦ ⟨eG.toEmbedding.comp (f.comp eH.symm.toEmbedding)⟩,
      fun ⟨f⟩ ↦ ⟨eG.symm.toEmbedding.comp (f.comp eH.toEmbedding)⟩⟩
  refine ⟨fun ⟨hfin, hconn, hc34, hfree, hdeg⟩ ↦ ?_, fun ⟨hfin, hconn, hc34, hfree, hdeg⟩ ↦ ?_⟩
  · refine ⟨Finite.of_equiv V₁ eG.toEquiv, eG.connected_iff.mp hconn,
      (isC3C4Free_iff_of_iso eG).mp hc34, mt hind.mpr hfree, fun v ↦ ?_⟩
    rw [iso_ncard_neighborSet_eq eG.symm v]
    exact hdeg (eG.symm v)
  · refine ⟨Finite.of_equiv V₂ eG.symm.toEquiv, eG.connected_iff.mpr hconn,
      (isC3C4Free_iff_of_iso eG).mpr hc34, mt hind.mp hfree, fun v ↦ ?_⟩
    rw [iso_ncard_neighborSet_eq eG v]
    exact hdeg (eG v)

/-- Graph isomorphism invariance of `IsInG3Tilde` in the host graph `G`. -/
theorem isInG3Tilde_iff_of_iso {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (e : G₁ ≃g G₂) :
    IsInG3Tilde G₁ H ↔ IsInG3Tilde G₂ H :=
  isInG3Tilde_congr e Iso.refl

/-- Graph isomorphism invariance of `IsInG3Tilde` in the forbidden graph `H`. -/
theorem isInG3Tilde_iff_of_iso_right {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsInG3Tilde G H₁ ↔ IsInG3Tilde G H₂ :=
  isInG3Tilde_congr Iso.refl e

/-- If `H₁ ⊴ H₂`, every member of $\tilde{\mathcal{G}}_3(\{C_3, C_4, H_1\})$ belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H_2\})$. -/
theorem isInG3Tilde_mono_of_isIndContained {V W₁ W₂ : Type*} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊴ H₂) (hG : IsInG3Tilde G H₁) :
    IsInG3Tilde G H₂ :=
  ⟨hG.finite, hG.connected, hG.isC3C4Free, fun hH₂ ↦ hG.not_isIndContained (h.trans hH₂),
    hG.three_le_ncard_neighborSet⟩

/-- On a `Fintype` vertex carrier with decidable adjacency, `IsInG3Tilde G H` is equivalent to
connectedness, $\{C_3, C_4\}$-freeness, induced `H`-freeness, and `3 ≤ G.minDegree`. -/
theorem isInG3Tilde_iff_minDegree {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} :
    IsInG3Tilde G H ↔ G.Connected ∧ IsC3C4Free G ∧ ¬ (H ⊴ G) ∧ 3 ≤ G.minDegree := by
  rw [isInG3Tilde_iff]
  constructor
  · rintro ⟨_, hconn, hc34, hfree, hdeg⟩
    have : Nonempty V := hconn.nonempty
    exact ⟨hconn, hc34, hfree, three_le_minDegree_iff_ncard_neighborSet.mpr hdeg⟩
  · rintro ⟨hconn, hc34, hfree, hmin⟩
    exact ⟨inferInstance, hconn, hc34, hfree, three_le_ncard_neighborSet_of_minDegree hmin⟩

/-- The number of vertices (order) of a finite simple graph isomorphism class. -/
def finGraphIsoOrder : SimpleGraph.FinGraphIso → ℕ :=
  Quotient.lift (fun p ↦ p.1) (fun _ _ ⟨e⟩ ↦ by simpa using Fintype.card_congr e.toEquiv)

@[simp, grind =]
theorem finGraphIsoOrder_mk (n : ℕ) (G : SimpleGraph (Fin n)) :
    finGraphIsoOrder (SimpleGraph.FinGraphIso.mk ⟨n, G⟩) = n := rfl

@[simp, grind =]
theorem finGraphIsoOrder_toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    finGraphIsoOrder (SimpleGraph.toFinGraphIso G) = Nat.card V := rfl

private lemma finite_finGraphIso_order_le (B : ℕ) :
    {c : SimpleGraph.FinGraphIso | finGraphIsoOrder c ≤ B}.Finite := by
  have hfinG : ∀ n : ℕ, Finite (SimpleGraph (Fin n)) := fun n ↦
    Finite.of_injective SimpleGraph.Adj (fun _ _ h ↦ SimpleGraph.ext h)
  let f : (Σ i : Fin (B + 1), SimpleGraph (Fin i.1)) → SimpleGraph.FinGraphIso :=
    fun p ↦ SimpleGraph.FinGraphIso.mk ⟨p.1.1, p.2⟩
  refine (Set.finite_range f).subset fun c hc ↦ ?_
  obtain ⟨⟨n, G⟩, rfl⟩ := Quotient.exists_rep c
  change n ≤ B at hc
  exact ⟨⟨⟨n, Nat.lt_succ_of_le hc⟩, G⟩, rfl⟩

/-- The set of isomorphism classes of finite graphs belonging to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
def g3TildeClasses {W : Type*} (H : SimpleGraph W) : Set SimpleGraph.FinGraphIso :=
  {c | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    SimpleGraph.FinGraphIso.mk ⟨n, G⟩ = c ∧ IsInG3Tilde G H}

theorem g3TildeClasses_def {W : Type*} (H : SimpleGraph W) :
    g3TildeClasses H =
      {c | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        SimpleGraph.FinGraphIso.mk ⟨n, G⟩ = c ∧ IsInG3Tilde G H} :=
  rfl

@[simp, grind =]
theorem mem_g3TildeClasses {W : Type*} {H : SimpleGraph W} {c : SimpleGraph.FinGraphIso} :
    c ∈ g3TildeClasses H ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        SimpleGraph.FinGraphIso.mk ⟨n, G⟩ = c ∧ IsInG3Tilde G H := Iff.rfl

theorem mk_mem_g3TildeClasses_iff {W : Type*} {H : SimpleGraph W} {n : ℕ}
    {G : SimpleGraph (Fin n)} :
    SimpleGraph.FinGraphIso.mk ⟨n, G⟩ ∈ g3TildeClasses H ↔ IsInG3Tilde G H := by
  rw [mem_g3TildeClasses]
  refine ⟨fun ⟨m, G', heq, hG'⟩ ↦ ?_, fun hG ↦ ⟨n, G, rfl, hG⟩⟩
  obtain ⟨e⟩ : Nonempty (G' ≃g G) := SimpleGraph.mk_eq_mk_finGraphIso_iff.mp heq
  exact (isInG3Tilde_iff_of_iso e).mp hG'

theorem toFinGraphIso_mem_g3TildeClasses_iff {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    SimpleGraph.toFinGraphIso G ∈ g3TildeClasses H ↔ IsInG3Tilde G H := by
  rw [SimpleGraph.toFinGraphIso_def, mk_mem_g3TildeClasses_iff]
  exact isInG3Tilde_iff_of_iso (Iso.comap (Finite.equivFin V).symm G)

/-- Predicate asserting that $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ contains only finitely many
graphs up to isomorphism. -/
def IsG3TildeFinite {W : Type*} (H : SimpleGraph W) : Prop := (g3TildeClasses H).Finite

theorem isG3TildeFinite_def {W : Type*} (H : SimpleGraph W) :
    IsG3TildeFinite H ↔ (g3TildeClasses H).Finite := Iff.rfl

@[simp, grind =]
theorem isG3TildeFinite_iff {W : Type*} {H : SimpleGraph W} :
    IsG3TildeFinite H ↔ (g3TildeClasses H).Finite := Iff.rfl

/-- Finiteness of $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ up to isomorphism is equivalent to a
uniform upper bound on `n` over all graphs `G : SimpleGraph (Fin n)` in the family. -/
theorem isG3TildeFinite_iff_exists_fin_bound {W : Type*} {H : SimpleGraph W} :
    IsG3TildeFinite H ↔
      ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsInG3Tilde G H → n ≤ B := by
  refine ⟨fun hfin ↦ ?_, fun ⟨B, hB⟩ ↦ (finite_finGraphIso_order_le B).subset ?_⟩
  · obtain ⟨B, hB⟩ := (hfin.image finGraphIsoOrder).bddAbove
    exact ⟨B, fun n G hG ↦ hB ⟨SimpleGraph.FinGraphIso.mk ⟨n, G⟩, ⟨n, G, rfl, hG⟩, rfl⟩⟩
  · rintro c ⟨n, G, rfl, hG⟩; exact hB n G hG

/-- Finiteness of $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ up to isomorphism is equivalent to a
uniform upper bound on `Fintype.card V` across all finite graphs in the family. -/
theorem isG3TildeFinite_iff_exists_card_bound {W : Type*} {H : SimpleGraph W} :
    IsG3TildeFinite H ↔
      ∃ B : ℕ, ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
        IsInG3Tilde G H → Fintype.card V ≤ B := by
  rw [isG3TildeFinite_iff_exists_fin_bound]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun V _ G hG ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm.toEmbedding
    have iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro x y; simp [G'] }
    exact hB (Fintype.card V) G' ((isInG3Tilde_iff_of_iso iso).mp hG)
  · rintro ⟨B, hB⟩
    refine ⟨B, fun n G hG ↦ ?_⟩
    let G' : SimpleGraph (ULift (Fin n)) := G.comap Equiv.ulift.toEmbedding
    have iso : G ≃g G' := { toEquiv := Equiv.ulift.symm, map_rel_iff' := by intro x y; simp [G'] }
    simpa using hB (ULift (Fin n)) G' ((isInG3Tilde_iff_of_iso iso).mp hG)

/-- If for every bound `B` there exists a graph in $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ with
`Nat.card V > B`, then $\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$ is infinite. -/
theorem not_isG3TildeFinite_of_forall_exists_natCard_gt {W : Type*} {H : SimpleGraph W}
    (h : ∀ B : ℕ, ∃ (V : Type*) (G : SimpleGraph V), IsInG3Tilde G H ∧ B < Nat.card V) :
    ¬ IsG3TildeFinite H := by
  rw [isG3TildeFinite_iff_exists_card_bound]
  rintro ⟨B, hB⟩
  obtain ⟨V, G, hG, hgt⟩ := h B
  have : Finite V := hG.finite
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hgt
  exact (hB V G hG).not_gt hgt

/-- Monotonicity of `g3TildeClasses` under induced subgraph containment `H₁ ⊴ H₂`. -/
theorem g3TildeClasses_mono_of_isIndContained {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊴ H₂) :
    g3TildeClasses H₁ ⊆ g3TildeClasses H₂ := by
  rintro c ⟨n, G, rfl, hG⟩
  exact ⟨n, G, rfl, isInG3Tilde_mono_of_isIndContained h hG⟩

/-- If `H₁ ⊴ H₂` and $\tilde{\mathcal{G}}_3(\{C_3, C_4, H_2\})$ is finite, then
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H_1\})$ is finite. -/
theorem isG3TildeFinite_of_isIndContained {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊴ H₂) (hfin : IsG3TildeFinite H₂) :
    IsG3TildeFinite H₁ :=
  hfin.subset (g3TildeClasses_mono_of_isIndContained h)

/-- Graph isomorphism invariance of `IsG3TildeFinite`. -/
theorem isG3TildeFinite_iff_of_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : IsG3TildeFinite H₁ ↔ IsG3TildeFinite H₂ :=
  ⟨isG3TildeFinite_of_isIndContained e.isIndContained',
    isG3TildeFinite_of_isIndContained e.isIndContained⟩

end G3Tilde

end Papers.arxiv_2404_10996
