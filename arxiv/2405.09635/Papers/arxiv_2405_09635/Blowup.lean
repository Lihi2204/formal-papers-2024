module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Michael C.
   Wigal, "On the number of $P$-free set systems for tree posets $P$", arXiv:2405.09635 (v2),
   https://arxiv.org/abs/2405.09635, DOI: https://doi.org/10.1007/s11083-025-09697-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09635.Defs
public import Papers.arxiv_2405_09635.NPoset

/-!
# Tree Peeling Orders, the Centered $t$-Blowup $P(x, t)$, and Graded Preservation

This module formalizes Claim 2.2, Definition 2.3,
the Figure 2 path-poset sanity check, and Lemma 2.6 from
`arXiv:2405.09635v2` (*On the number of $P$-free set systems for tree posets $P$* by József
Balogh, Ramon I. Garcia, and Michael C. Wigal).

## Main declarations

* `Papers.arxiv_2405_09635.IsTreePeelingOrder`,
  `Papers.arxiv_2405_09635.exists_tree_peeling_order`: Claim 2.2 peeling total orderings of a
  finite tree poset starting at an arbitrary root $x \in P$, together with
  `Papers.arxiv_2405_09635.tree_peeling_root_degree_zero` and
  `Papers.arxiv_2405_09635.not_exists_literal_tree_peeling_order` witnessing degree $0$ at
  $i = 1$.
* `Papers.arxiv_2405_09635.TreeBlowup`, `Papers.arxiv_2405_09635.TreeBlowupStep`,
  `Papers.arxiv_2405_09635.treeBlowup_covBy_iff`: canonical order-independent carrier and
  covering relation for the $t$-blowup $P(x, t)$ centered at $x$.
* `Papers.arxiv_2405_09635.IndexedTreeBlowup`,
  `Papers.arxiv_2405_09635.treeBlowupIndexedOrderIso`,
  `Papers.arxiv_2405_09635.indexedTreeBlowupOrderIso`: order isomorphism between `TreeBlowup`
  and Definition 2.3's indexed block construction $\Sigma_{i} [t^{d(x_i)}]$ for every peeling
  order $e$, proving order-independence up to `OrderIso` and inducing the lexicographic order
  $\prec_2$ (`Papers.arxiv_2405_09635.treeBlowupLexLt`).
* `Papers.arxiv_2405_09635.Fig2PathPoset`, `Papers.arxiv_2405_09635.isTreePoset_nPoset`,
  `Papers.arxiv_2405_09635.natCard_treeBlowup_nPoset`,
  `Papers.arxiv_2405_09635.natCard_treeBlowup_fig2PathPoset`: Figure 2 sanity check
  ($|P(x_1, 2)| = 9$ for the $4$-vertex zig-zag path poset `Order.NPoset`).
* `Papers.arxiv_2405_09635.isWeakSubposet_treeBlowup`,
  `Papers.arxiv_2405_09635.natCard_treeBlowup_le`: weak subposet inclusion $P \subseteq P(x, t)$
  and size bound $|P(x, t)| \le |P| t^{|P|}$.
* `Papers.arxiv_2405_09635.isTreePoset_treeBlowup`,
  `Papers.arxiv_2405_09635.posetHeight_treeBlowup`,
  `Papers.arxiv_2405_09635.isGradedPoset_treeBlowup`: Lemma 2.6 showing $P(x, a)$ is a graded
  tree poset of the same height as $P$.

## Source correspondence

* `PFree_Revision.tex` (`arXiv:2405.09635v2`):
  * `\label{claim:orderP}` (lines 173–175): `IsTreePeelingOrder`, `exists_tree_peeling_order`,
    `tree_peeling_root_degree_zero`, `not_exists_literal_tree_peeling_order`.
  * `\label{def:Blowup}` and Figure 2 (lines 177–209): `TreeBlowup`, `TreeBlowupStep`,
    `treeBlowup_covBy_iff`, `IndexedTreeBlowup`, `indexedBlowupFiberBlock`,
    `treeBlowupIndexedOrderIso`, `indexedTreeBlowupOrderIso`, `treeBlowupLexLt`,
    `Fig2PathPoset`, `isTreePoset_nPoset`, `natCard_treeBlowup_nPoset`,
    `natCard_treeBlowup_fig2PathPoset`, `isWeakSubposet_treeBlowup`, `natCard_treeBlowup_le`.
  * `\label{lem:blowup_graded}` (lines 226–232): `isTreePoset_treeBlowup`,
    `posetHeight_treeBlowup`, `isGradedPoset_treeBlowup`.

## Formalization notes

* In `\label{claim:orderP}` (lines 173–175), the induced subgraph $\mathrm{Ha}(P)[x_1]$ at $i = 1$
  is a $1$-vertex tree in which $x_1$ has degree $0$ rather than $1$; `IsTreePeelingOrder`
  restricts the degree-$1$ condition to $i > 1$ (`0 < i.1`), as used in `\label{def:Blowup}`
  (line 180, "For each $i > 1$"), and `tree_peeling_root_degree_zero` /
  `not_exists_literal_tree_peeling_order` exhibit degree $0$ at the initial vertex on `Fin 3`.
-/

public section

namespace Papers.arxiv_2405_09635

open Finset SimpleGraph

/-! ### Claim 2.2: Peeling total orderings of tree posets -/

/-- A bijection $e : \mathrm{Fin}\,m \simeq P$ is a *tree peeling order* of $P$ starting at $x$
if $m > 0$, $e(0) = x$, every prefix $\{e(0), \dots, e(i)\}$ induces a tree in
$\mathrm{Ha}(P)$, and for every $i > 0$ the vertex $e(i)$ has degree $1$ in that induced prefix
tree. -/
def IsTreePeelingOrder (P : Type*) [PartialOrder P] (x : P) {m : ℕ} (e : Fin m ≃ P) : Prop :=
  ∃ hm : 0 < m,
    e ⟨0, hm⟩ = x ∧
    ∀ i : Fin m,
      ((SimpleGraph.hasse P).induce (e '' {j : Fin m | j ≤ i})).IsTree ∧
      (0 < i.1 →
        Nat.card (((SimpleGraph.hasse P).neighborSet (e i) ∩
          (e '' {j : Fin m | j ≤ i})) : Set P) = 1)

/-- Definitional unfolding of `IsTreePeelingOrder`. -/
theorem isTreePeelingOrder_def (P : Type*) [PartialOrder P] (x : P) {m : ℕ} (e : Fin m ≃ P) :
    IsTreePeelingOrder P x e =
      ∃ hm : 0 < m,
        e ⟨0, hm⟩ = x ∧
        ∀ i : Fin m,
          ((SimpleGraph.hasse P).induce (e '' {j : Fin m | j ≤ i})).IsTree ∧
          (0 < i.1 →
            Nat.card (((SimpleGraph.hasse P).neighborSet (e i) ∩
              (e '' {j : Fin m | j ≤ i})) : Set P) = 1) := by
  rfl

@[simp, grind =]
lemma isTreePeelingOrder_iff (P : Type*) [PartialOrder P] (x : P) {m : ℕ} (e : Fin m ≃ P) :
    IsTreePeelingOrder P x e ↔
      ∃ hm : 0 < m,
        e ⟨0, hm⟩ = x ∧
        ∀ i : Fin m,
          ((SimpleGraph.hasse P).induce (e '' {j : Fin m | j ≤ i})).IsTree ∧
          (0 < i.1 →
            Nat.card (((SimpleGraph.hasse P).neighborSet (e i) ∩
              (e '' {j : Fin m | j ≤ i})) : Set P) = 1) := by
  rfl

private theorem exists_graph_peeling_order :
    ∀ (k : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsTree → (x : V) → Nat.card V = k + 1 →
      ∃ e : Fin (k + 1) ≃ V,
        e ⟨0, Nat.succ_pos k⟩ = x ∧
        ∀ i : Fin (k + 1),
          (G.induce (e '' {j : Fin (k + 1) | j ≤ i})).IsTree ∧
          (0 < i.1 →
            Nat.card ((G.neighborSet (e i) ∩ (e '' {j : Fin (k + 1) | j ≤ i})) : Set V) = 1)
  | 0, V, _, G, _, x, hcard => by
      have _ : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
      let e : Fin 1 ≃ V :=
        { toFun := fun _ ↦ x, invFun := fun _ ↦ 0,
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }
      refine ⟨e, rfl, fun i ↦ ⟨?_, fun hi ↦ by omega⟩⟩
      have _ : Nonempty (e '' {j : Fin 1 | j ≤ i}) := ⟨⟨x, ⟨0, by simp, rfl⟩⟩⟩
      exact SimpleGraph.IsTree.of_subsingleton
  | k + 1, V, _, G, hG, x, hcard => by
      classical
      have _ : Fintype V := Fintype.ofFinite V
      have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv, hdu, hdv⟩ := hG.exists_ne_and_degree_eq_one
      obtain ⟨w, hwx, hdw⟩ : ∃ w : V, w ≠ x ∧ G.degree w = 1 :=
        if hux : u = x then ⟨v, hux ▸ huv.symm, hdv⟩ else ⟨u, hux, hdu⟩
      let S : Set V := {w}ᶜ
      have htree' : (G.induce S).IsTree :=
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdw, hG.isAcyclic.induce S⟩
      have hcard' : Nat.card S = k + 1 := by
        have h1 : Nat.card {z : V // z ≠ w} = Nat.card V - 1 := Order.natCard_subtype_ne w
        change Nat.card {z : V // z ≠ w} = k + 1
        omega
      obtain ⟨e', he'0, he'⟩ :=
        exists_graph_peeling_order k (G.induce S) htree' ⟨x, hwx.symm⟩ hcard'
      let e : Fin (k + 2) ≃ V :=
        { toFun := Fin.lastCases w (fun j ↦ (e' j).1)
          invFun := fun z ↦ if hz : z = w then Fin.last (k + 1) else (e'.symm ⟨z, hz⟩).castSucc
          left_inv := fun i ↦ Fin.lastCases (by simp)
            (fun j ↦ by have hjw : (e' j).1 ≠ w := (e' j).2; simp [Fin.lastCases_castSucc, hjw]) i
          right_inv := fun z ↦ by by_cases hz : z = w <;> simp [hz, Fin.lastCases_castSucc] }
      have he0 : e ⟨0, Nat.succ_pos (k + 1)⟩ = x := by
        change Fin.lastCases w (fun j ↦ (e' j).1) (Fin.castSucc ⟨0, Nat.succ_pos k⟩) = x
        rw [Fin.lastCases_castSucc]; exact congrArg Subtype.val he'0
      refine ⟨e, he0, fun i ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i⟩
      · have himg : e '' {j : Fin (k + 2) | j ≤ Fin.last (k + 1)} = Set.univ := by
          rw [show {j : Fin (k + 2) | j ≤ Fin.last (k + 1)} = Set.univ from
            Set.eq_univ_iff_forall.mpr Fin.le_last]
          exact Set.image_univ_of_surjective e.surjective
        rw [himg]
        let hiso_univ : G.induce (Set.univ : Set V) ≃g G :=
          { toEquiv := Equiv.Set.univ V, map_rel_iff' := Iff.rfl }
        refine ⟨hiso_univ.isTree_iff.mpr hG, fun _ ↦ ?_⟩
        rw [show e (Fin.last (k + 1)) = w by simp [e], Set.inter_univ,
          Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
        exact hdw
      · let T' : Set S := e' '' {j : Fin (k + 1) | j ≤ i₀}
        let T : Set V := e '' {j : Fin (k + 2) | j ≤ i₀.castSucc}
        have hT : ∀ z : V, z ∈ T ↔ ∃ y ∈ T', y.1 = z := fun z ↦ by
          simp only [T, T', Set.mem_image, Set.mem_ofPred]
          refine ⟨?_, ?_⟩
          · rintro ⟨j, hj, rfl⟩
            refine Fin.lastCases
              (fun h ↦ absurd h (Fin.castSucc_lt_last i₀).not_ge)
              (fun j₀ hj₀ ↦ ⟨e' j₀, ⟨j₀, Fin.castSucc_le_castSucc_iff.mp hj₀, rfl⟩,
                by simp [e, Fin.lastCases_castSucc]⟩) j hj
          · rintro ⟨y, ⟨j₀, hj₀, rfl⟩, rfl⟩
            exact ⟨j₀.castSucc, Fin.castSucc_le_castSucc_iff.mpr hj₀,
              by simp [e, Fin.lastCases_castSucc]⟩
        have hTS : ∀ z : T, z.1 ∈ S := fun z ↦ by
          obtain ⟨y, _, hy⟩ := (hT z.1).mp z.2; exact hy ▸ y.2
        have hTT' : ∀ z : T, (⟨z.1, hTS z⟩ : S) ∈ T' := fun z ↦ by
          obtain ⟨y, hyT', hy⟩ := (hT z.1).mp z.2
          exact (Subtype.ext hy.symm : (⟨z.1, hTS z⟩ : S) = y) ▸ hyT'
        let hiso : ((G.induce S).induce T') ≃g G.induce T :=
          { toEquiv :=
              { toFun := fun z ↦ ⟨z.1.1, (hT z.1.1).mpr ⟨z.1, z.2, rfl⟩⟩
                invFun := fun z ↦ ⟨⟨z.1, hTS z⟩, hTT' z⟩
                left_inv := fun _ ↦ by ext; rfl
                right_inv := fun _ ↦ by ext; rfl }
            map_rel_iff' := Iff.rfl }
        obtain ⟨htree_i₀, hdeg_i₀⟩ := he' i₀
        refine ⟨hiso.isTree_iff.mp htree_i₀, fun hi₀ ↦ ?_⟩
        have hei₀ : e i₀.castSucc = (e' i₀).1 := by simp [e, Fin.lastCases_castSucc]
        let eqvN : (((G.induce S).neighborSet (e' i₀) ∩ T') : Set S) ≃
            ((G.neighborSet (e i₀.castSucc) ∩ T) : Set V) :=
          { toFun := fun z ↦ ⟨z.1.1, ⟨by simpa [hei₀] using z.2.1,
              (hT z.1.1).mpr ⟨z.1, z.2.2, rfl⟩⟩⟩
            invFun := fun z ↦ ⟨⟨z.1, hTS ⟨z.1, z.2.2⟩⟩,
              ⟨by simpa [hei₀] using z.2.1, hTT' ⟨z.1, z.2.2⟩⟩⟩
            left_inv := fun _ ↦ by ext; rfl
            right_inv := fun _ ↦ by ext; rfl }
        rw [← Nat.card_congr eqvN]
        exact hdeg_i₀ hi₀

/-- For every finite tree poset $P$ and $x \in P$, there exists a tree peeling order
$e : \mathrm{Fin}\,|P| \simeq P$ starting at $x$. -/
theorem exists_tree_peeling_order {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) :
    ∃ e : Fin (Nat.card P) ≃ P, IsTreePeelingOrder P x e := by
  have _ : Nonempty P := hP.nonempty
  have hpos : 0 < Nat.card P := Nat.card_pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.card P = k + 1 := ⟨Nat.card P - 1, by omega⟩
  obtain ⟨e', he'0, he'⟩ :=
    exists_graph_peeling_order k (SimpleGraph.hasse P) ((isTreePoset_iff P).mp hP) x hk
  let castFin : Fin (Nat.card P) ≃ Fin (k + 1) := finCongr hk
  let e : Fin (Nat.card P) ≃ P := castFin.trans e'
  refine ⟨e, hpos, by simpa [e, castFin] using he'0, fun i ↦ ?_⟩
  have himg : e '' {j : Fin (Nat.card P) | j ≤ i} =
      e' '' {j : Fin (k + 1) | j ≤ castFin i} := by
    ext z
    simp only [e, Equiv.trans_apply, Set.mem_image, Set.mem_ofPred]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨castFin j, hj, h⟩,
      fun ⟨j', hj', h⟩ ↦ ⟨castFin.symm j', hj', by simpa using h⟩⟩
  obtain ⟨ht, hd⟩ := he' (castFin i)
  rw [himg]
  exact ⟨ht, fun hi ↦ by simpa [e] using hd hi⟩

/-- Every finite nonempty standard chain `Fin (n + 1)` is a tree poset. -/
theorem isTreePoset_fin_succ (n : ℕ) : IsTreePoset (Fin (n + 1)) :=
  (isTreePoset_iff _).mpr (SimpleGraph.isTree_pathGraph_add_one n)

/-- Root-degree witness at $i = 0$: on the non-degenerate $3$-element tree poset `Fin 3`, for
every bijection $e : \mathrm{Fin}\,3 \simeq \mathrm{Fin}\,3$, the initial vertex $e(0)$ has
$0$ neighbors in $\mathrm{Ha}(\mathrm{Fin}\,3)[\{e(0)\}]$. -/
theorem tree_peeling_root_degree_zero (e : Fin 3 ≃ Fin 3) :
    Nat.card (((SimpleGraph.hasse (Fin 3)).neighborSet (e 0) ∩
      (e '' {j : Fin 3 | j ≤ 0})) : Set (Fin 3)) = 0 := by
  have hempty : (((SimpleGraph.hasse (Fin 3)).neighborSet (e 0) ∩
      (e '' {j : Fin 3 | j ≤ 0})) : Set (Fin 3)) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_image, Set.mem_ofPred,
      Fin.le_zero_iff, exists_eq_left, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hadj rfl
    exact (SimpleGraph.hasse (Fin 3)).loopless.irrefl _ hadj
  rw [hempty]
  simp

/-- Counterexample witness showing that requiring degree $1$ at every $i \in \mathrm{Fin}\,3$
(including $i = 0$) in an induced-tree ordering with $e(0) = 0$ fails on the $3$-element chain
`Fin 3`. -/
theorem not_exists_literal_tree_peeling_order :
    ¬ ∃ e : Fin 3 ≃ Fin 3,
      e 0 = 0 ∧
      ∀ i : Fin 3,
        ((SimpleGraph.hasse (Fin 3)).induce (e '' {j : Fin 3 | j ≤ i})).IsTree ∧
        Nat.card (((SimpleGraph.hasse (Fin 3)).neighborSet (e i) ∩
          (e '' {j : Fin 3 | j ≤ i})) : Set (Fin 3)) = 1 := by
  rintro ⟨e, _, hall⟩
  have hcard := (hall 0).2
  rw [tree_peeling_root_degree_zero e] at hcard
  exact absurd hcard (by decide)

/-- Strengthening of `not_exists_literal_tree_peeling_order` without prescribing $e(0) = 0$. -/
theorem not_exists_literal_tree_peeling_order_of_nontrivial :
    ¬ ∃ e : Fin 3 ≃ Fin 3,
      ∀ i : Fin 3,
        ((SimpleGraph.hasse (Fin 3)).induce (e '' {j : Fin 3 | j ≤ i})).IsTree ∧
        Nat.card (((SimpleGraph.hasse (Fin 3)).neighborSet (e i) ∩
          (e '' {j : Fin 3 | j ≤ i})) : Set (Fin 3)) = 1 := by
  rintro ⟨e, hall⟩
  have hcard := (hall 0).2
  rw [tree_peeling_root_degree_zero e] at hcard
  exact absurd hcard (by decide)

/-! ### Unique parent in a peeling order and distance properties on tree posets -/

private lemma isTree_walk_isPath_length_eq_dist {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hqlen⟩ := hG.connected.exists_walk_length_eq_dist u v
  have hq : q.IsPath := q.isPath_of_length_eq_dist hqlen
  have heq : (⟨p, hp⟩ : G.Path u v) = ⟨q, hq⟩ := (hG.isAcyclic.subsingleton_path u v).elim _ _
  rw [Subtype.mk.inj heq, hqlen]

/-- In a peeling order of a partial order $P$, for every $i > 0$ there is a unique $j < i$
adjacent to $e(i)$ in $\mathrm{Ha}(P)$. -/
theorem IsTreePeelingOrder.existsUnique_adj_lt {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i : Fin m} (hi : 0 < i.1) :
    ∃! j : Fin m, j < i ∧ (SimpleGraph.hasse P).Adj (e i) (e j) := by
  obtain ⟨_, _, hstep⟩ := he
  let S : Set P := (SimpleGraph.hasse P).neighborSet (e i) ∩ (e '' {j : Fin m | j ≤ i})
  have hcard : Nat.card S = 1 := (hstep i).2 hi
  have _ : Finite S := by
    have _ : Finite (e '' {j : Fin m | j ≤ i}) := Set.toFinite _
    exact Finite.Set.subset _ Set.inter_subset_right
  obtain ⟨y, hyS, hy_uniq⟩ : ∃! y : P, y ∈ S := by
    have hposS : 0 < Nat.card S := by rw [hcard]; exact Nat.zero_lt_one
    have hne : Nonempty S := (Nat.card_pos_iff.mp hposS).1
    have hsub : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact ⟨hne.some.1, hne.some.2, fun z hz ↦ congrArg Subtype.val (hsub.elim ⟨z, hz⟩ hne.some)⟩
  obtain ⟨hy_adj, j, hj_le, rfl⟩ := hyS
  have hj_lt : j < i := lt_of_le_of_ne hj_le fun hji ↦ by
    subst hji; exact (SimpleGraph.hasse P).loopless.irrefl (e j) hy_adj
  exact ⟨j, ⟨hj_lt, hy_adj⟩, fun k ⟨hk_lt, hk_adj⟩ ↦
    e.injective (hy_uniq (e k) ⟨hk_adj, k, hk_lt.le, rfl⟩)⟩

/-- The unique earlier index $j < i$ adjacent to $e(i)$ in $\mathrm{Ha}(P)$ for $i > 0$. -/
noncomputable def peelingParent {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i : Fin m} (hi : 0 < i.1) : Fin m :=
  (he.existsUnique_adj_lt hi).choose

/-- `peelingParent` is strictly smaller than $i$. -/
theorem peelingParent_lt {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i : Fin m} (hi : 0 < i.1) :
    peelingParent he hi < i :=
  (he.existsUnique_adj_lt hi).choose_spec.1.1

/-- $e(i)$ and $e(\mathrm{peelingParent}\,i)$ are adjacent in $\mathrm{Ha}(P)$. -/
theorem peelingParent_adj {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i : Fin m} (hi : 0 < i.1) :
    (SimpleGraph.hasse P).Adj (e i) (e (peelingParent he hi)) :=
  (he.existsUnique_adj_lt hi).choose_spec.1.2

/-- Any $j < i$ with $e(i)$ adjacent to $e(j)$ in $\mathrm{Ha}(P)$ equals `peelingParent`. -/
theorem eq_peelingParent_of_lt_of_adj {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i j : Fin m} (hj : j < i)
    (hadj : (SimpleGraph.hasse P).Adj (e i) (e j)) :
    j = peelingParent he (Nat.lt_of_le_of_lt (Nat.zero_le j.1) hj) :=
  (he.existsUnique_adj_lt (Nat.lt_of_le_of_lt (Nat.zero_le j.1) hj)).choose_spec.2 j ⟨hj, hadj⟩

/-- In a tree poset $P$ with peeling order $e$ starting at $x$, the Hasse distance from $x$ to
$e(i)$ is one more than the Hasse distance from $x$ to $e(\mathrm{peelingParent}\,i)$. -/
theorem dist_eq_dist_peelingParent_add_one {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) {i : Fin m} (hi : 0 < i.1) :
    (SimpleGraph.hasse P).dist x (e i) =
      (SimpleGraph.hasse P).dist x (e (peelingParent he hi)) + 1 := by
  have hPtree : (SimpleGraph.hasse P).IsTree := (isTreePoset_iff P).mp hP
  let j := peelingParent he hi
  have hj_lt : j < i := peelingParent_lt he hi
  have hadj : (SimpleGraph.hasse P).Adj (e i) (e j) := peelingParent_adj he hi
  obtain ⟨hm, he0, hstep⟩ := he
  let Sj : Set P := e '' {k : Fin m | k ≤ j}
  have htree_j : ((SimpleGraph.hasse P).induce Sj).IsTree := (hstep j).1
  have hx_mem : x ∈ Sj := ⟨⟨0, hm⟩, Fin.mk_le_of_le_val (Nat.zero_le j.1), he0⟩
  have hej_mem : e j ∈ Sj := ⟨j, show j ≤ j from le_rfl, rfl⟩
  obtain ⟨p_sub, hp_sub⟩ := htree_j.connected.exists_isPath ⟨x, hx_mem⟩ ⟨e j, hej_mem⟩
  let emb : (SimpleGraph.hasse P).induce Sj ↪g SimpleGraph.hasse P :=
    SimpleGraph.Embedding.induce Sj
  let p : (SimpleGraph.hasse P).Walk x (e j) := p_sub.map emb.toHom
  have hp : p.IsPath := hp_sub.map emb.injective
  have hei_not_mem : e i ∉ p.support := by
    intro hmem
    have hmem' : e i ∈ (p_sub.map emb.toHom).support := hmem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem'
    obtain ⟨z, _, hz⟩ := hmem'
    rcases z.2 with ⟨k, hk, hkeq⟩
    exact hj_lt.not_ge ((e.injective (hkeq.trans hz)) ▸ hk)
  have hq : (p.concat hadj.symm).IsPath := hp.concat hei_not_mem hadj.symm
  have hlen_p : p.length = (SimpleGraph.hasse P).dist x (e j) :=
    isTree_walk_isPath_length_eq_dist hPtree hp
  have hlen_q : (p.concat hadj.symm).length = (SimpleGraph.hasse P).dist x (e i) :=
    isTree_walk_isPath_length_eq_dist hPtree hq
  rw [SimpleGraph.Walk.length_concat, hlen_p] at hlen_q
  exact hlen_q.symm

/-! ### Definition 2.3: Canonical carrier and covering steps of $P(x, t)$ -/

/-- The canonical order-independent carrier of the $t$-blowup $P(x, t)$ of $P$ centered at $x$:
each element $y \in P$ is replaced by $t^{d(x, y)}$ copies indexed by tuples
$\mathrm{Fin}\,d(x, y) \to \mathrm{Fin}\,t$. -/
@[expose] def TreeBlowup (P : Type*) [PartialOrder P] (x : P) (t : ℕ) : Type _ :=
  Σ y : P, (Fin ((SimpleGraph.hasse P).dist x y) → Fin t)

private lemma treeBlowup_ext {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} (h1 : u.1 = v.1)
    (h2 : ∀ (k : ℕ) (hku : k < (SimpleGraph.hasse P).dist x u.1)
      (hkv : k < (SimpleGraph.hasse P).dist x v.1),
      u.2 ⟨k, hku⟩ = v.2 ⟨k, hkv⟩) : u = v := by
  rcases u with ⟨y₁, f₁⟩
  rcases v with ⟨y₂, f₂⟩
  dsimp at h1 h2
  subst h1
  congr
  exact funext fun ⟨k, hk⟩ ↦ h2 k hk hk

/-- Single covering step in `TreeBlowup P x t`: `u.1 ⋖ v.1` in $P$, the Hasse distances from $x$
differ by $1$, and the longer tuple extends the shorter tuple on all shared prefix coordinates. -/
def TreeBlowupStep (P : Type*) [PartialOrder P] (x : P) (t : ℕ)
    (u v : TreeBlowup P x t) : Prop :=
  (u.1 : P) ⋖ (v.1 : P) ∧
    ((∃ hd : (SimpleGraph.hasse P).dist x v.1 = (SimpleGraph.hasse P).dist x u.1 + 1,
        ∀ k : Fin ((SimpleGraph.hasse P).dist x u.1),
          (v.2 ⟨k.1, by omega⟩ : Fin t) = u.2 k) ∨
      (∃ hd : (SimpleGraph.hasse P).dist x u.1 = (SimpleGraph.hasse P).dist x v.1 + 1,
        ∀ k : Fin ((SimpleGraph.hasse P).dist x v.1),
          (u.2 ⟨k.1, by omega⟩ : Fin t) = v.2 k))

/-- Definitional unfolding of `TreeBlowupStep`. -/
theorem treeBlowupStep_def (P : Type*) [PartialOrder P] (x : P) (t : ℕ)
    (u v : TreeBlowup P x t) :
    TreeBlowupStep P x t u v =
      (u.1 ⋖ v.1 ∧
        ((∃ hd : (SimpleGraph.hasse P).dist x v.1 = (SimpleGraph.hasse P).dist x u.1 + 1,
            ∀ k : Fin ((SimpleGraph.hasse P).dist x u.1), v.2 ⟨k.1, by omega⟩ = u.2 k) ∨
          (∃ hd : (SimpleGraph.hasse P).dist x u.1 = (SimpleGraph.hasse P).dist x v.1 + 1,
            ∀ k : Fin ((SimpleGraph.hasse P).dist x v.1), u.2 ⟨k.1, by omega⟩ = v.2 k))) := by
  rfl

@[simp, grind =]
lemma treeBlowupStep_iff (P : Type*) [PartialOrder P] (x : P) (t : ℕ)
    (u v : TreeBlowup P x t) :
    TreeBlowupStep P x t u v ↔
      u.1 ⋖ v.1 ∧
        ((∃ hd : (SimpleGraph.hasse P).dist x v.1 = (SimpleGraph.hasse P).dist x u.1 + 1,
            ∀ k : Fin ((SimpleGraph.hasse P).dist x u.1), v.2 ⟨k.1, by omega⟩ = u.2 k) ∨
          (∃ hd : (SimpleGraph.hasse P).dist x u.1 = (SimpleGraph.hasse P).dist x v.1 + 1,
            ∀ k : Fin ((SimpleGraph.hasse P).dist x v.1), u.2 ⟨k.1, by omega⟩ = v.2 k)) := by
  rfl

private lemma eq_or_fst_lt_of_reflTransGen_step {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} (h : Relation.ReflTransGen (TreeBlowupStep P x t) u v) :
    u = v ∨ u.1 < v.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | hlt
    · exact Or.inr hstep.1.lt
    · exact Or.inr (hlt.trans hstep.1.lt)

/-- The partial order on `TreeBlowup P x t` generated as the reflexive-transitive closure of
`TreeBlowupStep P x t`. -/
instance instPartialOrderTreeBlowup {P : Type*} [PartialOrder P] (x : P) (t : ℕ) :
    PartialOrder (TreeBlowup P x t) where
  le := Relation.ReflTransGen (TreeBlowupStep P x t)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm u v huv hvu := by
    rcases eq_or_fst_lt_of_reflTransGen_step huv with rfl | hlt1
    · rfl
    · rcases eq_or_fst_lt_of_reflTransGen_step hvu with rfl | hlt2
      · rfl
      · exact False.elim (lt_asymm hlt1 hlt2)

/-- Finiteness of `TreeBlowup P x t` for any finite partial order $P$. -/
instance instFiniteTreeBlowup {P : Type*} [PartialOrder P] [Finite P] (x : P) (t : ℕ) :
    Finite (TreeBlowup P x t) :=
  inferInstanceAs (Finite (Σ y : P, Fin ((SimpleGraph.hasse P).dist x y) → Fin t))

/-- Definitional characterization of `≤` on `TreeBlowup P x t`. -/
theorem treeBlowup_le_iff {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} :
    u ≤ v ↔ Relation.ReflTransGen (TreeBlowupStep P x t) u v := by
  rfl

/-- Projection to the base poset $P$ is monotone on `TreeBlowup P x t`. -/
theorem treeBlowup_fst_le_of_le {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} (h : u ≤ v) : u.1 ≤ v.1 := by
  rcases eq_or_fst_lt_of_reflTransGen_step h with rfl | hlt
  · exact le_rfl
  · exact hlt.le

/-- Projection to the base poset $P$ is strictly monotone on strict inequalities in
`TreeBlowup P x t`. -/
theorem treeBlowup_fst_lt_of_lt {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} (h : u < v) : u.1 < v.1 := by
  rcases eq_or_fst_lt_of_reflTransGen_step h.le with rfl | hlt
  · exact False.elim (h.ne rfl)
  · exact hlt

/-- Covering relations in `TreeBlowup P x t` coincide with `TreeBlowupStep P x t`. -/
@[simp, grind =]
theorem treeBlowup_covBy_iff {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u v : TreeBlowup P x t} :
    u ⋖ v ↔ TreeBlowupStep P x t u v := by
  constructor
  · intro hcov
    rcases Relation.ReflTransGen.cases_head hcov.le with rfl | ⟨w, hstep, hwv⟩
    · exact False.elim (hcov.ne rfl)
    · have huw : u < w := lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun heq ↦ by
        rw [heq] at hstep; exact hstep.1.ne rfl
      have hwv_le : w ≤ v := hwv
      rcases eq_or_lt_of_le hwv_le with rfl | hwv_lt
      · exact hstep
      · exact False.elim (hcov.2 huw hwv_lt)
  · intro hstep
    have huv : u < v := lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun heq ↦ by
      rw [heq] at hstep; exact hstep.1.ne rfl
    exact ⟨huv, fun w huw hwv ↦ hstep.1.2 (treeBlowup_fst_lt_of_lt huw)
      (treeBlowup_fst_lt_of_lt hwv)⟩

/-! ### Canonical root, fiber blocks $V_{i, k}$, and base-$t$ indexed isomorphism -/

/-- The unique copy $x_{1, 1}$ of the center $x$ in `TreeBlowup P x t`. -/
noncomputable def treeBlowupRoot (P : Type*) [PartialOrder P] (x : P) (t : ℕ) :
    TreeBlowup P x t :=
  ⟨(x : P), fun k : Fin ((SimpleGraph.hasse P).dist x x) ↦
    (Fin.elim0 (Fin.cast SimpleGraph.dist_self k) : Fin t)⟩

@[simp]
lemma treeBlowupRoot_fst (P : Type*) [PartialOrder P] (x : P) (t : ℕ) :
    (treeBlowupRoot P x t).1 = x := by
  rfl

/-- Every element of `TreeBlowup P x t` lying over $x$ equals `treeBlowupRoot P x t`. -/
theorem eq_treeBlowupRoot_of_fst_eq {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u : TreeBlowup P x t} (hu : u.1 = x) : u = treeBlowupRoot P x t := by
  refine treeBlowup_ext hu fun k hku _ ↦ ?_
  rw [hu, SimpleGraph.dist_self] at hku
  omega

/-- Given a blowup element `u` over $z \in P$, a vertex $y \in P$ with
$d(x, y) = d(x, z) + 1$, and a digit $r \in \mathrm{Fin}\,t$, form the $r$-th child of `u` in
the fiber over $y$ by appending $r$ to `u.2`. -/
noncomputable def treeBlowupChild {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1)
    (r : Fin t) : TreeBlowup P x t :=
  ⟨y, fun k ↦ Fin.lastCases r u.2 (Fin.cast hd k)⟩

@[simp]
lemma treeBlowupChild_fst {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1)
    (r : Fin t) : (treeBlowupChild u y hd r).1 = y := by
  rfl

/-- `treeBlowupChild u y hd` is injective in the last digit $r \in \mathrm{Fin}\,t$. -/
theorem treeBlowupChild_injective {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1) :
    Function.Injective (treeBlowupChild u y hd) := by
  intro r₁ r₂ heq
  let g (r : Fin t) : Fin ((SimpleGraph.hasse P).dist x y) → Fin t :=
    fun k ↦ Fin.lastCases r u.2 (Fin.cast hd k)
  change (⟨y, g r₁⟩ : Σ z : P, Fin ((SimpleGraph.hasse P).dist x z) → Fin t) = ⟨y, g r₂⟩ at heq
  have hf : g r₁ = g r₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  simpa [g] using congrFun hf (Fin.cast hd.symm (Fin.last ((SimpleGraph.hasse P).dist x u.1)))

/-- The fiber block $V_{y, u}$ of size $t$ over $y$ attached to `u` in `TreeBlowup P x t`. -/
noncomputable def treeBlowupFiberBlock {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1) :
    Finset (TreeBlowup P x t) :=
  by classical exact Finset.univ.image (treeBlowupChild u y hd)

/-- Every fiber block `treeBlowupFiberBlock u y hd` has cardinality $t$. -/
@[simp]
theorem card_treeBlowupFiberBlock {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1) :
    #(treeBlowupFiberBlock u y hd) = t := by
  classical
  let f : Fin t → TreeBlowup P x t := treeBlowupChild u y hd
  change #(Finset.univ.image f) = t
  rw [Finset.card_image_of_injective _ (treeBlowupChild_injective u y hd), Finset.card_fin]

@[simp, grind =]
lemma mem_treeBlowupFiberBlock {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    {u : TreeBlowup P x t} {y : P}
    {hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1}
    {v : TreeBlowup P x t} :
    v ∈ treeBlowupFiberBlock u y hd ↔ ∃ r : Fin t, treeBlowupChild u y hd r = v := by
  classical simp [treeBlowupFiberBlock]

/-- When `u.1 ⋖ y` in $P$, `u` is covered by every `treeBlowupChild u y hd r`. -/
theorem treeBlowupStep_treeBlowupChild_of_covBy {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) {y : P} (hcov : u.1 ⋖ y)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1) (r : Fin t) :
    TreeBlowupStep P x t u (treeBlowupChild u y hd r) := by
  refine ⟨hcov, Or.inl ⟨hd, fun k ↦ ?_⟩⟩
  have hcast : Fin.cast hd ⟨k.1, by omega⟩ = k.castSucc := by ext; rfl
  change Fin.lastCases r u.2 (Fin.cast hd ⟨k.1, by omega⟩) = u.2 k
  rw [hcast, Fin.lastCases_castSucc]

/-- When `y ⋖ u.1` in $P$, every `treeBlowupChild u y hd r` is covered by `u`. -/
theorem treeBlowupStep_of_covBy_treeBlowupChild {P : Type*} [PartialOrder P] {x : P} {t : ℕ}
    (u : TreeBlowup P x t) {y : P} (hcov : y ⋖ u.1)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1) (r : Fin t) :
    TreeBlowupStep P x t (treeBlowupChild u y hd r) u := by
  refine ⟨hcov, Or.inr ⟨hd, fun k ↦ ?_⟩⟩
  have hcast : Fin.cast hd ⟨k.1, by omega⟩ = k.castSucc := by ext; rfl
  change Fin.lastCases r u.2 (Fin.cast hd ⟨k.1, by omega⟩) = u.2 k
  rw [hcast, Fin.lastCases_castSucc]

/-- Big-endian base-$t$ bijection $(\mathrm{Fin}\,d \to \mathrm{Fin}\,t) \simeq
\mathrm{Fin}\,(t^d)$ identifying prefix-extension of $d$-tuples with contiguous size-$t$
blocks $\{k t + r : r \in \mathrm{Fin}\,t\}$. -/
def baseDigitsEquiv (t : ℕ) : ∀ d : ℕ, (Fin d → Fin t) ≃ Fin (t ^ d)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ k ↦ Fin.elim0 k
      left_inv := fun _ ↦ funext fun k ↦ Fin.elim0 k
      right_inv := fun c ↦ Fin.ext (by dsimp; have hc : c.1 < 1 := c.2; omega) }
  | d + 1 =>
    { toFun := fun f ↦
        let prev := baseDigitsEquiv t d (fun k ↦ f k.castSucc)
        let last := f (Fin.last d)
        ⟨prev.1 * t + last.1, by
          have hpow : t ^ (d + 1) = t ^ d * t := pow_succ t d
          have hle := Nat.mul_le_mul_right t (Nat.succ_le_of_lt prev.2)
          have := last.2; linarith⟩
      invFun := fun c ↦
        have ht : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          have hc : c.1 < t ^ (d + 1) := c.2
          have hpow0 : t ^ (d + 1) = 0 := by rw [ht0, Nat.zero_pow (Nat.succ_pos d)]
          omega
        let q : Fin (t ^ d) := ⟨c.1 / t,
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact c.2)⟩
        Fin.lastCases ⟨c.1 % t, Nat.mod_lt c.1 ht⟩ ((baseDigitsEquiv t d).symm q)
      left_inv := fun f ↦ by
        let prev := baseDigitsEquiv t d (fun k ↦ f k.castSucc)
        let last := f (Fin.last d)
        have ht : 0 < t := Nat.zero_lt_of_lt last.2
        have hdiv : (prev.1 * t + last.1) / t = prev.1 := by
          rw [mul_comm prev.1 t, Nat.mul_add_div ht, Nat.div_eq_of_lt last.2, add_zero]
        have hmod : (prev.1 * t + last.1) % t = last.1 := by
          rw [mul_comm prev.1 t, Nat.mul_add_mod, Nat.mod_eq_of_lt last.2]
        ext k
        refine Fin.lastCases (by simp [prev, last, hmod]) (fun j ↦ ?_) k
        dsimp
        rw [Fin.lastCases_castSucc]
        have hq : (⟨(prev.1 * t + last.1) / t,
            Nat.div_lt_of_lt_mul (by
              rw [mul_comm t (t ^ d)]
              have hle := Nat.mul_le_mul_right t (Nat.succ_le_of_lt prev.2)
              have := last.2; linarith)⟩ : Fin (t ^ d)) = prev := Fin.ext hdiv
        rw [hq]
        exact congrArg Fin.val (congrFun ((baseDigitsEquiv t d).symm_apply_apply _) j)
      right_inv := fun c ↦ by
        have ht : 0 < t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          have hc : c.1 < t ^ (d + 1) := c.2
          have hpow0 : t ^ (d + 1) = 0 := by rw [ht0, Nat.zero_pow (Nat.succ_pos d)]
          omega
        ext
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Equiv.apply_symm_apply]
        have := Nat.div_add_mod c.1 t; linarith }

private lemma baseDigitsEquiv_val_congr {t d₁ d₂ : ℕ} {f₁ : Fin d₁ → Fin t}
    {f₂ : Fin d₂ → Fin t} (hd : d₁ = d₂)
    (hf : ∀ (k : ℕ) (h₁ : k < d₁) (h₂ : k < d₂), f₁ ⟨k, h₁⟩ = f₂ ⟨k, h₂⟩) :
    (baseDigitsEquiv t d₁ f₁).1 = (baseDigitsEquiv t d₂ f₂).1 := by
  subst hd
  rw [show f₁ = f₂ from funext fun ⟨k, hk⟩ ↦ hf k hk hk]

private lemma sigma_fin_ext {α : Type*} {n : α → ℕ} {a b : Σ x : α, Fin (n x)}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨_, ⟨_, _⟩⟩; rcases b with ⟨_, ⟨_, _⟩⟩; dsimp at h1 h2; subst h1 h2; rfl

/-- Indexed blowup carrier $\Sigma_{i : \mathrm{Fin}\,m} \mathrm{Fin}\,(t^{d(x, e(i))})$
associated to a peeling order $e : \mathrm{Fin}\,m \simeq P$. -/
@[expose] def IndexedTreeBlowup (P : Type*) [PartialOrder P] (x : P) {m : ℕ}
    (e : Fin m ≃ P) (t : ℕ) : Type :=
  Σ i : Fin m, Fin (t ^ (SimpleGraph.hasse P).dist x (e i))

/-- Construct the $r$-th element of the $k$-th contiguous fiber block $V_{i, k}$ in
`IndexedTreeBlowup P x e t`. -/
noncomputable def indexedBlowupChild {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ) {i : Fin m}
    (hi : 0 < i.1)
    (k : Fin (t ^ (SimpleGraph.hasse P).dist x (e (peelingParent he hi)))) (r : Fin t) :
    IndexedTreeBlowup P x e t :=
  ⟨i, ⟨k.1 * t + r.1, by
    rw [dist_eq_dist_peelingParent_add_one hP he hi, pow_succ]
    have hle := Nat.mul_le_mul_right t (Nat.succ_le_of_lt k.2)
    have := r.2; linarith⟩⟩

/-- The $k$-th contiguous fiber block $V_{i, k} = \{k t + r : r \in \mathrm{Fin}\,t\}$ in
`IndexedTreeBlowup P x e t` over $e(i)$ for $i > 0$. -/
noncomputable def indexedBlowupFiberBlock {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ) {i : Fin m}
    (hi : 0 < i.1)
    (k : Fin (t ^ (SimpleGraph.hasse P).dist x (e (peelingParent he hi)))) :
    Finset (IndexedTreeBlowup P x e t) :=
  by classical exact Finset.univ.image (indexedBlowupChild hP he t hi k)

/-- Every indexed fiber block $V_{i, k}$ has cardinality $t$. -/
@[simp]
theorem card_indexedBlowupFiberBlock {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ) {i : Fin m}
    (hi : 0 < i.1)
    (k : Fin (t ^ (SimpleGraph.hasse P).dist x (e (peelingParent he hi)))) :
    #(indexedBlowupFiberBlock hP he t hi k) = t := by
  classical
  let f : Fin t → IndexedTreeBlowup P x e t := indexedBlowupChild hP he t hi k
  change #(Finset.univ.image f) = t
  rw [Finset.card_image_of_injective, Finset.card_fin]
  intro r₁ r₂ heq
  have hval := congrArg (fun z : IndexedTreeBlowup P x e t ↦ z.2.1) heq
  dsimp [f, indexedBlowupChild] at hval; ext; omega

@[simp, grind =]
lemma mem_indexedBlowupFiberBlock {P : Type*} [PartialOrder P] {hP : IsTreePoset P}
    {x : P} {m : ℕ} {e : Fin m ≃ P} {he : IsTreePeelingOrder P x e} {t : ℕ} {i : Fin m}
    {hi : 0 < i.1}
    {k : Fin (t ^ (SimpleGraph.hasse P).dist x (e (peelingParent he hi)))}
    {v : IndexedTreeBlowup P x e t} :
    v ∈ indexedBlowupFiberBlock hP he t hi k ↔
      v.1 = i ∧ ∃ r : Fin t, v.2.1 = k.1 * t + r.1 := by
  classical
  simp only [indexedBlowupFiberBlock, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ ⟨rfl, r, rfl⟩,
    fun ⟨h1, r, h2⟩ ↦ ⟨r, sigma_fin_ext h1.symm h2.symm⟩⟩

/-- Covering step on `IndexedTreeBlowup P x e t` along a peeling order $e$. -/
def IndexedTreeBlowupStep {P : Type*} [PartialOrder P] (hP : IsTreePoset P) {x : P} {m : ℕ}
    {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ)
    (u v : IndexedTreeBlowup P x e t) : Prop :=
  (∃ hv : 0 < v.1.1, ∃ hup : u.1 = peelingParent he hv,
      e u.1 ⋖ e v.1 ∧
      v ∈ indexedBlowupFiberBlock hP he t hv (Fin.cast (by rw [hup]) u.2)) ∨
    (∃ hu : 0 < u.1.1, ∃ hvp : v.1 = peelingParent he hu,
      e u.1 ⋖ e v.1 ∧
      u ∈ indexedBlowupFiberBlock hP he t hu (Fin.cast (by rw [hvp]) v.2))

private lemma eq_or_lt_of_reflTransGen_indexed {P : Type*} [PartialOrder P] {hP : IsTreePoset P}
    {x : P} {m : ℕ} {e : Fin m ≃ P} {he : IsTreePeelingOrder P x e} {t : ℕ}
    {u v : IndexedTreeBlowup P x e t}
    (h : Relation.ReflTransGen (IndexedTreeBlowupStep hP he t) u v) :
    u = v ∨ e u.1 < e v.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hstep ih =>
    have hlt_step : e b.1 < e c.1 := by
      rcases hstep with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ <;> exact hc.lt
    rcases ih with rfl | hlt
    · exact Or.inr hlt_step
    · exact Or.inr (hlt.trans hlt_step)

/-- The partial order on `IndexedTreeBlowup P x e t` generated by `IndexedTreeBlowupStep`. -/
@[instance_reducible]
def indexedTreeBlowupPartialOrder {P : Type*} [PartialOrder P] (hP : IsTreePoset P) {x : P}
    {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ) :
    PartialOrder (IndexedTreeBlowup P x e t) where
  le := Relation.ReflTransGen (IndexedTreeBlowupStep hP he t)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm u v huv hvu := by
    rcases eq_or_lt_of_reflTransGen_indexed huv with rfl | h1
    · rfl
    · rcases eq_or_lt_of_reflTransGen_indexed hvu with rfl | h2
      · rfl
      · exact False.elim (lt_asymm h1 h2)

/-- Underlying bijection `TreeBlowup P x t ≃ IndexedTreeBlowup P x e t` via $e^{-1}$ and
big-endian base-$t$ encoding. -/
noncomputable def treeBlowupIndexedEquiv {P : Type*} [PartialOrder P] (x : P) {m : ℕ}
    (e : Fin m ≃ P) (t : ℕ) : TreeBlowup P x t ≃ IndexedTreeBlowup P x e t where
  toFun u :=
    ⟨e.symm u.1, baseDigitsEquiv t _ (fun k ↦ u.2 (Fin.cast (by simp) k))⟩
  invFun v :=
    ⟨e v.1, fun k ↦ (baseDigitsEquiv t _).symm v.2 k⟩
  left_inv u := treeBlowup_ext (e.apply_symm_apply u.1) fun _ _ _ ↦ by
    dsimp; rw [Equiv.symm_apply_apply]; rfl
  right_inv := fun ⟨i, c⟩ ↦ sigma_fin_ext (e.symm_apply_apply i) <| by
    dsimp
    have hcongr := baseDigitsEquiv_val_congr (t := t)
      (d₁ := (SimpleGraph.hasse P).dist x (e (e.symm (e i))))
      (d₂ := (SimpleGraph.hasse P).dist x (e i)) (by simp)
      (f₁ := fun k ↦ (baseDigitsEquiv t ((SimpleGraph.hasse P).dist x (e i))).symm c
        (Fin.cast (by simp) k))
      (f₂ := (baseDigitsEquiv t ((SimpleGraph.hasse P).dist x (e i))).symm c)
      (fun _ _ _ ↦ rfl)
    rw [hcongr, Equiv.apply_symm_apply]

private lemma indexedFiber_iff_prefix {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ)
    (a b : TreeBlowup P x t) (hadj : (SimpleGraph.hasse P).Adj a.1 b.1) :
    (∃ hd : (SimpleGraph.hasse P).dist x b.1 = (SimpleGraph.hasse P).dist x a.1 + 1,
        ∀ k : Fin ((SimpleGraph.hasse P).dist x a.1), b.2 ⟨k.1, by omega⟩ = a.2 k) ↔
      (∃ hb : 0 < (treeBlowupIndexedEquiv x e t b).1.1,
        ∃ hap : (treeBlowupIndexedEquiv x e t a).1 = peelingParent he hb,
          treeBlowupIndexedEquiv x e t b ∈ indexedBlowupFiberBlock hP he t hb
            (Fin.cast (by rw [hap]) (treeBlowupIndexedEquiv x e t a).2)) := by
  let ia := treeBlowupIndexedEquiv x e t a
  let ib := treeBlowupIndexedEquiv x e t b
  have hea : e ia.1 = a.1 := e.apply_symm_apply a.1
  have heb : e ib.1 = b.1 := e.apply_symm_apply b.1
  have hadj_e : (SimpleGraph.hasse P).Adj (e ib.1) (e ia.1) := by
    rw [hea, heb]; exact hadj.symm
  constructor
  · rintro ⟨hd, hpref⟩
    have hib_lt : ia.1 < ib.1 := by
      rcases lt_trichotomy ia.1 ib.1 with hlt | heq | hgt
      · exact hlt
      · exact False.elim ((SimpleGraph.hasse P).loopless.irrefl a.1
          ((hea.symm.trans ((congrArg e heq).trans heb)) ▸ hadj))
      · exfalso
        have hia_pos : 0 < ia.1.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        have hib_p := eq_peelingParent_of_lt_of_adj he hgt hadj_e.symm
        have hd' := dist_eq_dist_peelingParent_add_one hP he hia_pos
        rw [← hib_p, hea, heb] at hd'; omega
    have hib_pos : 0 < ib.1.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hib_lt
    have hap : ia.1 = peelingParent he hib_pos := eq_peelingParent_of_lt_of_adj he hib_lt hadj_e
    refine ⟨hib_pos, hap, mem_indexedBlowupFiberBlock.mpr ⟨rfl, ?_⟩⟩
    let da := (SimpleGraph.hasse P).dist x a.1
    let fb : Fin (da + 1) → Fin t := fun k ↦ b.2 ⟨k.1, by omega⟩
    refine ⟨fb (Fin.last da), ?_⟩
    have hib_val : ib.2.1 = (baseDigitsEquiv t (da + 1) fb).1 :=
      baseDigitsEquiv_val_congr ((congrArg ((SimpleGraph.hasse P).dist x) heb).trans hd)
        (fun _ _ _ ↦ rfl)
    have hia_val : ia.2.1 = (baseDigitsEquiv t da (fun k ↦ fb k.castSucc)).1 :=
      baseDigitsEquiv_val_congr (congrArg ((SimpleGraph.hasse P).dist x) hea)
        (fun k _ h2 ↦ (hpref ⟨k, h2⟩).symm)
    change ib.2.1 = ia.2.1 * t + (fb (Fin.last da)).1
    rw [hib_val, hia_val]; rfl
  · rintro ⟨hib_pos, hap, hmem⟩
    obtain ⟨_, r, hr⟩ := mem_indexedBlowupFiberBlock.mp hmem
    have hd : (SimpleGraph.hasse P).dist x b.1 = (SimpleGraph.hasse P).dist x a.1 + 1 := by
      have hd' := dist_eq_dist_peelingParent_add_one hP he hib_pos
      rw [← hap, hea, heb] at hd'; exact hd'
    refine ⟨hd, fun k ↦ ?_⟩
    let da := (SimpleGraph.hasse P).dist x a.1
    let fb : Fin (da + 1) → Fin t := fun j ↦ b.2 ⟨j.1, by omega⟩
    have hib_val : ib.2.1 = (baseDigitsEquiv t (da + 1) fb).1 :=
      baseDigitsEquiv_val_congr ((congrArg ((SimpleGraph.hasse P).dist x) heb).trans hd)
        (fun _ _ _ ↦ rfl)
    have hia_val : ia.2.1 = (baseDigitsEquiv t da a.2).1 :=
      baseDigitsEquiv_val_congr (congrArg ((SimpleGraph.hasse P).dist x) hea)
        (fun _ _ _ ↦ rfl)
    change ib.2.1 = ia.2.1 * t + r.1 at hr
    rw [hib_val, hia_val] at hr
    change (baseDigitsEquiv t da (fun j ↦ fb j.castSucc)).1 * t + (fb (Fin.last da)).1 =
      (baseDigitsEquiv t da a.2).1 * t + r.1 at hr
    have ht : 0 < t := Nat.zero_lt_of_lt r.2
    have hdiv : (baseDigitsEquiv t da (fun j ↦ fb j.castSucc)).1 =
        (baseDigitsEquiv t da a.2).1 := by
      have h1 : ((baseDigitsEquiv t da (fun j ↦ fb j.castSucc)).1 * t +
          (fb (Fin.last da)).1) / t = (baseDigitsEquiv t da (fun j ↦ fb j.castSucc)).1 := by
        rw [mul_comm _ t, Nat.mul_add_div ht, Nat.div_eq_of_lt (fb (Fin.last da)).2, add_zero]
      have h2 : ((baseDigitsEquiv t da a.2).1 * t + r.1) / t = (baseDigitsEquiv t da a.2).1 := by
        rw [mul_comm _ t, Nat.mul_add_div ht, Nat.div_eq_of_lt r.2, add_zero]
      rw [← h1, ← h2, hr]
    exact congrFun ((baseDigitsEquiv t da).injective (Fin.ext hdiv)) k

private lemma treeBlowupStep_iff_indexedStep {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ)
    (u v : TreeBlowup P x t) :
    TreeBlowupStep P x t u v ↔
      IndexedTreeBlowupStep hP he t (treeBlowupIndexedEquiv x e t u)
        (treeBlowupIndexedEquiv x e t v) := by
  have heu : e (treeBlowupIndexedEquiv x e t u).1 = u.1 := e.apply_symm_apply u.1
  have hev : e (treeBlowupIndexedEquiv x e t v).1 = v.1 := e.apply_symm_apply v.1
  refine ⟨?_, ?_⟩
  · rintro ⟨hcov, h1 | h2⟩
    · obtain ⟨hb, hap, hm⟩ := (indexedFiber_iff_prefix hP he t u v (Or.inl hcov)).mp h1
      exact Or.inl ⟨hb, hap, by rw [heu, hev]; exact hcov, hm⟩
    · obtain ⟨ha, hbp, hm⟩ := (indexedFiber_iff_prefix hP he t v u (Or.inr hcov)).mp h2
      exact Or.inr ⟨ha, hbp, by rw [heu, hev]; exact hcov, hm⟩
  · rintro (⟨hb, hap, hcov, hm⟩ | ⟨ha, hbp, hcov, hm⟩)
    · rw [heu, hev] at hcov
      exact ⟨hcov, Or.inl ((indexedFiber_iff_prefix hP he t u v (Or.inl hcov)).mpr ⟨hb, hap, hm⟩)⟩
    · rw [heu, hev] at hcov
      exact ⟨hcov, Or.inr ((indexedFiber_iff_prefix hP he t v u (Or.inr hcov)).mpr ⟨ha, hbp, hm⟩)⟩

/-- Order isomorphism between the canonical `TreeBlowup P x t` and the indexed block
construction `IndexedTreeBlowup P x e t` for any peeling order $e$. -/
noncomputable def treeBlowupIndexedOrderIso {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e) (t : ℕ) :
    @OrderIso (TreeBlowup P x t) (IndexedTreeBlowup P x e t) _
      (indexedTreeBlowupPartialOrder hP he t).toLE := by
  let _ := indexedTreeBlowupPartialOrder hP he t
  refine { toEquiv := treeBlowupIndexedEquiv x e t, map_rel_iff' := fun {u v} ↦ ⟨?_, ?_⟩ }
  · intro hle
    have hback : ∀ a b : IndexedTreeBlowup P x e t,
        Relation.ReflTransGen (IndexedTreeBlowupStep hP he t) a b →
        (treeBlowupIndexedEquiv x e t).symm a ≤ (treeBlowupIndexedEquiv x e t).symm b := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | @tail c d _ hcd ih =>
        exact ih.trans (Relation.ReflTransGen.single
          (by rw [treeBlowupStep_iff_indexedStep hP he t]; simpa using hcd))
    simpa using hback _ _ hle
  · intro hle; induction hle with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact ih.trans (Relation.ReflTransGen.single
        ((treeBlowupStep_iff_indexedStep hP he t _ _).mp hstep))

/-- Order-independence of `IndexedTreeBlowup`: any two peeling orders $e_1, e_2$ starting at
$x$ produce order-isomorphic blowup posets. -/
noncomputable def indexedTreeBlowupOrderIso {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {m₁ m₂ : ℕ} {e₁ : Fin m₁ ≃ P} {e₂ : Fin m₂ ≃ P}
    (he₁ : IsTreePeelingOrder P x e₁) (he₂ : IsTreePeelingOrder P x e₂) (t : ℕ) :
    @OrderIso (IndexedTreeBlowup P x e₁ t) (IndexedTreeBlowup P x e₂ t)
      (indexedTreeBlowupPartialOrder hP he₁ t).toLE
      (indexedTreeBlowupPartialOrder hP he₂ t).toLE := by
  let _ := indexedTreeBlowupPartialOrder hP he₁ t
  let _ := indexedTreeBlowupPartialOrder hP he₂ t
  exact (treeBlowupIndexedOrderIso hP he₁ t).symm.trans (treeBlowupIndexedOrderIso hP he₂ t)

/-- The lexicographic strict total order $\prec_2$ on `TreeBlowup P x t` induced by a peeling
order $e : \mathrm{Fin}\,m \simeq P$. -/
def treeBlowupLexLt {P : Type*} [PartialOrder P] {x : P} {m : ℕ} (e : Fin m ≃ P) {t : ℕ}
    (u v : TreeBlowup P x t) : Prop :=
  let iu := treeBlowupIndexedEquiv x e t u
  let iv := treeBlowupIndexedEquiv x e t v
  iu.1 < iv.1 ∨ (iu.1 = iv.1 ∧ iu.2.1 < iv.2.1)

/-- Irreflexivity of $\prec_2$. -/
theorem treeBlowupLexLt_irrefl {P : Type*} [PartialOrder P] {x : P} {m : ℕ} (e : Fin m ≃ P)
    {t : ℕ} (u : TreeBlowup P x t) : ¬ treeBlowupLexLt e u u := by
  simp [treeBlowupLexLt]

/-- Transitivity of $\prec_2$. -/
theorem treeBlowupLexLt_trans {P : Type*} [PartialOrder P] {x : P} {m : ℕ} (e : Fin m ≃ P)
    {t : ℕ} {u v w : TreeBlowup P x t} (huv : treeBlowupLexLt e u v)
    (hvw : treeBlowupLexLt e v w) : treeBlowupLexLt e u w := by
  simp only [treeBlowupLexLt] at huv hvw ⊢
  rcases huv with h1 | ⟨h1, h2⟩ <;> rcases hvw with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

/-- Trichotomy of $\prec_2$ on `TreeBlowup P x t`. -/
theorem treeBlowupLexLt_trichotomous {P : Type*} [PartialOrder P] {x : P} {m : ℕ} (e : Fin m ≃ P)
    {t : ℕ} (u v : TreeBlowup P x t) :
    treeBlowupLexLt e u v ∨ u = v ∨ treeBlowupLexLt e v u := by
  simp only [treeBlowupLexLt]
  let iu := treeBlowupIndexedEquiv x e t u
  let iv := treeBlowupIndexedEquiv x e t v
  rcases lt_trichotomy iu.1 iv.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy iu.2.1 iv.2.1 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ((treeBlowupIndexedEquiv x e t).injective (sigma_fin_ext h1 h2)))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

/-- Within any fiber block $V_{y, u}$, the lexicographic order $\prec_2$ coincides with the
natural order on the last digit $r \in \mathrm{Fin}\,t$. -/
@[simp]
theorem treeBlowupLexLt_treeBlowupChild_iff {P : Type*} [PartialOrder P] {x : P} {m : ℕ}
    (e : Fin m ≃ P) {t : ℕ} (u : TreeBlowup P x t) (y : P)
    (hd : (SimpleGraph.hasse P).dist x y = (SimpleGraph.hasse P).dist x u.1 + 1)
    (r₁ r₂ : Fin t) :
    treeBlowupLexLt e (treeBlowupChild u y hd r₁) (treeBlowupChild u y hd r₂) ↔ r₁ < r₂ := by
  let du := (SimpleGraph.hasse P).dist x u.1
  let v₁ := (treeBlowupIndexedEquiv x e t (treeBlowupChild u y hd r₁)).2.1
  let v₂ := (treeBlowupIndexedEquiv x e t (treeBlowupChild u y hd r₂)).2.1
  change e.symm y < e.symm y ∨ (e.symm y = e.symm y ∧ v₁ < v₂) ↔ r₁ < r₂
  have hc_val : ∀ r : Fin t,
      (treeBlowupIndexedEquiv x e t (treeBlowupChild u y hd r)).2.1 =
        (baseDigitsEquiv t du u.2).1 * t + r.1 := by
    intro r
    let fchild : Fin ((SimpleGraph.hasse P).dist x (e (e.symm y))) → Fin t :=
      fun k ↦ Fin.lastCases r u.2 (Fin.cast (by rw [e.apply_symm_apply]; exact hd) k)
    let flast : Fin (du + 1) → Fin t := @Fin.lastCases du (fun _ ↦ Fin t) r u.2
    have hcongr : (baseDigitsEquiv t ((SimpleGraph.hasse P).dist x (e (e.symm y))) fchild).1 =
        (baseDigitsEquiv t (du + 1) flast).1 :=
      baseDigitsEquiv_val_congr ((congrArg ((SimpleGraph.hasse P).dist x)
        (e.apply_symm_apply y)).trans hd) (fun _ _ _ ↦ rfl)
    change (baseDigitsEquiv t ((SimpleGraph.hasse P).dist x (e (e.symm y))) fchild).1 = _
    rw [hcongr]
    change (baseDigitsEquiv t du (fun k : Fin du ↦ flast k.castSucc)).1 * t +
      (flast (Fin.last du)).1 = (baseDigitsEquiv t du u.2).1 * t + r.1
    simp [flast]
  simp only [lt_irrefl, true_and, false_or, v₁, v₂, hc_val, Fin.lt_def]
  omega

/-! ### Figure 2 sanity check (`PFree_Revision.tex:183-209`) -/

/-- The $4$-vertex zig-zag path poset (`x₁ > x₂`, `x₁ > x₃ < x₄`), identified with the
canonical `Order.NPoset` (`0 < 2`, `1 < 2`, `1 < 3`, so `.of 0 = x₂`, `.of 1 = x₃`,
`.of 2 = x₁`, `.of 3 = x₄`). -/
public abbrev Fig2PathPoset : Type := Order.NPoset

/-- Canonical bijection `Fin 4 ≃ Order.NPoset` tracing the Hasse path
`x₂ - x₁ - x₃ - x₄` (`.of 0` - `.of 2` - `.of 1` - `.of 3`). -/
def fig2PathEquiv : Fin 4 ≃ Order.NPoset where
  toFun
    | ⟨0, _⟩ => .of 0
    | ⟨1, _⟩ => .of 2
    | ⟨2, _⟩ => .of 1
    | ⟨3, _⟩ => .of 3
  invFun x := match x.val with
    | ⟨0, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨3, _⟩ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by rcases a with ⟨i⟩; fin_cases i <;> rfl

private lemma fig2_covBy_iff (u v : Order.NPoset) :
    u ⋖ v ↔
      (u = .of 0 ∧ v = .of 2) ∨ (u = .of 1 ∧ v = .of 2) ∨ (u = .of 1 ∧ v = .of 3) := by
  rw [covBy_iff_lt_and_eq_or_eq]
  constructor
  · rintro ⟨hlt, _⟩
    rcases u with ⟨i⟩; rcases v with ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp_all [lt_iff_le_and_ne, Order.NPoset.le_iff]
  · intro h
    have hlt : u < v := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [lt_iff_le_and_ne, Order.NPoset.le_iff]
    refine ⟨hlt, fun w huw hwv ↦ ?_⟩
    rcases u with ⟨i⟩; rcases v with ⟨j⟩; rcases w with ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Order.NPoset.le_iff]

private lemma fig2_hasse_adj_iff (a b : Order.NPoset) :
    (SimpleGraph.hasse Order.NPoset).Adj a b ↔
      (a = .of 2 ∧ b = .of 0) ∨ (a = .of 0 ∧ b = .of 2) ∨
      (a = .of 2 ∧ b = .of 1) ∨ (a = .of 1 ∧ b = .of 2) ∨
      (a = .of 1 ∧ b = .of 3) ∨ (a = .of 3 ∧ b = .of 1) := by
  rw [SimpleGraph.hasse_adj, fig2_covBy_iff a b, fig2_covBy_iff b a]
  rcases a with ⟨i⟩; rcases b with ⟨j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- `Order.NPoset` is a $4$-vertex tree poset isomorphic on Hasse diagrams to `pathGraph 4`. -/
theorem isTreePoset_nPoset : IsTreePoset Order.NPoset := by
  rw [isTreePoset_iff]
  let iso : SimpleGraph.pathGraph 4 ≃g SimpleGraph.hasse Order.NPoset :=
    { toEquiv := fig2PathEquiv
      map_rel_iff' := fun {i j} ↦ by
        rw [fig2_hasse_adj_iff, SimpleGraph.pathGraph_adj]
        fin_cases i <;> fin_cases j <;> decide }
  exact iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one 3)

/-- `Fig2PathPoset` is a $4$-vertex tree poset isomorphic on Hasse diagrams to `pathGraph 4`. -/
theorem isTreePoset_fig2PathPoset : IsTreePoset Fig2PathPoset := isTreePoset_nPoset

/-- `fig2PathEquiv` is a tree peeling order of `Fig2PathPoset` starting at `.of 0` ($x_2$). -/
theorem isTreePeelingOrder_fig2PathEquiv :
    IsTreePeelingOrder Fig2PathPoset (.of 0) fig2PathEquiv := by
  refine ⟨by decide, rfl, fun i ↦ ⟨?_, fun hi ↦ ?_⟩⟩
  · let iso : SimpleGraph.pathGraph (i.1 + 1) ≃g
        (SimpleGraph.hasse Order.NPoset).induce (fig2PathEquiv '' {j : Fin 4 | j ≤ i}) :=
      { toEquiv :=
          { toFun := fun k ↦ ⟨fig2PathEquiv ⟨k.1, by omega⟩,
              ⟨⟨k.1, by omega⟩, Fin.le_def.mpr (Nat.le_of_lt_succ k.2), rfl⟩⟩
            invFun := fun z ↦ ⟨(fig2PathEquiv.symm z.1).1, by
              obtain ⟨j, hj, hjz⟩ := z.2
              have hsymm : fig2PathEquiv.symm z.1 = j := hjz ▸ fig2PathEquiv.symm_apply_apply j
              rw [hsymm]
              exact Nat.lt_succ_of_le (Fin.le_def.mp hj)⟩
            left_inv := fun k ↦ by ext; simp
            right_inv := fun z ↦ by ext1; simp }
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.hasse Order.NPoset).Adj _ _ ↔ _
          rw [fig2_hasse_adj_iff, SimpleGraph.pathGraph_adj]
          fin_cases i <;> fin_cases a <;> fin_cases b <;> decide }
    exact iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one i.1)
  · have hset : (((SimpleGraph.hasse Order.NPoset).neighborSet (fig2PathEquiv i) ∩
        (fig2PathEquiv '' {j : Fin 4 | j ≤ i})) : Set Order.NPoset) =
          {fig2PathEquiv (i - 1)} := by
      have hsub : ∀ a b : Fin 4,
          ((SimpleGraph.hasse Order.NPoset).Adj (fig2PathEquiv a) (fig2PathEquiv b) ∧
            b ≤ a) ↔ (0 < a.1 ∧ b = a - 1) := by
        intro a b
        rw [fig2_hasse_adj_iff]
        fin_cases a <;> fin_cases b <;> decide
      ext y
      obtain ⟨b, rfl⟩ := fig2PathEquiv.surjective y
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_image,
        Set.mem_singleton_iff, fig2PathEquiv.apply_eq_iff_eq, exists_eq_right]
      exact (hsub i b).trans (by simp [hi])
    rw [hset, Nat.card_unique]

private lemma fig2_dist_of2_zero :
    (SimpleGraph.hasse Order.NPoset).dist (.of 2) (.of 0) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by rw [fig2_hasse_adj_iff]; simp)

private lemma fig2_dist_of2_one :
    (SimpleGraph.hasse Order.NPoset).dist (.of 2) (.of 1) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (by rw [fig2_hasse_adj_iff]; simp)

private lemma fig2_dist_of2_three :
    (SimpleGraph.hasse Order.NPoset).dist (.of 2) (.of 3) = 2 := by
  have h1 : (SimpleGraph.hasse Order.NPoset).Adj (.of 2) (.of 1) := by
    rw [fig2_hasse_adj_iff]; simp
  have h2 : (SimpleGraph.hasse Order.NPoset).Adj (.of 1) (.of 3) := by
    rw [fig2_hasse_adj_iff]; simp
  have hle : (SimpleGraph.hasse Order.NPoset).dist (.of 2) (.of 3) ≤ 2 :=
    SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))
  have hnadj : ¬ (SimpleGraph.hasse Order.NPoset).Adj (.of 2) (.of 3) := by
    rw [fig2_hasse_adj_iff]; decide
  have hgt := ((isTreePoset_iff _).mp isTreePoset_nPoset).connected.one_lt_dist_of_ne_of_not_adj
    (by decide) hnadj
  omega

/-- The $2$-blowup of `Order.NPoset` centered at `.of 2` ($x_1$) has exactly
$1 + 2 + 2 + 4 = 9$ elements. -/
theorem natCard_treeBlowup_nPoset :
    Nat.card (TreeBlowup Order.NPoset (Order.NPoset.of 2) 2) = 9 := by
  let eqv : TreeBlowup Order.NPoset (.of 2) 2 ≃
      Σ i : Fin 4, Fin (2 ^ (SimpleGraph.hasse Order.NPoset).dist (.of 2) (fig2PathEquiv i)) :=
    treeBlowupIndexedEquiv (.of 2) fig2PathEquiv 2
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_four]
  have hf0 : fig2PathEquiv 0 = .of 0 := rfl
  have hf1 : fig2PathEquiv 1 = .of 2 := rfl
  have hf2 : fig2PathEquiv 2 = .of 1 := rfl
  have hf3 : fig2PathEquiv 3 = .of 3 := rfl
  simp [hf0, hf1, hf2, hf3, fig2_dist_of2_zero, fig2_dist_of2_one, fig2_dist_of2_three]

/-- The $2$-blowup of `Fig2PathPoset` centered at $x_1$ (`.of 2`) has exactly
$1 + 2 + 2 + 4 = 9$ elements. -/
theorem natCard_treeBlowup_fig2PathPoset :
    Nat.card (TreeBlowup Fig2PathPoset (Order.NPoset.of 2) 2) = 9 :=
  natCard_treeBlowup_nPoset

/-- Exact Hasse covering relations of the $9$-vertex blowup
`TreeBlowup Fig2PathPoset (.of 2) 2`: every copy of $x_2$ (`.of 0`) and $x_3$ (`.of 1`) is
covered by the unique root over $x_1$ (`.of 2`), and each copy of $x_3$ covers the two copies of
$x_4$ (`.of 3`) sharing its coordinate in `Fin 2`. -/
theorem covBy_treeBlowup_nPoset_iff (u v : TreeBlowup Fig2PathPoset (.of 2) 2) :
    u ⋖ v ↔
      (u.1 = .of 0 ∧ v.1 = .of 2) ∨
      (u.1 = .of 1 ∧ v.1 = .of 2) ∨
      (u.1 = .of 1 ∧ v.1 = .of 3 ∧
        ∀ (hu : 0 < (SimpleGraph.hasse Order.NPoset).dist (.of 2) u.1)
          (hv : 0 < (SimpleGraph.hasse Order.NPoset).dist (.of 2) v.1),
          u.2 ⟨0, hu⟩ = v.2 ⟨0, hv⟩) := by
  rw [treeBlowup_covBy_iff, treeBlowupStep_iff, fig2_covBy_iff]
  constructor
  · rintro ⟨⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩, h⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · rcases h with ⟨_, hpref⟩ | ⟨hd, _⟩
      · exact Or.inr (Or.inr ⟨hu, hv, fun hu0 _ ↦ (hpref ⟨0, hu0⟩).symm⟩)
      · rw [hu, hv, fig2_dist_of2_one, fig2_dist_of2_three] at hd; omega
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, h0⟩)
    · refine ⟨Or.inl ⟨hu, hv⟩, Or.inr ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
      · rw [hu, hv, fig2_dist_of2_zero, SimpleGraph.dist_self]
      · rw [hv, SimpleGraph.dist_self] at hk; omega
    · refine ⟨Or.inr (Or.inl ⟨hu, hv⟩), Or.inr ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
      · rw [hu, hv, fig2_dist_of2_one, SimpleGraph.dist_self]
      · rw [hv, SimpleGraph.dist_self] at hk; omega
    · refine ⟨Or.inr (Or.inr ⟨hu, hv⟩), Or.inl ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
      · rw [hu, hv, fig2_dist_of2_one, fig2_dist_of2_three]
      · have hk0 : k = 0 := by rw [hu, fig2_dist_of2_one] at hk; omega
        subst hk0; exact (h0 _ _).symm

/-! ### Weak subposet embedding $P \subseteq P(x, t)$, peeling sections, and size bound -/

private lemma reflTransGen_covBy_of_le_finite {P : Type*} [PartialOrder P] [Finite P]
    {a b : P} (hab : a ≤ b) : Relation.ReflTransGen (· ⋖ ·) a b := by
  suffices ∀ n : ℕ, ∀ u v : P, u ≤ v → (Set.Icc u v).ncard ≤ n →
      Relation.ReflTransGen (· ⋖ ·) u v from
    this (Set.Icc a b).ncard a b hab le_rfl
  intro n
  induction n with
  | zero =>
    intro u v huv hncard
    have hpos : 0 < (Set.Icc u v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, le_rfl, huv⟩
    omega
  | succ n ih =>
    intro u v huv hncard
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · classical
      let T : Finset P := (Set.Ioc u v).toFinite.toFinset
      obtain ⟨w, hwT, hwmin⟩ := T.exists_minimal ⟨v, by simp [T, hlt]⟩
      have hw_mem : w ∈ Set.Ioc u v := by simpa [T] using hwT
      have huw : u ⋖ w := ⟨hw_mem.1, fun z huz hzw ↦
        hzw.not_ge (hwmin (by simp [T, huz, hzw.le.trans hw_mem.2]) hzw.le)⟩
      have hsub : Set.Icc w v ⊂ Set.Icc u v :=
        ⟨fun z hz ↦ ⟨hw_mem.1.le.trans hz.1, hz.2⟩,
          fun h ↦ hw_mem.1.not_ge (h ⟨le_rfl, huv⟩).1⟩
      have hlt_card : (Set.Icc w v).ncard < (Set.Icc u v).ncard :=
        Set.ncard_lt_ncard hsub (Set.toFinite _)
      exact Relation.ReflTransGen.head huw (ih w v hw_mem.2 (by omega))

/-- For any finite tree poset $P$, peeling order $e$, and choice of elements `g i` over $e(i)$
with `g i` in the fiber block of `g (peelingParent i)` for $i > 0$, the induced map
$g \circ e^{-1} : P \to P(x, t)$ is injective and monotone. -/
theorem peelingSection_injective_and_monotone {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) {x : P} {m : ℕ} {e : Fin m ≃ P} (he : IsTreePeelingOrder P x e)
    {t : ℕ} (g : Fin m → TreeBlowup P x t) (hfst : ∀ i : Fin m, (g i).1 = e i)
    (hchild : ∀ (i : Fin m) (hi : 0 < i.1),
      g i ∈ treeBlowupFiberBlock (g (peelingParent he hi)) (e i)
        (by rw [hfst, dist_eq_dist_peelingParent_add_one hP he hi])) :
    Function.Injective (fun y : P ↦ g (e.symm y)) ∧
      Monotone (fun y : P ↦ g (e.symm y)) := by
  refine ⟨fun y₁ y₂ heq ↦ by simpa [hfst] using congrArg Sigma.fst heq, fun y₁ y₂ hy ↦ ?_⟩
  have hstep_cov : ∀ {a b : P}, a ⋖ b → g (e.symm a) ≤ g (e.symm b) := fun {a b} hab ↦ by
    let ia := e.symm a; let ib := e.symm b
    have hea : e ia = a := e.apply_symm_apply a; have heb : e ib = b := e.apply_symm_apply b
    have hadj : (SimpleGraph.hasse P).Adj (e ia) (e ib) := by
      rw [hea, heb, SimpleGraph.hasse_adj]; exact Or.inl hab
    rcases lt_trichotomy ia ib with hlt | heq | hgt
    · have hib_pos : 0 < ib.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hpa : ia = peelingParent he hib_pos := eq_peelingParent_of_lt_of_adj he hlt hadj.symm
      obtain ⟨r, hr⟩ := mem_treeBlowupFiberBlock.mp (hchild ib hib_pos)
      refine Relation.ReflTransGen.single ?_
      change TreeBlowupStep P x t (g ia) (g ib); rw [← hr, hpa]
      exact treeBlowupStep_treeBlowupChild_of_covBy (g (peelingParent he hib_pos))
        (by rw [hfst, ← hpa, hea, heb]; exact hab) _ r
    · exact False.elim (hab.ne (hea.symm.trans ((congrArg e heq).trans heb)))
    · have hia_pos : 0 < ia.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
      have hpb : ib = peelingParent he hia_pos := eq_peelingParent_of_lt_of_adj he hgt hadj
      obtain ⟨r, hr⟩ := mem_treeBlowupFiberBlock.mp (hchild ia hia_pos)
      refine Relation.ReflTransGen.single ?_
      change TreeBlowupStep P x t (g ia) (g ib); rw [← hr, hpb]
      exact treeBlowupStep_of_covBy_treeBlowupChild (g (peelingParent he hia_pos))
        (by rw [hfst, ← hpb, hea, heb]; exact hab) _ r
  have hchain := reflTransGen_covBy_of_le_finite hy; clear hy
  induction hchain with
  | refl => exact le_rfl
  | tail _ hcov ih => exact ih.trans (hstep_cov hcov)

/-- Every finite tree poset $P$ embeds as a weak subposet into `TreeBlowup P x t` whenever
$t > 0$. -/
theorem isWeakSubposet_treeBlowup {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) {t : ℕ} (ht : 0 < t) :
    Order.IsWeakSubposet P (TreeBlowup P x t) := by
  have hPtree : (SimpleGraph.hasse P).IsTree := (isTreePoset_iff P).mp hP
  let emb : P → TreeBlowup P x t := fun y ↦ ⟨y, fun _ ↦ ⟨0, ht⟩⟩
  refine ⟨emb, fun a b hab ↦ congrArg Sigma.fst hab, fun a b hab ↦ ?_⟩
  have hcov_step : ∀ {u v : P}, u ⋖ v → emb u ≤ emb v := fun {u v} huv ↦
    Relation.ReflTransGen.single ⟨huv, (hPtree.dist_eq_dist_add_one_of_adj x (Or.inl huv)).elim
      (fun hd ↦ Or.inr ⟨hd, fun _ ↦ rfl⟩) (fun hd ↦ Or.inl ⟨hd, fun _ ↦ rfl⟩)⟩
  have hchain := reflTransGen_covBy_of_le_finite hab; clear hab
  induction hchain with
  | refl => exact le_rfl
  | tail _ hcov ih => exact ih.trans (hcov_step hcov)

/-- Upper bound $|P(x, t)| \le |P| t^{|P|}$ on the cardinality of the $t$-blowup of a finite tree
poset $P$. -/
theorem natCard_treeBlowup_le {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) {t : ℕ} (ht : 0 < t) :
    Nat.card (TreeBlowup P x t) ≤ Nat.card P * t ^ Nat.card P := by
  classical
  have hPtree : (SimpleGraph.hasse P).IsTree := (isTreePoset_iff P).mp hP
  obtain ⟨e, _⟩ := exists_tree_peeling_order hP x
  have _ : Fintype P := Fintype.ofFinite P
  let eqv : TreeBlowup P x t ≃
      Σ i : Fin (Nat.card P), Fin (t ^ (SimpleGraph.hasse P).dist x (e i)) :=
    treeBlowupIndexedEquiv x e t
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hdist_le : ∀ y : P, (SimpleGraph.hasse P).dist x y ≤ Nat.card P := by
    intro y
    obtain ⟨p, hplen⟩ := hPtree.connected.exists_walk_length_eq_dist x y
    have hp : p.IsPath := p.isPath_of_length_eq_dist hplen
    have hsup : p.support.length ≤ Fintype.card P := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, ← Nat.card_eq_fintype_card] at hsup
    omega
  calc
    ∑ i : Fin (Nat.card P), Fintype.card (Fin (t ^ (SimpleGraph.hasse P).dist x (e i)))
      = ∑ i : Fin (Nat.card P), t ^ (SimpleGraph.hasse P).dist x (e i) := by simp
    _ ≤ ∑ _i : Fin (Nat.card P), t ^ Nat.card P :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right ht (hdist_le (e i))
    _ = Nat.card P * t ^ Nat.card P := by simp

/-! ### Lemma 2.6: Tree, height, and graded preservation -/

/-- For any finite tree poset $P$, $x \in P$, and $t > 0$, `TreeBlowup P x t` is a tree
poset. -/
theorem isTreePoset_treeBlowup {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) {t : ℕ} (ht : 0 < t) :
    IsTreePoset (TreeBlowup P x t) := by
  rw [isTreePoset_iff]
  obtain ⟨e, he⟩ := exists_tree_peeling_order hP x
  have ⟨hm, he0, _⟩ := he
  let r₀ : TreeBlowup P x t := ⟨x, fun _ ↦ ⟨0, ht⟩⟩
  have hreach : ∀ (n : ℕ) (u : TreeBlowup P x t), (e.symm u.1).1 ≤ n →
      (SimpleGraph.hasse (TreeBlowup P x t)).Reachable r₀ u := by
    intro n; induction n with
    | zero =>
      intro u hu0
      have hux : u.1 = x := by
        simpa [he0] using congrArg e (Fin.ext (Nat.eq_zero_of_le_zero hu0) : e.symm u.1 = ⟨0, hm⟩)
      rw [(eq_treeBlowupRoot_of_fst_eq hux).trans (eq_treeBlowupRoot_of_fst_eq (u := r₀) rfl).symm]
    | succ n ih =>
      intro u hun
      by_cases hlt : (e.symm u.1).1 ≤ n
      · exact ih u hlt
      · have hpos : 0 < (e.symm u.1).1 := by omega
        let j := peelingParent he hpos
        have hadj_P : (SimpleGraph.hasse P).Adj u.1 (e j) := by
          simpa using peelingParent_adj he hpos
        have hd : (SimpleGraph.hasse P).dist x u.1 = (SimpleGraph.hasse P).dist x (e j) + 1 := by
          simpa using dist_eq_dist_peelingParent_add_one hP he hpos
        let upar : TreeBlowup P x t := ⟨e j, fun k ↦ u.2 ⟨k.1, by omega⟩⟩
        have hadj_B : (SimpleGraph.hasse (TreeBlowup P x t)).Adj upar u := by
          rw [SimpleGraph.hasse_adj, treeBlowup_covBy_iff, treeBlowup_covBy_iff]
          rcases SimpleGraph.hasse_adj.mp hadj_P with hcov | hcov
          · exact Or.inr ⟨hcov, Or.inr ⟨hd, fun _ ↦ rfl⟩⟩
          · exact Or.inl ⟨hcov, Or.inl ⟨hd, fun _ ↦ rfl⟩⟩
        have hpar_le : (e.symm upar.1).1 ≤ n := by
          rw [e.symm_apply_apply j]; have := peelingParent_lt he hpos; omega
        exact (ih upar hpar_le).trans hadj_B.reachable
  have _ : Nonempty (TreeBlowup P x t) := ⟨r₀⟩
  refine ⟨SimpleGraph.Connected.mk fun u v ↦
    (hreach _ u (e.symm u.1).2.le).symm.trans (hreach _ v (e.symm v.1).2.le), fun v₀ c hc ↦ ?_⟩
  classical
  obtain ⟨w, hwS, hwmax⟩ := c.support.toFinset.exists_max_image (fun u ↦ (e.symm u.1).1)
    ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hwS
  let c' := c.rotate w hw_supp
  have hc' : c'.IsCycle := hc.rotate hw_supp
  have hmax' : ∀ u ∈ c'.support, (e.symm u.1).1 ≤ (e.symm w.1).1 := fun u hu ↦
    hwmax u (List.mem_toFinset.mpr ((SimpleGraph.Walk.mem_support_rotate_iff c w hw_supp).mp hu))
  have hstep_info : ∀ {v : TreeBlowup P x t},
      (SimpleGraph.hasse (TreeBlowup P x t)).Adj w v → (e.symm v.1).1 ≤ (e.symm w.1).1 →
      ∃ hw_pos : 0 < (e.symm w.1).1, v.1 = e (peelingParent he hw_pos) ∧
        ∃ hd : (SimpleGraph.hasse P).dist x w.1 = (SimpleGraph.hasse P).dist x v.1 + 1,
          ∀ k : Fin ((SimpleGraph.hasse P).dist x v.1), w.2 ⟨k.1, by omega⟩ = v.2 k := by
    intro v hadj hle
    rw [SimpleGraph.hasse_adj, treeBlowup_covBy_iff, treeBlowup_covBy_iff] at hadj
    have hadjP : (SimpleGraph.hasse P).Adj (e (e.symm w.1)) (e (e.symm v.1)) := by
      simp only [Equiv.apply_symm_apply, SimpleGraph.hasse_adj]
      exact hadj.elim (fun hs ↦ Or.inl hs.1) (fun hs ↦ Or.inr hs.1)
    have hlt : e.symm v.1 < e.symm w.1 :=
      lt_of_le_of_ne hle fun heq ↦ (SimpleGraph.hasse P).loopless.irrefl _ (heq ▸ hadjP)
    have hw_pos : 0 < (e.symm w.1).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
    have hv_eq : v.1 = e (peelingParent he hw_pos) := by
      simpa using congrArg e (eq_peelingParent_of_lt_of_adj he hlt hadjP)
    have hd_w : (SimpleGraph.hasse P).dist x w.1 = (SimpleGraph.hasse P).dist x v.1 + 1 := by
      simpa [hv_eq] using dist_eq_dist_peelingParent_add_one hP he hw_pos
    refine ⟨hw_pos, hv_eq, hd_w, ?_⟩
    rcases hadj with ⟨_, ⟨_, _⟩ | ⟨_, hp⟩⟩ | ⟨_, ⟨_, hp⟩ | ⟨_, _⟩⟩
    · omega
    · exact hp
    · exact fun k ↦ hp k
    · omega
  have hpar_eq : ∀ {u₁ u₂ : TreeBlowup P x t},
      (SimpleGraph.hasse (TreeBlowup P x t)).Adj w u₁ →
      (SimpleGraph.hasse (TreeBlowup P x t)).Adj w u₂ →
      (e.symm u₁.1).1 ≤ (e.symm w.1).1 →
      (e.symm u₂.1).1 ≤ (e.symm w.1).1 → u₁ = u₂ := fun ha₁ ha₂ hle₁ hle₂ ↦ by
    obtain ⟨_, hv₁, _, hp₁⟩ := hstep_info ha₁ hle₁
    obtain ⟨_, hv₂, _, hp₂⟩ := hstep_info ha₂ hle₂
    exact treeBlowup_ext (hv₁.trans hv₂.symm) fun k hk₁ hk₂ ↦ (hp₁ ⟨k, hk₁⟩).symm.trans (hp₂ ⟨k,
      hk₂⟩)
  have hnn : ¬ c'.Nil := hc'.not_nil
  exact hc'.snd_ne_penultimate (hpar_eq (c'.adj_snd hnn) (c'.adj_penultimate hnn).symm
    (hmax' _ (List.mem_of_mem_tail (c'.snd_mem_tail_support hnn)))
    (hmax' _ (c'.getVert_mem_support (c'.length - 1))))

/-- For any finite tree poset $P$, $x \in P$, and $t > 0$, `TreeBlowup P x t` has the same
height as $P$. -/
theorem posetHeight_treeBlowup {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (x : P) {t : ℕ} (ht : 0 < t) :
    posetHeight (TreeBlowup P x t) = posetHeight P := by
  refine le_antisymm ?_ (posetHeight_le_of_isWeakSubposet (isWeakSubposet_treeBlowup hP x ht))
  obtain ⟨C, hC, hcard⟩ := exists_isChain_ncard_eq_posetHeight (TreeBlowup P x t)
  let π₁ : TreeBlowup P x t → P := Sigma.fst
  have hπ_ch : IsChain (· ≤ ·) (π₁ '' C) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rcases hC hu hv (fun heq ↦ hne (congrArg π₁ heq)) with hle | hle
    · exact Or.inl (treeBlowup_fst_le_of_le hle)
    · exact Or.inr (treeBlowup_fst_le_of_le hle)
  have hπ_inj : Set.InjOn π₁ C := by
    intro u hu v hv heq
    by_contra hne
    rcases hC hu hv hne with hle | hle
    · exact (treeBlowup_fst_lt_of_lt (lt_of_le_of_ne hle hne)).ne heq
    · exact (treeBlowup_fst_lt_of_lt (lt_of_le_of_ne hle (Ne.symm hne))).ne heq.symm
  rw [← hcard, ← hπ_inj.ncard_image]
  exact ncard_le_posetHeight_of_isChain hπ_ch

private lemma exists_step_above_of_covBy {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {t : ℕ} (ht : 0 < t) (u : TreeBlowup P x t) {y : P} (hcov : u.1 ⋖ y) :
    ∃ v : TreeBlowup P x t, v.1 = y ∧ TreeBlowupStep P x t u v := by
  rcases ((isTreePoset_iff P).mp hP).dist_eq_dist_add_one_of_adj x (Or.inl hcov) with hd | hd
  · exact ⟨⟨y, fun k ↦ u.2 ⟨k.1, by omega⟩⟩, rfl, hcov, Or.inr ⟨hd, fun _ ↦ rfl⟩⟩
  · exact ⟨treeBlowupChild u y hd ⟨0, ht⟩, rfl, treeBlowupStep_treeBlowupChild_of_covBy u hcov hd _⟩

private lemma exists_step_below_of_covBy {P : Type*} [PartialOrder P] (hP : IsTreePoset P)
    {x : P} {t : ℕ} (ht : 0 < t) (u : TreeBlowup P x t) {y : P} (hcov : y ⋖ u.1) :
    ∃ v : TreeBlowup P x t, v.1 = y ∧ TreeBlowupStep P x t v u := by
  rcases ((isTreePoset_iff P).mp hP).dist_eq_dist_add_one_of_adj x (Or.inl hcov) with hd | hd
  · exact ⟨treeBlowupChild u y hd ⟨0, ht⟩, rfl,
      treeBlowupStep_of_covBy_treeBlowupChild u hcov hd _⟩
  · exact ⟨⟨y, fun k ↦ u.2 ⟨k.1, by omega⟩⟩, rfl, hcov, Or.inl ⟨hd, fun _ ↦ rfl⟩⟩

/-- If $P$ is a finite graded tree poset, $x \in P$, and $t > 0$, then `TreeBlowup P x t` is
a graded poset. -/
theorem isGradedPoset_treeBlowup {P : Type*} [PartialOrder P] [Finite P]
    (hP : IsTreePoset P) (hgrad : IsGradedPoset P) (x : P) {t : ℕ} (ht : 0 < t) :
    IsGradedPoset (TreeBlowup P x t) := by
  classical
  let π₁ : TreeBlowup P x t → P := Sigma.fst
  have hmax_proj : ∀ C : Set (TreeBlowup P x t),
      IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) (π₁ '' C) ∧ (π₁ '' C).ncard = C.ncard := by
    intro C hC
    have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      let r₀ : TreeBlowup P x t := ⟨x, fun _ ↦ ⟨0, ht⟩⟩
      exact Set.singleton_ne_empty r₀ (hempty ▸
        hC.2 Set.subsingleton_singleton.isChain (hempty ▸ Set.empty_subset {r₀})).symm
    have hπ_ch : IsChain (· ≤ ·) (π₁ '' C) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
      exact (hC.1 hu hv fun heq ↦ hne (congrArg π₁ heq)).imp
        treeBlowup_fst_le_of_le treeBlowup_fst_le_of_le
    have hπ_inj : Set.InjOn π₁ C := fun u hu v hv heq ↦ by_contra fun hne ↦
      (hC.1 hu hv hne).elim
        (fun h ↦ (treeBlowup_fst_lt_of_lt (lt_of_le_of_ne h hne)).ne heq)
        (fun h ↦ (treeBlowup_fst_lt_of_lt (lt_of_le_of_ne h (Ne.symm hne))).ne heq.symm)
    refine ⟨⟨hπ_ch, fun D hD hCD ↦ ?_⟩, hπ_inj.ncard_image⟩
    by_contra hne_D
    obtain ⟨z, hzD, hz_not_mem⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hCD hne_D)
    let Cfin : Finset (TreeBlowup P x t) := C.toFinite.toFinset
    have hCfin_ne : Cfin.Nonempty := ⟨hCne.some, by simp [Cfin, hCne.some_mem]⟩
    let Clt := Cfin.filter fun u ↦ u.1 < z
    let Cgt := Cfin.filter fun u ↦ z < u.1
    have hpart : ∀ u ∈ C, u.1 < z ∨ z < u.1 := fun u hu ↦ by
      have hne_uz : u.1 ≠ z := fun heq ↦ hz_not_mem (heq ▸ ⟨u, hu, rfl⟩)
      exact (hD (hCD ⟨u, hu, rfl⟩) hzD hne_uz).imp
        (fun h ↦ lt_of_le_of_ne h hne_uz) (fun h ↦ lt_of_le_of_ne h hne_uz.symm)
    by_cases hlt_empty : Clt = ∅
    · have hall_gt : ∀ u ∈ C, z < u.1 := fun u hu ↦ (hpart u hu).resolve_left fun h1 ↦ by
        have : u ∈ Clt := by simp [Clt, Cfin, hu, h1]
        simp [hlt_empty] at this
      obtain ⟨umin, humin_mem, humin_min⟩ := Cfin.exists_minimal hCfin_ne
      have humin_C : umin ∈ C := by simpa [Cfin] using humin_mem
      have humin_le : ∀ u ∈ C, umin ≤ u := fun u hu ↦ if heq : u = umin then heq ▸ le_rfl else
        (hC.1 humin_C hu (Ne.symm heq)).elim id (fun h ↦ humin_min (by simp [Cfin, hu]) h)
      have hz_lt : z < umin.1 := hall_gt umin humin_C
      rcases Relation.ReflTransGen.cases_tail (reflTransGen_covBy_of_le_finite hz_lt.le) with
        heq | ⟨y, _, hycov⟩
      · exact False.elim (hz_lt.ne heq.symm)
      · obtain ⟨v, _, hvstep⟩ := exists_step_below_of_covBy hP ht umin hycov
        have hv_lt : v < umin := lt_of_le_of_ne (Relation.ReflTransGen.single hvstep)
          fun heq ↦ by rw [heq] at hvstep; exact hvstep.1.ne rfl
        have hv_mem : v ∈ C := by
          rw [hC.2 (hC.1.insert fun u hu _ ↦ Or.inl (hv_lt.le.trans (humin_le u hu)))
            (Set.subset_insert v C)]
          exact Set.mem_insert v C
        exact hv_lt.not_ge (humin_le v hv_mem)
    · obtain ⟨ulo, hulo_mem, hulo_max⟩ :=
        Clt.exists_maximal (Finset.nonempty_iff_ne_empty.mpr hlt_empty)
      have hulo_C : ulo ∈ C := by simpa [Cfin] using Finset.mem_of_mem_filter ulo hulo_mem
      have hulo_lt_z : ulo.1 < z := (Finset.mem_filter.mp hulo_mem).2
      have hle_ulo : ∀ u ∈ C, u.1 < z → u ≤ ulo := fun u hu huz ↦
        if heq : u = ulo then heq ▸ le_rfl else (hC.1 hu hulo_C heq).elim id
          (fun hle ↦ hulo_max (by simp [Clt, Cfin, hu, huz]) hle)
      by_cases hgt_empty : Cgt = ∅
      · have hall_lt : ∀ u ∈ C, u ≤ ulo := fun u hu ↦ hle_ulo u hu <|
          (hpart u hu).resolve_right fun h2 ↦ by
            have : u ∈ Cgt := by simp [Cgt, Cfin, hu, h2]
            simp [hgt_empty] at this
        rcases Relation.ReflTransGen.cases_head (reflTransGen_covBy_of_le_finite hulo_lt_z.le) with
          heq | ⟨y, hycov, _⟩
        · exact False.elim (hulo_lt_z.ne heq)
        · obtain ⟨v, _, hvstep⟩ := exists_step_above_of_covBy hP ht ulo hycov
          have hv_gt : ulo < v := lt_of_le_of_ne (Relation.ReflTransGen.single hvstep)
            fun heq ↦ by rw [heq] at hvstep; exact hvstep.1.ne rfl
          have hv_mem : v ∈ C := by
            rw [hC.2 (hC.1.insert fun u hu _ ↦ Or.inr ((hall_lt u hu).trans hv_gt.le))
              (Set.subset_insert v C)]
            exact Set.mem_insert v C
          exact hv_gt.not_ge (hall_lt v hv_mem)
      · obtain ⟨uhi, huhi_mem, huhi_min⟩ :=
          Cgt.exists_minimal (Finset.nonempty_iff_ne_empty.mpr hgt_empty)
        have huhi_C : uhi ∈ C := by simpa [Cfin] using Finset.mem_of_mem_filter uhi huhi_mem
        have hz_lt_uhi : z < uhi.1 := (Finset.mem_filter.mp huhi_mem).2
        have huhi_le : ∀ u ∈ C, z < u.1 → uhi ≤ u := fun u hu hzu ↦
          if heq : u = uhi then heq ▸ le_rfl else (hC.1 huhi_C hu (Ne.symm heq)).elim id
            (fun hle ↦ huhi_min (by simp [Cgt, Cfin, hu, hzu]) hle)
        have hulo_lt_uhi : ulo < uhi := by
          have hne_lh : ulo ≠ uhi := fun heq ↦ lt_asymm (heq ▸ hulo_lt_z) hz_lt_uhi
          exact (hC.1 hulo_C huhi_C hne_lh).elim (fun hle ↦ lt_of_le_of_ne hle hne_lh)
            fun hle ↦ False.elim ((hulo_lt_z.trans hz_lt_uhi).not_ge (treeBlowup_fst_le_of_le hle))
        have hcov_lh : ulo ⋖ uhi := ⟨hulo_lt_uhi, fun w hl wh ↦ by
          have hw_ch : IsChain (· ≤ ·) (insert w C) := hC.1.insert fun u hu _ ↦
            (hpart u hu).elim (fun h1 ↦ Or.inr ((hle_ulo u hu h1).trans hl.le))
              (fun h2 ↦ Or.inl (wh.le.trans (huhi_le u hu h2)))
          have hw_mem : w ∈ C := by
            rw [hC.2 hw_ch (Set.subset_insert w C)]; exact Set.mem_insert w C
          exact (hpart w hw_mem).elim (fun h1 ↦ hl.not_ge (hle_ulo w hw_mem h1))
            (fun h2 ↦ wh.not_ge (huhi_le w hw_mem h2))⟩
        exact (treeBlowup_covBy_iff.mp hcov_lh).1.2 hulo_lt_z hz_lt_uhi
  rw [isGradedPoset_def]
  intro C₁ C₂ h₁ h₂
  obtain ⟨hm₁, hc₁⟩ := hmax_proj C₁ h₁
  obtain ⟨hm₂, hc₂⟩ := hmax_proj C₂ h₂
  have hgrad_def := isGradedPoset_def P ▸ hgrad
  rw [← hc₁, ← hc₂]
  exact hgrad_def hm₁ hm₂

end Papers.arxiv_2405_09635
