module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.GraphFactor.KanoFactor
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Even Trees, Good Even Trees, and Preliminary Factor and Cut Lemmas

This module develops the foundational graph-theoretic definitions and preliminary lemmas for the
formalization of `arXiv:2408.07056v1` on spanning even trees in odd-regular nonbipartite connected
graphs under standard Lean axioms:

1. **Even trees** (`Papers.arxiv_2408_07056.IsEvenTree`): trees in which every path between two
   vertices of neighbor-set cardinality `1` has even length, together with degree, metric
   (`SimpleGraph.dist`), and bipartition characterizations
   (`Papers.arxiv_2408_07056.isEvenTree_iff_exists_isBipartiteWith`), plus sufficient
   bipartition criteria where one part contains no leaf.
2. **Spanning even trees and good even trees** (`Papers.arxiv_2408_07056.IsSpanningEvenTree`,
   `Papers.arxiv_2408_07056.IsGoodEvenTree`): subgraphs `T` whose coerced graph is an even tree
   and whose induced complement `G.induce T.vertsᶜ` admits a component-regular `[1, 2]`-factor,
   together with bridges between spanning good even trees and `IsSpanningEvenTree`.
3. **Reachability-closed restriction of component-regular factors**
   (`Papers.arxiv_2408_07056.induce_compl_of_reachable_closed`,
   `Papers.arxiv_2408_07056.exists_induce_compl_of_subset`): restricting a component-regular
   `[a, b]`-factor to the complement of a union of connected components.
4. **Degree bounds, Kano's `{k - 1, k}`-factor theorem, `2`-factors, `{1, 2}`-factors with a
   `2`-regular component, and independent-set expansion**: the nonbipartite regular degree lower
   bounds (`2 ≤ r`, and `3 ≤ r` for odd `r`), Kano's component-regular `{k - 1, k}`-factor theorem
   (`kano_componentRegularFactor`), Petersen's `2`-factor theorem (`petersen_two_factor`),
   existence of a component-regular `[1, 2]`-factor with at least one `2`-regular component when
   `3 ≤ r`, and the bipartite-counting boundary-edge lemma for nonempty independent sets `Y`
   against `X` with `X.ncard ≤ Y.ncard`.

## Main declarations

- `Papers.arxiv_2408_07056.IsEvenTree`,
  `Papers.arxiv_2408_07056.isEvenTree_iff_exists_isBipartiteWith`
- `Papers.arxiv_2408_07056.IsSpanningEvenTree`, `Papers.arxiv_2408_07056.IsGoodEvenTree`
- `Papers.arxiv_2408_07056.induce_compl_of_reachable_closed`,
  `Papers.arxiv_2408_07056.isGoodEvenTree_of_reachable_closed`,
  `Papers.arxiv_2408_07056.isGoodEvenTree_of_subset_of_reachable_closed`
- `Papers.arxiv_2408_07056.kano_componentRegularFactor`
- `Papers.arxiv_2408_07056.petersen_two_factor`,
  `Papers.arxiv_2408_07056.not_exists_isKFactor_two_zero_mul_bot_fin_two`
- `Papers.arxiv_2408_07056.exists_isComponentRegularFactor_one_two_and_two_regular_component`,
  `Papers.arxiv_2408_07056.not_exists_two_regular_component_top_fin_two`
- `Papers.arxiv_2408_07056.exists_adj_compl_union_of_isIndepSet`,
  `Papers.arxiv_2408_07056.not_exists_adj_compl_union_empty_top_fin_four`

## Source correspondence

Corresponds to Section 1 of `arXiv:2408.07056v1` (`main.tex`,
lines 67–183; see `Papers/arxiv_2408_07056/Counterexample.lean` for ):
- Even trees and spanning subgraphs (lines 68, 78–79): `IsEvenTree`, `isEvenTree_iff_degree`,
  `isEvenTree_iff_even_dist`, `isEvenTree_iff_exists_isBipartiteWith`, `IsSpanningEvenTree`.
- `{a, b}`-factors, `k`-factors, and good `{k - 1, k}`-factors (Definition 1, lines 144–146):
  reused directly via `SimpleGraph.IsGFFactor`, `SimpleGraph.IsKFactor`, and
  `SimpleGraph.IsComponentRegularFactor`.
-  (Definition 2, lines 148–150): `IsGoodEvenTree`.
-  (Theorem 1.3, lines 152–154): `kano_componentRegularFactor`,
  `SimpleGraph.exists_isComponentRegularFactor_kano`.
-  (Lemma 1.4, lines 156–158): `petersen_two_factor`,
  `not_exists_isKFactor_two_zero_mul_bot_fin_two`.
-  (Corollary 1.5, lines 168–175):
  `exists_isComponentRegularFactor_one_two_and_two_regular_component`,
  `not_exists_two_regular_component_top_fin_two`.
-  (Lemma 1.6, lines 179–181): `exists_adj_compl_union_of_isIndepSet`,
  `not_exists_adj_compl_union_empty_top_fin_four`.

## Formalization Notes

Three minor boundary conditions omitted in the informal Section 1 statements are recorded
explicitly alongside finite counterexamples (see `README.md#formalization-notes`):
1. In , at `k = 0` the edgeless graph `(⊥ : SimpleGraph (Fin 2))` is
   `(2 * 0)`-regular with no `2`-factor (`not_exists_isKFactor_two_zero_mul_bot_fin_two`); adding
   `0 < k` yields `petersen_two_factor`.
2. In , at `r = 1` the graph `K₂` (`(⊤ : SimpleGraph (Fin 2))`) is `1`-regular and
   connected, yet has maximum degree `1` (`not_exists_two_regular_component_top_fin_two`); adding
   `3 ≤ r` yields `exists_isComponentRegularFactor_one_two_and_two_regular_component`.
3. In , when `Y = ∅` and `X = ∅` on `G = K₄` (`(⊤ : SimpleGraph (Fin 4))`), no edge
   leaves `Y` (`not_exists_adj_compl_union_empty_top_fin_four`); adding `Y.Nonempty` yields
   `exists_adj_compl_union_of_isIndepSet`.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

/-! ### 1. Even Trees and Bipartition Characterizations -/

section EvenTree

variable {V W : Type*}

/-- A simple graph `T` is an **even tree** if `T` is a tree and every path joining two vertices of
neighbor-set cardinality `1` has even length. -/
def IsEvenTree (T : SimpleGraph W) : Prop :=
  T.IsTree ∧
    ∀ ⦃u v : W⦄, (T.neighborSet u).ncard = 1 → (T.neighborSet v).ncard = 1 →
      ∀ (p : T.Walk u v), p.IsPath → Even p.length

/-- Definitional expansion of `IsEvenTree`. -/
theorem isEvenTree_def (T : SimpleGraph W) :
    IsEvenTree T =
      (T.IsTree ∧
        ∀ ⦃u v : W⦄, (T.neighborSet u).ncard = 1 → (T.neighborSet v).ncard = 1 →
          ∀ (p : T.Walk u v), p.IsPath → Even p.length) := by rfl

@[simp, grind =]
theorem isEvenTree_iff {T : SimpleGraph W} :
    IsEvenTree T ↔
      T.IsTree ∧
        ∀ ⦃u v : W⦄, (T.neighborSet u).ncard = 1 → (T.neighborSet v).ncard = 1 →
          ∀ (p : T.Walk u v), p.IsPath → Even p.length := by rfl

/-- Every even tree is a tree (`SimpleGraph.IsTree`). -/
theorem IsEvenTree.isTree {T : SimpleGraph W} (hT : IsEvenTree T) : T.IsTree := hT.1

/-- In an even tree `T`, every path between two vertices of neighbor-set `ncard` equal to `1` has
even length. -/
theorem IsEvenTree.even_length_of_isPath {T : SimpleGraph W} (hT : IsEvenTree T) {u v : W}
    (hu : (T.neighborSet u).ncard = 1) (hv : (T.neighborSet v).ncard = 1)
    {p : T.Walk u v} (hp : p.IsPath) : Even p.length :=
  hT.2 hu hv p hp

/-- Degree characterization of `IsEvenTree` for a locally finite graph `T`. -/
theorem isEvenTree_iff_degree {T : SimpleGraph W} [T.LocallyFinite] :
    IsEvenTree T ↔
      T.IsTree ∧
        ∀ ⦃u v : W⦄, T.degree u = 1 → T.degree v = 1 →
          ∀ (p : T.Walk u v), p.IsPath → Even p.length := by
  simp_rw [isEvenTree_iff, T.ncard_neighborSet]

/-- Metric characterization of `IsEvenTree`: `T` is an even tree if and only if `T` is a tree and
the graph distance `T.dist u v` between any two vertices of neighbor-set `ncard` equal to `1` is
even. -/
theorem isEvenTree_iff_even_dist {T : SimpleGraph W} :
    IsEvenTree T ↔
      T.IsTree ∧
        ∀ ⦃u v : W⦄, (T.neighborSet u).ncard = 1 → (T.neighborSet v).ncard = 1 →
          Even (T.dist u v) := by
  refine ⟨fun hT ↦ ⟨hT.isTree, fun u v hu hv ↦ ?_⟩, fun ⟨hTree, hdist⟩ ↦ ⟨hTree, ?_⟩⟩
  · obtain ⟨p, hp, hlen⟩ := hT.isTree.connected.exists_path_of_dist u v
    exact hlen ▸ hT.even_length_of_isPath hu hv hp
  · intro u v hu hv p hp
    obtain ⟨q, hq, hlen⟩ := hTree.connected.exists_path_of_dist u v
    have hpq : p = q :=
      congrArg Subtype.val ((hTree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
    rw [hpq, hlen]
    exact hdist hu hv

/-- In an even tree `T`, the distance between any two vertices of neighbor-set `ncard` equal to
`1` is even. -/
theorem IsEvenTree.even_dist {T : SimpleGraph W} (hT : IsEvenTree T) {u v : W}
    (hu : (T.neighborSet u).ncard = 1) (hv : (T.neighborSet v).ncard = 1) :
    Even (T.dist u v) :=
  (isEvenTree_iff_even_dist.mp hT).2 hu hv

private lemma ncard_neighborSet_iso_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (u : V) : (G'.neighborSet (e u)).ncard = (G.neighborSet u).ncard := by
  have himg : G'.neighborSet (e u) = e '' G.neighborSet u := by
    ext w
    refine ⟨fun hw ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ hvw ▸ e.map_adj_iff.mpr hv⟩
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨v, e.map_adj_iff.mp hw, rfl⟩
  rw [himg, Set.ncard_image_of_injective _ e.injective]

private lemma isEvenTree_of_iso {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T')
    (hT : IsEvenTree T) : IsEvenTree T' := by
  rw [isEvenTree_iff_even_dist]
  refine ⟨e.isTree_iff.mp hT.isTree, fun x y hx hy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [ncard_neighborSet_iso_eq e u] at hx
  rw [ncard_neighborSet_iso_eq e v] at hy
  exact e.dist_eq u v ▸ hT.even_dist hx hy

/-- Graph isomorphisms preserve and reflect `IsEvenTree`. -/
theorem isEvenTree_iff_of_iso {T : SimpleGraph V} {T' : SimpleGraph W} (e : T ≃g T') :
    IsEvenTree T ↔ IsEvenTree T' :=
  ⟨isEvenTree_of_iso e, isEvenTree_of_iso e.symm⟩

/-- Every simple graph on a nonempty subsingleton vertex type is an even tree. -/
theorem IsEvenTree.of_subsingleton [Nonempty W] [Subsingleton W] {T : SimpleGraph W} :
    IsEvenTree T := by
  refine ⟨IsTree.of_subsingleton, fun u v hu _ _ _ ↦ ?_⟩
  have hempty : T.neighborSet u = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hw.ne (Subsingleton.elim u w)
  rw [hempty, Set.ncard_empty] at hu
  omega

private lemma isBipartiteWith_dist_parity {T : SimpleGraph W} (hTree : T.IsTree) (u₀ : W) :
    T.IsBipartiteWith {w | Even (T.dist u₀ w)} {w | Odd (T.dist u₀ w)} where
  disjoint := Set.disjoint_left.mpr fun _ hwE hwO ↦ (Nat.not_odd_iff_even.mpr hwE) hwO
  mem_of_adj v w hadj := by
    simp only [Set.mem_ofPred_eq]
    rcases hTree.dist_eq_dist_add_one_of_adj u₀ hadj with hvw | hwv
    · rcases Nat.even_or_odd (T.dist u₀ w) with hwE | hwO
      exacts [.inr ⟨hvw ▸ hwE.add_one, hwE⟩, .inl ⟨hvw ▸ hwO.add_one, hwO⟩]
    · rcases Nat.even_or_odd (T.dist u₀ v) with hvE | hvO
      exacts [.inl ⟨hvE, hwv ▸ hvE.add_one⟩, .inr ⟨hvO, hwv ▸ hvO.add_one⟩]

private lemma walk_parity_mem_of_isBipartiteWith {G : SimpleGraph W} {X₀ Y₀ : Set W}
    (hbip : G.IsBipartiteWith X₀ Y₀) {u v : W} (p : G.Walk u v) :
    (u ∈ X₀ → (Even p.length → v ∈ X₀) ∧ (Odd p.length → v ∈ Y₀)) ∧
      (u ∈ Y₀ → (Even p.length → v ∈ Y₀) ∧ (Odd p.length → v ∈ X₀)) := by
  induction p with
  | nil => simp [Even.zero]
  | @cons a b c hadj q ih =>
    simp only [Walk.length_cons]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hb : b ∈ Y₀ := hbip.mem_of_mem_adj ha hadj
      exact ⟨fun he ↦ (ih.2 hb).2 (Nat.even_add_one.mp he |> Nat.not_even_iff_odd.mp),
        fun ho ↦ (ih.2 hb).1 (Nat.odd_add_one.mp ho |> Nat.not_odd_iff_even.mp)⟩
    · have hb : b ∈ X₀ := hbip.symm.mem_of_mem_adj ha hadj
      exact ⟨fun he ↦ (ih.1 hb).2 (Nat.even_add_one.mp he |> Nat.not_even_iff_odd.mp),
        fun ho ↦ (ih.1 hb).1 (Nat.odd_add_one.mp ho |> Nat.not_odd_iff_even.mp)⟩

/-- **Bipartition characterization of even trees**: `T` is an even tree if and only if `T` is a
tree and admits a vertex-covering bipartition `(X₀, Y₀)` such that `X₀` contains every vertex of
neighbor-set `ncard` equal to `1`. -/
theorem isEvenTree_iff_exists_isBipartiteWith {T : SimpleGraph W} :
    IsEvenTree T ↔
      T.IsTree ∧ ∃ X₀ Y₀ : Set W, X₀ ∪ Y₀ = Set.univ ∧ T.IsBipartiteWith X₀ Y₀ ∧
        ∀ u : W, (T.neighborSet u).ncard = 1 → u ∈ X₀ := by
  refine ⟨fun hT ↦ ⟨hT.isTree, ?_⟩, ?_⟩
  · by_cases hex : ∃ u : W, (T.neighborSet u).ncard = 1
    · obtain ⟨u₀, hu₀⟩ := hex
      refine ⟨{w | Even (T.dist u₀ w)}, {w | Odd (T.dist u₀ w)}, ?_,
        isBipartiteWith_dist_parity hT.isTree u₀, fun u hu ↦ hT.even_dist hu₀ hu⟩
      ext w; simpa using Nat.even_or_odd (T.dist u₀ w)
    · let u₀ := hT.isTree.connected.nonempty.some
      refine ⟨{w | Even (T.dist u₀ w)}, {w | Odd (T.dist u₀ w)}, ?_,
        isBipartiteWith_dist_parity hT.isTree u₀, fun u hu ↦ (hex ⟨u, hu⟩).elim⟩
      ext w; simpa using Nat.even_or_odd (T.dist u₀ w)
  · rintro ⟨hTree, X₀, Y₀, _, hbip, hleaves⟩
    refine ⟨hTree, fun u v hu hv p _ ↦ ?_⟩
    rcases Nat.even_or_odd p.length with he | ho
    · exact he
    · have hvY : v ∈ Y₀ := ((walk_parity_mem_of_isBipartiteWith hbip p).1 (hleaves u hu)).2 ho
      exact (Set.disjoint_left.mp hbip.disjoint (hleaves v hv) hvY).elim

/-- Sufficient bipartition criterion for `IsEvenTree`: if `T` is a tree with covering bipartition
`(X₀, Y₀)` and no vertex of `Y₀` has neighbor-set `ncard` equal to `1`, then `T` is an even tree.
-/
theorem isEvenTree_of_isBipartiteWith_ncard_ne_one {T : SimpleGraph W} {X₀ Y₀ : Set W}
    (hTree : T.IsTree) (huniv : X₀ ∪ Y₀ = Set.univ) (hbip : T.IsBipartiteWith X₀ Y₀)
    (hY : ∀ y ∈ Y₀, (T.neighborSet y).ncard ≠ 1) :
    IsEvenTree T := by
  refine isEvenTree_iff_exists_isBipartiteWith.mpr ⟨hTree, X₀, Y₀, huniv, hbip, fun u hu ↦ ?_⟩
  rcases (huniv ▸ Set.mem_univ u : u ∈ X₀ ∪ Y₀) with huX | huY
  exacts [huX, (hY u huY hu).elim]

/-- Sufficient bipartition degree-bound criterion for `IsEvenTree`: if `T` is a tree with covering
bipartition `(X₀, Y₀)` and every vertex of `Y₀` has neighbor-set `ncard` at least `2`, then `T` is
an even tree. -/
theorem isEvenTree_of_isBipartiteWith_two_le_ncard {T : SimpleGraph W} {X₀ Y₀ : Set W}
    (hTree : T.IsTree) (huniv : X₀ ∪ Y₀ = Set.univ) (hbip : T.IsBipartiteWith X₀ Y₀)
    (hY : ∀ y ∈ Y₀, 2 ≤ (T.neighborSet y).ncard) :
    IsEvenTree T :=
  isEvenTree_of_isBipartiteWith_ncard_ne_one hTree huniv hbip fun y hy h1 ↦ by
    have h2 := hY y hy; omega

/-- Negative benchmark on `Fin 2`: `K₂` is a tree, but not an even tree because its two leaves are
joined by a path of odd length `1`. -/
theorem not_isEvenTree_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsTree ∧ ¬ IsEvenTree (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨pathGraph_two_eq_top ▸ isTree_pathGraph_add_one 1, fun h ↦ ?_⟩
  have h0 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard = 1 := by
    rw [(⊤ : SimpleGraph (Fin 2)).ncard_neighborSet 0, IsRegularOfDegree.top 0]; decide
  have h1 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 1).ncard = 1 := by
    rw [(⊤ : SimpleGraph (Fin 2)).ncard_neighborSet 1, IsRegularOfDegree.top 1]; decide
  have heven := h.even_length_of_isPath h0 h1
    (Walk.IsPath.of_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by decide))
  simp at heven

/-- Positive benchmark on `Fin 3`: the `3`-vertex path graph `pathGraph 3` (`0 - 1 - 2`) is an
even tree. -/
theorem isEvenTree_pathGraph_three : IsEvenTree (pathGraph 3) := by
  let X₀ : Set (Fin 3) := {0, 2}
  let Y₀ : Set (Fin 3) := {1}
  refine isEvenTree_of_isBipartiteWith_two_le_ncard (isTree_pathGraph_add_one 2)
    (X₀ := X₀) (Y₀ := Y₀) (by ext i; fin_cases i <;> simp [X₀, Y₀]) ⟨by simp [X₀, Y₀], ?_⟩ ?_
  · intro u v hadj; fin_cases u <;> fin_cases v <;> simp_all [X₀, Y₀, pathGraph_adj]
  · intro y hy; rw [Set.mem_singleton_iff.mp hy, (pathGraph 3).ncard_neighborSet 1]; decide

end EvenTree

/-! ### 2. Spanning Even Trees and Good Even Trees -/

section SpanningAndGoodEvenTree

variable {V W : Type*}

/-- A simple graph `T` on `V` is a **spanning even tree** of `G` if `T ≤ G` and `T` is an even
tree. -/
def IsSpanningEvenTree (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ IsEvenTree T

/-- Definitional expansion of `IsSpanningEvenTree`. -/
theorem isSpanningEvenTree_def (G T : SimpleGraph V) :
    IsSpanningEvenTree G T = (T ≤ G ∧ IsEvenTree T) := by rfl

@[simp, grind =]
theorem isSpanningEvenTree_iff {G T : SimpleGraph V} :
    IsSpanningEvenTree G T ↔ T ≤ G ∧ IsEvenTree T := by rfl

/-- A spanning even tree of `G` is a spanning subgraph (`T ≤ G`). -/
theorem IsSpanningEvenTree.le {G T : SimpleGraph V} (h : IsSpanningEvenTree G T) : T ≤ G := h.1

/-- Projection from `IsSpanningEvenTree` to `IsEvenTree`. -/
theorem IsSpanningEvenTree.isEvenTree {G T : SimpleGraph V} (h : IsSpanningEvenTree G T) :
    IsEvenTree T := h.2

/-- Every spanning even tree of `G` is a tree. -/
theorem IsSpanningEvenTree.isTree {G T : SimpleGraph V} (h : IsSpanningEvenTree G T) :
    T.IsTree := h.2.isTree

/-- Monotonicity of `IsSpanningEvenTree` in the ambient graph. -/
theorem IsSpanningEvenTree.mono {G G' T : SimpleGraph V} (h : IsSpanningEvenTree G T)
    (hGG' : G ≤ G') : IsSpanningEvenTree G' T :=
  ⟨h.le.trans hGG', h.isEvenTree⟩

private def isoMapEquiv (T : SimpleGraph V) (e : V ≃ W) : T ≃g T.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' := by
    intro a b; rw [map_adj]
    exact ⟨fun ⟨u, v, huv, hua, hvb⟩ ↦ e.injective hua ▸ e.injective hvb ▸ huv,
      fun hab ↦ ⟨a, b, hab, rfl, rfl⟩⟩

/-- Transporting a spanning even tree along a graph isomorphism `e : G ≃g G'`. -/
theorem IsSpanningEvenTree.congr {G : SimpleGraph V} {G' : SimpleGraph W} {T : SimpleGraph V}
    (h : IsSpanningEvenTree G T) (e : G ≃g G') :
    IsSpanningEvenTree G' (T.map e.toEquiv.toEmbedding) := by
  refine ⟨fun x y hxy ↦ ?_, (isEvenTree_iff_of_iso (isoMapEquiv T e.toEquiv)).mp h.isEvenTree⟩
  obtain ⟨u, v, huv, rfl, rfl⟩ := (T.map_adj e.toEquiv.toEmbedding x y).mp hxy
  exact e.map_adj_iff.mpr (h.le huv)

/-- Graph isomorphisms preserve and reflect `IsSpanningEvenTree` via `SimpleGraph.map`. -/
theorem isSpanningEvenTree_iff_of_iso {G : SimpleGraph V} {G' : SimpleGraph W} {T : SimpleGraph V}
    (e : G ≃g G') :
    IsSpanningEvenTree G T ↔ IsSpanningEvenTree G' (T.map e.toEquiv.toEmbedding) := by
  refine ⟨fun h ↦ h.congr e, fun h ↦ ?_⟩
  have hback := h.congr e.symm
  have heq : (T.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = T := by
    ext u v; simp only [map_adj]
    refine ⟨?_, fun huv ↦ ⟨e u, e v, ⟨u, v, huv, rfl, rfl⟩,
      e.symm_apply_apply u, e.symm_apply_apply v⟩⟩
    rintro ⟨_, _, ⟨u', v', huv', rfl, rfl⟩, hxu, hyv⟩
    obtain rfl : u' = u := by simpa using hxu
    obtain rfl : v' = v := by simpa using hyv
    exact huv'
  rwa [heq] at hback

/-- Graph isomorphisms preserve and reflect the existence of a spanning even tree. -/
theorem exists_isSpanningEvenTree_iff_of_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    (∃ T, IsSpanningEvenTree G T) ↔ ∃ T', IsSpanningEvenTree G' T' :=
  ⟨fun ⟨T, hT⟩ ↦ ⟨T.map e.toEquiv.toEmbedding, hT.congr e⟩,
    fun ⟨T', hT'⟩ ↦ ⟨T'.map e.symm.toEquiv.toEmbedding, hT'.congr e.symm⟩⟩

/-- A subgraph `T : G.Subgraph` is a **good even tree** in `G` if `T.coe` is an even tree and the
complement-induced graph `G.induce T.vertsᶜ` admits a component-regular `[1, 2]`-factor. -/
def IsGoodEvenTree {G : SimpleGraph V} (T : G.Subgraph) : Prop :=
  IsEvenTree T.coe ∧
    ∃ F : SimpleGraph ↑T.vertsᶜ, (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2

/-- Definitional expansion of `IsGoodEvenTree`. -/
theorem isGoodEvenTree_def {G : SimpleGraph V} (T : G.Subgraph) :
    IsGoodEvenTree T =
      (IsEvenTree T.coe ∧
        ∃ F : SimpleGraph ↑T.vertsᶜ, (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2) := by
  rfl

@[simp, grind =]
theorem isGoodEvenTree_iff {G : SimpleGraph V} {T : G.Subgraph} :
    IsGoodEvenTree T ↔
      IsEvenTree T.coe ∧
        ∃ F : SimpleGraph ↑T.vertsᶜ, (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2 := by
  rfl

/-- The coerced graph `T.coe` of a good even tree `T : G.Subgraph` is an even tree. -/
theorem IsGoodEvenTree.isEvenTree {G : SimpleGraph V} {T : G.Subgraph}
    (h : IsGoodEvenTree T) : IsEvenTree T.coe := h.1

/-- The coerced graph `T.coe` of a good even tree `T : G.Subgraph` is a tree. -/
theorem IsGoodEvenTree.isTree {G : SimpleGraph V} {T : G.Subgraph}
    (h : IsGoodEvenTree T) : T.coe.IsTree := h.1.isTree

/-- Every good even tree `T : G.Subgraph` has nonempty vertex set `T.verts`. -/
theorem IsGoodEvenTree.verts_nonempty {G : SimpleGraph V} {T : G.Subgraph}
    (h : IsGoodEvenTree T) : T.verts.Nonempty :=
  Set.nonempty_coe_sort.mp h.isTree.connected.nonempty

/-- Complement-factor witness of a good even tree `T : G.Subgraph`. -/
theorem IsGoodEvenTree.exists_isComponentRegularFactor {G : SimpleGraph V}
    {T : G.Subgraph} (h : IsGoodEvenTree T) :
    ∃ F : SimpleGraph ↑T.vertsᶜ, (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2 := h.2

/-- Every spanning subgraph `T : G.Subgraph` whose coerced graph is an even tree is a good even
tree, witnessed by `⊥` on the empty complement `↑T.vertsᶜ`. -/
theorem isGoodEvenTree_of_isSpanning {G : SimpleGraph V} {T : G.Subgraph}
    (hspan : T.IsSpanning) (heven : IsEvenTree T.coe) : IsGoodEvenTree T :=
  ⟨heven, ⊥,
    ⟨isGFFactor_iff.mpr ⟨bot_le, fun x ↦ (x.2 (hspan x.1)).elim⟩, isComponentRegularNcard_bot⟩⟩

/-- If `T : G.Subgraph` is spanning and `T.coe` is an even tree, then `T.spanningCoe` is a
spanning even tree of `G`. -/
theorem isSpanningEvenTree_spanningCoe_of_isSpanning {G : SimpleGraph V} {T : G.Subgraph}
    (hspan : T.IsSpanning) (heven : IsEvenTree T.coe) :
    IsSpanningEvenTree G T.spanningCoe :=
  ⟨T.spanningCoe_le,
    (isEvenTree_iff_of_iso (T.spanningCoeEquivCoeOfSpanning hspan)).mpr heven⟩

/-- Every spanning good even tree `T : G.Subgraph` yields a spanning even tree `T.spanningCoe` of
`G`. -/
theorem IsGoodEvenTree.isSpanningEvenTree_spanningCoe {G : SimpleGraph V} {T : G.Subgraph}
    (hgood : IsGoodEvenTree T) (hspan : T.IsSpanning) :
    IsSpanningEvenTree G T.spanningCoe :=
  isSpanningEvenTree_spanningCoe_of_isSpanning hspan hgood.isEvenTree

/-- Any spanning even tree `T₀` of `G` lifts via `SimpleGraph.toSubgraph` to a spanning good even
tree of `G`. -/
theorem IsSpanningEvenTree.isGoodEvenTree_toSubgraph {G T₀ : SimpleGraph V}
    (h : IsSpanningEvenTree G T₀) :
    IsGoodEvenTree (toSubgraph T₀ h.le) := by
  have hspan : (toSubgraph T₀ h.le).IsSpanning := toSubgraph.isSpanning T₀ h.le
  have heven : IsEvenTree (toSubgraph T₀ h.le).coe :=
    (isEvenTree_iff_of_iso ((toSubgraph T₀ h.le).spanningCoeEquivCoeOfSpanning hspan)).mp
      h.isEvenTree
  exact isGoodEvenTree_of_isSpanning hspan heven

/-- `G` admits a spanning even tree if and only if `G` admits a spanning good even tree. -/
theorem exists_isSpanningEvenTree_iff_exists_isSpanning_isGoodEvenTree {G : SimpleGraph V} :
    (∃ T₀ : SimpleGraph V, IsSpanningEvenTree G T₀) ↔
      ∃ T : G.Subgraph, T.IsSpanning ∧ IsGoodEvenTree T :=
  ⟨fun ⟨T₀, hT₀⟩ ↦ ⟨toSubgraph T₀ hT₀.le, toSubgraph.isSpanning T₀ hT₀.le,
      hT₀.isGoodEvenTree_toSubgraph⟩,
    fun ⟨T, hspan, hgood⟩ ↦ ⟨T.spanningCoe, hgood.isSpanningEvenTree_spanningCoe hspan⟩⟩

end SpanningAndGoodEvenTree

/-! ### 3. Reachability-Closed Restriction of Component-Regular Factors -/

section FactorRestriction

variable {V : Type*}

private lemma ncard_neighborSet_induce_compl_of_reachable_closed {F : SimpleGraph V} {U : Set V}
    (hclosed : ∀ ⦃u v : V⦄, u ∈ U → F.Reachable u v → v ∈ U) (x : ↑Uᶜ) :
    ((F.induce Uᶜ).neighborSet x).ncard = (F.neighborSet x.1).ncard := by
  have himg : Subtype.val '' ((F.induce Uᶜ).neighborSet x) = F.neighborSet x.1 := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj,
      fun hadj ↦ ⟨fun hwU ↦ x.2 (hclosed hwU hadj.symm.reachable), hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Restricting a component-regular `[a, b]`-factor `F` of `G` to `Uᶜ` for an `F`-reachability-
closed set `U` yields a component-regular `[a, b]`-factor `F.induce Uᶜ` of `G.induce Uᶜ`. -/
theorem induce_compl_of_reachable_closed {G F : SimpleGraph V}
    {U : Set V} {a b : ℕ} (hF : G.IsComponentRegularFactor F a b)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ U → F.Reachable u v → v ∈ U) :
    (G.induce Uᶜ).IsComponentRegularFactor (F.induce Uᶜ) a b := by
  refine ⟨isGFFactor_iff.mpr ⟨fun x y hxy ↦ hF.le hxy, fun x ↦ ?_⟩,
    isComponentRegularNcard_of_adj fun x y hxy ↦ ?_⟩
  · rw [ncard_neighborSet_induce_compl_of_reachable_closed hclosed x]
    exact ⟨hF.le_ncard_neighborSet x.1, hF.ncard_neighborSet_le x.1⟩
  · rw [ncard_neighborSet_induce_compl_of_reachable_closed hclosed x,
      ncard_neighborSet_induce_compl_of_reachable_closed hclosed y]
    exact hF.isComponentRegularNcard.ncard_neighborSet_eq_of_adj hxy

/-- Enlarging `W` to `W'` (`W ⊆ W'`) by a set whose intersection with `Wᶜ` is `F`-reachability-
closed restricts any component-regular `[a, b]`-factor on `G.induce Wᶜ` to one on `G.induce W'ᶜ`.
-/
theorem exists_induce_compl_of_subset {G : SimpleGraph V} {W W' : Set V}
    {F : SimpleGraph ↑Wᶜ} {a b : ℕ}
    (hF : (G.induce Wᶜ).IsComponentRegularFactor F a b) (hWW' : W ⊆ W')
    (hclosed : ∀ ⦃x y : ↑Wᶜ⦄, x.1 ∈ W' → F.Reachable x y → y.1 ∈ W') :
    ∃ F' : SimpleGraph ↑W'ᶜ, (G.induce W'ᶜ).IsComponentRegularFactor F' a b := by
  let U : Set ↑Wᶜ := {x | x.1 ∈ W'}
  have hF_ind : ((G.induce Wᶜ).induce Uᶜ).IsComponentRegularFactor (F.induce Uᶜ) a b :=
    induce_compl_of_reachable_closed hF hclosed
  let e : (G.induce Wᶜ).induce Uᶜ ≃g G.induce W'ᶜ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, fun hvW ↦ hv (hWW' hvW)⟩, hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (e.exists_isComponentRegularFactor_iff).mp ⟨F.induce Uᶜ, hF_ind⟩

/-- Constructing a good even tree directly from an ambient component-regular `[1, 2]`-factor `F`
when `T.verts` is `F`-reachability-closed. -/
theorem isGoodEvenTree_of_reachable_closed {G F : SimpleGraph V} {T : G.Subgraph}
    (heven : IsEvenTree T.coe) (hF : G.IsComponentRegularFactor F 1 2)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ T.verts → F.Reachable u v → v ∈ T.verts) :
    IsGoodEvenTree T :=
  ⟨heven, F.induce T.vertsᶜ, induce_compl_of_reachable_closed hF hclosed⟩

/-- Extending a subset `T.verts ⊆ T'.verts` by an `F`-reachability-closed union of complement
components preserves the complement `[1, 2]`-factor condition for `IsGoodEvenTree`. -/
theorem isGoodEvenTree_of_subset_of_reachable_closed {G : SimpleGraph V}
    {T T' : G.Subgraph} {F : SimpleGraph ↑T.vertsᶜ}
    (heven : IsEvenTree T'.coe)
    (hF : (G.induce T.vertsᶜ).IsComponentRegularFactor F 1 2)
    (hsub : T.verts ⊆ T'.verts)
    (hclosed : ∀ ⦃x y : ↑T.vertsᶜ⦄, x.1 ∈ T'.verts → F.Reachable x y → y.1 ∈ T'.verts) :
    IsGoodEvenTree T' :=
  ⟨heven, exists_induce_compl_of_subset hF hsub hclosed⟩

end FactorRestriction

/-! ### 4. Degree Bounds for Nonbipartite Regular Graphs -/

section DegreeBounds

/-- Every locally finite `r`-regular nonbipartite graph has a nonempty vertex type and degree
`2 ≤ r`. -/
theorem two_le_of_isRegularOfDegree_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) :
    Nonempty V ∧ 2 ≤ r := by
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ hnbip hacyc.isBipartite
  obtain ⟨v, c, hc⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  refine ⟨⟨v⟩, ?_⟩
  have hpair : ({c.snd, c.penultimate} : Set V) ⊆ G.neighborSet v := fun w hw ↦ by
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    exacts [c.adj_snd hc.not_nil,
      Set.mem_singleton_iff.mp hw' ▸ (c.adj_penultimate hc.not_nil).symm]
  have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
  rwa [Set.ncard_pair hc.snd_ne_penultimate, G.ncard_neighborSet v, hreg v] at hle

/-- Every locally finite odd-`r`-regular nonbipartite graph satisfies `3 ≤ r`. -/
theorem three_le_of_odd_of_isRegularOfDegree_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hodd : Odd r)
    (hnbip : ¬ G.IsBipartite) : 3 ≤ r := by
  obtain ⟨_, hr2⟩ := two_le_of_isRegularOfDegree_of_not_isBipartite hreg hnbip
  obtain ⟨k, rfl⟩ := hodd
  omega

end DegreeBounds

/-! ### 5. Kano's `{k - 1, k}`-Factor Theorem, Petersen's `2`-Factor Theorem, and `{1, 2}`-Factors
with a `2`-Regular Component -/

section TwoRegularComponent

/-- **Kano's component-regular `{k - 1, k}`-factor theorem**: for positive integers `r` and `k`
with `3 * k ≤ 2 * (2 * r + 1)`, every finite `(2 * r + 1)`-regular simple graph admits a
component-regular `[k - 1, k]`-factor. -/
theorem kano_componentRegularFactor {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) (hbound : 3 * k ≤ 2 * (2 * r + 1))
    (hreg : G.IsRegularOfDegree (2 * r + 1)) :
    ∃ F : SimpleGraph V, G.IsComponentRegularFactor F (k - 1) k :=
  SimpleGraph.exists_isComponentRegularFactor_kano hr hk hbound hreg

/-- **Petersen's `2`-factor theorem**: every finite `(2 * k)`-regular simple graph with `0 < k`
contains a `2`-factor. -/
theorem petersen_two_factor {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree (2 * k)) :
    ∃ F : SimpleGraph V, G.IsKFactor F 2 :=
  SimpleGraph.exists_isKFactor_two_of_isRegularOfDegree_two_mul hk hreg

/-- Boundary counterexample at `k = 0`: the edgeless graph `⊥` on `Fin 2` is `(2 * 0)`-regular,
yet admits no `2`-factor. -/
theorem not_exists_isKFactor_two_zero_mul_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsRegularOfDegree (2 * 0) ∧
      ¬ ∃ F : SimpleGraph (Fin 2), (⊥ : SimpleGraph (Fin 2)).IsKFactor F 2 :=
  SimpleGraph.not_exists_isKFactor_two_bot_fin_two

/-- Every finite connected odd-`r`-regular simple graph with `3 ≤ r` admits a component-regular
`[1, 2]`-factor containing at least one `2`-regular connected component. -/
theorem exists_isComponentRegularFactor_one_two_and_two_regular_component {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree r) (hodd : Odd r) (hr3 : 3 ≤ r) :
    ∃ F : SimpleGraph V, G.IsComponentRegularFactor F 1 2 ∧
      ∃ C : F.ConnectedComponent, ∀ v ∈ C.supp, (F.neighborSet v).ncard = 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk_pos : 0 < k := by omega
  obtain ⟨F₀, hF₀⟩ := kano_componentRegularFactor hk_pos (k := 2) (by decide) (by omega) hreg
  by_cases hex : ∃ v₀ : V, (F₀.neighborSet v₀).ncard = 2
  · obtain ⟨v₀, hv₀⟩ := hex
    exact ⟨F₀, hF₀, F₀.connectedComponentMk v₀,
      fun v hv ↦ (hF₀.isComponentRegularNcard (ConnectedComponent.exact hv)).trans hv₀⟩
  · have hF₀_one : ∀ v : V, (F₀.neighborSet v).ncard = 1 := fun v ↦ by
      have h1 := hF₀.le_ncard_neighborSet v
      have h2 := hF₀.ncard_neighborSet_le v
      have hne : (F₀.neighborSet v).ncard ≠ 2 := fun h ↦ hex ⟨v, h⟩
      omega
    cases nonempty_fintype V
    classical
    have hG'_reg : (G \ F₀).IsRegularOfDegree (2 * k) := fun v ↦ by
      rw [← (G \ F₀).ncard_neighborSet, neighborSet_sdiff,
        Set.ncard_sdiff (neighborSet_mono hF₀.le v) (Set.toFinite _),
        G.ncard_neighborSet v, hreg v, hF₀_one v]
      omega
    obtain ⟨F₂, hF₂⟩ := petersen_two_factor hk_pos hG'_reg
    have hF₂G : G.IsKFactor F₂ 2 := hF₂.mono_graph sdiff_le
    obtain ⟨u₀⟩ := hconn.nonempty
    exact ⟨F₂, hF₂G.isComponentRegularFactor (by decide) le_rfl,
      F₂.connectedComponentMk u₀, fun v _ ↦ hF₂G.ncard_neighborSet v⟩

/-- Boundary counterexample at `r = 1`: `K₂` on `Fin 2` is connected and `1`-regular with `1` odd,
yet admits no component-regular `[1, 2]`-factor with a `2`-regular connected component. -/
theorem not_exists_two_regular_component_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
      Odd 1 ∧
      ¬ ∃ F : SimpleGraph (Fin 2),
          (⊤ : SimpleGraph (Fin 2)).IsComponentRegularFactor F 1 2 ∧
            ∃ C : F.ConnectedComponent, ∀ v ∈ C.supp, (F.neighborSet v).ncard = 2 := by
  refine ⟨pathGraph_two_eq_top ▸ connected_pathGraph_add_one 1, IsRegularOfDegree.top,
    odd_one, ?_⟩
  rintro ⟨F, hF, C, hC⟩
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have h2 : (F.neighborSet v).ncard = 2 := hC v hv
  have hle : (F.neighborSet v).ncard ≤ ((⊤ : SimpleGraph (Fin 2)).neighborSet v).ncard :=
    Set.ncard_le_ncard (neighborSet_mono hF.le v) (Set.toFinite _)
  rw [(⊤ : SimpleGraph (Fin 2)).ncard_neighborSet v, IsRegularOfDegree.top v] at hle
  change (F.neighborSet v).ncard ≤ Fintype.card (Fin 2) - 1 at hle
  simp [h2] at hle

end TwoRegularComponent

/-! ### 6. Independent-Set Boundary Expansion in Regular Nonbipartite Connected Graphs -/

section IndepSetExpansion

private lemma mem_of_reachable_of_adj_closed {V : Type*} {G : SimpleGraph V} {U : Set V}
    (hclosed : ∀ ⦃a b : V⦄, a ∈ U → G.Adj a b → b ∈ U) {u v : V} (hu : u ∈ U)
    (hreach : G.Reachable u v) : v ∈ U := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed hu hadj)

/-- **Independent-set expansion lemma**: in a finite `r`-regular nonbipartite connected simple
graph `G`, for every nonempty independent set `Y` and every `X` disjoint from `Y` with
`X.ncard ≤ Y.ncard`, there exists an edge of `G` joining some vertex `y ∈ Y` to a vertex outside
`X ∪ Y`. -/
theorem exists_adj_compl_union_of_isIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite)
    (hconn : G.Connected) {Y X : Set V} (hYne : Y.Nonempty) (hYind : G.IsIndepSet Y)
    (hdisj : Disjoint X Y) (hcard : X.ncard ≤ Y.ncard) :
    ∃ y ∈ Y, ∃ z ∉ X ∪ Y, G.Adj y z := by
  by_contra! hno
  obtain ⟨_, hr2⟩ := two_le_of_isRegularOfDegree_of_not_isBipartite hreg hnbip
  have hr_pos : 0 < r := by omega
  have hY_to_X : ∀ y ∈ Y, ∀ z, G.Adj y z → z ∈ X := fun y hy z hadj ↦ by
    have hz : z ∈ X ∪ Y := by by_contra hnot; exact hno y hy z hnot hadj
    exact hz.elim id fun hzY ↦ (hYind hy hzY hadj.ne hadj).elim
  cases nonempty_fintype V
  classical
  let Yf : Finset V := Y.toFinset
  let Xf : Finset V := X.toFinset
  let E : Finset (V × V) := (Yf ×ˢ Xf).filter fun p ↦ G.Adj p.1 p.2
  have hXf_le_Yf : Xf.card ≤ Yf.card := by simpa [Xf, Yf, ← Set.ncard_coe_finset] using hcard
  have hrow : ∀ y ∈ Yf, (Xf.filter (G.Adj y ·)).card = r := fun y hy ↦ by
    have hyY : y ∈ Y := Set.mem_toFinset.mp hy
    have heq : Xf.filter (G.Adj y ·) = G.neighborFinset y := by
      ext z; simp only [Finset.mem_filter, Xf, Set.mem_toFinset, mem_neighborFinset]
      exact ⟨And.right, fun hadj ↦ ⟨hY_to_X y hyY z hadj, hadj⟩⟩
    rw [heq, card_neighborFinset_eq_degree, hreg y]
  have hcol_sub : ∀ x : V, Yf.filter (G.Adj · x) ⊆ G.neighborFinset x := fun x y hy ↦
    (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2.symm
  have hcol_le : ∀ x ∈ Xf, (Yf.filter (G.Adj · x)).card ≤ r := fun x _ ↦
    (Finset.card_le_card (hcol_sub x)).trans_eq
      ((card_neighborFinset_eq_degree G x).trans (hreg x))
  have hE_left : E.card = Yf.card * r := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have hE_right_eq : E.card = ∑ x ∈ Xf, (Yf.filter (G.Adj · x)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    simp_rw [← Finset.card_filter]
  have hsum_le : ∑ x ∈ Xf, (Yf.filter (G.Adj · x)).card ≤ ∑ _ ∈ Xf, r :=
    Finset.sum_le_sum hcol_le
  have hXf_eq_Yf : Xf.card = Yf.card := by
    have hmul_le : Yf.card * r ≤ Xf.card * r := calc
      Yf.card * r = E.card := hE_left.symm
      _ = ∑ x ∈ Xf, (Yf.filter (G.Adj · x)).card := hE_right_eq
      _ ≤ ∑ _ ∈ Xf, r := hsum_le
      _ = Xf.card * r := by rw [Finset.sum_const, smul_eq_mul]
    exact le_antisymm hXf_le_Yf (Nat.le_of_mul_le_mul_right hmul_le hr_pos)
  have hsum_eq : ∑ x ∈ Xf, (Yf.filter (G.Adj · x)).card = ∑ _ ∈ Xf, r := by
    rw [← hE_right_eq, hE_left, ← hXf_eq_Yf, Finset.sum_const, smul_eq_mul]
  have hcol_eq : ∀ x ∈ Xf, (Yf.filter (G.Adj · x)).card = r :=
    (Finset.sum_eq_sum_iff_of_le hcol_le).mp hsum_eq
  have hX_to_Y : ∀ x ∈ X, ∀ z, G.Adj x z → z ∈ Y := fun x hx z hadj ↦ by
    have hcard_eq : (G.neighborFinset x).card ≤ (Yf.filter (G.Adj · x)).card := by
      rw [card_neighborFinset_eq_degree, hreg x, hcol_eq x (Set.mem_toFinset.mpr hx)]
    have hfin_eq : Yf.filter (G.Adj · x) = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le (hcol_sub x) hcard_eq
    exact Set.mem_toFinset.mp
      (Finset.mem_filter.mp (hfin_eq ▸ (G.mem_neighborFinset x z).mpr hadj)).1
  have hclosed : ∀ ⦃a b : V⦄, a ∈ X ∪ Y → G.Adj a b → b ∈ X ∪ Y := fun a b ha hadj ↦
    ha.elim (fun haX ↦ .inr (hX_to_Y a haX b hadj)) (fun haY ↦ .inl (hY_to_X a haY b hadj))
  obtain ⟨y₀, hy₀⟩ := hYne
  have huniv : ∀ v : V, v ∈ X ∪ Y := fun v ↦
    mem_of_reachable_of_adj_closed hclosed (.inr hy₀) (hconn y₀ v)
  have hbip : G.IsBipartiteWith X Y :=
    { disjoint := hdisj
      mem_of_adj := fun u v hadj ↦
        (huniv u).elim (fun huX ↦ .inl ⟨huX, hX_to_Y u huX v hadj⟩)
          (fun huY ↦ .inr ⟨huY, hY_to_X u huY v hadj⟩) }
  exact hnbip hbip.isBipartite

/-- Boundary counterexample at `Y = ∅`: on `G = K₄` (`(⊤ : SimpleGraph (Fin 4))`) with `Y = ∅`
and `X = ∅`, `G` is `3`-regular, nonbipartite, and connected, `Y ⊂ Set.univ` is an independent
set, and `X ⊂ Set.univ \ Y` is disjoint from `Y` with `X.ncard ≤ Y.ncard`, yet no edge leaves
`Y`. -/
theorem not_exists_adj_compl_union_empty_top_fin_four :
    let G : SimpleGraph (Fin 4) := ⊤
    let Y : Set (Fin 4) := ∅
    let X : Set (Fin 4) := ∅
    G.IsRegularOfDegree 3 ∧
      ¬ G.IsBipartite ∧
      G.Connected ∧
      Y ⊂ Set.univ ∧
      G.IsIndepSet Y ∧
      X ⊂ Set.univ \ Y ∧
      Disjoint X Y ∧
      X.ncard ≤ Y.ncard ∧
      ¬ ∃ y ∈ Y, ∃ z ∉ X ∪ Y, G.Adj y z := by
  intro G Y X
  have hnbip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (c.valid (show G.Adj 0 1 by decide))
    have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (show G.Adj 0 2 by decide))
    have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (show G.Adj 1 2 by decide))
    have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt
    omega
  have hconn : G.Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ .rfl else Adj.reachable (show G.Adj u v from h)⟩
  have hYss : Y ⊂ Set.univ := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _, fun h ↦ ?_⟩
    have h0 : (0 : Fin 4) ∈ Y := h ▸ Set.mem_univ 0
    exact Set.notMem_empty 0 h0
  exact ⟨IsRegularOfDegree.top, hnbip, hconn, hYss, Set.pairwise_empty _, by simp [X, Y, hYss],
    Set.disjoint_empty X, le_rfl, by simp [Y]⟩

end IndepSetExpansion

end Papers.arxiv_2408_07056
