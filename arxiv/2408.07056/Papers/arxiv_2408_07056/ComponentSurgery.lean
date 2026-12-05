module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07056.TreeGluing

/-!
# `{1, 2}`-Factor Component Classification, Atomic Surgeries, and Component Chains

This module establishes under standard Lean axioms the structural dichotomy, atomic component
surgeries, and multi-component chain constructions for component-regular `{1, 2}`-factors used in
Section 2 of `arXiv:2408.07056v1`:

1. **Component classification of `{1, 2}`-component-regular factors**
   (`connectedComponent_dichotomy`, `ncard_eq_of_isBipartiteWith_connectedComponent`,
   `exists_pointed_bipartition_of_isBipartite`): every connected component of a finite
   component-regular `[1, 2]`-factor is either a single edge (`ncard = 2`, `1`-regular, bipartite
   with `(1, 1)`-bipartition) or a `2`-regular cycle (`3 ≤ ncard`, bridgeless, with balanced
   bipartition of part size at least `2` whenever bipartite).
2. **Atomic odd-cycle and bipartite `{1, 2}`-component surgeries**: deleting one incident edge on
   an odd cycle placing a prescribed root on either the leaf side
   (`exists_subgraph_oddCycle_leaf_side`) or the internal side
   (`exists_subgraph_oddCycle_internal_side`), deleting `e_1(y₀, F_i)` on a bipartite
   `{1, 2}`-component (`exists_subgraph_bipartiteComp_minus_one`), and erasing `y₀` together with
   `e_2(y₀, F_p)` (`exists_subgraph_bipartiteComp_erase_vert`).
3. **Inductive bipartite `{1, 2}`-component chains**: open-tip
   (`exists_subgraph_open_bipartite_chain`) and erased-tip
   (`exists_subgraph_erased_bipartite_chain`) subtree constructions along pairwise-disjoint
   sequences of bipartite `{1, 2}`-components linked by edges from `Y_h` to `X_{h+1}`.

## Main declarations

- `Papers.arxiv_2408_07056.connectedComponent_dichotomy`
- `Papers.arxiv_2408_07056.ncard_eq_of_isBipartiteWith_connectedComponent`
- `Papers.arxiv_2408_07056.exists_pointed_bipartition_of_isBipartite`
- `Papers.arxiv_2408_07056.exists_subgraph_oddCycle_leaf_side`
- `Papers.arxiv_2408_07056.exists_subgraph_oddCycle_internal_side`
- `Papers.arxiv_2408_07056.exists_subgraph_bipartiteComp_minus_one`
- `Papers.arxiv_2408_07056.exists_subgraph_bipartiteComp_erase_vert`
- `Papers.arxiv_2408_07056.exists_subgraph_open_bipartite_chain`
- `Papers.arxiv_2408_07056.exists_subgraph_erased_bipartite_chain`

## Source correspondence

Corresponds to the component-deletion operations `e_1(v, F_i)` and `e_2(v, F_i)` and the inductive
chain surgeries in Section 2 of `arXiv:2408.07056v1` (`main.tex`,
lines 195–313, supporting , , and `\label{X_{0}}`).
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

/-! ### 1. `{1, 2}`-Factor Component Classification and Atomic Surgeries -/

section ComponentClassificationAndSurgeries

private lemma connected_induce_connectedComponent {W : Type*} {F : SimpleGraph W}
    (C : F.ConnectedComponent) : (F.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hv.symm)
  have hlift : ∀ {a b : W} (q : F.Walk a b) (ha : a ∈ C.supp),
      ∃ hb : b ∈ C.supp, (F.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q ha
    induction q with
    | nil => exact ⟨ha, .rfl⟩
    | cons hadj _ ih =>
      have hw : _ ∈ C.supp := ha ▸ ConnectedComponent.sound hadj.symm.reachable
      obtain ⟨hb, hr⟩ := ih hw
      exact ⟨hb, (show (F.induce C.supp).Adj ⟨_, ha⟩ ⟨_, hw⟩ from hadj).reachable.trans hr⟩
  exact (hlift p hu).2

private lemma neighborSet_deleteEdges_fst {α : Type*} {K : SimpleGraph α} {a b : α}
    (hab : K.Adj a b) : (K.deleteEdges {s(a, b)}).neighborSet a = K.neighborSet a \ {b} := by
  ext w
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_sdiff]
  refine ⟨fun ⟨hw, hne⟩ ↦ ⟨hw, fun hwb ↦ hne (hwb ▸ rfl)⟩, fun ⟨hw, hwb⟩ ↦ ⟨hw, fun heq ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
  exacts [hwb h2, hab.ne h1]

private lemma neighborSet_deleteEdges_of_ne {α : Type*} {K : SimpleGraph α} {a b x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    (K.deleteEdges {s(a, b)}).neighborSet x = K.neighborSet x := by
  ext w
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨And.left, fun hw ↦ ⟨hw, fun heq ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [hxa h1, hxb h1]

private lemma pair_bipartition_eq {α : Type*} {a b : α} {A B : Set α}
    (huniv : (Set.univ : Set α) = {a, b}) (hdisj : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) :
    A = {a} ∧ B = {b} := by
  refine ⟨?_, ?_⟩ <;> ext z <;> have hz_ab : z ∈ ({a, b} : Set α) := huniv ▸ Set.mem_univ z
  · exact ⟨fun hz ↦ hz_ab.elim Set.mem_singleton_iff.mpr fun hzb ↦
      (Set.disjoint_left.mp hdisj hz (Set.mem_singleton_iff.mp hzb ▸ hb)).elim,
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ ha⟩
  · exact ⟨fun hz ↦ hz_ab.elim (fun hza ↦ (Set.disjoint_left.mp hdisj (hza ▸ ha) hz).elim) id,
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hb⟩

private lemma connected_ncard_one_structure {α : Type*} [Finite α] {K : SimpleGraph α}
    (hconn : K.Connected) (hdeg : ∀ x : α, (K.neighborSet x).ncard = 1) :
    Nat.card α = 2 ∧ K.IsTree ∧ K.IsBipartite ∧
      ∀ X Y : Set α, X ∪ Y = Set.univ → K.IsBipartiteWith X Y → X.ncard = 1 ∧ Y.ncard = 1 := by
  obtain ⟨x₀⟩ := hconn.nonempty
  obtain ⟨y₀, hy₀_set⟩ := Set.ncard_eq_one.mp (hdeg x₀)
  have hadj₀ : K.Adj x₀ y₀ := by
    change y₀ ∈ K.neighborSet x₀; rw [hy₀_set]; rfl
  have hxy_ne : x₀ ≠ y₀ := hadj₀.ne
  obtain ⟨z₀, hz₀_set⟩ := Set.ncard_eq_one.mp (hdeg y₀)
  have hzx : x₀ = z₀ := by
    have hx_mem : x₀ ∈ K.neighborSet y₀ := hadj₀.symm
    rwa [hz₀_set, Set.mem_singleton_iff] at hx_mem
  rw [← hzx] at hz₀_set
  have huniv_pair : (Set.univ : Set α) = {x₀, y₀} := by
    ext w
    simp only [Set.mem_univ, true_iff]
    obtain ⟨p⟩ := hconn x₀ w
    have hclosed : ∀ {a b : α}, a ∈ ({x₀, y₀} : Set α) → K.Adj a b → b ∈ ({x₀, y₀} : Set α) := by
      intro a b ha hab
      rcases Set.mem_insert_iff.mp ha with hax | hb'
      · rw [hax] at hab; change b ∈ K.neighborSet x₀ at hab; rw [hy₀_set] at hab; exact .inr hab
      · rw [Set.mem_singleton_iff.mp hb'] at hab
        change b ∈ K.neighborSet y₀ at hab
        rw [hz₀_set, Set.mem_singleton_iff] at hab
        exact .inl hab
    have hwalk : ∀ {a b : α}, K.Walk a b → a ∈ ({x₀, y₀} : Set α) → b ∈ ({x₀, y₀} : Set α) := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons h _ ih => exact ih (hclosed ha h)
    exact hwalk p (.inl rfl)
  have hcard : Nat.card α = 2 := by
    rw [← Set.ncard_univ, huniv_pair, Set.ncard_pair hxy_ne]
  have hedge_eq : K.edgeSet = {s(x₀, y₀)} := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ hadj₀) (fun ⟨rfl, rfl⟩ ↦ hadj₀.symm)⟩
    rcases Set.mem_insert_iff.mp (huniv_pair ▸ Set.mem_univ a) with ha1 | ha2 <;>
      rcases Set.mem_insert_iff.mp (huniv_pair ▸ Set.mem_univ b) with hb1 | hb2
    · exact (hab.ne (ha1.trans hb1.symm)).elim
    · exact .inl ⟨ha1, Set.mem_singleton_iff.mp hb2⟩
    · exact .inr ⟨Set.mem_singleton_iff.mp ha2, hb1⟩
    · exact (hab.ne ((Set.mem_singleton_iff.mp ha2).trans
        (Set.mem_singleton_iff.mp hb2).symm)).elim
  have hTree : K.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, hedge_eq, Set.ncard_singleton, hcard]
    exact ⟨hconn, rfl⟩
  refine ⟨hcard, hTree, hTree.isBipartite, fun X Y _ hbip ↦ ?_⟩
  rcases hbip.mem_of_adj hadj₀ with ⟨hxX, hyY⟩ | ⟨hxY, hyX⟩
  · obtain ⟨rfl, rfl⟩ := pair_bipartition_eq huniv_pair hbip.disjoint hxX hyY
    simp
  · obtain ⟨rfl, rfl⟩ := pair_bipartition_eq huniv_pair hbip.disjoint.symm hxY hyX
    simp

private lemma connected_ncard_two_not_isBridge {α : Type*} [Finite α] {K : SimpleGraph α}
    (hdeg : ∀ x : α, (K.neighborSet x).ncard = 2) {u v : α} (hadj : K.Adj u v) :
    ¬ K.IsBridge s(u, v) := by
  intro hbr
  cases nonempty_fintype α
  classical
  let K' := K.deleteEdges {s(u, v)}
  let C := K'.connectedComponentMk u
  have hv_not : v ∉ C.supp := fun hv ↦ hbr (ConnectedComponent.exact hv).symm
  let H := K'.induce C.supp
  let u₀ : C.supp := ⟨u, rfl⟩
  have hdeg_u : H.degree u₀ = 1 := by
    rw [degree_induce_connectedComponent_supp C (rfl : u ∈ C.supp), ← K'.ncard_neighborSet u,
      neighborSet_deleteEdges_fst hadj,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hadj) (Set.toFinite _), hdeg u,
      Set.ncard_singleton]
  have hdeg_other : ∀ z ∈ Finset.univ.erase u₀, H.degree z = 2 := fun z hz ↦ by
    have hzu : z.1 ≠ u := fun h ↦ (Finset.ne_of_mem_erase hz) (Subtype.ext h)
    have hzv : z.1 ≠ v := fun h ↦ hv_not (h ▸ z.2)
    rw [degree_induce_connectedComponent_supp C z.2, ← K'.ncard_neighborSet z.1,
      neighborSet_deleteEdges_of_ne hzu hzv, hdeg z.1]
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀), hdeg_u,
    Finset.sum_congr rfl hdeg_other, Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma isTree_deleteEdges_of_ncard_two {α : Type*} [Finite α] {K : SimpleGraph α}
    (hconn : K.Connected) (hdeg : ∀ x : α, (K.neighborSet x).ncard = 2) {u v : α}
    (hadj : K.Adj u v) :
    (K.deleteEdges {s(u, v)}).IsTree := by
  have hconn' : (K.deleteEdges {s(u, v)}).Connected :=
    hconn.preconnected.connected_deleteEdges_of_not_isBridge
      (connected_ncard_two_not_isBridge hdeg hadj)
  cases nonempty_fintype α
  classical
  have hreg : ∀ x : α, K.degree x = 2 := fun x ↦ (K.ncard_neighborSet x).symm.trans (hdeg x)
  have hsum := K.sum_degrees_eq_twice_card_edges
  simp_rw [hreg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [isTree_iff_connected_and_card]
  refine ⟨hconn', ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  have herase : (K.deleteEdges {s(u, v)}).edgeFinset = K.edgeFinset.erase s(u, v) := by
    ext e; simp [edgeSet_deleteEdges, and_comm]
  have hmem : s(u, v) ∈ K.edgeFinset := mem_edgeFinset.mpr hadj
  have hpos : 1 ≤ K.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), hmem⟩
  rw [herase, Finset.card_erase_of_mem hmem]
  omega

private lemma connected_ncard_two_structure {α : Type*} [Finite α] {K : SimpleGraph α}
    (hconn : K.Connected) (hdeg : ∀ x : α, (K.neighborSet x).ncard = 2) :
    3 ≤ Nat.card α ∧
      (∀ x y : α, K.Adj x y → ¬ K.IsBridge s(x, y)) ∧
      ∀ X Y : Set α, X ∪ Y = Set.univ → K.IsBipartiteWith X Y →
        X.ncard = Y.ncard ∧ 2 ≤ X.ncard := by
  obtain ⟨x₀⟩ := hconn.nonempty
  cases nonempty_fintype α
  classical
  have hsub : K.neighborSet x₀ ⊆ ({x₀}ᶜ : Set α) := fun w hw hwx ↦
    hw.ne (Set.mem_singleton_iff.mp hwx).symm
  have hcard3 : 3 ≤ Nat.card α := by
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hdeg x₀, Set.ncard_compl ({x₀} : Set α), Set.ncard_singleton] at hle
    omega
  refine ⟨hcard3, fun x y hxy ↦ connected_ncard_two_not_isBridge hdeg hxy,
    fun X Y hXY hbip ↦ ?_⟩
  have hreg : ∀ x : α, K.degree x = 2 := fun x ↦ (K.ncard_neighborSet x).symm.trans (hdeg x)
  let Xf := X.toFinset
  let Yf := Y.toFinset
  have hbip_fin : K.IsBipartiteWith (Xf : Set α) (Yf : Set α) := by simpa [Xf, Yf] using hbip
  have hsum := isBipartiteWith_sum_degrees_eq hbip_fin
  simp_rw [hreg, Finset.sum_const, smul_eq_mul] at hsum
  have hcard_eq : X.ncard = Y.ncard := by
    have hXf : Xf.card = Yf.card := by omega
    simpa [Xf, Yf, ← Set.ncard_coe_finset] using hXf
  have htot : X.ncard + Y.ncard = Nat.card α := by
    rw [← Set.ncard_union_eq hbip.disjoint (Set.toFinite _) (Set.toFinite _), hXY, Set.ncard_univ]
  exact ⟨hcard_eq, by omega⟩

/-- **Component dichotomy for component-regular `{1, 2}`-factors**: every connected component `C`
of a finite component-regular `[1, 2]`-factor `F` is either a single edge (`C.supp.ncard = 2`,
bipartite with `(1, 1)`-bipartitions) or a `2`-regular cycle (`3 ≤ C.supp.ncard`, bridgeless, with
balanced bipartitions of part size at least `2` whenever bipartite). -/
theorem connectedComponent_dichotomy {W : Type*} [Finite W]
    {H F : SimpleGraph W} (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent) :
    ((∀ x ∈ C.supp, (F.neighborSet x).ncard = 1) ∧
      C.supp.ncard = 2 ∧
      (F.induce C.supp).Connected ∧
      (F.induce C.supp).IsBipartite ∧
      ∀ X Y : Set C.supp, X ∪ Y = Set.univ → (F.induce C.supp).IsBipartiteWith X Y →
        X.ncard = 1 ∧ Y.ncard = 1) ∨
    ((∀ x ∈ C.supp, (F.neighborSet x).ncard = 2) ∧
      3 ≤ C.supp.ncard ∧
      (F.induce C.supp).Connected ∧
      (∀ x y : C.supp, (F.induce C.supp).Adj x y → ¬ (F.induce C.supp).IsBridge s(x, y)) ∧
      ∀ X Y : Set C.supp, X ∪ Y = Set.univ → (F.induce C.supp).IsBipartiteWith X Y →
        X.ncard = Y.ncard ∧ 2 ≤ X.ncard) := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have hconnC : (F.induce C.supp).Connected := connected_induce_connectedComponent C
  have h1 := hF.le_ncard_neighborSet v₀
  have h2 := hF.ncard_neighborSet_le v₀
  have hdich : (F.neighborSet v₀).ncard = 1 ∨ (F.neighborSet v₀).ncard = 2 := by omega
  have hconst : ∀ v ∈ C.supp, (F.neighborSet v).ncard = (F.neighborSet v₀).ncard := fun v hv ↦
    hF.isComponentRegularNcard (ConnectedComponent.exact (hv.trans hv₀.symm))
  rcases hdich with hd1 | hd2
  · left
    have hall1 : ∀ v ∈ C.supp, (F.neighborSet v).ncard = 1 := fun v hv ↦ (hconst v hv).trans hd1
    have hind1 : ∀ x : C.supp, ((F.induce C.supp).neighborSet x).ncard = 1 := fun x ↦
      (ncard_neighborSet_induce_connectedComponent_supp C x.2).trans (hall1 x.1 x.2)
    obtain ⟨hcard, _, hbip, hparts⟩ := connected_ncard_one_structure hconnC hind1
    rw [Nat.card_coe_set_eq] at hcard
    exact ⟨hall1, hcard, hconnC, hbip, hparts⟩
  · right
    have hall2 : ∀ v ∈ C.supp, (F.neighborSet v).ncard = 2 := fun v hv ↦ (hconst v hv).trans hd2
    have hind2 : ∀ x : C.supp, ((F.induce C.supp).neighborSet x).ncard = 2 := fun x ↦
      (ncard_neighborSet_induce_connectedComponent_supp C x.2).trans (hall2 x.1 x.2)
    obtain ⟨hcard3, hbr, hparts⟩ := connected_ncard_two_structure hconnC hind2
    rw [Nat.card_coe_set_eq] at hcard3
    exact ⟨hall2, hcard3, hconnC, hbr, hparts⟩

/-- Every covering bipartition `(X, Y)` of any bipartite component `C` of a finite
component-regular `[1, 2]`-factor satisfies `X.ncard = Y.ncard`, with `X` and `Y` nonempty. -/
theorem ncard_eq_of_isBipartiteWith_connectedComponent {W : Type*}
    [Finite W] {H F : SimpleGraph W} (hF : H.IsComponentRegularFactor F 1 2)
    (C : F.ConnectedComponent) {X Y : Set C.supp} (huniv : X ∪ Y = Set.univ)
    (hbip : (F.induce C.supp).IsBipartiteWith X Y) :
    X.ncard = Y.ncard ∧ X.Nonempty ∧ Y.Nonempty := by
  rcases connectedComponent_dichotomy hF C with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, h2⟩
  · obtain ⟨hx, hy⟩ := h1 X Y huniv hbip
    exact ⟨hx.trans hy.symm, (Set.ncard_pos (Set.toFinite _)).mp (by omega),
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩
  · obtain ⟨hxy, hx2⟩ := h2 X Y huniv hbip
    exact ⟨hxy, (Set.ncard_pos (Set.toFinite _)).mp (by omega),
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)⟩

/-- For any bipartite connected component `C` of a finite component-regular `[1, 2]`-factor `F`
and any prescribed vertex `v₀ ∈ C.supp`, there exists a balanced bipartition `(X_C, Y_C)` of
`C.supp` in `W` placing `v₀ ∈ X_C`. -/
theorem exists_pointed_bipartition_of_isBipartite {W : Type*} [Finite W]
    {H F : SimpleGraph W} (hF : H.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent)
    (hbipC : (F.induce C.supp).IsBipartite) {v₀ : W} (hv₀ : v₀ ∈ C.supp) :
    ∃ X_C Y_C : Set W,
      X_C ∪ Y_C = C.supp ∧
      Disjoint X_C Y_C ∧
      (∀ ⦃a b : C.supp⦄, (F.induce C.supp).Adj a b →
        (a.1 ∈ X_C ∧ b.1 ∈ Y_C) ∨ (a.1 ∈ Y_C ∧ b.1 ∈ X_C)) ∧
      X_C.ncard = Y_C.ncard ∧
      v₀ ∈ X_C := by
  obtain ⟨c⟩ := hbipC
  let X' : Set C.supp := {x | c x = c ⟨v₀, hv₀⟩}
  let Y' : Set C.supp := {x | c x ≠ c ⟨v₀, hv₀⟩}
  have huniv' : X' ∪ Y' = Set.univ := by ext x; simp [X', Y', em]
  have hbip' : (F.induce C.supp).IsBipartiteWith X' Y' :=
    { disjoint := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1
      mem_of_adj := fun a b hadj ↦ by
        have hne : c a ≠ c b := c.valid hadj
        by_cases ha : c a = c ⟨v₀, hv₀⟩
        · exact .inl ⟨ha, fun hb ↦ hne (ha.trans hb.symm)⟩
        · have hb : c b = c ⟨v₀, hv₀⟩ := by
            have h1 := (c a).isLt; have h2 := (c b).isLt; have h3 := (c ⟨v₀, hv₀⟩).isLt
            have hne' := Fin.val_ne_of_ne hne
            have ha' := Fin.val_ne_of_ne ha
            exact Fin.ext (by omega)
          exact .inr ⟨ha, hb⟩ }
  obtain ⟨hcard_eq, _, _⟩ :=
    ncard_eq_of_isBipartiteWith_connectedComponent hF C huniv' hbip'
  refine ⟨Subtype.val '' X', Subtype.val '' Y', ?_,
    Set.disjoint_image_of_injective Subtype.val_injective hbip'.disjoint, ?_, ?_,
    ⟨⟨v₀, hv₀⟩, rfl, rfl⟩⟩
  · rw [← Set.image_union, huniv', Set.image_univ, Subtype.range_coe]
  · intro a b hadj
    rcases hbip'.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    exacts [.inl ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, .inr ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩]
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, hcard_eq]

private def subgraphOfInduceLe {V : Type*} {G : SimpleGraph V} {S : Set V} (K : SimpleGraph S)
    (hK : K ≤ G.induce S) : G.Subgraph where
  verts := S
  Adj a b := ∃ (ha : a ∈ S) (hb : b ∈ S), K.Adj ⟨a, ha⟩ ⟨b, hb⟩
  adj_sub := fun ⟨_, _, hadj⟩ ↦ hK hadj
  edge_vert := fun ⟨ha, _, _⟩ ↦ ha
  symm.symm _ _ := fun ⟨ha, hb, hadj⟩ ↦ ⟨hb, ha, hadj.symm⟩

private lemma coe_subgraphOfInduceLe {V : Type*} {G : SimpleGraph V} {S : Set V}
    (K : SimpleGraph S) (hK : K ≤ G.induce S) :
    (subgraphOfInduceLe K hK).coe = K := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨ha, hb, hadj⟩⟩

private lemma ncard_neighborSet_subgraphOfInduceLe {V : Type*} {G : SimpleGraph V} {S : Set V}
    (K : SimpleGraph S) (hK : K ≤ G.induce S) (x : S) :
    ((subgraphOfInduceLe K hK).neighborSet x.1).ncard = (K.neighborSet x).ncard := by
  have himg : (subgraphOfInduceLe K hK).neighborSet x.1 = Subtype.val '' K.neighborSet x := by
    ext w
    simp only [Subgraph.mem_neighborSet, subgraphOfInduceLe, Set.mem_image,
      SimpleGraph.mem_neighborSet, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hw, hadj⟩ ↦ ⟨hw, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨x.2, hw, hadj⟩⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma oddCycle_deleteEdge_core {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {F_S : SimpleGraph S} (hsub : F_S ≤ G.induce S) (hconn : F_S.Connected)
    (hdeg : ∀ x : S, (F_S.neighborSet x).ncard = 2) (hnbip : ¬ F_S.IsBipartite)
    {a b : S} (hab : F_S.Adj a b) :
    let K := F_S.deleteEdges {s(a, b)}
    let X' : Set S := {z | Even (K.dist a z)}
    let Y' : Set S := {z | Odd (K.dist a z)}
    let T_S := subgraphOfInduceLe K ((deleteEdges_le _).trans hsub)
    T_S.verts = S ∧
      T_S.coe.IsTree ∧
      IsBipartiteOn T_S (Subtype.val '' X') (Subtype.val '' Y') ∧
      a ∈ X' ∧ b ∈ X' ∧
      ∀ y ∈ Subtype.val '' Y', (T_S.neighborSet y).ncard = 2 := by
  intro K X' Y' T_S
  have hK_tree : K.IsTree := isTree_deleteEdges_of_ncard_two hconn hdeg hab
  have huniv' : X' ∪ Y' = Set.univ := by
    ext z; simpa [X', Y'] using Nat.even_or_odd (K.dist a z)
  have hbipK : K.IsBipartiteWith X' Y' :=
    { disjoint := Set.disjoint_left.mpr fun _ hE hO ↦ (Nat.not_odd_iff_even.mpr hE) hO
      mem_of_adj := fun u w huw ↦ by
        simp only [X', Y', Set.mem_ofPred_eq]
        rcases hK_tree.dist_eq_dist_add_one_of_adj a huw with h1 | h2
        · rcases Nat.even_or_odd (K.dist a w) with hwE | hwO
          exacts [.inr ⟨h1 ▸ hwE.add_one, hwE⟩, .inl ⟨h1 ▸ hwO.add_one, hwO⟩]
        · rcases Nat.even_or_odd (K.dist a u) with huE | huO
          exacts [.inl ⟨huE, h2 ▸ huE.add_one⟩, .inr ⟨huO, h2 ▸ huO.add_one⟩] }
  have haX : a ∈ X' := by simp [X', Even.zero]
  have hbX : b ∈ X' := by
    rcases (huniv' ▸ Set.mem_univ b : b ∈ X' ∪ Y') with hbX | hbY
    · exact hbX
    · exfalso
      refine hnbip (IsBipartiteWith.isBipartite (s := X') (t := Y') ⟨hbipK.disjoint, ?_⟩)
      intro u w huw
      by_cases he : s(u, w) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [.inl ⟨haX, hbY⟩, .inr ⟨hbY, haX⟩]
      · exact hbipK.mem_of_adj (deleteEdges_adj.mpr ⟨huw, he⟩)
  have hbipT : IsBipartiteOn T_S (Subtype.val '' X') (Subtype.val '' Y') := by
    refine isBipartiteOn_iff.mpr
      ⟨?_, Set.disjoint_image_of_injective Subtype.val_injective hbipK.disjoint, ?_⟩
    · rw [← Set.image_union, huniv', Set.image_univ, Subtype.range_coe]; rfl
    · rintro _ _ ⟨huS, hwS, huw⟩
      rcases hbipK.mem_of_adj huw with ⟨hu, hw⟩ | ⟨hu, hw⟩
      exacts [.inl ⟨⟨⟨_, huS⟩, hu, rfl⟩, ⟨⟨_, hwS⟩, hw, rfl⟩⟩,
        .inr ⟨⟨⟨_, huS⟩, hu, rfl⟩, ⟨⟨_, hwS⟩, hw, rfl⟩⟩]
  refine ⟨rfl, (coe_subgraphOfInduceLe K _) ▸ hK_tree, hbipT, haX, hbX, ?_⟩
  rintro _ ⟨y, hyY, rfl⟩
  have hya : y ≠ a := fun h ↦ Set.disjoint_left.mp hbipK.disjoint (h ▸ haX) hyY
  have hyb : y ≠ b := fun h ↦ Set.disjoint_left.mp hbipK.disjoint (h ▸ hbX) hyY
  rw [ncard_neighborSet_subgraphOfInduceLe, neighborSet_deleteEdges_of_ne hya hyb, hdeg y]

/-- **Atomic odd-cycle surgery (root on leaf side)**: deleting one incident edge at `u₀` from a
finite connected nonbipartite `2`-regular component `F_S ≤ G.induce S` yields a subtree `T_S` on
`S` with bipartition `(X_S, Y_S)` such that `u₀.1 ∈ X_S` and every vertex of `Y_S` has
neighbor-set `ncard` equal to `2`. -/
theorem exists_subgraph_oddCycle_leaf_side {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {F_S : SimpleGraph S} (hsub : F_S ≤ G.induce S) (hconn : F_S.Connected)
    (hdeg : ∀ x : S, (F_S.neighborSet x).ncard = 2) (hnbip : ¬ F_S.IsBipartite) (u₀ : S) :
    ∃ (T_S : G.Subgraph) (X_S Y_S : Set V),
      T_S.verts = S ∧
      T_S.coe.IsTree ∧
      IsBipartiteOn T_S X_S Y_S ∧
      u₀.1 ∈ X_S ∧
      ∀ y ∈ Y_S, (T_S.neighborSet y).ncard = 2 := by
  have hpos : 0 < (F_S.neighborSet u₀).ncard := by rw [hdeg u₀]; decide
  obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  obtain ⟨hverts, hTree, hbip, hu₀X, _, hY⟩ :=
    oddCycle_deleteEdge_core hsub hconn hdeg hnbip hw₀
  exact ⟨_, _, _, hverts, hTree, hbip, ⟨u₀, hu₀X, rfl⟩, hY⟩

/-- **Atomic odd-cycle surgery (root on internal side)**: deleting the edge `v₁ v₂` adjacent to a
neighbor `v₁` of `u₀` (`v₂ ≠ u₀`) in a finite connected nonbipartite `2`-regular component
`F_S ≤ G.induce S` yields a subtree `T_S` on `S` with bipartition `(X_S, Y_S)` such that
`u₀.1 ∈ Y_S` and every vertex of `Y_S` has neighbor-set `ncard` equal to `2`. -/
theorem exists_subgraph_oddCycle_internal_side {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {F_S : SimpleGraph S} (hsub : F_S ≤ G.induce S) (hconn : F_S.Connected)
    (hdeg : ∀ x : S, (F_S.neighborSet x).ncard = 2) (hnbip : ¬ F_S.IsBipartite) (u₀ : S) :
    ∃ (T_S : G.Subgraph) (X_S Y_S : Set V),
      T_S.verts = S ∧
      T_S.coe.IsTree ∧
      IsBipartiteOn T_S X_S Y_S ∧
      u₀.1 ∈ Y_S ∧
      ∀ y ∈ Y_S, (T_S.neighborSet y).ncard = 2 := by
  have hpos : 0 < (F_S.neighborSet u₀).ncard := by rw [hdeg u₀]; decide
  obtain ⟨v₁, h01⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  have hv₁_diff : 0 < (F_S.neighborSet v₁ \ {u₀}).ncard := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h01.symm) (Set.toFinite _), hdeg v₁,
      Set.ncard_singleton]
    decide
  obtain ⟨v₂, hv₂_mem⟩ := (Set.ncard_pos (Set.toFinite _)).mp hv₁_diff
  have h12 : F_S.Adj v₁ v₂ := hv₂_mem.1
  have hv₂_ne : v₂ ≠ u₀ := hv₂_mem.2
  let K := F_S.deleteEdges {s(v₁, v₂)}
  let X_S : Set V := Subtype.val '' ({z : S | Even (K.dist v₁ z)} : Set S)
  let Y_S : Set V := Subtype.val '' ({z : S | Odd (K.dist v₁ z)} : Set S)
  let T_S := subgraphOfInduceLe K ((deleteEdges_le _).trans hsub)
  obtain ⟨hverts, hTree, hbip, hv₁X, _, hY⟩ :=
    oddCycle_deleteEdge_core hsub hconn hdeg hnbip h12
  have hK_adj : K.Adj v₁ u₀ := by
    refine deleteEdges_adj.mpr ⟨h01.symm, fun heq ↦ ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h2⟩ | ⟨h1, _⟩
    exacts [hv₂_ne h2.symm, h12.ne h1]
  have hu₀Y : u₀.1 ∈ Y_S := by
    have hT_adj : T_S.Adj v₁.1 u₀.1 := ⟨v₁.2, u₀.2, hK_adj⟩
    rcases hbip.mem_of_adj hT_adj with ⟨_, hu₀Y⟩ | ⟨hv₁Y, _⟩
    · exact hu₀Y
    · exact (Set.disjoint_left.mp hbip.disjoint ⟨v₁, hv₁X, rfl⟩ hv₁Y).elim
  exact ⟨T_S, X_S, Y_S, hverts, hTree, hbip, hu₀Y, hY⟩

/-- **Atomic bipartite `{1, 2}`-component single-edge deletion**: for a finite connected `1`- or
`2`-regular bipartite component `F_S ≤ G.induce S` with bipartition `(X_S, Y_S)` and chosen vertex
`y₀ ∈ Y_S`, keeping the single edge in the `1`-regular case or deleting one incident edge at `y₀`
in the `2`-regular case yields a subtree `T_S` on `S` preserving `(X_S, Y_S)` with
`(T_S.neighborSet y₀).ncard = 1` and `(T_S.neighborSet y).ncard = 2` for all `y ∈ Y_S \ {y₀}`. -/
theorem exists_subgraph_bipartiteComp_minus_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {S X_S Y_S : Set V} {F_S : SimpleGraph S}
    (hsub : F_S ≤ G.induce S) (hconn : F_S.Connected)
    (hdeg : (∀ x : S, (F_S.neighborSet x).ncard = 1) ∨ (∀ x : S, (F_S.neighborSet x).ncard = 2))
    (huniv : X_S ∪ Y_S = S) (hdisj : Disjoint X_S Y_S)
    (hbip : ∀ ⦃a b : S⦄, F_S.Adj a b → (a.1 ∈ X_S ∧ b.1 ∈ Y_S) ∨ (a.1 ∈ Y_S ∧ b.1 ∈ X_S))
    {y₀ : V} (hy₀ : y₀ ∈ Y_S) :
    ∃ T_S : G.Subgraph,
      T_S.verts = S ∧
      T_S.coe.IsTree ∧
      IsBipartiteOn T_S X_S Y_S ∧
      (T_S.neighborSet y₀).ncard = 1 ∧
      ∀ y ∈ Y_S, y ≠ y₀ → (T_S.neighborSet y).ncard = 2 := by
  have hy₀S : y₀ ∈ S := huniv ▸ .inr hy₀
  let y₀' : S := ⟨y₀, hy₀S⟩
  rcases hdeg with hdeg1 | hdeg2
  · obtain ⟨_, hTree, _, hparts⟩ := connected_ncard_one_structure hconn hdeg1
    let T_S := subgraphOfInduceLe F_S hsub
    have hbipT : IsBipartiteOn T_S X_S Y_S :=
      isBipartiteOn_iff.mpr
        ⟨huniv, hdisj, fun _ _ ⟨ha, hb, hab⟩ ↦ hbip (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) hab⟩
    have huniv' : {x : S | x.1 ∈ X_S} ∪ {y : S | y.1 ∈ Y_S} = Set.univ := by
      ext z; exact ⟨fun _ ↦ Set.mem_univ z, fun _ ↦ huniv.symm ▸ z.2⟩
    have hbipF : F_S.IsBipartiteWith {x : S | x.1 ∈ X_S} {y : S | y.1 ∈ Y_S} := by
      have hb := hbipT.isBipartiteWith_coe
      rwa [coe_subgraphOfInduceLe F_S hsub] at hb
    obtain ⟨_, hY1⟩ := hparts _ _ huniv' hbipF
    have hY_img : Subtype.val '' ({y : S | y.1 ∈ Y_S} : Set S) = Y_S := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨huniv ▸ .inr hv, hv⟩⟩
    have hY_ncard : Y_S.ncard = 1 := by
      rw [← hY_img, Set.ncard_image_of_injective _ Subtype.val_injective, hY1]
    obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hY_ncard
    have hy₀_mem : y₀ ∈ ({z} : Set V) := hz_eq ▸ hy₀
    have hz_y₀ : z = y₀ := (Set.mem_singleton_iff.mp hy₀_mem).symm
    subst hz_y₀
    refine ⟨T_S, rfl, (coe_subgraphOfInduceLe F_S hsub) ▸ hTree, hbipT,
      (ncard_neighborSet_subgraphOfInduceLe F_S hsub y₀').trans (hdeg1 y₀'), fun y hy hne ↦ ?_⟩
    have hy_mem : y ∈ ({z} : Set V) := hz_eq ▸ hy
    exact (hne (Set.mem_singleton_iff.mp hy_mem)).elim
  · have hpos : 0 < (F_S.neighborSet y₀').ncard := by rw [hdeg2 y₀']; decide
    obtain ⟨x₀, hadj₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have hx₀X : x₀.1 ∈ X_S := by
      rcases hbip hadj₀ with ⟨hyX, _⟩ | ⟨_, hxX⟩
      · exact (Set.disjoint_left.mp hdisj hyX hy₀).elim
      · exact hxX
    let K := F_S.deleteEdges {s(y₀', x₀)}
    have hK_tree : K.IsTree := isTree_deleteEdges_of_ncard_two hconn hdeg2 hadj₀
    let T_S := subgraphOfInduceLe K ((deleteEdges_le _).trans hsub)
    have hbipT : IsBipartiteOn T_S X_S Y_S :=
      isBipartiteOn_iff.mpr
        ⟨huniv, hdisj, fun _ _ ⟨ha, hb, hab⟩ ↦ hbip (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) hab.1⟩
    refine ⟨T_S, rfl, (coe_subgraphOfInduceLe K _) ▸ hK_tree, hbipT, ?_, fun y hy hne ↦ ?_⟩
    · rw [show y₀ = y₀'.1 from rfl, ncard_neighborSet_subgraphOfInduceLe,
        neighborSet_deleteEdges_fst hadj₀,
        Set.ncard_sdiff (Set.singleton_subset_iff.mpr hadj₀) (Set.toFinite _),
        hdeg2 y₀', Set.ncard_singleton]
    · let y' : S := ⟨y, huniv ▸ .inr hy⟩
      have hy_ne_y₀ : y' ≠ y₀' := fun h ↦ hne (congrArg Subtype.val h)
      have hy_ne_x₀ : y' ≠ x₀ := fun h ↦ by
        have hyx : y = x₀.1 := congrArg Subtype.val h
        exact Set.disjoint_left.mp hdisj (hyx ▸ hx₀X) hy
      rw [show y = y'.1 from rfl, ncard_neighborSet_subgraphOfInduceLe,
        neighborSet_deleteEdges_of_ne hy_ne_y₀ hy_ne_x₀, hdeg2 y']

/-- **Atomic bipartite `{1, 2}`-component vertex-erasure surgery**: deleting all incident edges
and the vertex `y₀ ∈ Y_S` itself from a finite connected `1`- or `2`-regular bipartite component
`F_S ≤ G.induce S` yields a subtree `T_S` on `S \ {y₀}` with bipartition `(X_S, Y_S \ {y₀})` in
which every vertex of `Y_S \ {y₀}` has neighbor-set `ncard` equal to `2`. -/
theorem exists_subgraph_bipartiteComp_erase_vert {V : Type*} [Finite V] {G : SimpleGraph V}
    {S X_S Y_S : Set V} {F_S : SimpleGraph S}
    (hsub : F_S ≤ G.induce S) (hconn : F_S.Connected)
    (hdeg : (∀ x : S, (F_S.neighborSet x).ncard = 1) ∨ (∀ x : S, (F_S.neighborSet x).ncard = 2))
    (huniv : X_S ∪ Y_S = S) (hdisj : Disjoint X_S Y_S)
    (hbip : ∀ ⦃a b : S⦄, F_S.Adj a b → (a.1 ∈ X_S ∧ b.1 ∈ Y_S) ∨ (a.1 ∈ Y_S ∧ b.1 ∈ X_S))
    {y₀ : V} (hy₀ : y₀ ∈ Y_S) :
    ∃ T_S : G.Subgraph,
      T_S.verts = S \ {y₀} ∧
      T_S.coe.IsTree ∧
      IsBipartiteOn T_S X_S (Y_S \ {y₀}) ∧
      ∀ y ∈ Y_S \ {y₀}, (T_S.neighborSet y).ncard = 2 := by
  obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hy₀_deg, hY_deg⟩ :=
    exists_subgraph_bipartiteComp_minus_one hsub hconn hdeg huniv hdisj hbip hy₀
  obtain ⟨hTree', hbip', hnc⟩ := deleteVerts_singleton_of_leaf hTree₁ hbip₁ hy₀ hy₀_deg
  exact ⟨T₁.deleteVerts {y₀}, by simp [hverts₁], hTree', hbip',
    fun y hy ↦ (hnc y hy).trans (hY_deg y hy.1 hy.2)⟩

end ComponentClassificationAndSurgeries

/-! ### 2. Inductive Chains of Disjoint Bipartite `{1, 2}`-Components -/

section BipartiteComponentChains

/-- **Open-tip bipartite `{1, 2}`-component chain**: given `m + 1` pairwise-disjoint bipartite
`{1, 2}`-components `(S i, F i, X i, Y i)` (`i : Fin (m + 1)`) linked by ambient edges
`G.Adj (yStep h) (xStep h)` with `yStep h ∈ Y h.castSucc` and `xStep h ∈ X h.succ`, plus a
chosen terminal vertex `yLast ∈ Y (Fin.last m)`, there exists a subtree `T_chain : G.Subgraph` on
`⋃ i, S i` with bipartition `(⋃ i, X i, ⋃ i, Y i)` so `(T_chain.neighborSet yLast).ncard = 1`
and `2 ≤ (T_chain.neighborSet y).ncard` for every `y ∈ (⋃ i, Y i) \ {yLast}`. -/
theorem exists_subgraph_open_bipartite_chain {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {S X Y : Fin (m + 1) → Set V} {F : ∀ i, SimpleGraph (S i)}
    (hdisjS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hsub : ∀ i, F i ≤ G.induce (S i))
    (hconn : ∀ i, (F i).Connected)
    (hdeg : ∀ i, (∀ x : S i, ((F i).neighborSet x).ncard = 1) ∨
      (∀ x : S i, ((F i).neighborSet x).ncard = 2))
    (huniv : ∀ i, X i ∪ Y i = S i)
    (hdisjXY : ∀ i, Disjoint (X i) (Y i))
    (hbip : ∀ i ⦃a b : S i⦄, (F i).Adj a b →
      (a.1 ∈ X i ∧ b.1 ∈ Y i) ∨ (a.1 ∈ Y i ∧ b.1 ∈ X i))
    {yStep xStep : Fin m → V}
    (hyStep : ∀ h : Fin m, yStep h ∈ Y h.castSucc)
    (hxStep : ∀ h : Fin m, xStep h ∈ X h.succ)
    (hadjStep : ∀ h : Fin m, G.Adj (yStep h) (xStep h))
    {yLast : V} (hyLast : yLast ∈ Y (Fin.last m)) :
    ∃ T_chain : G.Subgraph,
      T_chain.verts = (⋃ i, S i) ∧
      T_chain.coe.IsTree ∧
      IsBipartiteOn T_chain (⋃ i, X i) (⋃ i, Y i) ∧
      (T_chain.neighborSet yLast).ncard = 1 ∧
      ∀ y ∈ (⋃ i, Y i) \ {yLast}, 2 ≤ (T_chain.neighborSet y).ncard := by
  induction m generalizing yLast with
  | zero =>
    obtain ⟨T₀, hverts, hTree, hbip₀, hy₀, hY₀⟩ :=
      exists_subgraph_bipartiteComp_minus_one (hsub 0) (hconn 0) (hdeg 0) (huniv 0)
        (hdisjXY 0) (hbip 0) hyLast
    have hS_eq : (⋃ i : Fin 1, S i) = S 0 := by ext v; simp
    have hX_eq : (⋃ i : Fin 1, X i) = X 0 := by ext v; simp
    have hY_eq : (⋃ i : Fin 1, Y i) = Y 0 := by ext v; simp
    refine ⟨T₀, hS_eq.symm ▸ hverts, hTree, hX_eq.symm ▸ hY_eq.symm ▸ hbip₀, hy₀, ?_⟩
    rw [hY_eq]
    exact fun y ⟨hy, hne⟩ ↦ (hY₀ y hy hne).symm.le
  | succ m ih =>
    let S' : Fin (m + 1) → Set V := fun i ↦ S i.castSucc
    let Y' : Fin (m + 1) → Set V := fun i ↦ Y i.castSucc
    have hdisjS' : Pairwise fun i j ↦ Disjoint (S' i) (S' j) := fun i j hij ↦
      hdisjS ((Fin.castSucc_injective (m + 1)).ne hij)
    obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hy_bridge, hY₁⟩ :=
      ih hdisjS' (fun i ↦ hsub i.castSucc) (fun i ↦ hconn i.castSucc) (fun i ↦ hdeg i.castSucc)
        (fun i ↦ huniv i.castSucc) (fun i ↦ hdisjXY i.castSucc) (fun i ↦ hbip i.castSucc)
        (yStep := fun h ↦ yStep h.castSucc) (xStep := fun h ↦ xStep h.castSucc)
        (fun h ↦ hyStep h.castSucc) (fun h ↦ hxStep h.castSucc) (fun h ↦ hadjStep h.castSucc)
        (hyStep (Fin.last m))
    let lastIdx : Fin (m + 2) := Fin.last (m + 1)
    obtain ⟨T₂, hverts₂, hTree₂, hbip₂, hyLast_deg, hY₂⟩ :=
      exists_subgraph_bipartiteComp_minus_one (hsub lastIdx) (hconn lastIdx) (hdeg lastIdx)
        (huniv lastIdx) (hdisjXY lastIdx) (hbip lastIdx) hyLast
    have hdisj_12 : Disjoint T₁.verts T₂.verts := by
      rw [hverts₁, hverts₂]
      exact Set.disjoint_iUnion_left.mpr fun i ↦ hdisjS (Fin.castSucc_ne_last i)
    let u_br := yStep (Fin.last m)
    let v_br := xStep (Fin.last m)
    have hu_Y' : u_br ∈ ⋃ i, Y' i := Set.mem_iUnion.mpr ⟨Fin.last m, hyStep (Fin.last m)⟩
    have hu_T₁ : u_br ∈ T₁.verts := hbip₁.right_subset_verts hu_Y'
    have hv_X₂ : v_br ∈ X lastIdx := hxStep (Fin.last m)
    have hv_T₂ : v_br ∈ T₂.verts := hbip₂.left_subset_verts hv_X₂
    have hadj_br : G.Adj u_br v_br := hadjStep (Fin.last m)
    let J := bridgeJoin T₁ T₂ hu_T₁ hv_T₂ hadj_br
    have hunion_eq : ∀ A : Fin (m + 2) → Set V,
        (⋃ i : Fin (m + 1), A i.castSucc) ∪ A lastIdx = ⋃ i : Fin (m + 2), A i := fun A ↦ by
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, lastIdx]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩) (fun hi ↦ ⟨Fin.last (m + 1), hi⟩),
        fun ⟨i, hi⟩ ↦ Fin.lastCases
          (motive := fun k ↦ z ∈ A k →
            (∃ j : Fin (m + 1), z ∈ A j.castSucc) ∨ z ∈ A (Fin.last (m + 1)))
          (fun hlast ↦ .inr hlast) (fun j hj ↦ .inl ⟨j, hj⟩) i hi⟩
    have hJ_verts : J.verts = ⋃ i, S i := by
      rw [bridgeJoin_verts, hverts₁, hverts₂]
      exact hunion_eq S
    have hJ_bip : IsBipartiteOn J (⋃ i, X i) (⋃ i, Y i) := by
      have hb := isBipartiteOn_bridgeJoin hdisj_12 hu_T₁ hv_T₂ hadj_br hbip₁ hbip₂
        (.inr ⟨hu_Y', hv_X₂⟩)
      rwa [hunion_eq X, hunion_eq Y] at hb
    refine ⟨J, hJ_verts, isTree_coe_bridgeJoin hdisj_12 hu_T₁ hv_T₂ hadj_br hTree₁ hTree₂,
      hJ_bip, ?_, ?_⟩
    · have hyLast_ne_v : yLast ≠ v_br := fun h ↦
        Set.disjoint_left.mp (hdisjXY lastIdx) (h ▸ hv_X₂) hyLast
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_12 hu_T₁ hv_T₂ hadj_br
        (hbip₂.right_subset_verts hyLast) hyLast_ne_v, hyLast_deg]
    · rintro y ⟨hy_all, hy_ne_last⟩
      rw [← hunion_eq Y] at hy_all
      rcases hy_all with hy₁ | hy₂
      · by_cases hyu : y = u_br
        · subst hyu
          rw [ncard_neighborSet_bridgeJoin_fst hdisj_12 hu_T₁ hv_T₂ hadj_br
            (Set.toFinite _), hy_bridge]
        · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_12 hu_T₁ hv_T₂ hadj_br
            (hbip₁.right_subset_verts hy₁) hyu]
          exact hY₁ y ⟨hy₁, hyu⟩
      · have hy_ne_v : y ≠ v_br := fun h ↦
          Set.disjoint_left.mp (hdisjXY lastIdx) (h ▸ hv_X₂) hy₂
        rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_12 hu_T₁ hv_T₂ hadj_br
          (hbip₂.right_subset_verts hy₂) hy_ne_v, hY₂ y hy₂ hy_ne_last]

/-- **Erased-tip bipartite `{1, 2}`-component chain**: under the same chain hypotheses as
`exists_subgraph_open_bipartite_chain`, erasing the terminal vertex `yLast ∈ Y (Fin.last m)` and
its incident edges produces a subtree `T_chain : G.Subgraph` on `(⋃ i, S i) \ {yLast}` with
bipartition `(⋃ i, X i, (⋃ i, Y i) \ {yLast})` in which **every** vertex
`y ∈ (⋃ i, Y i) \ {yLast}` satisfies `2 ≤ (T_chain.neighborSet y).ncard`. -/
theorem exists_subgraph_erased_bipartite_chain {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {S X Y : Fin (m + 1) → Set V} {F : ∀ i, SimpleGraph (S i)}
    (hdisjS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hsub : ∀ i, F i ≤ G.induce (S i))
    (hconn : ∀ i, (F i).Connected)
    (hdeg : ∀ i, (∀ x : S i, ((F i).neighborSet x).ncard = 1) ∨
      (∀ x : S i, ((F i).neighborSet x).ncard = 2))
    (huniv : ∀ i, X i ∪ Y i = S i)
    (hdisjXY : ∀ i, Disjoint (X i) (Y i))
    (hbip : ∀ i ⦃a b : S i⦄, (F i).Adj a b →
      (a.1 ∈ X i ∧ b.1 ∈ Y i) ∨ (a.1 ∈ Y i ∧ b.1 ∈ X i))
    {yStep xStep : Fin m → V}
    (hyStep : ∀ h : Fin m, yStep h ∈ Y h.castSucc)
    (hxStep : ∀ h : Fin m, xStep h ∈ X h.succ)
    (hadjStep : ∀ h : Fin m, G.Adj (yStep h) (xStep h))
    {yLast : V} (hyLast : yLast ∈ Y (Fin.last m)) :
    ∃ T_chain : G.Subgraph,
      T_chain.verts = (⋃ i, S i) \ {yLast} ∧
      T_chain.coe.IsTree ∧
      IsBipartiteOn T_chain (⋃ i, X i) ((⋃ i, Y i) \ {yLast}) ∧
      ∀ y ∈ (⋃ i, Y i) \ {yLast}, 2 ≤ (T_chain.neighborSet y).ncard := by
  obtain ⟨T_open, hverts, hTree, hbip_open, hyLast_deg, hY_deg⟩ :=
    exists_subgraph_open_bipartite_chain hdisjS hsub hconn hdeg huniv hdisjXY hbip
      hyStep hxStep hadjStep hyLast
  have hyLast_Y : yLast ∈ ⋃ i, Y i := Set.mem_iUnion.mpr ⟨Fin.last m, hyLast⟩
  obtain ⟨hTree', hbip', hnc⟩ := deleteVerts_singleton_of_leaf hTree hbip_open hyLast_Y hyLast_deg
  exact ⟨T_open.deleteVerts {yLast}, by simp [hverts], hTree', hbip',
    fun y hy ↦ (hnc y hy).symm ▸ hY_deg y hy⟩

end BipartiteComponentChains

end Papers.arxiv_2408_07056
