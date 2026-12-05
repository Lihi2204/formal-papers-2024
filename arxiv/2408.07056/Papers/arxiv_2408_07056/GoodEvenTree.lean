module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu,
   and Jun Yue, "A short note on spanning even trees", arXiv:2408.07056 (v1),
   https://arxiv.org/abs/2408.07056v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_07056.Defs
import Papers.arxiv_2408_07056.ComponentSurgery

/-!
# Existence of Good Even Trees in Odd-Regular Nonbipartite Connected Graphs

This module proves under standard Lean axioms that every finite odd-regular nonbipartite connected
simple graph contains a good even tree (`Papers.arxiv_2408_07056.IsGoodEvenTree`).

We establish the result in two stages:

1. **General `{1, 2}`-factor existence theorem**
   (`exists_isGoodEvenTree_of_isComponentRegularFactor_one_two_two_regular`): for any `r : ℕ`, if
   `G` is a finite `r`-regular nonbipartite connected simple graph admitting a component-regular
   `[1, 2]`-factor `F` with at least one `2`-regular connected component `C₁`, then `G` contains a
   good even tree. When `F` has a nonbipartite component, deleting one edge of that odd cycle
   produces a good even tree directly. When every component of `F` is bipartite, we maximize the
   set of components reachable by alternating `Y → X` bridges from `C₁` across all bipartitions
   consistent with `(X₁, Y₁)`; independent-set boundary expansion rules out an independent union
   `⋃ C ∈ GoodSet, Y C`, and an internal edge in `⋃ C ∈ GoodSet, Y C` closes a good even tree via
   erased-tip and open-tip component-chain surgeries.
2. **Odd-regular consequence** (`exists_isGoodEvenTree_of_isRegularOfDegree_odd`): combining the
   nonbipartite odd-regular degree bound `3 ≤ r` with the `{1, 2}`-factor corollary yields a good
   even tree in every finite odd-regular nonbipartite connected graph.

## Main declarations

- `exists_isGoodEvenTree_of_isComponentRegularFactor_one_two_two_regular`
- `exists_isGoodEvenTree_of_isRegularOfDegree_odd`

## Source correspondence

Corresponds to  (Theorem 2.1) in Section 2 of `arXiv:2408.07056v1`
(`main.tex`, lines 188–246).

## Formalization Notes

None in this module; in Case 2 of  (`main.tex` lines 228–245), the informal proof
writes `1 ≤ p ≤ q ≤ t` by symmetry, whereas the asymmetric reachability chains from `F_1` to `F_p`
and `F_q` are handled here symmetrically without assuming an index ordering (`C_q ∈ L₁`,
`C_p ∈ L₂`, or `C_q ∉ L₁ ∧ C_p ∉ L₂`).
-/

public section

open SimpleGraph
open scoped BigOperators

namespace Papers.arxiv_2408_07056

section GoodEvenTreeHelpers

variable {V : Type*}

private structure CompBip {W : Type*} (F : SimpleGraph W) (C : F.ConnectedComponent) where
  X : Set W
  Y : Set W
  union_eq : X ∪ Y = C.supp
  disjoint : Disjoint X Y
  bip : ∀ ⦃a b : C.supp⦄, (F.induce C.supp).Adj a b →
    (a.1 ∈ X ∧ b.1 ∈ Y) ∨ (a.1 ∈ Y ∧ b.1 ∈ X)
  ncard_eq : X.ncard = Y.ncard

private def GoodChain {G F : SimpleGraph V} (B : ∀ C : F.ConnectedComponent, CompBip F C)
    (C₁ C : F.ConnectedComponent) (m : ℕ) (f : Fin (m + 1) → F.ConnectedComponent) : Prop :=
  Function.Injective f ∧
    f 0 = C₁ ∧
    f (Fin.last m) = C ∧
    ∀ h : Fin m, ∃ y ∈ (B (f h.castSucc)).Y, ∃ x ∈ (B (f h.succ)).X, G.Adj y x

private def GoodReach {G F : SimpleGraph V} (B : ∀ C : F.ConnectedComponent, CompBip F C)
    (C₁ C : F.ConnectedComponent) : Prop :=
  ∃ (m : ℕ) (f : Fin (m + 1) → F.ConnectedComponent), GoodChain (G := G) B C₁ C m f

private lemma reachable_closed_connectedComponent_supp {F : SimpleGraph V}
    (C : F.ConnectedComponent) :
    ∀ ⦃u v : V⦄, u ∈ C.supp → F.Reachable u v → v ∈ C.supp :=
  fun _ _ hu huv ↦ hu ▸ ConnectedComponent.sound huv.symm

private lemma reachable_closed_iUnion_supp {ι : Type*} {F : SimpleGraph V}
    (f : ι → F.ConnectedComponent) :
    ∀ ⦃u v : V⦄, u ∈ (⋃ i, (f i).supp) → F.Reachable u v → v ∈ (⋃ i, (f i).supp) := by
  intro u v hu huv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion.mpr ⟨i, reachable_closed_connectedComponent_supp (f i) hi huv⟩

private lemma disjoint_connectedComponent_supp {F : SimpleGraph V}
    {C₁ C₂ : F.ConnectedComponent} (hne : C₁ ≠ C₂) :
    Disjoint C₁.supp C₂.supp :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

private lemma ncard_biUnion_eq_of_compBip [Finite V] {F : SimpleGraph V}
    (B : ∀ C : F.ConnectedComponent, CompBip F C) (S : Set F.ConnectedComponent) :
    (⋃ C ∈ S, (B C).X).ncard = (⋃ C ∈ S, (B C).Y).ncard := by
  have : Finite F.ConnectedComponent :=
    Finite.of_surjective F.connectedComponentMk Quot.exists_rep
  cases nonempty_fintype F.ConnectedComponent
  classical
  let Sf := S.toFinset
  have hX_eq : (⋃ C ∈ S, (B C).X) = ⋃ C ∈ Sf, (B C).X := by ext v; simp [Sf]
  have hY_eq : (⋃ C ∈ S, (B C).Y) = ⋃ C ∈ Sf, (B C).Y := by ext v; simp [Sf]
  rw [hX_eq, hY_eq]
  induction Sf using Finset.induction_on with
  | empty => simp
  | @insert C₀ T hnot ih =>
    simp only [Finset.set_biUnion_insert]
    have hdisjX : Disjoint (B C₀).X (⋃ C ∈ T, (B C).X) :=
      Set.disjoint_iUnion₂_right.mpr fun C hC ↦
        (disjoint_connectedComponent_supp (fun heq : C₀ = C ↦ hnot (heq ▸ hC))).mono
          ((B C₀).union_eq ▸ Set.subset_union_left) ((B C).union_eq ▸ Set.subset_union_left)
    have hdisjY : Disjoint (B C₀).Y (⋃ C ∈ T, (B C).Y) :=
      Set.disjoint_iUnion₂_right.mpr fun C hC ↦
        (disjoint_connectedComponent_supp (fun heq : C₀ = C ↦ hnot (heq ▸ hC))).mono
          ((B C₀).union_eq ▸ Set.subset_union_right) ((B C).union_eq ▸ Set.subset_union_right)
    rw [Set.ncard_union_eq hdisjX (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjY (Set.toFinite _) (Set.toFinite _),
      (B C₀).ncard_eq, ih]

private lemma comp_deg_dichotomy [Finite V] {G F : SimpleGraph V}
    (hF : G.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent) :
    (∀ x : C.supp, ((F.induce C.supp).neighborSet x).ncard = 1) ∨
      (∀ x : C.supp, ((F.induce C.supp).neighborSet x).ncard = 2) := by
  rcases connectedComponent_dichotomy hF C with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact .inl fun x ↦
      (ncard_neighborSet_induce_connectedComponent_supp C x.2).trans (h1 x.1 x.2)
  · exact .inr fun x ↦
      (ncard_neighborSet_induce_connectedComponent_supp C x.2).trans (h2 x.1 x.2)

private lemma comp_connected [Finite V] {G F : SimpleGraph V}
    (hF : G.IsComponentRegularFactor F 1 2) (C : F.ConnectedComponent) :
    (F.induce C.supp).Connected := by
  rcases connectedComponent_dichotomy hF C with ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩ <;> exact hc

private lemma exists_goodEvenTree_of_chain_chord [Finite V] {G F : SimpleGraph V}
    (hF : G.IsComponentRegularFactor F 1 2)
    (B : ∀ C : F.ConnectedComponent, CompBip F C)
    {C₁ C_p : F.ConnectedComponent} {m : ℕ} {f : Fin (m + 1) → F.ConnectedComponent}
    (hchain : GoodChain (G := G) B C₁ C_p m f)
    {y_p y_q : V} (hy_p : y_p ∈ (B C_p).Y)
    {i_q : Fin (m + 1)} (hy_q : y_q ∈ (B (f i_q)).Y) (hadj : G.Adj y_q y_p) :
    ∃ T : G.Subgraph, IsGoodEvenTree T := by
  rcases hchain with ⟨hinj, _, hf_last, hsteps⟩
  choose yStep hyStep xStep hxStep hadjStep using hsteps
  have hy_p_last : y_p ∈ (B (f (Fin.last m))).Y := hf_last.symm ▸ hy_p
  obtain ⟨T₀, hverts₀, hTree₀, hbip₀, hY₀_deg⟩ :=
    exists_subgraph_erased_bipartite_chain
      (S := fun i ↦ (f i).supp) (X := fun i ↦ (B (f i)).X) (Y := fun i ↦ (B (f i)).Y)
      (F := fun i ↦ F.induce (f i).supp)
      (fun i j hij ↦ disjoint_connectedComponent_supp (hinj.ne hij))
      (fun i _ _ hadj ↦ hF.le hadj)
      (fun i ↦ comp_connected hF (f i))
      (fun i ↦ comp_deg_dichotomy hF (f i))
      (fun i ↦ (B (f i)).union_eq)
      (fun i ↦ (B (f i)).disjoint)
      (fun i ↦ (B (f i)).bip)
      hyStep hxStep hadjStep hy_p_last
  have hy_q_in_Y : y_q ∈ (⋃ i, (B (f i)).Y) \ {y_p} :=
    ⟨Set.mem_iUnion.mpr ⟨i_q, hy_q⟩, hadj.ne⟩
  have hy_q_T₀ : y_q ∈ T₀.verts := hbip₀.right_subset_verts hy_q_in_Y
  have hy_p_not_T₀ : y_p ∉ T₀.verts := by rw [hverts₀]; simp
  let T := attachLeaf T₀ hy_q_T₀ hy_p_not_T₀ hadj
  have hy_q_deg2 : 2 ≤ (T₀.neighborSet y_q).ncard := hY₀_deg y_q hy_q_in_Y
  have heven : IsEvenTree T.coe :=
    isEvenTree_coe_attachLeaf hy_q_T₀ hy_p_not_T₀ hadj hTree₀ hbip₀ hy_q_in_Y
      (by omega) (fun y hy ↦ hY₀_deg y hy.1)
  have hy_p_union : y_p ∈ ⋃ i, (f i).supp :=
    Set.mem_iUnion.mpr ⟨Fin.last m, (B (f (Fin.last m))).union_eq ▸ .inr hy_p_last⟩
  have hT_verts : T.verts = ⋃ i, (f i).supp := by
    rw [attachLeaf_verts, hverts₀, Set.insert_sdiff_self_of_mem hy_p_union]
  refine ⟨T, isGoodEvenTree_of_reachable_closed heven hF ?_⟩
  rw [hT_verts]
  exact reachable_closed_iUnion_supp f

private lemma exists_goodEvenTree_of_branched_chains [Finite V] {G F : SimpleGraph V}
    (hF : G.IsComponentRegularFactor F 1 2)
    (B : ∀ C : F.ConnectedComponent, CompBip F C)
    {C₁ C_p C_q : F.ConnectedComponent}
    {m₁ m₂ : ℕ} {f₁ : Fin (m₁ + 1) → F.ConnectedComponent}
    {f₂ : Fin (m₂ + 1) → F.ConnectedComponent}
    (hchain₁ : GoodChain (G := G) B C₁ C_p m₁ f₁)
    (hchain₂ : GoodChain (G := G) B C₁ C_q m₂ f₂)
    (hq_not_1 : ∀ i, f₁ i ≠ C_q) (hp_not_2 : ∀ j, f₂ j ≠ C_p)
    {y_p y_q : V} (hy_p : y_p ∈ (B C_p).Y) (hy_q : y_q ∈ (B C_q).Y)
    (hadj_pq : G.Adj y_q y_p) :
    ∃ T : G.Subgraph, IsGoodEvenTree T := by
  classical
  rcases hchain₁ with ⟨hinj₁, hf₁_0, hf₁_last, hsteps₁⟩
  rcases hchain₂ with ⟨hinj₂, hf₂_0, hf₂_last, hsteps₂⟩
  choose yStep₁ hyStep₁ xStep₁ hxStep₁ hadjStep₁ using hsteps₁
  choose yStep₂ hyStep₂ xStep₂ hxStep₂ hadjStep₂ using hsteps₂
  let in1 : Finset (Fin (m₂ + 1)) := Finset.univ.filter fun j ↦ ∃ i, f₁ i = f₂ j
  have hin1_ne : in1.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, 0, hf₁_0.trans hf₂_0.symm⟩⟩
  obtain ⟨b, hb_mem, hb_max⟩ := in1.exists_max_image Fin.val hin1_ne
  obtain ⟨a, ha_eq⟩ := (Finset.mem_filter.mp hb_mem).2
  have hb_lt : b.val < m₂ := by
    have hb_le : b.val ≤ m₂ := Nat.le_of_lt_succ b.isLt
    refine lt_of_le_of_ne hb_le fun hval ↦ ?_
    have hb_last : b = Fin.last m₂ := Fin.ext hval
    exact hq_not_1 a (ha_eq.trans (hb_last ▸ hf₂_last))
  let k : ℕ := m₂ - (b.val + 1)
  have hk_eq : b.val + 1 + k = m₂ := by omega
  let idx₂ : Fin (k + 1) → Fin (m₂ + 1) := fun t ↦ ⟨b.val + 1 + t.val, by omega⟩
  have hidx₂_inj : Function.Injective idx₂ := fun t₁ t₂ h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [idx₂] at hv
    exact Fin.ext (by omega)
  let g : Fin (k + 1) → F.ConnectedComponent := fun t ↦ f₂ (idx₂ t)
  have hg_inj : Function.Injective g := hinj₂.comp hidx₂_inj
  have hg_not_in1 : ∀ t : Fin (k + 1), ∀ i : Fin (m₁ + 1), f₁ i ≠ g t := by
    intro t i heq
    have hmem : idx₂ t ∈ in1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, heq⟩
    have hle := hb_max (idx₂ t) hmem
    dsimp only [idx₂] at hle
    omega
  have hy_p_last : y_p ∈ (B (f₁ (Fin.last m₁))).Y := hf₁_last.symm ▸ hy_p
  obtain ⟨T₁, hverts₁, hTree₁, hbip₁, hY₁_deg⟩ :=
    exists_subgraph_erased_bipartite_chain
      (S := fun i ↦ (f₁ i).supp) (X := fun i ↦ (B (f₁ i)).X) (Y := fun i ↦ (B (f₁ i)).Y)
      (F := fun i ↦ F.induce (f₁ i).supp)
      (fun i j hij ↦ disjoint_connectedComponent_supp (hinj₁.ne hij))
      (fun i _ _ hadj ↦ hF.le hadj)
      (fun i ↦ comp_connected hF (f₁ i))
      (fun i ↦ comp_deg_dichotomy hF (f₁ i))
      (fun i ↦ (B (f₁ i)).union_eq)
      (fun i ↦ (B (f₁ i)).disjoint)
      (fun i ↦ (B (f₁ i)).bip)
      hyStep₁ hxStep₁ hadjStep₁ hy_p_last
  let stepIdx : Fin k → Fin m₂ := fun t ↦ ⟨b.val + 1 + t.val, by omega⟩
  have hstep_cast : ∀ t : Fin k, (stepIdx t).castSucc = idx₂ t.castSucc := fun _ ↦ rfl
  have hstep_succ : ∀ t : Fin k, (stepIdx t).succ = idx₂ t.succ := fun t ↦
    Fin.ext (by simp [stepIdx, idx₂, Nat.add_assoc])
  have hg_last : g (Fin.last k) = C_q := by
    have hlast_idx : idx₂ (Fin.last k) = Fin.last m₂ := Fin.ext (by simp [idx₂, hk_eq])
    exact (congrArg f₂ hlast_idx).trans hf₂_last
  have hy_q_last : y_q ∈ (B (g (Fin.last k))).Y := hg_last.symm ▸ hy_q
  obtain ⟨T₂, hverts₂, hTree₂, hbip₂, hy_q_deg1, hY₂_deg⟩ :=
    exists_subgraph_open_bipartite_chain
      (S := fun t ↦ (g t).supp) (X := fun t ↦ (B (g t)).X) (Y := fun t ↦ (B (g t)).Y)
      (F := fun t ↦ F.induce (g t).supp)
      (fun t₁ t₂ hne ↦ disjoint_connectedComponent_supp (hg_inj.ne hne))
      (fun t _ _ hadj ↦ hF.le hadj)
      (fun t ↦ comp_connected hF (g t))
      (fun t ↦ comp_deg_dichotomy hF (g t))
      (fun t ↦ (B (g t)).union_eq)
      (fun t ↦ (B (g t)).disjoint)
      (fun t ↦ (B (g t)).bip)
      (yStep := fun t ↦ yStep₂ (stepIdx t))
      (xStep := fun t ↦ xStep₂ (stepIdx t))
      (fun t ↦ by
        change yStep₂ (stepIdx t) ∈ (B (f₂ (idx₂ t.castSucc))).Y
        rw [← hstep_cast t]
        exact hyStep₂ (stepIdx t))
      (fun t ↦ by
        change xStep₂ (stepIdx t) ∈ (B (f₂ (idx₂ t.succ))).X
        rw [← hstep_succ t]
        exact hxStep₂ (stepIdx t))
      (fun t ↦ hadjStep₂ (stepIdx t))
      hy_q_last
  have hdisj_12_full : Disjoint (⋃ i, (f₁ i).supp) (⋃ t, (g t).supp) :=
    Set.disjoint_iUnion_left.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun t ↦
      disjoint_connectedComponent_supp (hg_not_in1 t i)
  have hdisj_T1_T2 : Disjoint T₁.verts T₂.verts := by
    rw [hverts₁, hverts₂]
    exact hdisj_12_full.mono_left Set.sdiff_subset
  let bStep : Fin m₂ := ⟨b.val, hb_lt⟩
  let y_br := yStep₂ bStep
  let x_br := xStep₂ bStep
  have hy_br_Ya : y_br ∈ (B (f₁ a)).Y := by
    have hb_cast : bStep.castSucc = b := Fin.ext rfl
    have hyb : y_br ∈ (B (f₂ b)).Y := hb_cast ▸ hyStep₂ bStep
    exact ha_eq.symm ▸ hyb
  have hy_br_ne_yp : y_br ≠ y_p := fun heq ↦ by
    have hCp : f₁ a = C_p :=
      (((B (f₁ a)).union_eq ▸ .inr hy_br_Ya : y_br ∈ (f₁ a).supp).symm).trans
        (heq ▸ ((B C_p).union_eq ▸ .inr hy_p : y_p ∈ C_p.supp))
    exact hp_not_2 b (ha_eq.symm.trans hCp)
  have hy_br_YT₁ : y_br ∈ (⋃ i, (B (f₁ i)).Y) \ {y_p} :=
    ⟨Set.mem_iUnion.mpr ⟨a, hy_br_Ya⟩, hy_br_ne_yp⟩
  have hy_br_T₁ : y_br ∈ T₁.verts := hbip₁.right_subset_verts hy_br_YT₁
  have hx_br_Xg0 : x_br ∈ (B (g 0)).X := by
    have hb_succ : bStep.succ = idx₂ 0 := Fin.ext (by simp [bStep, idx₂])
    change x_br ∈ (B (f₂ (idx₂ 0))).X
    rw [← hb_succ]
    exact hxStep₂ bStep
  have hx_br_XT₂ : x_br ∈ ⋃ t, (B (g t)).X := Set.mem_iUnion.mpr ⟨0, hx_br_Xg0⟩
  have hx_br_T₂ : x_br ∈ T₂.verts := hbip₂.left_subset_verts hx_br_XT₂
  have hadj_br : G.Adj y_br x_br := hadjStep₂ bStep
  let J := bridgeJoin T₁ T₂ hy_br_T₁ hx_br_T₂ hadj_br
  have hJ_tree : J.coe.IsTree :=
    isTree_coe_bridgeJoin hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br hTree₁ hTree₂
  have hJ_bip : IsBipartiteOn J ((⋃ i, (B (f₁ i)).X) ∪ (⋃ t, (B (g t)).X))
      (((⋃ i, (B (f₁ i)).Y) \ {y_p}) ∪ (⋃ t, (B (g t)).Y)) :=
    isBipartiteOn_bridgeJoin hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br hbip₁ hbip₂
      (.inr ⟨hy_br_YT₁, hx_br_XT₂⟩)
  have hy_q_YT₂ : y_q ∈ ⋃ t, (B (g t)).Y := Set.mem_iUnion.mpr ⟨Fin.last k, hy_q_last⟩
  have hy_q_YJ : y_q ∈ ((⋃ i, (B (f₁ i)).Y) \ {y_p}) ∪ (⋃ t, (B (g t)).Y) := .inr hy_q_YT₂
  have hy_q_J : y_q ∈ J.verts := hJ_bip.right_subset_verts hy_q_YJ
  have hy_p_in_1 : y_p ∈ ⋃ i, (f₁ i).supp :=
    Set.mem_iUnion.mpr ⟨Fin.last m₁, (B (f₁ (Fin.last m₁))).union_eq ▸ .inr hy_p_last⟩
  have hy_p_not_2 : y_p ∉ ⋃ t, (g t).supp :=
    Set.disjoint_left.mp hdisj_12_full hy_p_in_1
  have hy_p_not_J : y_p ∉ J.verts := by
    rw [bridgeJoin_verts, hverts₁, hverts₂]
    rintro (h1 | h2)
    exacts [h1.2 rfl, hy_p_not_2 h2]
  have hy_q_ne_xbr : y_q ≠ x_br := fun heq ↦
    Set.disjoint_left.mp hbip₂.disjoint (heq ▸ hx_br_XT₂) hy_q_YT₂
  have hy_q_J_deg : (J.neighborSet y_q).ncard = 1 := by
    rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br
      (hbip₂.right_subset_verts hy_q_YT₂) hy_q_ne_xbr, hy_q_deg1]
  have hYJ_other_deg : ∀ y ∈ (((⋃ i, (B (f₁ i)).Y) \ {y_p}) ∪ (⋃ t, (B (g t)).Y)) \ {y_q},
      2 ≤ (J.neighborSet y).ncard := by
    rintro y ⟨hy_union, hy_ne_yq⟩
    rcases hy_union with hy₁ | hy₂
    · by_cases hy_br : y = y_br
      · subst hy_br
        rw [ncard_neighborSet_bridgeJoin_fst hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br
          (Set.toFinite _)]
        have h2 := hY₁_deg y_br hy₁
        omega
      · rw [ncard_neighborSet_bridgeJoin_of_mem_left hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br
          (hbip₁.right_subset_verts hy₁) hy_br]
        exact hY₁_deg y hy₁
    · have hy_ne_xbr : y ≠ x_br := fun heq ↦
        Set.disjoint_left.mp hbip₂.disjoint (heq ▸ hx_br_XT₂) hy₂
      rw [ncard_neighborSet_bridgeJoin_of_mem_right hdisj_T1_T2 hy_br_T₁ hx_br_T₂ hadj_br
        (hbip₂.right_subset_verts hy₂) hy_ne_xbr]
      exact hY₂_deg y ⟨hy₂, hy_ne_yq⟩
  let T := attachLeaf J hy_q_J hy_p_not_J hadj_pq
  have heven : IsEvenTree T.coe :=
    isEvenTree_coe_attachLeaf hy_q_J hy_p_not_J hadj_pq hJ_tree hJ_bip hy_q_YJ
      (by omega) hYJ_other_deg
  have hT_verts : T.verts = (⋃ i, (f₁ i).supp) ∪ (⋃ t, (g t).supp) := by
    rw [attachLeaf_verts, bridgeJoin_verts, hverts₁, hverts₂]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun hzp ↦ .inl (hzp.symm ▸ hy_p_in_1))
      (fun h' ↦ h'.elim (fun h1 ↦ .inl h1.1) .inr),
      fun h ↦ by
        by_cases hzp : z = y_p
        · exact .inl hzp
        · exact .inr (h.elim (fun h1 ↦ .inl ⟨h1, hzp⟩) .inr)⟩
  refine ⟨T, isGoodEvenTree_of_reachable_closed heven hF ?_⟩
  rw [hT_verts]
  intro u v hu huv
  rcases hu with hu₁ | hu₂
  · exact .inl (reachable_closed_iUnion_supp f₁ hu₁ huv)
  · exact .inr (reachable_closed_iUnion_supp g hu₂ huv)

end GoodEvenTreeHelpers

/-! ### Main Good-Even-Tree Existence Theorems -/

/-- **General `{1, 2}`-factor existence of good even trees**: if `G` is a finite `r`-regular
nonbipartite connected simple graph admitting a component-regular `[1, 2]`-factor `F` with a
`2`-regular connected component `C₁`, then `G` contains a good even tree. -/
theorem exists_isGoodEvenTree_of_isComponentRegularFactor_one_two_two_regular
    {V : Type*} [Finite V] {G F : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hnbip : ¬ G.IsBipartite) (hconn : G.Connected)
    (hF : G.IsComponentRegularFactor F 1 2)
    (hC₁ : ∃ C₁ : F.ConnectedComponent, ∀ v ∈ C₁.supp, (F.neighborSet v).ncard = 2) :
    ∃ T : G.Subgraph, IsGoodEvenTree T := by
  classical
  -- Step 1: If `F` has any nonbipartite connected component `C`, it is an odd cycle and yields
  -- a good even tree immediately via `exists_subgraph_oddCycle_leaf_side`.
  by_cases hex_odd : ∃ C : F.ConnectedComponent, ¬ (F.induce C.supp).IsBipartite
  · obtain ⟨C, hC_nbip⟩ := hex_odd
    rcases connectedComponent_dichotomy hF C with ⟨_, _, _, hC_bip, _⟩ | ⟨hC_deg2, _, hC_conn, _⟩
    · exact (hC_nbip hC_bip).elim
    · obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
      have hind2 : ∀ x : C.supp, ((F.induce C.supp).neighborSet x).ncard = 2 := fun x ↦
        (ncard_neighborSet_induce_connectedComponent_supp C x.2).trans (hC_deg2 x.1 x.2)
      obtain ⟨T_S, X_S, Y_S, hverts, hTree, hbip, _, hY⟩ :=
        exists_subgraph_oddCycle_leaf_side
          (fun _ _ hadj ↦ hF.le hadj) hC_conn hind2 hC_nbip ⟨v₀, hv₀⟩
      have heven : IsEvenTree T_S.coe :=
        isEvenTree_coe_of_isBipartiteOn hTree hbip fun y hy ↦ (hY y hy).symm.le
      refine ⟨T_S, isGoodEvenTree_of_reachable_closed heven hF ?_⟩
      rw [hverts]
      exact reachable_closed_connectedComponent_supp C
  · -- Step 2: Every connected component of `F` is bipartite.
    push Not at hex_odd
    obtain ⟨C₁, _⟩ := hC₁
    have hcomp_bip : ∀ C : F.ConnectedComponent, Nonempty (CompBip F C) := fun C ↦ by
      obtain ⟨w₀, hw₀⟩ := C.nonempty_supp
      obtain ⟨X_C, Y_C, huniv, hdisj, hbip, hcard, _⟩ :=
        exists_pointed_bipartition_of_isBipartite hF C (hex_odd C) hw₀
      exact ⟨⟨X_C, Y_C, huniv, hdisj, hbip, hcard⟩⟩
    let B₀ : ∀ C : F.ConnectedComponent, CompBip F C := fun C ↦ (hcomp_bip C).some
    have : Finite F.ConnectedComponent :=
      Finite.of_surjective F.connectedComponentMk Quot.exists_rep
    cases nonempty_fintype F.ConnectedComponent
    let mkB : (F.ConnectedComponent → Bool) → ∀ C : F.ConnectedComponent, CompBip F C :=
      fun s C ↦
        if C = C₁ ∨ s C = false then B₀ C
        else
          { X := (B₀ C).Y
            Y := (B₀ C).X
            union_eq := Set.union_comm _ _ ▸ (B₀ C).union_eq
            disjoint := (B₀ C).disjoint.symm
            bip := fun _ _ hadj ↦ ((B₀ C).bip hadj).symm
            ncard_eq := (B₀ C).ncard_eq.symm }
    let score : (F.ConnectedComponent → Bool) → ℕ :=
      fun s ↦ {C : F.ConnectedComponent | GoodReach (G := G) (mkB s) C₁ C}.ncard
    obtain ⟨sMax, _, hsMax⟩ :=
      Finset.univ.exists_max_image score ⟨fun _ ↦ false, Finset.mem_univ _⟩
    let B := mkB sMax
    let GoodSet : Set F.ConnectedComponent := {C | GoodReach (G := G) B C₁ C}
    have hC₁_good : C₁ ∈ GoodSet :=
      ⟨0, fun _ ↦ C₁, fun i j _ ↦ Fin.ext (by omega), rfl, rfl, fun h ↦ Fin.elim0 h⟩
    let X_good : Set V := ⋃ C ∈ GoodSet, (B C).X
    let Y_good : Set V := ⋃ C ∈ GoodSet, (B C).Y
    have hY₁_ne : (B C₁).Y.Nonempty := by
      have hC₁_ne : ((B C₁).X ∪ (B C₁).Y).Nonempty := (B C₁).union_eq.symm ▸ C₁.nonempty_supp
      have hpos : 0 < (B C₁).X.ncard + (B C₁).Y.ncard := by
        rw [← Set.ncard_union_eq (B C₁).disjoint (Set.toFinite _) (Set.toFinite _)]
        exact (Set.ncard_pos (Set.toFinite _)).mpr hC₁_ne
      have hce := (B C₁).ncard_eq
      exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hY_good_ne : Y_good.Nonempty := by
      obtain ⟨y₁, hy₁⟩ := hY₁_ne
      exact ⟨y₁, Set.mem_biUnion hC₁_good hy₁⟩
    by_cases hY_indep : G.IsIndepSet Y_good
    · -- Case 1: `Y_good` is independent; boundary expansion enlarges `GoodSet`, contradiction.
      exfalso
      have hdisj_XY : Disjoint X_good Y_good := by
        refine Set.disjoint_left.mpr fun v hvX hvY ↦ ?_
        obtain ⟨Ca, _, hvCa⟩ := Set.mem_iUnion₂.mp hvX
        obtain ⟨Cb, _, hvCb⟩ := Set.mem_iUnion₂.mp hvY
        have hCa : v ∈ Ca.supp := (B Ca).union_eq ▸ .inl hvCa
        have hCb : v ∈ Cb.supp := (B Cb).union_eq ▸ .inr hvCb
        have hEq : Ca = Cb := hCa.symm.trans hCb
        subst hEq
        exact Set.disjoint_left.mp (B Ca).disjoint hvCa hvCb
      have hcard_XY : X_good.ncard ≤ Y_good.ncard :=
        (ncard_biUnion_eq_of_compBip B GoodSet).le
      obtain ⟨y, hyY, v, hv_not, hadj_yv⟩ :=
        exists_adj_compl_union_of_isIndepSet hreg hnbip hconn hY_good_ne hY_indep
          hdisj_XY hcard_XY
      obtain ⟨C_p, hCp_good, hy_Cp⟩ := Set.mem_iUnion₂.mp hyY
      let C_j := F.connectedComponentMk v
      have hv_Cj : v ∈ C_j.supp := rfl
      have hCj_not_good : C_j ∉ GoodSet := fun hCj_good ↦ by
        rcases ((B C_j).union_eq ▸ hv_Cj : v ∈ (B C_j).X ∪ (B C_j).Y) with hvX | hvY
        · exact hv_not (.inl (Set.mem_biUnion hCj_good hvX))
        · exact hv_not (.inr (Set.mem_biUnion hCj_good hvY))
      have hCj_ne_C₁ : C_j ≠ C₁ := fun heq ↦ hCj_not_good (heq ▸ hC₁_good)
      have hex_bool : ∃ b_j : Bool,
          v ∈ (mkB (Function.update sMax C_j b_j) C_j).X := by
        rcases ((B₀ C_j).union_eq ▸ hv_Cj : v ∈ (B₀ C_j).X ∪ (B₀ C_j).Y) with hvX₀ | hvY₀
        · refine ⟨false, ?_⟩
          simp [mkB, hCj_ne_C₁, hvX₀]
        · refine ⟨true, ?_⟩
          simp [mkB, hCj_ne_C₁, hvY₀]
      obtain ⟨b_j, hb_j⟩ := hex_bool
      let s' := Function.update sMax C_j b_j
      have hmk_eq : ∀ C ≠ C_j, mkB s' C = B C := fun C hne ↦ by
        simp [B, mkB, s', Function.update_of_ne hne]
      have hf_prefix_ne : ∀ {m : ℕ} {f : Fin (m + 1) → F.ConnectedComponent},
          GoodChain (G := G) B C₁ (f (Fin.last m)) m f → ∀ i, f i ≠ C_j := by
        intro m f ⟨hinj, hf0, _, hsteps⟩ i heq
        have hi_good : f i ∈ GoodSet :=
          ⟨i.val, fun t ↦ f ⟨t.val, by omega⟩,
            fun t₁ t₂ h ↦ Fin.ext (by simpa using congrArg Fin.val (hinj h)),
            (congrArg f (Fin.ext rfl)).trans hf0,
            congrArg f (Fin.ext rfl),
            fun t ↦ hsteps ⟨t.val, by omega⟩⟩
        exact hCj_not_good (heq ▸ hi_good)
      have hsub_good : GoodSet ⊆ {C | GoodReach (G := G) (mkB s') C₁ C} := by
        intro C ⟨m, f, hinj, hf0, hflast, hsteps⟩
        have hf_ne := hf_prefix_ne ⟨hinj, hf0, rfl, hsteps⟩
        refine ⟨m, f, hinj, hf0, hflast, fun h ↦ ?_⟩
        rw [hmk_eq _ (hf_ne h.castSucc), hmk_eq _ (hf_ne h.succ)]
        exact hsteps h
      have hCj_reach' : C_j ∈ {C | GoodReach (G := G) (mkB s') C₁ C_j} := by
        have hCp_ne_Cj : C_p ≠ C_j := fun heq ↦ hCj_not_good (heq ▸ hCp_good)
        obtain ⟨m, f, hinj, hf0, hflast, hsteps⟩ := hCp_good
        have hf_ne := hf_prefix_ne ⟨hinj, hf0, rfl, hsteps⟩
        let f' : Fin (m + 2) → F.ConnectedComponent := fun i ↦
          if hi : i.val < m + 1 then f ⟨i.val, hi⟩ else C_j
        have hf'_lt : ∀ i : Fin (m + 1), f' i.castSucc = f i := fun i ↦ by
          have hi : (i.castSucc).val < m + 1 := by simp [i.isLt]
          simp only [f', hi, ↓reduceDIte]
          rfl
        have hf'_last : f' (Fin.last (m + 1)) = C_j := by
          simp [f']
        have hf'_inj : Function.Injective f' := by
          intro i₁ i₂ h
          by_cases h1 : i₁.val < m + 1 <;> by_cases h2 : i₂.val < m + 1
          · simp only [f', h1, h2, ↓reduceDIte] at h
            exact Fin.ext (by simpa using congrArg Fin.val (hinj h))
          · simp only [f', h1, h2, ↓reduceDIte] at h
            exact (hf_ne ⟨i₁.val, h1⟩ h).elim
          · simp only [f', h1, h2, ↓reduceDIte] at h
            exact (hf_ne ⟨i₂.val, h2⟩ h.symm).elim
          · exact Fin.ext (by omega)
        have hf'0 : f' 0 = C₁ := by
          simpa [f'] using hf0
        refine ⟨m + 1, f', hf'_inj, hf'0, hf'_last, fun h ↦ ?_⟩
        by_cases hh : h.val < m
        · let j : Fin m := ⟨h.val, hh⟩
          have hc1 : f' h.castSucc = f j.castSucc := hf'_lt h
          have hc2 : f' h.succ = f j.succ := by
            have hlt : (h.succ).val < m + 1 := by simp [hh]
            simp only [f', j, hlt, ↓reduceDIte]
            rfl
          rw [hc1, hc2, hmk_eq _ (hf_ne j.castSucc), hmk_eq _ (hf_ne j.succ)]
          exact hsteps j
        · have hh_eq : h = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          subst hh_eq
          have hc1 : f' (Fin.last m).castSucc = C_p :=
            (hf'_lt (Fin.last m)).trans hflast
          have hc2 : f' (Fin.last m).succ = C_j := by
            rw [Fin.succ_last]
            exact hf'_last
          rw [hc1, hc2, hmk_eq C_p hCp_ne_Cj]
          exact ⟨y, hy_Cp, v, hb_j, hadj_yv⟩
      have hssub : GoodSet ⊂ {C | GoodReach (G := G) (mkB s') C₁ C} :=
        ⟨hsub_good, fun hrev ↦ hCj_not_good (hrev hCj_reach')⟩
      have hlt_score : score sMax < score s' := Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hle_score : score s' ≤ score sMax := hsMax s' (Finset.mem_univ _)
      omega
    · -- Case 2: `Y_good` has an internal edge `G.Adj y_p y_q`.
      rw [IsIndepSet, Set.Pairwise] at hY_indep
      push Not at hY_indep
      obtain ⟨y_p, hy_p_good, y_q, hy_q_good, _, hadj_pq⟩ := hY_indep
      obtain ⟨C_p, hCp_good, hy_p⟩ := Set.mem_iUnion₂.mp hy_p_good
      obtain ⟨C_q, hCq_good, hy_q⟩ := Set.mem_iUnion₂.mp hy_q_good
      obtain ⟨m₁, f₁, hchain₁⟩ := hCp_good
      obtain ⟨m₂, f₂, hchain₂⟩ := hCq_good
      by_cases hq_in_1 : ∃ i, f₁ i = C_q
      · obtain ⟨i_q, rfl⟩ := hq_in_1
        exact exists_goodEvenTree_of_chain_chord hF B hchain₁ hy_p hy_q hadj_pq.symm
      · by_cases hp_in_2 : ∃ j, f₂ j = C_p
        · obtain ⟨j_p, rfl⟩ := hp_in_2
          exact exists_goodEvenTree_of_chain_chord hF B hchain₂ hy_q hy_p hadj_pq
        · push Not at hq_in_1 hp_in_2
          exact exists_goodEvenTree_of_branched_chains hF B hchain₁ hchain₂
            hq_in_1 hp_in_2 hy_p hy_q hadj_pq.symm

/-- **Existence of good even trees in odd-regular nonbipartite connected graphs**: every finite
`r`-regular nonbipartite connected simple graph with `r` odd contains a good even tree. -/
theorem exists_isGoodEvenTree_of_isRegularOfDegree_odd
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (hodd : Odd r)
    (hnbip : ¬ G.IsBipartite) (hconn : G.Connected) :
    ∃ T : G.Subgraph, IsGoodEvenTree T := by
  have hr3 : 3 ≤ r := three_le_of_odd_of_isRegularOfDegree_of_not_isBipartite hreg hodd hnbip
  obtain ⟨F, hF, hC₁⟩ :=
    exists_isComponentRegularFactor_one_two_and_two_regular_component hconn hreg hodd hr3
  exact exists_isGoodEvenTree_of_isComponentRegularFactor_one_two_two_regular
    hreg hnbip hconn hF hC₁

end Papers.arxiv_2408_07056
