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

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam

import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Named Forbidden Trees and Caterpillar Characterizations

This module formalizes the caterpillar path-deletion characterization and the primary named tree
families and concrete forbidden trees appearing in Yoshimi Egawa and Michitaka Furuya, *Forbidden
subgraphs generating a finite set of graphs with minimum degree three and large girth*
(`arXiv:2404.10996`), together with their pendant-attachment constructors, tree certificates, exact
diameters, non-caterpillar witnesses, and graph isomorphisms under standard Lean axioms.

## Main declarations

- **Caterpillar bridge**:
  `Papers.arxiv_2404_10996.isCaterpillar_iff_exists_isPath_induce_compl_eq_bot`.
- **Pendant-attachment constructor**:
  `Papers.arxiv_2404_10996.addPendants`,
  `Papers.arxiv_2404_10996.isTree_addPendants`.
- **Tree family $T_n$ and $T_9$**:
  `Papers.arxiv_2404_10996.treeTn`,
  `Papers.arxiv_2404_10996.treeT9`,
  `Papers.arxiv_2404_10996.isTree_treeTn`,
  `Papers.arxiv_2404_10996.diam_treeTn`,
  `Papers.arxiv_2404_10996.diam_treeTn_four`,
  `Papers.arxiv_2404_10996.not_isCaterpillar_treeTn`,
  `Papers.arxiv_2404_10996.isTree_treeT9`,
  `Papers.arxiv_2404_10996.diam_treeT9`,
  `Papers.arxiv_2404_10996.not_isCaterpillar_treeT9`.
- **Tree family $S_n(p_4, \ldots, p_{n-1})$**:
  `Papers.arxiv_2404_10996.TreeSnPendant`,
  `Papers.arxiv_2404_10996.TreeSnVert`,
  `Papers.arxiv_2404_10996.treeSn`,
  `Papers.arxiv_2404_10996.isTree_treeSn`,
  `Papers.arxiv_2404_10996.treeSnFalseIsoTreeTn`,
  `Papers.arxiv_2404_10996.treeS7_101`,
  `Papers.arxiv_2404_10996.treeS8_0001`,
  `Papers.arxiv_2404_10996.treeS8_1110`,
  `Papers.arxiv_2404_10996.treeS8_1100`,
  `Papers.arxiv_2404_10996.treeS8_0110`,
  `Papers.arxiv_2404_10996.treeS8_1000`.
- **Concrete forbidden trees $T_8^{(1)}$ and $T_8^{(2)}$**:
  `Papers.arxiv_2404_10996.treeT81`,
  `Papers.arxiv_2404_10996.treeT82`,
  `Papers.arxiv_2404_10996.treeS8_0110Equiv`,
  `Papers.arxiv_2404_10996.treeS8_0110IsoTreeT81`,
  `Papers.arxiv_2404_10996.treeS8_1000Equiv`,
  `Papers.arxiv_2404_10996.treeS8_1000IsoTreeT82`,
  `Papers.arxiv_2404_10996.isTree_treeT81`,
  `Papers.arxiv_2404_10996.isTree_treeT82`,
  `Papers.arxiv_2404_10996.diam_treeT81`,
  `Papers.arxiv_2404_10996.diam_treeT82`,
  `Papers.arxiv_2404_10996.not_isCaterpillar_treeT81`,
  `Papers.arxiv_2404_10996.not_isCaterpillar_treeT82`.

## Source correspondence

- Section 1: caterpillar characterization, $T_n$, $T_8^{(1)}$, $T_8^{(2)}$, $T_9$.
- Section 2: $S_n(p_4, \ldots, p_{n-1})$, $S_7(1,0,1)$, $S_8(0,0,0,1)$,
  $S_8(1,1,1,0)$, $S_8(1,1,0,0)$, $S_8(0,1,1,0) \simeq T_8^{(1)}$,
  $S_8(1,0,0,0) \simeq T_8^{(2)}$.

## Formalization Notes

None. Note the minor typographical slip `T_n(0,\ldots,0) = T_n` for `S_n(0,\ldots,0) = T_n` in
Section 2 prose (line 666 of `main.tex`), formalized here as `treeSnFalseIsoTreeTn`.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. Caterpillar Path-Deletion Characterization -/

section CaterpillarBridge

variable {V : Type*} [Finite V] {T : SimpleGraph V}

/-- For any finite tree `T`, `T` is a caterpillar if and only if there exists a path `P` in `T`
whose complement `{x | x ∉ P.support}` induces an edgeless subgraph `⊥`. -/
theorem isCaterpillar_iff_exists_isPath_induce_compl_eq_bot (hT : T.IsTree) :
    T.IsCaterpillar ↔
      ∃ (u v : V) (P : T.Walk u v), P.IsPath ∧ T.induce {x : V | x ∉ P.support} = ⊥ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hcat ↦ ?_, fun ⟨u, v, P, hP, hbot⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨e⟩⟩ :=
      (isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet T).mp hcat
    rcases Nat.eq_zero_or_pos T.leafSetᶜ.ncard with h0 | hpos
    · obtain ⟨u⟩ := hT.connected.nonempty
      refine ⟨u, u, .nil, .nil, ?_⟩
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      intro hxy
      have hc : T.leafSetᶜ = ∅ := (Set.ncard_eq_zero (s := T.leafSetᶜ)).mp h0
      have hxl : T.IsLeaf x := by
        by_contra hnx; exact Set.eq_empty_iff_forall_notMem.mp hc x hnx
      have hyl : T.IsLeaf y := by
        by_contra hny; exact Set.eq_empty_iff_forall_notMem.mp hc y hny
      have hcard : Nat.card V ≤ 2 := by
        by_contra hgt; push Not at hgt
        exact hT.connected.not_adj_of_isLeaf_of_isLeaf hgt hxl hyl hxy
      have hxne : x ≠ u := by simpa using hx
      have hyne : y ≠ u := by simpa using hy
      have hxyne : x ≠ y := T.ne_of_adj hxy
      have h3 : 3 ≤ ({u, x, y} : Set V).ncard := by
        rw [Set.ncard_insert_of_notMem (by simp [hxne.symm, hyne.symm]), Set.ncard_pair hxyne]
      have hle : ({u, x, y} : Set V).ncard ≤ Nat.card V := by
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ ({u, x, y} : Set V))
      omega
    · have hadj_step : ∀ (k : ℕ) (hk : k + 1 < T.leafSetᶜ.ncard),
          T.Adj (e.symm ⟨k, by omega⟩).1 (e.symm ⟨k + 1, hk⟩).1 := fun k hk ↦ by
        have hp : (pathGraph T.leafSetᶜ.ncard).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
          pathGraph_adj.mpr (Or.inl rfl)
        exact e.symm.map_adj_iff.mpr hp
      have hwalk : ∀ (m : ℕ) (hm : m < T.leafSetᶜ.ncard),
          ∃ (W : T.Walk (e.symm ⟨0, hpos⟩).1 (e.symm ⟨m, hm⟩).1),
            W.IsPath ∧ ∀ (j : ℕ) (hj : j < T.leafSetᶜ.ncard),
              (e.symm ⟨j, hj⟩).1 ∈ W.support ↔ j ≤ m := by
        intro m
        induction m with
        | zero =>
          intro hm
          refine ⟨.nil, .nil, fun j hj ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have heq := e.symm.injective (Subtype.ext h)
            exact Nat.le_zero.mpr (congrArg Fin.val heq)
          · have hj0 : j = 0 := Nat.le_zero.mp h
            subst hj0; rfl
        | succ m ih =>
          intro hm
          obtain ⟨W, hW, hsupp⟩ := ih (Nat.lt_of_succ_lt hm)
          have hnotmem : (e.symm ⟨m + 1, hm⟩).1 ∉ W.support := by
            rw [hsupp (m + 1) hm]; omega
          refine ⟨W.concat (hadj_step m hm), hW.concat hnotmem (hadj_step m hm), fun j hj ↦ ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton, hsupp j hj]
          refine ⟨fun h ↦ h.elim (fun hle ↦ by omega) fun heq ↦ ?_, fun hle ↦ ?_⟩
          · have hinj : j = m + 1 := congrArg Fin.val (e.symm.injective (Subtype.ext heq))
            omega
          · rcases Nat.of_le_succ hle with hle' | rfl
            · exact Or.inl hle'
            · exact Or.inr rfl
      obtain ⟨P, hP, hPsupp⟩ := hwalk (T.leafSetᶜ.ncard - 1) (by omega)
      refine ⟨_, _, P, hP, ?_⟩
      have hnonleaf_mem : ∀ z : V, ¬ T.IsLeaf z → z ∈ P.support := fun z hnz ↦ by
        let z' : (T.leafSetᶜ : Set V) := ⟨z, hnz⟩
        have hz : (e.symm (e z')).1 = z := congrArg Subtype.val (e.symm_apply_apply z')
        rw [← hz, hPsupp (e z').1 (e z').2]
        omega
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
      intro hxy
      have hxl : T.IsLeaf x := by by_contra hnx; exact hx (hnonleaf_mem x hnx)
      have hyl : T.IsLeaf y := by by_contra hny; exact hy (hnonleaf_mem y hny)
      have h3 : 3 ≤ Nat.card V := by
        obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T.leafSetᶜ.ncard ≠ 0)
        have hzx : z ≠ x := fun h ↦ hz (h ▸ hxl)
        have hzy : z ≠ y := fun h ↦ hz (h ▸ hyl)
        have hxyne : x ≠ y := T.ne_of_adj hxy
        have hcard3 : ({z, x, y} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hzx, hzy]), Set.ncard_pair hxyne]
        have hle : ({z, x, y} : Set V).ncard ≤ Nat.card V := by
          simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ ({z, x, y} : Set V))
        omega
      exact hT.connected.not_adj_of_isLeaf_of_isLeaf h3 hxl hyl hxy
  · refine ⟨hT, hT.isAcyclic, fun w u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    by_contra hne; push Not at hne; obtain ⟨h12, h13, h23⟩ := hne
    have mem_app : ∀ {x y z : V} (p₁ : T.Walk x y) (p₂ : T.Walk y z) {t : V},
        (ht : t ∈ p₁.support ∨ t ∈ p₂.support) → t ∈ (p₁.append p₂).support := by
      intro x y z p₁ p₂ t ht
      rw [Walk.support_append, List.mem_append]
      rcases ht with ht1 | ht2
      · exact Or.inl ht1
      · cases p₂ with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at ht2
          subst ht2
          exact Or.inl p₁.end_mem_support
        | @cons _ a _ _ q =>
          simp only [Walk.support_cons, List.tail_cons] at ht2 ⊢
          rcases List.mem_cons.mp ht2 with rfl | htq
          · exact Or.inl p₁.end_mem_support
          · exact Or.inr htq
    have hmem_of_nontrivial : ∀ {z : V}, (T.neighborSet z).Nontrivial → z ∈ P.support := by
      intro z hz
      by_contra hnot
      obtain ⟨a, ha0, b, hb0, hab⟩ := hz
      have ha : T.Adj z a := ha0
      have hb : T.Adj z b := hb0
      have haP : a ∈ P.support := by
        by_contra ha'
        have hadj : (T.induce {x : V | x ∉ P.support}).Adj ⟨z, hnot⟩ ⟨a, ha'⟩ := ha
        rw [hbot] at hadj; exact hadj
      have hbP : b ∈ P.support := by
        by_contra hb'
        have hadj : (T.induce {x : V | x ∉ P.support}).Adj ⟨z, hnot⟩ ⟨b, hb'⟩ := hb
        rw [hbot] at hadj; exact hadj
      obtain ⟨Pab, hPab, hsub⟩ : ∃ Pab : T.Walk a b, Pab.IsPath ∧
          ∀ x ∈ Pab.support, x ∈ P.support := by
        obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hP.mem_support_iff_exists_append.mp haP
        have hb12 : b ∈ p₁.support ∨ b ∈ p₂.support := by
          have hb' : b ∈ (p₁.append p₂).support := happ ▸ hbP
          rw [Walk.support_append] at hb'
          exact List.mem_append.mp hb' |> Or.imp id List.mem_of_mem_tail
        rcases hb12 with hb1 | hb2
        · obtain ⟨q₁, q₂, _, hq₂, hqapp⟩ := hp₁.mem_support_iff_exists_append.mp hb1
          refine ⟨q₂.reverse, hq₂.reverse, fun x hx ↦ ?_⟩
          rw [Walk.support_reverse, List.mem_reverse] at hx
          have hx1 : x ∈ p₁.support := hqapp ▸ mem_app q₁ q₂ (Or.inr hx)
          exact happ ▸ mem_app p₁ p₂ (Or.inl hx1)
        · obtain ⟨q₁, q₂, hq₁, _, hqapp⟩ := hp₂.mem_support_iff_exists_append.mp hb2
          refine ⟨q₁, hq₁, fun x hx ↦ ?_⟩
          have hx2 : x ∈ p₂.support := hqapp ▸ mem_app q₁ q₂ (Or.inl hx)
          exact happ ▸ mem_app p₁ p₂ (Or.inr hx2)
      have hza_ne : z ≠ a := T.ne_of_adj ha
      have hz_not_Pab : z ∉ Pab.support := fun hz' ↦ hnot (hsub z hz')
      let Q : T.Walk a b := .cons ha.symm (.cons hb .nil)
      have hQ : Q.IsPath := by
        refine (Walk.cons_isPath_iff ha.symm (.cons hb .nil)).mpr ⟨Walk.IsPath.of_adj hb, ?_⟩
        intro haQ
        rw [Walk.support_cons, Walk.support_nil] at haQ
        rcases List.mem_cons.mp haQ with rfl | haQ'
        · exact hza_ne rfl
        · exact hab (List.mem_singleton.mp haQ')
      have heq : Pab = Q := Subtype.ext_iff.mp (hT.isAcyclic.subsingleton_path a b |>.elim
        ⟨Pab, hPab⟩ ⟨Q, hQ⟩)
      exact hz_not_Pab (heq ▸ by simp [Q])
    have hw_nt : (T.neighborSet w).Nontrivial := ⟨u₁, h1, u₂, h2, h12⟩
    have hwP : w ∈ P.support := hmem_of_nontrivial hw_nt
    have hu1P : u₁ ∈ P.support := hmem_of_nontrivial hn1
    have hu2P : u₂ ∈ P.support := hmem_of_nontrivial hn2
    have hu3P : u₃ ∈ P.support := hmem_of_nontrivial hn3
    have mem_edges_of_adj_support : ∀ {z : V}, T.Adj w z → z ∈ P.support →
        s(w, z) ∈ P.edges := by
      intro z hwz hzP
      obtain ⟨p₁, p₂, hp₁, hp₂, happ⟩ := hP.mem_support_iff_exists_append.mp hwP
      have hz12 : z ∈ p₁.support ∨ z ∈ p₂.support := by
        have hz' : z ∈ (p₁.append p₂).support := happ ▸ hzP
        rw [Walk.support_append] at hz'
        exact List.mem_append.mp hz' |> Or.imp id List.mem_of_mem_tail
      rcases hz12 with hz1 | hz2
      · obtain ⟨q₁, q₂, _, hq₂, hqapp⟩ := hp₁.mem_support_iff_exists_append.mp hz1
        have heq : q₂ = .cons hwz.symm .nil := Subtype.ext_iff.mp
          (hT.isAcyclic.subsingleton_path z w |>.elim ⟨q₂, hq₂⟩ ⟨_, Walk.IsPath.of_adj hwz.symm⟩)
        have hedge : s(z, w) ∈ p₁.edges := by
          rw [hqapp, Walk.edges_append, heq]; simp
        rw [Sym2.eq_swap, happ, Walk.edges_append]
        exact List.mem_append_left _ hedge
      · obtain ⟨q₁, q₂, hq₁, _, hqapp⟩ := hp₂.mem_support_iff_exists_append.mp hz2
        have heq : q₁ = .cons hwz .nil := Subtype.ext_iff.mp
          (hT.isAcyclic.subsingleton_path w z |>.elim ⟨q₁, hq₁⟩ ⟨_, Walk.IsPath.of_adj hwz⟩)
        have hedge : s(w, z) ∈ p₂.edges := by
          rw [hqapp, Walk.edges_append, heq]; simp
        rw [happ, Walk.edges_append]
        exact List.mem_append_right _ hedge
    let f := hP.pathGraphIsoToSubgraph.symm
    let w' : P.toSubgraph.verts := ⟨w, P.mem_verts_toSubgraph.mpr hwP⟩
    let p₁ : P.toSubgraph.verts := ⟨u₁, P.mem_verts_toSubgraph.mpr hu1P⟩
    let p₂ : P.toSubgraph.verts := ⟨u₂, P.mem_verts_toSubgraph.mpr hu2P⟩
    let p₃ : P.toSubgraph.verts := ⟨u₃, P.mem_verts_toSubgraph.mpr hu3P⟩
    have ha1 : P.toSubgraph.coe.Adj w' p₁ :=
      Walk.adj_toSubgraph_iff_mem_edges.mpr (mem_edges_of_adj_support h1 hu1P)
    have ha2 : P.toSubgraph.coe.Adj w' p₂ :=
      Walk.adj_toSubgraph_iff_mem_edges.mpr (mem_edges_of_adj_support h2 hu2P)
    have ha3 : P.toSubgraph.coe.Adj w' p₃ :=
      Walk.adj_toSubgraph_iff_mem_edges.mpr (mem_edges_of_adj_support h3 hu3P)
    have hp1 := (f.adj_iff_of_pathGraph w' p₁).mp ha1
    have hp2 := (f.adj_iff_of_pathGraph w' p₂).mp ha2
    have hp3 := (f.adj_iff_of_pathGraph w' p₃).mp ha3
    have ne_f : ∀ {a b : P.toSubgraph.verts}, a.1 ≠ b.1 → (f a : ℕ) ≠ (f b : ℕ) :=
      fun hab heq ↦ hab (congrArg Subtype.val (f.injective (Fin.ext heq)))
    have := ne_f (a := p₁) (b := p₂) h12
    have := ne_f (a := p₁) (b := p₃) h13
    have := ne_f (a := p₂) (b := p₃) h23
    omega

end CaterpillarBridge

/-! ### 2. The Tree Family $T_n$ and $T_9$ -/

section TreeTn

/-- Graph on `V ⊕ ι` obtained from `G` by attaching one pendant vertex `Sum.inr i` adjacent solely
to `Sum.inl (r i)` for each `i : ι`. -/
def addPendants {V ι : Type*} (G : SimpleGraph V) (r : ι → V) :
    SimpleGraph (V ⊕ ι) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr i | .inr i, .inl a => a = r i
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl a => G.loopless.irrefl a
    | .inr _ => id

lemma addPendants_def {V ι : Type*} (G : SimpleGraph V) (r : ι → V) :
    (addPendants G r).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => G.Adj a b
      | .inl a, .inr i | .inr i, .inl a => a = r i
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma addPendants_adj_inl_inl {V ι : Type*} {G : SimpleGraph V} {r : ι → V}
    {a b : V} : (addPendants G r).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma addPendants_adj_inl_inr {V ι : Type*} {G : SimpleGraph V} {r : ι → V}
    {a : V} {i : ι} : (addPendants G r).Adj (.inl a) (.inr i) ↔ a = r i := Iff.rfl

@[simp, grind =] lemma addPendants_adj_inr_inl {V ι : Type*} {G : SimpleGraph V} {r : ι → V}
    {i : ι} {a : V} : (addPendants G r).Adj (.inr i) (.inl a) ↔ a = r i := Iff.rfl

@[simp, grind =] lemma addPendants_adj_inr_inr {V ι : Type*} {G : SimpleGraph V} {r : ι → V}
    {i j : ι} : (addPendants G r).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

/-- Attaching pendant vertices via `addPendants` preserves `SimpleGraph.IsTree`. -/
theorem isTree_addPendants {V ι : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r : ι → V) :
    (addPendants G r).IsTree := by
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hinl : ∀ a b : V, G.Reachable a b → (addPendants G r).Reachable (.inl a) (.inl b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact .refl _
    | @cons u v w huv _ ih =>
      have huv' : (addPendants G r).Adj (.inl u) (.inl v) := huv
      exact huv'.reachable.trans ih
  have hv₀ : ∀ x : V ⊕ ι, (addPendants G r).Reachable (.inl v₀) x := fun x ↦ by
    rcases x with a | i
    · exact hinl v₀ a (hG.connected v₀ a)
    · have ha : (addPendants G r).Adj (.inl (r i)) (.inr i) := rfl
      exact (hinl v₀ (r i) (hG.connected v₀ (r i))).trans ha.reachable
  have : Nonempty (V ⊕ ι) := ⟨.inl v₀⟩
  refine ⟨⟨fun x y ↦ (hv₀ x).symm.trans (hv₀ y)⟩, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  rcases x with a | i <;> rcases y with b | j
  · have hbr : G.IsBridge s(a, b) := isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hxy
    rw [isBridge_iff] at hbr ⊢
    rintro ⟨p⟩
    let proj : V ⊕ ι → V := fun z ↦ match z with | .inl u => u | .inr k => r k
    suffices ∀ {u w : V ⊕ ι} (q : ((addPendants G r).deleteEdges {s(.inl a, .inl b)}).Walk u w),
        (G.deleteEdges {s(a, b)}).Reachable (proj u) (proj w) from hbr (this p)
    intro u w q
    induction q with
    | nil => exact .refl _
    | @cons u t w hut _ ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hut
      obtain ⟨hut_adj, hne_edge⟩ := hut
      rcases u with u' | k <;> rcases t with t' | l
      · have hne' : s(u', t') ≠ s(a, b) := fun h ↦ hne_edge <| by
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        have hadj' : (G.deleteEdges {s(a, b)}).Adj u' t' := by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hut_adj, hne'⟩
        exact hadj'.reachable.trans ih
      · have heq : u' = r l := hut_adj
        dsimp [proj] at ih ⊢; rw [heq]; exact ih
      · have heq : t' = r k := hut_adj
        dsimp [proj] at ih ⊢; rw [← heq]; exact ih
      · exact False.elim hut_adj
  · have heq : a = r j := hxy
    subst heq
    rw [isBridge_iff]
    refine not_reachable_of_neighborSet_right_eq_empty (by simp) ?_
    ext z
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hzj
    rcases z with c | k
    · have hc : c = r j := hzj
      subst hc
      exact Sym2.eq_swap
    · exact False.elim hzj
  · rw [Sym2.eq_swap]
    have heq : b = r i := hxy
    subst heq
    rw [isBridge_iff]
    refine not_reachable_of_neighborSet_right_eq_empty (by simp) ?_
    ext z
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hzi
    rcases z with c | k
    · have hc : c = r i := hzi
      subst hc
      exact Sym2.eq_swap
    · exact False.elim hzi
  · exact False.elim hxy

/-- The tree family $T_n$ on `Fin n ⊕ Fin 2`, obtained from a spine path $u_1 \cdots u_n$
(`Sum.inl 0` through `Sum.inl (n - 1)`) by adding a length-2 branch $u_3 - v_3 - v'_3$
(`Sum.inl 2` — `Sum.inr 0` — `Sum.inr 1` when $n \ge 3$). -/
def treeTn (n : ℕ) : SimpleGraph (Fin n ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (pathGraph n).Adj i j
    | .inl i, .inr a | .inr a, .inl i => 3 ≤ n ∧ i.1 = 2 ∧ a = 0
    | .inr a, .inr b => a ≠ b
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => Ne.symm
  loopless.irrefl
    | .inl i => (pathGraph n).loopless.irrefl i
    | .inr _ => fun h ↦ h rfl

lemma treeTn_def (n : ℕ) :
    (treeTn n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph n).Adj i j
      | .inl i, .inr a | .inr a, .inl i => 3 ≤ n ∧ i.1 = 2 ∧ a = 0
      | .inr a, .inr b => a ≠ b := rfl

@[simp, grind =] lemma treeTn_adj_inl_inl {n : ℕ} {i j : Fin n} :
    (treeTn n).Adj (.inl i) (.inl j) ↔ (pathGraph n).Adj i j := Iff.rfl

@[simp, grind =] lemma treeTn_adj_inl_inr {n : ℕ} {i : Fin n} {a : Fin 2} :
    (treeTn n).Adj (.inl i) (.inr a) ↔ 3 ≤ n ∧ i.1 = 2 ∧ a = 0 := Iff.rfl

@[simp, grind =] lemma treeTn_adj_inr_inl {n : ℕ} {a : Fin 2} {i : Fin n} :
    (treeTn n).Adj (.inr a) (.inl i) ↔ 3 ≤ n ∧ i.1 = 2 ∧ a = 0 := Iff.rfl

@[simp, grind =] lemma treeTn_adj_inr_inr {n : ℕ} {a b : Fin 2} :
    (treeTn n).Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

/-- Adjacency in `treeTn n` is decidable. -/
instance instDecidableRelTreeTnAdj (n : ℕ) : DecidableRel (treeTn n).Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph n).Adj i j)
  | .inl i, .inr a => inferInstanceAs <| Decidable (3 ≤ n ∧ i.1 = 2 ∧ a = 0)
  | .inr a, .inl i => inferInstanceAs <| Decidable (3 ≤ n ∧ i.1 = 2 ∧ a = 0)
  | .inr a, .inr b => inferInstanceAs <| Decidable (a ≠ b)

/-- Concrete 11-vertex tree $T_9 = \mathrm{treeTn}\ 9$ (spine $u_1 \cdots u_9$ with length-2
branch at $u_3$). -/
abbrev treeT9 : SimpleGraph (Fin 9 ⊕ Fin 2) := treeTn 9

/-- For every $n \ge 3$, `treeTn n` is a tree (in particular for $n \ge 4$). -/
theorem isTree_treeTn {n : ℕ} (hn : 3 ≤ n) : (treeTn n).IsTree := by
  have hG₁ : (addPendants (pathGraph n) (fun _ : Unit ↦ ⟨2, by omega⟩)).IsTree :=
    isTree_addPendants (isTree_pathGraph.mpr (by omega)) _
  have hG₂ : (addPendants (addPendants (pathGraph n) (fun _ : Unit ↦ ⟨2, by omega⟩))
      (fun _ : Unit ↦ .inr ())).IsTree := isTree_addPendants hG₁ _
  let e : addPendants (addPendants (pathGraph n) (fun _ : Unit ↦ ⟨2, by omega⟩))
      (fun _ : Unit ↦ .inr ()) ≃g treeTn n :=
    { toFun
        | .inl (.inl i) => .inl i
        | .inl (.inr ()) => .inr 0
        | .inr () => .inr 1
      invFun
        | .inl i => .inl (.inl i)
        | .inr a => if a = 0 then .inl (.inr ()) else .inr ()
      left_inv := fun x ↦ by rcases x with (i | ⟨⟩) | ⟨⟩ <;> rfl
      right_inv := fun y ↦ by
        rcases y with i | a
        · rfl
        · fin_cases a <;> rfl
      map_rel_iff' := by
        intro x y
        dsimp only [Equiv.coe_fn_mk]
        rcases x with (i | ⟨⟩) | ⟨⟩ <;> rcases y with (j | ⟨⟩) | ⟨⟩
        · rfl
        · simp [addPendants, hn, Fin.ext_iff]
        · simp [addPendants]
        · simp [addPendants, hn, Fin.ext_iff]
        · simp [addPendants]
        · simp [addPendants]
        · simp [addPendants]
        · simp [addPendants]
        · simp [addPendants] }
  exact e.isTree_iff.mp hG₂

/-- The 11-vertex graph `treeT9` is a tree. -/
theorem isTree_treeT9 : treeT9.IsTree := isTree_treeTn (by decide)

private lemma edist_pathGraph_local {n : ℕ} (u v : Fin n) :
    (pathGraph n).edist u v = (Int.natAbs ((u.1 : ℤ) - (v.1 : ℤ)) : ℕ) := by
  have hwalk : ∀ (d : ℕ) (a b : Fin n), a.1 + d = b.1 →
      ∃ w : (pathGraph n).Walk a b, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have h : a = b := Fin.ext (by omega)
      subst h
      exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro a b hab
      let a' : Fin n := ⟨a.1 + 1, by omega⟩
      obtain ⟨w, hw⟩ := ih a' b (by simp [a']; omega)
      have hadj : (pathGraph n).Adj a a' := pathGraph_adj.mpr (Or.inl rfl)
      exact ⟨.cons hadj w, by simp [hw]⟩
  refine le_antisymm ?_ ?_
  · rcases le_or_gt u.1 v.1 with huv | huv
    · obtain ⟨w, hw⟩ := hwalk (v.1 - u.1) u v (by omega)
      exact (edist_le w).trans_eq (by rw [hw]; congr 1; omega)
    · obtain ⟨w, hw⟩ := hwalk (u.1 - v.1) v u (by omega)
      exact (edist_le w.reverse).trans_eq (by rw [Walk.length_reverse, hw]; congr 1; omega)
  · rw [edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    suffices ∀ {a b : Fin n} (p : (pathGraph n).Walk a b),
        Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) ≤ p.length from Nat.cast_le.mpr (this w)
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      rw [pathGraph_adj] at hxy
      rw [Walk.length_cons]
      omega

private lemma natAbs_coord_le_walk_length {α : Type*} {G : SimpleGraph α} (coord : α → ℕ)
    (hstep : ∀ {u v : α}, G.Adj u v → Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1)
    {x y : α} (p : G.Walk x y) :
    Int.natAbs ((coord x : ℤ) - (coord y : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | cons huv _ ih => rw [Walk.length_cons]; have := hstep huv; omega

/-- Exact diameter of `treeTn n` for $n \ge 5$: $\mathrm{diam}(T_n) = n - 1$. -/
theorem diam_treeTn {n : ℕ} (hn : 5 ≤ n) : (treeTn n).diam = n - 1 := by
  have hinl_edist : ∀ i j : Fin n,
      (treeTn n).edist (.inl i) (.inl j) ≤ (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) := by
    intro i j
    let hom : pathGraph n →g treeTn n := ⟨Sum.inl, fun h ↦ h⟩
    exact (hom.edist_le i j).trans_eq (edist_pathGraph_local i j)
  have h2_0 : (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr 0) = 1 :=
    edist_eq_one_iff_adj.mpr ⟨by omega, rfl, rfl⟩
  have h0_1 : (treeTn n).edist (.inr 0) (.inr 1) = 1 :=
    edist_eq_one_iff_adj.mpr (treeTn_adj_inr_inr.mpr (by decide))
  have h2_1 : (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr 1) ≤ 2 := by
    calc (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr 1)
        ≤ (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr 0) + (treeTn n).edist (.inr 0) (.inr 1) :=
          SimpleGraph.edist_triangle
      _ = 2 := by rw [h2_0, h0_1]; rfl
  have hinl_inr : ∀ (i : Fin n) (a : Fin 2), (treeTn n).edist (.inl i) (.inr a) ≤ n - 1 := by
    intro i a
    have htri : (treeTn n).edist (.inl i) (.inr a) ≤
        (treeTn n).edist (.inl i) (.inl ⟨2, by omega⟩) +
          (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr a) := SimpleGraph.edist_triangle
    have hbranch : (treeTn n).edist (.inl ⟨2, by omega⟩) (.inr a) ≤ 2 := by
      fin_cases a
      · exact h2_0.le.trans (by decide)
      · exact h2_1
    have hsp := hinl_edist i ⟨2, by omega⟩
    have hsum : Int.natAbs ((i.1 : ℤ) - 2) + 2 ≤ n - 1 := by omega
    exact htri.trans ((add_le_add hsp hbranch).trans (by exact_mod_cast hsum))
  have hediam : (treeTn n).ediam = ((n - 1 : ℕ) : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun x y ↦ ?_
      rcases x with i | a <;> rcases y with j | b
      · refine (hinl_edist i j).trans ?_
        rw [Nat.cast_le]; omega
      · exact hinl_inr i b
      · rw [edist_comm]; exact hinl_inr j a
      · fin_cases a <;> fin_cases b
        · simp
        · exact h0_1.le.trans (by exact_mod_cast (show 1 ≤ n - 1 by omega))
        · rw [edist_comm]; exact h0_1.le.trans (by exact_mod_cast (show 1 ≤ n - 1 by omega))
        · simp
    · let coord : Fin n ⊕ Fin 2 → ℕ := fun z ↦ match z with | .inl i => i.1 | .inr _ => 2
      have hstep : ∀ {u v : Fin n ⊕ Fin 2}, (treeTn n).Adj u v →
          Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1 := by
        rintro (i | a) (j | b) huv
        · simp only [treeTn_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord]; omega
        · simp only [treeTn_adj_inl_inr] at huv; dsimp [coord]; omega
        · simp only [treeTn_adj_inr_inl] at huv; dsimp [coord]; omega
        · dsimp [coord]; omega
      have hge : ((n - 1 : ℕ) : ℕ∞) ≤
          (treeTn n).edist (.inl ⟨0, by omega⟩) (.inl ⟨n - 1, by omega⟩) := by
        rw [edist_eq_sInf]
        refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr ?_
        have hp' := natAbs_coord_le_walk_length coord hstep p
        dsimp [coord] at hp'; omega
      exact hge.trans edist_le_ediam
  rw [diam, hediam, ENat.toNat_natCast]

/-- On $n = 4$, `treeTn 4` has diameter $4$ (the path $u_1 - u_2 - u_3 - v_3 - v'_3$ has length
$4$). -/
theorem diam_treeTn_four : (treeTn 4).diam = 4 := by
  have hediam : (treeTn 4).ediam = 4 := by
    refine le_antisymm ?_ ?_
    · have h_u3 : ∀ z : Fin 4 ⊕ Fin 2, (treeTn 4).edist (.inl 2) z ≤ 2 := by
        rintro (i | a)
        · fin_cases i
          · exact (edist_le (.cons (by decide : (treeTn 4).Adj (.inl 2) (.inl 1))
              (.cons (by decide) .nil))).trans (by decide)
          · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
          · simp
          · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
        · fin_cases a
          · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
          · exact (edist_le (.cons (by decide : (treeTn 4).Adj (.inl 2) (.inr 0))
              (.cons (by decide) .nil))).trans (by decide)
      refine ediam_le_of_edist_le fun x y ↦ ?_
      calc (treeTn 4).edist x y
          ≤ (treeTn 4).edist x (.inl 2) + (treeTn 4).edist (.inl 2) y :=
            SimpleGraph.edist_triangle
        _ = (treeTn 4).edist (.inl 2) x + (treeTn 4).edist (.inl 2) y := by
            rw [edist_comm]
        _ ≤ 2 + 2 := add_le_add (h_u3 x) (h_u3 y)
        _ = 4 := rfl
    · let coord4 : Fin 4 ⊕ Fin 2 → ℕ := fun z ↦
        match z with | .inl i => i.1 | .inr a => 3 + a.1
      have hstep : ∀ {u v : Fin 4 ⊕ Fin 2}, (treeTn 4).Adj u v →
          Int.natAbs ((coord4 u : ℤ) - (coord4 v : ℤ)) ≤ 1 := by
        rintro (i | a) (j | b) huv
        · simp only [treeTn_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord4]; omega
        · rcases treeTn_adj_inl_inr.mp huv with ⟨_, hi, hb⟩
          have hb' : b.1 = 0 := congrArg Fin.val hb; dsimp [coord4]; omega
        · rcases treeTn_adj_inr_inl.mp huv with ⟨_, hj, ha⟩
          have ha' : a.1 = 0 := congrArg Fin.val ha; dsimp [coord4]; omega
        · dsimp [coord4]; omega
      have hge : (4 : ℕ∞) ≤ (treeTn 4).edist (.inl 0) (.inr 1) := by
        rw [edist_eq_sInf]
        refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr ?_
        simpa [coord4] using natAbs_coord_le_walk_length coord4 hstep p
      exact hge.trans edist_le_ediam
  rw [diam, hediam]; rfl

/-- Exact diameter of `treeT9`: $\mathrm{diam}(T_9) = 8$. -/
theorem diam_treeT9 : treeT9.diam = 8 := diam_treeTn (by decide)

/-- For every $n \ge 5$, `treeTn n` is not a caterpillar (vertex $u_3$ has three non-leaf neighbors
$u_2$, $u_4$, and $v_3$). -/
theorem not_isCaterpillar_treeTn {n : ℕ} (hn : 5 ≤ n) : ¬ (treeTn n).IsCaterpillar := by
  intro hcat
  let u₂ : Fin n ⊕ Fin 2 := .inl ⟨1, by omega⟩
  let u₃ : Fin n ⊕ Fin 2 := .inl ⟨2, by omega⟩
  let u₄ : Fin n ⊕ Fin 2 := .inl ⟨3, by omega⟩
  let v₃ : Fin n ⊕ Fin 2 := .inr 0
  have h1 : (treeTn n).Adj u₃ u₂ := pathGraph_adj.mpr (Or.inr rfl)
  have h2 : (treeTn n).Adj u₃ u₄ := pathGraph_adj.mpr (Or.inl rfl)
  have h3 : (treeTn n).Adj u₃ v₃ := ⟨by omega, rfl, rfl⟩
  have hn1 : ((treeTn n).neighborSet u₂).Nontrivial :=
    ⟨.inl ⟨0, by omega⟩, pathGraph_adj.mpr (Or.inr rfl), u₃, h1.symm, by simp [u₃]⟩
  have hn2 : ((treeTn n).neighborSet u₄).Nontrivial :=
    ⟨u₃, h2.symm, .inl ⟨4, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), by simp [u₃]⟩
  have hadj_01 : (treeTn n).Adj v₃ (.inr 1) :=
    (treeTn_adj_inr_inr (n := n) (a := 0) (b := 1)).mpr (by decide)
  have hn3 : ((treeTn n).neighborSet v₃).Nontrivial :=
    ⟨u₃, h3.symm, .inr 1, hadj_01, by simp [u₃]⟩
  have hdisj := hcat.isCaterpillarForest.2 u₃ u₂ u₄ v₃ h1 h2 h3 hn1 hn2 hn3
  rcases hdisj with h | h | h
  · have : (1 : ℕ) = 3 := congrArg Fin.val (Sum.inl.inj h)
    omega
  · simp [u₂, v₃] at h
  · simp [u₄, v₃] at h

/-- The 11-vertex tree `treeT9` is not a caterpillar. -/
theorem not_isCaterpillar_treeT9 : ¬ treeT9.IsCaterpillar :=
  not_isCaterpillar_treeTn (by decide)

end TreeTn

/-! ### 3. The Tree Family $S_n(p_4, \ldots, p_{n-1})$ -/

section TreeSn

/-- Index type of attached pendant vertices $w_{k+1}$ (`3 ≤ k < n - 1` with `p k = true`) in
`treeSn n p`. -/
abbrev TreeSnPendant (n : ℕ) (p : Fin n → Bool) : Type :=
  {k : Fin n // 3 ≤ k.1 ∧ k.1 + 1 < n ∧ p k = true}

/-- Vertex type of `treeSn n p`: the vertex set `Fin n ⊕ Fin 2` of `treeTn n` together with one
pendant vertex `Sum.inr w` for each `w : TreeSnPendant n p`. -/
abbrev TreeSnVert (n : ℕ) (p : Fin n → Bool) : Type :=
  (Fin n ⊕ Fin 2) ⊕ TreeSnPendant n p

/-- The tree family $S_n(p_4, \ldots, p_{n-1})$ obtained from `treeTn n` by attaching, for each
`k : Fin n` with `3 ≤ k.1`, `k.1 + 1 < n`, and `p k = true`, a pendant vertex $w_{k+1}$ adjacent
to $u_{k+1}$ (`Sum.inl (Sum.inl k)`). -/
def treeSn (n : ℕ) (p : Fin n → Bool) : SimpleGraph (TreeSnVert n p) where
  Adj
    | .inl x, .inl y => (treeTn n).Adj x y
    | .inl x, .inr w | .inr w, .inl x => x = .inl w.1
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl x => (treeTn n).loopless.irrefl x
    | .inr _ => id

lemma treeSn_def (n : ℕ) (p : Fin n → Bool) :
    (treeSn n p).Adj = fun u v ↦ match u, v with
      | .inl x, .inl y => (treeTn n).Adj x y
      | .inl x, .inr w | .inr w, .inl x => x = .inl w.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma treeSn_adj_inl_inl {n : ℕ} {p : Fin n → Bool} {x y : Fin n ⊕ Fin 2} :
    (treeSn n p).Adj (.inl x) (.inl y) ↔ (treeTn n).Adj x y := Iff.rfl

@[simp, grind =] lemma treeSn_adj_inl_inr {n : ℕ} {p : Fin n → Bool} {x : Fin n ⊕ Fin 2}
    {w : TreeSnPendant n p} : (treeSn n p).Adj (.inl x) (.inr w) ↔ x = .inl w.1 := Iff.rfl

@[simp, grind =] lemma treeSn_adj_inr_inl {n : ℕ} {p : Fin n → Bool} {w : TreeSnPendant n p}
    {x : Fin n ⊕ Fin 2} : (treeSn n p).Adj (.inr w) (.inl x) ↔ x = .inl w.1 := Iff.rfl

@[simp, grind =] lemma treeSn_adj_inr_inr {n : ℕ} {p : Fin n → Bool}
    {w₁ w₂ : TreeSnPendant n p} : (treeSn n p).Adj (.inr w₁) (.inr w₂) ↔ False := Iff.rfl

/-- Adjacency in `treeSn n p` is decidable. -/
instance instDecidableRelTreeSnAdj (n : ℕ) (p : Fin n → Bool) :
    DecidableRel (treeSn n p).Adj
  | .inl x, .inl y => inferInstanceAs <| Decidable ((treeTn n).Adj x y)
  | .inl x, .inr w => inferInstanceAs <| Decidable (x = .inl w.1)
  | .inr w, .inl x => inferInstanceAs <| Decidable (x = .inl w.1)
  | .inr _, .inr _ => isFalse id

/-- For every $n \ge 3$ (in particular $n \ge 5$) and indicator `p : Fin n → Bool`, `treeSn n p`
is a tree. -/
theorem isTree_treeSn {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Bool) : (treeSn n p).IsTree := by
  have heq : treeSn n p = addPendants (treeTn n) (fun w : TreeSnPendant n p ↦ .inl w.1) := by
    ext x y; rcases x with _ | _ <;> rcases y with _ | _ <;> rfl
  rw [heq]
  exact isTree_addPendants (isTree_treeTn hn) _

/-- Graph isomorphism $S_n(0, \ldots, 0) \simeq T_n$ when no pendant vertices are added. -/
def treeSnFalseIsoTreeTn (n : ℕ) : treeSn n (fun _ ↦ false) ≃g treeTn n where
  toFun
    | .inl x => x
    | .inr w => False.elim (by simpa using w.2.2.2)
  invFun x := .inl x
  left_inv
    | .inl _ => rfl
    | .inr w => False.elim (by simpa using w.2.2.2)
  right_inv _ := rfl
  map_rel_iff' := by
    intro u v
    rcases u with x | w
    · rcases v with y | w'
      · rfl
      · exact False.elim (by simpa using w'.2.2.2)
    · exact False.elim (by simpa using w.2.2.2)

@[simp] lemma treeSnFalseIsoTreeTn_apply_inl {n : ℕ} (x : Fin n ⊕ Fin 2) :
    treeSnFalseIsoTreeTn n (.inl x) = x := rfl

@[simp] lemma treeSnFalseIsoTreeTn_symm_apply {n : ℕ} (x : Fin n ⊕ Fin 2) :
    (treeSnFalseIsoTreeTn n).symm x = .inl x := rfl

/-- Concrete 11-vertex tree $S_7(1,0,1)$: spine $u_1 \cdots u_7$, length-2 branch at $u_3$, and
pendants at $u_4$ (`k = 3`) and $u_6$ (`k = 5`). -/
abbrev treeS7_101 : SimpleGraph (TreeSnVert 7 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 5))) :=
  treeSn 7 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 5))

/-- Concrete 11-vertex tree $S_8(0,0,0,1)$: spine $u_1 \cdots u_8$, length-2 branch at $u_3$, and
pendant at $u_7$ (`k = 6`). -/
abbrev treeS8_0001 : SimpleGraph (TreeSnVert 8 (fun k ↦ decide (k.1 = 6))) :=
  treeSn 8 (fun k ↦ decide (k.1 = 6))

/-- Concrete 13-vertex tree $S_8(1,1,1,0)$: spine $u_1 \cdots u_8$, length-2 branch at $u_3$, and
pendants at $u_4, u_5, u_6$ (`k = 3, 4, 5`). -/
abbrev treeS8_1110 :
    SimpleGraph (TreeSnVert 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5))) :=
  treeSn 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4 ∨ k.1 = 5))

/-- Concrete 12-vertex tree $S_8(1,1,0,0)$: spine $u_1 \cdots u_8$, length-2 branch at $u_3$, and
pendants at $u_4, u_5$ (`k = 3, 4`). -/
abbrev treeS8_1100 : SimpleGraph (TreeSnVert 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4))) :=
  treeSn 8 (fun k ↦ decide (k.1 = 3 ∨ k.1 = 4))

/-- Concrete 12-vertex tree $S_8(0,1,1,0)$: spine $u_1 \cdots u_8$, length-2 branch at $u_3$, and
pendants at $u_5, u_6$ (`k = 4, 5`). -/
abbrev treeS8_0110 : SimpleGraph (TreeSnVert 8 (fun k ↦ decide (k.1 = 4 ∨ k.1 = 5))) :=
  treeSn 8 (fun k ↦ decide (k.1 = 4 ∨ k.1 = 5))

/-- Concrete 11-vertex tree $S_8(1,0,0,0)$: spine $u_1 \cdots u_8$, length-2 branch at $u_3$, and
pendant at $u_4$ (`k = 3`). -/
abbrev treeS8_1000 : SimpleGraph (TreeSnVert 8 (fun k ↦ decide (k.1 = 3))) :=
  treeSn 8 (fun k ↦ decide (k.1 = 3))

end TreeSn

/-! ### 4. Concrete Forbidden Trees $T_8^{(1)}$ and $T_8^{(2)}$ -/

section TreeT81AndT82

/-- Concrete 12-vertex tree $T_8^{(1)}$ on `Fin 8 ⊕ Fin 4`: spine $u_1 \cdots u_8$ (`Sum.inl 0`
through `Sum.inl 7`), length-2 branch $u_3 - v_3 - v'_3$ (`Sum.inl 2` — `Sum.inr 0` — `Sum.inr 1`),
and pendants $u_5 - w_5$ (`Sum.inl 4` — `Sum.inr 2`) and $u_6 - w_6$ (`Sum.inl 5` — `Sum.inr 3`). -/
def treeT81 : SimpleGraph (Fin 8 ⊕ Fin 4) where
  Adj
    | .inl i, .inl j => (pathGraph 8).Adj i j
    | .inl i, .inr a | .inr a, .inl i =>
      (i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3)
    | .inr a, .inr b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩
  loopless.irrefl
    | .inl i => (pathGraph 8).loopless.irrefl i
    | .inr a => fun h ↦ by fin_cases a <;> revert h <;> decide

lemma treeT81_def :
    treeT81.Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph 8).Adj i j
      | .inl i, .inr a | .inr a, .inl i =>
        (i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3)
      | .inr a, .inr b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := rfl

@[simp, grind =] lemma treeT81_adj_inl_inl {i j : Fin 8} :
    treeT81.Adj (.inl i) (.inl j) ↔ (pathGraph 8).Adj i j := Iff.rfl

@[simp, grind =] lemma treeT81_adj_inl_inr {i : Fin 8} {a : Fin 4} :
    treeT81.Adj (.inl i) (.inr a) ↔
      (i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3) := Iff.rfl

@[simp, grind =] lemma treeT81_adj_inr_inl {a : Fin 4} {i : Fin 8} :
    treeT81.Adj (.inr a) (.inl i) ↔
      (i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3) := Iff.rfl

@[simp, grind =] lemma treeT81_adj_inr_inr {a b : Fin 4} :
    treeT81.Adj (.inr a) (.inr b) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Iff.rfl

/-- Adjacency in `treeT81` is decidable. -/
instance instDecidableRelTreeT81Adj : DecidableRel treeT81.Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph 8).Adj i j)
  | .inl i, .inr a =>
    inferInstanceAs <| Decidable ((i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3))
  | .inr a, .inl i =>
    inferInstanceAs <| Decidable ((i = 2 ∧ a = 0) ∨ (i = 4 ∧ a = 2) ∨ (i = 5 ∧ a = 3))
  | .inr a, .inr b => inferInstanceAs <| Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))

/-- Concrete 11-vertex tree $T_8^{(2)}$ on `Fin 8 ⊕ Fin 3`: spine $u_1 \cdots u_8$ (`Sum.inl 0`
through `Sum.inl 7`), length-2 branch $u_3 - v_3 - v'_3$ (`Sum.inl 2` — `Sum.inr 0` — `Sum.inr 1`),
and pendant $u_4 - w_4$ (`Sum.inl 3` — `Sum.inr 2`). -/
def treeT82 : SimpleGraph (Fin 8 ⊕ Fin 3) where
  Adj
    | .inl i, .inl j => (pathGraph 8).Adj i j
    | .inl i, .inr a | .inr a, .inl i => (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2)
    | .inr a, .inr b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩
  loopless.irrefl
    | .inl i => (pathGraph 8).loopless.irrefl i
    | .inr a => fun h ↦ by fin_cases a <;> revert h <;> decide

lemma treeT82_def :
    treeT82.Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph 8).Adj i j
      | .inl i, .inr a | .inr a, .inl i => (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2)
      | .inr a, .inr b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := rfl

@[simp, grind =] lemma treeT82_adj_inl_inl {i j : Fin 8} :
    treeT82.Adj (.inl i) (.inl j) ↔ (pathGraph 8).Adj i j := Iff.rfl

@[simp, grind =] lemma treeT82_adj_inl_inr {i : Fin 8} {a : Fin 3} :
    treeT82.Adj (.inl i) (.inr a) ↔ (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) := Iff.rfl

@[simp, grind =] lemma treeT82_adj_inr_inl {a : Fin 3} {i : Fin 8} :
    treeT82.Adj (.inr a) (.inl i) ↔ (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) := Iff.rfl

@[simp, grind =] lemma treeT82_adj_inr_inr {a b : Fin 3} :
    treeT82.Adj (.inr a) (.inr b) ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Iff.rfl

/-- Adjacency in `treeT82` is decidable. -/
instance instDecidableRelTreeT82Adj : DecidableRel treeT82.Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph 8).Adj i j)
  | .inl i, .inr a => inferInstanceAs <| Decidable ((i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2))
  | .inr a, .inl i => inferInstanceAs <| Decidable ((i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2))
  | .inr a, .inr b => inferInstanceAs <| Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))

/-- Vertex equivalence between `treeS8_0110` and `Fin 8 ⊕ Fin 4` (`treeT81`). -/
def treeS8_0110Equiv :
    TreeSnVert 8 (fun k ↦ decide (k.1 = 4 ∨ k.1 = 5)) ≃ (Fin 8 ⊕ Fin 4) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr a) => .inr ⟨a.1, by omega⟩
    | .inr w => if w.1 = 4 then .inr 2 else .inr 3
  invFun
    | .inl i => .inl (.inl i)
    | .inr a =>
      if a = 0 then .inl (.inr 0)
      else if a = 1 then .inl (.inr 1)
      else if a = 2 then .inr ⟨4, by decide⟩
      else .inr ⟨5, by decide⟩
  left_inv x := by
    rcases x with (i | a) | ⟨k, hk⟩
    · rfl
    · fin_cases a <;> rfl
    · have hk45 : k = 4 ∨ k = 5 := by revert hk; fin_cases k <;> decide
      rcases hk45 with rfl | rfl <;> rfl
  right_inv y := by
    rcases y with i | a
    · rfl
    · fin_cases a <;> rfl

/-- Explicit graph isomorphism $S_8(0,1,1,0) \simeq T_8^{(1)}$. -/
def treeS8_0110IsoTreeT81 : treeS8_0110 ≃g treeT81 where
  toEquiv := treeS8_0110Equiv
  map_rel_iff' := by
    intro u v
    rcases u with (i | a) | ⟨l, hl⟩ <;> rcases v with (j | b) | ⟨k, hk⟩
    · rfl
    · change treeT81.Adj (.inl i) (.inr ⟨b.1, _⟩) ↔
        treeS8_0110.Adj (.inl (.inl i)) (.inl (.inr b))
      fin_cases i <;> fin_cases b <;> decide
    · change treeT81.Adj (.inl i) (if k = 4 then .inr 2 else .inr 3) ↔ Sum.inl i = Sum.inl k
      have hk45 : k = 4 ∨ k = 5 := by revert hk; fin_cases k <;> decide
      clear hk; rcases hk45 with rfl | rfl <;> (fin_cases i <;> decide)
    · change treeT81.Adj (.inr ⟨a.1, _⟩) (.inl j) ↔
        treeS8_0110.Adj (.inl (.inr a)) (.inl (.inl j))
      fin_cases a <;> fin_cases j <;> decide
    · change treeT81.Adj (.inr ⟨a.1, _⟩) (.inr ⟨b.1, _⟩) ↔
        treeS8_0110.Adj (.inl (.inr a)) (.inl (.inr b))
      fin_cases a <;> fin_cases b <;> decide
    · change treeT81.Adj (.inr ⟨a.1, _⟩) (if k = 4 then .inr 2 else .inr 3) ↔
        Sum.inr a = Sum.inl k
      have hk45 : k = 4 ∨ k = 5 := by revert hk; fin_cases k <;> decide
      clear hk; rcases hk45 with rfl | rfl <;> (simp only [reduceCtorEq]; fin_cases a <;> decide)
    · change treeT81.Adj (if l = 4 then .inr 2 else .inr 3) (.inl j) ↔ Sum.inl j = Sum.inl l
      have hl45 : l = 4 ∨ l = 5 := by revert hl; fin_cases l <;> decide
      clear hl; rcases hl45 with rfl | rfl <;> (fin_cases j <;> decide)
    · change treeT81.Adj (if l = 4 then .inr 2 else .inr 3) (.inr ⟨b.1, _⟩) ↔
        Sum.inr b = Sum.inl l
      have hl45 : l = 4 ∨ l = 5 := by revert hl; fin_cases l <;> decide
      clear hl; rcases hl45 with rfl | rfl <;> (simp only [reduceCtorEq]; fin_cases b <;> decide)
    · change treeT81.Adj (if l = 4 then .inr 2 else .inr 3) (if k = 4 then .inr 2 else .inr 3) ↔
        False
      have hl45 : l = 4 ∨ l = 5 := by revert hl; fin_cases l <;> decide
      have hk45 : k = 4 ∨ k = 5 := by revert hk; fin_cases k <;> decide
      clear hl hk; rcases hl45 with rfl | rfl <;> rcases hk45 with rfl | rfl <;> decide

/-- Vertex equivalence between `treeS8_1000` and `Fin 8 ⊕ Fin 3` (`treeT82`). -/
def treeS8_1000Equiv :
    TreeSnVert 8 (fun k ↦ decide (k.1 = 3)) ≃ (Fin 8 ⊕ Fin 3) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr a) => .inr ⟨a.1, by omega⟩
    | .inr _ => .inr 2
  invFun
    | .inl i => .inl (.inl i)
    | .inr a =>
      if a = 0 then .inl (.inr 0)
      else if a = 1 then .inl (.inr 1)
      else .inr ⟨3, by decide⟩
  left_inv x := by
    rcases x with (i | a) | ⟨k, hk⟩
    · rfl
    · fin_cases a <;> rfl
    · have hk3 : k = 3 := by revert hk; fin_cases k <;> decide
      subst hk3; rfl
  right_inv y := by
    rcases y with i | a
    · rfl
    · fin_cases a <;> rfl

/-- Explicit graph isomorphism $S_8(1,0,0,0) \simeq T_8^{(2)}$. -/
def treeS8_1000IsoTreeT82 : treeS8_1000 ≃g treeT82 where
  toEquiv := treeS8_1000Equiv
  map_rel_iff' := by
    intro u v
    rcases u with (i | a) | ⟨l, hl⟩ <;> rcases v with (j | b) | ⟨k, hk⟩
    · rfl
    · change treeT82.Adj (.inl i) (.inr ⟨b.1, _⟩) ↔
        treeS8_1000.Adj (.inl (.inl i)) (.inl (.inr b))
      fin_cases i <;> fin_cases b <;> decide
    · change treeT82.Adj (.inl i) (.inr 2) ↔ Sum.inl i = Sum.inl k
      have hk3 : k = 3 := by revert hk; fin_cases k <;> decide
      clear hk; subst hk3; fin_cases i <;> decide
    · change treeT82.Adj (.inr ⟨a.1, _⟩) (.inl j) ↔
        treeS8_1000.Adj (.inl (.inr a)) (.inl (.inl j))
      fin_cases a <;> fin_cases j <;> decide
    · change treeT82.Adj (.inr ⟨a.1, _⟩) (.inr ⟨b.1, _⟩) ↔
        treeS8_1000.Adj (.inl (.inr a)) (.inl (.inr b))
      fin_cases a <;> fin_cases b <;> decide
    · change treeT82.Adj (.inr ⟨a.1, _⟩) (.inr 2) ↔ Sum.inr a = Sum.inl k
      simp only [reduceCtorEq]; fin_cases a <;> decide
    · change treeT82.Adj (.inr 2) (.inl j) ↔ Sum.inl j = Sum.inl l
      have hl3 : l = 3 := by revert hl; fin_cases l <;> decide
      clear hl; subst hl3; fin_cases j <;> decide
    · change treeT82.Adj (.inr 2) (.inr ⟨b.1, _⟩) ↔ Sum.inr b = Sum.inl l
      simp only [reduceCtorEq]; fin_cases b <;> decide
    · change treeT82.Adj (.inr 2) (.inr 2) ↔ False
      decide

/-- The 12-vertex graph `treeT81` ($T_8^{(1)}$) is a tree. -/
theorem isTree_treeT81 : treeT81.IsTree :=
  treeS8_0110IsoTreeT81.isTree_iff.mp (isTree_treeSn (by decide) _)

/-- The 11-vertex graph `treeT82` ($T_8^{(2)}$) is a tree. -/
theorem isTree_treeT82 : treeT82.IsTree :=
  treeS8_1000IsoTreeT82.isTree_iff.mp (isTree_treeSn (by decide) _)

/-- Exact diameter of `treeT81`: $\mathrm{diam}(T_8^{(1)}) = 7$. -/
theorem diam_treeT81 : treeT81.diam = 7 := by
  have hediam : treeT81.ediam = 7 := by
    refine le_antisymm ?_ ?_
    · have hinl : ∀ i j : Fin 8,
          treeT81.edist (.inl i) (.inl j) ≤ (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) := by
        intro i j
        let hom : pathGraph 8 →g treeT81 := ⟨Sum.inl, fun h ↦ h⟩
        exact (hom.edist_le i j).trans_eq (edist_pathGraph_local i j)
      have h_u4 : ∀ x : Fin 8 ⊕ Fin 4,
          treeT81.edist (.inl 3) x ≤ if x = .inl 7 then 4 else 3 := by
        rintro (i | a)
        · fin_cases i
          · exact (hinl 3 0).trans (by decide)
          · exact (hinl 3 1).trans (by decide)
          · exact (hinl 3 2).trans (by decide)
          · simp
          · exact (hinl 3 4).trans (by decide)
          · exact (hinl 3 5).trans (by decide)
          · exact (hinl 3 6).trans (by decide)
          · exact (hinl 3 7).trans (by decide)
        · fin_cases a
          · exact (edist_le (.cons (by decide : treeT81.Adj (.inl 3) (.inl 2))
              (.cons (by decide) .nil))).trans (by decide)
          · exact (edist_le (.cons (by decide : treeT81.Adj (.inl 3) (.inl 2))
              (.cons (by decide : treeT81.Adj (.inl 2) (.inr 0))
              (.cons (by decide) .nil)))).trans (by decide)
          · exact (edist_le (.cons (by decide : treeT81.Adj (.inl 3) (.inl 4))
              (.cons (by decide) .nil))).trans (by decide)
          · exact (edist_le (.cons (by decide : treeT81.Adj (.inl 3) (.inl 4))
              (.cons (by decide : treeT81.Adj (.inl 4) (.inl 5))
              (.cons (by decide) .nil)))).trans (by decide)
      refine ediam_le_of_edist_le fun x y ↦ ?_
      by_cases hx : x = .inl 7
      · subst hx
        by_cases hy : y = .inl 7
        · subst hy; simp
        · calc treeT81.edist (.inl 7) y
              ≤ treeT81.edist (.inl 7) (.inl 3) + treeT81.edist (.inl 3) y :=
                SimpleGraph.edist_triangle
            _ = treeT81.edist (.inl 3) (.inl 7) + treeT81.edist (.inl 3) y := by rw [edist_comm]
            _ ≤ 4 + 3 := add_le_add (by simpa using h_u4 (.inl 7)) (by simpa [hy] using h_u4 y)
            _ = 7 := rfl
      · by_cases hy : y = .inl 7
        · subst hy
          calc treeT81.edist x (.inl 7)
              ≤ treeT81.edist x (.inl 3) + treeT81.edist (.inl 3) (.inl 7) :=
                SimpleGraph.edist_triangle
            _ = treeT81.edist (.inl 3) x + treeT81.edist (.inl 3) (.inl 7) := by rw [edist_comm]
            _ ≤ 3 + 4 := add_le_add (by simpa [hx] using h_u4 x) (by simpa using h_u4 (.inl 7))
            _ = 7 := rfl
        · calc treeT81.edist x y
              ≤ treeT81.edist x (.inl 3) + treeT81.edist (.inl 3) y :=
                SimpleGraph.edist_triangle
            _ = treeT81.edist (.inl 3) x + treeT81.edist (.inl 3) y := by rw [edist_comm]
            _ ≤ 3 + 3 := add_le_add (by simpa [hx] using h_u4 x) (by simpa [hy] using h_u4 y)
            _ ≤ 7 := by decide
    · let coord : Fin 8 ⊕ Fin 4 → ℕ := fun z ↦ match z with
        | .inl i => i.1
        | .inr 0 | .inr 1 => 2
        | .inr 2 => 4
        | .inr 3 => 5
      have hstep : ∀ {u v : Fin 8 ⊕ Fin 4}, treeT81.Adj u v →
          Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1 := by
        rintro (i | a) (j | b) huv
        · simp only [treeT81_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord]; omega
        · rcases treeT81_adj_inl_inr.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases treeT81_adj_inr_inl.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases treeT81_adj_inr_inr.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hge : (7 : ℕ∞) ≤ treeT81.edist (.inl 0) (.inl 7) := by
        rw [edist_eq_sInf]
        refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr ?_
        simpa [coord] using natAbs_coord_le_walk_length coord hstep p
      exact hge.trans edist_le_ediam
  rw [diam, hediam]; rfl

/-- Exact diameter of `treeT82`: $\mathrm{diam}(T_8^{(2)}) = 7$. -/
theorem diam_treeT82 : treeT82.diam = 7 := by
  have hediam : treeT82.ediam = 7 := by
    refine le_antisymm ?_ ?_
    · have hinl : ∀ i j : Fin 8,
          treeT82.edist (.inl i) (.inl j) ≤ (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) := by
        intro i j
        let hom : pathGraph 8 →g treeT82 := ⟨Sum.inl, fun h ↦ h⟩
        exact (hom.edist_le i j).trans_eq (edist_pathGraph_local i j)
      have h_u4 : ∀ x : Fin 8 ⊕ Fin 3,
          treeT82.edist (.inl 3) x ≤ if x = .inl 7 then 4 else 3 := by
        rintro (i | a)
        · fin_cases i
          · exact (hinl 3 0).trans (by decide)
          · exact (hinl 3 1).trans (by decide)
          · exact (hinl 3 2).trans (by decide)
          · simp
          · exact (hinl 3 4).trans (by decide)
          · exact (hinl 3 5).trans (by decide)
          · exact (hinl 3 6).trans (by decide)
          · exact (hinl 3 7).trans (by decide)
        · fin_cases a
          · exact (edist_le (.cons (by decide : treeT82.Adj (.inl 3) (.inl 2))
              (.cons (by decide) .nil))).trans (by decide)
          · exact (edist_le (.cons (by decide : treeT82.Adj (.inl 3) (.inl 2))
              (.cons (by decide : treeT82.Adj (.inl 2) (.inr 0))
              (.cons (by decide) .nil)))).trans (by decide)
          · exact (edist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
      refine ediam_le_of_edist_le fun x y ↦ ?_
      by_cases hx : x = .inl 7
      · subst hx
        by_cases hy : y = .inl 7
        · subst hy; simp
        · calc treeT82.edist (.inl 7) y
              ≤ treeT82.edist (.inl 7) (.inl 3) + treeT82.edist (.inl 3) y :=
                SimpleGraph.edist_triangle
            _ = treeT82.edist (.inl 3) (.inl 7) + treeT82.edist (.inl 3) y := by rw [edist_comm]
            _ ≤ 4 + 3 := add_le_add (by simpa using h_u4 (.inl 7)) (by simpa [hy] using h_u4 y)
            _ = 7 := rfl
      · by_cases hy : y = .inl 7
        · subst hy
          calc treeT82.edist x (.inl 7)
              ≤ treeT82.edist x (.inl 3) + treeT82.edist (.inl 3) (.inl 7) :=
                SimpleGraph.edist_triangle
            _ = treeT82.edist (.inl 3) x + treeT82.edist (.inl 3) (.inl 7) := by rw [edist_comm]
            _ ≤ 3 + 4 := add_le_add (by simpa [hx] using h_u4 x) (by simpa using h_u4 (.inl 7))
            _ = 7 := rfl
        · calc treeT82.edist x y
              ≤ treeT82.edist x (.inl 3) + treeT82.edist (.inl 3) y :=
                SimpleGraph.edist_triangle
            _ = treeT82.edist (.inl 3) x + treeT82.edist (.inl 3) y := by rw [edist_comm]
            _ ≤ 3 + 3 := add_le_add (by simpa [hx] using h_u4 x) (by simpa [hy] using h_u4 y)
            _ ≤ 7 := by decide
    · let coord : Fin 8 ⊕ Fin 3 → ℕ := fun z ↦ match z with
        | .inl i => i.1
        | .inr 0 | .inr 1 => 2
        | .inr 2 => 3
      have hstep : ∀ {u v : Fin 8 ⊕ Fin 3}, treeT82.Adj u v →
          Int.natAbs ((coord u : ℤ) - (coord v : ℤ)) ≤ 1 := by
        rintro (i | a) (j | b) huv
        · simp only [treeT82_adj_inl_inl, pathGraph_adj] at huv; dsimp [coord]; omega
        · rcases treeT82_adj_inl_inr.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases treeT82_adj_inr_inl.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases treeT82_adj_inr_inr.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hge : (7 : ℕ∞) ≤ treeT82.edist (.inl 0) (.inl 7) := by
        rw [edist_eq_sInf]
        refine le_sInf fun _ ⟨p, hp⟩ ↦ hp ▸ Nat.cast_le.mpr ?_
        simpa [coord] using natAbs_coord_le_walk_length coord hstep p
      exact hge.trans edist_le_ediam
  rw [diam, hediam]; rfl

/-- The 12-vertex tree `treeT81` ($T_8^{(1)}$) is not a caterpillar (vertex $u_3$ has three
non-leaf neighbors $u_2$, $u_4$, and $v_3$). -/
theorem not_isCaterpillar_treeT81 : ¬ treeT81.IsCaterpillar := by
  intro hcat
  have h := hcat.isCaterpillarForest.2 (.inl 2) (.inl 1) (.inl 3) (.inr 0)
    (by decide) (by decide) (by decide)
    ⟨.inl 0, by decide, .inl 2, by decide, by decide⟩
    ⟨.inl 2, by decide, .inl 4, by decide, by decide⟩
    ⟨.inl 2, by decide, .inr 1, by decide, by decide⟩
  revert h; decide

/-- The 11-vertex tree `treeT82` ($T_8^{(2)}$) is not a caterpillar (vertex $u_3$ has three
non-leaf neighbors $u_2$, $u_4$, and $v_3$). -/
theorem not_isCaterpillar_treeT82 : ¬ treeT82.IsCaterpillar := by
  intro hcat
  have h := hcat.isCaterpillarForest.2 (.inl 2) (.inl 1) (.inl 3) (.inr 0)
    (by decide) (by decide) (by decide)
    ⟨.inl 0, by decide, .inl 2, by decide, by decide⟩
    ⟨.inl 2, by decide, .inl 4, by decide, by decide⟩
    ⟨.inl 2, by decide, .inr 1, by decide, by decide⟩
  revert h; decide

end TreeT81AndT82

end Papers.arxiv_2404_10996
