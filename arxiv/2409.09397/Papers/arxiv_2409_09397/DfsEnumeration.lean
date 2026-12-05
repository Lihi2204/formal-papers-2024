module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Depth-First Search Enumerations and Active Paths of Finite Rooted Trees

This module formalizes depth-first search (DFS) enumerations of finite rooted trees and their
active-path invariants, following Section 2 of Nguyen–Scott–Seymour, *Trees and near-linear stable
sets* (`arXiv:2409.09397`).

## Main declarations

- `Papers.arxiv_2409_09397.IsDfsEnumeration`,
  `Papers.arxiv_2409_09397.isDfsEnumeration_def`,
  `Papers.arxiv_2409_09397.isDfsEnumeration_iff`,
  `Papers.arxiv_2409_09397.exists_isDfsEnumeration`
- `Papers.arxiv_2409_09397.dfsPrefix`,
  `Papers.arxiv_2409_09397.dfsPrefix_def`,
  `Papers.arxiv_2409_09397.mem_dfsPrefix_iff`,
  `Papers.arxiv_2409_09397.apply_mem_dfsPrefix_iff`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.isAncestor_mem_dfsPrefix`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.treeParent_mem_activePath`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.existsUnique_adj_mem_dfsPrefix`
- `Papers.arxiv_2409_09397.activePathVert`,
  `Papers.arxiv_2409_09397.activePathVert_def`,
  `Papers.arxiv_2409_09397.activePathVert_zero`,
  `Papers.arxiv_2409_09397.activePathVert_dist`,
  `Papers.arxiv_2409_09397.activePathVert_mem_support`,
  `Papers.arxiv_2409_09397.activePathVert_isAncestor`,
  `Papers.arxiv_2409_09397.activePathVert_injOn`,
  `Papers.arxiv_2409_09397.activePathVert_adj`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.activePathVert_mem_dfsPrefix`,
  `Papers.arxiv_2409_09397.activePathVert_eq_of_isAncestor`,
  `Papers.arxiv_2409_09397.activePathVert_dist_of_isAncestor`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.activePathVert_step`,
  `Papers.arxiv_2409_09397.dist_le_of_eccent_le`,
  `Papers.arxiv_2409_09397.IsDfsEnumeration.parent_idx_lt_of_eccent_le`,
  `Papers.arxiv_2409_09397.exists_eccent_le_of_radius_le`
- Positive and negative witnesses:
  `Papers.arxiv_2409_09397.isDfsEnumeration_pathGraph_three_id`,
  `Papers.arxiv_2409_09397.not_isDfsEnumeration_pathGraph_three_swap`,
  `Papers.arxiv_2409_09397.isDfsEnumeration_starGraph_three_id`

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`), Section 2
(lines 223–237, DFS enumeration and active path properties of finite trees).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph

section DfsEnumeration

variable {W : Type*} {T : SimpleGraph W}

/-- A bijection `σ : Fin t ≃ W` is a **depth-first search (DFS) enumeration** of a tree `T`
(rooted at `σ 0`) if for every `i` with `i + 1 < t`, the vertex `σ (i + 1)` has a neighbor on the
unique path in `T` between `σ 0` and `σ i`. -/
def IsDfsEnumeration (hT : T.IsTree) {t : ℕ} (σ : Fin t ≃ W) : Prop :=
  ∀ (i : Fin t) (hi : i.val + 1 < t),
    ∃ u : W, u ∈ (hT.uniquePath (σ ⟨0, by omega⟩) (σ i)).support ∧
      T.Adj (σ ⟨i.val + 1, hi⟩) u

/-- Definitional expansion of `IsDfsEnumeration`. -/
theorem isDfsEnumeration_def (hT : T.IsTree) {t : ℕ} (σ : Fin t ≃ W) :
    IsDfsEnumeration hT σ =
      ∀ (i : Fin t) (hi : i.val + 1 < t),
        ∃ u : W, u ∈ (hT.uniquePath (σ ⟨0, by omega⟩) (σ i)).support ∧
          T.Adj (σ ⟨i.val + 1, hi⟩) u := by rfl

/-- Logical characterization of `IsDfsEnumeration`. -/
@[simp, grind =]
theorem isDfsEnumeration_iff (hT : T.IsTree) {t : ℕ} (σ : Fin t ≃ W) :
    IsDfsEnumeration hT σ ↔
      ∀ (i : Fin t) (hi : i.val + 1 < t),
        ∃ u : W, u ∈ (hT.uniquePath (σ ⟨0, by omega⟩) (σ i)).support ∧
          T.Adj (σ ⟨i.val + 1, hi⟩) u := by exact Iff.rfl

/-- The first `s` vertices enumerated by `σ : Fin t ≃ W`. -/
def dfsPrefix {t : ℕ} (σ : Fin t ≃ W) (s : ℕ) : Set W :=
  {w | (σ.symm w).val < s}

/-- Definitional expansion of `dfsPrefix`. -/
theorem dfsPrefix_def {t : ℕ} (σ : Fin t ≃ W) (s : ℕ) :
    dfsPrefix σ s = {w | (σ.symm w).val < s} := by rfl

@[simp, grind =]
theorem mem_dfsPrefix_iff {t : ℕ} {σ : Fin t ≃ W} {s : ℕ} {w : W} :
    w ∈ dfsPrefix σ s ↔ (σ.symm w).val < s := by exact Iff.rfl

theorem apply_mem_dfsPrefix_iff {t : ℕ} {σ : Fin t ≃ W} {s : ℕ} {i : Fin t} :
    σ i ∈ dfsPrefix σ s ↔ i.val < s := by
  simp [mem_dfsPrefix_iff]

/-- Existence of a DFS traversal list for the rooted sector below `u` in a finite tree `(T, ρ)`. -/
private lemma exists_dfs_list_sector [Finite W] (hT : T.IsTree) (ρ : W) :
    ∀ (m : ℕ) (u : W), (hT.sector ρ u).ncard ≤ m →
      ∃ L : List W,
        L.Nodup ∧
        (∀ x, x ∈ L ↔ x ∈ hT.sector ρ u) ∧
        L.head? = some u ∧
        ∀ (k : ℕ) (hk : k + 1 < L.length),
          ∃ w : W, w ∈ (hT.uniquePath ρ L[k]).support ∧ T.Adj L[k + 1] w := by
  have : Fintype W := Fintype.ofFinite W
  classical
  intro m
  induction m with
  | zero =>
    intro u hu
    have hpos : 0 < (hT.sector ρ u).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hT.self_mem_sector ρ u⟩
    omega
  | succ m ih =>
    intro u hu
    have hchild_le : ∀ c ∈ hT.childrenFinset ρ u, (hT.sector ρ c).ncard ≤ m := by
      intro c hc
      have hchild : hT.IsChild ρ u c := (hT.mem_childrenFinset_iff (o := ρ)).mp hc
      have hsub : hT.sector ρ c ⊂ hT.sector ρ u := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
          hT.isAncestor_trans hchild.isAncestor hx, fun heq ↦ ?_⟩
        exact hT.notMem_sector_of_isChild hchild (heq ▸ hT.self_mem_sector ρ u)
      have hlt : (hT.sector ρ c).ncard < (hT.sector ρ u).ncard :=
        Set.ncard_lt_ncard hsub (Set.toFinite _)
      omega
    let cs : List W := (hT.childrenFinset ρ u).toList
    have hcs_nodup : cs.Nodup := Finset.nodup_toList _
    have hcs_mem : ∀ c, c ∈ cs ↔ hT.IsChild ρ u c := fun c ↦ by
      simp [cs, hT.mem_childrenFinset_iff]
    have hglue : ∀ (sub : List W), sub.Nodup → (∀ c ∈ sub, hT.IsChild ρ u c) →
        ∃ L : List W,
          L.Nodup ∧
          (∀ x, x ∈ L ↔ x = u ∨ ∃ c ∈ sub, x ∈ hT.sector ρ c) ∧
          L.head? = some u ∧
          (∀ (k : ℕ) (hk : k + 1 < L.length),
            ∃ w : W, w ∈ (hT.uniquePath ρ L[k]).support ∧ T.Adj L[k + 1] w) := by
      intro sub
      induction sub with
      | nil =>
        intro _ _
        refine ⟨[u], List.nodup_singleton u, fun x ↦ by simp, rfl, fun k hk ↦ by simp at hk⟩
      | cons c rest ih_sub =>
        intro hnodup hmem
        have hc_child : hT.IsChild ρ u c := hmem c (by simp)
        have hc_fin : c ∈ hT.childrenFinset ρ u := (hT.mem_childrenFinset_iff (o := ρ)).mpr hc_child
        obtain ⟨L₁, hL₁_nodup, hL₁_mem, hL₁_head, hL₁_dfs⟩ :=
          ih_sub (List.nodup_cons.mp hnodup).2 (fun x hx ↦ hmem x (List.mem_cons_of_mem c hx))
        obtain ⟨L₂, hL₂_nodup, hL₂_mem, hL₂_head, hL₂_dfs⟩ :=
          ih c (hchild_le c hc_fin)
        have hdisj : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := by
          intro a ha b hb hab
          subst hab
          rw [hL₁_mem] at ha
          rw [hL₂_mem] at hb
          rcases ha with rfl | ⟨c', hc', hxc'⟩
          · exact hT.notMem_sector_of_isChild hc_child hb
          · have hne : c' ≠ c := fun heq ↦
              (List.nodup_cons.mp hnodup).1 (heq ▸ hc')
            exact Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne (hmem c' (List.mem_cons_of_mem c hc'))
                hc_child hne) hxc' hb
        have hL₁_ne : L₁ ≠ [] := by
          intro h; simp [h] at hL₁_head
        have hL₂_ne : L₂ ≠ [] := by
          intro h; simp [h] at hL₂_head
        refine ⟨L₁ ++ L₂, List.nodup_append.mpr ⟨hL₁_nodup, hL₂_nodup, hdisj⟩, ?_, ?_, ?_⟩
        · intro x
          rw [List.mem_append, hL₁_mem, hL₂_mem]
          constructor
          · rintro ((rfl | ⟨c', hc', hxc'⟩) | hxc)
            · exact Or.inl rfl
            · exact Or.inr ⟨c', List.mem_cons_of_mem c hc', hxc'⟩
            · exact Or.inr ⟨c, List.mem_cons_self, hxc⟩
          · rintro (rfl | ⟨c', hc', hxc'⟩)
            · exact Or.inl (Or.inl rfl)
            · rcases List.mem_cons.mp hc' with rfl | hc'_rest
              · exact Or.inr hxc'
              · exact Or.inl (Or.inr ⟨c', hc'_rest, hxc'⟩)
        · rw [List.head?_append_of_ne_nil _ hL₁_ne, hL₁_head]
        · intro k hk
          rw [List.length_append] at hk
          by_cases hk1 : k + 1 < L₁.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
            exact hL₁_dfs k hk1
          · by_cases hk2 : k < L₁.length
            · rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
              have hidx0 : k + 1 - L₁.length = 0 := by omega
              simp only [hidx0]
              have hL₂0 : L₂[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hL₂_ne).ne') = c := by
                have := List.head?_eq_some_iff.mp hL₂_head
                rcases this with ⟨tl, htl⟩
                simp [htl]
              rw [hL₂0]
              refine ⟨u, ?_, hc_child.adj.symm⟩
              have hLk_mem : L₁[k] ∈ L₁ := List.getElem_mem hk2
              rw [hL₁_mem] at hLk_mem
              rcases hLk_mem with hEq | ⟨c', hc', hxc'⟩
              · rw [hEq]
                exact hT.isAncestor_refl ρ u
              · exact hT.isAncestor_trans (hmem c' (List.mem_cons_of_mem c hc')).isAncestor hxc'
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hidx : k + 1 - L₁.length = (k - L₁.length) + 1 := by omega
              simp only [hidx]
              exact hL₂_dfs (k - L₁.length) (by omega)
    obtain ⟨L, hL_nodup, hL_mem, hL_head, hL_dfs⟩ :=
      hglue cs hcs_nodup (fun c hc ↦ (hcs_mem c).mp hc)
    refine ⟨L, hL_nodup, fun x ↦ ?_, hL_head, hL_dfs⟩
    rw [hL_mem, hT.sector_eq_insert_biUnion_children ρ u]
    simp only [Set.mem_insert_iff, Set.mem_iUnion, hT.mem_children_iff, hcs_mem, exists_prop]

/-- **Existence of DFS enumerations.** Every finite tree `T` admits a DFS enumeration rooted at
any chosen vertex `ρ`. -/
theorem exists_isDfsEnumeration [Fintype W] (hT : T.IsTree) (ρ : W) :
    ∃ σ : Fin (Fintype.card W) ≃ W,
      σ ⟨0, Fintype.card_pos_iff.mpr ⟨ρ⟩⟩ = ρ ∧ IsDfsEnumeration hT σ := by
  classical
  obtain ⟨L, hL_nodup, hL_mem, hL_head, hL_dfs⟩ :=
    exists_dfs_list_sector hT ρ (Fintype.card W) ρ (by simp [Set.ncard_univ])
  have hL_univ : ∀ x : W, x ∈ L := fun x ↦ by
    rw [hL_mem, hT.sector_root]; trivial
  have hL_len : L.length = Fintype.card W := by
    have hto : L.toFinset = Finset.univ := by
      ext x; simp [hL_univ x]
    rw [← List.toFinset_card_of_nodup hL_nodup, hto, Finset.card_univ]
  let f : Fin (Fintype.card W) → W := fun i ↦ L[i.val]'(hL_len.symm ▸ i.isLt)
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hij)
  have hf_surj : Function.Surjective f := by
    intro w
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem (hL_univ w)
    exact ⟨⟨k, hL_len ▸ hk⟩, hkw⟩
  let σ : Fin (Fintype.card W) ≃ W := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨σ, ?_, ?_⟩
  · change f ⟨0, _⟩ = ρ
    dsimp [f]
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hL_head
    simp [htl]
  · intro i hi
    have h0 : σ ⟨0, by omega⟩ = ρ := by
      change f ⟨0, _⟩ = ρ
      dsimp [f]
      obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hL_head
      simp [htl]
    rw [h0]
    exact hL_dfs i.val (hL_len.symm ▸ hi)

/-- Every ancestor of a vertex in `dfsPrefix σ s` lies in `dfsPrefix σ s`. -/
theorem IsDfsEnumeration.isAncestor_mem_dfsPrefix {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) (ht : 0 < t) {s : ℕ}
    {u w : W} (hw : w ∈ dfsPrefix σ s) (hanc : hT.IsAncestor (σ ⟨0, ht⟩) u w) :
    u ∈ dfsPrefix σ s := by
  let ρ : W := σ ⟨0, ht⟩
  suffices h : ∀ (k : ℕ) (hk : k < t) (u : W),
      hT.IsAncestor ρ u (σ ⟨k, hk⟩) → (σ.symm u).val ≤ k by
    have hk : (σ.symm w).val < t := (σ.symm w).isLt
    have hanc' : hT.IsAncestor ρ u (σ ⟨(σ.symm w).val, hk⟩) := by
      simpa using hanc
    have hle := h (σ.symm w).val hk u hanc'
    rw [mem_dfsPrefix_iff] at hw ⊢
    omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk u hanc_u
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hu : u = ρ := (hT.isAncestor_root_iff (o := ρ)).mp hanc_u
      subst hu
      simp [ρ]
    · have hk1 : (k - 1) + 1 < t := by omega
      obtain ⟨p, hp_supp, hadj⟩ := hσ ⟨k - 1, by omega⟩ hk1
      have hidx : (⟨(k - 1) + 1, hk1⟩ : Fin t) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hadj
      have hp_anc : hT.IsAncestor ρ p (σ ⟨k - 1, by omega⟩) := hp_supp
      have hchild : hT.IsChild ρ p (σ ⟨k, hk⟩) := by
        rcases (hT.adj_iff_isChild_or_isChild (o := ρ)).mp hadj.symm with hc | hup
        · exact hc
        · exfalso
          have hanc_k : hT.IsAncestor ρ (σ ⟨k, hk⟩) (σ ⟨k - 1, by omega⟩) :=
            hT.isAncestor_trans hup.isAncestor hp_anc
          have hkle : k ≤ k - 1 := by
            simpa using ih (k - 1) (by omega) (by omega) (σ ⟨k, hk⟩) hanc_k
          omega
      have hne_root : σ ⟨k, hk⟩ ≠ ρ := hchild.ne_root
      have hpar : hT.treeParent ρ (σ ⟨k, hk⟩) = p := hT.isAncestor_treeParent_of_isChild hchild
      rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hne_root, hpar] at hanc_u
      rcases hanc_u with rfl | hup_p
      · simp
      · have hup_prev : hT.IsAncestor ρ u (σ ⟨k - 1, by omega⟩) :=
          hT.isAncestor_trans hup_p hp_anc
        have := ih (k - 1) (by omega) (by omega) u hup_prev
        omega

/-- At step `s` (`1 ≤ s < t`) of a DFS enumeration `σ`, the new vertex `σ s` is non-root and its
tree parent `u = hT.treeParent ρ (σ s)` lies on the active path from `ρ` to `σ (s - 1)`. -/
theorem IsDfsEnumeration.treeParent_mem_activePath {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t) :
    hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) ∈
      (hT.uniquePath (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩)).support := by
  let ρ : W := σ ⟨0, by omega⟩
  have hk1 : (s - 1) + 1 < t := by omega
  obtain ⟨u, hu_supp, hadj⟩ := hσ ⟨s - 1, by omega⟩ hk1
  have hidx : (⟨(s - 1) + 1, hk1⟩ : Fin t) = ⟨s, hst⟩ := Fin.ext (by dsimp; omega)
  rw [hidx] at hadj
  have hchild : hT.IsChild ρ u (σ ⟨s, hst⟩) := by
    rcases (hT.adj_iff_isChild_or_isChild (o := ρ)).mp hadj.symm with hc | hup
    · exact hc
    · exfalso
      have hanc : hT.IsAncestor ρ (σ ⟨s, hst⟩) (σ ⟨s - 1, by omega⟩) :=
        hT.isAncestor_trans hup.isAncestor hu_supp
      have hmem : σ ⟨s, hst⟩ ∈ dfsPrefix σ s :=
        hσ.isAncestor_mem_dfsPrefix (by omega)
          (apply_mem_dfsPrefix_iff.mpr (by dsimp; omega)) hanc
      rw [apply_mem_dfsPrefix_iff] at hmem
      dsimp at hmem
      omega
  rw [hT.isAncestor_treeParent_of_isChild hchild]
  exact hu_supp

/-- At step `s` (`1 ≤ s < t`) of a DFS enumeration `σ`, there is a unique vertex
`u ∈ dfsPrefix σ s` adjacent to `σ s`, namely its tree parent, which lies on the active path
from `ρ` to `σ (s - 1)`. -/
theorem IsDfsEnumeration.existsUnique_adj_mem_dfsPrefix {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t) :
    ∃! u : W, u ∈ dfsPrefix σ s ∧ T.Adj (σ ⟨s, hst⟩) u := by
  let ρ : W := σ ⟨0, by omega⟩
  have hne_root : σ ⟨s, hst⟩ ≠ ρ := by
    intro h
    have := congrArg Fin.val (σ.injective h)
    dsimp at this
    omega
  let p : W := hT.treeParent ρ (σ ⟨s, hst⟩)
  have hp_supp : p ∈ (hT.uniquePath ρ (σ ⟨s - 1, by omega⟩)).support :=
    hσ.treeParent_mem_activePath hs1 hst
  have hp_pref : p ∈ dfsPrefix σ s :=
    hσ.isAncestor_mem_dfsPrefix (by omega)
      (apply_mem_dfsPrefix_iff.mpr (by dsimp; omega)) hp_supp
  refine ⟨p, ⟨hp_pref, (hT.adj_treeParent hne_root).symm⟩, ?_⟩
  rintro u ⟨hu_pref, hu_adj⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := ρ)).mp hu_adj with hdown | hup
  · exfalso
    have hmem : σ ⟨s, hst⟩ ∈ dfsPrefix σ s :=
      hσ.isAncestor_mem_dfsPrefix (by omega) hu_pref hdown.isAncestor
    rw [apply_mem_dfsPrefix_iff] at hmem
    dsimp at hmem
    omega
  · exact (hT.isAncestor_treeParent_of_isChild hup).symm

/-- The `i`-th vertex along the unique path from `ρ` to `v` in a tree `T`
(clamping to `v` when `i ≥ T.dist ρ v`). -/
noncomputable def activePathVert (hT : T.IsTree) (ρ v : W) (i : ℕ) : W :=
  (hT.uniquePath ρ v).getVert i

/-- Definitional expansion of `activePathVert`. -/
theorem activePathVert_def (hT : T.IsTree) (ρ v : W) (i : ℕ) :
    activePathVert hT ρ v i = (hT.uniquePath ρ v).getVert i := by rfl

@[simp, grind =]
theorem activePathVert_zero (hT : T.IsTree) (ρ v : W) :
    activePathVert hT ρ v 0 = ρ := by
  rw [activePathVert_def, Walk.getVert_zero]

@[simp, grind =]
theorem activePathVert_dist (hT : T.IsTree) (ρ v : W) :
    activePathVert hT ρ v (T.dist ρ v) = v := by
  rw [activePathVert_def, ← hT.uniquePath_length_eq_dist, Walk.getVert_length]

theorem activePathVert_mem_support (hT : T.IsTree) (ρ v : W) (i : ℕ) :
    activePathVert hT ρ v i ∈ (hT.uniquePath ρ v).support :=
  (hT.uniquePath ρ v).getVert_mem_support i

theorem activePathVert_isAncestor (hT : T.IsTree) (ρ v : W) (i : ℕ) :
    hT.IsAncestor ρ (activePathVert hT ρ v i) v :=
  activePathVert_mem_support hT ρ v i

/-- The active-path vertex map `i ↦ activePathVert hT ρ v i` is injective on
`{i | i ≤ T.dist ρ v}`. -/
theorem activePathVert_injOn (hT : T.IsTree) (ρ v : W) :
    Set.InjOn (activePathVert hT ρ v) {i : ℕ | i ≤ T.dist ρ v} := by
  have h := (hT.uniquePath_isPath ρ v).getVert_injOn
  rwa [hT.uniquePath_length_eq_dist] at h

/-- Consecutive vertices along the active path are adjacent in `T`. -/
theorem activePathVert_adj (hT : T.IsTree) (ρ v : W) {i : ℕ} (hi : i < T.dist ρ v) :
    T.Adj (activePathVert hT ρ v i) (activePathVert hT ρ v (i + 1)) := by
  rw [activePathVert_def, activePathVert_def]
  exact (hT.uniquePath ρ v).adj_getVert_succ (by rwa [hT.uniquePath_length_eq_dist])

/-- Every vertex on the active path to `σ (s - 1)` lies in `dfsPrefix σ s`. -/
theorem IsDfsEnumeration.activePathVert_mem_dfsPrefix {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t) (i : ℕ) :
    activePathVert hT (σ ⟨0, by omega⟩) (σ ⟨s - 1, by omega⟩) i ∈ dfsPrefix σ s :=
  hσ.isAncestor_mem_dfsPrefix (by omega)
    (apply_mem_dfsPrefix_iff.mpr (by dsimp; omega))
    (activePathVert_isAncestor hT _ _ i)

/-- If `u` is an ancestor of `v` in `(T, ρ)`, then the active path to `u` agrees with the active
path to `v` at all indices `i ≤ T.dist ρ u`. -/
theorem activePathVert_eq_of_isAncestor (hT : T.IsTree) {ρ u v : W}
    (hanc : hT.IsAncestor ρ u v) {i : ℕ} (hi : i ≤ T.dist ρ u) :
    activePathVert hT ρ u i = activePathVert hT ρ v i := by
  rw [activePathVert_def, activePathVert_def,
    ← hT.uniquePath_append_of_mem_support hanc, Walk.getVert_append]
  have hlen : i ≤ (hT.uniquePath ρ u).length := by
    rwa [hT.uniquePath_length_eq_dist]
  split_ifs with hlt
  · rfl
  · have heq : i = (hT.uniquePath ρ u).length := by omega
    rw [heq, Walk.getVert_length, Nat.sub_self, Walk.getVert_zero]

/-- For any vertex `u` on the unique path from `ρ` to `v`, `u` occurs at index `T.dist ρ u` along
`activePathVert hT ρ v`. -/
theorem activePathVert_dist_of_isAncestor (hT : T.IsTree) {ρ u v : W}
    (hanc : hT.IsAncestor ρ u v) :
    activePathVert hT ρ v (T.dist ρ u) = u := by
  rw [← activePathVert_eq_of_isAncestor hT hanc le_rfl, activePathVert_dist]

/-- Step transition of the active path in a DFS enumeration: at step `s` (`1 ≤ s < t`), letting
`p` be the parent of `σ s` and `j := T.dist ρ p`, we have `j ≤ T.dist ρ (σ (s - 1))`,
`T.dist ρ (σ s) = j + 1`, the active path to `σ s` agrees with the active path to `σ (s - 1)` for
all `i ≤ j`, and its `(j + 1)`-st vertex is `σ s`. -/
theorem IsDfsEnumeration.activePathVert_step {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t) :
    let ρ : W := σ ⟨0, by omega⟩
    let prev : W := σ ⟨s - 1, by omega⟩
    let curr : W := σ ⟨s, hst⟩
    let j : ℕ := T.dist ρ (hT.treeParent ρ curr)
    j ≤ T.dist ρ prev ∧
    activePathVert hT ρ prev j = hT.treeParent ρ curr ∧
    T.dist ρ curr = j + 1 ∧
    (∀ i ≤ j, activePathVert hT ρ curr i = activePathVert hT ρ prev i) ∧
    activePathVert hT ρ curr (j + 1) = curr := by
  intro ρ prev curr j
  have hne_root : curr ≠ ρ := by
    intro h
    have := congrArg Fin.val (σ.injective h)
    dsimp [curr, ρ] at this
    omega
  have hp_anc_prev : hT.IsAncestor ρ (hT.treeParent ρ curr) prev :=
    hσ.treeParent_mem_activePath hs1 hst
  have hp_anc_curr : hT.IsAncestor ρ (hT.treeParent ρ curr) curr :=
    hT.treeParent_isAncestor hne_root
  have hj_le : j ≤ T.dist ρ prev := hT.vertexLength_le_of_isAncestor hp_anc_prev
  have hdist_curr : T.dist ρ curr = j + 1 := (hT.vertexLength_treeParent_add_one hne_root).symm
  refine ⟨hj_le, activePathVert_dist_of_isAncestor hT hp_anc_prev, hdist_curr, ?_, ?_⟩
  · intro i hi
    rw [← activePathVert_eq_of_isAncestor hT hp_anc_curr hi,
      activePathVert_eq_of_isAncestor hT hp_anc_prev hi]
  · rw [← hdist_curr, activePathVert_dist]

/-- In any graph `T`, if vertex `ρ` has eccentricity at most `r`, then every vertex `v` satisfies
`T.dist ρ v ≤ r`. -/
theorem dist_le_of_eccent_le {ρ : W} {r : ℕ}
    (hecc : T.eccent ρ ≤ (r : ℕ∞)) (v : W) : T.dist ρ v ≤ r := by
  have hed : T.edist ρ v ≤ (r : ℕ∞) := edist_le_eccent.trans hecc
  have hfin : T.edist ρ v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hed
  have hcast : (T.dist ρ v : ℕ∞) = T.edist ρ v := by
    rw [SimpleGraph.dist, ENat.natCast_toNat hfin]
  exact Nat.cast_le.mp (hcast.trans_le hed)

/-- In a nonempty graph `T` with `T.radius ≤ r`, there exists a center vertex `ρ` with
`T.eccent ρ ≤ r`. -/
theorem exists_eccent_le_of_radius_le [Nonempty W] {r : ℕ}
    (hrad : T.radius ≤ (r : ℕ∞)) : ∃ ρ : W, T.eccent ρ ≤ (r : ℕ∞) := by
  obtain ⟨ρ, hρ⟩ := exists_eccent_eq_radius (G := T)
  exact ⟨ρ, hρ.le.trans hrad⟩

/-- In a DFS enumeration rooted at `ρ` with `T.eccent ρ ≤ r`, for every step `1 ≤ s < t` the
parent depth `j = T.dist ρ (hT.treeParent ρ (σ s))` satisfies `j < r`. -/
theorem IsDfsEnumeration.parent_idx_lt_of_eccent_le {hT : T.IsTree} {t : ℕ}
    {σ : Fin t ≃ W} (hσ : IsDfsEnumeration hT σ) {r : ℕ} {s : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (hecc : T.eccent (σ ⟨0, by omega⟩) ≤ (r : ℕ∞)) :
    T.dist (σ ⟨0, by omega⟩) (hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩)) < r := by
  have hdist_le : T.dist (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) ≤ r :=
    dist_le_of_eccent_le hecc (σ ⟨s, hst⟩)
  have hstep : T.dist (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩) =
      T.dist (σ ⟨0, by omega⟩) (hT.treeParent (σ ⟨0, by omega⟩) (σ ⟨s, hst⟩)) + 1 :=
    (hσ.activePathVert_step hs1 hst).2.2.1
  omega

end DfsEnumeration

/-! ### Witnesses -/

section Witnesses

/-- Positive witness: the identity enumeration on the 3-vertex path `pathGraph 3` is a DFS
enumeration. -/
theorem isDfsEnumeration_pathGraph_three_id :
    IsDfsEnumeration (isTree_pathGraph.mpr (by decide : 3 ≠ 0)) (Equiv.refl (Fin 3)) := by
  intro i hi
  fin_cases i
  · exact ⟨0, ((isTree_pathGraph.mpr (by decide)).uniquePath (0 : Fin 3) 0).start_mem_support,
      by simp [pathGraph_adj]⟩
  · refine ⟨1, ?_, by simp [pathGraph_adj]⟩
    exact ((isTree_pathGraph.mpr (by decide)).uniquePath (0 : Fin 3) 1).end_mem_support
  · exact absurd hi (by decide)

/-- Negative witness: swapping vertices `1` and `2` in `pathGraph 3` yields an enumeration
`[0, 2, 1]` that is not a DFS enumeration (vertex `2` is not adjacent to `0`). -/
theorem not_isDfsEnumeration_pathGraph_three_swap :
    ¬IsDfsEnumeration (isTree_pathGraph.mpr (by decide : 3 ≠ 0)) (Equiv.swap (1 : Fin 3) 2) := by
  intro h
  obtain ⟨u, hu_supp, hadj⟩ := h 0 (by decide)
  have h0 : (Equiv.swap (1 : Fin 3) 2) ⟨0, by decide⟩ = 0 := by decide
  have h0' : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  rw [h0, h0', IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hu_supp
  subst hu_supp
  have h1 : (Equiv.swap (1 : Fin 3) 2) ⟨(0 : Fin 3).val + 1, by decide⟩ = 2 := by decide
  rw [h1] at hadj
  exact (by decide : ¬(pathGraph 3).Adj 2 0) hadj

/-- Positive witness: the identity enumeration on the 3-vertex star `starGraph (0 : Fin 3)` is a
DFS enumeration. -/
theorem isDfsEnumeration_starGraph_three_id :
    IsDfsEnumeration (isTree_starGraph (0 : Fin 3)) (Equiv.refl (Fin 3)) := by
  intro i hi
  fin_cases i
  · exact ⟨0, ((isTree_starGraph (0 : Fin 3)).uniquePath 0 0).start_mem_support,
      by simp [starGraph_adj]⟩
  · exact ⟨0, ((isTree_starGraph (0 : Fin 3)).uniquePath 0 1).start_mem_support,
      by simp [starGraph_adj]⟩
  · exact absurd hi (by decide)

end Witnesses

end Papers.arxiv_2409_09397
