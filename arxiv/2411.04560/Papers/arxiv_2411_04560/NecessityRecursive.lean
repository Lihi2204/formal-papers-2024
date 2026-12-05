module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán L. Blázsik, Leila Vivien Nagy,
   "Characterization of graphs with orientable total domination number equal to $|V|-1$",
   arXiv:2411.04560 (v1), https://arxiv.org/abs/2411.04560v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04560.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Recursive Necessity Proof for Zero-Outdegree Extremal Orientations

This module formalizes the second (recursive) proof of the zero-outdegree necessity case of the
main characterization from Section 3 of Blázsik and Nagy (`arXiv:2411.04560v1`), under standard
Lean axioms:

1. **Private-out-neighbor characterization (`exists_private_outNeighbor_of_unique_min_tds`)**:
   when `Finset.univ.erase w` is the unique minimum total dominating set of an extremal
   orientation `D`, every vertex `v ≠ w` is the sole in-neighbor of at least one vertex `u`.
2. **Recursive peeling and cycle-cover analysis
   (`inFamilyF1_or_inFamilyF2_of_outDegree_zero_recursive`)**:
   by strong induction on `|V(G)|`, deleting a vertex `s` with `D.outDegree s = 0` either leaves
   a disjoint union of cycles (placing `G` in $\mathcal{F}_2$ when $d_G(s) \ge 2$ or in
   $\mathcal{F} \subseteq \mathcal{F}_1$ when $d_G(s) = 1$), or leaves a connected graph `G - s`
   with an extremal orientation `D - s` and a unique neighbor `w₁` of `s`. When
   `D.outDegree w₁ = 1`, `w₁` has outdegree `0` in `D - s` and the induction hypothesis applies;
   when `D.outDegree w₁ = 2`, `Finset.univ.erase w₁` is the unique minimum total dominating set
   of `D - s`, yielding a spanning vertex-disjoint directed cycle cover of `G - s` whose extra
   arcs all enter the out-neighbor `t₁` of `w₁`, placing `G` in $\mathcal{F}_1$.

## Main declarations

- `Papers.arxiv_2411_04560.exists_private_outNeighbor_of_unique_min_tds`
- `Papers.arxiv_2411_04560.inFamilyF1_or_inFamilyF2_of_outDegree_zero_recursive`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 3, 2nd proof of the $d^o_+(s) = 0$ case of Theorem `t:main` (recursive approach,
    pp. 6–8, lines 386–476, Figure 6).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Private-Out-Neighbor Characterization of Unique Minimum Total Dominating Sets -/

/-- If `D` is an extremal orientation of `G` whose unique total dominating set of cardinality
`Fintype.card V - 1` is `Finset.univ.erase w`, then every vertex `v ≠ w` is the unique
in-neighbor of at least one vertex `u` in `D`. -/
theorem exists_private_outNeighbor_of_unique_min_tds
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : Digraph V} {w : V}
    (hD : IsExtremalOrientation G D)
    (huniq : ∀ S : Finset V, IsTotalDominatingSet D S → S.card = Fintype.card V - 1 →
      S = Finset.univ.erase w) :
    ∀ v : V, v ≠ w → ∃ u : V, D.inNeighborSet u = {v} := by
  intro v hvw
  by_contra hno
  have htds : IsTotalDominatingSet D (Finset.univ.erase v) := by
    rw [isTotalDominatingSet_iff]
    intro u
    have hu_pos : 0 < D.inDegree u := by have := hD.one_le_inDegree u; omega
    obtain ⟨z, hzu⟩ := D.inDegree_pos_iff.mp hu_pos
    by_cases hzv : z = v
    · subst hzv
      have hne_sing : D.inNeighborSet u ≠ {z} := fun h ↦ hno ⟨u, h⟩
      have hsub : ({z} : Set V) ⊆ D.inNeighborSet u :=
        Set.singleton_subset_iff.mpr (D.mem_inNeighborSet_iff.mpr hzu)
      have hdiff_ne : (D.inNeighborSet u \ {z}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hne_sing (Set.Subset.antisymm hemp hsub)
      refine ⟨hdiff_ne.some, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
        D.mem_inNeighborSet_iff.mp hdiff_ne.some_mem.1⟩
      simpa using hdiff_ne.some_mem.2
    · exact ⟨z, Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hzu⟩
  have hcard : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have heq := huniq (Finset.univ.erase v) htds hcard
  have hw_mem : w ∈ Finset.univ.erase v :=
    Finset.mem_erase.mpr ⟨Ne.symm hvw, Finset.mem_univ w⟩
  rw [heq] at hw_mem
  exact Finset.notMem_erase w Finset.univ hw_mem

/-! ### 2. Induced Subgraph, Degree, and Pendant-Removal Helpers -/

private lemma card_ne_subtype {V : Type*} [Fintype V] (s : V)
    [Fintype {v : V | v ≠ s}] :
    Fintype.card {v : V | v ≠ s} = Fintype.card V - 1 := by
  classical
  have hbij : {v : V | v ≠ s} ≃ {v : V // v ∈ Finset.univ.erase s} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hbij, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]

private lemma induce_isValidOrientation_of_outDegree_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    [Fintype {v : V | v ≠ s}]
    (hD : IsValidOrientation G D) (hout : D.outDegree s = 0) :
    IsValidOrientation (G.induce {v : V | v ≠ s}) (D.induce {v : V | v ≠ s}) := by
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hD
  have hno_out : ∀ y : V, ¬ D.Adj s y := D.outDegree_eq_zero_iff.mp hout
  refine isValidOrientation_iff.mpr ⟨hDor.induce {v : V | v ≠ s}, fun x ↦ ?_⟩
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Digraph.inDegree_pos_iff]
  have hx_pos : 0 < D.inDegree x.1 := by have := hDin x.1; omega
  obtain ⟨z, hzx⟩ := D.inDegree_pos_iff.mp hx_pos
  have hzs : z ≠ s := fun h ↦ hno_out x.1 (h ▸ hzx)
  exact ⟨⟨z, hzs⟩, Digraph.induce_adj.mpr hzx⟩

private lemma neighborSet_eq_singleton_of_vertexDegree_eq_one
    {V : Type*} [Finite V] {G : SimpleGraph V} {s w₁ : V}
    (hs : vertexDegree G s = 1) (hadj : G.Adj s w₁) :
    G.neighborSet s = {w₁} := by
  have hsub : ({w₁} : Set V) ⊆ G.neighborSet s := Set.singleton_subset_iff.mpr hadj
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
  rw [Set.ncard_singleton, ← vertexDegree_def, hs]

private lemma vertexDegree_induce_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (U : Set V) (x : U) :
    vertexDegree (G.induce U) x ≤ vertexDegree G x.1 := by
  rw [vertexDegree_def, vertexDegree_def]
  have hinj : Function.Injective
      (fun y : (G.induce U).neighborSet x ↦ (⟨y.1.1, y.2⟩ : G.neighborSet x.1)) := by
    intro a b h
    ext1; ext1
    exact congrArg (fun z : G.neighborSet x.1 ↦ z.1) h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  have : Finite (G.neighborSet x.1) := Set.toFinite _
  exact Nat.card_le_card_of_injective _ hinj

private lemma isDisjointUnionOfCycles_of_iso {V₁ V₂ : Type*}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂)
    (h : IsDisjointUnionOfCycles H₁) : IsDisjointUnionOfCycles H₂ := by
  rw [isDisjointUnionOfCycles_iff] at h ⊢
  intro y
  have hbij : H₁.neighborSet (e.symm y) ≃ H₂.neighborSet y :=
    { toFun := fun z ↦ ⟨e z.1, by
        have hadj : H₂.Adj (e (e.symm y)) (e z.1) := (e.map_adj_iff).mpr z.2
        rwa [e.apply_symm_apply] at hadj⟩
      invFun := fun z ↦ ⟨e.symm z.1, (e.symm.map_adj_iff).mpr z.2⟩
      left_inv := fun z ↦ by ext1; simp
      right_inv := fun z ↦ by ext1; simp }
  rw [vertexDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hbij,
    Nat.card_coe_set_eq, ← vertexDegree_def]
  exact h (e.symm y)

private lemma walk_induce_of_support_subset {V : Type*} {G : SimpleGraph V} {U : Set V}
    {x y : V} (p : G.Walk x y) (hsub : ∀ z ∈ p.support, z ∈ U) :
    Nonempty ((G.induce U).Walk ⟨x, hsub x p.start_mem_support⟩
      ⟨y, hsub y p.end_mem_support⟩) := by
  induction p with
  | nil => exact ⟨Walk.nil⟩
  | @cons a b c hab q ih =>
    have hb : b ∈ U := hsub b (by simp [q.start_mem_support])
    obtain ⟨q'⟩ := ih fun z hz ↦ hsub z (by simp [hz])
    have hab' : (G.induce U).Adj ⟨a, hsub a (by simp)⟩ ⟨b, hb⟩ :=
      SimpleGraph.induce_adj.mpr hab
    exact ⟨Walk.cons hab' q'⟩

private lemma connected_induce_ne_of_degree_one
    {V : Type*} [Finite V] {G : SimpleGraph V} {s w₁ : V}
    (hconn : G.Connected) (hs : vertexDegree G s = 1) (hadj : G.Adj s w₁) :
    (G.induce {v : V | v ≠ s}).Connected := by
  classical
  have hns : G.neighborSet s = {w₁} := neighborSet_eq_singleton_of_vertexDegree_eq_one hs hadj
  have hw₁s : w₁ ≠ s := hadj.ne.symm
  have : Nonempty {v : V | v ≠ s} := ⟨⟨w₁, hw₁s⟩⟩
  refine Connected.mk fun x y ↦ ?_
  obtain ⟨p₀⟩ := hconn x.1 y.1
  obtain ⟨p, hp_path⟩ := p₀.toPath
  have hno_s : ∀ z ∈ p.support, z ≠ s := by
    intro z hz hzs
    subst hzs
    obtain ⟨k, hkz, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hk0 : k ≠ 0 := fun h ↦ x.2 (by rw [h, Walk.getVert_zero] at hkz; exact hkz)
    have hkl : k ≠ p.length := fun h ↦ y.2 (by rw [h, Walk.getVert_length] at hkz; exact hkz)
    have hprev_eq : p.getVert (k - 1) = w₁ := by
      have h := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have hstep : k - 1 + 1 = k := by omega
      rw [hstep, hkz] at h
      have hm : p.getVert (k - 1) ∈ G.neighborSet z := h.symm
      rwa [hns, Set.mem_singleton_iff] at hm
    have hnext_eq : p.getVert (k + 1) = w₁ := by
      have h := p.adj_getVert_succ (show k < p.length by omega)
      rw [hkz] at h
      have hm : p.getVert (k + 1) ∈ G.neighborSet z := h
      rwa [hns, Set.mem_singleton_iff] at hm
    have hnodup := hp_path.support_nodup
    have hget1 : p.getVert (k - 1) = p.support[k - 1]'(by rw [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p (by omega)
    have hget2 : p.getVert (k + 1) = p.support[k + 1]'(by rw [Walk.length_support]; omega) :=
      Walk.getVert_eq_support_getElem p (by omega)
    have heq_idx : k - 1 = k + 1 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (by rw [← hget1, ← hget2, hprev_eq, hnext_eq])
    omega
  obtain ⟨w_ind⟩ := walk_induce_of_support_subset (U := {v : V | v ≠ s}) p hno_s
  exact ⟨w_ind.copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-! ### 3. Spine Extension Lemmas for Recursive Peeling -/

private lemma f1Spine_of_pendant_to_f2
    {V : Type*} [Finite V] {G : SimpleGraph V} {s w₁ : V}
    (hs : vertexDegree G s = 1) (hw₁s : w₁ ≠ s) (hadj : G.Adj s w₁)
    (hdeg_w₁ : 2 ≤ vertexDegree (G.induce {v : V | v ≠ s}) ⟨w₁, hw₁s⟩)
    (hcyc : IsDisjointUnionOfCycles
      ((G.induce {v : V | v ≠ s}).induce {x : {v : V | v ≠ s} | x ≠ ⟨w₁, hw₁s⟩})) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), w 0 = s ∧ IsF1Spine G k w := by
  have hns : G.neighborSet s = {w₁} := neighborSet_eq_singleton_of_vertexDegree_eq_one hs hadj
  let w_fun : Fin 2 → V := Fin.cases s (fun _ ↦ w₁)
  have hw_inj : Function.Injective w_fun := by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hij; exact False.elim (hw₁s hij.symm)
    · simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hij; exact False.elim (hw₁s hij)
    · rename_i i' j'; rw [Subsingleton.elim i' j']
  let w : Fin 2 ↪ V := ⟨w_fun, hw_inj⟩
  refine ⟨1, w, rfl, isF1Spine_iff.mpr ⟨le_rfl, hs, ?_, ?_, ?_, ?_⟩⟩
  · exact hdeg_w₁.trans (vertexDegree_induce_le G {v : V | v ≠ s} ⟨w₁, hw₁s⟩)
  · intro i; rw [Subsingleton.elim i 0]; exact hadj
  · rintro u ⟨idx, rfl⟩ v huv
    cases idx using Fin.cases
    · have hv : v ∈ G.neighborSet s := huv
      exact Or.inr (Or.inl ((Set.mem_singleton_iff.mp (hns ▸ hv))))
    · exact Or.inl rfl
  · let e : ((G.induce {v : V | v ≠ s}).induce {x : {v : V | v ≠ s} | x ≠ ⟨w₁, hw₁s⟩}) ≃g
        G.induce {x : V | x ∉ Set.range w} :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rintro ⟨idx, hidx⟩; cases idx using Fin.cases
          · exact x.1.2 hidx.symm
          · exact x.2 (Subtype.ext hidx.symm)⟩
        invFun := fun y ↦ ⟨⟨y.1, fun hys ↦ y.2 ⟨0, hys.symm⟩⟩,
          fun hyw ↦ y.2 ⟨1, (congrArg Subtype.val hyw).symm⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact isDisjointUnionOfCycles_of_iso e hcyc

private lemma f1Spine_of_pendant_to_f1
    {V : Type*} [Finite V] {G : SimpleGraph V} {s w₁ : V}
    (hs : vertexDegree G s = 1) (hw₁s : w₁ ≠ s) (hadj : G.Adj s w₁)
    {k' : ℕ} {w' : Fin (k' + 1) ↪ {v : V | v ≠ s}}
    (hw'0 : w' 0 = ⟨w₁, hw₁s⟩)
    (hspine' : IsF1Spine (G.induce {v : V | v ≠ s}) k' w') :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), w 0 = s ∧ IsF1Spine G k w := by
  obtain ⟨hk'1, _, hdeglast', hpath', hextra', hcyc'⟩ := isF1Spine_iff.mp hspine'
  have hns : G.neighborSet s = {w₁} := neighborSet_eq_singleton_of_vertexDegree_eq_one hs hadj
  let w_fun : Fin (k' + 2) → V := Fin.cases s (fun j : Fin (k' + 1) ↦ (w' j).1)
  have hw_inj : Function.Injective w_fun := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rename_i j; simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hab
      exact False.elim ((w' j).2 hab.symm)
    · rename_i i; simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hab
      exact False.elim ((w' i).2 hab)
    · rename_i i j; simp only [w_fun, Fin.cases_succ] at hab
      exact congrArg Fin.succ (w'.injective (Subtype.ext hab))
  let w : Fin (k' + 2) ↪ V := ⟨w_fun, hw_inj⟩
  have hw_succ : ∀ j : Fin (k' + 1), w j.succ = (w' j).1 := fun _ ↦ rfl
  have hw_last : w (Fin.last (k' + 1)) = (w' (Fin.last k')).1 := hw_succ (Fin.last k')
  refine ⟨k' + 1, w, rfl, isF1Spine_iff.mpr ⟨by omega, hs, ?_, ?_, ?_, ?_⟩⟩
  · rw [hw_last]
    exact hdeglast'.trans (vertexDegree_induce_le G {v : V | v ≠ s} (w' (Fin.last k')))
  · intro i
    cases i using Fin.cases
    · change G.Adj s (w' 0).1; rw [hw'0]; exact hadj
    · rename_i j; change G.Adj (w (j.castSucc).succ) (w (j.succ).succ)
      rw [hw_succ, hw_succ]; exact SimpleGraph.induce_adj.mp (hpath' j)
  · rintro u ⟨idx, rfl⟩ v huv
    cases idx using Fin.cases
    · have hv : v = w₁ := Set.mem_singleton_iff.mp (hns ▸ (show v ∈ G.neighborSet s from huv))
      refine Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, ?_⟩⟩)
      rw [hv]; change w₁ = (w' 0).1; rw [hw'0]
    · rename_i j
      rw [hw_succ] at huv ⊢
      by_cases hvs : v = s
      · subst hvs
        have hu_mem : (w' j).1 = w₁ :=
          Set.mem_singleton_iff.mp (hns ▸ (show (w' j).1 ∈ G.neighborSet v from huv.symm))
        have hj0 : j = 0 := w'.injective (Subtype.ext (by rw [hu_mem, hw'0]))
        subst hj0; exact Or.inr (Or.inr ⟨0, Or.inr ⟨rfl, rfl⟩⟩)
      · rcases hextra' (w' j) ⟨j, rfl⟩ ⟨v, hvs⟩ (SimpleGraph.induce_adj.mpr huv) with
          h1 | h2 | ⟨i₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl (by rw [hw_last, h1])
        · exact Or.inr (Or.inl (by rw [hw_last]; exact congrArg Subtype.val h2))
        · exact Or.inr (Or.inr ⟨i₀.succ, Or.inl ⟨congrArg Subtype.val h1,
            congrArg Subtype.val h2⟩⟩)
        · exact Or.inr (Or.inr ⟨i₀.succ, Or.inr ⟨congrArg Subtype.val h1,
            congrArg Subtype.val h2⟩⟩)
  · let iso : ((G.induce {v : V | v ≠ s}).induce
        {y : {v : V | v ≠ s} | y ∉ Set.range w'}) ≃g
        G.induce {x : V | x ∉ Set.range w} :=
      { toFun := fun y ↦ ⟨y.1.1, by
          rintro ⟨idx, hidx⟩; cases idx using Fin.cases
          · exact y.1.2 hidx.symm
          · rename_i j; rw [hw_succ] at hidx; exact y.2 ⟨j, Subtype.ext hidx⟩⟩
        invFun := fun x ↦ ⟨⟨x.1, fun hxs ↦ x.2 ⟨0, hxs.symm⟩⟩,
          fun ⟨j, hj⟩ ↦ x.2 ⟨j.succ, congrArg Subtype.val hj⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    exact isDisjointUnionOfCycles_of_iso iso hcyc'

/-! ### 4. Cycle-Cover Permutation Spine Construction -/

private lemma exists_f1Spine_of_perm_cover
    {V : Type*} [Finite V] {G : SimpleGraph V} {D : Digraph V} {s w₁ : V}
    (hDor : D.IsOrientationOf G) (hs_deg : vertexDegree G s = 1)
    (hw₁s : w₁ ≠ s) (hadj : G.Adj s w₁)
    (e : Equiv.Perm {v : V | v ≠ s})
    (he_adj : ∀ x : {v : V | v ≠ s}, (D.induce {v : V | v ≠ s}).Adj x (e x))
    (he_only : ∀ x y : {v : V | v ≠ s},
      (D.induce {v : V | v ≠ s}).Adj x y → y = e x ∨ y = e ⟨w₁, hw₁s⟩) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), w 0 = s ∧ IsF1Spine G k w := by
  classical
  cases nonempty_fintype V
  let U := {v : V | v ≠ s}
  let G' := G.induce U
  let D' := D.induce U
  let w₁' : U := ⟨w₁, hw₁s⟩
  let t₁ : U := e w₁'
  have hD'or : D'.IsOrientationOf G' := hDor.induce U
  have hns : G.neighborSet s = {w₁} := neighborSet_eq_singleton_of_vertexDegree_eq_one hs_deg hadj
  have he_ne : ∀ x : U, e x ≠ x := fun x hx ↦ hD'or.isLoopless.ne_of_adj (he_adj x) hx.symm
  have he_ne2 : ∀ x : U, e (e x) ≠ x := fun x hx ↦ by
    have h2 : D'.Adj (e x) (e (e x)) := he_adj (e x)
    rw [hx] at h2; exact hD'or.isOriented.not_adj_symm (he_adj x) h2
  have hex_m : ∃ m : ℕ, (e^[m]) t₁ = w₁' := by
    let f : Fin (Fintype.card U + 1) → U := fun i ↦ (e^[i.1]) w₁'
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hstep : ∀ a b : ℕ, a < b → (e^[a]) w₁' = (e^[b]) w₁' → (e^[b - a - 1]) t₁ = w₁' := by
      intro a b hab heq
      rw [show b = a + (b - a - 1 + 1) by omega, Function.iterate_add_apply] at heq
      have h1 := (e.injective.iterate a) heq.symm
      rwa [Function.iterate_succ_apply] at h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.1 - i.1 - 1, hstep i.1 j.1 hlt hfij⟩
    · exact ⟨i.1 - j.1 - 1, hstep j.1 i.1 hgt hfij.symm⟩
  let r := Nat.find hex_m
  have hr_eq : (e^[r]) t₁ = w₁' := Nat.find_spec hex_m
  have hr_min : ∀ q < r, (e^[q]) t₁ ≠ w₁' := fun q hq ↦ Nat.find_min hex_m hq
  have hr_ge_two : 2 ≤ r := by
    by_contra hlt
    rcases (show r = 0 ∨ r = 1 by omega) with hr0 | hr1
    · rw [hr0, Function.iterate_zero_apply] at hr_eq; exact he_ne w₁' hr_eq
    · rw [hr1, Function.iterate_one] at hr_eq; exact he_ne2 w₁' hr_eq
  have horb_inj : ∀ a ≤ r, ∀ b ≤ r, (e^[a]) t₁ = (e^[b]) t₁ → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have heq := congrArg (e^[r - b]) hab
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show r - b + b = r by omega, hr_eq] at heq
      exact False.elim (hr_min _ (by omega) heq)
    · rfl
    · have heq := congrArg (e^[r - a]) hab.symm
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show r - a + a = r by omega, hr_eq] at heq
      exact False.elim (hr_min _ (by omega) heq)
  let w_fun : Fin (r + 2) → V := Fin.cases s (fun m : Fin (r + 1) ↦ ((e^[r - m.1]) t₁).1)
  have hw_inj : Function.Injective w_fun := by
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · rename_i m; simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hab
      exact False.elim (((e^[r - m.1]) t₁).2 hab.symm)
    · rename_i m; simp only [w_fun, Fin.cases_zero, Fin.cases_succ] at hab
      exact False.elim (((e^[r - m.1]) t₁).2 hab)
    · rename_i m₁ m₂; simp only [w_fun, Fin.cases_succ] at hab
      have hsub := horb_inj (r - m₁.1) (by omega) (r - m₂.1) (by omega) (Subtype.ext hab)
      exact congrArg Fin.succ (Fin.ext (by omega))
  let w : Fin (r + 2) ↪ V := ⟨w_fun, hw_inj⟩
  have hw_succ : ∀ m : Fin (r + 1), w m.succ = ((e^[r - m.1]) t₁).1 := fun _ ↦ rfl
  have hw_last : w (Fin.last (r + 1)) = t₁.1 := by
    change w (Fin.last r).succ = t₁.1
    rw [hw_succ, Fin.val_last, Nat.sub_self, Function.iterate_zero_apply]
  refine ⟨r + 1, w, rfl, isF1Spine_iff.mpr ⟨by omega, hs_deg, ?_, ?_, ?_, ?_⟩⟩
  · rw [hw_last, vertexDegree_def]
    have h1 : w₁ ∈ G.neighborSet t₁.1 :=
      SimpleGraph.induce_adj.mp (hD'or.adj_of_adj (he_adj w₁')).symm
    have h2 : (e t₁).1 ∈ G.neighborSet t₁.1 :=
      SimpleGraph.induce_adj.mp (hD'or.adj_of_adj (he_adj t₁))
    have hne12 : w₁ ≠ (e t₁).1 := fun heq ↦ hr_min 1 (by omega) (Subtype.ext heq.symm)
    have hsub : ({w₁, (e t₁).1} : Set V) ⊆ G.neighborSet t₁.1 := by
      rintro z (rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_pair hne12] at hle
  · intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq; change G.Adj s (((e^[r - 0]) t₁).1); rw [Nat.sub_zero, hr_eq]; exact hadj
    · let p := i.1 - 1
      have hcast : w i.castSucc = ((e^[r - p]) t₁).1 := by
        rw [show i.castSucc = (⟨p, by omega⟩ : Fin (r + 1)).succ by ext; dsimp; omega, hw_succ]
      have hsucc : w i.succ = ((e^[r - (p + 1)]) t₁).1 := by
        rw [show i.succ = (⟨p + 1, by omega⟩ : Fin (r + 1)).succ by ext; dsimp; omega, hw_succ]
      rw [hcast, hsucc, show r - p = (r - (p + 1)) + 1 by omega, Function.iterate_succ_apply']
      exact SimpleGraph.induce_adj.mp (hD'or.adj_of_adj (he_adj ((e^[r - (p + 1)]) t₁))).symm
  · intro u hu v huv
    by_cases hut : u = w (Fin.last (r + 1))
    · exact Or.inl hut
    by_cases hvt : v = w (Fin.last (r + 1))
    · exact Or.inr (Or.inl hvt)
    rw [hw_last] at hut hvt
    obtain ⟨idx, rfl⟩ := hu
    cases idx using Fin.cases
    · have hv : v = w₁ := Set.mem_singleton_iff.mp (hns ▸ (show v ∈ G.neighborSet s from huv))
      refine Or.inr (Or.inr ⟨0, Or.inl ⟨rfl, ?_⟩⟩)
      rw [hv]; change w₁ = ((e^[r - 0]) t₁).1; rw [Nat.sub_zero, hr_eq]
    · rename_i m
      rw [hw_succ] at huv hut ⊢
      by_cases hvs : v = s
      · subst hvs
        have hu_mem : ((e^[r - m.1]) t₁).1 = w₁ := Set.mem_singleton_iff.mp
          (hns ▸ (show ((e^[r - m.1]) t₁).1 ∈ G.neighborSet v from huv.symm))
        have hsub : (e^[r - m.1]) t₁ = (e^[r]) t₁ := by rw [hr_eq]; exact Subtype.ext hu_mem
        have hm0_sub := horb_inj (r - m.1) (by omega) r le_rfl hsub
        have hm0 : m = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        subst hm0; exact Or.inr (Or.inr ⟨0, Or.inr ⟨rfl, rfl⟩⟩)
      · let u' : U := (e^[r - m.1]) t₁
        let v' : U := ⟨v, hvs⟩
        have hu't : u' ≠ t₁ := fun h ↦ hut (congrArg Subtype.val h)
        have hv't : v' ≠ t₁ := fun h ↦ hvt (congrArg Subtype.val h)
        have hm_lt : m.1 < r := by
          by_contra hge
          apply hu't; dsimp [u']
          rw [show m.1 = r by omega, Nat.sub_self, Function.iterate_zero_apply]
        have huv' : G'.Adj u' v' := SimpleGraph.induce_adj.mpr huv
        rcases hD'or.adj_or_adj_of_adj huv' with hduv | hdvu
        · have hv_eq : v' = e u' := (he_only u' v' hduv).resolve_right hv't
          have hm_pos : 0 < m.1 := by
            by_contra hm0
            have hu'w : u' = w₁' := by
              dsimp [u']; rw [show m.1 = 0 by omega, Nat.sub_zero, hr_eq]
            rw [hu'w] at hv_eq; exact hv't hv_eq
          let i : Fin (r + 1) := ⟨m.1, by omega⟩
          refine Or.inr (Or.inr ⟨i, Or.inr ⟨?_, ?_⟩⟩)
          · rw [show i.succ = m.succ by ext; rfl, hw_succ]
          · rw [show i.castSucc = (⟨m.1 - 1, by omega⟩ : Fin (r + 1)).succ by
              ext; dsimp [i]; omega, hw_succ, show r - (m.1 - 1) = (r - m.1) + 1 by omega,
              Function.iterate_succ_apply']
            exact congrArg Subtype.val hv_eq
        · have hu_eq : u' = e v' := (he_only v' u' hdvu).resolve_right hu't
          have hu_step : u' = e ((e^[r - (m.1 + 1)]) t₁) := by
            dsimp [u']
            rw [show r - m.1 = (r - (m.1 + 1)) + 1 by omega, Function.iterate_succ_apply']
          have hv_eq : v' = (e^[r - (m.1 + 1)]) t₁ := e.injective (hu_eq.symm.trans hu_step)
          let i : Fin (r + 1) := ⟨m.1 + 1, by omega⟩
          refine Or.inr (Or.inr ⟨i, Or.inl ⟨?_, ?_⟩⟩)
          · rw [show i.castSucc = m.succ by ext; rfl, hw_succ]
          · rw [show i.succ = (⟨m.1 + 1, by omega⟩ : Fin (r + 1)).succ by ext; rfl, hw_succ]
            exact congrArg (fun x : U ↦ x.1) hv_eq
  · let C₀ : Set U := {y : U | ∃ q ≤ r, (e^[q]) t₁ = y}
    have hrange_iff : ∀ x : V, x ∈ Set.range w ↔
        x = s ∨ ∃ (hxs : x ≠ s), (⟨x, hxs⟩ : U) ∈ C₀ := by
      intro x
      refine ⟨?_, ?_⟩
      · rintro ⟨idx, rfl⟩
        cases idx using Fin.cases
        · exact Or.inl rfl
        · rename_i m
          exact Or.inr ⟨((e^[r - m.1]) t₁).2, r - m.1, by omega, rfl⟩
      · rintro (rfl | ⟨hxs, q, hqr, hq⟩)
        · exact ⟨0, rfl⟩
        · refine ⟨(⟨r - q, by omega⟩ : Fin (r + 1)).succ, ?_⟩
          rw [hw_succ]
          have hsub_q : r - (r - q) = q := by omega
          rw [hsub_q]
          exact congrArg Subtype.val hq
    have hC₀_e : ∀ y : U, e y ∈ C₀ ↔ y ∈ C₀ := by
      intro y
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hqr, hq⟩
        by_cases hq0 : q = 0
        · rw [hq0, Function.iterate_zero_apply] at hq
          have hyw : w₁' = y := e.injective hq
          exact ⟨r, le_rfl, hr_eq.trans hyw⟩
        · have hstep : q = (q - 1) + 1 := by omega
          rw [hstep, Function.iterate_succ_apply'] at hq
          exact ⟨q - 1, by omega, e.injective hq⟩
      · rintro ⟨q, hqr, rfl⟩
        by_cases hq_lt : q < r
        · exact ⟨q + 1, by omega, Function.iterate_succ_apply' e q t₁⟩
        · have hqr_eq : q = r := by omega
          rw [hqr_eq, hr_eq]
          exact ⟨0, by omega, rfl⟩
    have ht₁_C₀ : t₁ ∈ C₀ := ⟨0, by omega, rfl⟩
    rw [isDisjointUnionOfCycles_iff]
    intro z
    have hzs : z.1 ≠ s := fun h ↦ z.2 ((hrange_iff z.1).mpr (Or.inl h))
    let z' : U := ⟨z.1, hzs⟩
    have hz'_not : z' ∉ C₀ := fun hc ↦ z.2 ((hrange_iff z.1).mpr (Or.inr ⟨hzs, hc⟩))
    have hez_not : (e z').1 ∉ Set.range w := by
      intro hmem
      rcases (hrange_iff (e z').1).mp hmem with hs_eq | ⟨_, hc⟩
      · exact (e z').2 hs_eq
      · exact hz'_not ((hC₀_e z').mp hc)
    have hesymm_not : (e.symm z').1 ∉ Set.range w := by
      intro hmem
      rcases (hrange_iff (e.symm z').1).mp hmem with hs_eq | ⟨_, hc⟩
      · exact (e.symm z').2 hs_eq
      · have hc' : e (e.symm z') ∈ C₀ := (hC₀_e (e.symm z')).mpr hc
        rw [e.apply_symm_apply] at hc'
        exact hz'_not hc'
    let a : {x : V | x ∉ Set.range w} := ⟨(e z').1, hez_not⟩
    let b : {x : V | x ∉ Set.range w} := ⟨(e.symm z').1, hesymm_not⟩
    have hab_ne : a ≠ b := by
      intro hab
      have hval : (e z').1 = (e.symm z').1 :=
        congrArg (fun x : {x : V | x ∉ Set.range w} ↦ x.1) hab
      have hsub : e z' = e.symm z' := Subtype.ext hval
      have h2 : e (e z') = z' := by rw [hsub, e.apply_symm_apply]
      exact he_ne2 z' h2
    have hns_z : (G.induce {x : V | x ∉ Set.range w}).neighborSet z = {a, b} := by
      ext y
      have hys : y.1 ≠ s := fun h ↦ y.2 ((hrange_iff y.1).mpr (Or.inl h))
      let y' : U := ⟨y.1, hys⟩
      have hy'_not : y' ∉ C₀ := fun hc ↦ y.2 ((hrange_iff y.1).mpr (Or.inr ⟨hys, hc⟩))
      have hy'_ne_t : y' ≠ t₁ := fun h ↦ hy'_not (h ▸ ht₁_C₀)
      have hz'_ne_t : z' ≠ t₁ := fun h ↦ hz'_not (h ▸ ht₁_C₀)
      simp only [SimpleGraph.mem_neighborSet, SimpleGraph.induce_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun hzy ↦ ?_, ?_⟩
      · have hzy' : G'.Adj z' y' := SimpleGraph.induce_adj.mpr hzy
        rcases hD'or.adj_or_adj_of_adj hzy' with hd1 | hd2
        · left
          have hy_eq : y' = e z' := (he_only z' y' hd1).resolve_right hy'_ne_t
          exact Subtype.ext (congrArg (fun x : U ↦ x.1) hy_eq)
        · right
          have hz_eq : z' = e y' := (he_only y' z' hd2).resolve_right hz'_ne_t
          have hy_eq : y' = e.symm z' := by rw [hz_eq, e.symm_apply_apply]
          exact Subtype.ext (congrArg (fun x : U ↦ x.1) hy_eq)
      · rintro (rfl | rfl)
        · exact SimpleGraph.induce_adj.mp (hD'or.adj_of_adj (he_adj z'))
        · have hadj_b := he_adj (e.symm z')
          rw [e.apply_symm_apply] at hadj_b
          exact SimpleGraph.induce_adj.mp (hD'or.adj_of_adj hadj_b).symm
    rw [vertexDegree_def, hns_z, Set.ncard_pair hab_ne]

/-! ### 5. Stopping Case When `D.outDegree w₁ = 2` -/

private lemma f1Spine_of_outDegree_two_step
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s w₁ : V}
    [Fintype {v : V | v ≠ s}]
    (hD : IsExtremalOrientation G D)
    (hs_deg : vertexDegree G s = 1) (hw₁s : w₁ ≠ s) (hw₁_adj : D.Adj w₁ s)
    (hD' : IsExtremalOrientation (G.induce {v : V | v ≠ s}) (D.induce {v : V | v ≠ s}))
    (hout_w₁ : D.outDegree w₁ = 2) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V), w 0 = s ∧ IsF1Spine G k w := by
  classical
  let U := {v : V | v ≠ s}
  let G' := G.induce U
  let D' := D.induce U
  let w₁' : U := ⟨w₁, hw₁s⟩
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, _⟩ := isValidOrientation_iff.mp hDval
  obtain ⟨hD'val, hD'card⟩ := isExtremalOrientation_iff.mp hD'
  have hcard_U : Fintype.card U = Fintype.card V - 1 := card_ne_subtype s
  have hout_w₁' : D'.outDegree w₁' = 1 := by
    have hbij : D'.outNeighborSet w₁' ≃ (D.outNeighborSet w₁ \ {s} : Set V) :=
      { toFun := fun y ↦ ⟨y.1.1,
          D.mem_outNeighborSet_iff.mpr
            (Digraph.induce_adj.mp (D'.mem_outNeighborSet_iff.mp y.2)),
          y.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩,
          D'.mem_outNeighborSet_iff.mpr
            (Digraph.induce_adj.mpr (D.mem_outNeighborSet_iff.mp y.2.1))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hs_mem : ({s} : Set V) ⊆ D.outNeighborSet w₁ :=
      Set.singleton_subset_iff.mpr (D.mem_outNeighborSet_iff.mpr hw₁_adj)
    rw [D'.outDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_coe_set_eq,
      Set.ncard_sdiff hs_mem (Set.toFinite _), Set.ncard_singleton, ← D.outDegree_def, hout_w₁]
  obtain ⟨t₁, ht₁⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp hout_w₁'
  have hw₁'_t₁ : D'.Adj w₁' t₁ := by
    have hm : t₁ ∈ D'.outNeighborSet w₁' := by rw [ht₁]; exact Set.mem_singleton t₁
    exact D'.mem_outNeighborSet_iff.mp hm
  have ht₁_ne_w₁' : t₁ ≠ w₁' := (hDor.induce U).isLoopless.ne_of_adj hw₁'_t₁ |>.symm
  have hcard_V_ge_3 : 3 ≤ Fintype.card V := by
    have h2 : 2 ≤ Fintype.card U := Fintype.one_lt_card_iff.mpr ⟨t₁, w₁', ht₁_ne_w₁'⟩
    omega
  have huniq' : ∀ S' : Finset U, IsTotalDominatingSet D' S' →
      S'.card = Fintype.card U - 1 → S' = Finset.univ.erase w₁' := by
    intro S' hS' hS'card
    by_cases hw_mem : w₁' ∈ S'
    · let S : Finset V := S'.image Subtype.val
      have hS_tds : IsTotalDominatingSet D S := by
        rw [isTotalDominatingSet_iff]
        intro v
        by_cases hvs : v = s
        · subst hvs
          exact ⟨w₁, Finset.mem_image_of_mem Subtype.val hw_mem, hw₁_adj⟩
        · obtain ⟨u, huS', huv⟩ := isTotalDominatingSet_iff.mp hS' ⟨v, hvs⟩
          exact ⟨u.1, Finset.mem_image_of_mem Subtype.val huS', Digraph.induce_adj.mp huv⟩
      have hS_card : S.card = Fintype.card U - 1 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hS'card]
      have hle := totalDominationNumber_le_of_isTotalDominatingSet hS_tds
      rw [hDcard, hS_card, hcard_U] at hle
      omega
    · have hsub : S' ⊆ Finset.univ.erase w₁' := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hw_mem (heq ▸ hx), Finset.mem_univ x⟩
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ w₁'), Finset.card_univ, hS'card]
  have herase_tds : IsTotalDominatingSet D' (Finset.univ.erase w₁') := by
    obtain ⟨S₀, hS₀_tds, hS₀_card⟩ := hD'val.exists_min_totalDominatingSet
    rw [hD'card] at hS₀_card
    rwa [← huniq' S₀ hS₀_tds hS₀_card]
  have hpriv := exists_private_outNeighbor_of_unique_min_tds hD' huniq'
  have ht₁_in_ge_two : 2 ≤ D'.inDegree t₁ := by
    obtain ⟨z, hz_mem, hzt₁⟩ := isTotalDominatingSet_iff.mp herase_tds t₁
    have hzw₁ : z ≠ w₁' := (Finset.mem_erase.mp hz_mem).1
    have hsub : ({w₁', z} : Set U) ⊆ D'.inNeighborSet t₁ := by
      intro x hx
      rcases hx with rfl | rfl
      · exact D'.mem_inNeighborSet_iff.mpr hw₁'_t₁
      · exact D'.mem_inNeighborSet_iff.mpr hzt₁
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair hzw₁.symm, ← D'.inDegree_def] at hle
    exact hle
  let σ : U → U := fun v ↦ if hv : v = w₁' then t₁ else (hpriv v hv).choose
  have hσ_w₁ : σ w₁' = t₁ := by simp [σ]
  have hσ_ne : ∀ v : U, (hv : v ≠ w₁') → D'.inNeighborSet (σ v) = {v} := by
    intro v hv
    have hite : σ v = (hpriv v hv).choose := by simp [σ, hv]
    rw [hite]
    exact (hpriv v hv).choose_spec
  have hσ_adj : ∀ v : U, D'.Adj v (σ v) := by
    intro v
    by_cases hv : v = w₁'
    · subst hv; rw [hσ_w₁]; exact hw₁'_t₁
    · have hm : v ∈ D'.inNeighborSet (σ v) := by
        rw [hσ_ne v hv]; exact Set.mem_singleton v
      exact D'.mem_inNeighborSet_iff.mp hm
  have hσ_not_t₁ : ∀ v : U, v ≠ w₁' → σ v ≠ t₁ := by
    intro v hv heq
    have hin := hσ_ne v hv
    rw [heq] at hin
    have h1 : D'.inDegree t₁ = 1 := by rw [D'.inDegree_def, hin, Set.ncard_singleton]
    omega
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    by_cases ha : a = w₁'
    · subst ha
      by_cases hb : b = w₁'
      · exact hb.symm
      · rw [hσ_w₁] at hab; exact False.elim (hσ_not_t₁ b hb hab.symm)
    · by_cases hb : b = w₁'
      · subst hb; rw [hσ_w₁] at hab; exact False.elim (hσ_not_t₁ a ha hab)
      · have h1 := hσ_ne a ha
        have h2 := hσ_ne b hb
        rw [hab, h2, Set.singleton_eq_singleton_iff] at h1
        exact h1.symm
  have hσ_bij : Function.Bijective σ :=
    (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
  let e : Equiv.Perm U := Equiv.ofBijective σ hσ_bij
  have he_apply : ∀ x : U, e x = σ x := fun _ ↦ rfl
  refine exists_f1Spine_of_perm_cover hDor hs_deg hw₁s (hDor.adj_of_adj hw₁_adj).symm e
    (fun x ↦ hσ_adj x) ?_
  intro x y hxy
  rw [he_apply w₁', hσ_w₁]
  by_cases hyt : y = t₁
  · exact Or.inr hyt
  · left
    obtain ⟨z, hz⟩ := hσ_bij.2 y
    have hzw : z ≠ w₁' := fun h ↦ hyt (by rw [h, hσ_w₁] at hz; exact hz.symm)
    have hin := hσ_ne z hzw
    rw [hz] at hin
    have hx_mem : x ∈ D'.inNeighborSet y := D'.mem_inNeighborSet_iff.mpr hxy
    rw [hin, Set.mem_singleton_iff] at hx_mem
    subst hx_mem; exact hz.symm

/-! ### 6. Main Recursive Theorem -/

private theorem f1_or_f2_rooted_of_outDegree_zero_recursive :
    ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V},
      G.Connected → IsExtremalOrientation G D → D.outDegree s = 0 →
      (∃ (k : ℕ) (w : Fin (k + 1) ↪ V), w 0 = s ∧ IsF1Spine G k w) ∨
        (2 ≤ vertexDegree G s ∧ Nonempty {v : V // v ≠ s} ∧
          IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s})) := by
  intro V _ G D s hconn hD hout
  classical
  induction hcard : Fintype.card V using Nat.strong_induction_on generalizing V G D s with
  | ind n ih =>
    let U := {v : V | v ≠ s}
    let G' := G.induce U
    let D' := D.induce U
    obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
    obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hDval
    have hD'val : IsValidOrientation G' D' :=
      induce_isValidOrientation_of_outDegree_zero hDval hout
    have hcard_U : Fintype.card U = Fintype.card V - 1 := card_ne_subtype s
    have hs_in_pos : 0 < D.inDegree s := by have := hDin s; omega
    obtain ⟨w₀, hw₀_adj⟩ := D.inDegree_pos_iff.mp hs_in_pos
    have hw₀s : w₀ ≠ s := hDor.isLoopless.ne_of_adj hw₀_adj
    have hne_U : Nonempty {v : V // v ≠ s} := ⟨⟨w₀, hw₀s⟩⟩
    rcases eq_or_lt_of_le (totalDominationNumber_le_card D') with hfull | hlt
    · obtain ⟨hdeg_D', hcyc_G'⟩ :=
        inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card hD'val hfull
      by_cases hs2 : 2 ≤ vertexDegree G s
      · exact Or.inr ⟨hs2, hne_U, hcyc_G'⟩
      · have hs_ge_1 : 1 ≤ vertexDegree G s := hDval.one_le_vertexDegree s
        have hs1 : vertexDegree G s = 1 := by omega
        choose f hf using fun x : U ↦
          outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hdeg_D' x).2
        have hf_adj : ∀ x : U, D'.Adj x (f x) := fun x ↦
          D'.mem_outNeighborSet_iff.mp (by rw [hf x]; exact Set.mem_singleton (f x))
        have hf_inj : Function.Injective f := by
          intro a b hab
          have ha := inNeighborSet_eq_singleton_of_inDegree_eq_one (hdeg_D' (f a)).1 (hf_adj a)
          have hb := inNeighborSet_eq_singleton_of_inDegree_eq_one (hdeg_D' (f b)).1 (hf_adj b)
          rw [hab, hb, Set.singleton_eq_singleton_iff] at ha
          exact ha.symm
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
        let e : Equiv.Perm U := Equiv.ofBijective f hf_bij
        refine Or.inl (exists_f1Spine_of_perm_cover hDor hs1 hw₀s
          (hDor.adj_of_adj hw₀_adj).symm e hf_adj fun x y hxy ↦ Or.inl ?_)
        have hm : y ∈ D'.outNeighborSet x := D'.mem_outNeighborSet_iff.mpr hxy
        rwa [hf x, Set.mem_singleton_iff] at hm
    · obtain ⟨S', hS'_tds, hS'_card⟩ := hD'val.exists_min_totalDominatingSet
      have hcard_U_ge_2 : 2 ≤ Fintype.card U := by
        obtain ⟨hD'or, hD'in⟩ := isValidOrientation_iff.mp hD'val
        have hw₀'_pos : 0 < D'.inDegree ⟨w₀, hw₀s⟩ := by have := hD'in ⟨w₀, hw₀s⟩; omega
        obtain ⟨z, hzw₀⟩ := D'.inDegree_pos_iff.mp hw₀'_pos
        exact Fintype.one_lt_card_iff.mpr ⟨z, ⟨w₀, hw₀s⟩, hD'or.isLoopless.ne_of_adj hzw₀⟩
      have hD'_ext_card : totalDominationNumber D' = Fintype.card U - 1 := by
        let S_ext : Finset V := insert w₀ (S'.image Subtype.val)
        have hS_ext_tds : IsTotalDominatingSet D S_ext := by
          rw [isTotalDominatingSet_iff]
          intro v
          by_cases hvs : v = s
          · subst hvs; exact ⟨w₀, Finset.mem_insert_self _ _, hw₀_adj⟩
          · obtain ⟨u, huS', huv⟩ := isTotalDominatingSet_iff.mp hS'_tds ⟨v, hvs⟩
            exact ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val huS'),
              Digraph.induce_adj.mp huv⟩
        have hcard_le : S_ext.card ≤ S'.card + 1 :=
          (Finset.card_insert_le _ _).trans
            (le_of_eq (by rw [Finset.card_image_of_injective _ Subtype.val_injective]))
        have hle_D := totalDominationNumber_le_of_isTotalDominatingSet hS_ext_tds
        rw [hDcard] at hle_D; omega
      have hD' : IsExtremalOrientation G' D' :=
        isExtremalOrientation_iff.mpr ⟨hD'val, hD'_ext_card⟩
      have hs_in_one : D.inDegree s = 1 := by
        by_contra hne1
        have hs_in_ge_2 : 2 ≤ D.inDegree s := by have := hDin s; omega
        let I : Finset U := Finset.univ.filter fun u : U ↦ D.Adj u.1 s
        have hI_card : I.card = D.inDegree s := by
          have hbij : {u : U // u ∈ I} ≃ D.inNeighborSet s :=
            { toFun := fun u ↦ ⟨u.1.1, D.mem_inNeighborSet_iff.mpr (Finset.mem_filter.mp u.2).2⟩
              invFun := fun z ↦
                ⟨⟨z.1, hDor.isLoopless.ne_of_adj (D.mem_inNeighborSet_iff.mp z.2)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.mem_inNeighborSet_iff.mp z.2⟩⟩
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          rw [D.inDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hbij,
            Nat.card_eq_fintype_card, Fintype.card_coe]
        have hex_inter : (I ∩ S').Nonempty := by
          by_contra hemp_inter
          rw [Finset.not_nonempty_iff_eq_empty] at hemp_inter
          have hsub : I ⊆ Finset.univ \ S' := fun u hu ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS ↦
              Finset.notMem_empty u (hemp_inter ▸ Finset.mem_inter.mpr ⟨hu, huS⟩)⟩
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S'),
            Finset.card_univ, hS'_card, hD'_ext_card, hI_card] at hcard_le
          omega
        obtain ⟨u₀, hu₀_mem⟩ := hex_inter
        obtain ⟨hu₀_I, hu₀_S'⟩ := Finset.mem_inter.mp hu₀_mem
        let S_small : Finset V := S'.image Subtype.val
        have hS_small_tds : IsTotalDominatingSet D S_small := by
          rw [isTotalDominatingSet_iff]
          intro v
          by_cases hvs : v = s
          · subst hvs
            exact ⟨u₀.1, Finset.mem_image_of_mem Subtype.val hu₀_S',
              (Finset.mem_filter.mp hu₀_I).2⟩
          · obtain ⟨u, huS', huv⟩ := isTotalDominatingSet_iff.mp hS'_tds ⟨v, hvs⟩
            exact ⟨u.1, Finset.mem_image_of_mem Subtype.val huS', Digraph.induce_adj.mp huv⟩
        have hle_small := totalDominationNumber_le_of_isTotalDominatingSet hS_small_tds
        rw [hDcard, Finset.card_image_of_injective _ Subtype.val_injective,
          hS'_card, hD'_ext_card] at hle_small
        omega
      have hs_deg : vertexDegree G s = 1 := by
        have hsum := isOrientationOf_outDegree_add_inDegree hDor s
        rw [hout, hs_in_one] at hsum; omega
      obtain ⟨w₁, hw₁_in⟩ := inDegree_eq_one_iff_exists_unique_inNeighbor.mp hs_in_one
      have hw₁_adj : D.Adj w₁ s :=
        D.mem_inNeighborSet_iff.mp (by rw [hw₁_in]; exact Set.mem_singleton w₁)
      have hw₁s : w₁ ≠ s := hDor.isLoopless.ne_of_adj hw₁_adj
      have hadj_sw₁ : G.Adj s w₁ := (hDor.adj_of_adj hw₁_adj).symm
      have hG'_conn : G'.Connected := connected_induce_ne_of_degree_one hconn hs_deg hadj_sw₁
      have hw₁_out_ge_1 : 1 ≤ D.outDegree w₁ := by
        rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, D.outDegree_pos_iff]
        exact ⟨s, hw₁_adj⟩
      have hw₁_out_le_2 : D.outDegree w₁ ≤ 2 := hD.outDegree_le_two w₁
      rcases (show D.outDegree w₁ = 1 ∨ D.outDegree w₁ = 2 by omega) with hout1 | hout2
      · let w₁' : U := ⟨w₁, hw₁s⟩
        have hout_w₁'_zero : D'.outDegree w₁' = 0 := by
          rw [D'.outDegree_eq_zero_iff]
          intro y hwy
          have hw_out_eq := outNeighborSet_eq_singleton_of_outDegree_eq_one hout1 hw₁_adj
          have hy_mem : y.1 ∈ D.outNeighborSet w₁ :=
            D.mem_outNeighborSet_iff.mpr (Digraph.induce_adj.mp hwy)
          rw [hw_out_eq, Set.mem_singleton_iff] at hy_mem
          exact y.2 hy_mem
        rcases ih (Fintype.card U) (by omega) hG'_conn hD' hout_w₁'_zero rfl with
          ⟨k', w', hw'0, hspine'⟩ | ⟨hdeg_w₁', _, hcyc'⟩
        · exact Or.inl (f1Spine_of_pendant_to_f1 hs_deg hw₁s hadj_sw₁ hw'0 hspine')
        · exact Or.inl (f1Spine_of_pendant_to_f2 hs_deg hw₁s hadj_sw₁ hdeg_w₁' hcyc')
      · exact Or.inl (f1Spine_of_outDegree_two_step hD hs_deg hw₁s hw₁_adj hD' hout2)

/-- **Zero-outdegree necessity via the recursive approach**:
if a connected finite simple graph `G` admits an extremal orientation `D` having a vertex `s`
with `D.outDegree s = 0`, then `G` belongs to $\mathcal{F}_1 \cup \mathcal{F}_2$. -/
theorem inFamilyF1_or_inFamilyF2_of_outDegree_zero_recursive
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D) (hout : D.outDegree s = 0) :
    InFamilyF1 G ∨ InFamilyF2 G := by
  rcases f1_or_f2_rooted_of_outDegree_zero_recursive hconn hD hout with
    ⟨k, w, _, hspine⟩ | ⟨hdeg, hne, hcyc⟩
  · exact Or.inl (inFamilyF1_iff.mpr ⟨hconn, k, w, hspine⟩)
  · exact Or.inr (inFamilyF2_iff.mpr ⟨hconn, s, hdeg, hne, hcyc⟩)

end Papers.arxiv_2411_04560
