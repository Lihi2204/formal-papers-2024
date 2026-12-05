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

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Case-Analysis Necessity for Zero-Outdegree Extremal Orientations

This module formalizes the first (case-analysis) necessity proof in Section 3 of Blázsik and Nagy
(`arXiv:2411.04560v1`) characterizing connected finite simple graphs $G$ admitting an extremal
orientation $D$ with a vertex $s$ of outdegree $d^D_+(s) = 0$:

1. **High-indegree sink case ($d^D_+(s) = 0$, $d^D_-(s) \ge 2$):**
   `inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree` proves that $G - s$ is a
   nonempty disjoint union of cycles and hence $G \in \mathcal{F}_2$.
2. **Indegree-one sink case ($d^D_+(s) = 0$, $d^D_-(s) = 1$):**
   `exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one` traces unique
   in-neighbors backward from $s = w_0$ to construct an $\mathcal{F}_1$-spine
   $w : \mathrm{Fin}(k + 1) \hookrightarrow V$, a cyclic orientation `oc` of
   $G - \mathrm{range}(w)$, and the exact out-neighborhood formula
   $N^D_+(x) = \{w_k, \tau(x)\}$ for every degree-$3$ vertex $x \neq w_k$.
3. **Combined zero-outdegree necessity:**
   `inFamilyF1_or_inFamilyF2_of_isExtremalOrientation_outDegree_zero` concludes
   $G \in \mathcal{F}_1 \vee G \in \mathcal{F}_2$.

## Main declarations

- `Papers.arxiv_2411_04560.inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree`
- `Papers.arxiv_2411_04560.exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one`
- `Papers.arxiv_2411_04560.inFamilyF1_or_inFamilyF2_of_isExtremalOrientation_outDegree_zero`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 3 (pp. 4–7, Figures 1–5): first proof of the $d^o_+(s) = 0$ case of Theorem `t:main`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Private Combinatorial and Graph Helpers -/

section PrivateHelpers

private lemma exists_castSucc_of_ne_last {k : ℕ} {a : Fin (k + 1)} (ha : a ≠ Fin.last k) :
    ∃ i : Fin k, a = i.castSucc :=
  ⟨⟨a.1, by have := a.2; have : a.1 ≠ k := fun h ↦ ha (Fin.ext h); omega⟩, Fin.ext rfl⟩

private lemma exists_succ_of_ne_zero {k : ℕ} {a : Fin (k + 1)} (ha : a ≠ 0) :
    ∃ i : Fin k, a = i.succ := by
  have ha_pos : 0 < a.1 := Fin.pos_iff_ne_zero.mpr ha
  exact ⟨⟨a.1 - 1, by omega⟩, Fin.ext (by rw [Fin.val_succ]; dsimp; omega)⟩

private def spineTailFinset {V : Type*} {k : ℕ} (w : Fin (k + 1) ↪ V) : Finset V :=
  (Finset.univ.erase (0 : Fin (k + 1))).map w

private lemma card_spineTailFinset {V : Type*} {k : ℕ} (w : Fin (k + 1) ↪ V) :
    (spineTailFinset w).card = k := by
  rw [spineTailFinset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma mem_spineTailFinset_iff {V : Type*} {k : ℕ} {w : Fin (k + 1) ↪ V} {u : V} :
    u ∈ spineTailFinset w ↔ ∃ i : Fin k, w i.succ = u := by
  simp only [spineTailFinset, Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨fun ⟨a, ha0, hwa⟩ ↦ ?_, fun ⟨i, hwi⟩ ↦ ⟨i.succ, Fin.succ_ne_zero i, hwi⟩⟩
  obtain ⟨i, rfl⟩ := exists_succ_of_ne_zero ha0
  exact ⟨i, hwa⟩

private lemma exists_adj_across_cut {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {A : Set V} {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, G.Adj u v := by
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons x y _ hxy _ ih =>
    by_cases hy : y ∈ A
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hxy⟩

private lemma exists_superset_card_pred_and_mem {U : Type*} [Fintype U]
    {S₀ : Finset U} (hS₀ : S₀.card ≤ Fintype.card U - 1)
    {A : Set U} (hA : 2 ≤ A.ncard) :
    2 ≤ Fintype.card U ∧
      ∃ S₁ : Finset U, S₀ ⊆ S₁ ∧ S₁.card = Fintype.card U - 1 ∧ ∃ a ∈ S₁, a ∈ A := by
  classical
  have hU_two : 2 ≤ Fintype.card U := by
    have hle := Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle
    omega
  have hne : (Finset.univ \ S₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hcard := Finset.card_le_card hemp
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨u₀, hu₀_mem⟩ := hne
  have hu₀_not : u₀ ∉ S₀ := (Finset.mem_sdiff.mp hu₀_mem).2
  let S₁ : Finset U := Finset.univ.erase u₀
  have hsub : S₀ ⊆ S₁ := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hu₀_not (h ▸ hx), Finset.mem_univ x⟩
  have hcard₁ : S₁.card = Fintype.card U - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
  have hnot_sub : ¬ A ⊆ ({u₀} : Set U) := by
    intro hsub_u
    have hle := Set.ncard_le_ncard hsub_u (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨a, haA, ha_ne⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_singleton_iff] at ha_ne
  exact ⟨hU_two, S₁, hsub, hcard₁, a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, haA⟩

private lemma eq_pair_of_subset_of_ncard_eq_two {V : Type*} {S : Set V} {a b : V}
    [Finite V] (hsub : S ⊆ {a, b}) (hcard : S.ncard = 2) :
    S = {a, b} := by
  have hpair_le : ({a, b} : Set V).ncard ≤ S.ncard := by
    have h1 := Set.ncard_insert_le a ({b} : Set V)
    rw [Set.ncard_singleton] at h1
    omega
  exact Set.eq_of_subset_of_ncard_le hsub hpair_le (Set.toFinite _)

private lemma outDegree_eq_two_and_outNeighborSet_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : Digraph V} (hD : IsExtremalOrientation G D)
    {u a b : V} (ha : D.Adj u a) (hb : D.Adj u b) (hab : a ≠ b) :
    D.outDegree u = 2 ∧ D.outNeighborSet u = {a, b} := by
  have hsub : ({a, b} : Set V) ⊆ D.outNeighborSet u := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact D.mem_outNeighborSet_iff.mpr ha
    · rw [Set.mem_singleton_iff.mp hz']
      exact D.mem_outNeighborSet_iff.mpr hb
  have hpair : ({a, b} : Set V).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simpa using hab), Set.ncard_singleton]
  have hdeg : D.outDegree u = 2 := by
    have hle2 := hD.outDegree_le_two u
    have hge2 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hpair, ← D.outDegree_def] at hge2
    omega
  exact ⟨hdeg, (Set.eq_of_subset_of_ncard_le hsub
    (by rw [← D.outDegree_def, hdeg, hpair]) (Set.toFinite _)).symm⟩

private lemma ncard_subtype_inNeighbor_eq {V : Type*} [Fintype V] {D : Digraph V}
    {P : Set V} {v : V} (hsub : ∀ z : V, D.Adj z v → z ∈ P) :
    {z : P | D.Adj z.1 v}.ncard = D.inDegree v := by
  have hbij : {z : P | D.Adj z.1 v} ≃ D.inNeighborSet v :=
    { toFun := fun z ↦ ⟨z.1.1, D.mem_inNeighborSet_iff.mpr z.2⟩
      invFun := fun z ↦
        ⟨⟨z.1, hsub z.1 (D.mem_inNeighborSet_iff.mp z.2)⟩, D.mem_inNeighborSet_iff.mp z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [D.inDegree_def, ← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_coe_set_eq]

private lemma exists_repeat_lt {V : Type*} [Finite V] (f : ℕ → V) :
    ∃ m : ℕ, ∃ j < m, f j = f m := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ ⟨b, a, hlt, hab⟩) fun hgt ↦ ⟨a, b, hgt, hab.symm⟩

private lemma card_compl_range_emb {V : Type*} [Fintype V] {n : ℕ} (w : Fin n ↪ V)
    [Fintype {x : V | x ∉ Set.range w}] :
    n ≤ Fintype.card V ∧ Fintype.card {x : V | x ∉ Set.range w} = Fintype.card V - n := by
  classical
  let W_all : Finset V := Finset.univ.map w
  have hW_card : W_all.card = n := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hn_le : n ≤ Fintype.card V := hW_card ▸ W_all.card_le_univ
  have hbij : {x : V | x ∉ Set.range w} ≃ {x : V // x ∈ Finset.univ \ W_all} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa [W_all] using x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, by simpa [W_all] using (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hbij, Fintype.card_coe, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ W_all), Finset.card_univ, hW_card]
  exact ⟨hn_le, rfl⟩

end PrivateHelpers

/-! ### 2. Case `d⁺(s) = 0` and `d⁻(s) ≥ 2` (Section 3, Figure 1) -/

/-- **Zero-outdegree, indegree-at-least-two case** (Section 3, p. 4, Figure 1):
if a connected finite simple graph `G` admits an extremal orientation `D` with a vertex `s`
satisfying `D.outDegree s = 0` and `2 ≤ D.inDegree s`, then `G - s` is a nonempty disjoint union
of cycles and `G ∈ InFamilyF2`. -/
theorem inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D)
    (hout : D.outDegree s = 0) (hin : 2 ≤ D.inDegree s) :
    InFamilyF2 G ∧ Nonempty {v : V // v ≠ s} ∧
      IsDisjointUnionOfCycles (G.induce {v : V | v ≠ s}) := by
  classical
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hDval
  have hs_out : ∀ v : V, ¬ D.Adj s v := D.outDegree_eq_zero_iff.mp hout
  let U : Set V := {v : V | v ≠ s}
  let D' : Digraph U := D.induce U
  have hD'val : IsValidOrientation (G.induce U) D' := by
    refine isValidOrientation_iff.mpr ⟨hDor.induce U, fun x ↦ ?_⟩
    have hx_pos : 0 < D.inDegree x.1 := by have := hDin x.1; omega
    obtain ⟨u, hux⟩ := D.inDegree_pos_iff.mp hx_pos
    exact D'.inDegree_pos_iff.mpr ⟨⟨u, fun h ↦ hs_out x.1 (h ▸ hux)⟩, D.induce_adj.mpr hux⟩
  have hA_ncard : {x : U | D.Adj x.1 s}.ncard = D.inDegree s :=
    ncard_subtype_inNeighbor_eq fun _ hzs ↦ hDor.isLoopless.ne_of_adj hzs
  have hU_card : Fintype.card U = Fintype.card V - 1 := by
    change Fintype.card {v : V // ¬ v = s} = _
    rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {v : V // v = s})]
  have hD'card : totalDominationNumber D' = Fintype.card U := by
    have hle := totalDominationNumber_le_card D'
    by_contra hne
    obtain ⟨S₀, hS₀_tds, hS₀_card⟩ := hD'val.exists_min_totalDominatingSet
    obtain ⟨hU_two, S₁, hS₀_sub, hS₁_card, a, haS₁, haA⟩ :=
      exists_superset_card_pred_and_mem (by omega : S₀.card ≤ Fintype.card U - 1)
        (hA_ncard.symm ▸ hin)
    let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_tds : IsTotalDominatingSet D S := isTotalDominatingSet_iff.mpr fun v ↦ by
      by_cases hvs : v = s
      · exact hvs ▸ ⟨a.1, Finset.mem_map_of_mem _ haS₁, haA⟩
      · obtain ⟨u, huS₀, huv⟩ := isTotalDominatingSet_iff.mp hS₀_tds ⟨v, hvs⟩
        exact ⟨u.1, Finset.mem_map_of_mem _ (hS₀_sub huS₀), D.induce_adj.mp huv⟩
    have hdom_le := totalDominationNumber_le_of_isTotalDominatingSet hS_tds
    rw [hDcard, Finset.card_map, hS₁_card, hU_card] at hdom_le
    omega
  have hcyc : IsDisjointUnionOfCycles (G.induce U) :=
    (inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card hD'val hD'card).2
  obtain ⟨u₀, hu₀⟩ := D.inDegree_pos_iff.mp (by omega : 0 < D.inDegree s)
  have hne_U : Nonempty {v : V // v ≠ s} := ⟨⟨u₀, hDor.isLoopless.ne_of_adj hu₀⟩⟩
  have hdeg_s : 2 ≤ vertexDegree G s := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor s
    omega
  exact ⟨inFamilyF2_iff.mpr ⟨hconn, s, hdeg_s, hne_U, hcyc⟩, hne_U, hcyc⟩

/-! ### 3. Shared Spine and Degree-3 Verification When No Arc Leaves the Spine -/

section IndegreeOneCase

private lemma spine_and_deg3_of_no_arc_out
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hD : IsExtremalOrientation G D) (hout : D.outDegree s = 0) (hin : D.inDegree s = 1)
    {k : ℕ} (hk_pos : 1 ≤ k) {w : Fin (k + 1) ↪ V} (hw0 : w 0 = s)
    (hdeg_last : 2 ≤ vertexDegree G (w (Fin.last k)))
    (hinSet_cast : ∀ i : Fin k, D.inNeighborSet (w i.castSucc) = {w i.succ})
    (hno_out : ∀ u ∈ Set.range w, ∀ y : V, y ∉ Set.range w → ¬ D.Adj u y)
    (hoc_card : totalDominationNumber (D.induce {x : V | x ∉ Set.range w}) =
      Nat.card {x : V | x ∉ Set.range w}) :
    ∃ oc : Digraph {x : V | x ∉ Set.range w},
      IsF1Spine G k w ∧
      oc.IsOrientationOf (G.induce {x : V | x ∉ Set.range w}) ∧
      (∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
      (∀ x : V, x ≠ w (Fin.last k) → vertexDegree G x = 3 →
        D.outDegree x = 2 ∧
          D.outNeighborSet x = {w (Fin.last k), f1TargetOf k w oc x}) := by
  classical
  obtain ⟨hDval, _⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hDval
  let R' : Set V := {x : V | x ∉ Set.range w}
  let oc : Digraph R' := D.induce R'
  have hoc_or : oc.IsOrientationOf (G.induce R') := hDor.induce R'
  have hoc_val : IsValidOrientation (G.induce R') oc := by
    refine isValidOrientation_iff.mpr ⟨hoc_or, fun z ↦ ?_⟩
    have hz_pos : 0 < D.inDegree z.1 := by have := hDin z.1; omega
    obtain ⟨u, huz⟩ := D.inDegree_pos_iff.mp hz_pos
    exact oc.inDegree_pos_iff.mpr
      ⟨⟨u, fun hur ↦ hno_out u hur z.1 z.2 huz⟩, D.induce_adj.mpr huz⟩
  rw [Nat.card_eq_fintype_card] at hoc_card
  obtain ⟨hoc_deg, hcyc_R'⟩ :=
    inDegree_and_outDegree_eq_one_of_totalDominationNumber_eq_card hoc_val hoc_card
  have hdeg0 : vertexDegree G (w 0) = 1 := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor (w 0)
    rw [hw0] at hsum ⊢; rw [hout, hin] at hsum; exact hsum.symm
  have hspine : IsF1Spine G k w := by
    refine isF1Spine_iff.mpr ⟨hk_pos, hdeg0, hdeg_last, fun i ↦ ?_, ?_, hcyc_R'⟩
    · have hd : D.Adj (w i.succ) (w i.castSucc) := by
        rw [← D.mem_inNeighborSet_iff, hinSet_cast i]; exact Set.mem_singleton _
      exact (hDor.adj_of_adj hd).symm
    · rintro _ ⟨a, rfl⟩ v huv
      rcases hDor.adj_or_adj_of_adj huv with hdav | hdva
      · by_cases hv_range : v ∈ Set.range w
        · obtain ⟨b, rfl⟩ := hv_range
          by_cases hbk : b = Fin.last k
          · exact Or.inr (Or.inl (congrArg w hbk))
          · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hbk
            have ha_in := D.mem_inNeighborSet_iff.mpr hdav
            rw [hinSet_cast i', Set.mem_singleton_iff] at ha_in
            exact Or.inr (Or.inr ⟨i', Or.inr ⟨ha_in, rfl⟩⟩)
        · exact False.elim (hno_out (w a) ⟨a, rfl⟩ v hv_range hdav)
      · by_cases hak : a = Fin.last k
        · exact Or.inl (congrArg w hak)
        · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hak
          have hv_in := D.mem_inNeighborSet_iff.mpr hdva
          rw [hinSet_cast i', Set.mem_singleton_iff] at hv_in
          exact Or.inr (Or.inr ⟨i', Or.inl ⟨rfl, hv_in⟩⟩)
  refine ⟨oc, hspine, hoc_or,
    fun z ↦ by rw [← oc.inDegree_def, ← oc.outDegree_def]; exact hoc_deg z, ?_⟩
  intro x hx_ne hx3
  by_cases hxr : x ∈ Set.range w
  · obtain ⟨a, rfl⟩ := hxr
    obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last (fun h ↦ hx_ne (congrArg w h))
    have ha0 : i'.castSucc ≠ 0 := by rintro h; rw [h] at hx3; omega
    have ha_pos : 0 < i'.castSucc.1 := Fin.pos_iff_ne_zero.mpr ha0
    have hin_a : D.inDegree (w i'.castSucc) = 1 := by
      rw [D.inDegree_def, hinSet_cast i', Set.ncard_singleton]
    have hout_a : D.outDegree (w i'.castSucc) = 2 := by
      have hsum := isOrientationOf_outDegree_add_inDegree hDor (w i'.castSucc); omega
    refine ⟨hout_a, eq_pair_of_subset_of_ncard_eq_two ?_ (by rw [← D.outDegree_def, hout_a])⟩
    intro z hz
    have hdz := D.mem_outNeighborSet_iff.mp hz
    have hz_range : z ∈ Set.range w := by
      by_contra hzn; exact hno_out (w i'.castSucc) ⟨i'.castSucc, rfl⟩ z hzn hdz
    obtain ⟨b, rfl⟩ := hz_range
    by_cases hbk : b = Fin.last k
    · exact hbk ▸ Set.mem_insert _ _
    · obtain ⟨j', rfl⟩ := exists_castSucc_of_ne_last hbk
      have ha_in := D.mem_inNeighborSet_iff.mpr hdz
      rw [hinSet_cast j', Set.mem_singleton_iff, w.injective.eq_iff] at ha_in
      rw [f1TargetOf_apply_spine k w oc i'.castSucc ha_pos,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine Or.inr (congrArg w (Fin.ext ?_))
      have hv := congrArg Fin.val ha_in
      rw [Fin.val_succ, Fin.val_castSucc] at hv
      dsimp; omega
  · let z₀ : R' := ⟨x, hxr⟩
    have hin_x : D.inDegree x = 1 := by
      rw [← ncard_subtype_inNeighbor_eq (P := R') (fun u hux hur ↦ hno_out u hur x hxr hux)]
      have heq_set : {z : R' | D.Adj z.1 x} = oc.inNeighborSet z₀ := by
        ext u; simp [oc, z₀, Digraph.mem_inNeighborSet_iff, Digraph.induce_adj]
      rw [heq_set, ← oc.inDegree_def, (hoc_deg z₀).1]
    have hout_x : D.outDegree x = 2 := by
      have hsum := isOrientationOf_outDegree_add_inDegree hDor x; omega
    obtain ⟨y, hy_set⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hoc_deg z₀).2
    have htarget : f1TargetOf k w oc x = y.1 := f1TargetOf_apply_outside hxr hy_set
    refine ⟨hout_x, eq_pair_of_subset_of_ncard_eq_two ?_ (by rw [← D.outDegree_def, hout_x])⟩
    intro z hz
    have hdz := D.mem_outNeighborSet_iff.mp hz
    by_cases hzr : z ∈ Set.range w
    · obtain ⟨b, rfl⟩ := hzr
      by_cases hbk : b = Fin.last k
      · exact hbk ▸ Set.mem_insert _ _
      · obtain ⟨j', rfl⟩ := exists_castSucc_of_ne_last hbk
        have hx_in := D.mem_inNeighborSet_iff.mpr hdz
        rw [hinSet_cast j', Set.mem_singleton_iff] at hx_in
        exact False.elim (hxr ⟨j'.succ, hx_in.symm⟩)
    · have hz_oc : (⟨z, hzr⟩ : R') ∈ oc.outNeighborSet z₀ :=
        oc.mem_outNeighborSet_iff.mpr (D.induce_adj.mpr hdz)
      rw [hy_set, Set.mem_singleton_iff] at hz_oc
      rw [htarget, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact Or.inr (congrArg Subtype.val hz_oc)

/-! ### 4. Subcase A (All Reached Indegrees Equal `1`) and Subcase B (`d⁻(w_k) ≥ 2`) -/

private lemma subcase_all_inDegree_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D)
    (hout : D.outDegree s = 0) (hin : D.inDegree s = 1)
    (seq : ℕ → V) (hseq0 : seq 0 = s)
    (hseq_adj : ∀ n : ℕ, D.Adj (seq (n + 1)) (seq n))
    (hin_one : ∀ n : ℕ, D.inDegree (seq n) = 1) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V)
      (oc : Digraph {x : V | x ∉ Set.range w}),
      w 0 = s ∧ IsF1Spine G k w ∧
      oc.IsOrientationOf (G.induce {x : V | x ∉ Set.range w}) ∧
      (∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
      (∀ x : V, x ≠ w (Fin.last k) → vertexDegree G x = 3 →
        D.outDegree x = 2 ∧
          D.outNeighborSet x = {w (Fin.last k), f1TargetOf k w oc x}) := by
  classical
  have : Nonempty V := ⟨s⟩
  obtain ⟨hDval, _⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, _⟩ := isValidOrientation_iff.mp hDval
  have hs_out : ∀ v : V, ¬ D.Adj s v := D.outDegree_eq_zero_iff.mp hout
  have hseq_ne_s : ∀ n : ℕ, seq (n + 1) ≠ s := fun n h ↦ hs_out (seq n) (h ▸ hseq_adj n)
  have hinSet_seq : ∀ n : ℕ, D.inNeighborSet (seq n) = {seq (n + 1)} := fun n ↦
    inNeighborSet_eq_singleton_of_inDegree_eq_one (hin_one n) (hseq_adj n)
  have hex_rep := exists_repeat_lt seq
  set m := Nat.find hex_rep
  obtain ⟨j, hjm, hseq_jm⟩ := Nat.find_spec hex_rep
  have hm_min : ∀ b < m, ∀ a < b, seq a ≠ seq b := fun b hb a ha heq ↦
    Nat.find_min hex_rep hb ⟨a, ha, heq⟩
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    have hm_pos : m = m - 1 + 1 := by omega
    exact hseq_ne_s (m - 1) (hm_pos ▸ hseq_jm.symm.trans (hj_eq ▸ hseq0))
  have hjm3 : j + 3 ≤ m := by
    by_cases hm1 : m = j + 1
    · have hadj : D.Adj (seq j) (seq j) := by
        have h := hseq_adj j; rwa [← hm1, ← hseq_jm] at h
      exact False.elim (hDor.isLoopless.not_adj_self (seq j) hadj)
    by_cases hm2 : m = j + 2
    · have hadj2 : D.Adj (seq j) (seq (j + 1)) := by
        have h := hseq_adj (j + 1); rwa [← hm2, ← hseq_jm] at h
      exact False.elim (hDor.isOriented.not_adj_symm (hseq_adj j) hadj2)
    omega
  let k : ℕ := m - 1
  have hk_ge : 3 ≤ k := by omega
  have hm_eq : m = k + 1 := by omega
  have hw_inj : Function.Injective (fun i : Fin (k + 1) ↦ seq i.1) := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hm_min b.1 (by omega) a.1 hlt hab)
    · exact Fin.ext heq
    · exact False.elim (hm_min a.1 (by omega) b.1 hgt hab.symm)
  let w : Fin (k + 1) ↪ V := ⟨fun i ↦ seq i.1, hw_inj⟩
  have hw0 : w 0 = s := hseq0
  let jFin : Fin (k + 1) := ⟨j, by omega⟩
  have hinSet_cast : ∀ i : Fin k, D.inNeighborSet (w i.castSucc) = {w i.succ} :=
    fun i ↦ hinSet_seq i.1
  have hinSet_last : D.inNeighborSet (w (Fin.last k)) = {w jFin} := by
    change D.inNeighborSet (seq k) = {seq j}
    rw [hinSet_seq k, ← hm_eq, hseq_jm]
  let W := spineTailFinset w
  have hj_ne0 : jFin ≠ 0 := fun h ↦ by have : j = 0 := congrArg Fin.val h; omega
  have hrange_sub_out : Set.range w ⊆ ⋃ u ∈ W, D.outNeighborSet u := by
    rintro _ ⟨i, rfl⟩
    rw [Set.mem_iUnion₂]
    by_cases hik : i = Fin.last k
    · subst hik
      obtain ⟨j', hj'⟩ := exists_succ_of_ne_zero hj_ne0
      refine ⟨w jFin, mem_spineTailFinset_iff.mpr ⟨j', congrArg w hj'.symm⟩, ?_⟩
      rw [D.mem_outNeighborSet_iff, ← D.mem_inNeighborSet_iff, hinSet_last]
      exact Set.mem_singleton _
    · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hik
      refine ⟨w i'.succ, mem_spineTailFinset_iff.mpr ⟨i', rfl⟩, ?_⟩
      rw [D.mem_outNeighborSet_iff, ← D.mem_inNeighborSet_iff, hinSet_cast i']
      exact Set.mem_singleton _
  have hout_eq_range : (⋃ u ∈ W, D.outNeighborSet u) = Set.range w := by
    have hle := hD.card_biUnion_outNeighborSet_le W
    have hrc : (Set.range w).ncard = k + 1 := by
      rw [Set.ncard_range_of_injective w.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [card_spineTailFinset w] at hle
    exact (Set.eq_of_subset_of_ncard_le hrange_sub_out (by omega) (Set.toFinite _)).symm
  have hall_range : ∀ x : V, x ∈ Set.range w := by
    intro x
    by_contra hx
    obtain ⟨u, ⟨i, rfl⟩, v, hv, huv⟩ :=
      exists_adj_across_cut hconn (⟨0, hw0⟩ : s ∈ Set.range w) hx
    rcases hDor.adj_or_adj_of_adj huv with hduv | hdvu
    · by_cases hi0 : i = 0
      · exact hs_out v (hw0 ▸ hi0 ▸ hduv)
      · obtain ⟨i', rfl⟩ := exists_succ_of_ne_zero hi0
        have hv_mem : v ∈ ⋃ z ∈ W, D.outNeighborSet z := Set.mem_iUnion₂.mpr
          ⟨w i'.succ, mem_spineTailFinset_iff.mpr ⟨i', rfl⟩, D.mem_outNeighborSet_iff.mpr hduv⟩
        exact hv (hout_eq_range ▸ hv_mem)
    · by_cases hik : i = Fin.last k
      · subst hik
        have hv_in := D.mem_inNeighborSet_iff.mpr hdvu
        rw [hinSet_last, Set.mem_singleton_iff] at hv_in
        exact hv ⟨jFin, hv_in.symm⟩
      · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hik
        have hv_in := D.mem_inNeighborSet_iff.mpr hdvu
        rw [hinSet_cast i', Set.mem_singleton_iff] at hv_in
        exact hv ⟨i'.succ, hv_in.symm⟩
  have hemp : IsEmpty {x : V | x ∉ Set.range w} := ⟨fun z ↦ z.2 (hall_range z.1)⟩
  have hdeg_last : 2 ≤ vertexDegree G (w (Fin.last k)) := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor (w (Fin.last k))
    have hin_k := hD.one_le_inDegree (w (Fin.last k))
    have hout_k : 0 < D.outDegree (w (Fin.last k)) := by
      let i_prev : Fin k := ⟨k - 1, by omega⟩
      have hsucc : i_prev.succ = Fin.last k :=
        Fin.ext (by rw [Fin.val_succ]; dsimp [i_prev]; omega)
      refine D.outDegree_pos_iff.mpr ⟨w i_prev.castSucc, hsucc ▸ ?_⟩
      rw [← D.mem_inNeighborSet_iff, hinSet_cast i_prev]
      exact Set.mem_singleton _
    omega
  have hoc_card : totalDominationNumber (D.induce {x : V | x ∉ Set.range w}) =
      Nat.card {x : V | x ∉ Set.range w} := by
    rw [Nat.card_eq_fintype_card]
    have hcard0 : Fintype.card {x : V | x ∉ Set.range w} = 0 := Fintype.card_eq_zero
    have hle := totalDominationNumber_le_card (D.induce {x : V | x ∉ Set.range w})
    omega
  obtain ⟨oc, hspine, hoc_or, hoc_deg, hdeg3⟩ :=
    spine_and_deg3_of_no_arc_out hD hout hin (by omega) hw0 hdeg_last hinSet_cast
      (fun _ _ y hy _ ↦ False.elim (hy (hall_range y))) hoc_card
  exact ⟨k, w, oc, hw0, hspine, hoc_or, hoc_deg, hdeg3⟩

private lemma no_arc_from_spine_to_outside
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hD : IsExtremalOrientation G D) (hout : D.outDegree s = 0)
    {k : ℕ} {w : Fin (k + 1) ↪ V} (hw0 : w 0 = s)
    (hinSet_cast : ∀ i : Fin k, D.inNeighborSet (w i.castSucc) = {w i.succ})
    (hin_last : 2 ≤ D.inDegree (w (Fin.last k))) :
    ∀ u ∈ Set.range w, ∀ y : V, y ∉ Set.range w → ¬ D.Adj u y := by
  classical
  have : Nonempty V := ⟨s⟩
  obtain ⟨hDval, _⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨_, hDin⟩ := isValidOrientation_iff.mp hDval
  have hs_out : ∀ v : V, ¬ D.Adj s v := D.outDegree_eq_zero_iff.mp hout
  let W := spineTailFinset w
  have hadj_spine : ∀ i : Fin k, D.Adj (w i.succ) (w i.castSucc) := fun i ↦ by
    rw [← D.mem_inNeighborSet_iff, hinSet_cast i]; exact Set.mem_singleton _
  rintro _ ⟨a₀, rfl⟩ t₁ ht₁ hadj_ut
  obtain ⟨j₀, rfl⟩ := exists_succ_of_ne_zero (fun h ↦ hs_out t₁ (hw0 ▸ h ▸ hadj_ut))
  by_cases hW_in : ∃ x ∈ W, D.Adj x (w (Fin.last k))
  · obtain ⟨x₀, hx₀W, hx₀_adj⟩ := hW_in
    have hins_sub : insert t₁ (Set.range w) ⊆ ⋃ v ∈ W, D.outNeighborSet v := by
      intro z hz
      rw [Set.mem_iUnion₂]
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨b, rfl⟩
      · exact ⟨w j₀.succ, mem_spineTailFinset_iff.mpr ⟨j₀, rfl⟩,
          D.mem_outNeighborSet_iff.mpr hadj_ut⟩
      · by_cases hbk : b = Fin.last k
        · exact hbk ▸ ⟨x₀, hx₀W, D.mem_outNeighborSet_iff.mpr hx₀_adj⟩
        · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hbk
          exact ⟨w i'.succ, mem_spineTailFinset_iff.mpr ⟨i', rfl⟩,
            D.mem_outNeighborSet_iff.mpr (hadj_spine i')⟩
    have hins_ncard : (insert t₁ (Set.range w)).ncard = k + 2 := by
      rw [Set.ncard_insert_of_notMem ht₁, Set.ncard_range_of_injective w.injective,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle := Set.ncard_le_ncard hins_sub (Set.toFinite _)
    have hgen := hD.card_biUnion_outNeighborSet_le W
    rw [hins_ncard] at hle
    rw [card_spineTailFinset w] at hgen
    omega
  · have hin_last_sub : ∀ z : V, D.Adj z (w (Fin.last k)) → z ∉ Set.range w := by
      rintro z hz ⟨b, rfl⟩
      by_cases hb0 : b = 0
      · exact hs_out _ (hw0 ▸ hb0 ▸ hz)
      · obtain ⟨i, rfl⟩ := exists_succ_of_ne_zero hb0
        exact hW_in ⟨w i.succ, mem_spineTailFinset_iff.mpr ⟨i, rfl⟩, hz⟩
    obtain ⟨hout_j0_deg, hout_j0_set⟩ := outDegree_eq_two_and_outNeighborSet_eq hD
      (hadj_spine j₀) hadj_ut (fun h ↦ ht₁ ⟨j₀.castSucc, h⟩)
    have hall_deg2_adj_t1 : ∀ v : V, v ≠ w j₀.succ → D.outDegree v = 2 → D.Adj v t₁ := by
      intro v hv_ne hv_deg
      obtain ⟨z, hz1, hz2⟩ := hD.outNeighborSet_inter_nonempty hv_ne.symm hout_j0_deg hv_deg
      have hdz2 : D.Adj v z := D.mem_outNeighborSet_iff.mp hz2
      rw [hout_j0_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
      rcases hz1 with rfl | rfl
      · have hv_in := D.mem_inNeighborSet_iff.mpr hdz2
        rw [hinSet_cast j₀, Set.mem_singleton_iff] at hv_in
        exact False.elim (hv_ne hv_in)
      · exact hdz2
    have hno_other_out : ∀ u ∈ Set.range w, ∀ z : V, z ∉ Set.range w → z ≠ t₁ → ¬ D.Adj u z := by
      rintro _ ⟨b, rfl⟩ z hz_not hzt hbz
      by_cases hb_eq : w b = w j₀.succ
      · have hz_mem := D.mem_outNeighborSet_iff.mpr (hb_eq ▸ hbz)
        rw [hout_j0_set, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
        exact hz_mem.elim (fun h ↦ hz_not ⟨j₀.castSucc, h.symm⟩) hzt
      · obtain ⟨i, rfl⟩ := exists_succ_of_ne_zero (fun h ↦ hs_out z (hw0 ▸ h ▸ hbz))
        obtain ⟨hout_i_deg, hout_i_set⟩ := outDegree_eq_two_and_outNeighborSet_eq hD
          (hadj_spine i) hbz (fun h ↦ hz_not ⟨i.castSucc, h⟩)
        have ht1_adj := hall_deg2_adj_t1 (w i.succ) hb_eq hout_i_deg
        have ht1_mem := D.mem_outNeighborSet_iff.mpr ht1_adj
        rw [hout_i_set, Set.mem_insert_iff, Set.mem_singleton_iff] at ht1_mem
        exact ht1_mem.elim (fun h ↦ ht₁ ⟨i.castSucc, h.symm⟩) hzt.symm
    let F : Finset V := Finset.univ.filter fun x ↦ x ∉ Set.range w
    have hmem_F : ∀ x : V, x ∈ F ↔ x ∉ Set.range w := fun x ↦ by simp [F]
    have ht1_F : t₁ ∈ F := (hmem_F t₁).mpr ht₁
    have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨t₁, ht1_F⟩
    let inF : V → ℕ := fun y ↦ (F.filter fun x ↦ D.Adj x y).card
    have hsum_eq : ∑ x ∈ F, D.outDegree x = ∑ y : V, inF y := by
      have h1 : ∀ x : V, D.outDegree x = ∑ y : V, (if D.Adj x y then 1 else 0) :=
        fun x ↦ by rw [D.outDegree_eq_card_filter x, Finset.card_filter]
      have h2 : ∀ y : V, inF y = ∑ x ∈ F, (if D.Adj x y then 1 else 0) :=
        fun y ↦ by dsimp [inF]; rw [Finset.card_filter]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    let F₂ : Finset V := F.filter fun x ↦ D.outDegree x = 2
    have hF₂_le : F₂.card ≤ inF t₁ := Finset.card_le_card fun x hx ↦ by
      obtain ⟨hxF, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨hxF, hall_deg2_adj_t1 x (fun h ↦ (hmem_F x).mp hxF ⟨j₀.succ, h.symm⟩) hx2⟩
    have hsum_upper : ∑ x ∈ F, D.outDegree x ≤ F.card + inF t₁ := by
      have hpt : ∀ x ∈ F, D.outDegree x ≤ 1 + (if D.outDegree x = 2 then 1 else 0) := by
        intro x _; have := hD.outDegree_le_two x; split_ifs <;> omega
      calc
        ∑ x ∈ F, D.outDegree x
          ≤ ∑ x ∈ F, (1 + if D.outDegree x = 2 then 1 else 0) := Finset.sum_le_sum hpt
        _ = F.card + F₂.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.card_filter]
        _ ≤ F.card + inF t₁ := Nat.add_le_add_left hF₂_le F.card
    have hsum_erase : F.card - 1 ≤ ∑ y ∈ F.erase t₁, inF y := by
      have hinF_pos : ∀ y ∈ F.erase t₁, 1 ≤ inF y := by
        intro y hy
        obtain ⟨hy_ne, hyF⟩ := Finset.mem_erase.mp hy
        have hy_pos : 0 < D.inDegree y := by have := hDin y; omega
        obtain ⟨x, hxy⟩ := D.inDegree_pos_iff.mp hy_pos
        have hx_not : x ∉ Set.range w :=
          fun hxr ↦ hno_other_out x hxr y ((hmem_F y).mp hyF) hy_ne hxy
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨(hmem_F x).mpr hx_not, hxy⟩⟩
      calc
        F.card - 1 = ∑ _ ∈ F.erase t₁, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ht1_F]
        _ ≤ ∑ y ∈ F.erase t₁, inF y := Finset.sum_le_sum hinF_pos
    have hinF_last : 2 ≤ inF (w (Fin.last k)) := by
      have heq_filt :
          (F.filter fun x ↦ D.Adj x (w (Fin.last k))) =
            Finset.univ.filter fun x ↦ D.Adj x (w (Fin.last k)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_F]
        exact ⟨And.right, fun h ↦ ⟨hin_last_sub x h, h⟩⟩
      dsimp [inF]
      rw [heq_filt, ← D.inDegree_eq_card_filter]
      exact hin_last
    have hlast_not_F : w (Fin.last k) ∉ F := (hmem_F _).not.mpr fun h ↦ h ⟨Fin.last k, rfl⟩
    have hsub_univ : ∑ y ∈ insert (w (Fin.last k)) F, inF y ≤ ∑ y : V, inF y :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    rw [Finset.sum_insert hlast_not_F, ← Finset.add_sum_erase _ _ ht1_F] at hsub_univ
    omega

private lemma subcase_exists_two_inDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hD : IsExtremalOrientation G D)
    (hout : D.outDegree s = 0) (hin : D.inDegree s = 1)
    (pred : V → V) (hpred : ∀ v : V, D.Adj (pred v) v)
    (hex2 : ∃ n : ℕ, 2 ≤ D.inDegree (pred^[n] s)) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V)
      (oc : Digraph {x : V | x ∉ Set.range w}),
      w 0 = s ∧ IsF1Spine G k w ∧
      oc.IsOrientationOf (G.induce {x : V | x ∉ Set.range w}) ∧
      (∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
      (∀ x : V, x ≠ w (Fin.last k) → vertexDegree G x = 3 →
        D.outDegree x = 2 ∧
          D.outNeighborSet x = {w (Fin.last k), f1TargetOf k w oc x}) := by
  classical
  obtain ⟨hDval, hDcard⟩ := isExtremalOrientation_iff.mp hD
  obtain ⟨hDor, hDin⟩ := isValidOrientation_iff.mp hDval
  have hs_out : ∀ v : V, ¬ D.Adj s v := D.outDegree_eq_zero_iff.mp hout
  let seq : ℕ → V := fun n ↦ pred^[n] s
  have hseq_adj : ∀ n : ℕ, D.Adj (seq (n + 1)) (seq n) := fun n ↦ by
    change D.Adj (pred^[n + 1] s) (pred^[n] s)
    rw [Function.iterate_succ_apply']
    exact hpred _
  set k := Nat.find hex2
  have hk_spec : 2 ≤ D.inDegree (seq k) := Nat.find_spec hex2
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hks : seq k = s := by simp [seq, show k = 0 by omega]
    rw [hks] at hk_spec
    omega
  have hk_min : ∀ m < k, D.inDegree (seq m) = 1 := fun m hm ↦ by
    have h1 : ¬ 2 ≤ D.inDegree (seq m) := Nat.find_min hex2 hm
    have h2 := hDin (seq m)
    omega
  have hw_inj : Function.Injective (fun i : Fin (k + 1) ↦ seq i.1) := by
    have hshift : ∀ x y : ℕ, x < y → y ≤ k → seq x ≠ seq y := by
      intro x y hxy hyk heq
      have hiter : seq (k - y + x) = seq k := by
        dsimp [seq] at heq ⊢
        rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
          show k - y + y = k by omega]
      have h1 := hk_min (k - y + x) (by omega)
      rw [hiter] at h1; omega
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hshift a.1 b.1 hlt (by omega) hab)
    · exact Fin.ext heq
    · exact False.elim (hshift b.1 a.1 hgt (by omega) hab.symm)
  let w : Fin (k + 1) ↪ V := ⟨fun i ↦ seq i.1, hw_inj⟩
  have hw0 : w 0 = s := rfl
  have hinSet_cast : ∀ i : Fin k, D.inNeighborSet (w i.castSucc) = {w i.succ} := fun i ↦
    inNeighborSet_eq_singleton_of_inDegree_eq_one (hk_min i.1 i.2) (hseq_adj i.1)
  have hin_last : 2 ≤ D.inDegree (w (Fin.last k)) := hk_spec
  have hno_out := no_arc_from_spine_to_outside hD hout hw0 hinSet_cast hin_last
  let R' : Set V := {x : V | x ∉ Set.range w}
  let oc : Digraph R' := D.induce R'
  have hoc_val : IsValidOrientation (G.induce R') oc := by
    refine isValidOrientation_iff.mpr ⟨hDor.induce R', fun z ↦ ?_⟩
    have hz_pos : 0 < D.inDegree z.1 := by have := hDin z.1; omega
    obtain ⟨u, huz⟩ := D.inDegree_pos_iff.mp hz_pos
    exact oc.inDegree_pos_iff.mpr
      ⟨⟨u, fun hur ↦ hno_out u hur z.1 z.2 huz⟩, D.induce_adj.mpr huz⟩
  let W := spineTailFinset w
  obtain ⟨hk1_le_V, hR'_card0⟩ := card_compl_range_emb w
  have hR'_card : Fintype.card R' = Fintype.card V - (k + 1) := hR'_card0
  have hoc_card : totalDominationNumber oc = Fintype.card R' := by
    have hle := totalDominationNumber_le_card oc
    by_contra hne
    have hR'_pos : 1 ≤ Fintype.card R' := by omega
    obtain ⟨S₀, hS₀_tds, hS₀_card⟩ := hoc_val.exists_min_totalDominatingSet
    have hS₀_le : S₀.card ≤ Fintype.card R' - 1 := by omega
    have hcontra_tds : ∀ T : Finset R', IsTotalDominatingSet oc T →
        T.card ≤ Fintype.card R' - 1 →
        (∃ u ∈ W ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩,
          D.Adj u (w (Fin.last k))) → False := by
      intro T hT_tds hT_le ⟨u_last, hu_mem, hu_adj⟩
      let S : Finset V := W ∪ T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS_tds : IsTotalDominatingSet D S := isTotalDominatingSet_iff.mpr fun v ↦ by
        by_cases hvr : v ∈ Set.range w
        · obtain ⟨a, rfl⟩ := hvr
          by_cases hak : a = Fin.last k
          · exact hak ▸ ⟨u_last, hu_mem, hu_adj⟩
          · obtain ⟨i', rfl⟩ := exists_castSucc_of_ne_last hak
            have hw_mem : w i'.succ ∈ S :=
              Finset.mem_union_left _ (mem_spineTailFinset_iff.mpr ⟨i', rfl⟩)
            refine ⟨w i'.succ, hw_mem, ?_⟩
            rw [← D.mem_inNeighborSet_iff, hinSet_cast i']
            exact Set.mem_singleton _
        · obtain ⟨u, huT, huv⟩ := isTotalDominatingSet_iff.mp hT_tds ⟨v, hvr⟩
          exact ⟨u.1, Finset.mem_union_right _ (Finset.mem_map_of_mem _ huT), D.induce_adj.mp huv⟩
      have h1 := Finset.card_union_le W (T.map ⟨Subtype.val, Subtype.val_injective⟩)
      rw [card_spineTailFinset w, Finset.card_map] at h1
      change S.card ≤ k + T.card at h1
      have hdom_le := totalDominationNumber_le_of_isTotalDominatingSet hS_tds
      rw [hDcard] at hdom_le
      omega
    by_cases hW_in : ∃ u ∈ W, D.Adj u (w (Fin.last k))
    · obtain ⟨u₀, hu₀W, hu₀_adj⟩ := hW_in
      exact hcontra_tds S₀ hS₀_tds hS₀_le ⟨u₀, Finset.mem_union_left _ hu₀W, hu₀_adj⟩
    · have hin_last_R' : ∀ z : V, D.Adj z (w (Fin.last k)) → z ∈ R' := by
        rintro z hz ⟨b, rfl⟩
        by_cases hb0 : b = 0
        · exact hs_out _ (hw0 ▸ hb0 ▸ hz)
        · obtain ⟨i, rfl⟩ := exists_succ_of_ne_zero hb0
          exact hW_in ⟨w i.succ, mem_spineTailFinset_iff.mpr ⟨i, rfl⟩, hz⟩
      have hA_ncard : {z : R' | D.Adj z.1 (w (Fin.last k))}.ncard = D.inDegree (w (Fin.last k)) :=
        ncard_subtype_inNeighbor_eq hin_last_R'
      obtain ⟨_, S₁, hS₀_sub, hS₁_card, a, haS₁, haA⟩ :=
        exists_superset_card_pred_and_mem hS₀_le (hA_ncard.symm ▸ hin_last)
      exact hcontra_tds S₁ (hS₀_tds.mono hS₀_sub) (le_of_eq hS₁_card)
        ⟨a.1, Finset.mem_union_right _ (Finset.mem_map_of_mem _ haS₁), haA⟩
  have hdeg_last : 2 ≤ vertexDegree G (w (Fin.last k)) := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor (w (Fin.last k)); omega
  obtain ⟨oc', hspine, hoc_or, hoc_deg, hdeg3⟩ := spine_and_deg3_of_no_arc_out hD hout hin
    hk_pos hw0 hdeg_last hinSet_cast hno_out (hoc_card.trans Nat.card_eq_fintype_card.symm)
  exact ⟨k, w, oc', hw0, hspine, hoc_or, hoc_deg, hdeg3⟩

/-! ### 5. Main Exported Necessity Theorems for Zero-Outdegree Sinks -/

/-- **Zero-outdegree, indegree-one spine construction** (Section 3, pp. 5–7, Figures 2–5):
if a connected finite simple graph `G` admits an extremal orientation `D` with a vertex `s`
satisfying `D.outDegree s = 0` and `D.inDegree s = 1`, then `G` admits an $\mathcal{F}_1$-spine
`w : Fin (k + 1) ↪ V` starting at `w 0 = s` and a cyclic orientation `oc` of
`G.induce {x : V | x ∉ Set.range w}` such that every degree-$3$ vertex `x ≠ w (Fin.last k)` has
`D.outDegree x = 2` and `D.outNeighborSet x = {w (Fin.last k), f1TargetOf k w oc x}`. -/
theorem exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D)
    (hout : D.outDegree s = 0) (hin : D.inDegree s = 1) :
    ∃ (k : ℕ) (w : Fin (k + 1) ↪ V)
      (oc : Digraph {x : V | x ∉ Set.range w}),
      w 0 = s ∧ IsF1Spine G k w ∧
      oc.IsOrientationOf (G.induce {x : V | x ∉ Set.range w}) ∧
      (∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) ∧
      (∀ x : V, x ≠ w (Fin.last k) → vertexDegree G x = 3 →
        D.outDegree x = 2 ∧
          D.outNeighborSet x = {w (Fin.last k), f1TargetOf k w oc x}) := by
  classical
  have hex_in : ∀ v : V, ∃ u : V, D.Adj u v := fun v ↦
    D.inDegree_pos_iff.mp (by have := hD.one_le_inDegree v; omega)
  let pred : V → V := fun v ↦ (hex_in v).choose
  have hpred : ∀ v : V, D.Adj (pred v) v := fun v ↦ (hex_in v).choose_spec
  by_cases hex2 : ∃ n : ℕ, 2 ≤ D.inDegree (pred^[n] s)
  · exact subcase_exists_two_inDegree hD hout hin pred hpred hex2
  · have hin_one : ∀ n : ℕ, D.inDegree (pred^[n] s) = 1 := fun n ↦ by
      have := hD.one_le_inDegree (pred^[n] s)
      have : ¬ 2 ≤ D.inDegree (pred^[n] s) := fun h ↦ hex2 ⟨n, h⟩
      omega
    have hseq_adj : ∀ n : ℕ, D.Adj (pred^[n + 1] s) (pred^[n] s) := fun n ↦ by
      rw [Function.iterate_succ_apply']; exact hpred _
    exact subcase_all_inDegree_one hconn hD hout hin (fun n ↦ pred^[n] s) rfl hseq_adj hin_one

/-- **Combined zero-outdegree necessity** (Section 3, p. 7):
if a connected finite simple graph `G` admits an extremal orientation `D` with a vertex `s`
satisfying `D.outDegree s = 0`, then `G ∈ InFamilyF1 ∨ G ∈ InFamilyF2`. -/
theorem inFamilyF1_or_inFamilyF2_of_isExtremalOrientation_outDegree_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Digraph V} {s : V}
    (hconn : G.Connected) (hD : IsExtremalOrientation G D) (hout : D.outDegree s = 0) :
    InFamilyF1 G ∨ InFamilyF2 G := by
  have hge1 := hD.one_le_inDegree s
  by_cases hin1 : D.inDegree s = 1
  · obtain ⟨k, w, _, _, hspine, _⟩ :=
      exists_f1Spine_of_isExtremalOrientation_outDegree_zero_inDegree_one hconn hD hout hin1
    exact Or.inl (inFamilyF1_iff.mpr ⟨hconn, k, w, hspine⟩)
  · exact Or.inr
      (inFamilyF2_of_isExtremalOrientation_outDegree_zero_two_le_inDegree
        hconn hD hout (by omega)).1

end IndegreeOneCase

end Papers.arxiv_2411_04560
