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

/-!
# Sufficiency of Graph Families $\mathcal{F}_1$, $\mathcal{F}_2$, and $\mathcal{F}_3$

This module establishes the sufficiency direction of the main characterization theorem of
Blázsik and Nagy (`arXiv:2411.04560v1`): every finite simple graph belonging to
$\mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3$ lies in class $\mathcal{C}$, admits an
extremal orientation, and satisfies $\DOM_t(G) = |V(G)| - 1$.

1. **Inclusion $\mathcal{F} \subseteq \mathcal{F}_1$ (`InFamilyF.inFamilyF1`)**:
   the cycle-with-pendant-path family $\mathcal{F}$ of Anderson, Dravec, Johnston, and Kuenzel is
   contained in $\mathcal{F}_1$.
2. **Standard spine orientations and family $\mathcal{F}_1$
   (`IsF1Spine.exists_standard_extremal_orientation`, `InFamilyF1.inClassC`,
   `InFamilyF1.exists_isExtremalOrientation`,
   `InFamilyF1.upperOrientableTotalDomNumber_eq_card_sub_one`)**:
   every spine $s = w_0, w_1, \dots, w_k$ of a graph in $\mathcal{F}_1$ admits a canonical
   extremal orientation with $d_+^D(w_0) = 0$ and $d_-^D(w_0) = 1$.
3. **Family $\mathcal{F}_2$ (`InFamilyF2.inClassC`, `InFamilyF2.exists_isExtremalOrientation`,
   `InFamilyF2.upperOrientableTotalDomNumber_eq_card_sub_one`)**:
   orienting $G - s$ cyclically and directing all edges incident with $s$ into $s$ yields an
   extremal orientation of any $G \in \mathcal{F}_2$.
4. **Family $\mathcal{F}_3$ and combined sufficiency (`InFamilyF3.inClassC`,
   `InFamilyF3.exists_isExtremalOrientation`,
   `InFamilyF3.upperOrientableTotalDomNumber_eq_card_sub_one`,
   `upperOrientableTotalDomNumber_eq_card_sub_one_of_families`)**:
   extending a standard extremal orientation of $R \in \mathcal{F}_1$ by $1$ or $2$ outgoing arcs
   from $w_0$ yields an extremal orientation of $G \in \mathcal{F}_3$.

## Main declarations

- `Papers.arxiv_2411_04560.InFamilyF.inFamilyF1`
- `Papers.arxiv_2411_04560.IsF1Spine.exists_standard_extremal_orientation`,
  `Papers.arxiv_2411_04560.InFamilyF1.inClassC`,
  `Papers.arxiv_2411_04560.InFamilyF1.exists_isExtremalOrientation`,
  `Papers.arxiv_2411_04560.InFamilyF1.upperOrientableTotalDomNumber_eq_card_sub_one`
- `Papers.arxiv_2411_04560.InFamilyF2.inClassC`,
  `Papers.arxiv_2411_04560.InFamilyF2.exists_isExtremalOrientation`,
  `Papers.arxiv_2411_04560.InFamilyF2.upperOrientableTotalDomNumber_eq_card_sub_one`
- `Papers.arxiv_2411_04560.InFamilyF3.inClassC`,
  `Papers.arxiv_2411_04560.InFamilyF3.exists_isExtremalOrientation`,
  `Papers.arxiv_2411_04560.InFamilyF3.upperOrientableTotalDomNumber_eq_card_sub_one`,
  `Papers.arxiv_2411_04560.upperOrientableTotalDomNumber_eq_card_sub_one_of_families`

## Source correspondence

- `orientable_total_dom_ZLB_LVN.tex` (`arXiv:2411.04560v1`):
  - Section 1 (p. 2): $\mathcal{F} \subseteq \mathcal{F}_1$ and Theorem `t:main` (sufficiency).
  - Section 3 (pp. 4–9, Figures 1–5 and 7): constructions of extremal orientations for
    $\mathcal{F}_2$, $\mathcal{F}_1$, and $\mathcal{F}_3$.

## Formalization notes

None (uses the consistent cycle-orientation formulation `InFamilyF3` from Section 3; see
`Defs.lean` for discussion of `InFamilyF3Literal`).
-/

public section

namespace Papers.arxiv_2411_04560

open Finset SimpleGraph

/-! ### 1. Inclusion $\mathcal{F} \subseteq \mathcal{F}_1$ -/

/-- Every graph in the cycle-with-pendant-path family $\mathcal{F}$ belongs to $\mathcal{F}_1$. -/
theorem InFamilyF.inFamilyF1 {V : Type*} {G : SimpleGraph V} (hG : InFamilyF G) :
    InFamilyF1 G := by
  obtain ⟨hconn, k, w, hsp, _, _⟩ := inFamilyF_iff.mp hG
  exact inFamilyF1_iff.mpr ⟨hconn, k, w, hsp⟩

/-! ### 2. Standard Spine Orientations and Family $\mathcal{F}_1$ -/

section FamilyF1

/-- Standard orientation of a graph `R` equipped with an `IsF1Spine R k w` and an orientation `oc`
of `R.induce {x | x ∉ Set.range w}`: spine edges are directed `w i.succ → w i.castSucc`, cycle
edges follow `oc`, and all non-spine-predecessor edges incident with `w (Fin.last k)` are directed
into `w (Fin.last k)`. -/
private def stdSpineDigraph {V : Type*} (R : SimpleGraph V) (k : ℕ) (w : Fin (k + 1) ↪ V)
    (oc : Digraph {x : V | x ∉ Set.range w}) : Digraph V where
  Adj x y :=
    (∃ i : Fin k, x = w i.succ ∧ y = w i.castSucc) ∨
    (∃ (hx : x ∉ Set.range w) (hy : y ∉ Set.range w), oc.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
    (∃ _ : 1 ≤ k, y = w (Fin.last k) ∧ R.Adj x (w (Fin.last k)) ∧
      x ≠ w ⟨k - 1, by omega⟩)

@[simp]
private lemma stdSpineDigraph_adj {V : Type*} {R : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V}
    {oc : Digraph {x : V | x ∉ Set.range w}} {x y : V} :
    (stdSpineDigraph R k w oc).Adj x y ↔
      (∃ i : Fin k, x = w i.succ ∧ y = w i.castSucc) ∨
      (∃ (hx : x ∉ Set.range w) (hy : y ∉ Set.range w), oc.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (∃ _ : 1 ≤ k, y = w (Fin.last k) ∧ R.Adj x (w (Fin.last k)) ∧
        x ≠ w ⟨k - 1, by omega⟩) :=
  Iff.rfl

private lemma stdSpineDigraph_isOrientationOf {V : Type*} {R : SimpleGraph V} {k : ℕ}
    {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}}
    (hsp : IsF1Spine R k w)
    (hoc_or : oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w})) :
    (stdSpineDigraph R k w oc).IsOrientationOf R := by
  obtain ⟨hk, _, _, hpath, hedges, _⟩ := isF1Spine_iff.mp hsp
  have hlast_succ : w (⟨k - 1, by omega⟩ : Fin k).succ = w (Fin.last k) := by
    congr 1; ext; simp only [Fin.val_succ, Fin.val_last]; omega
  refine ⟨?_, ?_⟩
  · intro x y hxy hyx
    rw [stdSpineDigraph_adj] at hxy hyx
    rcases hxy with ⟨i, rfl, rfl⟩ | ⟨hx, _, hxy_oc⟩ | ⟨_, rfl, hxy_R, hx_ne⟩
    · rcases hyx with ⟨j, hj1, hj2⟩ | ⟨_, hx_out, _⟩ | ⟨_, hx_last, _, hy_ne⟩
      · have h1 := Fin.ext_iff.mp (w.injective hj1)
        have h2 := Fin.ext_iff.mp (w.injective hj2)
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      · exact hx_out ⟨i.succ, rfl⟩
      · have hlast := Fin.ext_iff.mp (w.injective hx_last)
        simp only [Fin.val_succ, Fin.val_last] at hlast
        exact hy_ne (congrArg w (Fin.ext (by simp only [Fin.val_castSucc]; omega)))
    · rcases hyx with ⟨j, _, hj2⟩ | ⟨_, _, hyx_oc⟩ | ⟨_, hx_last, _, _⟩
      · exact hx ⟨j.castSucc, hj2.symm⟩
      · exact hoc_or.1 hxy_oc hyx_oc
      · exact hx ⟨Fin.last k, hx_last.symm⟩
    · rcases hyx with ⟨j, hj1, rfl⟩ | ⟨hy_out, _, _⟩ | ⟨_, hx_last, _, _⟩
      · have hlast := Fin.ext_iff.mp (w.injective hj1)
        simp only [Fin.val_last, Fin.val_succ] at hlast
        exact hx_ne (congrArg w (Fin.ext (by simp only [Fin.val_castSucc]; omega)))
      · exact hy_out ⟨Fin.last k, rfl⟩
      · exact R.irrefl (hx_last ▸ hxy_R)
  · ext x y
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, stdSpineDigraph_adj]
    refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
    · rcases hor with
        (⟨i, rfl, rfl⟩ | ⟨_, _, h⟩ | ⟨_, rfl, h, _⟩) |
        (⟨i, rfl, rfl⟩ | ⟨_, _, h⟩ | ⟨_, rfl, h, _⟩)
      exacts [(hpath i).symm, hoc_or.adj_of_adj h, h, hpath i, (hoc_or.adj_of_adj h).symm, h.symm]
    · by_cases hx : x ∈ Set.range w
      · rcases hedges x hx y hxy with rfl | rfl | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · by_cases hy_pred : y = w ⟨k - 1, by omega⟩
          · exact Or.inl (Or.inl ⟨⟨k - 1, by omega⟩, hlast_succ.symm, hy_pred⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨hk, rfl, hxy.symm, hy_pred⟩))
        · by_cases hx_pred : x = w ⟨k - 1, by omega⟩
          · exact Or.inr (Or.inl ⟨⟨k - 1, by omega⟩, hlast_succ.symm, hx_pred⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hk, rfl, hxy, hx_pred⟩))
        · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
        · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
      · by_cases hy : y ∈ Set.range w
        · rcases hedges y hy x hxy.symm with rfl | rfl | ⟨i, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact Or.inl (Or.inr (Or.inr ⟨hk, rfl, hxy, fun h ↦ hx ⟨_, h.symm⟩⟩))
          · exact False.elim (hx ⟨Fin.last k, rfl⟩)
          · exact False.elim (hx ⟨i.succ, rfl⟩)
          · exact False.elim (hx ⟨i.castSucc, rfl⟩)
        · rcases hoc_or.adj_or_adj_of_adj
            (show (R.induce {z : V | z ∉ Set.range w}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h1 | h2
          · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, h1⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h2⟩))

private lemma stdSpineDigraph_inNeighborSet_castSucc {V : Type*} {R : SimpleGraph V} {k : ℕ}
    {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}} (i : Fin k) :
    (stdSpineDigraph R k w oc).inNeighborSet (w i.castSucc) = {w i.succ} := by
  ext x
  simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    stdSpineDigraph_adj]
  refine ⟨?_, fun h ↦ h ▸ Or.inl ⟨i, rfl, rfl⟩⟩
  rintro (⟨j, rfl, hj⟩ | ⟨_, hy, _⟩ | ⟨_, hy, _, _⟩)
  · exact congrArg (fun m : Fin k ↦ w m.succ) (Fin.castSucc_injective k (w.injective hj)).symm
  · exact False.elim (hy ⟨i.castSucc, rfl⟩)
  · have hval := Fin.ext_iff.mp (w.injective hy)
    simp only [Fin.val_castSucc, Fin.val_last] at hval; omega

private lemma stdSpineDigraph_inNeighborSet_f1TargetOf {V : Type*} {R : SimpleGraph V} {k : ℕ}
    {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}}
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1)
    {u : V} (hu0 : u ≠ w 0) :
    f1TargetOf k w oc u ≠ w (Fin.last k) ∧
      (stdSpineDigraph R k w oc).inNeighborSet (f1TargetOf k w oc u) = {u} := by
  classical
  by_cases hu : u ∈ Set.range w
  · obtain ⟨j, rfl⟩ := hu
    have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hu0 (congrArg w (Fin.ext h))
    rw [f1TargetOf_apply_spine k w oc j hj0]
    let i : Fin k := ⟨j.1 - 1, by omega⟩
    have hsucc : i.succ = j := Fin.ext (by simp only [Fin.val_succ, i]; omega)
    change w i.castSucc ≠ w (Fin.last k) ∧
      (stdSpineDigraph R k w oc).inNeighborSet (w i.castSucc) = {w j}
    refine ⟨fun hlast ↦ ne_of_lt i.2 (Fin.ext_iff.mp (w.injective hlast)), ?_⟩
    rw [stdSpineDigraph_inNeighborSet_castSucc, hsucc]
  · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨u, hu⟩).2
    rw [f1TargetOf_apply_outside hu hy]
    have huy : oc.Adj ⟨u, hu⟩ y := oc.mem_outNeighborSet_iff.mp (hy ▸ Set.mem_singleton y)
    obtain ⟨u', hu'⟩ := Set.ncard_eq_one.mp (hoc_deg y).1
    have hin_y : oc.inNeighborSet y = {⟨u, hu⟩} := by
      have hmem : (⟨u, hu⟩ : {z : V | z ∉ Set.range w}) ∈ oc.inNeighborSet y := huy
      rw [hu', Set.mem_singleton_iff] at hmem; exact hmem ▸ hu'
    refine ⟨fun hlast ↦ y.2 ⟨Fin.last k, hlast.symm⟩, ?_⟩
    ext x
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      stdSpineDigraph_adj]
    refine ⟨?_, fun hx ↦ hx ▸ Or.inr (Or.inl ⟨hu, y.2, huy⟩)⟩
    rintro (⟨i, _, hi⟩ | ⟨hx, hy', hxy⟩ | ⟨_, hy', _, _⟩)
    · exact False.elim (y.2 ⟨i.castSucc, hi.symm⟩)
    · have hmem : (⟨x, hx⟩ : {z : V | z ∉ Set.range w}) ∈ oc.inNeighborSet y :=
        (Subtype.ext rfl : (⟨y.1, hy'⟩ : {z : V | z ∉ Set.range w}) = y) ▸ hxy
      rw [hin_y, Set.mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · exact False.elim (y.2 ⟨Fin.last k, hy'.symm⟩)

private lemma stdSpineDigraph_exists_f1TargetOf_eq {V : Type*} {k : ℕ}
    {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}}
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1)
    {z : V} (hz_last : z ≠ w (Fin.last k)) :
    ∃ u : V, u ≠ w 0 ∧ f1TargetOf k w oc u = z := by
  classical
  by_cases hz : z ∈ Set.range w
  · obtain ⟨j, rfl⟩ := hz
    have hj_lt : j.1 < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.2)
      (Fin.val_ne_of_ne fun h ↦ hz_last (congrArg w h))
    let j' : Fin (k + 1) := ⟨j.1 + 1, by omega⟩
    refine ⟨w j', fun h0 ↦ by have := Fin.ext_iff.mp (w.injective h0); simp [j'] at this, ?_⟩
    rw [f1TargetOf_apply_spine k w oc j' (by simp [j'])]; congr 1
  · obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp (hoc_deg ⟨z, hz⟩).1
    have huz : oc.Adj u ⟨z, hz⟩ := oc.mem_inNeighborSet_iff.mp (hu ▸ Set.mem_singleton u)
    obtain ⟨z', hz'⟩ := Set.ncard_eq_one.mp (hoc_deg u).2
    have hout : oc.outNeighborSet u = {⟨z, hz⟩} := by
      have hmem : (⟨z, hz⟩ : {x : V | x ∉ Set.range w}) ∈ oc.outNeighborSet u := huz
      rw [hz', Set.mem_singleton_iff] at hmem; exact hmem ▸ hz'
    exact ⟨u.1, fun h0 ↦ u.2 ⟨0, h0.symm⟩, f1TargetOf_apply_outside u.2 hout⟩

private lemma stdSpineDigraph_properties {V : Type*} [Fintype V] [Nonempty V]
    {R : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V}
    {oc : Digraph {x : V | x ∉ Set.range w}} (hsp : IsF1Spine R k w)
    (hoc_or : oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}))
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) :
    let D := stdSpineDigraph R k w oc
    IsExtremalOrientation R D ∧ D.outDegree (w 0) = 0 ∧ D.inDegree (w 0) = 1 ∧
      (∀ v : V, ∃ u : V, u ≠ w 0 ∧ D.Adj u v) := by
  classical
  intro D
  have hDor : D.IsOrientationOf R := stdSpineDigraph_isOrientationOf hsp hoc_or
  obtain ⟨hk, hdeg0, hdeg_last, _, _, _⟩ := isF1Spine_iff.mp hsp
  have hin0 : D.inDegree (w 0) = 1 := by
    have h0 : w (⟨0, hk⟩ : Fin k).castSucc = w 0 := rfl
    rw [D.inDegree_def, ← h0, stdSpineDigraph_inNeighborSet_castSucc, Set.ncard_singleton]
  have hout0 : D.outDegree (w 0) = 0 := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor (w 0)
    rw [hin0, hdeg0] at hsum; omega
  have hout_last_set : D.outNeighborSet (w (Fin.last k)) = {w ⟨k - 1, by omega⟩} := by
    ext y
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      stdSpineDigraph_adj, D]
    refine ⟨?_, fun hy ↦ hy ▸ Or.inl ⟨⟨k - 1, by omega⟩,
      congrArg w (Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)), rfl⟩⟩
    rintro (⟨i, hi, rfl⟩ | ⟨hout, _, _⟩ | ⟨_, rfl, hadj, _⟩)
    · have hval := Fin.ext_iff.mp (w.injective hi)
      simp only [Fin.val_last, Fin.val_succ] at hval
      exact congrArg w (Fin.ext (by simp only [Fin.val_castSucc]; omega))
    · exact False.elim (hout ⟨Fin.last k, rfl⟩)
    · exact False.elim (R.irrefl hadj)
  have hout_last : D.outDegree (w (Fin.last k)) = 1 := by
    rw [D.outDegree_def, hout_last_set, Set.ncard_singleton]
  have hin_last : 1 ≤ D.inDegree (w (Fin.last k)) := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor (w (Fin.last k))
    rw [hout_last] at hsum; omega
  have hDval : IsValidOrientation R D := by
    refine isValidOrientation_iff.mpr ⟨hDor, fun v ↦ ?_⟩
    by_cases hv : v = w (Fin.last k)
    · exact hv ▸ hin_last
    · obtain ⟨u, hu0, htar⟩ := stdSpineDigraph_exists_f1TargetOf_eq hoc_deg hv
      rw [← htar, D.inDegree_def, (stdSpineDigraph_inNeighborSet_f1TargetOf hoc_deg hu0).2,
        Set.ncard_singleton]
  have hdom_no0 : ∀ v : V, ∃ u : V, u ≠ w 0 ∧ D.Adj u v := by
    intro v
    have hv_pos : 0 < D.inDegree v := by have := (isValidOrientation_iff.mp hDval).2 v; omega
    obtain ⟨u, huv⟩ := D.inDegree_pos_iff.mp hv_pos
    exact ⟨u, fun h ↦ D.outDegree_eq_zero_iff.mp hout0 v (h ▸ huv), huv⟩
  have htds_erase : IsTotalDominatingSet D (Finset.univ.erase (w 0)) :=
    isTotalDominatingSet_iff.mpr fun v ↦ by
      obtain ⟨u, hu0, huv⟩ := hdom_no0 v
      exact ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩, huv⟩
  have hcard_erase : (Finset.univ.erase (w 0)).card = Fintype.card V - 1 :=
    Nat.add_right_cancel ((Finset.card_erase_add_one (Finset.mem_univ (w 0))).trans
      (Finset.card_univ.trans (Nat.sub_add_cancel Fintype.card_pos).symm))
  have hdom : totalDominationNumber D = Fintype.card V - 1 := by
    apply le_antisymm (hcard_erase ▸ totalDominationNumber_le_of_isTotalDominatingSet htds_erase)
    rw [le_totalDominationNumber_iff ⟨_, htds_erase⟩]
    intro S hS
    refine hcard_erase ▸ Finset.card_le_card fun u hu ↦ ?_
    exact hS.mem_of_inNeighborSet_eq_singleton
      (stdSpineDigraph_inNeighborSet_f1TargetOf hoc_deg (Finset.mem_erase.mp hu).1).2
  exact ⟨isExtremalOrientation_iff.mpr ⟨hDval, hdom⟩, hout0, hin0, hdom_no0⟩

private lemma stdSpineDigraph_vertexDegree_eq_three_of_adj_last {V : Type*} [Finite V]
    {R : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}}
    (hsp : IsF1Spine R k w) (hoc_or : oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}))
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1)
    {x : V} (hxl : (stdSpineDigraph R k w oc).Adj x (w (Fin.last k))) :
    x ≠ w (Fin.last k) ∧ vertexDegree R x = 3 := by
  classical
  cases nonempty_fintype V
  have : Nonempty V := ⟨x⟩
  set D := stdSpineDigraph R k w oc
  have hDor : D.IsOrientationOf R := stdSpineDigraph_isOrientationOf hsp hoc_or
  obtain ⟨_, hout0, _, _⟩ := stdSpineDigraph_properties hsp hoc_or hoc_deg
  have hx_last : x ≠ w (Fin.last k) := hDor.isLoopless.ne_of_adj hxl
  have hx0 : x ≠ w 0 := fun h0 ↦ D.outDegree_eq_zero_iff.mp hout0 (w (Fin.last k)) (h0 ▸ hxl)
  obtain ⟨htar_ne, htar_in⟩ := stdSpineDigraph_inNeighborSet_f1TargetOf (R := R) hoc_deg hx0
  have hout_x : D.outNeighborSet x = {f1TargetOf k w oc x, w (Fin.last k)} := by
    ext y
    simp only [Digraph.outNeighborSet_def, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hy : y = w (Fin.last k)
    · subst hy; exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hxl⟩
    · refine ⟨fun hxy ↦ Or.inl ?_, ?_⟩
      · obtain ⟨u, hu0, htar⟩ := stdSpineDigraph_exists_f1TargetOf_eq hoc_deg hy
        rw [← htar] at hxy ⊢
        have hmem : x ∈ D.inNeighborSet (f1TargetOf k w oc u) := hxy
        rw [(stdSpineDigraph_inNeighborSet_f1TargetOf hoc_deg hu0).2,
          Set.mem_singleton_iff] at hmem
        rw [hmem]
      · rintro (rfl | rfl)
        · exact D.mem_inNeighborSet_iff.mp (htar_in ▸ Set.mem_singleton x)
        · exact False.elim (hy rfl)
  have hout_deg : D.outDegree x = 2 := by rw [D.outDegree_def, hout_x, Set.ncard_pair htar_ne]
  have hin_deg : D.inDegree x = 1 := by
    obtain ⟨u, hu0, htar⟩ := stdSpineDigraph_exists_f1TargetOf_eq hoc_deg hx_last
    rw [← htar, D.inDegree_def, (stdSpineDigraph_inNeighborSet_f1TargetOf hoc_deg hu0).2,
      Set.ncard_singleton]
  have hsum := isOrientationOf_outDegree_add_inDegree hDor x
  rw [hout_deg, hin_deg] at hsum
  exact ⟨hx_last, hsum.symm⟩

/-- Every spine $s = w_0, w_1, \dots, w_k$ of a connected finite simple graph $G$ admits a
standard extremal orientation $D$ satisfying $d_+^D(w_0) = 0$ and $d_-^D(w_0) = 1$. -/
theorem IsF1Spine.exists_standard_extremal_orientation {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} {w : Fin (k + 1) ↪ V}
    (hconn : G.Connected) (hsp : IsF1Spine G k w) :
    ∃ D : Digraph V,
      IsExtremalOrientation G D ∧ D.outDegree (w 0) = 0 ∧ D.inDegree (w 0) = 1 := by
  classical
  have : Nonempty V := hconn.nonempty
  have hcyc : IsDisjointUnionOfCycles (G.induce {x : V | x ∉ Set.range w}) :=
    (isF1Spine_iff.mp hsp).2.2.2.2.2
  obtain ⟨oc, hoc_or, hoc_deg'⟩ := hcyc.exists_cyclic_orientation
  have hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1 := fun z ↦ by
    rw [← oc.inDegree_def, ← oc.outDegree_def]; exact hoc_deg' z
  obtain ⟨hext, hout0, hin0, _⟩ := stdSpineDigraph_properties hsp hoc_or hoc_deg
  exact ⟨stdSpineDigraph G k w oc, hext, hout0, hin0⟩

/-- Every finite graph in $\mathcal{F}_1$ admits an extremal orientation. -/
theorem InFamilyF1.exists_isExtremalOrientation {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF1 G) : ∃ D : Digraph V, IsExtremalOrientation G D := by
  obtain ⟨hconn, k, w, hsp⟩ := inFamilyF1_iff.mp hG
  obtain ⟨D, hD, _, _⟩ := hsp.exists_standard_extremal_orientation hconn
  exact ⟨D, hD⟩

/-- Every finite graph in $\mathcal{F}_1$ belongs to class $\mathcal{C}$. -/
theorem InFamilyF1.inClassC {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF1 G) : InClassC G := by
  obtain ⟨D, hD⟩ := hG.exists_isExtremalOrientation
  exact inClassC_iff.mpr ⟨D, (isExtremalOrientation_iff.mp hD).1⟩

/-- Every finite graph $G \in \mathcal{F}_1$ satisfies $\DOM_t(G) = |V(G)| - 1$. -/
theorem InFamilyF1.upperOrientableTotalDomNumber_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : InFamilyF1 G) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 := by
  have : Nonempty V := (inFamilyF1_iff.mp hG).1.nonempty
  exact (upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal hG.inClassC).mpr
    hG.exists_isExtremalOrientation

end FamilyF1

/-! ### 3. Family $\mathcal{F}_2$ -/

section FamilyF2

/-- Every finite graph in $\mathcal{F}_2$ admits an extremal orientation. -/
theorem InFamilyF2.exists_isExtremalOrientation {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF2 G) : ∃ D : Digraph V, IsExtremalOrientation G D := by
  classical
  obtain ⟨_, s, hdegs, _, hcyc⟩ := inFamilyF2_iff.mp hG
  obtain ⟨oc, hoc_or, hoc_deg⟩ := hcyc.exists_cyclic_orientation
  let D : Digraph V :=
    { Adj := fun x y ↦
        (∃ (hx : x ≠ s) (hy : y ≠ s), oc.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨ (y = s ∧ G.Adj x s) }
  have hDor : D.IsOrientationOf G := by
    refine ⟨?_, ?_⟩
    · intro x y hxy hyx
      rcases hxy with ⟨hx, _, hxy_oc⟩ | ⟨rfl, hxs⟩
      · rcases hyx with ⟨_, _, hyx_oc⟩ | ⟨rfl, _⟩
        exacts [hoc_or.1 hxy_oc hyx_oc, hx rfl]
      · rcases hyx with ⟨hs, _, _⟩ | ⟨rfl, _⟩
        exacts [hs rfl, G.irrefl hxs]
    · ext x y
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun hxy ↦ ⟨hxy.ne, ?_⟩⟩
      · rcases hor with (⟨_, _, h⟩ | ⟨rfl, h⟩) | (⟨_, _, h⟩ | ⟨rfl, h⟩)
        exacts [hoc_or.adj_of_adj h, h, (hoc_or.adj_of_adj h).symm, h.symm]
      · by_cases hx : x = s
        · exact Or.inr (Or.inr ⟨hx, hx ▸ hxy.symm⟩)
        · by_cases hy : y = s
          · exact Or.inl (Or.inr ⟨hy, hy ▸ hxy⟩)
          · rcases hoc_or.adj_or_adj_of_adj
              (show (G.induce {v : V | v ≠ s}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) with h1 | h2
            · exact Or.inl (Or.inl ⟨hx, hy, h1⟩)
            · exact Or.inr (Or.inl ⟨hy, hx, h2⟩)
  have hout_s : D.outDegree s = 0 := by
    rw [D.outDegree_eq_zero_iff]
    rintro y (⟨hs, _, _⟩ | ⟨rfl, hss⟩); exacts [hs rfl, G.irrefl hss]
  have hin_s : 2 ≤ D.inDegree s := by
    have hsum := isOrientationOf_outDegree_add_inDegree hDor s
    rw [hout_s] at hsum; omega
  have hin_other_set : ∀ {y : V} (hy : y ≠ s) {u : {v : V | v ≠ s}},
      oc.inNeighborSet ⟨y, hy⟩ = {u} → D.inNeighborSet y = {u.1} := by
    intro y hy u hu
    ext x
    simp only [Digraph.inNeighborSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, D]
    refine ⟨?_, fun hx ↦ hx ▸ Or.inl ⟨u.2, hy, oc.mem_inNeighborSet_iff.mp (hu ▸ rfl)⟩⟩
    rintro (⟨hx, _, hxy⟩ | ⟨rfl, _⟩)
    · have hmem : (⟨x, hx⟩ : {v : V | v ≠ s}) ∈ oc.inNeighborSet ⟨y, hy⟩ := hxy
      rw [hu, Set.mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · exact False.elim (hy rfl)
  have hDval : IsValidOrientation G D := by
    refine isValidOrientation_iff.mpr ⟨hDor, fun v ↦ ?_⟩
    by_cases hv : v = s
    · subst hv; omega
    · obtain ⟨u, hu⟩ := inDegree_eq_one_iff_exists_unique_inNeighbor.mp (hoc_deg ⟨v, hv⟩).1
      rw [D.inDegree_def, hin_other_set hv hu, Set.ncard_singleton]
  have htds_erase : IsTotalDominatingSet D (Finset.univ.erase s) :=
    isTotalDominatingSet_iff.mpr fun v ↦ by
      have hv_pos : 0 < D.inDegree v := by have := (isValidOrientation_iff.mp hDval).2 v; omega
      obtain ⟨u, huv⟩ := D.inDegree_pos_iff.mp hv_pos
      exact ⟨u, Finset.mem_erase.mpr
        ⟨fun h ↦ D.outDegree_eq_zero_iff.mp hout_s v (h ▸ huv), Finset.mem_univ u⟩, huv⟩
  have hcard_erase : (Finset.univ.erase s).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
  refine ⟨D, isExtremalOrientation_iff.mpr ⟨hDval, ?_⟩⟩
  apply le_antisymm (hcard_erase ▸ totalDominationNumber_le_of_isTotalDominatingSet htds_erase)
  rw [le_totalDominationNumber_iff ⟨_, htds_erase⟩]
  intro S hS
  refine hcard_erase ▸ Finset.card_le_card fun u hu ↦ ?_
  have hus : u ≠ s := (Finset.mem_erase.mp hu).1
  obtain ⟨y, hy⟩ := outDegree_eq_one_iff_exists_unique_outNeighbor.mp (hoc_deg ⟨u, hus⟩).2
  have huy : oc.Adj ⟨u, hus⟩ y := oc.mem_outNeighborSet_iff.mp (hy ▸ Set.mem_singleton y)
  have hin_y : oc.inNeighborSet y = {⟨u, hus⟩} :=
    inNeighborSet_eq_singleton_of_inDegree_eq_one (hoc_deg y).1 huy
  exact hS.mem_of_inNeighborSet_eq_singleton (hin_other_set y.2 hin_y)

/-- Every finite graph in $\mathcal{F}_2$ belongs to class $\mathcal{C}$. -/
theorem InFamilyF2.inClassC {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF2 G) : InClassC G := by
  obtain ⟨D, hD⟩ := hG.exists_isExtremalOrientation
  exact inClassC_iff.mpr ⟨D, (isExtremalOrientation_iff.mp hD).1⟩

/-- Every finite graph $G \in \mathcal{F}_2$ satisfies $\DOM_t(G) = |V(G)| - 1$. -/
theorem InFamilyF2.upperOrientableTotalDomNumber_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : InFamilyF2 G) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 := by
  have : Nonempty V := (inFamilyF2_iff.mp hG).1.nonempty
  exact (upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal hG.inClassC).mpr
    hG.exists_isExtremalOrientation

end FamilyF2

/-! ### 4. Family $\mathcal{F}_3$ and Combined Sufficiency -/

section FamilyF3

private noncomputable def stdSpineInNbr {V : Type*} (k : ℕ) (w : Fin (k + 1) ↪ V)
    (oc : Digraph {x : V | x ∉ Set.range w}) (z : V) : V := by
  classical
  exact if h : ∃ u : V, u ≠ w 0 ∧ f1TargetOf k w oc u = z then Classical.choose h else w 0

private lemma stdSpineInNbr_spec {V : Type*} {R : SimpleGraph V} {k : ℕ}
    {w : Fin (k + 1) ↪ V} {oc : Digraph {x : V | x ∉ Set.range w}}
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1)
    {z : V} (hz_last : z ≠ w (Fin.last k)) :
    stdSpineInNbr k w oc z ≠ w 0 ∧
      f1TargetOf k w oc (stdSpineInNbr k w oc z) = z ∧
      (stdSpineDigraph R k w oc).inNeighborSet z = {stdSpineInNbr k w oc z} := by
  classical
  have hex : ∃ u : V, u ≠ w 0 ∧ f1TargetOf k w oc u = z :=
    stdSpineDigraph_exists_f1TargetOf_eq hoc_deg hz_last
  have heq : stdSpineInNbr k w oc z = Classical.choose hex := by simp [stdSpineInNbr, hex]
  obtain ⟨hu0, htar⟩ := Classical.choose_spec hex
  rw [heq]
  refine ⟨hu0, htar, ?_⟩
  have hin := (stdSpineDigraph_inNeighborSet_f1TargetOf (R := R) hoc_deg hu0).2
  rwa [htar] at hin

private lemma stdSpineInNbr_injOn {V : Type*} {k : ℕ} {w : Fin (k + 1) ↪ V}
    {oc : Digraph {x : V | x ∉ Set.range w}}
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1) :
    Set.InjOn (stdSpineInNbr k w oc) {z : V | z ≠ w (Fin.last k)} := by
  intro z₁ hz₁ z₂ hz₂ heq
  have h1 := (stdSpineInNbr_spec (R := ⊥) hoc_deg hz₁).2.1
  have h2 := (stdSpineInNbr_spec (R := ⊥) hoc_deg hz₂).2.1
  exact (heq ▸ h1).symm.trans h2

/-- Extending a standard spine orientation of `R` to `G` by directing every edge in
`added = {v | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v}` outward from `w 0` yields an extremal orientation
of `G` under the $\mathcal{F}_3$ attachment hypotheses. -/
private lemma exists_extremal_of_f3_data {V : Type*} [Fintype V] {G R : SimpleGraph V} {k : ℕ}
    {w : Fin (k + 1) ↪ V} (hsp : IsF1Spine R k w) (hRG : R ≤ G)
    (hdiff : ∀ u v : V, G.Adj u v → ¬ R.Adj u v → u = w 0 ∨ v = w 0)
    {oc : Digraph {x : V | x ∉ Set.range w}}
    (hoc_or : oc.IsOrientationOf (R.induce {x : V | x ∉ Set.range w}))
    (hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
      (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1)
    {added : Set V} (hadded : added = {v : V | ¬ R.Adj (w 0) v ∧ G.Adj (w 0) v})
    (hcases :
      added.ncard = 1 ∨
        (added.ncard = 2 ∧
          (w (Fin.last k) ∈ added ∨
            ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
              f1TargetOf k w oc x ∈ added))) :
    ∃ D : Digraph V, IsExtremalOrientation G D := by
  classical
  have : Nonempty V := ⟨w 0⟩
  obtain ⟨hDR_ext, hout0, _, hdom_no0⟩ := stdSpineDigraph_properties hsp hoc_or hoc_deg
  set D_R := stdSpineDigraph R k w oc
  obtain ⟨hDR_val, hDR_dom⟩ := isExtremalOrientation_iff.mp hDR_ext
  obtain ⟨hDR_or, hDR_in⟩ := isValidOrientation_iff.mp hDR_val
  let D : Digraph V := { Adj := fun u v ↦ D_R.Adj u v ∨ (u = w 0 ∧ v ∈ added) }
  have hle : D_R ≤ D := fun _ _ h ↦ Or.inl h
  have hDor : D.IsOrientationOf G := by
    refine ⟨?_, ?_⟩
    · intro u v huv hvu
      rcases huv with huv_R | ⟨rfl, hv_add⟩
      · rcases hvu with hvu_R | ⟨rfl, hu_add⟩
        · exact hDR_or.1 huv_R hvu_R
        · rw [hadded] at hu_add; exact hu_add.1 (hDR_or.adj_of_adj huv_R).symm
      · rw [hadded] at hv_add
        rcases hvu with hvu_R | ⟨rfl, _⟩
        exacts [hv_add.1 (hDR_or.adj_of_adj hvu_R).symm, G.irrefl hv_add.2]
    · ext u v
      simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D]
      refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun huv ↦ ⟨huv.ne, ?_⟩⟩
      · rcases hor with (h | ⟨rfl, h⟩) | (h | ⟨rfl, h⟩)
        · exact hRG (hDR_or.adj_of_adj h)
        · rw [hadded] at h; exact h.2
        · exact (hRG (hDR_or.adj_of_adj h)).symm
        · rw [hadded] at h; exact h.2.symm
      · by_cases huv_R : R.Adj u v
        · exact (hDR_or.adj_or_adj_of_adj huv_R).imp Or.inl Or.inl
        · rcases hdiff u v huv huv_R with rfl | rfl
          · exact Or.inl (Or.inr ⟨rfl, hadded.symm ▸ ⟨huv_R, huv⟩⟩)
          · exact Or.inr (Or.inr ⟨rfl, hadded.symm ▸ ⟨fun h ↦ huv_R h.symm, huv.symm⟩⟩)
  have hDval : IsValidOrientation G D :=
    isValidOrientation_iff.mpr ⟨hDor, fun v ↦ (hDR_in v).trans (Digraph.inDegree_mono hle v)⟩
  have htds_erase : IsTotalDominatingSet D (Finset.univ.erase (w 0)) :=
    isTotalDominatingSet_iff.mpr fun v ↦ by
      obtain ⟨u, hu0, huv⟩ := hdom_no0 v
      exact ⟨u, Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩, Or.inl huv⟩
  have hcard_erase : (Finset.univ.erase (w 0)).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (w 0)), Finset.card_univ]
  refine ⟨D, isExtremalOrientation_iff.mpr ⟨hDval, ?_⟩⟩
  apply le_antisymm (hcard_erase ▸ totalDominationNumber_le_of_isTotalDominatingSet htds_erase)
  rw [le_totalDominationNumber_iff ⟨_, htds_erase⟩]
  intro T hT
  by_contra hlt
  have hk : 1 ≤ k := (isF1Spine_iff.mp hsp).1
  have hcard_two : 2 ≤ Fintype.card V := by
    have hle_emb := Fintype.card_le_of_embedding w
    rw [Fintype.card_fin] at hle_emb; omega
  have hT_le : T.card ≤ Fintype.card V - 2 := by omega
  by_cases hw0T : w 0 ∈ T
  · set T' : Finset V := T.erase (w 0)
    have hT'_card_add : T'.card + 1 = T.card := Finset.card_erase_add_one hw0T
    have hcard_three : 3 ≤ Fintype.card V := by omega
    have hT'_le : T'.card ≤ Fintype.card V - 3 := by omega
    have hdom_not_added : ∀ {z : V}, z ∉ added → ∃ u ∈ T', D_R.Adj u z := by
      intro z hz_not
      obtain ⟨u, huT, huz_R | ⟨rfl, hz_add⟩⟩ := isTotalDominatingSet_iff.mp hT z
      · exact ⟨u, Finset.mem_erase.mpr
          ⟨fun h0 ↦ D_R.outDegree_eq_zero_iff.mp hout0 z (h0 ▸ huz_R), huT⟩, huz_R⟩
      · exact False.elim (hz_not hz_add)
    have hU_image : ∀ (U : Finset V), (∀ z ∈ U, z ≠ w (Fin.last k) ∧ z ∉ added) →
        U.image (stdSpineInNbr k w oc) ⊆ T' ∧
          (U.image (stdSpineInNbr k w oc)).card = U.card := by
      intro U hU
      refine ⟨?_, Finset.card_image_of_injOn
        ((stdSpineInNbr_injOn hoc_deg).mono fun z hz ↦ (hU z hz).1)⟩
      intro x hx
      obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u, huT', huz⟩ := hdom_not_added (hU z hzU).2
      have hmem : u ∈ D_R.inNeighborSet z := huz
      rw [(stdSpineInNbr_spec (R := R) hoc_deg (hU z hzU).1).2.2, Set.mem_singleton_iff] at hmem
      exact hmem ▸ huT'
    rcases hcases with hcard1 | ⟨hcard2, hsubcases⟩
    · obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hcard1
      have hv_pos : 0 < D_R.inDegree v := by have := hDR_in v; omega
      obtain ⟨u, huv⟩ := D_R.inDegree_pos_iff.mp hv_pos
      set S : Finset V := insert u T'
      have hS_tds : IsTotalDominatingSet D_R S := by
        rw [isTotalDominatingSet_iff]
        intro z
        by_cases hzv : z = v
        · exact ⟨u, Finset.mem_insert_self u T', hzv ▸ huv⟩
        · obtain ⟨x, hxT', hxz⟩ := hdom_not_added (hv_eq ▸ Set.notMem_singleton_iff.mpr hzv)
          exact ⟨x, Finset.mem_insert_of_mem hxT', hxz⟩
      have hins : S.card ≤ T'.card + 1 := Finset.card_insert_le u T'
      have hdom_le : totalDominationNumber D_R ≤ S.card :=
        totalDominationNumber_le_of_isTotalDominatingSet hS_tds
      omega
    · by_cases hlast_mem : w (Fin.last k) ∈ added
      · obtain ⟨a, b, hab, hpair⟩ := Set.ncard_eq_two.mp hcard2
        have hex_other : ∃ v : V, v ≠ w (Fin.last k) ∧ added = {w (Fin.last k), v} := by
          rcases Set.mem_insert_iff.mp (hpair ▸ hlast_mem) with h_eq | h_eq
          · subst h_eq; exact ⟨b, hab.symm, hpair⟩
          · rw [Set.mem_singleton_iff] at h_eq; subst h_eq
            exact ⟨a, hab, by rw [hpair, Set.pair_comm]⟩
        obtain ⟨v, hv_ne, hadded_eq⟩ := hex_other
        set U : Finset V := (Finset.univ.erase (w (Fin.last k))).erase v
        have hU_card : U.card = Fintype.card V - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        obtain ⟨hsub, hcard_img⟩ := hU_image U fun z hz ↦ by
          obtain ⟨hzv, hz'⟩ := Finset.mem_erase.mp hz
          have hzl : z ≠ w (Fin.last k) := (Finset.mem_erase.mp hz').1
          refine ⟨hzl, fun hmem ↦ ?_⟩
          rw [hadded_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.elim hzl hzv
        have hle_T' := Finset.card_le_card hsub
        omega
      · have htarget : ∀ x : V, x ≠ w (Fin.last k) → vertexDegree R x = 3 →
            f1TargetOf k w oc x ∈ added := hsubcases.resolve_left hlast_mem
        obtain ⟨u₁, u₂, hu12, hpair⟩ := Set.ncard_eq_two.mp hcard2
        have hu1_last : u₁ ≠ w (Fin.last k) := fun h ↦
          hlast_mem (by rw [← h, hpair]; exact Set.mem_insert _ _)
        have hu2_last : u₂ ≠ w (Fin.last k) := fun h ↦
          hlast_mem (by rw [← h, hpair]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
        set U : Finset V := ((Finset.univ.erase (w (Fin.last k))).erase u₁).erase u₂
        have hu1_mem : u₁ ∈ Finset.univ.erase (w (Fin.last k)) :=
          Finset.mem_erase.mpr ⟨hu1_last, Finset.mem_univ u₁⟩
        have hu2_mem : u₂ ∈ (Finset.univ.erase (w (Fin.last k))).erase u₁ :=
          Finset.mem_erase.mpr ⟨hu12.symm, Finset.mem_erase.mpr ⟨hu2_last, Finset.mem_univ u₂⟩⟩
        have hU_card : U.card = Fintype.card V - 3 := by
          rw [Finset.card_erase_of_mem hu2_mem, Finset.card_erase_of_mem hu1_mem,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        have hU_prop : ∀ z ∈ U, z ≠ w (Fin.last k) ∧ z ∉ added := fun z hz ↦ by
          obtain ⟨hzu2, hz1⟩ := Finset.mem_erase.mp hz
          obtain ⟨hzu1, hz0⟩ := Finset.mem_erase.mp hz1
          refine ⟨(Finset.mem_erase.mp hz0).1, fun hmem ↦ ?_⟩
          rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          exact hmem.elim hzu1 hzu2
        obtain ⟨hsub, hcard_img⟩ := hU_image U hU_prop
        have hT'_eq : U.image (stdSpineInNbr k w oc) = T' :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        obtain ⟨x, hxT', hxl⟩ := hdom_not_added hlast_mem
        rw [← hT'_eq] at hxT'
        obtain ⟨z, hzU, rfl⟩ := Finset.mem_image.mp hxT'
        have htar_z : f1TargetOf k w oc (stdSpineInNbr k w oc z) = z :=
          (stdSpineInNbr_spec (R := R) hoc_deg (hU_prop z hzU).1).2.1
        obtain ⟨hx_ne_last, hx_deg3⟩ :=
          stdSpineDigraph_vertexDegree_eq_three_of_adj_last hsp hoc_or hoc_deg hxl
        exact (hU_prop z hzU).2 (htar_z ▸ htarget _ hx_ne_last hx_deg3)
  · have hT_tds_R : IsTotalDominatingSet D_R T :=
      isTotalDominatingSet_iff.mpr fun v ↦ by
        obtain ⟨u, huT, huv_R | ⟨rfl, _⟩⟩ := isTotalDominatingSet_iff.mp hT v
        exacts [⟨u, huT, huv_R⟩, False.elim (hw0T huT)]
    have hdom_le : totalDominationNumber D_R ≤ T.card :=
      totalDominationNumber_le_of_isTotalDominatingSet hT_tds_R
    omega

/-- Every finite graph in $\mathcal{F}_3$ admits an extremal orientation. -/
theorem InFamilyF3.exists_isExtremalOrientation {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF3 G) : ∃ D : Digraph V, IsExtremalOrientation G D := by
  classical
  obtain ⟨_, R, k, w, _, hsp, hRG, hdiff, hcases⟩ := inFamilyF3_iff.mp hG
  have hcyc : IsDisjointUnionOfCycles (R.induce {x : V | x ∉ Set.range w}) :=
    (isF1Spine_iff.mp hsp).2.2.2.2.2
  rcases hcases with hcard1 | ⟨hcard2, ⟨_, hlast_mem⟩ | ⟨_, oc, hoc_or, hoc_ncard, htarget⟩⟩
  · obtain ⟨oc, hoc_or, hoc_deg'⟩ := hcyc.exists_cyclic_orientation
    have hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1 := fun z ↦ by
      rw [← oc.inDegree_def, ← oc.outDegree_def]; exact hoc_deg' z
    exact exists_extremal_of_f3_data hsp hRG hdiff hoc_or hoc_deg rfl (Or.inl hcard1)
  · obtain ⟨oc, hoc_or, hoc_deg'⟩ := hcyc.exists_cyclic_orientation
    have hoc_deg : ∀ z : {x : V | x ∉ Set.range w},
        (oc.inNeighborSet z).ncard = 1 ∧ (oc.outNeighborSet z).ncard = 1 := fun z ↦ by
      rw [← oc.inDegree_def, ← oc.outDegree_def]; exact hoc_deg' z
    exact exists_extremal_of_f3_data hsp hRG hdiff hoc_or hoc_deg rfl
      (Or.inr ⟨hcard2, Or.inl hlast_mem⟩)
  · exact exists_extremal_of_f3_data hsp hRG hdiff hoc_or hoc_ncard rfl
      (Or.inr ⟨hcard2, Or.inr htarget⟩)

/-- Every finite graph in $\mathcal{F}_3$ belongs to class $\mathcal{C}$. -/
theorem InFamilyF3.inClassC {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InFamilyF3 G) : InClassC G := by
  obtain ⟨D, hD⟩ := hG.exists_isExtremalOrientation
  exact inClassC_iff.mpr ⟨D, (isExtremalOrientation_iff.mp hD).1⟩

/-- Every finite graph $G \in \mathcal{F}_3$ satisfies $\DOM_t(G) = |V(G)| - 1$. -/
theorem InFamilyF3.upperOrientableTotalDomNumber_eq_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : InFamilyF3 G) :
    upperOrientableTotalDomNumber G = Fintype.card V - 1 := by
  have : Nonempty V := (inFamilyF3_iff.mp hG).1.nonempty
  exact (upperOrientableTotalDomNumber_eq_card_sub_one_iff_exists_extremal hG.inClassC).mpr
    hG.exists_isExtremalOrientation

/-- Combined sufficiency for the main characterization theorem: every finite graph in
$\mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3$ belongs to class $\mathcal{C}$ and satisfies
$\DOM_t(G) = |V(G)| - 1$. -/
theorem upperOrientableTotalDomNumber_eq_card_sub_one_of_families {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : InFamilyF1 G ∨ InFamilyF2 G ∨ InFamilyF3 G) :
    InClassC G ∧ upperOrientableTotalDomNumber G = Fintype.card V - 1 := by
  rcases h with h1 | h2 | h3
  · exact ⟨h1.inClassC, h1.upperOrientableTotalDomNumber_eq_card_sub_one⟩
  · exact ⟨h2.inClassC, h2.upperOrientableTotalDomNumber_eq_card_sub_one⟩
  · exact ⟨h3.inClassC, h3.upperOrientableTotalDomNumber_eq_card_sub_one⟩

end FamilyF3

end Papers.arxiv_2411_04560
