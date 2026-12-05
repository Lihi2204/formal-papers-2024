module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.OrderedGirthRamsey
public import Papers.arxiv_2409_04809.ThetaGraph

import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Local Ramsey Theory for Generalized Theta Graphs (Proposition 2.1)

Formalization of Section 2 of Reiher–Rödl–Schacht (`arXiv:2409.04809`):
assuming `SimpleGraph.OrderedGirthRamsey` as an explicit `(hGRT : OrderedGirthRamsey)` `: Prop`
hypothesis (adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint
`arXiv:2308.15589` to ordered graphs per `main.tex:737-749`), for all integers
`k, l ≥ 2` and `s ≥ 2 * k`, there exists an infinite simple graph `G` on an infinite subset
`V ⊆ ℕ` such that:

1. Every finite edge-coloring of `G` yields a monochromatic induced ordered copy of
   $\Theta_{k,\ell}$.
2. Every induced cycle in `G` of length at most `s` has length `2 * k` and belongs to a unique
   ordered copy of $\Theta_{k,\ell}$ in `G`.

## Main declarations

* `HasOrderedThetaRamsey`: finite-coloring edge-Ramsey property for ordered induced copies of
  $\Theta_{k,\ell}$.
* `HasUniqueShortCycleThetaCopy`: short induced cycles have length `2 * k` and belong to a unique
  ordered copy of $\Theta_{k,\ell}$.
* `HasUniqueShortCycleThetaCopy.girth_ge`: every cycle in `G` has length at least `2 * k`.
* `proposition_2_1_no_thetaSucc`: $\Theta_{k,\ell+1}$-free refinement of Proposition 2.1.
* `proposition_2_1`: Proposition 2.1 of `arXiv:2409.04809`.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Section 2, Proposition 2.1 (`\label{prop:21}`, lines 603–836):
  `HasOrderedThetaRamsey`, `HasUniqueShortCycleThetaCopy`,
  `HasUniqueShortCycleThetaCopy.girth_ge`, `proposition_2_1_no_thetaSucc`, `proposition_2_1`.
-/

public section

namespace Papers.arxiv_2409_04809

open Finset SimpleGraph

/-! ### Public predicates for Proposition 2.1 -/

/-- Every finite edge-coloring (`1 ≤ r`) of the ordered simple graph `G` yields a monochromatic
ordered induced copy of $\Theta_{k,\ell}$. -/
@[expose]
def HasOrderedThetaRamsey {V : Type*} [Preorder V] (G : SimpleGraph V) (k l : ℕ) : Prop :=
  ∀ {r : ℕ}, 1 ≤ r → ∀ c : G.edgeSet → Fin r,
    ∃ K ∈ G.orderedInducedCopies (thetaGraph k l), ∃ q : Fin r,
      ∀ e : G.edgeSet, e.1 ∈ K.edgeSet → c e = q

/-- Every induced (chordless) cycle in the ordered simple graph `G` of length at most `s` has
length `2 * k` and has its edges contained in a unique ordered induced copy of $\Theta_{k,\ell}$. -/
@[expose]
def HasUniqueShortCycleThetaCopy {V : Type*} [Preorder V] (G : SimpleGraph V)
    (k l s : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (w : G.Walk v v), w.IsCycle → w.IsChordless → w.length ≤ s →
    w.length = 2 * k ∧
      ∃! K, K ∈ G.orderedInducedCopies (thetaGraph k l) ∧ ∀ e ∈ w.edges, e ∈ K.edgeSet

private lemma exists_chordless_cycle_le_of_isCycle {V : Type*} {G : SimpleGraph V}
    {v : V} (w : G.Walk v v) (hw : w.IsCycle) :
    ∃ (u : V) (w' : G.Walk u u), w'.IsCycle ∧ w'.IsChordless ∧ w'.length ≤ w.length := by
  induction hlen : w.length using Nat.strongRecOn generalizing v w with
  | ind n ih =>
    by_cases hchord : w.IsChordless
    · exact ⟨v, w, hw, hchord, hlen.le⟩
    · classical
      rw [Walk.isChordless_iff_forall_mem_edges] at hchord
      push Not at hchord
      obtain ⟨u₁, v₁, hu₁, hv₁, hadj₁, hnot_mem⟩ := hchord
      have hne : u₁ ≠ v₁ := hadj₁.ne
      let c := w.rotate u₁ hu₁
      have hc : c.IsCycle := hw.rotate hu₁
      have hv₁c : v₁ ∈ c.support := (w.mem_support_rotate_iff u₁ hu₁).mpr hv₁
      let p₁ := c.takeUntil v₁ hv₁c
      have hp₁ : p₁.IsPath := hc.isPath_takeUntil hv₁c
      have hp₁_ne0 : p₁.length ≠ 0 := fun h0 ↦ by
        generalize hp1_def : p₁ = q at h0
        cases q with
        | nil => exact hne rfl
        | cons _ _ => simp at h0
      have hp₁_ne1 : p₁.length ≠ 1 := fun h1 ↦ by
        have hadj_e : s(u₁, v₁) ∈ p₁.edges := by
          generalize hp1_def : p₁ = q at h1 ⊢
          cases q with
          | nil => simp at h1
          | cons _ q' =>
            cases q' with
            | nil => simp
            | cons _ _ => simp at h1
        exact hnot_mem ((w.rotate_edges u₁ hu₁).mem_iff.mp
          (Walk.edges_takeUntil_subset_edges c hv₁c hadj_e))
      have hp₁_lt : p₁.length + 1 < c.length := by
        have hlt1 : p₁.length < c.length := Walk.length_takeUntil_lt_length hv₁c hne.symm
        refine lt_of_le_of_ne (by omega) fun heq ↦ hnot_mem ((w.rotate_edges u₁ hu₁).mem_iff.mp ?_)
        rw [Walk.mk_mem_edges_iff_exists]
        refine ⟨p₁.length, hlt1, ?_⟩
        have h1 : c.getVert p₁.length = v₁ := Walk.getVert_length_takeUntil hv₁c
        have h2 : c.getVert (p₁.length + 1) = u₁ := by rw [heq, Walk.getVert_length]
        rw [h1, h2, Sym2.eq_swap]
      have hstep_path : hadj₁.symm.toWalk.IsPath := by
        rw [Walk.isPath_def]; simp [hne.symm]
      have hdisj : p₁.support.tail.Disjoint hadj₁.symm.toWalk.support.tail := by
        intro x hx1 hx2
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_singleton] at hx2
        subst hx2
        have hnd := hp₁.support_nodup
        rw [← List.cons_head_tail p₁.support_ne_nil, p₁.head_support, List.nodup_cons] at hnd
        exact hnd.1 hx1
      let cyc : G.Walk u₁ u₁ := p₁.append hadj₁.symm.toWalk
      have hcyc : cyc.IsCycle :=
        hp₁.isCycle_append hstep_path hdisj (Or.inl (by omega))
      have hcyc_len : cyc.length = p₁.length + 1 := by
        simp [cyc, Walk.length_append]
      have hclen : c.length = w.length := w.length_rotate u₁ hu₁
      obtain ⟨u, w', hw', hchord', hle'⟩ := ih cyc.length (by omega) cyc hcyc rfl
      exact ⟨u, w', hw', hchord', hle'.trans (by omega)⟩

/-- If `HasUniqueShortCycleThetaCopy G k l s` holds with `2 * k ≤ s`, then every cycle in `G` has
length at least `2 * k`. -/
theorem HasUniqueShortCycleThetaCopy.girth_ge {V : Type*} [Preorder V] {G : SimpleGraph V}
    {k l s : ℕ} (h : HasUniqueShortCycleThetaCopy G k l s) (hs : 2 * k ≤ s)
    {v : V} (w : G.Walk v v) (hw : w.IsCycle) : 2 * k ≤ w.length := by
  by_contra hlt
  push Not at hlt
  obtain ⟨_, w'', hw'', hchord'', hlen''⟩ := exists_chordless_cycle_le_of_isCycle w hw
  obtain ⟨h2k, _⟩ := h w'' hw'' hchord'' (by omega)
  omega

/-! ### Part 1: Forest-of-copies cycle and 2-connected containment lemmas -/

private lemma walk_hits_inter_of_mem_sdiff {V : Type*} {H : SimpleGraph V}
    {G₁ G₂ : H.Subgraph} {a b : V} (p : H.Walk a b)
    (hp : ∀ e ∈ p.edges, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet)
    (ha : a ∈ G₁.verts) (hb : b ∉ G₁.verts) :
    ∃ z ∈ p.support, z ∈ G₁.verts ∩ G₂.verts := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u c d hadj q ih =>
    have he : s(u, c) ∈ G₁.edgeSet ∨ s(u, c) ∈ G₂.edgeSet := hp s(u, c) (by simp)
    by_cases hc : c ∈ G₁.verts
    · obtain ⟨z, hz_sup, hz_int⟩ := ih (fun e he' ↦ hp e (List.mem_cons_of_mem _ he')) hc hb
      exact ⟨z, List.mem_cons_of_mem _ hz_sup, hz_int⟩
    · have hnot1 : s(u, c) ∉ G₁.edgeSet := fun h1 ↦ hc (G₁.edge_vert h1.symm)
      have h2 : s(u, c) ∈ G₂.edgeSet := he.resolve_left hnot1
      exact ⟨u, by simp, ha, G₂.edge_vert h2⟩

private lemma cycle_edges_subset_of_subgraph_union {V : Type*} {H : SimpleGraph V}
    {G₁ G₂ : H.Subgraph} {v : V} {w : H.Walk v v} (hw : w.IsCycle) (hw_ind : w.IsChordless)
    (hcov : ∀ e ∈ w.edges, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet)
    (hsep : (G₁.verts ∩ G₂.verts).Subsingleton ∨
      ∃ u v : V, G₁.verts ∩ G₂.verts = {u, v} ∧ G₁.Adj u v ∧ G₂.Adj u v) :
    (∀ e ∈ w.edges, e ∈ G₁.edgeSet) ∨ (∀ e ∈ w.edges, e ∈ G₂.edgeSet) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨e₁, he₁_w, he₁_not⟩, ⟨e₂, he₂_w, he₂_not⟩⟩ := hnot
  have he₁_2 : e₁ ∈ G₂.edgeSet := (hcov e₁ he₁_w).resolve_left he₁_not
  have he₂_1 : e₂ ∈ G₁.edgeSet := (hcov e₂ he₂_w).resolve_right he₂_not
  have hex_sdiff : ∀ {A B : H.Subgraph} {e : Sym2 V},
      e ∈ w.edges → e ∈ A.edgeSet → e ∉ B.edgeSet →
      ((A.verts ∩ B.verts).Subsingleton ∨
        ∃ u v : V, A.verts ∩ B.verts = {u, v} ∧ A.Adj u v ∧ B.Adj u v) →
      ∃ x ∈ w.support, x ∈ A.verts \ B.verts := by
    intro A B e hew heA heB hs
    induction e using Sym2.ind with
    | _ a b =>
      have ha_sup := Walk.fst_mem_support_of_mem_edges w hew
      have hb_sup := Walk.snd_mem_support_of_mem_edges w hew
      have hab_ne : a ≠ b := (w.adj_of_mem_edges hew).ne
      by_cases haB : a ∈ B.verts
      · refine ⟨b, hb_sup, A.edge_vert heA.symm, fun hbB ↦ heB ?_⟩
        rcases hs with hsub | ⟨u, v', huv, _, hBuv⟩
        · exact absurd (hsub ⟨A.edge_vert heA, haB⟩ ⟨A.edge_vert heA.symm, hbB⟩) hab_ne
        · have ha_mem : a ∈ ({u, v'} : Set V) := huv ▸ ⟨A.edge_vert heA, haB⟩
          have hb_mem : b ∈ ({u, v'} : Set V) := huv ▸ ⟨A.edge_vert heA.symm, hbB⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
          rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
          · exact (hab_ne rfl).elim
          · exact hBuv
          · exact hBuv.symm
          · exact (hab_ne rfl).elim
      · exact ⟨a, ha_sup, A.edge_vert heA, haB⟩
  have hsep_symm : (G₂.verts ∩ G₁.verts).Subsingleton ∨
      ∃ u v : V, G₂.verts ∩ G₁.verts = {u, v} ∧ G₂.Adj u v ∧ G₁.Adj u v := by
    rw [Set.inter_comm]
    rcases hsep with hsub | ⟨u, v', huv, h1, h2⟩
    · exact Or.inl hsub
    · exact Or.inr ⟨u, v', huv, h2, h1⟩
  obtain ⟨x₁, hx₁, hx₁_sdiff⟩ := hex_sdiff (A := G₁) (B := G₂) he₂_w he₂_1 he₂_not hsep
  obtain ⟨x₂, hx₂, hx₂_sdiff⟩ := hex_sdiff (A := G₂) (B := G₁) he₁_w he₁_2 he₁_not hsep_symm
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₁_sdiff.2 (h ▸ hx₂_sdiff.1)
  classical
  let c := w.rotate x₁ hx₁
  have hc : c.IsCycle := hw.rotate hx₁
  have hx₂c : x₂ ∈ c.support := (w.mem_support_rotate_iff x₁ hx₁).mpr hx₂
  obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx₂c
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦
    hx₁₂ (by rw [← hm_eq, h0, Walk.getVert_zero])
  have hm_lt : m < c.length := lt_of_le_of_ne hm_le fun heq ↦
    hx₁₂ (by rw [← hm_eq, heq, Walk.getVert_length])
  let p₁ : H.Walk x₁ x₂ := c.takeUntil x₂ hx₂c
  have hp₁_edges : ∀ e ∈ p₁.edges, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet := fun e he ↦
    hcov e ((w.rotate_edges x₁ hx₁).mem_iff.mp (Walk.edges_takeUntil_subset_edges c hx₂c he))
  obtain ⟨z₁, hz₁_sup, hz₁_int⟩ :=
    walk_hits_inter_of_mem_sdiff p₁ hp₁_edges hx₁_sdiff.1 hx₂_sdiff.2
  have hp₁_len : p₁.length = m := by
    have hlt_take : p₁.length < c.length := Walk.length_takeUntil_lt_length hx₂c hx₁₂.symm
    apply hc.getVert_injOn'
    · rw [Set.mem_ofPred_eq]; omega
    · rw [Set.mem_ofPred_eq]; omega
    · rw [Walk.getVert_length_takeUntil hx₂c, hm_eq]
  obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁_sup
  rw [Walk.getVert_takeUntil hx₂c hi_le] at hi_eq
  rw [hp₁_len] at hi_le
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hx₁_sdiff.2 (by
    have : z₁ = x₁ := by rw [← hi_eq, h0, Walk.getVert_zero]
    rw [← this]; exact hz₁_int.2)
  have him : i < m := lt_of_le_of_ne hi_le fun h_im ↦ hx₂_sdiff.2 (by
    have : z₁ = x₂ := by rw [← hi_eq, h_im, hm_eq]
    rw [← this]; exact hz₁_int.1)
  have hx₂_rev : x₂ ∈ c.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]; exact hx₂c
  let p₂ : H.Walk x₁ x₂ := c.reverse.takeUntil x₂ hx₂_rev
  have hp₂_edges : ∀ e ∈ p₂.edges, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet := fun e he ↦ by
    have h1 := Walk.edges_takeUntil_subset_edges c.reverse hx₂_rev he
    rw [Walk.edges_reverse, List.mem_reverse] at h1
    exact hcov e ((w.rotate_edges x₁ hx₁).mem_iff.mp h1)
  obtain ⟨z₂, hz₂_sup, hz₂_int⟩ :=
    walk_hits_inter_of_mem_sdiff p₂ hp₂_edges hx₁_sdiff.1 hx₂_sdiff.2
  have hp₂_len : p₂.length = c.length - m := by
    have hlt_take : p₂.length < c.reverse.length :=
      Walk.length_takeUntil_lt_length hx₂_rev hx₁₂.symm
    have hm_rev : c.reverse.getVert (c.length - m) = x₂ := by
      rw [Walk.getVert_reverse, Nat.sub_sub_self (le_of_lt hm_lt)]; exact hm_eq
    apply hc.reverse.getVert_injOn'
    · rw [Set.mem_ofPred_eq]; omega
    · rw [Set.mem_ofPred_eq, Walk.length_reverse]; omega
    · rw [Walk.getVert_length_takeUntil hx₂_rev, hm_rev]
  obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂_sup
  rw [Walk.getVert_takeUntil hx₂_rev hj_le, Walk.getVert_reverse] at hj_eq
  rw [hp₂_len] at hj_le
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ hx₁_sdiff.2 (by
    have : z₂ = x₁ := by rw [← hj_eq, h0, Nat.sub_zero, Walk.getVert_length]
    rw [← this]; exact hz₂_int.2)
  have hjm : j < c.length - m := lt_of_le_of_ne hj_le fun h_jm ↦ hx₂_sdiff.2 (by
    have : z₂ = x₂ := by
      rw [← hj_eq, h_jm, Nat.sub_sub_self (le_of_lt hm_lt), hm_eq]
    rw [← this]; exact hz₂_int.1)
  have hz₁₂ : z₁ ≠ z₂ := fun heq ↦ by
    have hidx := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (hi_eq.trans (heq.trans hj_eq.symm))
    omega
  have hadj_z : H.Adj z₁ z₂ := by
    rcases hsep with hsub | ⟨u, v', huv, h1, _⟩
    · exact (hz₁₂ (hsub hz₁_int hz₂_int)).elim
    · have hz₁_uv : z₁ ∈ ({u, v'} : Set V) := huv ▸ hz₁_int
      have hz₂_uv : z₂ ∈ ({u, v'} : Set V) := huv ▸ hz₂_int
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁_uv hz₂_uv
      rcases hz₁_uv with rfl | rfl <;> rcases hz₂_uv with rfl | rfl
      · exact (hz₁₂ rfl).elim
      · exact h1.adj_sub
      · exact h1.adj_sub.symm
      · exact (hz₁₂ rfl).elim
  have hz₁_w : z₁ ∈ w.support :=
    (w.mem_support_rotate_iff x₁ hx₁).mp (hi_eq ▸ Walk.getVert_mem_support c i)
  have hz₂_w : z₂ ∈ w.support :=
    (w.mem_support_rotate_iff x₁ hx₁).mp (hj_eq ▸ Walk.getVert_mem_support c (c.length - j))
  have he_c : s(z₁, z₂) ∈ c.edges :=
    (w.rotate_edges x₁ hx₁).mem_iff.mpr (hw_ind.mem_edges hz₁_w hz₂_w hadj_z)
  obtain ⟨t, ht_lt, ht_eq⟩ := (Walk.mk_mem_edges_iff_exists c).mp he_c
  rw [← hi_eq, ← hj_eq] at ht_eq
  have ht1_lt : t + 1 < c.length := lt_of_le_of_ne ht_lt fun hlen ↦ by
    have hx1 : c.getVert (t + 1) = x₁ := by rw [hlen, Walk.getVert_length]
    rcases Sym2.eq_iff.mp ht_eq with ⟨_, hB⟩ | ⟨_, hB⟩
    · have hz2_x1 : z₂ = x₁ := hj_eq.symm.trans (hB.symm.trans hx1)
      exact hx₁_sdiff.2 (hz2_x1 ▸ hz₂_int.2)
    · have hz1_x1 : z₁ = x₁ := hi_eq.symm.trans (hB.symm.trans hx1)
      exact hx₁_sdiff.2 (hz1_x1 ▸ hz₁_int.2)
  rcases Sym2.eq_iff.mp ht_eq with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have h1 := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hA
    have h2 := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hB
    omega
  · have h1 := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hA
    have h2 := hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hB
    omega

private lemma cycle_subset_member_of_isForestOfCopiesOrdering {V : Type*} {H : SimpleGraph V}
    {𝒩 : Set H.Subgraph} {m : ℕ} (e : Fin m ≃ 𝒩)
    (hord : IsForestOfCopiesOrdering (fun i ↦ (e i).1))
    {v : V} {w : H.Walk v v} (hw : w.IsCycle) (hw_ind : w.IsChordless)
    (j : Fin m) (hcov : ∀ ed ∈ w.edges, ∃ i : Fin m, i ≤ j ∧ ed ∈ (e i).1.edgeSet) :
    ∃ i : Fin m, i ≤ j ∧ ∀ ed ∈ w.edges, ed ∈ (e i).1.edgeSet := by
  obtain ⟨jn, hjn⟩ := j
  induction jn using Nat.strongRecOn with
  | ind jn ih =>
    by_cases hj0 : jn = 0
    · subst hj0
      refine ⟨⟨0, hjn⟩, le_rfl, fun ed hed ↦ ?_⟩
      obtain ⟨i, hi, hmem⟩ := hcov ed hed
      have hi_le : i.val ≤ 0 := Fin.le_def.mp hi
      have hi0 : i = ⟨0, hjn⟩ := Fin.ext (by dsimp; omega)
      rwa [hi0] at hmem
    · have hj_pos : 0 < (⟨jn, hjn⟩ : Fin m).val := Nat.pos_of_ne_zero hj0
      let G₁ : H.Subgraph := ⨆ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1
      let G₂ : H.Subgraph := (e ⟨jn, hjn⟩).1
      have hG₁_verts : G₁.verts = ⋃ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1.verts := by
        simp [G₁, Subgraph.verts_iSup]
      have hG₁_edges : G₁.edgeSet = ⋃ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1.edgeSet := by
        simp [G₁, Subgraph.edgeSet_iSup]
      have hcov₁₂ : ∀ ed ∈ w.edges, ed ∈ G₁.edgeSet ∨ ed ∈ G₂.edgeSet := by
        intro ed hed
        obtain ⟨i, hi, hmem⟩ := hcov ed hed
        rcases lt_or_eq_of_le hi with hlt | rfl
        · left; rw [hG₁_edges]; exact Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hmem⟩
        · exact Or.inr hmem
      have hsep : (G₁.verts ∩ G₂.verts).Subsingleton ∨
          ∃ u v : V, G₁.verts ∩ G₂.verts = {u, v} ∧ G₁.Adj u v ∧ G₂.Adj u v := by
        rw [Set.inter_comm, hG₁_verts]
        rcases hord ⟨jn, hjn⟩ hj_pos with hsub | ⟨u, v', huv, h2, i, hi, h1⟩
        · exact Or.inl hsub
        · refine Or.inr ⟨u, v', huv, ?_, h2⟩
          have hle : (e i).1 ≤ G₁ :=
            le_iSup (fun x : {x : Fin m // x < ⟨jn, hjn⟩} ↦ (e x.1).1) ⟨i, hi⟩
          exact hle.2 h1
      rcases cycle_edges_subset_of_subgraph_union hw hw_ind hcov₁₂ hsep with h_in_G₁ | h_in_G₂
      · let j' : Fin m := ⟨jn - 1, by omega⟩
        have hcov' : ∀ ed ∈ w.edges, ∃ i : Fin m, i ≤ j' ∧ ed ∈ (e i).1.edgeSet := by
          intro ed hed
          obtain ⟨⟨i, hi⟩, hmem⟩ := Set.mem_iUnion.mp (hG₁_edges ▸ h_in_G₁ ed hed)
          have hi_lt : i.val < jn := Fin.lt_def.mp hi
          exact ⟨i, Fin.le_def.mpr (by dsimp only [j']; omega), hmem⟩
        obtain ⟨i₀, hi₀, hall⟩ := ih (jn - 1) (by omega) (by omega) hcov'
        exact ⟨i₀, hi₀.trans (Fin.le_def.mpr (by dsimp only [j']; omega)), hall⟩
      · exact ⟨⟨jn, hjn⟩, le_rfl, h_in_G₂⟩

private def copySubgraph {W V : Type*} {F : SimpleGraph W} {H : SimpleGraph V}
    (f : F.Copy H) : H.Subgraph where
  verts := Set.range f
  Adj x y := ∃ a b : W, f a = x ∧ f b = y ∧ F.Adj a b
  adj_sub := by rintro _ _ ⟨a, b, rfl, rfl, hab⟩; exact f.toHom.map_adj hab
  edge_vert := by rintro _ _ ⟨a, b, rfl, rfl, _⟩; exact ⟨a, rfl⟩
  symm := ⟨by rintro _ _ ⟨a, b, rfl, rfl, hab⟩; exact ⟨b, a, rfl, rfl, hab.symm⟩⟩

private lemma mem_copySubgraph_edgeSet_iff {W V : Type*} {F : SimpleGraph W} {H : SimpleGraph V}
    (f : F.Copy H) {e : Sym2 V} :
    e ∈ (copySubgraph f).edgeSet ↔ ∃ a b : W, F.Adj a b ∧ e = s(f a, f b) := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, copySubgraph]
    constructor
    · rintro ⟨a, b, rfl, rfl, hab⟩; exact ⟨a, b, hab, rfl⟩
    · rintro ⟨a, b, hab, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a, b, rfl, rfl, hab⟩
      · exact ⟨b, a, rfl, rfl, hab.symm⟩

private lemma thetaGraph_connected {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    (thetaGraph k l).Connected := by
  have hpath_reach : ∀ (j : Fin l) (r : ℕ) (hr : r ≤ k),
      (thetaGraph k l).Reachable (thetaPathVertex k l hk j ⟨r, by omega⟩) .start := by
    intro j r
    induction r with
    | zero => intro _; rw [thetaPathVertex_mk_zero]
    | succ r ih =>
      intro hr
      exact Reachable.trans
        ⟨(thetaGraph_adj_thetaPathVertex_succ hk j ⟨r, by omega⟩).symm.toWalk⟩
        (ih (by omega))
  let j₀ : Fin l := ⟨0, hl⟩
  have hreach_start : ∀ v : ThetaVert k l, (thetaGraph k l).Reachable v .start := by
    intro v
    cases v with
    | start => exact Reachable.refl _
    | finish =>
      have h := hpath_reach j₀ k le_rfl
      rwa [thetaPathVertex_mk_last] at h
    | mid j i =>
      have h := hpath_reach j (i.val + 1) (by omega)
      rwa [thetaPathVertex_succ_mid] at h
  exact @Connected.mk _ _ (fun u v ↦ (hreach_start u).trans (hreach_start v).symm) ⟨.start⟩

private lemma thetaSucc_edges_subset_of_subgraph_union {V : Type*} {H : SimpleGraph V}
    {G₁ G₂ : H.Subgraph} {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hacyc : ∀ ⦃v : V⦄ (w : H.Walk v v), w.IsCycle → k + 1 < w.length)
    (f : (thetaGraph k (l + 1)).Copy H)
    (hcov : ∀ e ∈ (copySubgraph f).edgeSet, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet)
    (hsep : (G₁.verts ∩ G₂.verts).Subsingleton ∨
      ∃ u v : V, G₁.verts ∩ G₂.verts = {u, v} ∧ G₁.Adj u v ∧ G₂.Adj u v) :
    (∀ e ∈ (copySubgraph f).edgeSet, e ∈ G₁.edgeSet) ∨
      (∀ e ∈ (copySubgraph f).edgeSet, e ∈ G₂.edgeSet) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨e₁, he₁_f, he₁_not⟩, ⟨e₂, he₂_f, he₂_not⟩⟩ := hnot
  have he₁_2 : e₁ ∈ G₂.edgeSet := (hcov e₁ he₁_f).resolve_left he₁_not
  have he₂_1 : e₂ ∈ G₁.edgeSet := (hcov e₂ he₂_f).resolve_right he₂_not
  have hex_vert : ∀ {A B : H.Subgraph} {e : Sym2 V},
      e ∈ (copySubgraph f).edgeSet → e ∈ A.edgeSet → e ∉ B.edgeSet →
      ((A.verts ∩ B.verts).Subsingleton ∨
        ∃ u v : V, A.verts ∩ B.verts = {u, v} ∧ A.Adj u v ∧ B.Adj u v) →
      ∃ a : ThetaVert k (l + 1), f a ∈ A.verts \ B.verts := by
    intro A B e hef heA heB hs
    obtain ⟨a, b, hab, rfl⟩ := (mem_copySubgraph_edgeSet_iff f).mp hef
    by_cases haB : f a ∈ B.verts
    · refine ⟨b, A.edge_vert heA.symm, fun hbB ↦ heB ?_⟩
      rcases hs with hsub | ⟨u, v', huv, _, hBuv⟩
      · exact absurd (f.injective (hsub ⟨A.edge_vert heA, haB⟩ ⟨A.edge_vert heA.symm, hbB⟩)) hab.ne
      · have ha_mem : f a ∈ ({u, v'} : Set V) := huv ▸ ⟨A.edge_vert heA, haB⟩
        have hb_mem : f b ∈ ({u, v'} : Set V) := huv ▸ ⟨A.edge_vert heA.symm, hbB⟩
        have hab_ne : f a ≠ f b := f.injective.ne hab.ne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem hb_mem
        rcases ha_mem with ha_eq | ha_eq <;> rcases hb_mem with hb_eq | hb_eq
        · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
        · exact ha_eq ▸ hb_eq ▸ hBuv
        · exact ha_eq ▸ hb_eq ▸ hBuv.symm
        · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
    · exact ⟨a, A.edge_vert heA, haB⟩
  have hsep_symm : (G₂.verts ∩ G₁.verts).Subsingleton ∨
      ∃ u v : V, G₂.verts ∩ G₁.verts = {u, v} ∧ G₂.Adj u v ∧ G₁.Adj u v := by
    rw [Set.inter_comm]
    rcases hsep with hsub | ⟨u, v', huv, h1, h2⟩
    · exact Or.inl hsub
    · exact Or.inr ⟨u, v', huv, h2, h1⟩
  obtain ⟨a₁, ha₁⟩ := hex_vert (A := G₁) (B := G₂) he₂_f he₂_1 he₂_not hsep
  obtain ⟨a₂, ha₂⟩ := hex_vert (A := G₂) (B := G₁) he₁_f he₁_2 he₁_not hsep_symm
  have hmap_edges : ∀ {x y : ThetaVert k (l + 1)} (p : (thetaGraph k (l + 1)).Walk x y),
      ∀ e ∈ (p.map f.toHom).edges, e ∈ G₁.edgeSet ∨ e ∈ G₂.edgeSet := by
    intro x y p e he
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with
    | _ u v =>
      have hadj : (thetaGraph k (l + 1)).Adj u v := p.adj_of_mem_edges he₀
      exact hcov _ ((mem_copySubgraph_edgeSet_iff f).mpr ⟨u, v, hadj, rfl⟩)
  obtain ⟨p₁⟩ := (thetaGraph_connected hk (by omega : 1 ≤ l + 1)).preconnected a₁ a₂
  obtain ⟨z₁, hz₁_sup, hz₁_int⟩ :=
    walk_hits_inter_of_mem_sdiff (p₁.map f.toHom) (hmap_edges p₁) ha₁.1 ha₂.2
  rw [Walk.support_map, List.mem_map] at hz₁_sup
  obtain ⟨b₁, _, rfl⟩ := hz₁_sup
  change f b₁ ∈ G₁.verts ∩ G₂.verts at hz₁_int
  have hb₁_a₁ : b₁ ≠ a₁ := fun h ↦ ha₁.2 (h ▸ hz₁_int.2)
  have hb₁_a₂ : b₁ ≠ a₂ := fun h ↦ ha₂.2 (h ▸ hz₁_int.1)
  have hconn₁ := connected_induce_compl_singleton_thetaGraph hk (by omega : 2 ≤ l + 1) b₁
  obtain ⟨p₂'⟩ := hconn₁.preconnected ⟨a₁, hb₁_a₁.symm⟩ ⟨a₂, hb₁_a₂.symm⟩
  let p₂ : (thetaGraph k (l + 1)).Walk a₁ a₂ :=
    p₂'.map (Copy.induce (thetaGraph k (l + 1)) {b₁}ᶜ).toHom
  obtain ⟨z₂, hz₂_sup, hz₂_int⟩ :=
    walk_hits_inter_of_mem_sdiff (p₂.map f.toHom) (hmap_edges p₂) ha₁.1 ha₂.2
  rw [Walk.support_map, List.mem_map] at hz₂_sup
  obtain ⟨b₂, hb₂_sup, rfl⟩ := hz₂_sup
  change f b₂ ∈ G₁.verts ∩ G₂.verts at hz₂_int
  have hb₂_b₁ : b₂ ≠ b₁ := by
    obtain ⟨b₂', _, rfl⟩ := List.mem_map.mp (Walk.support_map _ p₂' ▸ hb₂_sup)
    exact b₂'.2
  have hb₂_a₁ : b₂ ≠ a₁ := fun h ↦ ha₁.2 (h ▸ hz₂_int.2)
  have hb₂_a₂ : b₂ ≠ a₂ := fun h ↦ ha₂.2 (h ▸ hz₂_int.1)
  have hadj_fb : H.Adj (f b₁) (f b₂) := by
    rcases hsep with hsub | ⟨u, v', huv, h1, _⟩
    · exact absurd (f.injective (hsub hz₁_int hz₂_int)) hb₂_b₁.symm
    · have hb₁_uv : f b₁ ∈ ({u, v'} : Set V) := huv ▸ hz₁_int
      have hb₂_uv : f b₂ ∈ ({u, v'} : Set V) := huv ▸ hz₂_int
      have hfb_ne : f b₁ ≠ f b₂ := f.injective.ne hb₂_b₁.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁_uv hb₂_uv
      rcases hb₁_uv with hb₁_eq | hb₁_eq <;> rcases hb₂_uv with hb₂_eq | hb₂_eq
      · exact absurd (hb₁_eq.trans hb₂_eq.symm) hfb_ne
      · exact hb₁_eq ▸ hb₂_eq ▸ h1.adj_sub
      · exact hb₁_eq ▸ hb₂_eq ▸ h1.adj_sub.symm
      · exact absurd (hb₁_eq.trans hb₂_eq.symm) hfb_ne
  by_cases hadj_b : (thetaGraph k (l + 1)).Adj b₁ b₂
  · have hconn₂ := connected_induce_compl_pair_of_adj_thetaGraph hk (by omega : 2 ≤ l + 1) hadj_b
    have ha₁_not : a₁ ∈ ({b₁, b₂}ᶜ : Set (ThetaVert k (l + 1))) := by
      simp [hb₁_a₁.symm, hb₂_a₁.symm]
    have ha₂_not : a₂ ∈ ({b₁, b₂}ᶜ : Set (ThetaVert k (l + 1))) := by
      simp [hb₁_a₂.symm, hb₂_a₂.symm]
    obtain ⟨p₃'⟩ := hconn₂.preconnected ⟨a₁, ha₁_not⟩ ⟨a₂, ha₂_not⟩
    let p₃ : (thetaGraph k (l + 1)).Walk a₁ a₂ :=
      p₃'.map (Copy.induce (thetaGraph k (l + 1)) {b₁, b₂}ᶜ).toHom
    obtain ⟨z₃, hz₃_sup, hz₃_int⟩ :=
      walk_hits_inter_of_mem_sdiff (p₃.map f.toHom) (hmap_edges p₃) ha₁.1 ha₂.2
    rw [Walk.support_map, List.mem_map] at hz₃_sup
    obtain ⟨b₃, hb₃_sup, rfl⟩ := hz₃_sup
    obtain ⟨b₃', _, rfl⟩ := List.mem_map.mp (Walk.support_map _ p₃' ▸ hb₃_sup)
    have ⟨hb₃_1, hb₃_2⟩ : b₃'.1 ≠ b₁ ∧ b₃'.1 ≠ b₂ := by
      have h := b₃'.2
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      exact h
    have hz₃_int' : f b₃'.1 ∈ G₁.verts ∩ G₂.verts := hz₃_int
    rcases hsep with hsub | ⟨u, v', huv, _, _⟩
    · exact hb₃_1 (f.injective (hsub hz₃_int' hz₁_int))
    · have hb₁_uv : f b₁ ∈ ({u, v'} : Set V) := huv ▸ hz₁_int
      have hb₂_uv : f b₂ ∈ ({u, v'} : Set V) := huv ▸ hz₂_int
      have hb₃_uv : f b₃'.1 ∈ ({u, v'} : Set V) := huv ▸ hz₃_int'
      have hfb_ne : f b₁ ≠ f b₂ := f.injective.ne hb₂_b₁.symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁_uv hb₂_uv hb₃_uv
      rcases hb₁_uv with h1 | h1 <;> rcases hb₂_uv with h2 | h2 <;> rcases hb₃_uv with h3 | h3
      · exact hfb_ne (h1.trans h2.symm)
      · exact hfb_ne (h1.trans h2.symm)
      · exact hb₃_1 (f.injective (by exact h3.trans h1.symm))
      · exact hb₃_2 (f.injective (by exact h3.trans h2.symm))
      · exact hb₃_2 (f.injective (by exact h3.trans h2.symm))
      · exact hb₃_1 (f.injective (by exact h3.trans h1.symm))
      · exact hfb_ne (h1.trans h2.symm)
      · exact hfb_ne (h1.trans h2.symm)
  · obtain ⟨_, w, hw, hlen⟩ := exists_cycle_length_le_add_one_of_chord_thetaGraph hk
      (by omega : 2 ≤ l + 1) f hb₂_b₁.symm hadj_b hadj_fb
    exact absurd (hacyc w hw) (by omega)

private lemma thetaSucc_subset_member_of_isForestOfCopiesOrdering {V : Type*} {H : SimpleGraph V}
    {𝒩 : Set H.Subgraph} {m : ℕ} (e : Fin m ≃ 𝒩)
    (hord : IsForestOfCopiesOrdering (fun i ↦ (e i).1))
    {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hacyc : ∀ ⦃v : V⦄ (w : H.Walk v v), w.IsCycle → k + 1 < w.length)
    (f : (thetaGraph k (l + 1)).Copy H)
    (j : Fin m)
    (hcov : ∀ ed ∈ (copySubgraph f).edgeSet, ∃ i : Fin m, i ≤ j ∧ ed ∈ (e i).1.edgeSet) :
    ∃ i : Fin m, i ≤ j ∧ ∀ ed ∈ (copySubgraph f).edgeSet, ed ∈ (e i).1.edgeSet := by
  obtain ⟨jn, hjn⟩ := j
  induction jn using Nat.strongRecOn with
  | ind jn ih =>
    by_cases hj0 : jn = 0
    · subst hj0
      refine ⟨⟨0, hjn⟩, le_rfl, fun ed hed ↦ ?_⟩
      obtain ⟨i, hi, hmem⟩ := hcov ed hed
      have hi_le : i.val ≤ 0 := Fin.le_def.mp hi
      have hi0 : i = ⟨0, hjn⟩ := Fin.ext (by dsimp; omega)
      rwa [hi0] at hmem
    · have hj_pos : 0 < (⟨jn, hjn⟩ : Fin m).val := Nat.pos_of_ne_zero hj0
      let G₁ : H.Subgraph := ⨆ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1
      let G₂ : H.Subgraph := (e ⟨jn, hjn⟩).1
      have hG₁_verts : G₁.verts = ⋃ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1.verts := by
        simp [G₁, Subgraph.verts_iSup]
      have hG₁_edges : G₁.edgeSet = ⋃ i : {i : Fin m // i < ⟨jn, hjn⟩}, (e i.1).1.edgeSet := by
        simp [G₁, Subgraph.edgeSet_iSup]
      have hcov₁₂ : ∀ ed ∈ (copySubgraph f).edgeSet, ed ∈ G₁.edgeSet ∨ ed ∈ G₂.edgeSet := by
        intro ed hed
        obtain ⟨i, hi, hmem⟩ := hcov ed hed
        rcases lt_or_eq_of_le hi with hlt | rfl
        · left; rw [hG₁_edges]; exact Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hmem⟩
        · exact Or.inr hmem
      have hsep : (G₁.verts ∩ G₂.verts).Subsingleton ∨
          ∃ u v : V, G₁.verts ∩ G₂.verts = {u, v} ∧ G₁.Adj u v ∧ G₂.Adj u v := by
        rw [Set.inter_comm, hG₁_verts]
        rcases hord ⟨jn, hjn⟩ hj_pos with hsub | ⟨u, v', huv, h2, i, hi, h1⟩
        · exact Or.inl hsub
        · refine Or.inr ⟨u, v', huv, ?_, h2⟩
          have hle : (e i).1 ≤ G₁ :=
            le_iSup (fun x : {x : Fin m // x < ⟨jn, hjn⟩} ↦ (e x.1).1) ⟨i, hi⟩
          exact hle.2 h1
      rcases thetaSucc_edges_subset_of_subgraph_union hk hl hacyc f hcov₁₂ hsep with
        h_in_G₁ | h_in_G₂
      · let j' : Fin m := ⟨jn - 1, by omega⟩
        have hcov' : ∀ ed ∈ (copySubgraph f).edgeSet,
            ∃ i : Fin m, i ≤ j' ∧ ed ∈ (e i).1.edgeSet := by
          intro ed hed
          obtain ⟨⟨i, hi⟩, hmem⟩ := Set.mem_iUnion.mp (hG₁_edges ▸ h_in_G₁ ed hed)
          have hi_lt : i.val < jn := Fin.lt_def.mp hi
          exact ⟨i, Fin.le_def.mpr (by dsimp only [j']; omega), hmem⟩
        obtain ⟨i₀, hi₀, hall⟩ := ih (jn - 1) (by omega) (by omega) hcov'
        exact ⟨i₀, hi₀.trans (Fin.le_def.mpr (by dsimp only [j']; omega)), hall⟩
      · exact ⟨⟨jn, hjn⟩, le_rfl, h_in_G₂⟩

/-! ### Part 2: Finite host graph `H_r` from `OrderedGirthRamsey` -/

private lemma card_edgeSet_eq_of_iso {V W : Type*}
    {G : SimpleGraph V} {F : SimpleGraph W} (e : G ≃g F) : G.edgeSet.ncard = F.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = F.edgeSet := by
    ext ed
    induction ed using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      constructor
      · rintro ⟨e₀, he₀, heq⟩
        induction e₀ using Sym2.ind with
        | _ x y =>
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact e.map_adj_iff.mpr he₀
          · exact (e.map_adj_iff.mpr he₀).symm
      · intro hab
        exact ⟨s(e.symm a, e.symm b), e.symm.map_adj_iff.mpr hab, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma liftWalkToOrderedEmbedding {W V : Type*} [Preorder W] [Preorder V]
    {F : SimpleGraph W} {H : SimpleGraph V} (f : OrderedEmbedding F H)
    {a b : V} (p : H.Walk a b) (hall : ∀ ed ∈ p.edges, ed ∈ f.toSubgraph.edgeSet)
    (ha : a ∈ Set.range f) :
    ∃ (u v : W) (p' : F.Walk u v) (hu : f u = a) (hv : f v = b),
      (p'.map f.toRelEmbedding.toRelHom).copy hu hv = p := by
  induction p with
  | nil =>
    obtain ⟨u, rfl⟩ := ha
    exact ⟨u, u, .nil, rfl, rfl, rfl⟩
  | @cons a c d hadj q ih =>
    have he0 : s(a, c) ∈ f.toSubgraph.edgeSet := hall s(a, c) (by simp)
    rcases Subgraph.mem_edgeSet.mp he0 with ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩
    have huv : F.Adj u v := f.map_adj_iff.mp (hu ▸ hv ▸ hadj)
    obtain ⟨v', w, q', hv', hw, hq'⟩ :=
      ih (fun ed hed ↦ hall ed (List.mem_cons_of_mem _ hed)) ⟨v, hv⟩
    have hv_eq : v' = v := f.injective (hv'.trans hv.symm)
    subst hv_eq
    refine ⟨u, w, .cons huv q', hu, hw, ?_⟩
    subst hu hv' hw
    simpa using hq'

private def thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ} (hk : 2 ≤ k)
    (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) :
    ∀ (a d : ℕ) (_ : a + d ≤ k),
      H.Walk (f (thetaPathVertex k l hk j ⟨a, by omega⟩))
        (f (thetaPathVertex k l hk j ⟨a + d, by omega⟩))
  | a, 0, _ => .nil
  | a, d + 1, had =>
    let step : H.Adj (f (thetaPathVertex k l hk j ⟨a, by omega⟩))
        (f (thetaPathVertex k l hk j ⟨a + 1, by omega⟩)) :=
      f.map_adj (thetaGraph_adj_thetaPathVertex_succ hk j ⟨a, by omega⟩)
    .cons step ((thetaBranchSeg hk f j (a + 1) d (by omega)).copy rfl
      (by congr 2; exact Fin.ext (by dsimp; omega)))

private lemma length_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) : (thetaBranchSeg hk f j a d had).length = d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [thetaBranchSeg, ih (a + 1) (by omega)]

private lemma mem_support_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) {x : V} :
    x ∈ (thetaBranchSeg hk f j a d had).support ↔
      ∃ (r : ℕ) (_ : r ≤ d), f (thetaPathVertex k l hk j ⟨a + r, by omega⟩) = x := by
  induction d generalizing a with
  | zero =>
    simp only [thetaBranchSeg, Walk.support_nil, List.mem_singleton]
    exact ⟨fun hx ↦ ⟨0, le_rfl, hx.symm⟩, fun ⟨r, hr, h⟩ ↦ by
      have : r = 0 := by omega
      subst this; exact h.symm⟩
  | succ d ih =>
    simp only [thetaBranchSeg, Walk.support_cons, Walk.support_copy, List.mem_cons,
      ih (a + 1) (by omega)]
    constructor
    · rintro (rfl | ⟨r, hr, rfl⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨r + 1, by omega, by congr 2; apply Fin.ext; dsimp; omega⟩
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | zero => exact Or.inl rfl
      | succ r => exact Or.inr ⟨r, by omega, by congr 2; apply Fin.ext; dsimp; omega⟩

private lemma isPath_thetaBranchSeg {V : Type*} [Preorder V] {H : SimpleGraph V} {k l : ℕ}
    (hk : 2 ≤ k) (f : OrderedEmbedding (thetaGraph k l) H) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) : (thetaBranchSeg hk f j a d had).IsPath := by
  induction d generalizing a with
  | zero => simp [thetaBranchSeg]
  | succ d ih =>
    simp only [thetaBranchSeg]
    refine Walk.IsPath.cons ((Walk.isPath_copy _ _ _).mpr (ih (a + 1) (by omega))) ?_
    rw [Walk.support_copy, mem_support_thetaBranchSeg]
    rintro ⟨r, _, hr_eq⟩
    have hidx := thetaPathVertex_injective k l hk j (f.injective hr_eq)
    have := congrArg Fin.val hidx; dsimp at this; omega

private lemma finite_graph_from_orderedGirthRamsey (hGRT : OrderedGirthRamsey)
    {k l s r : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : 2 * k ≤ s) (hr : 1 ≤ r) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
      (∀ c : H.edgeSet → Fin r,
        ∃ K ∈ H.orderedInducedCopies (thetaGraph k l), ∃ q : Fin r,
          ∀ e : H.edgeSet, e.1 ∈ K.edgeSet → c e = q) ∧
      HasUniqueShortCycleThetaCopy H k l s ∧
      ¬ ((thetaGraph k (l + 1)) ⊑ H) := by
  classical
  let n : ℕ := max s (k * (l + 1))
  obtain ⟨N, H, ℋ, hsub, hcov, hR, hfor⟩ :=
    hGRT.of_finite (thetaGraph k l) hr n
  have h_forest_cover : ∀ {E : Finset (Sym2 (Fin N))},
      (∀ ed ∈ E, ed ∈ H.edgeSet) → E.card ≤ n →
      ∃ (m : ℕ) (ℱ : Set H.Subgraph) (e : Fin m ≃ ℱ),
        IsForestOfCopiesOrdering (fun i ↦ (e i).1) ∧
        (∀ K ∈ ℱ, K ∈ ℋ) ∧
        ∀ ed ∈ E, ∃ i : Fin m, ed ∈ (e i).1.edgeSet := by
    intro E hE_edge hE_card
    choose K_of hK_mem hK_edge using fun (ed : E) ↦
      Set.mem_iUnion₂.mp (hcov ▸ hE_edge ed.1 ed.2)
    let 𝒩 : Set H.Subgraph := Set.range K_of
    have h𝒩_sub : 𝒩 ⊆ ℋ := by rintro _ ⟨ed, rfl⟩; exact hK_mem ed
    have h𝒩_fin : 𝒩.Finite := Set.finite_range K_of
    have h𝒩_card : 𝒩.ncard ≤ E.card := by
      calc 𝒩.ncard = (K_of '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set E).ncard := Set.ncard_image_le
        _ = E.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hex_fc : ∃ ℱ : Set H.Subgraph, IsForestOfCopies ℱ ∧ ℱ ⊆ ℋ ∧ 𝒩 ⊆ ℱ := by
      by_cases h2 : 2 ≤ 𝒩.ncard
      · obtain ⟨𝒳, h𝒳_sub, _, hfc⟩ := hfor 𝒩 h𝒩_sub h2 (h𝒩_card.trans hE_card)
        exact ⟨𝒩 ∪ 𝒳, hfc, Set.union_subset h𝒩_sub h𝒳_sub, Set.subset_union_left⟩
      · rcases (by omega : 𝒩.ncard = 0 ∨ 𝒩.ncard = 1) with h0 | h1
        · have h0' : 𝒩 = ∅ := (Set.ncard_eq_zero h𝒩_fin).mp h0
          exact ⟨∅, isForestOfCopies_empty, Set.empty_subset _, h0' ▸ Set.Subset.rfl⟩
        · obtain ⟨K₀, hK₀⟩ := Set.ncard_eq_one.mp h1
          exact ⟨{K₀}, isForestOfCopies_singleton K₀, hK₀ ▸ h𝒩_sub, hK₀ ▸ Set.Subset.rfl⟩
    obtain ⟨ℱ, ⟨m, e, hord⟩, hℱ_sub, h𝒩_ℱ⟩ := hex_fc
    refine ⟨m, ℱ, e, hord, hℱ_sub, fun ed hed ↦ ?_⟩
    have hmem_ℱ : K_of ⟨ed, hed⟩ ∈ ℱ := h𝒩_ℱ ⟨⟨ed, hed⟩, rfl⟩
    let i := e.symm ⟨K_of ⟨ed, hed⟩, hmem_ℱ⟩
    refine ⟨i, ?_⟩
    have hei : (e i).1 = K_of ⟨ed, hed⟩ :=
      congrArg Subtype.val (e.apply_symm_apply ⟨K_of ⟨ed, hed⟩, hmem_ℱ⟩)
    rw [hei]; exact hK_edge ⟨ed, hed⟩
  have h_short_in_ℋ : ∀ ⦃v : Fin N⦄ (w : H.Walk v v),
      w.IsCycle → w.IsChordless → w.length ≤ s →
      ∃ K ∈ ℋ, ∀ ed ∈ w.edges, ed ∈ K.edgeSet := by
    intro v w hw hw_ind hlen
    let E : Finset (Sym2 (Fin N)) := w.edges.toFinset
    have hE_edge : ∀ ed ∈ E, ed ∈ H.edgeSet := fun ed hed ↦
      Walk.edges_subset_edgeSet w (List.mem_toFinset.mp hed)
    have hE_card : E.card ≤ n := calc
      E.card ≤ w.edges.length := List.toFinset_card_le w.edges
      _ = w.length := Walk.length_edges w
      _ ≤ s := hlen
      _ ≤ n := le_max_left _ _
    obtain ⟨m, ℱ, e, hord, hℱ_sub, hcov_E⟩ := h_forest_cover hE_edge hE_card
    have hm_pos : 0 < m := by
      have hed0 : s(v, w.getVert 1) ∈ w.edges :=
        (Walk.mk_mem_edges_iff_exists w).mpr ⟨0, by have := hw.three_le_length; omega, by simp⟩
      obtain ⟨i, _⟩ := hcov_E _ (List.mem_toFinset.mpr hed0)
      exact Fin.pos i
    let jmax : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨i₀, _, hall⟩ := cycle_subset_member_of_isForestOfCopiesOrdering e hord hw hw_ind jmax
      fun ed hed ↦ by
        obtain ⟨i, hmem⟩ := hcov_E ed (List.mem_toFinset.mpr hed)
        exact ⟨i, Fin.le_def.mpr (by dsimp [jmax]; omega), hmem⟩
    exact ⟨(e i₀).1, hℱ_sub _ (e i₀).2, hall⟩
  have h_short_len : ∀ ⦃v : Fin N⦄ (w : H.Walk v v),
      w.IsCycle → w.IsChordless → w.length ≤ s → w.length = 2 * k := by
    intro v w hw hw_ind hlen
    obtain ⟨K, hK, hall⟩ := h_short_in_ℋ w hw hw_ind hlen
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp (hsub hK) with ⟨f, rfl⟩
    have hv_in : v ∈ Set.range f := by
      have hed0 : s(v, w.getVert 1) ∈ w.edges :=
        (Walk.mk_mem_edges_iff_exists w).mpr ⟨0, by have := hw.three_le_length; omega, by simp⟩
      exact f.toSubgraph.edge_vert (hall _ hed0)
    obtain ⟨u₀, u₁, w', hu₀, hu₁, hw'_map⟩ := liftWalkToOrderedEmbedding f w hall hv_in
    have hu_eq : u₀ = u₁ := f.injective (hu₀.trans hu₁.symm)
    subst hu_eq
    have hw'_eq : w'.map f.toRelHom = w.copy hu₀.symm hu₁.symm := by
      rw [← hw'_map, Walk.copy_copy, Walk.copy_rfl_rfl]
    have hw'_cyc : w'.IsCycle := by
      have hwc : (w.copy hu₀.symm hu₁.symm).IsCycle := (Walk.isCycle_copy _ _).mpr hw
      rw [← hw'_eq] at hwc
      exact hwc.of_map
    have hlen' : w'.length = w.length := by
      rw [← Walk.length_map f.toRelHom, hw'_eq, Walk.length_copy]
    rw [← hlen', thetaGraph_cycle_length hk hw'_cyc]
  have h_no_short : ∀ ⦃v : Fin N⦄ (w : H.Walk v v), w.IsCycle → 2 * k ≤ w.length := by
    intro v w hw
    by_contra hlt
    push Not at hlt
    obtain ⟨_, w'', hw'', hchord'', hlen''⟩ := exists_chordless_cycle_le_of_isCycle w hw
    have h2k := h_short_len w'' hw'' hchord'' (by omega)
    omega
  have h_no_thetaSucc : ¬ ((thetaGraph k (l + 1)) ⊑ H) := by
    rintro ⟨f⟩
    let E : Finset (Sym2 (Fin N)) := (thetaGraph k (l + 1)).edgeFinset.image (Sym2.map f)
    have hE_iff : ∀ ed : Sym2 (Fin N), ed ∈ E ↔ ed ∈ (copySubgraph f).edgeSet := by
      intro ed
      simp only [E, Finset.mem_image, mem_edgeFinset, mem_copySubgraph_edgeSet_iff]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        induction e₀ using Sym2.ind with
        | _ a b => exact ⟨a, b, he₀, rfl⟩
      · rintro ⟨a, b, hab, rfl⟩
        exact ⟨s(a, b), hab, rfl⟩
    have hE_edge : ∀ ed ∈ E, ed ∈ H.edgeSet := fun ed hed ↦
      (copySubgraph f).edgeSet_subset ((hE_iff ed).mp hed)
    have hE_card_eq : E.card = k * (l + 1) := by
      have hinj : Function.Injective (Sym2.map f) :=
        Sym2.map.injective (show Function.Injective f from f.injective)
      rw [Finset.card_image_of_injective _ hinj, card_edgeFinset_thetaGraph hk]
    have hE_card : E.card ≤ n := by rw [hE_card_eq]; exact le_max_right _ _
    obtain ⟨m, ℱ, e, hord, hℱ_sub, hcov_E⟩ := h_forest_cover hE_edge hE_card
    have hm_pos : 0 < m := by
      have hadj0 : (thetaGraph k (l + 1)).Adj
          (thetaPathVertex k (l + 1) hk ⟨0, by omega⟩ ⟨0, by omega⟩)
          (thetaPathVertex k (l + 1) hk ⟨0, by omega⟩ ⟨1, by omega⟩) :=
        thetaGraph_adj_thetaPathVertex_succ hk ⟨0, by omega⟩ ⟨0, by omega⟩
      have hed0 : s(f _, f _) ∈ E :=
        (hE_iff _).mpr ((mem_copySubgraph_edgeSet_iff f).mpr ⟨_, _, hadj0, rfl⟩)
      obtain ⟨i, _⟩ := hcov_E _ hed0
      exact Fin.pos i
    let jmax : Fin m := ⟨m - 1, by omega⟩
    obtain ⟨i₀, _, hall⟩ := thetaSucc_subset_member_of_isForestOfCopiesOrdering e hord hk hl
      (fun _ w hw ↦ by have := h_no_short w hw; omega) f jmax
      fun ed hed ↦ by
        obtain ⟨i, hmem⟩ := hcov_E ed ((hE_iff ed).mpr hed)
        exact ⟨i, Fin.le_def.mpr (by dsimp [jmax]; omega), hmem⟩
    have hK_ord := hsub (hℱ_sub _ (e i₀).2)
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK_ord with ⟨g, hg⟩
    have hsub_edges : (copySubgraph f).edgeSet ⊆ g.toSubgraph.edgeSet := by
      intro ed hed; rw [← hg]; exact hall ed hed
    have hncard_le := Set.ncard_le_ncard hsub_edges (Set.toFinite _)
    have hncard_f : (copySubgraph f).edgeSet.ncard = k * (l + 1) := by
      have hset : (copySubgraph f).edgeSet = (E : Set (Sym2 (Fin N))) := by
        ext ed; exact (hE_iff ed).symm
      rw [hset, Set.ncard_coe_finset, hE_card_eq]
    have hncard_g : g.toSubgraph.edgeSet.ncard = k * l := by
      have hiso_edges : g.toSubgraph.coe.edgeSet.ncard = g.toSubgraph.edgeSet.ncard := by
        have himg : Sym2.map Subtype.val '' g.toSubgraph.coe.edgeSet = g.toSubgraph.edgeSet := by
          ext ed
          induction ed using Sym2.ind with
          | _ a b =>
            simp only [Set.mem_image, mem_edgeSet, Subgraph.coe_adj, Sym2.exists]
            constructor
            · rintro ⟨x, y, hxy, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxy
              · exact hxy.symm
            · intro hab
              exact ⟨⟨a, g.toSubgraph.edge_vert hab⟩, ⟨b, g.toSubgraph.edge_vert hab.symm⟩,
                hab, rfl⟩
        rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      have htheta_ncard : (thetaGraph k l).edgeSet.ncard = k * l := by
        have hcoe : ((thetaGraph k l).edgeFinset : Set (Sym2 (ThetaVert k l))) =
            (thetaGraph k l).edgeSet := by
          ext ed; simp
        rw [← hcoe, Set.ncard_coe_finset, card_edgeFinset_thetaGraph hk]
      rw [← hiso_edges, card_edgeSet_eq_of_iso g.isoToSubgraphCoe.symm, htheta_ncard]
    rw [hncard_f, hncard_g, Nat.mul_add, Nat.mul_one] at hncard_le
    omega
  refine ⟨N, H, fun c ↦ ?_, ?_, h_no_thetaSucc⟩
  · obtain ⟨K, hK, q, hq⟩ := hR c
    exact ⟨K, hsub hK, q, hq⟩
  · intro v w hw hw_ind hlen
    refine ⟨h_short_len w hw hw_ind hlen, ?_⟩
    obtain ⟨K₀, hK₀, hall₀⟩ := h_short_in_ℋ w hw hw_ind hlen
    refine ⟨K₀, ⟨hsub hK₀, hall₀⟩, ?_⟩
    rintro K ⟨hK_ord, hall⟩
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp (hsub hK₀) with ⟨f₁, rfl⟩
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK_ord with ⟨f₂, rfl⟩
    have h_extremes : ∀ (f : OrderedEmbedding (thetaGraph k l) H),
        (∀ ed ∈ w.edges, ed ∈ f.toSubgraph.edgeSet) →
        f .start ∈ w.support ∧ f .finish ∈ w.support ∧
          ∀ x ∈ w.support, f .start ≤ x ∧ x ≤ f .finish := by
      intro f hf
      have hv_in : v ∈ Set.range f := by
        have hed0 : s(v, w.getVert 1) ∈ w.edges :=
          (Walk.mk_mem_edges_iff_exists w).mpr ⟨0, by have := hw.three_le_length; omega, by simp⟩
        exact f.toSubgraph.edge_vert (hf _ hed0)
      obtain ⟨u₀, u₁, w', hu₀, hu₁, hw'_map⟩ := liftWalkToOrderedEmbedding f w hf hv_in
      have hu_eq : u₀ = u₁ := f.injective (hu₀.trans hu₁.symm)
      subst hu_eq
      have hw'_eq : w'.map f.toRelHom = w.copy hu₀.symm hu₁.symm := by
        rw [← hw'_map, Walk.copy_copy, Walk.copy_rfl_rfl]
      have hw'_cyc : w'.IsCycle := by
        have hwc : (w.copy hu₀.symm hu₁.symm).IsCycle := (Walk.isCycle_copy _ _).mpr hw
        rw [← hw'_eq] at hwc
        exact hwc.of_map
      obtain ⟨hst', hfin'⟩ := thetaGraph_cycle_mem_start_finish hk hw'_cyc
      have hsup_eq : w.support = w'.support.map f := by
        change w.support = w'.support.map f.toRelHom
        rw [← Walk.support_map f.toRelHom, hw'_eq, Walk.support_copy]
      refine ⟨?_, ?_, ?_⟩
      · rw [hsup_eq]; exact List.mem_map.mpr ⟨.start, hst', rfl⟩
      · rw [hsup_eq]; exact List.mem_map.mpr ⟨.finish, hfin', rfl⟩
      · intro x hx
        rw [hsup_eq, List.mem_map] at hx
        obtain ⟨u, _, rfl⟩ := hx
        refine ⟨f.strictMono.monotone ?_, f.strictMono.monotone ?_⟩
        · rw [ThetaVert.le_iff_rank]; simp
        · rw [ThetaVert.le_iff_rank]; have := u.rank_lt k l
          simp only [ThetaVert.rank_finish]; omega
    obtain ⟨hst₁, hfin₁, hbounds₁⟩ := h_extremes f₁ hall₀
    obtain ⟨hst₂, hfin₂, hbounds₂⟩ := h_extremes f₂ hall
    have hstart_eq : f₂ .start = f₁ .start :=
      le_antisymm (hbounds₂ _ hst₁).1 (hbounds₁ _ hst₂).1
    have hfinish_eq : f₂ .finish = f₁ .finish :=
      le_antisymm (hbounds₁ _ hfin₂).2 (hbounds₂ _ hfin₁).2
    have hrange_sub : Set.range f₂ ⊆ Set.range f₁ := by
      rintro _ ⟨u, rfl⟩
      cases u with
      | start => exact ⟨.start, hstart_eq.symm⟩
      | finish => exact ⟨.finish, hfinish_eq.symm⟩
      | mid j i₀ =>
        suffices hall_branch : ∀ t : Fin (k + 1),
            f₂ (thetaPathVertex k l hk j t) ∈ Set.range f₁ by
          simpa [thetaPathVertex_succ_mid] using hall_branch ⟨i₀.val + 1, by omega⟩
        by_contra hnot_branch
        push Not at hnot_branch
        obtain ⟨t₀, ht₀_out⟩ := hnot_branch
        let P : Fin (k + 1) → Fin N := fun t ↦ f₂ (thetaPathVertex k l hk j t)
        have hP_mono : StrictMono P := f₂.strictMono.comp (strictMono_thetaPathVertex k l hk j)
        have hP0 : P 0 ∈ Set.range f₁ := ⟨.start, by simp [P, hstart_eq]⟩
        have hPk : P (Fin.last k) ∈ Set.range f₁ := ⟨.finish, by simp [P, hfinish_eq]⟩
        have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ ht₀_out (h ▸ hP0)
        have ht₀_nek : t₀ ≠ Fin.last k := fun h ↦ ht₀_out (h ▸ hPk)
        let S_left : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun t ↦ P t ∈ Set.range f₁ ∧ t < t₀
        have hS_left_ne : S_left.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0, Fin.pos_of_ne_zero ht₀_ne0⟩⟩
        let t₁ : Fin (k + 1) := S_left.max' hS_left_ne
        have ht₁_mem := Finset.mem_filter.mp (S_left.max'_mem hS_left_ne)
        have ht₁_in : P t₁ ∈ Set.range f₁ := ht₁_mem.2.1
        have ht₁_lt : t₁ < t₀ := ht₁_mem.2.2
        let S_right : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun t ↦ P t ∈ Set.range f₁ ∧ t₀ < t
        have hS_right_ne : S_right.Nonempty :=
          ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPk,
            lt_of_le_of_ne (Fin.le_last t₀) ht₀_nek⟩⟩
        let t₂ : Fin (k + 1) := S_right.min' hS_right_ne
        have ht₂_mem := Finset.mem_filter.mp (S_right.min'_mem hS_right_ne)
        have ht₂_in : P t₂ ∈ Set.range f₁ := ht₂_mem.2.1
        have ht₂_lt : t₀ < t₂ := ht₂_mem.2.2
        have h_mid_out : ∀ t : Fin (k + 1), t₁ < t → t < t₂ → P t ∉ Set.range f₁ := by
          intro t ht1 ht2 htin
          rcases lt_trichotomy t t₀ with hlt | rfl | hgt
          · have hle := S_left.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htin, hlt⟩)
            exact not_lt_of_ge hle ht1
          · exact ht₀_out htin
          · have hle := S_right.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htin, hgt⟩)
            exact not_lt_of_ge hle ht2
        by_cases hspan : t₂.val - t₁.val < k
        · obtain ⟨u₁, hu₁⟩ := ht₁_in
          obtain ⟨u₂, hu₂⟩ := ht₂_in
          have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
            have hltP := hP_mono (lt_trans ht₁_lt ht₂_lt)
            rw [← hu₁, ← hu₂, heq] at hltP
            exact lt_irrefl _ hltP
          have ht1_eq : (⟨t₁.val + (t₂.val - t₁.val), by omega⟩ : Fin (k + 1)) = t₂ :=
            Fin.ext (by dsimp; omega)
          let Q₁₂ : H.Walk (f₁ u₁) (f₁ u₂) :=
            (thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).copy hu₁.symm
              (by rw [ht1_eq, hu₂])
          have hQ₁₂_path : Q₁₂.IsPath :=
            (Walk.isPath_copy _ _ _).mpr
              (isPath_thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega))
          have hQ₁₂_len : Q₁₂.length = t₂.val - t₁.val := by
            dsimp [Q₁₂]; rw [Walk.length_copy, length_thetaBranchSeg]
          have hex_R : ∃ R : (thetaGraph k l).Walk u₁ u₂, R.IsPath ∧ R.length ≤ k := by
            by_cases hadj : SimpleGraph.Adj (thetaGraph k l) u₁ u₂
            · exact ⟨hadj.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne]),
                by simp; omega⟩
            · obtain ⟨R, hR_path, _, hR_len⟩ :=
                exists_path_length_le_of_not_adj_thetaGraph hk (by omega : 1 ≤ l) hu₁₂ hadj
              exact ⟨R, hR_path, hR_len⟩
          obtain ⟨R, hR_path, hR_len⟩ := hex_R
          let R_H : H.Walk (f₁ u₂) (f₁ u₁) := (R.map f₁.toRelEmbedding.toRelHom).reverse
          have hR_H_path : R_H.IsPath := (hR_path.map f₁.injective).reverse
          have hdisj : Q₁₂.support.tail.Disjoint R_H.support.tail := by
            intro x hxQ hxR
            have hx_ne_u₁ : x ≠ f₁ u₁ := by
              have hnd := hQ₁₂_path.support_nodup
              rw [← List.cons_head_tail Q₁₂.support_ne_nil, Q₁₂.head_support,
                List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (h ▸ hxQ)
            have hx_ne_u₂ : x ≠ f₁ u₂ := by
              have hnd := hR_H_path.support_nodup
              rw [← List.cons_head_tail R_H.support_ne_nil, R_H.head_support,
                List.nodup_cons] at hnd
              exact fun h ↦ hnd.1 (h ▸ hxR)
            have hxQ' :
                x ∈ (thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).support := by
              have := List.mem_of_mem_tail hxQ
              dsimp [Q₁₂] at this; rwa [Walk.support_copy] at this
            obtain ⟨r, hr_le, hr_eq⟩ :=
              (mem_support_thetaBranchSeg hk f₂ j t₁.val (t₂.val - t₁.val) (by omega)).mp hxQ'
            have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hx_ne_u₁ (by
              have : (⟨t₁.val + r, by omega⟩ : Fin (k + 1)) = t₁ := Fin.ext (by simp [h0])
              rw [← hr_eq, this, hu₁])
            have hr_lt : r < t₂.val - t₁.val := lt_of_le_of_ne hr_le fun htop ↦ hx_ne_u₂ (by
              have : (⟨t₁.val + r, by omega⟩ : Fin (k + 1)) = t₂ := Fin.ext (by dsimp; omega)
              rw [← hr_eq, this, hu₂])
            have hxR' : P ⟨t₁.val + r, by omega⟩ ∈ Set.range f₁ := by
              have := List.mem_of_mem_tail hxR
              dsimp [R_H] at this
              rw [Walk.support_reverse, List.mem_reverse, Walk.support_map, List.mem_map] at this
              obtain ⟨w_u, _, hwu⟩ := this
              dsimp [P]; rw [hr_eq]; exact ⟨w_u, hwu⟩
            exact h_mid_out ⟨t₁.val + r, by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega)) hxR'
          have hcyc : (Q₁₂.append R_H).IsCycle :=
            hQ₁₂_path.isCycle_append hR_H_path hdisj (Or.inl (by omega))
          have h2k := h_no_short (Q₁₂.append R_H) hcyc
          have hcyc_len : (Q₁₂.append R_H).length = Q₁₂.length + R.length := by
            simp [R_H, Walk.length_append, Walk.length_reverse, Walk.length_map]
          omega
        · have ht1_val : t₁.val = 0 := by omega
          have ht2_val : t₂.val = k := by omega
          have hall_mid_out : ∀ i : Fin (k - 1), f₂ (.mid j i) ∉ Set.range f₁ := by
            intro i
            have h1 : t₁ < ⟨i.val + 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
            have h2 : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) < t₂ := Fin.lt_def.mpr (by dsimp; omega)
            simpa [P, thetaPathVertex_succ_mid] using h_mid_out ⟨i.val + 1, by omega⟩ h1 h2
          let g' : ThetaVert k (l + 1) → Fin N
            | .start => f₁ .start
            | .finish => f₁ .finish
            | .mid j' i =>
              if hj' : j'.val < l then f₁ (.mid ⟨j'.val, hj'⟩ i) else f₂ (.mid j i)
          have hg'_inj : Function.Injective g' := by
            intro a b hab
            cases a with
            | start =>
              cases b with
              | start => rfl
              | finish =>
                have : (ThetaVert.start : ThetaVert k l) = .finish := f₁.injective hab
                cases this
              | mid j₂ i₂ =>
                dsimp [g'] at hab
                by_cases hj₂ : j₂.val < l <;> simp only [hj₂, ↓reduceDIte] at hab
                · have := f₁.injective hab; cases this
                · exact (hall_mid_out i₂ ⟨.start, hab⟩).elim
            | finish =>
              cases b with
              | start =>
                have : (ThetaVert.finish : ThetaVert k l) = .start := f₁.injective hab
                cases this
              | finish => rfl
              | mid j₂ i₂ =>
                dsimp [g'] at hab
                by_cases hj₂ : j₂.val < l <;> simp only [hj₂, ↓reduceDIte] at hab
                · have := f₁.injective hab; cases this
                · exact (hall_mid_out i₂ ⟨.finish, hab⟩).elim
            | mid j₁ i₁ =>
              cases b with
              | start =>
                dsimp [g'] at hab
                by_cases hj₁ : j₁.val < l <;> simp only [hj₁, ↓reduceDIte] at hab
                · have := f₁.injective hab; cases this
                · exact (hall_mid_out i₁ ⟨.start, hab.symm⟩).elim
              | finish =>
                dsimp [g'] at hab
                by_cases hj₁ : j₁.val < l <;> simp only [hj₁, ↓reduceDIte] at hab
                · have := f₁.injective hab; cases this
                · exact (hall_mid_out i₁ ⟨.finish, hab.symm⟩).elim
              | mid j₂ i₂ =>
                dsimp [g'] at hab
                by_cases hj₁ : j₁.val < l <;> by_cases hj₂ : j₂.val < l <;>
                  simp only [hj₁, hj₂, ↓reduceDIte] at hab
                · obtain ⟨hj_eq, hi_eq⟩ := ThetaVert.mid.inj (f₁.injective hab)
                  have hj_val : j₁ = j₂ := Fin.ext (congrArg (Fin.val : Fin l → ℕ) hj_eq)
                  rw [hj_val, hi_eq]
                · exact (hall_mid_out i₂ ⟨.mid ⟨j₁.val, hj₁⟩ i₁, hab⟩).elim
                · exact (hall_mid_out i₁ ⟨.mid ⟨j₂.val, hj₂⟩ i₂, hab.symm⟩).elim
                · obtain ⟨_, hi_eq⟩ := ThetaVert.mid.inj (f₂.injective hab)
                  have hj_val : j₁ = j₂ := Fin.ext (by omega)
                  rw [hj_val, hi_eq]
          have hg'_adj : ∀ {a b : ThetaVert k (l + 1)},
              (thetaGraph k (l + 1)).Adj a b → H.Adj (g' a) (g' b) := by
            intro a b hab
            cases a with
            | start =>
              cases b with
              | start => cases hab
              | finish => cases hab
              | mid j₂ i₂ =>
                have hi0 : i₂.val = 0 := thetaGraph_adj_start_mid.mp hab
                dsimp [g']; split_ifs with hj₂
                · exact f₁.map_adj (thetaGraph_adj_start_mid.mpr hi0)
                · rw [← hstart_eq]; exact f₂.map_adj (thetaGraph_adj_start_mid.mpr hi0)
            | finish =>
              cases b with
              | start => cases hab
              | finish => cases hab
              | mid j₂ i₂ =>
                have hik : i₂.val + 1 = k - 1 := thetaGraph_adj_finish_mid.mp hab
                dsimp [g']; split_ifs with hj₂
                · exact f₁.map_adj (thetaGraph_adj_finish_mid.mpr hik)
                · rw [← hfinish_eq]; exact f₂.map_adj (thetaGraph_adj_finish_mid.mpr hik)
            | mid j₁ i₁ =>
              cases b with
              | start =>
                have hi0 : i₁.val = 0 := thetaGraph_adj_mid_start.mp hab
                dsimp [g']; split_ifs with hj₁
                · exact f₁.map_adj (thetaGraph_adj_mid_start.mpr hi0)
                · rw [← hstart_eq]; exact f₂.map_adj (thetaGraph_adj_mid_start.mpr hi0)
              | finish =>
                have hik : i₁.val + 1 = k - 1 := thetaGraph_adj_mid_finish.mp hab
                dsimp [g']; split_ifs with hj₁
                · exact f₁.map_adj (thetaGraph_adj_mid_finish.mpr hik)
                · rw [← hfinish_eq]; exact f₂.map_adj (thetaGraph_adj_mid_finish.mpr hik)
              | mid j₂ i₂ =>
                rcases thetaGraph_adj_mid_mid.mp hab with ⟨rfl, hstep⟩
                dsimp [g']; split_ifs with hj₁
                · exact f₁.map_adj (thetaGraph_adj_mid_mid.mpr ⟨rfl, hstep⟩)
                · exact f₂.map_adj (thetaGraph_adj_mid_mid.mpr ⟨rfl, hstep⟩)
          exact h_no_thetaSucc ⟨⟨⟨g', hg'_adj⟩, hg'_inj⟩⟩
    have hrange_eq : Set.range f₂ = Set.range f₁ := by
      refine Set.eq_of_subset_of_ncard_le hrange_sub ?_ (Set.toFinite _)
      rw [Set.ncard_range_of_injective f₁.injective, Set.ncard_range_of_injective f₂.injective]
    refine Subgraph.ext hrange_eq (funext₂ fun u v ↦ propext ?_)
    simp [OrderedEmbedding.toSubgraph_adj, hrange_eq]

/-! ### Part 3: Disjoint union assembly on `ℕ` (Proposition 2.1) -/

private def blockOffset (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => blockOffset N r + N r

private lemma blockOffset_mono (N : ℕ → ℕ) : Monotone (blockOffset N) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma blockOffset_add_lt_blockOffset_of_lt {N : ℕ → ℕ} {r₁ r₂ : ℕ} (hr : r₁ < r₂)
    {x : ℕ} (hx : x < N r₁) : blockOffset N r₁ + x < blockOffset N r₂ := by
  calc blockOffset N r₁ + x < blockOffset N r₁ + N r₁ := Nat.add_lt_add_left hx _
    _ = blockOffset N (r₁ + 1) := rfl
    _ ≤ blockOffset N r₂ := blockOffset_mono N hr

private def embedBlock (N : ℕ → ℕ) (p : Σ r : ℕ, Fin (N r)) : ℕ :=
  blockOffset N p.1 + p.2.val

private lemma embedBlock_injective (N : ℕ → ℕ) : Function.Injective (embedBlock N) := by
  rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ heq
  dsimp [embedBlock] at heq
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (lt_of_lt_of_le
      (blockOffset_add_lt_blockOffset_of_lt hlt x₁.isLt) (Nat.le_add_right _ _)))
  · have hx : x₁ = x₂ := Fin.ext (by omega)
    rw [hx]
  · exact absurd heq.symm (ne_of_lt (lt_of_lt_of_le
      (blockOffset_add_lt_blockOffset_of_lt hgt x₂.isLt) (Nat.le_add_right _ _)))

private lemma embedBlock_lt_iff {N : ℕ → ℕ} {r₁ r₂ : ℕ} {x₁ : Fin (N r₁)} {x₂ : Fin (N r₂)} :
    embedBlock N ⟨r₁, x₁⟩ < embedBlock N ⟨r₂, x₂⟩ ↔
      r₁ < r₂ ∨ (r₁ = r₂ ∧ x₁.val < x₂.val) := by
  dsimp [embedBlock]
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦
      lt_of_lt_of_le (blockOffset_add_lt_blockOffset_of_lt hlt x₁.isLt) (Nat.le_add_right _ _)⟩
  · simp
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := lt_of_lt_of_le (blockOffset_add_lt_blockOffset_of_lt hgt x₂.isLt)
        (Nat.le_add_right _ x₁.val)
      omega
    · rcases h with hlt' | ⟨heq, _⟩ <;> omega

/-- **$\Theta_{k,\ell+1}$-free refinement of Proposition 2.1**: assuming
`SimpleGraph.OrderedGirthRamsey` as an explicit `(hGRT : OrderedGirthRamsey)` `: Prop`
hypothesis (adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint
`arXiv:2308.15589` to ordered graphs per `main.tex:737-749`), for all integers `k, l ≥ 2` and
`s ≥ 2 * k`, there exist an infinite vertex set `V ⊆ ℕ` and an ordered simple graph
`G : SimpleGraph V` satisfying `HasOrderedThetaRamsey G k l`,
`HasUniqueShortCycleThetaCopy G k l s`, and containing no copy of $\Theta_{k,\ell+1}$. -/
theorem proposition_2_1_no_thetaSucc (hGRT : OrderedGirthRamsey)
    {k l s : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : 2 * k ≤ s) :
    ∃ (V : Set ℕ) (G : SimpleGraph V),
      V.Infinite ∧ HasOrderedThetaRamsey G k l ∧ HasUniqueShortCycleThetaCopy G k l s ∧
        ¬ ((thetaGraph k (l + 1)) ⊑ G) := by
  choose N H hH using fun r : ℕ ↦
    finite_graph_from_orderedGirthRamsey hGRT hk hl hs (by omega : 1 ≤ r + 2)
  let hH_ram := fun r ↦ (hH r).1
  let hH_cyc := fun r ↦ (hH r).2.1
  let hH_no_thetaSucc := fun r ↦ (hH r).2.2
  have hN_pos : ∀ r : ℕ, 0 < N r := fun r ↦ by
    obtain ⟨K, hK, _, _⟩ := hH_ram r (fun _ ↦ 0)
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK with ⟨f, _⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    rw [card_thetaVert, Fintype.card_fin] at hcard
    omega
  let V : Set ℕ := Set.range (embedBlock N)
  have hV_inf : V.Infinite := by
    have hinj : Function.Injective (fun r : ℕ ↦ embedBlock N ⟨r, ⟨0, hN_pos r⟩⟩) :=
      fun a b h ↦ congrArg Sigma.fst (embedBlock_injective N h)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨r, rfl⟩; exact ⟨⟨r, ⟨0, hN_pos r⟩⟩, rfl⟩)
  let G : SimpleGraph V :=
    { Adj := fun v₁ v₂ ↦
        ∃ (r : ℕ) (x y : Fin (N r)),
          v₁.1 = embedBlock N ⟨r, x⟩ ∧ v₂.1 = embedBlock N ⟨r, y⟩ ∧ (H r).Adj x y
      symm := ⟨by
        rintro v₁ v₂ ⟨r, x, y, hx, hy, hadj⟩
        exact ⟨r, y, x, hy, hx, hadj.symm⟩⟩
      loopless := ⟨by
        rintro v ⟨r, x, y, hx, hy, hadj⟩
        have hxy : x = y :=
          Sigma.mk.inj_iff.mp (embedBlock_injective N (hx.symm.trans hy)) |>.2 |> eq_of_heq
        exact (H r).loopless.irrefl x (hxy ▸ hadj)⟩ }
  let blockVert (r : ℕ) (x : Fin (N r)) : V := ⟨embedBlock N ⟨r, x⟩, ⟨⟨r, x⟩, rfl⟩⟩
  have hblock_adj : ∀ {r : ℕ} {x y : Fin (N r)},
      G.Adj (blockVert r x) (blockVert r y) ↔ (H r).Adj x y := by
    intro r x y
    constructor
    · rintro ⟨r', x', y', hx', hy', hadj⟩
      have h1 := embedBlock_injective N hx'
      have h2 := embedBlock_injective N hy'
      obtain ⟨rfl, hx_eq⟩ := Sigma.mk.inj_iff.mp h1
      obtain ⟨_, hy_eq⟩ := Sigma.mk.inj_iff.mp h2
      rw [eq_of_heq hx_eq, eq_of_heq hy_eq]
      exact hadj
    · intro hadj; exact ⟨r, x, y, rfl, rfl, hadj⟩
  let blockHom (r : ℕ) : (H r) →g G := ⟨blockVert r, hblock_adj.mpr⟩
  let blockEmb (r : ℕ) : OrderedEmbedding (H r) G :=
    OrderedEmbedding.ofStrictMono (blockVert r)
      (fun a b hab ↦ Subtype.mk_lt_mk.mpr (embedBlock_lt_iff.mpr (Or.inr ⟨rfl, hab⟩)))
      (fun {u v} ↦ hblock_adj)
  have hsame_block : ∀ {u₁ u₂ : V} (p : G.Walk u₁ u₂) {r : ℕ} {x₁ : Fin (N r)},
      u₁ = blockVert r x₁ →
      ∃ (x₂ : Fin (N r)) (p_r : (H r).Walk x₁ x₂) (hu₁ : blockVert r x₁ = u₁)
        (hu₂ : blockVert r x₂ = u₂),
        (p_r.map (blockHom r)).copy hu₁ hu₂ = p := by
    intro u₁ u₂ p
    induction p with
    | nil =>
      intro r x₁ hx₁
      exact ⟨x₁, .nil, hx₁.symm, hx₁.symm, by subst hx₁; rfl⟩
    | @cons a b d hadj q ih =>
      intro r x₁ ha
      rcases hadj with ⟨r', y₁, y₂, ha', hb', hadj'⟩
      have h1 : blockVert r x₁ = blockVert r' y₁ := Subtype.ext (ha ▸ ha')
      have h1' := embedBlock_injective N (congrArg Subtype.val h1)
      obtain ⟨rfl, hy₁_eq⟩ := Sigma.mk.inj_iff.mp h1'
      have hy₁ : x₁ = y₁ := eq_of_heq hy₁_eq
      subst hy₁
      have hb_eq : b = blockVert r y₂ := Subtype.ext hb'
      obtain ⟨x₂, q_r, _, hd_eq, hq_map⟩ := ih hb_eq
      refine ⟨x₂, .cons hadj' q_r, ha.symm, hd_eq, ?_⟩
      have hcons_copy : ∀ {u₁' u₂' u₃' : V} (h' : G.Adj u₁' u₂') (p' : G.Walk u₂' u₃')
          (e₁ : u₁' = a) (e₂ : u₂' = b) (e₃ : u₃' = d),
          (Walk.cons h' p').copy e₁ e₃ = Walk.cons (e₁ ▸ e₂ ▸ h') (p'.copy e₂ e₃) := by
        rintro _ _ _ h' p' rfl rfl rfl; rfl
      rw [Walk.map_cons, hcons_copy _ _ ha.symm hb_eq.symm hd_eq, hq_map]
  refine ⟨V, G, hV_inf, ?_, ?_, ?_⟩
  · intro r₀ hr₀ c
    let r : ℕ := max r₀ 2 - 2
    have hr_ge : r₀ ≤ r + 2 := by dsimp [r]; omega
    let c_r : (H r).edgeSet → Fin (r + 2) := fun ed ↦
      Fin.castLE hr_ge (c ⟨ed.1.map (blockVert r), by
        rcases ed with ⟨ed, hed⟩
        induction ed using Sym2.ind with
        | _ x y => exact hblock_adj.mpr hed⟩)
    obtain ⟨K₀, hK₀, q, hq⟩ := hH_ram r c_r
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK₀ with ⟨f₀, rfl⟩
    let f : OrderedEmbedding (thetaGraph k l) G := (blockEmb r).comp f₀
    let j₀ : Fin l := ⟨0, by omega⟩
    let i₀ : Fin k := ⟨0, by omega⟩
    have hadj0 : (thetaGraph k l).Adj
        (thetaPathVertex k l hk j₀ i₀.castSucc) (thetaPathVertex k l hk j₀ i₀.succ) :=
      thetaGraph_adj_thetaPathVertex_succ hk j₀ i₀
    let ed0_H : (H r).edgeSet :=
      ⟨s(f₀ (thetaPathVertex k l hk j₀ i₀.castSucc), f₀ (thetaPathVertex k l hk j₀ i₀.succ)),
        f₀.map_adj hadj0⟩
    have hed0_mem : ed0_H.1 ∈ f₀.toSubgraph.edgeSet := by
      simpa [ed0_H, OrderedEmbedding.toSubgraph_adj] using hadj0
    have hq_lt : q.val < r₀ := by
      have hq_eq := congrArg Fin.val (hq ed0_H hed0_mem)
      simp only [c_r, Fin.val_castLE] at hq_eq
      rw [← hq_eq]
      exact (c _).isLt
    refine ⟨f.toSubgraph, isOrderedInducedCopy_iff_exists_orderedEmbedding.mpr ⟨f, rfl⟩,
      ⟨q.val, hq_lt⟩, fun e he ↦ ?_⟩
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ u v =>
      rcases Subgraph.mem_edgeSet.mp he with ⟨⟨a, ha⟩, ⟨b, hb⟩, huv⟩
      have hab : (thetaGraph k l).Adj a b := f.map_adj_iff.mp (ha ▸ hb ▸ huv)
      let ed_H : (H r).edgeSet := ⟨s(f₀ a, f₀ b), f₀.map_adj hab⟩
      have hed_mem : ed_H.1 ∈ f₀.toSubgraph.edgeSet := by
        simpa [ed_H, OrderedEmbedding.toSubgraph_adj] using hab
      have hce := hq ed_H hed_mem
      apply Fin.ext
      have hce_val := congrArg Fin.val hce
      simp only [c_r, Fin.val_castLE] at hce_val
      have he_eq : (⟨s(u, v), hed⟩ : G.edgeSet) =
          ⟨ed_H.1.map (blockVert r), by
            simp only [ed_H, Sym2.map_mk]; exact hblock_adj.mpr (f₀.map_adj hab)⟩ := by
        apply Subtype.ext
        simp only [ed_H, Sym2.map_mk, ← ha, ← hb, f, OrderedEmbedding.comp_apply]
        rfl
      rw [he_eq]
      exact hce_val
  · intro v w hw hw_ind hlen
    obtain ⟨⟨r, x₀⟩, hv_eq⟩ := v.2
    have hv_block : v = blockVert r x₀ := Subtype.ext hv_eq.symm
    obtain ⟨x₁, w_r, _, hv_block', hw_map⟩ := hsame_block w hv_block
    have hx₁ : x₁ = x₀ := by
      have h1 := embedBlock_injective N (congrArg Subtype.val (hv_block'.trans hv_block))
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    subst hx₁
    have hw_r_map : w_r.map (blockHom r) = w.copy hv_block hv_block := by
      rw [← hw_map, Walk.copy_copy, Walk.copy_rfl_rfl]
    have hw_r_cyc : w_r.IsCycle := by
      have hwc : (w.copy hv_block hv_block).IsCycle := (Walk.isCycle_copy _ _).mpr hw
      rw [← hw_r_map] at hwc
      exact hwc.of_map
    have hw_r_ind : w_r.IsChordless := by
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro a b ha hb hadj
      have ha_w : blockVert r a ∈ w.support := by
        have ha_wc : blockVert r a ∈ (w.copy hv_block hv_block).support := by
          rw [← hw_r_map, Walk.support_map]
          exact List.mem_map.mpr ⟨a, ha, rfl⟩
        rw [Walk.support_copy] at ha_wc
        exact ha_wc
      have hb_w : blockVert r b ∈ w.support := by
        have hb_wc : blockVert r b ∈ (w.copy hv_block hv_block).support := by
          rw [← hw_r_map, Walk.support_map]
          exact List.mem_map.mpr ⟨b, hb, rfl⟩
        rw [Walk.support_copy] at hb_wc
        exact hb_wc
      have he_w := hw_ind.mem_edges ha_w hb_w (hblock_adj.mpr hadj)
      have he_wc : s(blockVert r a, blockVert r b) ∈ (w.copy hv_block hv_block).edges := by
        rw [Walk.edges_copy]; exact he_w
      rw [← hw_r_map, Walk.edges_map, List.mem_map] at he_wc
      obtain ⟨e₀, he₀, he₀_eq⟩ := he_wc
      have hinj_sym2 : Function.Injective (Sym2.map (blockHom r)) :=
        Sym2.map.injective fun a b hab ↦
          eq_of_heq (Sigma.mk.inj_iff.mp (embedBlock_injective N (congrArg Subtype.val hab))).2
      have he₀' : e₀ = s(a, b) := hinj_sym2 (he₀_eq.trans (Sym2.map_mk _ a b).symm)
      rwa [← he₀']
    have hlen_r : w_r.length ≤ s := by
      rw [← w_r.length_map (blockHom r), hw_r_map, Walk.length_copy]; exact hlen
    obtain ⟨hlen_2k, K₀, ⟨hK₀_ord, hall₀⟩, huniq₀⟩ := hH_cyc r w_r hw_r_cyc hw_r_ind hlen_r
    refine ⟨by
      rw [← Walk.length_copy w hv_block hv_block, ← hw_r_map, Walk.length_map, hlen_2k], ?_⟩
    rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK₀_ord with ⟨f₀, rfl⟩
    let f : OrderedEmbedding (thetaGraph k l) G := (blockEmb r).comp f₀
    refine ⟨f.toSubgraph, ⟨isOrderedInducedCopy_iff_exists_orderedEmbedding.mpr ⟨f, rfl⟩, ?_⟩, ?_⟩
    · intro ed hed
      have hed_wc : ed ∈ (w.copy hv_block hv_block).edges := by rw [Walk.edges_copy]; exact hed
      rw [← hw_r_map, Walk.edges_map, List.mem_map] at hed_wc
      obtain ⟨e₀, he₀, rfl⟩ := hed_wc
      have he₀_mem := hall₀ e₀ he₀
      induction e₀ using Sym2.ind with
      | _ a b =>
        rcases Subgraph.mem_edgeSet.mp he₀_mem with ⟨⟨u, hu⟩, ⟨w', hw'⟩, hab⟩
        simp only [Sym2.map_mk, Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj]
        exact ⟨⟨u, by change blockVert r (f₀ u) = blockVert r a; rw [hu]⟩,
          ⟨w', by change blockVert r (f₀ w') = blockVert r b; rw [hw']⟩, hblock_adj.mpr hab⟩
    · rintro K ⟨hK_ord, hall⟩
      rcases isOrderedInducedCopy_iff_exists_orderedEmbedding.mp hK_ord with ⟨g, rfl⟩
      have hv_in_g : v ∈ Set.range g := by
        have hed0 : s(v, w.getVert 1) ∈ w.edges :=
          (Walk.mk_mem_edges_iff_exists w).mpr ⟨0, by have := hw.three_le_length; omega, by simp⟩
        exact g.toSubgraph.edge_vert (hall _ hed0)
      obtain ⟨u₀, hu₀⟩ := hv_in_g
      have hreach_g : ∀ u : ThetaVert k l, ∃ y : Fin (N r), g u = blockVert r y := by
        intro u
        obtain ⟨p⟩ := (thetaGraph_connected hk (by omega : 1 ≤ l)).preconnected u₀ u
        obtain ⟨y, _, _, hy_eq, _⟩ := hsame_block (p.map g.toRelEmbedding.toRelHom)
          (hu₀.trans hv_block)
        exact ⟨y, hy_eq.symm⟩
      choose g₀_fun hg₀_fun using hreach_g
      let g₀ : OrderedEmbedding (thetaGraph k l) (H r) :=
        OrderedEmbedding.ofStrictMono g₀_fun
          (fun a b hab ↦ by
            have hlt := g.strictMono hab
            rw [hg₀_fun a, hg₀_fun b] at hlt
            change embedBlock N ⟨r, g₀_fun a⟩ < embedBlock N ⟨r, g₀_fun b⟩ at hlt
            rw [embedBlock_lt_iff] at hlt
            rcases hlt with hlt_r | ⟨_, hlt_x⟩
            · omega
            · exact hlt_x)
          (fun {a b} ↦ by
            rw [← hblock_adj, ← hg₀_fun a, ← hg₀_fun b]
            exact g.map_adj_iff)
      have hg_eq : (blockEmb r).comp g₀ = g := by
        ext u; exact congrArg Subtype.val (hg₀_fun u).symm
      have hK₀_eq : g₀.toSubgraph = f₀.toSubgraph := by
        apply huniq₀ g₀.toSubgraph
        refine ⟨isOrderedInducedCopy_iff_exists_orderedEmbedding.mpr ⟨g₀, rfl⟩, ?_⟩
        intro e₀ he₀
        have he_mem := hall (Sym2.map (blockHom r) e₀) (by
          rw [← Walk.edges_copy w hv_block hv_block, ← hw_r_map, Walk.edges_map]
          exact List.mem_map_of_mem he₀)
        induction e₀ using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Subgraph.mem_edgeSet, OrderedEmbedding.toSubgraph_adj] at he_mem ⊢
          rcases he_mem with ⟨⟨u, hu⟩, ⟨w', hw'⟩, hab⟩
          rw [← hg_eq, OrderedEmbedding.comp_apply] at hu hw'
          have hu' : g₀ u = a := (blockEmb r).injective hu
          have hw'' : g₀ w' = b := (blockEmb r).injective hw'
          exact ⟨⟨u, hu'⟩, ⟨w', hw''⟩, hblock_adj.mp hab⟩
      have hrange_eq : Set.range g = Set.range f := by
        rw [← hg_eq]
        change Set.range ((blockEmb r) ∘ g₀) = Set.range ((blockEmb r) ∘ f₀)
        rw [Set.range_comp, Set.range_comp]
        have hverts : g₀.toSubgraph.verts = f₀.toSubgraph.verts := congrArg Subgraph.verts hK₀_eq
        simp only [OrderedEmbedding.toSubgraph_verts] at hverts
        rw [hverts]
      refine Subgraph.ext hrange_eq (funext₂ fun u v ↦ propext ?_)
      simp [OrderedEmbedding.toSubgraph_adj, hrange_eq]
  · rintro ⟨f⟩
    obtain ⟨⟨r, x₀⟩, hstart_eq⟩ := (f .start).2
    have hstart_block : f .start = blockVert r x₀ := Subtype.ext hstart_eq.symm
    have hreach : ∀ u : ThetaVert k (l + 1), ∃ y : Fin (N r), f u = blockVert r y := by
      intro u
      obtain ⟨p⟩ := (thetaGraph_connected hk (by omega : 1 ≤ l + 1)).preconnected .start u
      obtain ⟨y, _, _, hy_eq, _⟩ := hsame_block (p.map f.toHom) hstart_block
      exact ⟨y, hy_eq.symm⟩
    choose f₀ hf₀ using hreach
    have hf₀_inj : Function.Injective f₀ := fun a b hab ↦
      f.injective (show f.toHom a = f.toHom b by
        change f a = f b; rw [hf₀ a, hf₀ b, hab])
    have hf₀_adj : ∀ {a b : ThetaVert k (l + 1)},
        (thetaGraph k (l + 1)).Adj a b → (H r).Adj (f₀ a) (f₀ b) := fun {a b} hab ↦ by
      rw [← hblock_adj, ← hf₀ a, ← hf₀ b]
      exact f.toHom.map_adj hab
    exact hH_no_thetaSucc r ⟨⟨f₀, hf₀_adj⟩, hf₀_inj⟩

/-- **Proposition 2.1** (`\label{prop:21}` of `arXiv:2409.04809`): assuming
`SimpleGraph.OrderedGirthRamsey` as an explicit `(hGRT : OrderedGirthRamsey)` `: Prop`
hypothesis (adapting Theorem 13.12 and Section 3.5 of the unrefereed 2023 preprint
`arXiv:2308.15589` to ordered graphs per `main.tex:737-749`), for all integers `k, l ≥ 2` and
`s ≥ 2 * k`, there exist an infinite vertex set `V ⊆ ℕ` and an ordered simple graph
`G : SimpleGraph V` such that:
1. Every finite edge-coloring (`1 ≤ r`) of `G` yields a monochromatic ordered induced copy of
   $\Theta_{k,\ell}$.
2. Every induced (chordless) cycle in `G` of length at most `s` has length `2 * k` and has its
   edges contained in a unique ordered induced copy of $\Theta_{k,\ell}$ in `G`. -/
theorem proposition_2_1 (hGRT : OrderedGirthRamsey)
    {k l s : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hs : 2 * k ≤ s) :
    ∃ (V : Set ℕ) (G : SimpleGraph V),
      V.Infinite ∧ HasOrderedThetaRamsey G k l ∧ HasUniqueShortCycleThetaCopy G k l s :=
  let ⟨V, G, hV, hR, hC, _⟩ := proposition_2_1_no_thetaSucc hGRT hk hl hs
  ⟨V, G, hV, hR, hC⟩

end Papers.arxiv_2409_04809
