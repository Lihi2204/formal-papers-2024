module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
import Mathlib.Tactic.Linarith

/-!
# Appendix A Lemma, Strong Chordality, and Theorem 1

This module formalizes Appendix A (`main.tex:552-569`), Theorem 1 (`thm:RDVstronglyChordal`,
`main.tex:268-271`), and the strong-chordality characterization (`main.tex:160-164, 258`) of Biedl
and Gokhale, "Finding maximum matchings in RDV graphs efficiently" (`arXiv:2406.03632`), proved
unconditionally under standard Lean axioms.

## Main definitions

* `closedNeighborSet`: closed neighborhood `N[v] = {v} ∪ N(v)` (`main.tex:554`).
* `IsSimpleVertex`: Farber's simple vertex (`main.tex:554-556`) — `N[v]` is a clique whose closed
  neighborhoods are linearly ordered by set inclusion.
* `IsOrderedStrongElimination`: ordered strong elimination ordering (Farber 1983,
  Dahlhaus–Karpinski 1998).
* `HasOddChord`, `IsStronglyChordal`: chordal graphs where every even cycle of length `≥ 6` has
  an odd chord (`main.tex:161-164`).

## Main results

* `rdv_max_top_depth_closedNeighborSet_mono`: in an RDV representation, the closed neighborhoods
  of neighbors of a maximum-`y(t(·))` vertex `v₁` are nested by decreasing `y(t(·))`.
* `rdv_max_top_depth_isSimpleVertex`: **Appendix A Lemma (`main.tex:558-560`)** — a vertex `v₁`
  maximizing `y(t(v₁))` in an RDV representation is simple (`IsSimpleVertex`).
* `rdv_bottomUp_isOrderedStrongElimination`, `IsOrderedStrongElimination.isStronglyChordal`,
  `IsRDVGraph.isStronglyChordal`: every bottom-up enumeration of an RDV graph is an ordered strong
  elimination ordering, and every finite RDV graph is strongly chordal (`main.tex:258`).
* `greedyMatching_isMaximumMatching_of_isOrderedStrongElimination`: Dahlhaus–Karpinski (1998)
  optimality of Algorithm 1 along any ordered strong elimination ordering.
* `rdv_greedyMatching_isMaximumMatching`, `rdv_delayedGreedyMatching_isMaximumMatching`:
  **Theorem 1 (`thm:RDVstronglyChordal`, `main.tex:268-271`)** — Algorithm 1 and Algorithm 2
  applied to any bottom-up enumeration of an RDV graph return a maximum matching
  (`SimpleGraph.Subgraph.IsMaximumMatching`).
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph

/-! ## Closed neighborhoods, simple vertices, and strongly chordal graphs -/

section StronglyChordal

variable {V U : Type*} {G : SimpleGraph V} {T : SimpleGraph U} {root : U}

/-- The closed neighborhood `N[v] = {v} ∪ N(v)` of a vertex `v` in `G` (`main.tex:554`). -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

@[simp]
theorem mem_closedNeighborSet {v w : V} :
    w ∈ closedNeighborSet G v ↔ w = v ∨ G.Adj v w :=
  Iff.rfl

theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v :=
  Or.inl rfl

theorem neighborSet_subset_closedNeighborSet (G : SimpleGraph V) (v : V) :
    G.neighborSet v ⊆ closedNeighborSet G v :=
  fun _ h ↦ Or.inr h

/-- A vertex `v` is *simple* (`main.tex:554-556`, Farber 1983) if the closed neighborhoods of
vertices in `N[v]` are pairwise comparable under set inclusion (which implies `N[v]` is a
clique). -/
def IsSimpleVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ closedNeighborSet G v → y ∈ closedNeighborSet G v →
    closedNeighborSet G x ⊆ closedNeighborSet G y ∨
      closedNeighborSet G y ⊆ closedNeighborSet G x

/-- Pairwise comparability of closed neighborhoods of vertices in `N[v]` for a simple vertex `v`. -/
theorem IsSimpleVertex.comparable {v x y : V} (hv : IsSimpleVertex G v)
    (hx : x ∈ closedNeighborSet G v) (hy : y ∈ closedNeighborSet G v) :
    closedNeighborSet G x ⊆ closedNeighborSet G y ∨
      closedNeighborSet G y ⊆ closedNeighborSet G x :=
  hv hx hy

/-- Every simple vertex has a clique closed neighborhood. -/
theorem IsSimpleVertex.isClique_closedNeighborSet {v : V} (hv : IsSimpleVertex G v) :
    G.IsClique (closedNeighborSet G v) := by
  intro x hx y hy hne
  rcases hv hx hy with hxy | hyx
  · rcases (mem_closedNeighborSet).mp (hxy (self_mem_closedNeighborSet G x)) with heq | hadj
    · exact (hne heq).elim
    · exact hadj.symm
  · rcases (mem_closedNeighborSet).mp (hyx (self_mem_closedNeighborSet G y)) with heq | hadj
    · exact (hne heq.symm).elim
    · exact hadj

/-- Every simple vertex is simplicial (`SimpleGraph.IsSimplicial`). -/
theorem IsSimpleVertex.isSimplicial {v : V} (hv : IsSimpleVertex G v) : G.IsSimplicial v := by
  rw [SimpleGraph.isSimplicial_iff]
  intro x hx y hy hne
  exact hv.isClique_closedNeighborSet (neighborSet_subset_closedNeighborSet G v hx)
    (neighborSet_subset_closedNeighborSet G v hy) hne

/-- An *ordered strong elimination ordering* (Farber 1983, Dahlhaus–Karpinski 1998) of `G`:
for `i ≤ j ≤ k` with `σ j, σ k ∈ N[σ i]`, every vertex `σ l` (`l ≥ i`) in `N[σ j]` also lies in
`N[σ k]`. -/
def IsOrderedStrongElimination (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
    σ j ∈ closedNeighborSet G (σ i) → σ k ∈ closedNeighborSet G (σ i) →
      ∀ ⦃l : Fin n⦄, i ≤ l → σ l ∈ closedNeighborSet G (σ j) → σ l ∈ closedNeighborSet G (σ k)

/-- Every ordered strong elimination ordering is a perfect elimination ordering
(`SimpleGraph.IsPerfectElimination`). -/
theorem IsOrderedStrongElimination.isPerfectElimination {n : ℕ} {σ : Fin n ≃ V}
    (h : IsOrderedStrongElimination G σ) : G.IsPerfectElimination σ := by
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_j hadj_k
  rcases le_total j k with hle | hle
  · have hmem := h (le_of_lt hij) hle (Or.inr hadj_j) (Or.inr hadj_k) (le_of_lt hij)
      (self_mem_closedNeighborSet G (σ j))
    rcases mem_closedNeighborSet.mp hmem with heq | hadj
    · exact (hjk (σ.injective heq)).elim
    · exact hadj.symm
  · have hmem := h (le_of_lt hik) hle (Or.inr hadj_k) (Or.inr hadj_j) (le_of_lt hik)
      (self_mem_closedNeighborSet G (σ k))
    rcases mem_closedNeighborSet.mp hmem with heq | hadj
    · exact (hjk (σ.injective heq.symm)).elim
    · exact hadj

/-- A closed walk `c` has an *odd chord* (`main.tex:163-164`) if there exist two vertices on `c`
at odd distance along `c` joined by an edge not in `c.edges`. -/
def HasOddChord {u : V} (c : G.Walk u u) : Prop :=
  ∃ i j : ℕ, i < j ∧ j < c.length ∧ Odd (j - i) ∧
    G.Adj (c.getVert i) (c.getVert j) ∧ s(c.getVert i, c.getVert j) ∉ c.edges

theorem hasOddChord_iff {u : V} {c : G.Walk u u} :
    HasOddChord c ↔
      ∃ i j : ℕ, i < j ∧ j < c.length ∧ Odd (j - i) ∧
        G.Adj (c.getVert i) (c.getVert j) ∧ s(c.getVert i, c.getVert j) ∉ c.edges :=
  Iff.rfl

/-- A graph `G` is *strongly chordal* (`main.tex:160-164`) if it is chordal and every even-length
cycle of length at least `6` has an odd chord. -/
def IsStronglyChordal (G : SimpleGraph V) : Prop :=
  G.IsChordal ∧ ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → Even c.length → 6 ≤ c.length →
    HasOddChord c

theorem IsStronglyChordal.hasOddChord_of_isCycle (h : IsStronglyChordal G) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (heven : Even c.length) (hlen : 6 ≤ c.length) :
    HasOddChord c :=
  h.2 hc heven hlen

private theorem getVert_mod_adj_next {u : V} {c : G.Walk u u} (hlen : 2 ≤ c.length) (k : ℕ) :
    G.Adj (c.getVert (k % c.length)) (c.getVert ((k + 1) % c.length)) := by
  have hlt : k % c.length < c.length := Nat.mod_lt k (by omega)
  have h1 : 1 % c.length = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases hlast : k % c.length + 1 < c.length
  · have hmod : (k + 1) % c.length = k % c.length + 1 := by
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hlast]
    rw [hmod]
    exact c.adj_getVert_succ hlt
  · have heq : k % c.length + 1 = c.length := by omega
    have hmod : (k + 1) % c.length = 0 := by
      rw [Nat.add_mod, h1, heq, Nat.mod_self]
    rw [hmod, Walk.getVert_zero]
    have hlast_adj := c.adj_getVert_succ hlt
    rwa [heq, Walk.getVert_length] at hlast_adj

private theorem mem_edges_iff_exists_getVert {u v : V} (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ k < p.length, e = s(p.getVert k, p.getVert (k + 1)) := by
  induction p with
  | nil => simp
  | @cons a b c hab rest ih =>
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · exact ⟨k + 1, Nat.succ_lt_succ hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp)
      | succ k => exact Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, rfl⟩

private theorem cycle_getVert_inj {u : V} {c : G.Walk u u} (hc : c.IsCycle) {i j : ℕ}
    (hi : i < c.length) (hj : j < c.length) (heq : c.getVert i = c.getVert j) : i = j := by
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget : ∀ k (hk : k < c.length),
      c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
    intro k hk
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · exact hj0.symm
    · have h1 : c.support.tail[c.length - 1]'(by omega) = u := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega), Walk.getVert_length]
      have h2 : c.support.tail[j - 1]'(by omega) = u := by
        rw [hget (j - 1) (by omega), Nat.sub_add_cancel (by omega), ← heq, Walk.getVert_zero]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h2.trans h1.symm)
      omega
  · by_cases hj0 : j = 0
    · subst hj0
      have h1 : c.support.tail[c.length - 1]'(by omega) = u := by
        rw [hget (c.length - 1) (by omega), Nat.sub_add_cancel (by omega), Walk.getVert_length]
      have h2 : c.support.tail[i - 1]'(by omega) = u := by
        rw [hget (i - 1) (by omega), Nat.sub_add_cancel (by omega), heq, Walk.getVert_zero]
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (h2.trans h1.symm)
      omega
    · have h1 : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
        rw [hget (i - 1) (by omega), hget (j - 1) (by omega),
          Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
        exact heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp h1
      omega

private theorem mod_add_three_cases {L a b : ℕ} (hL : 6 ≤ L) (ha : a < L)
    (h : (a + 3) % L = b) : (a + 3 = b) ∨ (b + L = a + 3) := by
  by_cases hlt : a + 3 < L
  · left; rwa [Nat.mod_eq_of_lt hlt] at h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private theorem cycle_notMem_edges_of_dist_three {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hlen : 6 ≤ c.length) {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hdist : (a + 3) % c.length = b ∨ (b + 3) % c.length = a) :
    s(c.getVert a, c.getVert b) ∉ c.edges := by
  intro hmem
  rw [mem_edges_iff_exists_getVert] at hmem
  obtain ⟨k, hk, heq⟩ := hmem
  have hk1 : (k + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  have hgk1 : c.getVert (k + 1) = c.getVert ((k + 1) % c.length) := by
    by_cases hlt : k + 1 < c.length
    · rw [Nat.mod_eq_of_lt hlt]
    · have hk_eq : k + 1 = c.length := by omega
      rw [hk_eq, Nat.mod_self, Walk.getVert_length, Walk.getVert_zero]
  rw [hgk1, Sym2.eq_iff] at heq
  have hstep : (k + 1) % c.length = k + 1 ∨ (k + 1 = c.length ∧ (k + 1) % c.length = 0) := by
    by_cases hlt : k + 1 < c.length
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · exact Or.inr ⟨by omega, by rw [show k + 1 = c.length by omega, Nat.mod_self]⟩
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hka := cycle_getVert_inj hc ha hk h1
    have hk1b := cycle_getVert_inj hc hb hk1 h2
    subst hka; subst hk1b
    rcases hdist with h | h
    · rcases mod_add_three_cases hlen ha h with h' | h' <;>
        rcases hstep with hs | ⟨hs1, hs2⟩ <;> omega
    · rcases mod_add_three_cases hlen hb h with h' | h' <;>
        rcases hstep with hs | ⟨hs1, hs2⟩ <;> omega
  · have hkb := cycle_getVert_inj hc hb hk h2
    have hk1a := cycle_getVert_inj hc ha hk1 h1
    subst hkb; subst hk1a
    rcases hdist with h | h
    · rcases mod_add_three_cases hlen ha h with h' | h' <;>
        rcases hstep with hs | ⟨hs1, hs2⟩ <;> omega
    · rcases mod_add_three_cases hlen hb h with h' | h' <;>
        rcases hstep with hs | ⟨hs1, hs2⟩ <;> omega

/-- Every graph admitting an ordered strong elimination ordering is strongly chordal. -/
theorem IsOrderedStrongElimination.isStronglyChordal {n : ℕ} {σ : Fin n ≃ V}
    (h : IsOrderedStrongElimination G σ) : IsStronglyChordal G := by
  have : Fintype V := Fintype.ofEquiv (Fin n) σ
  refine ⟨?_, ?_⟩
  · have hcard : Fintype.card V = n := by
      rw [← Fintype.card_fin n]; exact Fintype.card_congr σ.symm
    have hpeo : G.IsPerfectElimination ((finCongr hcard).trans σ) := by
      have := h.isPerfectElimination
      subst hcard
      simpa using this
    exact SimpleGraph.isChordal_iff_exists_isPerfectElimination.mpr ⟨_, hpeo⟩
  · intro u c hc heven hlen
    set L := c.length with hL_def
    have hL2 : 2 ≤ L := by omega
    obtain ⟨r, _, hr_min⟩ :=
      (Finset.univ : Finset (Fin L)).exists_min_image
        (fun idx : Fin L ↦ (σ.symm (c.getVert idx.val)).val)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let idx := fun t : ℕ ↦ (r.val + t) % L
    have hidx_lt : ∀ t, idx t < L := fun t ↦ Nat.mod_lt _ (by omega)
    have hmin : ∀ t, σ.symm (c.getVert r.val) ≤ σ.symm (c.getVert (idx t)) := fun t ↦
      Fin.le_def.mpr (hr_min ⟨idx t, hidx_lt t⟩ (Finset.mem_univ _))
    have hadj01 : G.Adj (c.getVert r.val) (c.getVert (idx 1)) := by
      have := getVert_mod_adj_next (c := c) hL2 r.val
      simpa [idx, ← hL_def, Nat.mod_eq_of_lt r.isLt] using this
    have hadj12 : G.Adj (c.getVert (idx 1)) (c.getVert (idx 2)) := by
      have := getVert_mod_adj_next (c := c) hL2 (r.val + 1)
      simpa [idx, ← hL_def, Nat.add_assoc] using this
    have hadjL10 : G.Adj (c.getVert (idx (L - 1))) (c.getVert r.val) := by
      have := getVert_mod_adj_next (c := c) hL2 (r.val + (L - 1))
      have hadd : (r.val + (L - 1) + 1) % L = r.val := by
        rw [show r.val + (L - 1) + 1 = r.val + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt r.isLt]
      simpa [idx, ← hL_def, hadd] using this
    have hadjL2L1 : G.Adj (c.getVert (idx (L - 2))) (c.getVert (idx (L - 1))) := by
      have := getVert_mod_adj_next (c := c) hL2 (r.val + (L - 2))
      have hadd : r.val + (L - 2) + 1 = r.val + (L - 1) := by omega
      simpa [idx, ← hL_def, hadd] using this
    have hmake : ∀ a b : ℕ, a < L → b < L →
        ((a + 3) % L = b ∨ (b + 3) % L = a) →
        G.Adj (c.getVert a) (c.getVert b) → HasOddChord c := by
      intro a b ha hb hdist hab
      have hnotMem := cycle_notMem_edges_of_dist_three hc hlen ha hb hdist
      obtain ⟨k, hk⟩ := heven
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · refine ⟨a, b, hlt, hb, ?_, hab, hnotMem⟩
        rcases hdist with hd | hd
        · rcases mod_add_three_cases hlen ha hd with h' | h'
          · exact ⟨1, by omega⟩
          · exact ⟨k - 2, by omega⟩
        · rcases mod_add_three_cases hlen hb hd with h' | h'
          · exact ⟨1, by omega⟩
          · exact ⟨k - 2, by omega⟩
      · exact (G.loopless.irrefl _ hab).elim
      · refine ⟨b, a, hgt, ha, ?_, hab.symm, by rwa [Sym2.eq_swap]⟩
        rcases hdist with hd | hd
        · rcases mod_add_three_cases hlen ha hd with h' | h'
          · exact ⟨1, by omega⟩
          · exact ⟨k - 2, by omega⟩
        · rcases mod_add_three_cases hlen hb hd with h' | h'
          · exact ⟨1, by omega⟩
          · exact ⟨k - 2, by omega⟩
    rcases le_total (σ.symm (c.getVert (idx 1))) (σ.symm (c.getVert (idx (L - 1)))) with hle | hle
    · have hmem := h (hmin 1) hle
        (by simpa [mem_closedNeighborSet] using Or.inr hadj01)
        (by simpa [mem_closedNeighborSet] using Or.inr hadjL10.symm)
        (hmin 2) (by simpa [mem_closedNeighborSet] using Or.inr hadj12)
      simp only [Equiv.apply_symm_apply, mem_closedNeighborSet] at hmem
      have hne : c.getVert (idx 2) ≠ c.getVert (idx (L - 1)) := by
        intro heq
        have hinj := cycle_getVert_inj hc (hidx_lt 2) (hidx_lt (L - 1)) heq
        have : (r.val + (L - 1) + 1) % L = r.val := by
          rw [show r.val + (L - 1) + 1 = r.val + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt r.isLt]
        have h2 : (r.val + 2) % L = (r.val + (L - 1)) % L := hinj
        have : ((r.val + 2) + 1) % L = r.val := by
          rw [Nat.add_mod, h2, ← Nat.add_mod]; exact this
        have h3 : (r.val + 3) % L = r.val := by simpa [Nat.add_assoc] using this
        rcases mod_add_three_cases hlen r.isLt h3 with h' | h' <;> omega
      have hadj : G.Adj (c.getVert (idx (L - 1))) (c.getVert (idx 2)) := hmem.resolve_left hne
      exact hmake (idx (L - 1)) (idx 2) (hidx_lt _) (hidx_lt _)
        (Or.inl (by
          simp only [idx]
          rw [Nat.mod_add_mod, show r.val + (L - 1) + 3 = (r.val + 2) + L by omega,
            Nat.add_mod_right]))
        hadj
    · have hmem := h (hmin (L - 1)) hle
        (by simpa [mem_closedNeighborSet] using Or.inr hadjL10.symm)
        (by simpa [mem_closedNeighborSet] using Or.inr hadj01)
        (hmin (L - 2)) (by simpa [mem_closedNeighborSet] using Or.inr hadjL2L1.symm)
      simp only [Equiv.apply_symm_apply, mem_closedNeighborSet] at hmem
      have hne : c.getVert (idx (L - 2)) ≠ c.getVert (idx 1) := by
        intro heq
        have hinj := cycle_getVert_inj hc (hidx_lt (L - 2)) (hidx_lt 1) heq
        have hstep2 : ((r.val + (L - 2)) + 2) % L = r.val := by
          rw [show r.val + (L - 2) + 2 = r.val + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt r.isLt]
        have h2 : (r.val + (L - 2)) % L = (r.val + 1) % L := hinj
        have h3 : (r.val + 3) % L = r.val := by
          rw [show r.val + 3 = (r.val + 1) + 2 by omega, Nat.add_mod, ← h2, ← Nat.add_mod]
          exact hstep2
        rcases mod_add_three_cases hlen r.isLt h3 with h' | h' <;> omega
      have hadj : G.Adj (c.getVert (idx 1)) (c.getVert (idx (L - 2))) := hmem.resolve_left hne
      exact hmake (idx 1) (idx (L - 2)) (hidx_lt _) (hidx_lt _)
        (Or.inr (by
          simp only [idx]
          rw [Nat.mod_add_mod, show r.val + (L - 2) + 3 = (r.val + 1) + L by omega,
            Nat.add_mod_right]))
        hadj

end StronglyChordal

/-! ## Appendix A: Simple vertices and strong elimination orderings in RDV graphs -/

section AppendixA

variable {V U : Type*} {G : SimpleGraph V} {T : SimpleGraph U} {root : U}

/-- In an RDV representation, if `v₁` maximizes `y(t(v₁))`, then `t(v₁)` belongs to `P(w)` for
every `w ∈ N[v₁]`. -/
theorem rdv_max_top_depth_top_mem_closedNeighbor (R : RDVRep G T root) {v₁ : V}
    (hmax : ∀ w : V, T.dist root (R.topNode w) ≤ T.dist root (R.topNode v₁))
    {w : V} (hw : w ∈ closedNeighborSet G v₁) :
    R.topNode v₁ ∈ R.subtree w := by
  rcases mem_closedNeighborSet.mp hw with rfl | hadj
  · rw [← R.top_eq_topNode]
    exact R.top_mem w
  · have hinter : (R.subtree v₁ ∩ R.subtree w).Nonempty := ((R.adj_iff v₁ w).mp hadj).2
    have htop := R.top_mem_of_inter_of_dist_le hinter (by simpa [R.top_eq_topNode] using hmax w)
    simpa [R.top_eq_topNode] using htop

/-- In an RDV representation, if `v₁` maximizes `y(t(v₁))`, then for any `w₁, w₂ ∈ N[v₁]` with
`y(t(w₂)) ≤ y(t(w₁))`, we have `N[w₁] ⊆ N[w₂]`. -/
theorem rdv_max_top_depth_closedNeighborSet_mono (R : RDVRep G T root) {v₁ : V}
    (hmax : ∀ w : V, T.dist root (R.topNode w) ≤ T.dist root (R.topNode v₁))
    {w₁ w₂ : V} (hw₁ : w₁ ∈ closedNeighborSet G v₁) (hw₂ : w₂ ∈ closedNeighborSet G v₁)
    (hdist : T.dist root (R.topNode w₂) ≤ T.dist root (R.topNode w₁)) :
    closedNeighborSet G w₁ ⊆ closedNeighborSet G w₂ := by
  have ht₁_w₁ : R.topNode v₁ ∈ R.subtree w₁ := rdv_max_top_depth_top_mem_closedNeighbor R hmax hw₁
  have ht₁_w₂ : R.topNode v₁ ∈ R.subtree w₂ := rdv_max_top_depth_top_mem_closedNeighbor R hmax hw₂
  rw [R.mem_subtree_iff] at ht₁_w₁ ht₁_w₂
  have htw₂_tw₁ : R.isTree.IsAncestor root (R.topNode w₂) (R.topNode w₁) :=
    (isAncestor_iff_dist_le_of_common_descendant R.isTree ht₁_w₂.1 ht₁_w₁.1).mpr hdist
  intro z hz
  rw [mem_closedNeighborSet] at hz ⊢
  by_cases hzw₂ : z = w₂
  · exact Or.inl hzw₂
  · refine Or.inr ?_
    rw [R.adj_iff w₂ z]
    refine ⟨Ne.symm hzw₂, ?_⟩
    rcases hz with rfl | hadj
    · exact ⟨R.topNode v₁, (R.mem_subtree_iff w₂).mpr ht₁_w₂, (R.mem_subtree_iff z).mpr ht₁_w₁⟩
    · obtain ⟨u, hu₁, huz⟩ := ((R.adj_iff w₁ z).mp hadj).2
      rw [R.mem_subtree_iff] at hu₁ huz
      rcases le_or_gt (T.dist root u) (T.dist root (R.topNode v₁)) with hle | hlt
      · have hu_tv₁ : R.isTree.IsAncestor root u (R.topNode v₁) :=
          (isAncestor_iff_dist_le_of_common_descendant R.isTree hu₁.2 ht₁_w₁.2).mpr hle
        have hu_w₂ : u ∈ R.subtree w₂ := by
          rw [R.mem_subtree_iff]
          exact ⟨R.isTree.isAncestor_trans htw₂_tw₁ hu₁.1,
            R.isTree.isAncestor_trans hu_tv₁ ht₁_w₂.2⟩
        exact ⟨u, hu_w₂, (R.mem_subtree_iff z).mpr huz⟩
      · have htv₁_u : R.isTree.IsAncestor root (R.topNode v₁) u :=
          (isAncestor_iff_dist_le_of_common_descendant R.isTree ht₁_w₁.2 hu₁.2).mpr (le_of_lt hlt)
        have htz_tv₁ : R.isTree.IsAncestor root (R.topNode z) (R.topNode v₁) :=
          (isAncestor_iff_dist_le_of_common_descendant R.isTree huz.1 htv₁_u).mpr (hmax z)
        have htv₁_z : R.topNode v₁ ∈ R.subtree z := by
          rw [R.mem_subtree_iff]
          exact ⟨htz_tv₁, R.isTree.isAncestor_trans htv₁_u huz.2⟩
        exact ⟨R.topNode v₁, (R.mem_subtree_iff w₂).mpr ht₁_w₂, htv₁_z⟩

/-- **Appendix A Lemma (`main.tex:558-560`)**: Let `G` be a graph with an RDV representation.
Then any vertex `v₁` maximizing `y(t(v₁))` is a simple vertex (`IsSimpleVertex`). -/
theorem rdv_max_top_depth_isSimpleVertex (R : RDVRep G T root) {v₁ : V}
    (hmax : ∀ w : V, T.dist root (R.topNode w) ≤ T.dist root (R.topNode v₁)) :
    IsSimpleVertex G v₁ := by
  intro x y hx hy
  rcases le_total (T.dist root (R.topNode y)) (T.dist root (R.topNode x)) with h | h
  · exact Or.inl (rdv_max_top_depth_closedNeighborSet_mono R hmax hx hy h)
  · exact Or.inr (rdv_max_top_depth_closedNeighborSet_mono R hmax hy hx h)

/-- Every bottom-up enumeration of an RDV graph is an ordered strong elimination ordering. -/
theorem rdv_bottomUp_isOrderedStrongElimination (R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V)
    (hbu : R.IsBottomUpOrder σ) : IsOrderedStrongElimination G σ := by
  intro i j k hij hjk hj hk l hil hl
  let S : Set V := {v : V | i ≤ σ.symm v}
  let R' : RDVRep (G.induce S) T root := R.induce S
  have hiS : σ i ∈ S := by simp [S]
  have hjS : σ j ∈ S := by simp [S, hij]
  have hkS : σ k ∈ S := by simp [S, le_trans hij hjk]
  have hlS : σ l ∈ S := by simp [S, hil]
  have hmax : ∀ w : S, T.dist root (R'.topNode w) ≤ T.dist root (R'.topNode ⟨σ i, hiS⟩) := by
    intro w
    have hw : i ≤ σ.symm w.1 := w.2
    have hle := hbu.dist_le hw
    simpa [R', R.top_eq_topNode] using hle
  have hmem_ind : ∀ (a b : S), b ∈ closedNeighborSet (G.induce S) a ↔
      b.1 ∈ closedNeighborSet G a.1 := by
    intro a b
    simp [mem_closedNeighborSet, Subtype.ext_iff]
  have hdist : T.dist root (R'.topNode ⟨σ k, hkS⟩) ≤ T.dist root (R'.topNode ⟨σ j, hjS⟩) := by
    simpa [R', R.top_eq_topNode] using hbu.dist_le hjk
  have hsub := rdv_max_top_depth_closedNeighborSet_mono R' hmax
    ((hmem_ind ⟨σ i, hiS⟩ ⟨σ j, hjS⟩).mpr hj)
    ((hmem_ind ⟨σ i, hiS⟩ ⟨σ k, hkS⟩).mpr hk) hdist
  exact (hmem_ind ⟨σ k, hkS⟩ ⟨σ l, hlS⟩).mp (hsub ((hmem_ind ⟨σ j, hjS⟩ ⟨σ l, hlS⟩).mpr hl))

/-- Every finite RDV graph is strongly chordal (Farber 1982; `main.tex:258`). -/
theorem IsRDVGraph.isStronglyChordal [Finite V] (h : IsRDVGraph G) : IsStronglyChordal G := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨_, _, _, ⟨R⟩⟩ := isRDVGraph_iff.mp h
  obtain ⟨σ, hbu⟩ := R.exists_isBottomUpOrder
  exact (rdv_bottomUp_isOrderedStrongElimination R σ hbu).isStronglyChordal

end AppendixA

/-! ## Dahlhaus–Karpinski optimality of greedy matching and Theorem 1 -/

section GreedyOptimality

variable {n : ℕ}

/-- A set of undirected edges `E : Finset (Sym2 (Fin n))` is a valid matching supported on a vertex
list `L` if every edge is an edge of `G`, both endpoints lie in `L`, and distinct edges share no
vertex. -/
private structure IsEdgeMatchingOn (G : SimpleGraph (Fin n)) (L : List (Fin n))
    (E : Finset (Sym2 (Fin n))) : Prop where
  mem_edgeSet : ∀ e ∈ E, e ∈ G.edgeSet
  mem_list : ∀ e ∈ E, ∀ v ∈ e, v ∈ L
  disjoint : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂

/-- Ordered strong elimination property restricted to a vertex list `L`. -/
private def IsOrderedStrongElimList (G : SimpleGraph (Fin n)) (L : List (Fin n)) : Prop :=
  ∀ ⦃a b c d : Fin n⦄, a ∈ L → b ∈ L → c ∈ L → d ∈ L →
    a ≤ b → b ≤ c → a ≤ d →
    (b = a ∨ G.Adj a b) → (c = a ∨ G.Adj a c) → (d = b ∨ G.Adj b d) →
      (d = c ∨ G.Adj c d)

private theorem isOrderedStrongElimList_sublist {G : SimpleGraph (Fin n)} {L₁ L₂ : List (Fin n)}
    (hsub : L₁.Sublist L₂) (h : IsOrderedStrongElimList G L₂) :
    IsOrderedStrongElimList G L₁ :=
  fun _ _ _ _ ha hb hc hd ↦ h (hsub.subset ha) (hsub.subset hb) (hsub.subset hc) (hsub.subset hd)

private theorem card_filter_notMem_vertex_le {E : Finset (Sym2 (Fin n))} {G : SimpleGraph (Fin n)}
    {L : List (Fin n)} (hE : IsEdgeMatchingOn G L E) (v : Fin n) :
    (E.filter (fun e ↦ v ∈ e)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  by_contra hne
  exact hE.disjoint e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne v
    (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2

private theorem exists_partner_of_mem_edge {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeSet) {v : Fin n} (hv : v ∈ e) :
    ∃ w : Fin n, e = s(v, w) ∧ G.Adj v w := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨y, rfl, he⟩
    · exact ⟨x, Sym2.eq_swap, he.symm⟩

/-- Key greedy-choice swap lemma (Dahlhaus–Karpinski 1998): on a list `a :: rest` satisfying the
ordered strong elimination property, if `b` is the first neighbor of `a` in `rest`, then any
matching `E` on `a :: rest` can be transformed into a matching `E'` on `rest.erase b` with
`E.card ≤ E'.card + 1`. -/
private theorem greedy_swap_bound (G : SimpleGraph (Fin n)) (a b : Fin n) (rest : List (Fin n))
    (hpw : (a :: rest).Pairwise (· < ·)) (hse : IsOrderedStrongElimList G (a :: rest))
    (hfind : firstAdj G a rest = some b) {E : Finset (Sym2 (Fin n))}
    (hE : IsEdgeMatchingOn G (a :: rest) E) :
    ∃ E' : Finset (Sym2 (Fin n)), IsEdgeMatchingOn G (rest.erase b) E' ∧ E.card ≤ E'.card + 1 := by
  classical
  have ha_lt : ∀ x ∈ rest, a < x := (List.pairwise_cons.mp hpw).1
  have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
  have hrest_nodup : rest.Nodup := hrest_pw.imp (fun h ↦ ne_of_lt h)
  have hb_mem : b ∈ rest := mem_of_firstAdj_eq_some hfind
  have hab : G.Adj a b := adj_of_firstAdj_eq_some hfind
  have hb_min : ∀ x ∈ rest, G.Adj a x → b ≤ x := by
    obtain ⟨K₁, K₂, hrest_eq, hK₁_nadj, _⟩ := firstAdj_eq_some_iff.mp hfind
    intro x hx hax
    rw [hrest_eq] at hx hrest_pw
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact (hK₁_nadj x hx1 hax).elim
    · rcases List.mem_cons.mp hx2 with rfl | hxK₂
      · exact le_rfl
      · have hpw2 : (b :: K₂).Pairwise (· < ·) :=
          hrest_pw.sublist (List.sublist_append_right K₁ (b :: K₂))
        exact le_of_lt ((List.pairwise_cons.mp hpw2).1 x hxK₂)
  let Ea := E.filter (fun e ↦ a ∈ e)
  let Eb := E.filter (fun e ↦ b ∈ e)
  let E0 := E.filter (fun e ↦ a ∉ e ∧ b ∉ e)
  have hE0_spec : IsEdgeMatchingOn G (rest.erase b) E0 := by
    refine ⟨fun e he ↦ hE.mem_edgeSet e (Finset.mem_filter.mp he).1, ?_,
      fun e₁ he₁ e₂ he₂ hne ↦
        hE.disjoint e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne⟩
    intro e he v hv
    obtain ⟨heE, hae, hbe⟩ := Finset.mem_filter.mp he
    have hvL := hE.mem_list e heE v hv
    have hva : v ≠ a := fun h ↦ hae (h ▸ hv)
    have hvb : v ≠ b := fun h ↦ hbe (h ▸ hv)
    rcases List.mem_cons.mp hvL with rfl | hv_rest
    · exact (hva rfl).elim
    · exact (hrest_nodup.mem_erase_iff).mpr ⟨hvb, hv_rest⟩
  have hpart : E = E0 ∪ (Ea ∪ Eb) := by
    ext e
    simp only [E0, Ea, Eb, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard_le : E.card ≤ E0.card + (Ea ∪ Eb).card := by
    calc E.card = (E0 ∪ (Ea ∪ Eb)).card := congrArg Finset.card hpart
      _ ≤ E0.card + (Ea ∪ Eb).card := Finset.card_union_le _ _
  by_cases hsmall : (Ea ∪ Eb).card ≤ 1
  · exact ⟨E0, hE0_spec, by omega⟩
  · have hEa_le : Ea.card ≤ 1 := card_filter_notMem_vertex_le hE a
    have hEb_le : Eb.card ≤ 1 := card_filter_notMem_vertex_le hE b
    have hunion_le : (Ea ∪ Eb).card ≤ Ea.card + Eb.card := Finset.card_union_le Ea Eb
    have hEa_eq : Ea.card = 1 := by omega
    have hEb_eq : Eb.card = 1 := by omega
    obtain ⟨ea, hea_eq⟩ := Finset.card_eq_one.mp hEa_eq
    obtain ⟨eb, heb_eq⟩ := Finset.card_eq_one.mp hEb_eq
    have hea_mem : ea ∈ Ea := hea_eq ▸ Finset.mem_singleton_self ea
    have heb_mem : eb ∈ Eb := heb_eq ▸ Finset.mem_singleton_self eb
    have hea_ne_eb : ea ≠ eb := by
      intro heq
      subst heq
      have : (Ea ∪ Eb).card = 1 := by simp [hea_eq, heb_eq]
      omega
    obtain ⟨u, rfl, hau⟩ := exists_partner_of_mem_edge
      (hE.mem_edgeSet ea (Finset.mem_filter.mp hea_mem).1) (Finset.mem_filter.mp hea_mem).2
    obtain ⟨w, rfl, hbw⟩ := exists_partner_of_mem_edge
      (hE.mem_edgeSet eb (Finset.mem_filter.mp heb_mem).1) (Finset.mem_filter.mp heb_mem).2
    have heaE : s(a, u) ∈ E := (Finset.mem_filter.mp hea_mem).1
    have hebE : s(b, w) ∈ E := (Finset.mem_filter.mp heb_mem).1
    have hu_mem : u ∈ a :: rest := hE.mem_list _ heaE u (Sym2.mem_mk_right a u)
    have hw_mem : w ∈ a :: rest := hE.mem_list _ hebE w (Sym2.mem_mk_right b w)
    have hua : u ≠ a := hau.ne.symm
    have hwa : w ≠ a := fun h ↦
      hE.disjoint _ heaE _ hebE hea_ne_eb a (Sym2.mem_mk_left a u) (h ▸ Sym2.mem_mk_right b w)
    have hub : u ≠ b := fun h ↦
      hE.disjoint _ heaE _ hebE hea_ne_eb b (h ▸ Sym2.mem_mk_right a u) (Sym2.mem_mk_left b w)
    have hwb : w ≠ b := hbw.ne.symm
    have huw : u ≠ w := fun h ↦
      hE.disjoint _ heaE _ hebE hea_ne_eb u (Sym2.mem_mk_right a u) (h ▸ Sym2.mem_mk_right b w)
    have hu_rest : u ∈ rest := (List.mem_cons.mp hu_mem).resolve_left hua
    have hw_rest : w ∈ rest := (List.mem_cons.mp hw_mem).resolve_left hwa
    have hbu : b ≤ u := hb_min u hu_rest hau
    have huw_adj : G.Adj u w := by
      have h := hse List.mem_cons_self (List.mem_cons_of_mem a hb_mem) hu_mem hw_mem
        (le_of_lt (ha_lt b hb_mem)) hbu (le_of_lt (ha_lt w hw_rest))
        (Or.inr hab) (Or.inr hau) (Or.inr hbw)
      exact h.resolve_left huw.symm
    have hsw_notMem_E0 : s(u, w) ∉ E0 := by
      intro hmem
      have hmemE : s(u, w) ∈ E := (Finset.mem_filter.mp hmem).1
      have hne : s(a, u) ≠ s(u, w) := by
        intro heq
        have ha_in : a ∈ s(u, w) := heq ▸ Sym2.mem_mk_left a u
        rcases Sym2.mem_iff.mp ha_in with rfl | rfl
        · exact hua rfl
        · exact hwa rfl
      exact hE.disjoint _ heaE _ hmemE hne u (Sym2.mem_mk_right a u) (Sym2.mem_mk_left u w)
    refine ⟨insert s(u, w) E0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact huw_adj
      · exact hE0_spec.mem_edgeSet e he'
    · intro e he v hv
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact (hrest_nodup.mem_erase_iff).mpr ⟨hub, hu_rest⟩
        · exact (hrest_nodup.mem_erase_iff).mpr ⟨hwb, hw_rest⟩
      · exact hE0_spec.mem_list e he' v hv
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      have hv_not_uw : ∀ e ∈ E0, u ∉ e ∧ w ∉ e := by
        intro e he
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have ha_not : a ∉ e := (Finset.mem_filter.mp he).2.1
        have hb_not : b ∉ e := (Finset.mem_filter.mp he).2.2
        have hne_a : s(a, u) ≠ e := fun h ↦ ha_not (h ▸ Sym2.mem_mk_left a u)
        have hne_b : s(b, w) ≠ e := fun h ↦ hb_not (h ▸ Sym2.mem_mk_left b w)
        exact ⟨hE.disjoint _ heaE _ heE hne_a u (Sym2.mem_mk_right a u),
          hE.disjoint _ hebE _ heE hne_b w (Sym2.mem_mk_right b w)⟩
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
        · exact (hv_not_uw e₂ he₂').1 hv₂
        · exact (hv_not_uw e₂ he₂').2 hv₂
      · rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
        · exact (hv_not_uw e₁ he₁').1 hv₁
        · exact (hv_not_uw e₁ he₁').2 hv₁
      · exact hE0_spec.disjoint e₁ he₁' e₂ he₂' hne v hv₁ hv₂
    · rw [Finset.card_insert_of_notMem hsw_notMem_E0]
      omega

/-- Optimality of `greedyPairsOn G L` on any strictly increasing list `L` satisfying the ordered
strong elimination property. -/
private theorem card_le_greedyPairsOn_of_isOrderedStrongElimList (G : SimpleGraph (Fin n)) :
    ∀ L : List (Fin n), L.Pairwise (· < ·) → IsOrderedStrongElimList G L →
      ∀ E : Finset (Sym2 (Fin n)), IsEdgeMatchingOn G L E →
        E.card ≤ (greedyPairsOn G L).card := by
  classical
  intro L hL hse
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    intro E hE
    cases L with
    | nil =>
      have hE_empty : E = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        induction e using Sym2.ind with
        | _ u v => exact List.not_mem_nil (hE.mem_list _ he u (Sym2.mem_mk_left u v))
      simp [hE_empty]
    | cons a rest =>
      have ha_lt : ∀ x ∈ rest, a < x := (List.pairwise_cons.mp hL).1
      have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
      have ha_notMem : a ∉ rest := fun h ↦ lt_irrefl a (ha_lt a h)
      have hrest_nodup : rest.Nodup := hrest_pw.imp (fun h ↦ ne_of_lt h)
      cases hfind : firstAdj G a rest with
      | none =>
        have hnone : ∀ x ∈ rest, ¬ G.Adj a x := firstAdj_eq_none_iff.mp hfind
        rw [greedyPairsOn_cons_none G a rest hnone]
        have hE_rest : IsEdgeMatchingOn G rest E := by
          refine ⟨hE.mem_edgeSet, ?_, hE.disjoint⟩
          intro e he v hv
          rcases List.mem_cons.mp (hE.mem_list e he v hv) with rfl | hv'
          · obtain ⟨w, rfl, haw⟩ := exists_partner_of_mem_edge (hE.mem_edgeSet e he) hv
            rcases List.mem_cons.mp (hE.mem_list _ he w (Sym2.mem_mk_right v w)) with rfl | hw'
            · exact (G.loopless.irrefl w haw).elim
            · exact (hnone w hw' haw).elim
          · exact hv'
        exact ih rest.length (by simp at hlen; omega) rest hrest_pw
          (isOrderedStrongElimList_sublist (List.sublist_cons_self a rest) hse) rfl E hE_rest
      | some b =>
        rw [greedyPairsOn_cons_some G a b rest ha_notMem hrest_nodup hfind]
        have hb_mem : b ∈ rest := mem_of_firstAdj_eq_some hfind
        have herase_len : (rest.erase b).length < k := by
          rw [List.length_erase_of_mem hb_mem]
          simp only [List.length_cons] at hlen
          omega
        have hnotMem_pair : (a, b) ∉ greedyPairsOn G (rest.erase b) := by
          intro hmem
          have h1 := ((greedyPairsOn_spec G (rest.erase b)
            (hrest_pw.sublist List.erase_sublist)).2 (a, b) hmem).1
          exact ha_notMem (List.mem_of_mem_erase h1)
        rw [Finset.card_insert_of_notMem hnotMem_pair]
        obtain ⟨E', hE', hcard⟩ := greedy_swap_bound G a b rest hL hse hfind hE
        have hih := ih (rest.erase b).length herase_len (rest.erase b)
          (hrest_pw.sublist List.erase_sublist)
          (isOrderedStrongElimList_sublist
            (List.erase_sublist.trans (List.sublist_cons_self a rest)) hse)
          rfl E' hE'
        omega

/-- **Dahlhaus–Karpinski (1998)** (unconditional under standard Lean axioms): on any finite graph
`G` with an ordered strong elimination ordering `σ : Fin n ≃ V`, Algorithm 1 (`greedyMatching G σ`)
returns a maximum matching of `G`. -/
theorem greedyMatching_isMaximumMatching_of_isOrderedStrongElimination {V : Type*}
    (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) (hse : IsOrderedStrongElimination G σ) :
    (greedyMatching G σ).IsMaximumMatching := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin n) σ
  rw [SimpleGraph.Subgraph.isMaximumMatching_iff_ncard]
  refine ⟨greedyMatching_isMatching G σ, fun M' hM' ↦ ?_⟩
  rw [ncard_edgeSet_greedyMatching]
  let G' : SimpleGraph (Fin n) := G.comap σ
  have hse_list : IsOrderedStrongElimList G' (List.finRange n) := by
    intro a b c d _ _ _ _ hab hbc had h1 h2 h3
    have hb : σ b ∈ closedNeighborSet G (σ a) := by
      rw [mem_closedNeighborSet]
      rcases h1 with rfl | h1'
      · exact Or.inl rfl
      · exact Or.inr h1'
    have hc : σ c ∈ closedNeighborSet G (σ a) := by
      rw [mem_closedNeighborSet]
      rcases h2 with rfl | h2'
      · exact Or.inl rfl
      · exact Or.inr h2'
    have hd : σ d ∈ closedNeighborSet G (σ b) := by
      rw [mem_closedNeighborSet]
      rcases h3 with rfl | h3'
      · exact Or.inl rfl
      · exact Or.inr h3'
    have hres := hse hab hbc hb hc had hd
    rw [mem_closedNeighborSet] at hres
    rcases hres with heq | hadj
    · exact Or.inl (σ.injective heq)
    · exact Or.inr hadj
  let emb : Sym2 V ↪ Sym2 (Fin n) := ⟨Sym2.map σ.symm, Sym2.map.injective σ.symm.injective⟩
  let E : Finset (Sym2 (Fin n)) := M'.edgeSet.toFinset.map emb
  have hE_card : E.card = M'.edgeSet.ncard := by
    rw [Finset.card_map, Set.ncard_eq_toFinset_card']
  have hE_match : IsEdgeMatchingOn G' (List.finRange n) E := by
    refine ⟨?_, fun _ _ v _ ↦ List.mem_finRange v, ?_⟩
    · intro e he
      rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
      rw [Set.mem_toFinset] at he₀
      induction e₀ using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.Subgraph.mem_edgeSet] at he₀
        simpa [emb, G', SimpleGraph.mem_edgeSet] using M'.adj_sub he₀
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      rcases Finset.mem_map.mp he₁ with ⟨e₁₀, he₁₀, rfl⟩
      rcases Finset.mem_map.mp he₂ with ⟨e₂₀, he₂₀, rfl⟩
      rw [Set.mem_toFinset] at he₁₀ he₂₀
      have hne₀ : e₁₀ ≠ e₂₀ := fun h ↦ hne (by subst h; rfl)
      have hv₁₀ : σ v ∈ e₁₀ := by
        dsimp only [emb, Function.Embedding.coeFn_mk] at hv₁
        rw [Sym2.mem_map] at hv₁
        obtain ⟨u, hu, huv⟩ := hv₁
        simpa [← huv] using hu
      have hv₂₀ : σ v ∈ e₂₀ := by
        dsimp only [emb, Function.Embedding.coeFn_mk] at hv₂
        rw [Sym2.mem_map] at hv₂
        obtain ⟨u, hu, huv⟩ := hv₂
        simpa [← huv] using hu
      induction e₁₀ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂₀ using Sym2.ind with
        | _ a₂ b₂ =>
          simp only [SimpleGraph.Subgraph.mem_edgeSet] at he₁₀ he₂₀
          rcases Sym2.mem_iff.mp hv₁₀ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv₂₀ with h | h
          · exact hne₀ (by rw [← h, hM'.eq_of_adj_left he₁₀ (h ▸ he₂₀)])
          · exact hne₀ (by
              rw [hM'.eq_of_adj_left he₁₀ (h ▸ he₂₀.symm), ← h, Sym2.eq_swap])
          · exact hne₀ (by
              rw [hM'.eq_of_adj_left he₁₀.symm (h ▸ he₂₀), ← h, Sym2.eq_swap])
          · exact hne₀ (by rw [← h, hM'.eq_of_adj_left he₁₀.symm (h ▸ he₂₀.symm)])
  rw [← hE_card]
  exact card_le_greedyPairsOn_of_isOrderedStrongElimList G' (List.finRange n)
    (List.pairwise_lt_finRange n) hse_list E hE_match

/-- **Theorem 1 (`thm:RDVstronglyChordal`, `main.tex:268-271`)**: Let `G` be a graph with a given
RDV representation `R`. Then the greedy matching algorithm (`greedyMatching`), applied to any
bottom-up enumeration `σ`, returns a maximum matching of `G`. -/
theorem rdv_greedyMatching_isMaximumMatching {V U : Type*} {G : SimpleGraph V} {T : SimpleGraph U}
    {root : U} (R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V) (hbu : R.IsBottomUpOrder σ) :
    (greedyMatching G σ).IsMaximumMatching :=
  greedyMatching_isMaximumMatching_of_isOrderedStrongElimination G σ
    (rdv_bottomUp_isOrderedStrongElimination R σ hbu)

/-- **Theorem 1 for Algorithm 2 (`main.tex:268-275`)**: The delayed-greedy matching algorithm
(`delayedGreedyMatching`), applied to any bottom-up enumeration `σ` of an RDV graph, returns a
maximum matching of `G`. -/
theorem rdv_delayedGreedyMatching_isMaximumMatching {V U : Type*} {G : SimpleGraph V}
    {T : SimpleGraph U} {root : U} (R : RDVRep G T root) {n : ℕ} (σ : Fin n ≃ V)
    (hbu : R.IsBottomUpOrder σ) :
    (delayedGreedyMatching G σ).IsMaximumMatching := by
  rw [delayedGreedyMatching_eq_greedyMatching]
  exact rdv_greedyMatching_isMaximumMatching R σ hbu

end GreedyOptimality

end Papers.arxiv_2406_03632

end
