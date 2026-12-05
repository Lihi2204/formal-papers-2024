module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Benediktovich, "Spectral
   conditions of pancyclicity for t-tough graphs", arXiv:2406.17089,
   https://arxiv.org/abs/2406.17089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17089.Defs

import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Closure Stability Theorems for Tough Graphs (arXiv:2406.17089)

This module proves the closure-stability theorems for tough graphs used in Section 2 of
Vladimir I. Benediktovich, *"Spectral conditions of pancyclicity for `t`-tough graphs"*
(`arXiv:2406.17089`), unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2406_17089.proposition_2_4`: **Proposition 2.4** (Hoàng–Robin 2024): if `G` is
  `2`-tough on `n` vertices and `x ≠ y` satisfy `d(x) + d(y) ≥ n - 1`, then `G ⊔ edge x y` is
  Hamiltonian iff `G` is Hamiltonian.
* `Papers.arxiv_2406_17089.proposition_2_5`: **Proposition 2.5**: a `2`-tough finite simple graph
  `G` is Hamiltonian iff its `(n - 1)`-closure `kClosure (n - 1) G` is Hamiltonian.
* `Papers.arxiv_2406_17089.isHamiltonian_sup_edge_iff_of_isTough_three`: single-pair
  `(n - 2)`-stability for `3`-tough graphs (the `3`-tough specialization of Lemma 2.1 at `t = 2`).
* `Papers.arxiv_2406_17089.isHamiltonian_kClosure_sub_two_iff_of_isTough_three`: a `3`-tough
  finite simple graph `G` is Hamiltonian iff its `(n - 2)`-closure `kClosure (n - 2) G` is
  Hamiltonian.
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2406_17089

/-! ### 1. Generic Cycle Construction from Index Permutations along a Hamiltonian Path -/

section CycleBuilders

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma edges_subset_of_notMem_edge {G : SimpleGraph V} {u v x y : V}
    (p : (G ⊔ edge u v).Walk x y) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep; exact (he hep).elim

private lemma isHamiltonian_or_exists_walk_of_sup_edge {G : SimpleGraph V} {u v : V}
    (hn : 3 ≤ Fintype.card V) (hH : (G ⊔ edge u v).IsHamiltonian) :
    G.IsHamiltonian ∨ ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨a, c, hc⟩ := hH (by omega)
  by_cases he : s(u, v) ∈ c.edges
  · right
    have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem
    have he' : s(v, u) ∈ c'.edges := by
      rw [Sym2.eq_swap]; exact (c.rotate_edges v hv_mem).mem_iff.mpr he
    rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
      hsnd | hpen
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
      have hnotmem : s(u, v) ∉ c'.tail.edges :=
        (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c'.snd)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.tail.copy hsnd.symm rfl
      have htr := edges_subset_of_notMem_edge p₀ (by rwa [Walk.edges_copy])
      exact ⟨p₀.transfer G htr, (hc'.isHamiltonian_tail.copy hsnd.symm rfl).transfer htr⟩
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
        List.nodup_concat] at hnd
      have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
        (by rw [← hpen] : s(u, v) = s(c'.penultimate, v)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
      have htr := edges_subset_of_notMem_edge p₀
        (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
      exact ⟨p₀.transfer G htr,
        (hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl).transfer htr⟩
  · exact .inl ((hc.transfer (edges_subset_of_notMem_edge c he)).isHamiltonian)

/-- Build a Hamiltonian cycle in `G` from an injective cyclic ordering `σ : Fin n → Fin n` of
indices along a Hamiltonian path `p : G.Walk u v` (`n = Fintype.card V ≥ 3`). -/
private lemma isHamiltonian_of_index_cycle {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) → Fin (Fintype.card V))
    (hinj : Function.Injective σ)
    (hstep : ∀ i : Fin (Fintype.card V),
      G.Adj (p.getVert (σ i).val)
        (p.getVert (σ ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩).val)) :
    G.IsHamiltonian := by
  obtain ⟨n', hn'⟩ : ∃ n', Fintype.card V = n' + 2 := ⟨Fintype.card V - 2, by omega⟩
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  let e : Fin (n' + 2) ≃ Fin (Fintype.card V) := finCongr hn'.symm
  let f : Fin (n' + 2) → V := fun i ↦ p.getVert (σ (e i)).val
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have h1 : (σ (e i)).val ≤ p.length := by have := (σ (e i)).isLt; omega
    have h2 : (σ (e j)).val ≤ p.length := by have := (σ (e j)).isLt; omega
    exact e.injective (hinj (Fin.ext (hp.isPath.getVert_injOn h1 h2 hij)))
  have hadj_succ : ∀ a : Fin (n' + 2), G.Adj (f a) (f (a + 1)) := fun a ↦ by
    have ha : e (a + 1) = ⟨((e a).val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [e, Fin.val_add, hn']
    simpa only [f, ha] using hstep (e a)
  let hom : cycleGraph (n' + 2) →g G :=
    ⟨f, fun {a b} hab ↦ by
      rw [cycleGraph_adj] at hab
      rcases hab with h1 | h1
      · have hb : a = b + 1 := by
          calc a = (a - b) + b := by abel
            _ = 1 + b := by rw [h1]
            _ = b + 1 := add_comm _ _
        rw [hb]; exact (hadj_succ b).symm
      · have hb : b = a + 1 := by
          calc b = (b - a) + a := by abel
            _ = 1 + a := by rw [h1]
            _ = a + 1 := add_comm _ _
        rw [hb]; exact hadj_succ a⟩
  obtain ⟨a, c, hc⟩ := (SimpleGraph.isHamiltonian_cycleGraph (by omega : 3 ≤ n' + 2)) (by simp)
  have hcyc : (c.map hom).IsCycle := hc.isCycle.map hf_inj
  have hclen : (c.map hom).length = Fintype.card V := by
    rw [Walk.length_map, hn']; simpa using hc.length_eq
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hclen⟩).isHamiltonian

/-- Split-step form of `isHamiltonian_of_index_cycle`, separating the wraparound edge
`n - 1 → 0` from consecutive steps `r → r + 1`. -/
private lemma isHamiltonian_of_index_cycle_split {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V)
    (σ : Fin (Fintype.card V) → Fin (Fintype.card V)) (hσ : Function.Injective σ)
    (hlast : G.Adj (p.getVert (σ ⟨Fintype.card V - 1, by omega⟩).val)
      (p.getVert (σ ⟨0, by omega⟩).val))
    (hstep : ∀ r : ℕ, (hr : r + 1 < Fintype.card V) →
      G.Adj (p.getVert (σ ⟨r, by omega⟩).val) (p.getVert (σ ⟨r + 1, hr⟩).val)) :
    G.IsHamiltonian := by
  refine isHamiltonian_of_index_cycle hp hn σ hσ fun r ↦ ?_
  have hrlt := r.isLt
  by_cases hr_last : r.val + 1 = Fintype.card V
  · have hr_eq : r = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hmod : (⟨(r.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp only; rw [hr_last, Nat.mod_self])
    have h1 : σ r = σ ⟨Fintype.card V - 1, by omega⟩ := congrArg σ hr_eq
    rw [hmod, h1]; exact hlast
  · have hr_lt : r.val + 1 < Fintype.card V := by omega
    have hmod : (⟨(r.val + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
        ⟨r.val + 1, hr_lt⟩ := Fin.ext (Nat.mod_eq_of_lt hr_lt)
    rw [hmod]
    exact hstep r.val hr_lt

/-- **Rule 1** (forbidden forward chord): along a Hamiltonian path `p` of a non-Hamiltonian graph
`G`, if `i < j ≤ n - 2`, `p.getVert 0 ~ p.getVert (i + 1)`, and `p.getVert j ~ p.getVert (n - 1)`,
then `¬ G.Adj (p.getVert i) (p.getVert (j + 1))`. -/
private lemma not_adj_rule1 {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V) (hnh : ¬ G.IsHamiltonian)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < Fintype.card V)
    (hiA : G.Adj (p.getVert 0) (p.getVert (i + 1)))
    (hjB : G.Adj (p.getVert j) (p.getVert (Fintype.card V - 1))) :
    ¬ G.Adj (p.getVert i) (p.getVert (j + 1)) := by
  intro hchord
  set n := Fintype.card V
  have hlen : p.length = n - 1 := hp.length_eq
  have hadj_p : ∀ a : ℕ, a + 1 < n → G.Adj (p.getVert a) (p.getVert (a + 1)) :=
    fun a ha ↦ p.adj_getVert_succ (by omega)
  let σ : Fin n → Fin n := fun r ↦
    if hr1 : r.val ≤ i then ⟨i - r.val, by omega⟩
    else if hr2 : r.val ≤ j then ⟨r.val, by omega⟩
    else ⟨n + j - r.val, by omega⟩
  apply hnh
  refine isHamiltonian_of_index_cycle_split hp hn σ (fun r s hrs ↦ ?_) ?_ (fun r hr ↦ ?_)
  · have hval := congrArg Fin.val hrs
    have hrlt := r.isLt; have hslt := s.isLt
    dsimp only [σ] at hval; split_ifs at hval <;> (dsimp only at hval; exact Fin.ext (by omega))
  · dsimp only [σ, n]
    have h1 : ¬ Fintype.card V - 1 ≤ i := by omega
    have h2 : ¬ Fintype.card V - 1 ≤ j := by omega
    simp only [h1, h2, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    rw [show Fintype.card V + j - (Fintype.card V - 1) = j + 1 by omega]; exact hchord.symm
  · dsimp only [σ]
    by_cases h1 : r < i
    · have h1a : r ≤ i := by omega
      have h1b : r + 1 ≤ i := by omega
      simp only [h1a, h1b, ↓reduceDIte]
      rw [show i - r = (i - (r + 1)) + 1 by omega]; exact (hadj_p _ (by omega)).symm
    · by_cases h2 : r = i
      · have h2a : r ≤ i := by omega
        have h2b : ¬ r + 1 ≤ i := by omega
        have h2c : r + 1 ≤ j := by omega
        simp only [h2a, h2b, h2c, ↓reduceDIte]
        rw [show i - r = 0 by omega, h2]; exact hiA
      · by_cases h3 : r < j
        · have h3a : ¬ r ≤ i := by omega
          have h3b : r ≤ j := by omega
          have h3c : ¬ r + 1 ≤ i := by omega
          have h3d : r + 1 ≤ j := by omega
          simp only [h3a, h3b, h3c, h3d, ↓reduceDIte]
          exact hadj_p r (by omega)
        · by_cases h4 : r = j
          · have h4a : ¬ r ≤ i := by omega
            have h4b : r ≤ j := by omega
            have h4c : ¬ r + 1 ≤ i := by omega
            have h4d : ¬ r + 1 ≤ j := by omega
            simp only [h4a, h4b, h4c, h4d, ↓reduceDIte]
            rw [h4, show n + j - (j + 1) = n - 1 by omega]; exact hjB
          · have h5a : ¬ r ≤ i := by omega
            have h5b : ¬ r ≤ j := by omega
            have h5c : ¬ r + 1 ≤ i := by omega
            have h5d : ¬ r + 1 ≤ j := by omega
            simp only [h5a, h5b, h5c, h5d, ↓reduceDIte]
            rw [show n + j - r = (n + j - (r + 1)) + 1 by omega]; exact (hadj_p _ (by omega)).symm

/-- **Cycle 2** (forbidden chord `v_k ~ v_m` with `k + 2 ≤ m ≤ n - 2`): if `1 ≤ k`,
`p.getVert (k - 1) ~ p.getVert (n - 1)`, and `p.getVert 0 ~ p.getVert (m - 1)`, then
`¬ G.Adj (p.getVert k) (p.getVert m)`. -/
private lemma not_adj_cycle2 {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V) (hnh : ¬ G.IsHamiltonian)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k + 2 ≤ m) (hm : m + 1 < Fintype.card V)
    (hkB : G.Adj (p.getVert (k - 1)) (p.getVert (Fintype.card V - 1)))
    (hmA : G.Adj (p.getVert 0) (p.getVert (m - 1))) :
    ¬ G.Adj (p.getVert k) (p.getVert m) := by
  intro hchord
  set n := Fintype.card V
  have hlen : p.length = n - 1 := hp.length_eq
  have hadj_p : ∀ a : ℕ, a + 1 < n → G.Adj (p.getVert a) (p.getVert (a + 1)) :=
    fun a ha ↦ p.adj_getVert_succ (by omega)
  let σ : Fin n → Fin n := fun r ↦
    if hr1 : r.val < k then ⟨r.val, by omega⟩
    else if hr2 : r.val < k + (n - m) then ⟨n - 1 - (r.val - k), by omega⟩
    else ⟨r.val + m - n, by omega⟩
  apply hnh
  refine isHamiltonian_of_index_cycle_split hp hn σ (fun r s hrs ↦ ?_) ?_ (fun r hr ↦ ?_)
  · have hval := congrArg Fin.val hrs
    have hrlt := r.isLt; have hslt := s.isLt
    dsimp only [σ] at hval; split_ifs at hval <;> (dsimp only at hval; exact Fin.ext (by omega))
  · dsimp only [σ, n]
    have h1 : ¬ Fintype.card V - 1 < k := by omega
    have h2 : ¬ Fintype.card V - 1 < k + (Fintype.card V - m) := by omega
    have h0 : 0 < k := by omega
    simp only [h1, h2, h0, ↓reduceDIte]
    rw [show Fintype.card V - 1 + m - Fintype.card V = m - 1 by omega]; exact hmA.symm
  · dsimp only [σ]
    by_cases h1 : r + 1 < k
    · have h1a : r < k := by omega
      simp only [h1a, h1, ↓reduceDIte]
      exact hadj_p r (by omega)
    · by_cases h2 : r + 1 = k
      · have h2a : r < k := by omega
        have h2b : ¬ r + 1 < k := by omega
        have h2c : r + 1 < k + (n - m) := by omega
        simp only [h2a, h2b, h2c, ↓reduceDIte]
        rw [show r = k - 1 by omega, show n - 1 - (k - 1 + 1 - k) = n - 1 by omega]
        exact hkB
      · by_cases h3 : r + 1 < k + (n - m)
        · have h3a : ¬ r < k := by omega
          have h3b : r < k + (n - m) := by omega
          have h3c : ¬ r + 1 < k := by omega
          simp only [h3a, h3b, h3c, h3, ↓reduceDIte]
          rw [show n - 1 - (r - k) = (n - 1 - (r + 1 - k)) + 1 by omega]
          exact (hadj_p _ (by omega)).symm
        · by_cases h4 : r + 1 = k + (n - m)
          · have h4a : ¬ r < k := by omega
            have h4b : r < k + (n - m) := by omega
            have h4c : ¬ r + 1 < k := by omega
            have h4d : ¬ r + 1 < k + (n - m) := by omega
            simp only [h4a, h4b, h4c, h4d, ↓reduceDIte]
            rw [show n - 1 - (r - k) = m by omega, show r + 1 + m - n = k by omega]
            exact hchord.symm
          · have h5a : ¬ r < k := by omega
            have h5b : ¬ r < k + (n - m) := by omega
            have h5c : ¬ r + 1 < k := by omega
            have h5d : ¬ r + 1 < k + (n - m) := by omega
            simp only [h5a, h5b, h5c, h5d, ↓reduceDIte]
            rw [show r + 1 + m - n = (r + m - n) + 1 by omega]
            exact hadj_p _ (by omega)

/-- **Cycle 3** (symmetric forbidden chord `v_m ~ v_k` with `1 ≤ m` and `m + 2 ≤ k ≤ n - 2`): if
`p.getVert (m + 1) ~ p.getVert (n - 1)` and `p.getVert 0 ~ p.getVert (k + 1)`, then
`¬ G.Adj (p.getVert m) (p.getVert k)`. Follows from `not_adj_cycle2` on `p.reverse`. -/
private lemma not_adj_cycle3 {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V) (hnh : ¬ G.IsHamiltonian)
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m + 2 ≤ k) (hk : k + 1 < Fintype.card V)
    (hmB : G.Adj (p.getVert (m + 1)) (p.getVert (Fintype.card V - 1)))
    (hkA : G.Adj (p.getVert 0) (p.getVert (k + 1))) :
    ¬ G.Adj (p.getVert m) (p.getVert k) := by
  set n := Fintype.card V
  have hlen : p.length = n - 1 := hp.length_eq
  have hrev_ham : p.reverse.IsHamiltonian := by
    intro w; rw [Walk.support_reverse, List.count_reverse]; exact hp w
  have hrev_get : ∀ r : ℕ, p.reverse.getVert r = p.getVert (n - 1 - r) := fun r ↦ by
    rw [Walk.getVert_reverse p r, hlen]
  have hkB' : G.Adj (p.reverse.getVert (n - 1 - k - 1)) (p.reverse.getVert (n - 1)) := by
    rw [hrev_get, hrev_get, show n - 1 - (n - 1 - k - 1) = k + 1 by omega, Nat.sub_self]
    exact hkA.symm
  have hmA' : G.Adj (p.reverse.getVert 0) (p.reverse.getVert (n - 1 - m - 1)) := by
    rw [hrev_get, hrev_get, Nat.sub_zero, show n - 1 - (n - 1 - m - 1) = m + 1 by omega]
    exact hmB.symm
  intro hadj
  have hforb := not_adj_cycle2 hrev_ham hn hnh (k := n - 1 - k) (m := n - 1 - m)
    (by omega) (by omega) (by omega) hkB' hmA'
  rw [hrev_get, hrev_get, show n - 1 - (n - 1 - k) = k by omega,
    show n - 1 - (n - 1 - m) = m by omega] at hforb
  exact hforb hadj.symm

omit [Fintype V] [DecidableEq V] in
/-- Helper to count connected components when `I` is a set of isolated vertices in `G.induce Sᶜ`
and `z ∈ Sᶜ \ I` yields at least one additional component. -/
private lemma card_connectedComponent_ge_of_isolated_and_extra [Finite V] {G : SimpleGraph V}
    {S I : Set V} {z : V} (hIS : Disjoint I S) (hzS : z ∉ S) (hzI : z ∉ I)
    (hisol : ∀ x ∈ I, ∀ y : V, G.Adj x y → y ∈ S) :
    I.ncard + 1 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let g : Option ↑I → (G.induce Sᶜ).ConnectedComponent
    | none => (G.induce Sᶜ).connectedComponentMk ⟨z, hzS⟩
    | some x => (G.induce Sᶜ).connectedComponentMk ⟨x.1, Set.disjoint_left.mp hIS x.2⟩
  have hreach_isol : ∀ (x : ↑I) (w : ↑Sᶜ),
      (G.induce Sᶜ).Reachable ⟨x.1, Set.disjoint_left.mp hIS x.2⟩ w → w.1 = x.1 := by
    intro x w ⟨q⟩
    cases q with
    | nil => rfl
    | @cons _ b _ hadj _ => exact (b.2 (hisol x.1 x.2 b.1 hadj)).elim
  have hginj : Function.Injective g := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y =>
        have hEq := hreach_isol y ⟨z, hzS⟩ (ConnectedComponent.exact hab).symm
        dsimp only at hEq; exact (hzI (by rw [hEq]; exact y.2)).elim
    | some x =>
      cases b with
      | none =>
        have hEq := hreach_isol x ⟨z, hzS⟩ (ConnectedComponent.exact hab)
        dsimp only at hEq; exact (hzI (by rw [hEq]; exact x.2)).elim
      | some y =>
        have hEq := hreach_isol x ⟨y.1, Set.disjoint_left.mp hIS y.2⟩ (ConnectedComponent.exact hab)
        exact congrArg some (Subtype.ext hEq.symm)
  have hle := Nat.card_le_card_of_injective g hginj
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq] at hle
  exact hle

omit [Fintype V] [DecidableEq V] in
/-- Helper to certify `2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent` from a partition `L ∪ R` of
`Sᶜ` with no `G`-edges between `L` and `R` and witnesses `a ∈ L`, `b ∈ R`. -/
private lemma two_le_card_connectedComponent_of_cut [Finite V] {G : SimpleGraph V} {S L R : Set V}
    {a b : V} (ha : a ∈ L) (hb : b ∈ R) (hLS : Disjoint L S) (hRS : Disjoint R S)
    (hcover : ∀ x ∉ S, x ∈ L ∨ x ∈ R) (hLR_disj : Disjoint L R)
    (hno_edge : ∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) :
    2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
  have hnot_reach : ¬ (G.induce Sᶜ).Reachable
      ⟨a, Set.disjoint_left.mp hLS ha⟩ ⟨b, Set.disjoint_left.mp hRS hb⟩ := by
    rintro ⟨q⟩
    have hstay : ∀ {x y : ↑Sᶜ} (w : (G.induce Sᶜ).Walk x y), x.1 ∈ L → y.1 ∈ L := by
      intro x y w hxL
      induction w with
      | nil => exact hxL
      | @cons p q' _ hadj _ ih =>
        apply ih
        rcases hcover q'.1 q'.2 with hqL | hqR
        · exact hqL
        · exact (hno_edge p.1 hxL q'.1 hqR hadj).elim
    exact Set.disjoint_left.mp hLR_disj (hstay q ha) hb
  have hne :
      (G.induce Sᶜ).connectedComponentMk ⟨a, Set.disjoint_left.mp hLS ha⟩ ≠
        (G.induce Sᶜ).connectedComponentMk ⟨b, Set.disjoint_left.mp hRS hb⟩ :=
    fun h ↦ hnot_reach (ConnectedComponent.exact h)
  exact Finite.one_lt_card_iff_nontrivial.mpr ⟨_, _, hne⟩

/-- Helper relating `A` and `B` index sets along a Hamiltonian path `p : G.Walk u v` to vertex
neighborhood cardinalities. -/
private lemma hamiltonian_path_AB_props {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsHamiltonian) (hn : 3 ≤ Fintype.card V) (hnh : ¬ G.IsHamiltonian) :
    let m := Fintype.card V - 1
    let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
    let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) v
    (G.neighborSet u).ncard = #A ∧ (G.neighborSet v).ncard = #B ∧ Disjoint A B ∧
      ⟨0, by omega⟩ ∈ A ∧ ⟨m - 1, by omega⟩ ∈ B := by
  classical
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  set m := Fintype.card V - 1
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
  let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) v
  have hcardA : (G.neighborSet u).ncard = #A := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · exact Fin.ext (by
        have hi := i.isLt; have hj := j.isLt
        have heq := hpath.getVert_injOn (show i.val + 1 ≤ p.length by omega)
          (show j.val + 1 ≤ p.length by omega) hij
        omega)
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl (Walk.getVert_zero p ▸ hw)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact ⟨⟨k - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel hk1]⟩,
        by simp [Nat.sub_add_cancel hk1]⟩
  have hcardB : (G.neighborSet v).ncard = #B := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ Fin.ext (hpath.getVert_injOn
        (show i.val ≤ p.length by rw [hlen]; exact le_of_lt i.isLt)
        (show j.val ≤ p.length by rw [hlen]; exact le_of_lt j.isLt) hij)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    have hk_lt : k < m := by
      rcases hk.eq_or_lt with rfl | hlt
      · rw [Walk.getVert_length] at hw; exact (G.irrefl hw).elim
      · omega
    exact ⟨⟨k, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hw.symm⟩, rfl⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [mem_filter] at hiA hiB
    have hdisj_supp : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
      have hnd := hpath.support_nodup
      rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
      intro w hwP hwQ; rw [Walk.support_take] at hwP
      rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left (by omega : i.val + 1 ≤ p.length)]
        at hwQ
      exact hnd.2.2 hwP hwQ
    have hne_sym : s(u, p.getVert (i.val + 1)) ≠ s(v, p.getVert i.val) := fun hsym ↦ by
      rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
      · have hu0 : p.getVert 0 = p.getVert p.length := by simpa using huv_eq
        have := hpath.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) hu0; omega
      · have := (hpath.getVert_eq_start_iff (by omega : i.val ≤ p.length)).mp hu_eq.symm
        have := (hpath.getVert_eq_end_iff (by omega : i.val + 1 ≤ p.length)).mp hv_eq; omega
    let cyc : G.Walk u u := Walk.cons hiA.2
      ((p.drop (i.val + 1)).append (Walk.cons hiB.2.symm (p.take i.val).reverse))
    have hcyc : cyc.IsCycle :=
      (hpath.take i.val).isCycle_cons_append_cons_reverse (hpath.drop (i.val + 1)) hdisj_supp
        hiA.2 hiB.2.symm hne_sym
    have hcyc_len : cyc.length = Fintype.card V := by
      simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length]
      have : i.val ⊓ p.length = i.val := Nat.min_eq_left (by omega); omega
    exact hnh (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩).isHamiltonian
  have h0A : ⟨0, by omega⟩ ∈ A := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simpa [Walk.getVert_zero] using p.adj_getVert_succ (show 0 < p.length by omega)
  have hmB : ⟨m - 1, by omega⟩ ∈ B := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hlast : p.getVert (m - 1 + 1) = v := by
      rw [show m - 1 + 1 = p.length by omega, Walk.getVert_length]
    simpa [hlast] using p.adj_getVert_succ (show m - 1 < p.length by omega)
  exact ⟨hcardA, hcardB, hdisj, h0A, hmB⟩

end CycleBuilders

/-! ### 2. Propositions 2.4 and 2.5 (`2`-Tough `(n - 1)`-Closure Stability) -/

section Prop24And25

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 2.4** (`arXiv:2406.17089`, Hoàng–Robin 2024): if `G` is a `2`-tough finite simple
graph on `n` vertices and `x, y` are distinct nonadjacent vertices with `d(x) + d(y) ≥ n - 1`, then
`G ⊔ edge x y` is Hamiltonian if and only if `G` is Hamiltonian. -/
theorem proposition_2_4 {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (ht : G.IsTough 2) (hxy : x ≠ y) (hnot : ¬ G.Adj x y)
    (hdeg : Fintype.card V - 1 ≤ G.degree x + G.degree y) :
    (G ⊔ edge x y).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.mono le_sup_left⟩
  have hne_top : G ≠ ⊤ := fun htop ↦ hnot (htop ▸ (top_adj x y).mpr hxy)
  have hn6 : 6 ≤ Fintype.card V := by
    have hcard := ht.ceil_two_mul_add_two_le_natCard hne_top
    rw [Nat.card_eq_fintype_card] at hcard
    have hceil : ⌈(2 : ℝ) * 2⌉₊ = 4 := by norm_num
    omega
  have hn3 : 3 ≤ Fintype.card V := by omega
  by_cases hbc : Fintype.card V ≤ G.degree x + G.degree y
  · exact (SimpleGraph.isHamiltonian_sup_edge_iff hn3 hbc).mp hH
  · rcases isHamiltonian_or_exists_walk_of_sup_edge hn3 hH with hG | ⟨p, hp⟩
    · exact hG
    · by_contra hnh
      set n := Fintype.card V
      set m := n - 1
      have hlen : p.length = m := hp.length_eq
      obtain ⟨hcardA, hcardB, hdisjAB, h0A, hmB⟩ := hamiltonian_path_AB_props hp hn3 hnh
      let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj x (p.getVert (i.val + 1))
      let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) y
      have hAB_univ : A ∪ B = univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisjAB, ← hcardA, ← hcardB,
          ncard_neighborSet, ncard_neighborSet, Fintype.card_fin]
        omega
      have hmemAB : ∀ i : Fin m, i ∈ A ∨ i ∈ B := fun i ↦
        Finset.mem_union.mp (hAB_univ ▸ mem_univ i)
      have hinj_getVert : ∀ {a b : ℕ}, a < n → b < n → p.getVert a = p.getVert b → a = b :=
        fun ha hb heq ↦ hp.isPath.getVert_injOn (show _ ≤ p.length by rw [hlen]; omega)
          (show _ ≤ p.length by rw [hlen]; omega) heq
      have hget0 : p.getVert 0 = x := Walk.getVert_zero p
      have hgetm : p.getVert m = y := by rw [← hlen, Walk.getVert_length]
      let T2 : Finset (Fin n) := univ.filter fun k ↦
        ∃ (hk1 : 1 ≤ k.val) (hkm : k.val < m),
          (⟨k.val - 1, by omega⟩ : Fin m) ∈ B ∧ (⟨k.val, hkm⟩ : Fin m) ∈ A
      by_cases hT2 : T2 = ∅
      · -- Case 1: `T2 = ∅`, so all of `A` precedes all of `B`, giving a 1-vertex cutset.
        have hBne : B.Nonempty := ⟨⟨m - 1, by omega⟩, hmB⟩
        let t1 : Fin m := B.min' hBne
        have ht1B : t1 ∈ B := B.min'_mem hBne
        have ht1_pos : 1 ≤ t1.val := by
          by_contra! h0
          have heq : t1 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact Finset.disjoint_left.mp hdisjAB h0A (heq ▸ ht1B)
        have hleftA : ∀ i : Fin m, i.val < t1.val → i ∈ A := fun i hi ↦
          (hmemAB i).resolve_right fun hiB ↦ by
            have := B.min'_le i hiB; exact not_lt_of_ge this hi
        have hrightB : ∀ j : Fin m, t1.val ≤ j.val → j ∈ B := by
          intro j hj
          have hind : ∀ (d : ℕ) (_hd : t1.val + d < m), (⟨t1.val + d, by omega⟩ : Fin m) ∈ B := by
            intro d
            induction d with
            | zero => intro _; simpa using ht1B
            | succ d ih =>
              intro hd
              have hprev : (⟨t1.val + d, by omega⟩ : Fin m) ∈ B := ih (by omega)
              rcases hmemAB ⟨t1.val + d + 1, hd⟩ with hA | hB
              · exfalso
                have hkmem : (⟨t1.val + d + 1, by omega⟩ : Fin n) ∈ T2 := by
                  rw [mem_filter]
                  exact ⟨mem_univ _, by dsimp only; omega, hd, by simpa using hprev, hA⟩
                rw [hT2] at hkmem; exact notMem_empty _ hkmem
              · exact hB
          simpa [Nat.add_sub_cancel' hj] using hind (j.val - t1.val) (by omega)
        let S : Set V := {p.getVert t1.val}
        let L : Set V := {w | ∃ i < t1.val, p.getVert i = w}
        let R : Set V := {w | ∃ j, t1.val < j ∧ j < n ∧ p.getVert j = w}
        have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
          refine two_le_card_connectedComponent_of_cut (L := L) (R := R) (a := x) (b := y)
            ⟨0, by omega, hget0⟩ ⟨m, by omega, by omega, hgetm⟩ ?_ ?_ ?_ ?_ ?_
          · rw [Set.disjoint_left]; rintro _ ⟨i, hi, rfl⟩ hmem
            have := hinj_getVert (by omega) (by omega) (Set.mem_singleton_iff.mp hmem); omega
          · rw [Set.disjoint_left]; rintro _ ⟨j, hj1, hj2, rfl⟩ hmem
            have := hinj_getVert (by omega) (by omega) (Set.mem_singleton_iff.mp hmem); omega
          · intro w hw
            obtain ⟨idx, rfl, hidx⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
            have hne_t1 : idx ≠ t1.val := fun heq ↦ hw (by simp [S, heq])
            rcases lt_or_gt_of_ne hne_t1 with hlt | hgt
            · exact .inl ⟨idx, hlt, rfl⟩
            · exact .inr ⟨idx, hgt, by omega, rfl⟩
          · rw [Set.disjoint_left]; rintro _ ⟨i, hi, rfl⟩ ⟨j, hj1, hj2, heq⟩
            have := hinj_getVert (by omega) (by omega) heq.symm; omega
          · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj1, hj2, rfl⟩ hadj
            have hiA := (mem_filter.mp (hleftA ⟨i, by omega⟩ hi)).2
            have hjB := (mem_filter.mp (hrightB ⟨j - 1, by omega⟩ (by dsimp only; omega))).2
            have hrb : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
              simpa [hgetm, m] using hjB
            have hra : G.Adj (p.getVert 0) (p.getVert (i + 1)) := by simpa [hget0] using hiA
            have hne := not_adj_rule1 hp hn3 hnh (i := i) (j := j - 1) (by omega) (by omega)
              hra hrb
            rw [Nat.sub_add_cancel (by omega)] at hne
            exact hne hadj
        have htough := (SimpleGraph.isTough_iff.mp ht) S hc2
        have hS1 : S.ncard = 1 := Set.ncard_singleton _
        rw [hS1] at htough
        have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
          exact_mod_cast hc2
        push_cast at htough; linarith
      · -- Case 2: `T2 ≠ ∅`; `S = {v_{k-1}, v_{k+1} : k ∈ T2}` isolates every `v_k` (`k ∈ T2`).
        let I : Set V := (fun k : Fin n ↦ p.getVert k.val) '' (T2 : Set (Fin n))
        let S : Set V :=
          ((fun k : Fin n ↦ p.getVert (k.val - 1)) '' (T2 : Set (Fin n))) ∪
          ((fun k : Fin n ↦ p.getVert (k.val + 1)) '' (T2 : Set (Fin n)))
        have hIS : Disjoint I S := by
          rw [Set.disjoint_left]
          rintro _ ⟨k, hk, rfl⟩ (⟨k', hk', heq⟩ | ⟨k', hk', heq⟩)
          · rw [mem_coe, mem_filter] at hk hk'
            obtain ⟨_, _, hkm, hkB, hkA⟩ := hk
            obtain ⟨_, hk'1, hk'm, hk'B, hk'A⟩ := hk'
            have hidx : k'.val - 1 = k.val := hinj_getVert (by omega) (by omega) heq
            have hkB' : (⟨k.val, hkm⟩ : Fin m) ∈ B := by
              convert hk'B using 1; exact Fin.ext hidx.symm
            exact Finset.disjoint_left.mp hdisjAB hkA hkB'
          · rw [mem_coe, mem_filter] at hk hk'
            obtain ⟨_, hk1, _, hkB, _⟩ := hk
            obtain ⟨_, _, hk'm, _, hk'A⟩ := hk'
            have hidx : k'.val + 1 = k.val := hinj_getVert (by omega) (by omega) heq
            have hkA' : (⟨k.val - 1, by omega⟩ : Fin m) ∈ A := by
              convert hk'A using 1; exact Fin.ext (by dsimp only; omega)
            exact Finset.disjoint_left.mp hdisjAB hkA' hkB
        have hxS : x ∉ S := by
          rintro (⟨k', hk', heq⟩ | ⟨k', hk', heq⟩)
          · rw [mem_coe, mem_filter] at hk'
            obtain ⟨_, hk'1, _, hk'B, _⟩ := hk'
            have hidx : k'.val - 1 = 0 := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm)
            have h0B : (⟨0, by omega⟩ : Fin m) ∈ B := by
              convert hk'B using 1; exact Fin.ext hidx.symm
            exact Finset.disjoint_left.mp hdisjAB h0A h0B
          · rw [mem_coe, mem_filter] at hk'
            obtain ⟨_, hk'1, hk'm, _, _⟩ := hk'
            have hidx : k'.val + 1 = 0 := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm)
            omega
        have hxI : x ∉ I := by
          rintro ⟨k, hk, heq⟩
          rw [mem_coe, mem_filter] at hk
          obtain ⟨_, hk1, _, _, _⟩ := hk
          have := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm); omega
        have hisol : ∀ w ∈ I, ∀ z : V, G.Adj w z → z ∈ S := by
          rintro _ ⟨k, hk_mem, rfl⟩ z hadj
          obtain ⟨_, hk1, hkm, hkB, hkA⟩ := mem_filter.mp (mem_coe.mp hk_mem)
          obtain ⟨r, rfl, hrlen⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support z)
          have hr_ne_k : r ≠ k.val := fun heq ↦ G.irrefl (heq ▸ hadj)
          have hr_ne_0 : r ≠ 0 := by
            rintro rfl
            have hA : (⟨k.val - 1, by omega⟩ : Fin m) ∈ A := by
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              dsimp only; rw [Nat.sub_add_cancel hk1]
              rw [hget0] at hadj; exact hadj.symm
            exact Finset.disjoint_left.mp hdisjAB hA hkB
          have hr_ne_m : r ≠ m := by
            rintro rfl
            have hB : (⟨k.val, hkm⟩ : Fin m) ∈ B := by
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              dsimp only; rw [hgetm] at hadj; exact hadj
            exact Finset.disjoint_left.mp hdisjAB hkA hB
          by_cases hkm1 : r = k.val - 1
          · left; exact ⟨k, hk_mem, by rw [hkm1]⟩
          · by_cases hkp1 : r = k.val + 1
            · right; exact ⟨k, hk_mem, by rw [hkp1]⟩
            · rcases lt_or_gt_of_ne hr_ne_k with hlt | hgt
              · -- `1 ≤ r ≤ k - 2`
                have hr_le : r + 2 ≤ k.val := by omega
                have hrB : (⟨r, by omega⟩ : Fin m) ∈ B := (hmemAB ⟨r, by omega⟩).resolve_left
                  fun hrA ↦ by
                    have hrA' : G.Adj (p.getVert 0) (p.getVert (r + 1)) := by
                      simpa [hget0] using (mem_filter.mp hrA).2
                    have hkB' : G.Adj (p.getVert (k.val - 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hkB).2
                    have hforb := not_adj_rule1 hp hn3 hnh (i := r) (j := k.val - 1)
                      (by omega) (by omega) hrA' hkB'
                    rw [Nat.sub_add_cancel hk1] at hforb
                    exact hforb hadj.symm
                have hr1A : (⟨r + 1, by omega⟩ : Fin m) ∈ A :=
                  (hmemAB ⟨r + 1, by omega⟩).resolve_right fun hr1B ↦ by
                    have hr1B' : G.Adj (p.getVert (r + 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hr1B).2
                    have hkA' : G.Adj (p.getVert 0) (p.getVert (k.val + 1)) := by
                      simpa [hget0] using (mem_filter.mp hkA).2
                    exact not_adj_cycle3 hp hn3 hnh (by omega) hr_le (by omega) hr1B' hkA' hadj.symm
                left
                refine ⟨⟨r + 1, by omega⟩, ?_, by simp⟩
                rw [mem_coe, mem_filter]
                exact ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega,
                  by simpa using hrB, hr1A⟩
              · -- `k + 2 ≤ r ≤ m - 1`
                have hkr : k.val + 2 ≤ r := by omega
                have hr1A : (⟨r - 1, by omega⟩ : Fin m) ∈ A :=
                  (hmemAB ⟨r - 1, by omega⟩).resolve_right fun hr1B ↦ by
                    have hkA' : G.Adj (p.getVert 0) (p.getVert (k.val + 1)) := by
                      simpa [hget0] using (mem_filter.mp hkA).2
                    have hr1B' : G.Adj (p.getVert (r - 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hr1B).2
                    have hforb := not_adj_rule1 hp hn3 hnh (i := k.val) (j := r - 1)
                      (by omega) (by omega) hkA' hr1B'
                    rw [Nat.sub_add_cancel (by omega)] at hforb
                    exact hforb hadj
                have hr2B : (⟨r - 2, by omega⟩ : Fin m) ∈ B :=
                  (hmemAB ⟨r - 2, by omega⟩).resolve_left fun hr2A ↦ by
                    have hkB' : G.Adj (p.getVert (k.val - 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hkB).2
                    have hr2A' : G.Adj (p.getVert 0) (p.getVert (r - 1)) := by
                      have h := (mem_filter.mp hr2A).2
                      dsimp only at h
                      rw [show r - 2 + 1 = r - 1 by omega] at h
                      rw [hget0]; exact h
                    exact not_adj_cycle2 hp hn3 hnh hk1 hkr (by omega) hkB' hr2A' hadj
                right
                refine ⟨⟨r - 1, by omega⟩, ?_, by dsimp only; rw [Nat.sub_add_cancel (by omega)]⟩
                rw [mem_coe, mem_filter]
                refine ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_, hr1A⟩
                convert hr2B using 1
        have hI_card : I.ncard = #T2 := by
          rw [Set.ncard_image_of_injective _
            (fun a b hab ↦ Fin.ext (hinj_getVert a.isLt b.isLt hab)), Set.ncard_coe_finset]
        have hS_card : S.ncard ≤ 2 * #T2 := by
          dsimp only [S]
          have hle := Set.ncard_union_le
            ((fun k : Fin n ↦ p.getVert (k.val - 1)) '' (T2 : Set (Fin n)))
            ((fun k : Fin n ↦ p.getVert (k.val + 1)) '' (T2 : Set (Fin n)))
          have h1 : ((fun k : Fin n ↦ p.getVert (k.val - 1)) '' (T2 : Set (Fin n))).ncard ≤ #T2 :=
            (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_coe_finset T2)
          have h2 : ((fun k : Fin n ↦ p.getVert (k.val + 1)) '' (T2 : Set (Fin n))).ncard ≤ #T2 :=
            (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_coe_finset T2)
          omega
        have hc_ge := card_connectedComponent_ge_of_isolated_and_extra hIS hxS hxI hisol
        rw [hI_card] at hc_ge
        have hT2_pos : 1 ≤ #T2 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT2)
        have htough := (SimpleGraph.isTough_iff.mp ht) S (by omega)
        have hcR : ((#T2 + 1 : ℕ) : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
          exact_mod_cast hc_ge
        have hSR : (S.ncard : ℝ) ≤ ((2 * #T2 : ℕ) : ℝ) := by exact_mod_cast hS_card
        push_cast at hcR hSR
        linarith

/-- **Proposition 2.5** (`arXiv:2406.17089`): a `2`-tough finite simple graph `G` is Hamiltonian
if and only if its `(n - 1)`-closure `kClosure (Fintype.card V - 1) G` is Hamiltonian. -/
theorem proposition_2_5 {G : SimpleGraph V} (ht : G.IsTough 2) :
    (kClosure (Fintype.card V - 1) G).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  refine ⟨fun hcl ↦ ?_, fun hG ↦ hG.mono (le_kClosure _ G)⟩
  set k := Fintype.card V - 1
  suffices haux : ∀ (d : ℕ) (H : SimpleGraph V), H.IsTough 2 →
      (kClosure k H).edgeSet.ncard - H.edgeSet.ncard ≤ d →
      (kClosure k H).IsHamiltonian → H.IsHamiltonian from haux _ G ht le_rfl hcl
  intro d
  induction d with
  | zero =>
    intro H _ hdiff hHcl
    have hsub := edgeSet_mono (le_kClosure k H)
    have hle_ncard := Set.ncard_le_ncard hsub
    rwa [edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub (by omega))]
  | succ d ih =>
    intro H hHt hdiff hHcl
    by_cases hclosed : IsKClosed k H
    · rwa [(kClosure_eq_self_iff k H).mpr hclosed] at hHcl
    · simp only [isKClosed_iff, not_forall] at hclosed
      obtain ⟨x, y, hxy, hdeg, hnotadj⟩ := hclosed
      let H' := H ⊔ edge x y
      have hH'_le_step : H' ≤ kClosureStep k H := by
        refine sup_le (le_kClosureStep k H) ?_
        rw [edge_le_iff]; exact .inr ((kClosureStep_adj k H x y).mpr ⟨hxy, .inr hdeg⟩)
      have hcl_eq : kClosure k H' = kClosure k H := le_antisymm
        ((kClosure_mono k hH'_le_step).trans_eq (kClosure_kClosureStep k H))
        (kClosure_mono k le_sup_left)
      have hlt_ncard : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (H.lt_sup_edge x y hxy hnotadj))
      have hle_cl_ncard : H'.edgeSet.ncard ≤ (kClosure k H').edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono (le_kClosure k H'))
      rw [hcl_eq] at hle_cl_ncard
      have hH't : H'.IsTough 2 := hHt.mono (by norm_num) le_sup_left
      have hH'_ham : H'.IsHamiltonian := ih H' hH't (by rw [hcl_eq]; omega) (hcl_eq ▸ hHcl)
      have hdeg' : Fintype.card V - 1 ≤ H.degree x + H.degree y := by
        simpa only [k, ncard_neighborSet] using hdeg
      exact (proposition_2_4 hHt hxy hnotadj hdeg').mp hH'_ham

end Prop24And25

/-! ### 3. `3`-Tough `(n - 2)`-Closure Stability (Specialization of Lemma 2.1 at `t = 2`) -/

section ThreeToughClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-pair `(n - 2)`-stability for `3`-tough graphs (the `3`-tough case of Lemma 2.1 at
`t = 2`, used in Theorem 2.1 Case 3): if `G` is `3`-tough and `x ≠ y` are nonadjacent with
`d(x) + d(y) ≥ n - 2`, then `G ⊔ edge x y` is Hamiltonian iff `G` is Hamiltonian. -/
theorem isHamiltonian_sup_edge_iff_of_isTough_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (ht : G.IsTough 3) (hxy : x ≠ y) (hnot : ¬ G.Adj x y)
    (hdeg : Fintype.card V - 2 ≤ G.degree x + G.degree y) :
    (G ⊔ edge x y).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.mono le_sup_left⟩
  by_cases hdeg1 : Fintype.card V - 1 ≤ G.degree x + G.degree y
  · exact (proposition_2_4 (ht.anti (by norm_num)) hxy hnot hdeg1).mp hH
  · have hne_top : G ≠ ⊤ := fun htop ↦ hnot (htop ▸ (top_adj x y).mpr hxy)
    have hn8 : 8 ≤ Fintype.card V := by
      have hcard := ht.ceil_two_mul_add_two_le_natCard hne_top
      rw [Nat.card_eq_fintype_card] at hcard
      have hceil : ⌈(2 : ℝ) * 3⌉₊ = 6 := by norm_num
      omega
    have hn3 : 3 ≤ Fintype.card V := by omega
    rcases isHamiltonian_or_exists_walk_of_sup_edge hn3 hH with hG | ⟨p, hp⟩
    · exact hG
    · by_contra hnh
      set n := Fintype.card V
      set m := n - 1
      have hlen : p.length = m := hp.length_eq
      obtain ⟨hcardA, hcardB, hdisjAB, h0A, hmB⟩ := hamiltonian_path_AB_props hp hn3 hnh
      let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj x (p.getVert (i.val + 1))
      let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) y
      have hcard_AB : #(A ∪ B) = m - 1 := by
        rw [Finset.card_union_of_disjoint hdisjAB, ← hcardA, ← hcardB,
          ncard_neighborSet, ncard_neighborSet]
        omega
      have hcard_sdiff : #(univ \ (A ∪ B)) = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hcard_AB]
        omega
      obtain ⟨u0, hu0_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hu0_notAB : u0 ∉ A ∧ u0 ∉ B := by
        have hmem : u0 ∈ univ \ (A ∪ B) := hu0_eq ▸ Finset.mem_singleton_self u0
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hmem
        exact hmem.2
      have hmemABU : ∀ i : Fin m, i ∈ A ∨ i ∈ B ∨ i = u0 := fun i ↦ by
        by_cases h : i ∈ A ∪ B
        · rcases Finset.mem_union.mp h with hA | hB
          · exact .inl hA
          · exact .inr (.inl hB)
        · right; right
          have : i ∈ univ \ (A ∪ B) := Finset.mem_sdiff.mpr ⟨mem_univ _, h⟩
          rw [hu0_eq, Finset.mem_singleton] at this
          exact this
      have hu0_pos : 1 ≤ u0.val := by
        by_contra! h0
        have : u0 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hu0_notAB.1 (this ▸ h0A)
      have hu0_lt : u0.val + 1 < m := by
        by_contra! hge
        have : u0 = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hu0_notAB.2 (this ▸ hmB)
      have hinj_getVert : ∀ {a b : ℕ}, a < n → b < n → p.getVert a = p.getVert b → a = b :=
        fun ha hb heq ↦ hp.isPath.getVert_injOn (show _ ≤ p.length by rw [hlen]; omega)
          (show _ ≤ p.length by rw [hlen]; omega) heq
      have hget0 : p.getVert 0 = x := Walk.getVert_zero p
      have hgetm : p.getVert m = y := by rw [← hlen, Walk.getVert_length]
      let T2 : Finset (Fin n) := univ.filter fun k ↦
        ∃ (hk1 : 1 ≤ k.val) (hkm : k.val < m),
          (⟨k.val - 1, by omega⟩ : Fin m) ∈ B ∧ (⟨k.val, hkm⟩ : Fin m) ∈ A
      by_cases hT2 : T2 = ∅
      · -- Case 1: `T2 = ∅`. No `B` immediately precedes `A` (except possibly across `u0`).
        have hno_BA_before : ∀ i j : Fin m, i.val < j.val → j.val < u0.val →
            i ∈ B → j ∉ A := by
          intro i j hij hju hiB hjA
          have hind : ∀ (d : ℕ) (_hd : i.val + d < u0.val),
              (⟨i.val + d, by omega⟩ : Fin m) ∈ B := by
            intro d
            induction d with
            | zero => intro _; simpa using hiB
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              rcases hmemABU ⟨i.val + d + 1, by omega⟩ with hA | hB | hU
              · exfalso
                have hk : (⟨i.val + d + 1, by omega⟩ : Fin n) ∈ T2 := by
                  rw [mem_filter]
                  exact ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega,
                    by simpa using hprev, hA⟩
                rw [hT2] at hk; exact notMem_empty _ hk
              · exact hB
              · have := congrArg Fin.val hU; dsimp at this; omega
          have hjB : j ∈ B := by
            simpa [Nat.add_sub_cancel' hij.le] using hind (j.val - i.val) (by omega)
          exact Finset.disjoint_left.mp hdisjAB hjA hjB
        have hno_BA_after : ∀ i j : Fin m, u0.val < i.val → i.val < j.val →
            i ∈ B → j ∉ A := by
          intro i j hui hij hiB hjA
          have hind : ∀ (d : ℕ) (_hd : i.val + d < m),
              (⟨i.val + d, by omega⟩ : Fin m) ∈ B := by
            intro d
            induction d with
            | zero => intro _; simpa using hiB
            | succ d ih =>
              intro hd
              have hprev := ih (by omega)
              rcases hmemABU ⟨i.val + d + 1, hd⟩ with hA | hB | hU
              · exfalso
                have hk : (⟨i.val + d + 1, by omega⟩ : Fin n) ∈ T2 := by
                  rw [mem_filter]
                  exact ⟨mem_univ _, by dsimp only; omega, hd, by simpa using hprev, hA⟩
                rw [hT2] at hk; exact notMem_empty _ hk
              · exact hB
              · have := congrArg Fin.val hU; dsimp at this; omega
          have hjB : j ∈ B := by
            simpa [Nat.add_sub_cancel' hij.le] using hind (j.val - i.val) (by omega)
          exact Finset.disjoint_left.mp hdisjAB hjA hjB
        let B1 : Finset (Fin m) := B.filter fun i ↦ i.val < u0.val
        let A2 : Finset (Fin m) := A.filter fun i ↦ u0.val < i.val
        by_cases hsplit : B1 = ∅ ∨ A2 = ∅
        · -- Subcase 1a: all of `A` lies strictly left of all of `B`, separated by `≤ 2` vertices.
          have hA_ne : A.Nonempty := ⟨⟨0, by omega⟩, h0A⟩
          have hB_ne : B.Nonempty := ⟨⟨m - 1, by omega⟩, hmB⟩
          let a : Fin m := A.max' hA_ne
          let b : Fin m := B.min' hB_ne
          have haA : a ∈ A := A.max'_mem hA_ne
          have hbB : b ∈ B := B.min'_mem hB_ne
          have hab : a.val < b.val := by
            by_contra! hge
            have hne_ab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisjAB haA (h ▸ hbB)
            have hba : b.val < a.val := lt_of_le_of_ne hge (fun h ↦ hne_ab (Fin.ext h.symm))
            rcases hsplit with hB1e | hA2e
            · have hb_ge : u0.val ≤ b.val := by
                by_contra! hlt
                have : b ∈ B1 := mem_filter.mpr ⟨hbB, hlt⟩
                rw [hB1e] at this; exact notMem_empty _ this
              have hb_gt : u0.val < b.val :=
                lt_of_le_of_ne hb_ge fun h ↦ hu0_notAB.2 (Fin.ext h ▸ hbB)
              exact hno_BA_after b a hb_gt hba hbB haA
            · have ha_le : a.val ≤ u0.val := by
                by_contra! hgt
                have : a ∈ A2 := mem_filter.mpr ⟨haA, hgt⟩
                rw [hA2e] at this; exact notMem_empty _ this
              have ha_lt : a.val < u0.val :=
                lt_of_le_of_ne ha_le fun h ↦ hu0_notAB.1 (Fin.ext h ▸ haA)
              exact hno_BA_before b a hba ha_lt hbB haA
          have hba_le : b.val ≤ a.val + 2 := by
            by_contra! hgt
            have h1 : (⟨a.val + 1, by omega⟩ : Fin m) ∉ A := fun h ↦
              not_lt_of_ge (A.le_max' _ h) (show a.val < a.val + 1 by omega)
            have h1B : (⟨a.val + 1, by omega⟩ : Fin m) ∉ B := fun h ↦
              not_lt_of_ge (B.min'_le _ h) (show a.val + 1 < b.val by omega)
            have h2 : (⟨a.val + 2, by omega⟩ : Fin m) ∉ A := fun h ↦
              not_lt_of_ge (A.le_max' _ h) (show a.val < a.val + 2 by omega)
            have h2B : (⟨a.val + 2, by omega⟩ : Fin m) ∉ B := fun h ↦
              not_lt_of_ge (B.min'_le _ h) (show a.val + 2 < b.val by omega)
            have hu1 : (⟨a.val + 1, by omega⟩ : Fin m) = u0 :=
              ((hmemABU _).resolve_left h1).resolve_left h1B
            have hu2 : (⟨a.val + 2, by omega⟩ : Fin m) = u0 :=
              ((hmemABU _).resolve_left h2).resolve_left h2B
            have := congrArg Fin.val (hu1.trans hu2.symm); dsimp at this; omega
          let S : Set V := {p.getVert (a.val + 1), p.getVert b.val,
            p.getVert u0.val, p.getVert (u0.val + 1)}
          let L : Set V := {w | ∃ i ≤ a.val, i ≠ u0.val ∧ i ≠ u0.val + 1 ∧ p.getVert i = w}
          let R : Set V := {w | ∃ j, b.val < j ∧ j < n ∧
            j ≠ u0.val ∧ j ≠ u0.val + 1 ∧ p.getVert j = w}
          have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
            refine two_le_card_connectedComponent_of_cut (L := L) (R := R) (a := x) (b := y)
              ⟨0, Nat.zero_le _, by omega, by omega, hget0⟩
              ⟨m, by omega, by omega, by omega, by omega, hgetm⟩ ?_ ?_ ?_ ?_ ?_
            · rw [Set.disjoint_left]
              rintro _ ⟨i, hi, hi1, hi2, rfl⟩ (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            · rw [Set.disjoint_left]
              rintro _ ⟨j, hj1, hj2, hj3, hj4, rfl⟩ (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            · intro w hw
              obtain ⟨idx, rfl, hidx⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
              have hne1 : idx ≠ a.val + 1 := fun h ↦ hw (.inl (by rw [h]))
              have hne2 : idx ≠ b.val := fun h ↦ hw (.inr (.inl (by rw [h])))
              have hne3 : idx ≠ u0.val := fun h ↦ hw (.inr (.inr (.inl (by rw [h]))))
              have hne4 : idx ≠ u0.val + 1 := fun h ↦ hw (.inr (.inr (.inr (by rw [h]; rfl))))
              by_cases hle : idx ≤ a.val
              · exact .inl ⟨idx, hle, hne3, hne4, rfl⟩
              · exact .inr ⟨idx, by omega, by omega, hne3, hne4, rfl⟩
            · rw [Set.disjoint_left]
              rintro _ ⟨i, hi, _, _, rfl⟩ ⟨j, hj1, hj2, _, _, heq⟩
              have := hinj_getVert (by omega) (by omega) heq.symm; omega
            · rintro _ ⟨i, hi, hiu, _, rfl⟩ _ ⟨j, hj1, hj2, _, hju1, rfl⟩ hadj
              have hi_notB : (⟨i, by omega⟩ : Fin m) ∉ B := fun h ↦
                not_lt_of_ge (B.min'_le _ h) (show i < b.val by omega)
              have hj_notA : (⟨j - 1, by omega⟩ : Fin m) ∉ A := fun h ↦
                not_lt_of_ge (A.le_max' _ h) (show a.val < j - 1 by omega)
              have hiA : (⟨i, by omega⟩ : Fin m) ∈ A :=
                ((hmemABU ⟨i, by omega⟩).resolve_right (by
                  rintro (hB | hU)
                  · exact hi_notB hB
                  · exact hiu (congrArg Fin.val hU)))
              have hjB : (⟨j - 1, by omega⟩ : Fin m) ∈ B :=
                ((hmemABU ⟨j - 1, by omega⟩).resolve_left hj_notA).resolve_right fun hU ↦ by
                  have := congrArg Fin.val hU; dsimp at this; omega
              have hiA' : G.Adj (p.getVert 0) (p.getVert (i + 1)) := by
                simpa [hget0] using (mem_filter.mp hiA).2
              have hjB' : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
                simpa [hgetm, m] using (mem_filter.mp hjB).2
              have hforb := not_adj_rule1 hp hn3 hnh (i := i) (j := j - 1) (by omega) (by omega)
                hiA' hjB'
              rw [Nat.sub_add_cancel (by omega)] at hforb
              exact hforb hadj
          have hS_card : S.ncard ≤ 4 :=
            (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                (Set.ncard_insert_le _ _).trans (by simp)
          have htough := (SimpleGraph.isTough_iff.mp ht) S hc2
          have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
            exact_mod_cast hc2
          have hSR : (S.ncard : ℝ) ≤ 4 := by exact_mod_cast hS_card
          linarith
        · -- Subcase 1b: `B1 ≠ ∅` and `A2 ≠ ∅`.
          rw [not_or] at hsplit
          have hB1_ne : B1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsplit.1
          have hA2_ne : A2.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsplit.2
          let B2 : Finset (Fin m) := B.filter fun j ↦ u0.val < j.val
          have hB2_ne : B2.Nonempty := ⟨⟨m - 1, by omega⟩, mem_filter.mpr ⟨hmB, by dsimp; omega⟩⟩
          let p0 : Fin m := B1.min' hB1_ne
          let q0 : Fin m := B2.min' hB2_ne
          have hp0_mem := mem_filter.mp (B1.min'_mem hB1_ne)
          have hq0_mem := mem_filter.mp (B2.min'_mem hB2_ne)
          have hp0_pos : 1 ≤ p0.val := by
            by_contra! h0
            have : p0 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact Finset.disjoint_left.mp hdisjAB h0A (this ▸ hp0_mem.1)
          have hq0_ge : u0.val + 2 ≤ q0.val := by
            obtain ⟨a2, ha2⟩ := hA2_ne
            have ha2_mem := mem_filter.mp ha2
            have hlt : a2.val < q0.val := by
              by_contra! hle
              rcases hle.eq_or_lt with heq | hlt'
              · have hqa : q0 = a2 := Fin.ext heq
                exact Finset.disjoint_left.mp hdisjAB ha2_mem.1 (hqa ▸ hq0_mem.1)
              · exact hno_BA_after q0 a2 hq0_mem.2 hlt' hq0_mem.1 ha2_mem.1
            omega
          have hA1 : ∀ (i : ℕ) (_hi : i < p0.val), (⟨i, by omega⟩ : Fin m) ∈ A := fun i hi ↦ by
            rcases hmemABU ⟨i, by omega⟩ with hA | hB | hU
            · exact hA
            · exfalso
              have hle := B1.min'_le ⟨i, by omega⟩ (mem_filter.mpr ⟨hB, by dsimp; omega⟩)
              exact not_lt_of_ge hle hi
            · have := congrArg Fin.val hU; dsimp at this; omega
          have hB1 : ∀ (j : ℕ) (_hj1 : p0.val ≤ j) (_hj2 : j < u0.val),
              (⟨j, by omega⟩ : Fin m) ∈ B :=
            fun j hj1 hj2 ↦ by
              rcases hj1.eq_or_lt with rfl | hlt
              · simpa using hp0_mem.1
              · rcases hmemABU ⟨j, by omega⟩ with hA | hB | hU
                · exact (hno_BA_before p0 ⟨j, by omega⟩ hlt hj2 hp0_mem.1 hA).elim
                · exact hB
                · have := congrArg Fin.val hU; dsimp at this; omega
          have hA2 : ∀ (i : ℕ) (_hi1 : u0.val < i) (_hi2 : i < q0.val),
              (⟨i, by omega⟩ : Fin m) ∈ A :=
            fun i hi1 hi2 ↦ by
              rcases hmemABU ⟨i, by omega⟩ with hA | hB | hU
              · exact hA
              · exfalso
                have hle := B2.min'_le ⟨i, by omega⟩ (mem_filter.mpr ⟨hB, by dsimp; omega⟩)
                exact not_lt_of_ge hle hi2
              · have := congrArg Fin.val hU; dsimp at this; omega
          have hB2 : ∀ (j : ℕ) (_hj1 : q0.val ≤ j) (_hj2 : j < m),
              (⟨j, by omega⟩ : Fin m) ∈ B :=
            fun j hj1 hj2 ↦ by
              rcases hj1.eq_or_lt with rfl | hlt
              · simpa using hq0_mem.1
              · rcases hmemABU ⟨j, hj2⟩ with hA | hB | hU
                · exact (hno_BA_after q0 ⟨j, hj2⟩ hq0_mem.2 hlt hq0_mem.1 hA).elim
                · exact hB
                · have := congrArg Fin.val hU; dsimp at this; omega
          let S : Set V := {p.getVert p0.val, p.getVert (u0.val + 1),
            p.getVert (u0.val + 2), p.getVert q0.val}
          let L : Set V := {w | ∃ i, (i < p0.val ∨ (u0.val + 2 < i ∧ i < q0.val)) ∧
            p.getVert i = w}
          let R : Set V := {w | ∃ j, ((p0.val < j ∧ j ≤ u0.val) ∨ (q0.val < j ∧ j < n)) ∧
            p.getVert j = w}
          have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
            refine two_le_card_connectedComponent_of_cut (L := L) (R := R) (a := x) (b := y)
              ⟨0, .inl (by omega), hget0⟩ ⟨m, .inr ⟨by omega, by omega⟩, hgetm⟩ ?_ ?_ ?_ ?_ ?_
            · rw [Set.disjoint_left]
              rintro _ ⟨i, hi, rfl⟩ (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            · rw [Set.disjoint_left]
              rintro _ ⟨j, hj, rfl⟩ (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            · intro w hw
              obtain ⟨idx, rfl, hidx⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
              have hne1 : idx ≠ p0.val := fun h ↦ hw (.inl (by rw [h]))
              have hne2 : idx ≠ u0.val + 1 := fun h ↦ hw (.inr (.inl (by rw [h])))
              have hne3 : idx ≠ u0.val + 2 := fun h ↦ hw (.inr (.inr (.inl (by rw [h]))))
              have hne4 : idx ≠ q0.val := fun h ↦ hw (.inr (.inr (.inr (by rw [h]; rfl))))
              by_cases h1 : idx < p0.val
              · exact .inl ⟨idx, .inl h1, rfl⟩
              · by_cases h2 : idx ≤ u0.val
                · exact .inr ⟨idx, .inl ⟨by omega, h2⟩, rfl⟩
                · by_cases h3 : idx < q0.val
                  · exact .inl ⟨idx, .inr ⟨by omega, h3⟩, rfl⟩
                  · exact .inr ⟨idx, .inr ⟨by omega, by omega⟩, rfl⟩
            · rw [Set.disjoint_left]
              rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, heq⟩
              have := hinj_getVert (by omega) (by omega) heq.symm; omega
            · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hadj
              rcases hi with hi1 | ⟨hi1, hi2⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
              · have hiA' : G.Adj (p.getVert 0) (p.getVert (i + 1)) := by
                  simpa [hget0] using (mem_filter.mp (hA1 i hi1)).2
                have hjB' : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
                  simpa [hgetm, m] using (mem_filter.mp (hB1 (j - 1) (by omega) (by omega))).2
                have hforb := not_adj_rule1 hp hn3 hnh (i := i) (j := j - 1) (by omega) (by omega)
                  hiA' hjB'
                rw [Nat.sub_add_cancel (by omega)] at hforb
                exact hforb hadj
              · have hiA' : G.Adj (p.getVert 0) (p.getVert (i + 1)) := by
                  simpa [hget0] using (mem_filter.mp (hA1 i hi1)).2
                have hjB' : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
                  simpa [hgetm, m] using (mem_filter.mp (hB2 (j - 1) (by omega) (by omega))).2
                have hforb := not_adj_rule1 hp hn3 hnh (i := i) (j := j - 1) (by omega) (by omega)
                  hiA' hjB'
                rw [Nat.sub_add_cancel (by omega)] at hforb
                exact hforb hadj
              · -- `u0 + 2 < i < q0` and `p0 < j ≤ u0`: use `not_adj_cycle2` with `k = j, m = i`.
                have hjB' : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
                  simpa [hgetm, m] using (mem_filter.mp (hB1 (j - 1) (by omega) (by omega))).2
                have hiA' : G.Adj (p.getVert 0) (p.getVert (i - 1)) := by
                  have h := (mem_filter.mp (hA2 (i - 2) (by omega) (by omega))).2
                  dsimp only at h
                  rw [show i - 2 + 1 = i - 1 by omega] at h
                  rw [hget0]; exact h
                exact not_adj_cycle2 hp hn3 hnh (by omega) (by omega) (by omega) hjB' hiA' hadj.symm
              · have hiA' : G.Adj (p.getVert 0) (p.getVert (i + 1)) := by
                  simpa [hget0] using (mem_filter.mp (hA2 i (by omega) hi2)).2
                have hjB' : G.Adj (p.getVert (j - 1)) (p.getVert (n - 1)) := by
                  simpa [hgetm, m] using (mem_filter.mp (hB2 (j - 1) (by omega) (by omega))).2
                have hforb := not_adj_rule1 hp hn3 hnh (i := i) (j := j - 1) (by omega) (by omega)
                  hiA' hjB'
                rw [Nat.sub_add_cancel (by omega)] at hforb
                exact hforb hadj
          have hS_card : S.ncard ≤ 4 :=
            (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
              (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                (Set.ncard_insert_le _ _).trans (by simp)
          have htough := (SimpleGraph.isTough_iff.mp ht) S hc2
          have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
            exact_mod_cast hc2
          have hSR : (S.ncard : ℝ) ≤ 4 := by exact_mod_cast hS_card
          linarith
      · -- Case 2 & 3: `T2 ≠ ∅`.
        have hnbr_T2 : ∀ k ∈ T2, ∀ r : ℕ, r < n → G.Adj (p.getVert k.val) (p.getVert r) →
            (r = k.val - 1 ∨ r = k.val + 1) ∨
            (∃ k' ∈ T2, r = k'.val - 1 ∨ r = k'.val + 1) ∨
            (r < k.val ∧ (r = u0.val ∨
              (r + 1 = u0.val ∧ (⟨u0.val - 1, by omega⟩ : Fin m) ∈ B))) ∨
            (k.val < r ∧ (r = u0.val + 1 ∨
              (r = u0.val + 2 ∧ (⟨u0.val + 1, by omega⟩ : Fin m) ∈ A))) := by
          intro k hk r hrn hadj
          rw [mem_filter] at hk
          obtain ⟨_, hk1, hkm, hkB, hkA⟩ := hk
          have hr_ne_k : r ≠ k.val := fun heq ↦ G.irrefl (heq ▸ hadj)
          have hr_ne_0 : r ≠ 0 := by
            rintro rfl
            have hA : (⟨k.val - 1, by omega⟩ : Fin m) ∈ A := by
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              dsimp only; rw [Nat.sub_add_cancel hk1]
              rw [hget0] at hadj; exact hadj.symm
            exact Finset.disjoint_left.mp hdisjAB hA hkB
          have hr_ne_m : r ≠ m := by
            rintro rfl
            have hB : (⟨k.val, hkm⟩ : Fin m) ∈ B := by
              rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
              dsimp only; rw [hgetm] at hadj; exact hadj
            exact Finset.disjoint_left.mp hdisjAB hkA hB
          by_cases hkm1 : r = k.val - 1
          · exact .inl (.inl hkm1)
          · by_cases hkp1 : r = k.val + 1
            · exact .inl (.inr hkp1)
            · rcases lt_or_gt_of_ne hr_ne_k with hlt | hgt
              · -- `1 ≤ r ≤ k - 2`
                have hr_le : r + 2 ≤ k.val := by omega
                rcases hmemABU ⟨r, by omega⟩ with hrA | hrB | hrU
                · exfalso
                  have hrA' : G.Adj (p.getVert 0) (p.getVert (r + 1)) := by
                    simpa [hget0] using (mem_filter.mp hrA).2
                  have hkB' : G.Adj (p.getVert (k.val - 1)) (p.getVert (n - 1)) := by
                    simpa [hgetm, m] using (mem_filter.mp hkB).2
                  have hforb := not_adj_rule1 hp hn3 hnh (i := r) (j := k.val - 1)
                    (by omega) (by omega) hrA' hkB'
                  rw [Nat.sub_add_cancel hk1] at hforb
                  exact hforb hadj.symm
                · rcases hmemABU ⟨r + 1, by omega⟩ with hr1A | hr1B | hr1U
                  · right; left
                    refine ⟨⟨r + 1, by omega⟩, ?_, .inl (by simp)⟩
                    rw [mem_filter]
                    exact ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega,
                      by simpa using hrB, hr1A⟩
                  · exfalso
                    have hr1B' : G.Adj (p.getVert (r + 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hr1B).2
                    have hkA' : G.Adj (p.getVert 0) (p.getVert (k.val + 1)) := by
                      simpa [hget0] using (mem_filter.mp hkA).2
                    exact not_adj_cycle3 hp hn3 hnh (by omega) hr_le (by omega) hr1B' hkA' hadj.symm
                  · right; right; left
                    have hru : r + 1 = u0.val := congrArg Fin.val hr1U
                    refine ⟨hlt, .inr ⟨hru, ?_⟩⟩
                    convert hrB using 1; exact Fin.ext (by dsimp only; omega)
                · right; right; left
                  exact ⟨hlt, .inl (congrArg Fin.val hrU)⟩
              · -- `k + 2 ≤ r ≤ m - 1`
                have hkr : k.val + 2 ≤ r := by omega
                rcases hmemABU ⟨r - 1, by omega⟩ with hr1A | hr1B | hr1U
                · rcases hmemABU ⟨r - 2, by omega⟩ with hr2A | hr2B | hr2U
                  · exfalso
                    have hkB' : G.Adj (p.getVert (k.val - 1)) (p.getVert (n - 1)) := by
                      simpa [hgetm, m] using (mem_filter.mp hkB).2
                    have hr2A' : G.Adj (p.getVert 0) (p.getVert (r - 1)) := by
                      have h := (mem_filter.mp hr2A).2
                      dsimp only at h
                      rw [show r - 2 + 1 = r - 1 by omega] at h
                      rw [hget0]; exact h
                    exact not_adj_cycle2 hp hn3 hnh hk1 hkr (by omega) hkB' hr2A' hadj
                  · right; left
                    refine ⟨⟨r - 1, by omega⟩, ?_, .inr (by dsimp only; omega)⟩
                    rw [mem_filter]
                    refine ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_, hr1A⟩
                    convert hr2B using 1
                  · right; right; right
                    have hru : r - 2 = u0.val := congrArg Fin.val hr2U
                    refine ⟨hgt, .inr ⟨by omega, ?_⟩⟩
                    convert hr1A using 1; exact Fin.ext (by dsimp only; omega)
                · exfalso
                  have hkA' : G.Adj (p.getVert 0) (p.getVert (k.val + 1)) := by
                    simpa [hget0] using (mem_filter.mp hkA).2
                  have hr1B' : G.Adj (p.getVert (r - 1)) (p.getVert (n - 1)) := by
                    simpa [hgetm, m] using (mem_filter.mp hr1B).2
                  have hforb := not_adj_rule1 hp hn3 hnh (i := k.val) (j := r - 1)
                    (by omega) (by omega) hkA' hr1B'
                  rw [Nat.sub_add_cancel (by omega)] at hforb
                  exact hforb hadj
                · right; right; right
                  have hru : r - 1 = u0.val := congrArg Fin.val hr1U
                  exact ⟨hgt, .inl (by omega)⟩
        by_cases hT2_one : #T2 = 1
        · -- Subcase 2a: `#T2 = 1`, say `T2 = {k0}`; `u0` lies on one side of `k0`, so `|S| ≤ 4`.
          obtain ⟨k0, hk0_eq⟩ := Finset.card_eq_one.mp hT2_one
          have hk0_mem : k0 ∈ T2 := hk0_eq ▸ Finset.mem_singleton_self k0
          have hk0_spec := mem_filter.mp hk0_mem
          obtain ⟨_, hk0_1, hk0_m, hk0B, hk0A⟩ := hk0_spec
          have hk0_ne_u0 : k0.val ≠ u0.val := fun h ↦ hu0_notAB.1
            (by convert hk0A using 1; exact Fin.ext (by dsimp only; exact h.symm))
          have hk0_ne_u01 : k0.val ≠ u0.val + 1 := fun h ↦ hu0_notAB.2
            (by convert hk0B using 1; exact Fin.ext (by dsimp only; omega))
          rcases lt_or_gt_of_ne hk0_ne_u0 with hku | huk
          · -- `k0 < u0`: `S = {v_{k0-1}, v_{k0+1}, v_{u0+1}, v_{u0+2}}`, extra `x = v_0`.
            let S : Set V := {p.getVert (k0.val - 1), p.getVert (k0.val + 1),
              p.getVert (u0.val + 1), p.getVert (u0.val + 2)}
            let I : Set V := {p.getVert k0.val}
            have hIS : Disjoint I S := by
              rw [Set.disjoint_singleton_left]
              rintro (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            have hxS : x ∉ S := by
              rintro (h | h | h | h)
              · have h0 := hinj_getVert (by omega) (by omega) (hget0.trans h)
                have h0B : (⟨0, by omega⟩ : Fin m) ∈ B := by
                  convert hk0B using 1; exact Fin.ext h0
                exact Finset.disjoint_left.mp hdisjAB h0A h0B
              · have := hinj_getVert (by omega) (by omega) (hget0.trans h); omega
              · have := hinj_getVert (by omega) (by omega) (hget0.trans h); omega
              · have := hinj_getVert (by omega) (by omega) (hget0.trans h); omega
            have hxI : x ∉ I := by
              intro h
              have := hinj_getVert (by omega) (by omega) (hget0.trans (Set.mem_singleton_iff.mp h))
              omega
            have hisol : ∀ w ∈ I, ∀ z : V, G.Adj w z → z ∈ S := by
              rintro _ rfl z hadj
              obtain ⟨r, rfl, hrlen⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support z)
              rcases hnbr_T2 k0 hk0_mem r (by omega) hadj with
                (rfl | rfl) | ⟨k', hk', hk'r⟩ | ⟨hlt, h1 | ⟨h1, _⟩⟩ | ⟨_, rfl | ⟨rfl, _⟩⟩
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · rw [hk0_eq, Finset.mem_singleton] at hk'
                subst hk'
                rcases hk'r with rfl | rfl
                · exact .inl rfl
                · exact .inr (.inl rfl)
              · omega
              · omega
              · exact .inr (.inr (.inl rfl))
              · exact .inr (.inr (.inr rfl))
            have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
              have h := card_connectedComponent_ge_of_isolated_and_extra hIS hxS hxI hisol
              rwa [Set.ncard_singleton] at h
            have hS_card : S.ncard ≤ 4 :=
              (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                  (Set.ncard_insert_le _ _).trans (by simp)
            have htough := (SimpleGraph.isTough_iff.mp ht) S hc2
            have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
              exact_mod_cast hc2
            have hSR : (S.ncard : ℝ) ≤ 4 := by exact_mod_cast hS_card
            linarith
          · -- `u0 < k0`: `S = {v_{k0-1}, v_{k0+1}, v_{u0-1}, v_{u0}}`, extra `y = v_m`.
            let S : Set V := {p.getVert (k0.val - 1), p.getVert (k0.val + 1),
              p.getVert (u0.val - 1), p.getVert u0.val}
            let I : Set V := {p.getVert k0.val}
            have hIS : Disjoint I S := by
              rw [Set.disjoint_singleton_left]
              rintro (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
              · have := hinj_getVert (by omega) (by omega) h; omega
            have hyS : y ∉ S := by
              rintro (h | h | h | h)
              · have := hinj_getVert (by omega) (by omega) (hgetm.trans h); omega
              · have hm1 := hinj_getVert (by omega) (by omega) (hgetm.trans h)
                have hmA : (⟨m - 1, by omega⟩ : Fin m) ∈ A := by
                  convert hk0A using 1; exact Fin.ext (by dsimp only; omega)
                exact Finset.disjoint_left.mp hdisjAB hmA hmB
              · have := hinj_getVert (by omega) (by omega) (hgetm.trans h); omega
              · have := hinj_getVert (by omega) (by omega) (hgetm.trans h); omega
            have hyI : y ∉ I := by
              intro h
              have := hinj_getVert (by omega) (by omega) (hgetm.trans (Set.mem_singleton_iff.mp h))
              omega
            have hisol : ∀ w ∈ I, ∀ z : V, G.Adj w z → z ∈ S := by
              rintro _ rfl z hadj
              obtain ⟨r, rfl, hrlen⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support z)
              rcases hnbr_T2 k0 hk0_mem r (by omega) hadj with
                (rfl | rfl) | ⟨k', hk', hk'r⟩ | ⟨_, rfl | ⟨h1, _⟩⟩ | ⟨hgt, h1 | ⟨h1, _⟩⟩
              · exact .inl rfl
              · exact .inr (.inl rfl)
              · rw [hk0_eq, Finset.mem_singleton] at hk'
                subst hk'
                rcases hk'r with rfl | rfl
                · exact .inl rfl
                · exact .inr (.inl rfl)
              · exact .inr (.inr (.inr rfl))
              · exact .inr (.inr (.inl (by rw [show r = u0.val - 1 by omega])))
              · omega
              · omega
            have hc2 : 2 ≤ Nat.card (G.induce Sᶜ).ConnectedComponent := by
              have h := card_connectedComponent_ge_of_isolated_and_extra hIS hyS hyI hisol
              rwa [Set.ncard_singleton] at h
            have hS_card : S.ncard ≤ 4 :=
              (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
                  (Set.ncard_insert_le _ _).trans (by simp)
            have htough := (SimpleGraph.isTough_iff.mp ht) S hc2
            have hc2R : (2 : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
              exact_mod_cast hc2
            have hSR : (S.ncard : ℝ) ≤ 4 := by exact_mod_cast hS_card
            linarith
        · -- Subcase 2b: `2 ≤ #T2`; `|S| ≤ 2 * #T2 + 4 < 3 * (#T2 + 1)`.
          have hT2_ge2 : 2 ≤ #T2 := by
            have hpos : 1 ≤ #T2 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT2)
            omega
          let I : Set V := (fun k : Fin n ↦ p.getVert k.val) '' (T2 : Set (Fin n))
          let S1 : Set V := (fun k : Fin n ↦ p.getVert (k.val - 1)) '' (T2 : Set (Fin n))
          let S2 : Set V := (fun k : Fin n ↦ p.getVert (k.val + 1)) '' (T2 : Set (Fin n))
          let SU1 : Set V := {p.getVert u0.val, p.getVert (u0.val + 1)}
          let SU2 : Set V :=
            if (⟨u0.val - 1, by omega⟩ : Fin m) ∈ B then {p.getVert (u0.val - 1)} else ∅
          let SU3 : Set V :=
            if (⟨u0.val + 1, by omega⟩ : Fin m) ∈ A then {p.getVert (u0.val + 2)} else ∅
          let S : Set V := S1 ∪ S2 ∪ SU1 ∪ SU2 ∪ SU3
          have hIS : Disjoint I S := by
            rw [Set.disjoint_left]
            rintro _ ⟨k, hk, rfl⟩ hmem
            rw [mem_coe, mem_filter] at hk
            obtain ⟨_, hk1, hkm, hkB, hkA⟩ := hk
            rcases hmem with (((⟨k', hk', heq⟩ | ⟨k', hk', heq⟩) | (heq | heq)) | hSU2) | hSU3
            · rw [mem_coe, mem_filter] at hk'
              obtain ⟨_, _, _, hk'B, _⟩ := hk'
              have hidx := hinj_getVert (by omega) (by omega) heq
              exact Finset.disjoint_left.mp hdisjAB hkA
                (by convert hk'B using 1; exact Fin.ext hidx.symm)
            · rw [mem_coe, mem_filter] at hk'
              obtain ⟨_, _, _, _, hk'A⟩ := hk'
              have hidx := hinj_getVert (by omega) (by omega) heq
              exact Finset.disjoint_left.mp hdisjAB
                (by convert hk'A using 1; exact Fin.ext (by dsimp only; omega)) hkB
            · have hidx := hinj_getVert (by omega) (by omega) heq
              exact hu0_notAB.1 (by convert hkA using 1; exact Fin.ext hidx.symm)
            · have hidx := hinj_getVert (by omega) (by omega) heq
              exact hu0_notAB.2 (by convert hkB using 1; exact Fin.ext (by dsimp only; omega))
            · dsimp only [SU2] at hSU2
              split_ifs at hSU2 with hBprev
              · have hidx := hinj_getVert (by omega) (by omega) (Set.mem_singleton_iff.mp hSU2)
                exact Finset.disjoint_left.mp hdisjAB hkA
                  (by convert hBprev using 1; exact Fin.ext (by dsimp only; exact hidx))
              · exact hSU2
            · dsimp only [SU3] at hSU3
              split_ifs at hSU3 with hAnext
              · have hidx := hinj_getVert (by omega) (by omega) (Set.mem_singleton_iff.mp hSU3)
                exact Finset.disjoint_left.mp hdisjAB
                  (by convert hAnext using 1; exact Fin.ext (by dsimp only; omega)) hkB
              · exact hSU3
          have hxS : x ∉ S := by
            rintro ((((⟨k', hk', heq⟩ | ⟨k', hk', heq⟩) | (heq | heq)) | hSU2) | hSU3)
            · rw [mem_coe, mem_filter] at hk'
              obtain ⟨_, _, _, hk'B, _⟩ := hk'
              have hidx := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm)
              exact Finset.disjoint_left.mp hdisjAB h0A
                (by convert hk'B using 1; exact Fin.ext hidx.symm)
            · rw [mem_coe, mem_filter] at hk'
              obtain ⟨_, _, _, _, _⟩ := hk'
              have := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm); omega
            · have := hinj_getVert (by omega) (by omega) (hget0.trans heq); omega
            · have := hinj_getVert (by omega) (by omega) (hget0.trans heq); omega
            · dsimp only [SU2] at hSU2
              split_ifs at hSU2 with hBprev
              · have hidx := hinj_getVert (by omega) (by omega)
                  (hget0.trans (Set.mem_singleton_iff.mp hSU2))
                exact Finset.disjoint_left.mp hdisjAB h0A
                  (by convert hBprev using 1; exact Fin.ext hidx)
              · exact hSU2
            · dsimp only [SU3] at hSU3
              split_ifs at hSU3 with hAnext
              · have := hinj_getVert (by omega) (by omega)
                  (hget0.trans (Set.mem_singleton_iff.mp hSU3))
                omega
              · exact hSU3
          have hxI : x ∉ I := by
            rintro ⟨k, hk, heq⟩
            rw [mem_coe, mem_filter] at hk
            obtain ⟨_, hk1, _, _, _⟩ := hk
            have := hinj_getVert (by omega) (by omega) (heq.trans hget0.symm); omega
          have hisol : ∀ w ∈ I, ∀ z : V, G.Adj w z → z ∈ S := by
            rintro _ ⟨k, hk, rfl⟩ z hadj
            obtain ⟨r, rfl, hrlen⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support z)
            rcases hnbr_T2 k hk r (by omega) hadj with
              (rfl | rfl) | ⟨k', hk', rfl | rfl⟩ | ⟨_, rfl | ⟨h1, hBprev⟩⟩ |
                ⟨_, rfl | ⟨rfl, hAnext⟩⟩
            · exact .inl (.inl (.inl (.inl ⟨k, hk, rfl⟩)))
            · exact .inl (.inl (.inl (.inr ⟨k, hk, rfl⟩)))
            · exact .inl (.inl (.inl (.inl ⟨k', hk', rfl⟩)))
            · exact .inl (.inl (.inl (.inr ⟨k', hk', rfl⟩)))
            · exact .inl (.inl (.inr (.inl rfl)))
            · left; right; dsimp only [SU2]; simp only [hBprev, ↓reduceIte]
              exact Set.mem_singleton_iff.mpr (by rw [show r = u0.val - 1 by omega])
            · exact .inl (.inl (.inr (.inr rfl)))
            · right; dsimp only [SU3]; simp only [hAnext, ↓reduceIte]; exact Set.mem_singleton _
          have hI_card : I.ncard = #T2 := by
            rw [Set.ncard_image_of_injective _
              (fun a b hab ↦ Fin.ext (hinj_getVert a.isLt b.isLt hab)), Set.ncard_coe_finset]
          have hS_card : S.ncard ≤ 2 * #T2 + 4 := by
            have h1 : S1.ncard ≤ #T2 :=
              (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_coe_finset T2)
            have h2 : S2.ncard ≤ #T2 :=
              (Set.ncard_image_le (Set.toFinite _)).trans_eq (Set.ncard_coe_finset T2)
            have h3 : SU1.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
            have h4 : SU2.ncard ≤ 1 := by dsimp only [SU2]; split_ifs <;> simp
            have h5 : SU3.ncard ≤ 1 := by dsimp only [SU3]; split_ifs <;> simp
            have := Set.ncard_union_le (S1 ∪ S2 ∪ SU1 ∪ SU2) SU3
            have := Set.ncard_union_le (S1 ∪ S2 ∪ SU1) SU2
            have := Set.ncard_union_le (S1 ∪ S2) SU1
            have := Set.ncard_union_le S1 S2
            dsimp only [S]; omega
          have hc_ge := card_connectedComponent_ge_of_isolated_and_extra hIS hxS hxI hisol
          rw [hI_card] at hc_ge
          have htough := (SimpleGraph.isTough_iff.mp ht) S (by omega)
          have hcR : ((#T2 + 1 : ℕ) : ℝ) ≤ (Nat.card (G.induce Sᶜ).ConnectedComponent : ℝ) := by
            exact_mod_cast hc_ge
          have hSR : (S.ncard : ℝ) ≤ ((2 * #T2 + 4 : ℕ) : ℝ) := by exact_mod_cast hS_card
          have hT2R : (2 : ℝ) ≤ (#T2 : ℝ) := by exact_mod_cast hT2_ge2
          push_cast at hcR hSR; linarith

/-- `(n - 2)`-closure stability for `3`-tough graphs (the `3`-tough specialization of Lemma 2.1 at
`t = 2`, used in Theorem 2.1 Case 3): a `3`-tough finite simple graph `G` is Hamiltonian if and
only if `kClosure (Fintype.card V - 2) G` is Hamiltonian. -/
theorem isHamiltonian_kClosure_sub_two_iff_of_isTough_three {G : SimpleGraph V} (ht : G.IsTough 3) :
    (kClosure (Fintype.card V - 2) G).IsHamiltonian ↔ G.IsHamiltonian := by
  classical
  refine ⟨fun hcl ↦ ?_, fun hG ↦ hG.mono (le_kClosure _ G)⟩
  set k := Fintype.card V - 2
  suffices haux : ∀ (d : ℕ) (H : SimpleGraph V), H.IsTough 3 →
      (kClosure k H).edgeSet.ncard - H.edgeSet.ncard ≤ d →
      (kClosure k H).IsHamiltonian → H.IsHamiltonian from haux _ G ht le_rfl hcl
  intro d
  induction d with
  | zero =>
    intro H _ hdiff hHcl
    have hsub := edgeSet_mono (le_kClosure k H)
    have hle_ncard := Set.ncard_le_ncard hsub
    rwa [edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub (by omega))]
  | succ d ih =>
    intro H hHt hdiff hHcl
    by_cases hclosed : IsKClosed k H
    · rwa [(kClosure_eq_self_iff k H).mpr hclosed] at hHcl
    · simp only [isKClosed_iff, not_forall] at hclosed
      obtain ⟨x, y, hxy, hdeg, hnotadj⟩ := hclosed
      let H' := H ⊔ edge x y
      have hH'_le_step : H' ≤ kClosureStep k H := by
        refine sup_le (le_kClosureStep k H) ?_
        rw [edge_le_iff]; exact .inr ((kClosureStep_adj k H x y).mpr ⟨hxy, .inr hdeg⟩)
      have hcl_eq : kClosure k H' = kClosure k H := le_antisymm
        ((kClosure_mono k hH'_le_step).trans_eq (kClosure_kClosureStep k H))
        (kClosure_mono k le_sup_left)
      have hlt_ncard : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (H.lt_sup_edge x y hxy hnotadj))
      have hle_cl_ncard : H'.edgeSet.ncard ≤ (kClosure k H').edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono (le_kClosure k H'))
      rw [hcl_eq] at hle_cl_ncard
      have hH't : H'.IsTough 3 := hHt.mono (by norm_num) le_sup_left
      have hH'_ham : H'.IsHamiltonian := ih H' hH't (by rw [hcl_eq]; omega) (hcl_eq ▸ hHcl)
      have hdeg' : Fintype.card V - 2 ≤ H.degree x + H.degree y := by
        simpa only [k, ncard_neighborSet] using hdeg
      exact (isHamiltonian_sup_edge_iff_of_isTough_three hHt hxy hnotadj hdeg').mp hH'_ham

end ThreeToughClosure

end Papers.arxiv_2406_17089
