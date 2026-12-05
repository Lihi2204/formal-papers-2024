module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.SingleSoliton
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Alternating Lassos and Odd-Cycle Non-Determinism

This module defines alternating lassos in soliton graphs, establishes their exact parity-determined
edge-weight profiles, and proves that any soliton graph with an odd-cycle alternating lasso is not
strongly deterministic (via a single-soliton burst traversing the odd cycle twice clockwise vs.
twice counterclockwise).

Even-cycle alternating lassos are handled in `EvenLasso.lean`.

## Main definitions

- `Papers.arxiv_2409_06969.AlternatingLasso`: simple alternating tail from an exterior node
  attached to a simple alternating cycle.
- `Papers.arxiv_2409_06969.HasAlternatingLasso`: existential predicate for an alternating lasso.

## Main results

- `Papers.arxiv_2409_06969.AlternatingLasso.odd_weights` and
  `Papers.arxiv_2409_06969.AlternatingLasso.even_weights`: exact edge-weight profiles.
- `Papers.arxiv_2409_06969.AlternatingLasso.not_stronglyDeterministic_of_oddLasso`: odd
  alternating lassos break strong determinism.
-/

public section

namespace Papers.arxiv_2409_06969

/-! ### Undirected Edge Equality Helper -/

/-- Undirected equality of two pairs of vertices `{u, v} = {a, b}`. -/
public def edgeEq {N : Type*} (u v a b : N) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- Unfolding characterization of `edgeEq`. -/
public theorem edgeEq_iff {N : Type*} (u v a b : N) :
    edgeEq u v a b ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rfl

public theorem edgeEq_refl {N : Type*} (u v : N) : edgeEq u v u v :=
  Or.inl ⟨rfl, rfl⟩

public theorem edgeEq_swap {N : Type*} (u v : N) : edgeEq u v v u :=
  Or.inr ⟨rfl, rfl⟩

public theorem edgeEq_symm_left {N : Type*} {u v a b : N} (h : edgeEq u v a b) :
    edgeEq v u a b :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)

public theorem edgeEq_comm {N : Type*} {u v a b : N} : edgeEq u v a b ↔ edgeEq a b u v :=
  ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩),
   fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.symm, h1.symm⟩)⟩

public theorem edgeEq_trans {N : Type*} {a b c d e f : N}
    (h1 : edgeEq a b c d) (h2 : edgeEq c d e f) : edgeEq a b e f := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact edgeEq_symm_left h2

/-! ### Alternating Lassos and Basic Structural Lemmas -/

/-- An alternating lasso in `G`: a simple tail `tail = [u₀, ..., u_{p-1}]` (`p ≥ 1`, `u₀` exterior)
attached to a simple cycle `cyc = [c₀, ..., c_{L-1}]` (`L ≥ 3`) with `(tail ++ cyc).Nodup` and
alternating edge weights along `tail ++ [c₀]`, across `(u_{p-1}, c₀, c₁)`, and at every vertex
`c₁, ..., c_{L-1}` of the cycle. -/
public structure AlternatingLasso {N : Type*} (G : WeightedGraph N) where
  /-- Vertices of the tail strictly preceding the cycle entry point `cyc[0]`. -/
  tail : List N
  /-- Vertices of the cycle starting at the entry point `cyc[0]`. -/
  cyc : List N
  /-- The tail has at least one vertex (`tail[0]` is exterior). -/
  tail_pos : 1 ≤ tail.length
  /-- The cycle has length at least `3`. -/
  cyc_ge_three : 3 ≤ cyc.length
  /-- All vertices in `tail ++ cyc` are pairwise distinct. -/
  nodup : (tail ++ cyc).Nodup
  /-- The starting vertex `tail[0]` is exterior. -/
  first_exterior : G.IsExterior (tail[0]'(by omega))
  /-- Consecutive tail vertices are adjacent. -/
  tail_adj : ∀ i (hi : i + 1 < tail.length),
    G.graph.Adj (tail[i]'(Nat.lt_of_succ_lt hi)) (tail[i + 1]'hi)
  /-- The last tail vertex is adjacent to the cycle entry `cyc[0]`. -/
  attach_adj : G.graph.Adj (tail[tail.length - 1]'(by omega)) (cyc[0]'(by omega))
  /-- Consecutive cycle vertices are adjacent. -/
  cyc_adj : ∀ j (hj : j < cyc.length),
    G.graph.Adj (cyc[j]'hj) (cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))
  /-- Edge weights alternate along the tail. -/
  tail_alt : ∀ i (hi : i + 2 < tail.length),
    G.weight (tail[i]'(by omega)) (tail[i + 1]'(by omega)) ≠
      G.weight (tail[i + 1]'(by omega)) (tail[i + 2]'hi)
  /-- Edge weights alternate across the last tail vertex into `cyc[0]`. -/
  tail_attach_alt : ∀ (hp : 2 ≤ tail.length),
    G.weight (tail[tail.length - 2]'(by omega)) (tail[tail.length - 1]'(by omega)) ≠
      G.weight (tail[tail.length - 1]'(by omega)) (cyc[0]'(by omega))
  /-- Edge weights alternate across the attachment `(u_{p-1}, c₀, c₁)`. -/
  attach_cyc_alt :
    G.weight (tail[tail.length - 1]'(by omega)) (cyc[0]'(by omega)) ≠
      G.weight (cyc[0]'(by omega)) (cyc[1]'(by omega))
  /-- Edge weights alternate at every non-entry vertex `c_j` (`1 ≤ j < L`) of the cycle. -/
  cyc_alt : ∀ j (hj1 : 1 ≤ j) (hj2 : j < cyc.length),
    G.weight (cyc[j - 1]'(by omega)) (cyc[j]'hj2) ≠
      G.weight (cyc[j]'hj2) (cyc[(j + 1) % cyc.length]'(Nat.mod_lt _ (by omega)))

/-- Existence of an alternating lasso in `G`. -/
public def HasAlternatingLasso {N : Type*} (G : WeightedGraph N) : Prop :=
  Nonempty (AlternatingLasso G)

/-- Characterization of `HasAlternatingLasso`. -/
public theorem hasAlternatingLasso_iff {N : Type*} (G : WeightedGraph N) :
    HasAlternatingLasso G ↔ Nonempty (AlternatingLasso G) :=
  Iff.rfl

namespace AlternatingLasso

variable {N : Type*} {G : WeightedGraph N} (L : AlternatingLasso G)

/-- The stem `tail ++ [cyc[0]]` of length `tail.length + 1`. -/
public def stem : List N :=
  L.tail ++ [L.cyc[0]'(by have := L.cyc_ge_three; omega)]

public theorem stem_length : L.stem.length = L.tail.length + 1 := by
  simp [stem]

public theorem stem_getElem_lt {i : ℕ} (hi : i < L.tail.length) :
    L.stem[i]'(by rw [L.stem_length]; omega) = L.tail[i]'hi := by
  simp [stem, List.getElem_append_left hi]

public theorem stem_getElem_last :
    L.stem[L.tail.length]'(by rw [L.stem_length]; omega) =
      L.cyc[0]'(by have := L.cyc_ge_three; omega) := by
  simp [stem]

public theorem tail_nodup : L.tail.Nodup :=
  (List.nodup_append.mp L.nodup).1

public theorem cyc_nodup : L.cyc.Nodup :=
  (List.nodup_append.mp L.nodup).2.1

public theorem tail_disjoint_cyc {a b : ℕ} (ha : a < L.tail.length) (hb : b < L.cyc.length) :
    L.tail[a]'ha ≠ L.cyc[b]'hb :=
  (List.nodup_append.mp L.nodup).2.2 _ (List.getElem_mem ha) _ (List.getElem_mem hb)

public theorem stem_nodup : L.stem.Nodup := by
  rw [stem, List.nodup_append]
  refine ⟨L.tail_nodup, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
  rw [List.mem_singleton] at hy
  subst hy
  exact (List.nodup_append.mp L.nodup).2.2 x hx _ (List.getElem_mem _)

public theorem tail_inj {a b : ℕ} (ha : a < L.tail.length) (hb : b < L.tail.length)
    (heq : L.tail[a]'ha = L.tail[b]'hb) : a = b := by
  have hinj := List.nodup_iff_injective_getElem.mp L.tail_nodup
  exact congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)

public theorem cyc_inj {a b : ℕ} (ha : a < L.cyc.length) (hb : b < L.cyc.length)
    (heq : L.cyc[a]'ha = L.cyc[b]'hb) : a = b := by
  have hinj := List.nodup_iff_injective_getElem.mp L.cyc_nodup
  exact congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)

public theorem stem_inj {a b : ℕ} (ha : a < L.stem.length) (hb : b < L.stem.length)
    (heq : L.stem[a]'ha = L.stem[b]'hb) : a = b := by
  have hinj := List.nodup_iff_injective_getElem.mp L.stem_nodup
  exact congrArg Fin.val (hinj (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq)

public theorem stem_adj {i : ℕ} (hi : i < L.tail.length) :
    G.graph.Adj (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) := by
  rw [L.stem_getElem_lt hi]
  by_cases hlast : i + 1 = L.tail.length
  · have heq : L.stem[i + 1]'(by rw [L.stem_length]; omega) =
        L.cyc[0]'(by have := L.cyc_ge_three; omega) := by
      simpa only [hlast] using L.stem_getElem_last
    rw [heq]
    have hi_eq : i = L.tail.length - 1 := by omega
    simpa only [hi_eq] using L.attach_adj
  · rw [L.stem_getElem_lt (by omega)]
    exact L.tail_adj i (by omega)

public theorem stem_alt {i : ℕ} (hi : i + 1 < L.tail.length) :
    G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) ≠
    G.weight (L.stem[i + 1]'(by rw [L.stem_length]; omega))
      (L.stem[i + 2]'(by rw [L.stem_length]; omega)) := by
  rw [L.stem_getElem_lt (by omega), L.stem_getElem_lt hi]
  by_cases hlast : i + 2 = L.tail.length
  · have heq : L.stem[i + 2]'(by rw [L.stem_length]; omega) =
        L.cyc[0]'(by have := L.cyc_ge_three; omega) := by
      simpa only [hlast] using L.stem_getElem_last
    rw [heq]
    have h1 : i = L.tail.length - 2 := by omega
    have h2 : i + 1 = L.tail.length - 1 := by omega
    have ht1 : L.tail[i]'(by omega) = L.tail[L.tail.length - 2]'(by omega) := by
      simp only [h1]
    have ht2 : L.tail[i + 1]'hi = L.tail[L.tail.length - 1]'(by omega) := by
      simp only [h2]
    rw [ht1, ht2]
    exact L.tail_attach_alt (by omega)
  · rw [L.stem_getElem_lt (by omega)]
    exact L.tail_alt i (by omega)

/-- Stem edges and cycle edges are disjoint in an alternating lasso. -/
public theorem stem_edge_ne_cyc_edge {i r : ℕ} (hi : i < L.tail.length) (hr : r < L.cyc.length) :
    ¬ edgeEq (L.stem[i]'(by rw [L.stem_length]; omega))
        (L.stem[i + 1]'(by rw [L.stem_length]; omega))
        (L.cyc[r]'hr)
        (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega))) := by
  rw [L.stem_getElem_lt hi]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact L.tail_disjoint_cyc hi hr h1
  · exact L.tail_disjoint_cyc hi (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)) h1

/-- Distinct stem edges are distinct undirected edges. -/
public theorem stem_edge_inj {i j : ℕ} (hi : i < L.tail.length) (hj : j < L.tail.length)
    (h : edgeEq (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega))
      (L.stem[j]'(by rw [L.stem_length]; omega))
      (L.stem[j + 1]'(by rw [L.stem_length]; omega))) : i = j := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega) h1
  · have e1 := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega) h1
    have e2 := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega) h2
    omega

/-- Distinct cycle edges are distinct undirected edges (since `cyc.length ≥ 3`). -/
public theorem cyc_edge_inj {r s : ℕ} (hr : r < L.cyc.length) (hs : s < L.cyc.length)
    (h : edgeEq (L.cyc[r]'hr)
      (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))
      (L.cyc[s]'hs)
      (L.cyc[(s + 1) % L.cyc.length]'(Nat.mod_lt _ (by have := L.cyc_ge_three; omega)))) :
    r = s := by
  have hL := L.cyc_ge_three
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact L.cyc_inj hr hs h1
  · have e1 := L.cyc_inj hr (Nat.mod_lt _ (by omega)) h1
    have e2 := L.cyc_inj (Nat.mod_lt _ (by omega)) hs h2
    by_cases hr' : r + 1 = L.cyc.length <;> by_cases hs' : s + 1 = L.cyc.length
    · omega
    · rw [hr', Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt (by omega)] at e1; omega
    · rw [hs', Nat.mod_self] at e1; rw [Nat.mod_eq_of_lt (by omega)] at e2; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at e1 e2; omega

/-- Any vertex with two distinct adjacent neighbors in a soliton graph is interior. -/
private theorem isInterior_of_two_adj (hG : G.IsSolitonGraph) {v a b : N}
    (ha : G.graph.Adj v a) (hb : G.graph.Adj v b) (hab : a ≠ b) : G.IsInterior v := by
  classical
  have := hG.finite_nodes
  have := Fintype.ofFinite N
  rw [WeightedGraph.isInterior_iff, G.nodeDegree_eq_card_filter]
  have hsub : ({a, b} : Finset N) ⊆ Finset.univ.filter (fun x ↦ G.graph.Adj v x) := by
    intro x hx
    rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨Finset.mem_univ _, ha⟩
    · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨Finset.mem_univ _, hb⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hcard
  omega

/-- Every vertex of the cycle is interior. -/
public theorem cyc_isInterior (hG : G.IsSolitonGraph) {j : ℕ} (hj : j < L.cyc.length) :
    G.IsInterior (L.cyc[j]'hj) := by
  have hL := L.cyc_ge_three
  let prev := (j + L.cyc.length - 1) % L.cyc.length
  let next := (j + 1) % L.cyc.length
  have hprev_lt : prev < L.cyc.length := Nat.mod_lt _ (by omega)
  have hnext_lt : next < L.cyc.length := Nat.mod_lt _ (by omega)
  have hprev_succ : (prev + 1) % L.cyc.length = j := by
    dsimp only [prev]
    have : (j + L.cyc.length - 1) % L.cyc.length + 1 ≡ j + L.cyc.length [MOD L.cyc.length] := by
      have h1 : (j + L.cyc.length - 1) + 1 = j + L.cyc.length := by omega
      calc (j + L.cyc.length - 1) % L.cyc.length + 1
        _ ≡ (j + L.cyc.length - 1) + 1 [MOD L.cyc.length] :=
          (Nat.mod_modEq _ _).add_right 1
        _ = j + L.cyc.length := h1
    rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at this
    exact this
  have hadj1 : G.graph.Adj (L.cyc[j]'hj) (L.cyc[prev]'hprev_lt) := by
    have ha := (L.cyc_adj prev hprev_lt).symm
    simpa only [hprev_succ] using ha
  have hadj2 : G.graph.Adj (L.cyc[j]'hj) (L.cyc[next]'hnext_lt) := L.cyc_adj j hj
  have hne : L.cyc[prev]'hprev_lt ≠ L.cyc[next]'hnext_lt := by
    intro heq
    have hidx := L.cyc_inj hprev_lt hnext_lt heq
    dsimp only [prev, next] at hidx
    by_cases hj0 : j = 0
    · subst hj0
      have h1 : (0 + L.cyc.length - 1) % L.cyc.length = L.cyc.length - 1 := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (0 + 1) % L.cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hjL : j + 1 = L.cyc.length
      · have h1 : (j + L.cyc.length - 1) % L.cyc.length = j - 1 := by
          have : j + L.cyc.length - 1 = (j - 1) + L.cyc.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (j + 1) % L.cyc.length = 0 := by rw [hjL, Nat.mod_self]
        omega
      · have h1 : (j + L.cyc.length - 1) % L.cyc.length = j - 1 := by
          have : j + L.cyc.length - 1 = (j - 1) + L.cyc.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (j + 1) % L.cyc.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        omega
  exact isInterior_of_two_adj hG hadj1 hadj2 hne

/-- Every intermediate tail vertex `tail[i]` (`0 < i < tail.length`) is interior. -/
public theorem tail_mid_isInterior (hG : G.IsSolitonGraph) {i : ℕ}
    (hi0 : 0 < i) (hi : i < L.tail.length) :
    G.IsInterior (L.tail[i]'hi) := by
  have ha1 : G.graph.Adj (L.tail[i]'hi) (L.stem[i - 1]'(by rw [L.stem_length]; omega)) := by
    rw [← L.stem_getElem_lt hi]
    have ha := (L.stem_adj (i := i - 1) (by omega)).symm
    have heq : i - 1 + 1 = i := by omega
    simpa only [heq] using ha
  have ha2 : G.graph.Adj (L.tail[i]'hi) (L.stem[i + 1]'(by rw [L.stem_length]; omega)) := by
    rw [← L.stem_getElem_lt hi]
    exact L.stem_adj hi
  have hne : L.stem[i - 1]'(by rw [L.stem_length]; omega) ≠
      L.stem[i + 1]'(by rw [L.stem_length]; omega) := by
    intro h
    have := L.stem_inj (by rw [L.stem_length]; omega) (by rw [L.stem_length]; omega) h
    omega
  exact isInterior_of_two_adj hG ha1 ha2 hne

/-- `cyc[0]` and `cyc[1]` are adjacent. -/
public theorem cyc_adj_zero_one :
    G.graph.Adj (L.cyc[0]'(by have := L.cyc_ge_three; omega))
      (L.cyc[1]'(by have := L.cyc_ge_three; omega)) := by
  have hL := L.cyc_ge_three
  have h := L.cyc_adj 0 (by omega)
  have h1 : (0 + 1) % L.cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
  simpa only [h1] using h

/-- Cycle edge weights alternate with index parity from `(c₀, c₁)`. -/
public theorem cyc_weight_parity (hG : G.IsSolitonGraph) {j : ℕ} (hj : j < L.cyc.length) :
    G.weight (L.cyc[j]'hj) (L.cyc[(j + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega))) =
      if j % 2 = 0 then
        G.weight (L.cyc[0]'(by have := L.cyc_ge_three; omega))
          (L.cyc[1]'(by have := L.cyc_ge_three; omega))
      else
        3 - G.weight (L.cyc[0]'(by have := L.cyc_ge_three; omega))
          (L.cyc[1]'(by have := L.cyc_ge_three; omega)) := by
  have hL := L.cyc_ge_three
  have hbin := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted
  induction j with
  | zero =>
    simp only [Nat.zero_mod, ↓reduceIte]
    have h1 : (0 + 1) % L.cyc.length = 1 := Nat.mod_eq_of_lt (by omega)
    simp only [h1]
  | succ j ih =>
    have hj_lt : j < L.cyc.length := by omega
    have hprev := ih hj_lt
    have hmod : (j + 1) % L.cyc.length = j + 1 := Nat.mod_eq_of_lt hj
    simp only [hmod] at hprev
    have halt := L.cyc_alt (j + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at halt
    have h12_0 := hbin _ _ L.cyc_adj_zero_one
    have h12_next := hbin _ _ (L.cyc_adj (j + 1) hj)
    rw [hprev] at halt
    split_ifs at halt ⊢ with hje hje' <;> rcases h12_0 with h0 | h0 <;>
      rcases h12_next with hn | hn <;> omega

/-- Stem edge weights alternate with distance from `c₀`. -/
public theorem stem_weight_parity (hG : G.IsSolitonGraph) {i : ℕ} (hi : i < L.tail.length) :
    G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
      (L.stem[i + 1]'(by rw [L.stem_length]; omega)) =
      if (L.tail.length - 1 - i) % 2 = 0 then
        G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
          (L.cyc[0]'(by have := L.cyc_ge_three; omega))
      else
        3 - G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
          (L.cyc[0]'(by have := L.cyc_ge_three; omega)) := by
  have hbin := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted
  have h12_att := hbin _ _ L.attach_adj
  induction hrem : (L.tail.length - 1 - i) generalizing i with
  | zero =>
    have hi_eq : i = L.tail.length - 1 := by omega
    subst hi_eq
    have h1 : L.tail.length - 1 + 1 = L.tail.length := by have := L.tail_pos; omega
    rw [L.stem_getElem_lt hi]
    have hst : L.stem[L.tail.length - 1 + 1]'(by rw [L.stem_length]; omega) =
        L.cyc[0]'(by have := L.cyc_ge_three; omega) := by
      simpa only [h1] using L.stem_getElem_last
    rw [hst]
    simp
  | succ k ih =>
    have hi1 : i + 1 < L.tail.length := by omega
    have hnext := ih hi1 (by omega)
    have halt := L.stem_alt hi1
    have h12_i := hbin _ _ (L.stem_adj hi)
    rw [hnext] at halt
    split_ifs at halt ⊢ <;> rcases h12_att with ha | ha <;> rcases h12_i with hiw | hiw <;> omega

/-- Exact edge weights for an odd-cycle alternating lasso (`L.cyc.length % 2 = 1`). -/
public theorem odd_weights (hG : G.IsSolitonGraph) (hodd : L.cyc.length % 2 = 1) :
    G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
        (L.cyc[0]'(by have := L.cyc_ge_three; omega)) = 2 ∧
    G.weight (L.cyc[0]'(by have := L.cyc_ge_three; omega))
        (L.cyc[1]'(by have := L.cyc_ge_three; omega)) = 1 ∧
    (∀ j (hj : j < L.cyc.length),
      G.weight (L.cyc[j]'hj) (L.cyc[(j + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega))) =
        if j % 2 = 0 then 1 else 2) ∧
    (∀ i (hi : i < L.tail.length),
      G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
        (L.stem[i + 1]'(by rw [L.stem_length]; omega)) =
        if (L.tail.length - 1 - i) % 2 = 0 then 2 else 1) := by
  have hL := L.cyc_ge_three
  have hbin := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted
  have h12_c0 := hbin _ _ L.cyc_adj_zero_one
  have h12_att := hbin _ _ L.attach_adj
  have hlast_w := L.cyc_weight_parity hG (j := L.cyc.length - 1) (by omega)
  have hlast_ev : (L.cyc.length - 1) % 2 = 0 := by omega
  have hlast_mod : (L.cyc.length - 1 + 1) % L.cyc.length = 0 := by
    rw [show L.cyc.length - 1 + 1 = L.cyc.length by omega, Nat.mod_self]
  simp only [hlast_ev, ↓reduceIte, hlast_mod] at hlast_w
  have hc01 : G.weight (L.cyc[0]'(by omega)) (L.cyc[1]'(by omega)) = 1 := by
    rcases h12_c0 with h1 | h2
    · exact h1
    · exfalso
      have hint := L.cyc_isInterior hG (j := 0) (by omega)
      have huniq := (hG.existsUnique_weight_two hint).1
      have ha2 : G.graph.Adj (L.cyc[0]'(by omega)) (L.cyc[L.cyc.length - 1]'(by omega)) := by
        have := (L.cyc_adj (L.cyc.length - 1) (by omega)).symm
        simpa only [hlast_mod] using this
      have hw2 : G.weight (L.cyc[0]'(by omega)) (L.cyc[L.cyc.length - 1]'(by omega)) = 2 := by
        rw [G.weight_symm, hlast_w, h2]
      have heq := huniq.unique ⟨L.cyc_adj_zero_one, h2⟩ ⟨ha2, hw2⟩
      have hidx := L.cyc_inj (by omega) (by omega) heq
      omega
  have hatt : G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
      (L.cyc[0]'(by omega)) = 2 := by
    have halt := L.attach_cyc_alt
    rw [hc01] at halt
    rcases h12_att with h1 | h2
    · exact absurd h1 halt
    · exact h2
  refine ⟨hatt, hc01, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [L.cyc_weight_parity hG hj, hc01]
  · rw [L.stem_weight_parity hG hi, hatt]

/-- Exact edge weights for an even-cycle alternating lasso (`L.cyc.length % 2 = 0`). -/
public theorem even_weights (hG : G.IsSolitonGraph) (heven : L.cyc.length % 2 = 0) :
    4 ≤ L.cyc.length ∧
    G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
        (L.cyc[0]'(by have := L.cyc_ge_three; omega)) = 1 ∧
    G.weight (L.cyc[0]'(by have := L.cyc_ge_three; omega))
        (L.cyc[1]'(by have := L.cyc_ge_three; omega)) = 2 ∧
    (∀ j (hj : j < L.cyc.length),
      G.weight (L.cyc[j]'hj) (L.cyc[(j + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega))) =
        if j % 2 = 0 then 2 else 1) ∧
    (∀ i (hi : i < L.tail.length),
      G.weight (L.stem[i]'(by rw [L.stem_length]; omega))
        (L.stem[i + 1]'(by rw [L.stem_length]; omega)) =
        if (L.tail.length - 1 - i) % 2 = 0 then 1 else 2) := by
  have hL := L.cyc_ge_three
  have hL4 : 4 ≤ L.cyc.length := by omega
  have hbin := (WeightedGraph.isBinaryWeighted_iff _).mp hG.isBinaryWeighted
  have h12_c0 := hbin _ _ L.cyc_adj_zero_one
  have h12_att := hbin _ _ L.attach_adj
  have hlast_w := L.cyc_weight_parity hG (j := L.cyc.length - 1) (by omega)
  have hlast_odd : ¬ ((L.cyc.length - 1) % 2 = 0) := by omega
  have hlast_mod : (L.cyc.length - 1 + 1) % L.cyc.length = 0 := by
    rw [show L.cyc.length - 1 + 1 = L.cyc.length by omega, Nat.mod_self]
  simp only [hlast_odd, ↓reduceIte, hlast_mod] at hlast_w
  have hatt : G.weight (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega))
      (L.cyc[0]'(by omega)) = 1 := by
    rcases h12_att with h1 | h2
    · exact h1
    · exfalso
      have hint := L.cyc_isInterior hG (j := 0) (by omega)
      have huniq := (hG.existsUnique_weight_two hint).1
      have ha_att : G.graph.Adj (L.cyc[0]'(by omega))
          (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega)) := L.attach_adj.symm
      have hw_att : G.weight (L.cyc[0]'(by omega))
          (L.tail[L.tail.length - 1]'(by have := L.tail_pos; omega)) = 2 := by
        rw [G.weight_symm, h2]
      rcases h12_c0 with hc1 | hc2
      · have ha2 : G.graph.Adj (L.cyc[0]'(by omega)) (L.cyc[L.cyc.length - 1]'(by omega)) := by
          have := (L.cyc_adj (L.cyc.length - 1) (by omega)).symm
          simpa only [hlast_mod] using this
        have hw2 : G.weight (L.cyc[0]'(by omega)) (L.cyc[L.cyc.length - 1]'(by omega)) = 2 := by
          rw [G.weight_symm, hlast_w, hc1]
        have heq := huniq.unique ⟨ha_att, hw_att⟩ ⟨ha2, hw2⟩
        exact L.tail_disjoint_cyc (by have := L.tail_pos; omega) (by omega) heq
      · have heq := huniq.unique ⟨ha_att, hw_att⟩ ⟨L.cyc_adj_zero_one, hc2⟩
        exact L.tail_disjoint_cyc (by have := L.tail_pos; omega) (by omega) heq
  have hc01 : G.weight (L.cyc[0]'(by omega)) (L.cyc[1]'(by omega)) = 2 := by
    have halt := L.attach_cyc_alt
    rw [hatt] at halt
    rcases h12_c0 with h1 | h2
    · exact absurd h1.symm halt
    · exact h2
  refine ⟨hL4, hatt, hc01, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [L.cyc_weight_parity hG hj, hc01]
  · rw [L.stem_weight_parity hG hi, hatt]

/-! ### Odd-Cycle Reversal and Odd-Lasso Non-Determinism -/

/-- Reversing the cycle orientation of an odd-cycle alternating lasso yields another odd-cycle
alternating lasso with the same tail and entry point, moving to `cyc[L - 1]` instead of `cyc[1]`. -/
public def revOddCycle (hG : G.IsSolitonGraph) (hodd : L.cyc.length % 2 = 1) :
    AlternatingLasso G := by
  have hL := L.cyc_ge_three
  let cyc' : List N :=
    (List.finRange L.cyc.length).map fun j ↦
      L.cyc[(L.cyc.length - j.val) % L.cyc.length]'(Nat.mod_lt _ (by omega))
  have hlen' : cyc'.length = L.cyc.length := by simp [cyc']
  have hget' : ∀ (j : ℕ) (hj : j < L.cyc.length),
      cyc'[j]'(by rw [hlen']; exact hj) =
        L.cyc[(L.cyc.length - j) % L.cyc.length]'(Nat.mod_lt _ (by omega)) := by
    intro j hj; simp [cyc']
  have hget0 : cyc'[0]'(by rw [hlen']; omega) = L.cyc[0]'(by omega) := by
    rw [hget' 0 (by omega)]; simp
  have hget1 : cyc'[1]'(by rw [hlen']; omega) = L.cyc[L.cyc.length - 1]'(by omega) := by
    rw [hget' 1 (by omega)]
    have : (L.cyc.length - 1) % L.cyc.length = L.cyc.length - 1 := Nat.mod_eq_of_lt (by omega)
    simp only [this]
  have hnodup' : (L.tail ++ cyc').Nodup := by
    rw [List.nodup_append]
    refine ⟨L.tail_nodup, ?_, fun x hx y hy ↦ ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      have ha : a.val < L.cyc.length := by rw [← hlen']; exact a.isLt
      have hb : b.val < L.cyc.length := by rw [← hlen']; exact b.isLt
      rw [hget' a.val ha, hget' b.val hb] at hab
      have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hab
      ext
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · omega
      · rw [ha0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L.cyc.length - b.val < L.cyc.length)] at hidx
        omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self,
          Nat.mod_eq_of_lt (by omega : L.cyc.length - a.val < L.cyc.length)] at hidx
        omega
      · rw [Nat.mod_eq_of_lt (by omega : L.cyc.length - a.val < L.cyc.length),
          Nat.mod_eq_of_lt (by omega : L.cyc.length - b.val < L.cyc.length)] at hidx
        omega
    · rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      rw [hget' j (by rw [← hlen']; exact hj)]
      exact (List.nodup_append.mp L.nodup).2.2 x hx _ (List.getElem_mem _)
  have hstep_rev : ∀ j (hj : j < L.cyc.length),
      ((L.cyc.length - j) % L.cyc.length = ((L.cyc.length - 1 - j) + 1) % L.cyc.length) ∧
      ((L.cyc.length - ((j + 1) % L.cyc.length)) % L.cyc.length = L.cyc.length - 1 - j) := by
    intro j hj
    constructor
    · by_cases hj0 : j = 0
      · subst hj0; simp [show L.cyc.length - 1 + 1 = L.cyc.length by omega]
      · rw [Nat.mod_eq_of_lt (by omega : L.cyc.length - j < L.cyc.length),
          show L.cyc.length - 1 - j + 1 = L.cyc.length - j by omega,
          Nat.mod_eq_of_lt (by omega : L.cyc.length - j < L.cyc.length)]
    · by_cases hjlast : j + 1 = L.cyc.length
      · rw [hjlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : j + 1 < L.cyc.length),
          show L.cyc.length - (j + 1) = L.cyc.length - 1 - j by omega,
          Nat.mod_eq_of_lt (by omega : L.cyc.length - 1 - j < L.cyc.length)]
  have hw_odd := L.odd_weights hG hodd
  refine {
    tail := L.tail
    cyc := cyc'
    tail_pos := L.tail_pos
    cyc_ge_three := by rw [hlen']; exact L.cyc_ge_three
    nodup := hnodup'
    first_exterior := L.first_exterior
    tail_adj := L.tail_adj
    attach_adj := by rw [hget0]; exact L.attach_adj
    cyc_adj := fun j hj ↦ by
      have hj' : j < L.cyc.length := by rw [← hlen']; exact hj
      rw [hget' j hj',
        hget' ((j + 1) % cyc'.length) (by rw [hlen']; exact Nat.mod_lt _ (by omega))]
      simp only [hlen']
      have ⟨h1, h2⟩ := hstep_rev j hj'
      have ha := (L.cyc_adj (L.cyc.length - 1 - j) (by omega)).symm
      simpa only [h1, h2] using ha
    tail_alt := L.tail_alt
    tail_attach_alt := fun hp ↦ by rw [hget0]; exact L.tail_attach_alt hp
    attach_cyc_alt := by
      rw [hget0, hget1, hw_odd.1]
      have hw_last := hw_odd.2.2.1 (L.cyc.length - 1) (by omega)
      have hmod0 : (L.cyc.length - 1 + 1) % L.cyc.length = 0 := by
        rw [show L.cyc.length - 1 + 1 = L.cyc.length by omega, Nat.mod_self]
      have hev : (L.cyc.length - 1) % 2 = 0 := by omega
      simp only [hmod0, hev, ↓reduceIte] at hw_last
      rw [G.weight_symm, hw_last]; omega
    cyc_alt := fun j hj1 hj2 ↦ by
      have hj2' : j < L.cyc.length := by rw [← hlen']; exact hj2
      have hstep_w : ∀ r (hr : r < L.cyc.length),
          G.weight (cyc'[r]'(by rw [hlen']; exact hr))
            (cyc'[(r + 1) % cyc'.length]'(Nat.mod_lt _ (by rw [hlen']; omega))) =
            if r % 2 = 0 then 1 else 2 := by
        intro r hr
        rw [hget' r hr,
          hget' ((r + 1) % cyc'.length) (by rw [hlen']; exact Nat.mod_lt _ (by omega))]
        simp only [hlen']
        have ⟨h1, h2⟩ := hstep_rev r hr
        have hw := hw_odd.2.2.1 (L.cyc.length - 1 - r) (by omega)
        have hw' : G.weight (L.cyc[(L.cyc.length - r) % L.cyc.length]'(Nat.mod_lt _ (by omega)))
            (L.cyc[(L.cyc.length - (r + 1) % L.cyc.length) % L.cyc.length]'
              (Nat.mod_lt _ (by omega))) =
            if (L.cyc.length - 1 - r) % 2 = 0 then 1 else 2 := by
          rw [G.weight_symm]
          simpa only [h1, h2] using hw
        rw [hw']
        split_ifs <;> omega
      have hprev_eq : cyc'[j]'hj2 =
          cyc'[(j - 1 + 1) % cyc'.length]'(Nat.mod_lt _ (by rw [hlen']; omega)) := by
        have : (j - 1 + 1) % cyc'.length = j := by
          rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hj2]
        simp only [this]
      rw [hprev_eq, hstep_w (j - 1) (by omega)]
      rw [← hprev_eq, hstep_w j hj2']
      split_ifs <;> omega
  }

/-- Double-lap walk for an odd-cycle alternating lasso: enter along `stem`, traverse `cyc` twice,
and exit back down `stem`. -/
public def oddLassoWalk : List N :=
  (List.finRange (2 * L.tail.length + 2 * L.cyc.length + 1)).map fun t ↦
    if ht1 : t.val ≤ L.tail.length then
      L.stem[t.val]'(by rw [L.stem_length]; omega)
    else if ht2 : t.val ≤ L.tail.length + 2 * L.cyc.length then
      L.cyc[(t.val - L.tail.length) % L.cyc.length]'
        (Nat.mod_lt _ (by have := L.cyc_ge_three; omega))
    else
      L.stem[2 * L.tail.length + 2 * L.cyc.length - t.val]'(by rw [L.stem_length]; omega)

private theorem oddLassoWalk_length :
    L.oddLassoWalk.length = 2 * L.tail.length + 2 * L.cyc.length + 1 := by
  simp [oddLassoWalk]

private theorem oddLassoWalk_getElem_stem1 {t : ℕ} (ht : t ≤ L.tail.length) :
    L.oddLassoWalk[t]'(by rw [L.oddLassoWalk_length]; omega) =
      L.stem[t]'(by rw [L.stem_length]; omega) := by
  simp [oddLassoWalk, ht]

private theorem oddLassoWalk_getElem_cyc {t : ℕ} (ht1 : L.tail.length ≤ t)
    (ht2 : t ≤ L.tail.length + 2 * L.cyc.length) :
    L.oddLassoWalk[t]'(by rw [L.oddLassoWalk_length]; omega) =
      L.cyc[(t - L.tail.length) % L.cyc.length]'
        (Nat.mod_lt _ (by have := L.cyc_ge_three; omega)) := by
  by_cases hteq : t = L.tail.length
  · subst hteq
    rw [L.oddLassoWalk_getElem_stem1 le_rfl, L.stem_getElem_last]
    simp
  · simp [oddLassoWalk, show ¬ (t ≤ L.tail.length) by omega, ht2]

private theorem oddLassoWalk_getElem_stem2 {t : ℕ}
    (ht1 : L.tail.length + 2 * L.cyc.length ≤ t)
    (ht2 : t ≤ 2 * L.tail.length + 2 * L.cyc.length) :
    L.oddLassoWalk[t]'(by rw [L.oddLassoWalk_length]; omega) =
      L.stem[2 * L.tail.length + 2 * L.cyc.length - t]'(by rw [L.stem_length]; omega) := by
  by_cases hteq : t = L.tail.length + 2 * L.cyc.length
  · subst hteq
    rw [L.oddLassoWalk_getElem_cyc (by omega) le_rfl]
    have hmod : (L.tail.length + 2 * L.cyc.length - L.tail.length) % L.cyc.length = 0 := by
      have : L.tail.length + 2 * L.cyc.length - L.tail.length = 2 * L.cyc.length := by omega
      rw [this, Nat.mul_mod_left]
    have hidx : 2 * L.tail.length + 2 * L.cyc.length - (L.tail.length + 2 * L.cyc.length) =
        L.tail.length := by omega
    simp only [hmod, hidx, L.stem_getElem_last]
  · simp [oddLassoWalk, show ¬ (t ≤ L.tail.length) by omega,
      show ¬ (t ≤ L.tail.length + 2 * L.cyc.length) by omega]

/-- Every odd-cycle alternating lasso yields a valid total legal single-soliton trail for
`(u₀, u₀)⊥`. -/
public theorem oddLassoTrail_isTotalLegal (hG : G.IsSolitonGraph) (hodd : L.cyc.length % 2 = 1) :
    IsTotalLegalConfigTrail G
      (Burst.single (L.tail[0]'(by have := L.tail_pos; omega),
        L.tail[0]'(by have := L.tail_pos; omega)))
      (buildSingleTrail G hG.isBinaryWeighted L.oddLassoWalk) := by
  have hp := L.tail_pos
  have hL := L.cyc_ge_three
  have hw := L.odd_weights hG hodd
  have hlen := L.oddLassoWalk_length
  set vs := L.oddLassoWalk
  have hvs_len : vs.length = 2 * L.tail.length + 2 * L.cyc.length + 1 := hlen
  have hstep_adj : ∀ t (ht : t + 1 < vs.length),
      G.graph.Adj (vs[t]'(Nat.lt_of_succ_lt ht)) (vs[t + 1]'ht) := by
    intro t ht
    by_cases h1 : t < L.tail.length
    · rw [L.oddLassoWalk_getElem_stem1 (by omega), L.oddLassoWalk_getElem_stem1 (by omega)]
      exact L.stem_adj h1
    · by_cases h2 : t < L.tail.length + 2 * L.cyc.length
      · rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega),
          L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
        have hmod : (t + 1 - L.tail.length) % L.cyc.length =
            ((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length := by
          rw [show t + 1 - L.tail.length = (t - L.tail.length) + 1 by omega]
          exact ((Nat.mod_modEq _ _).add_right 1).symm
        simpa only [hmod] using
          L.cyc_adj ((t - L.tail.length) % L.cyc.length) (Nat.mod_lt _ (by omega))
      · rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega),
          L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
        set i := 2 * L.tail.length + 2 * L.cyc.length - (t + 1)
        have hi : i < L.tail.length := by omega
        have heq : 2 * L.tail.length + 2 * L.cyc.length - t = i + 1 := by omega
        simpa only [heq] using (L.stem_adj hi).symm
  have hedge_eq_iff : ∀ t₁ t₂ (ht₁ : t₁ + 1 < vs.length) (ht₂ : t₂ + 1 < vs.length),
      t₁ < t₂ →
      (edgeEq (vs[t₁]'(Nat.lt_of_succ_lt ht₁)) (vs[t₁ + 1]'ht₁)
        (vs[t₂]'(Nat.lt_of_succ_lt ht₂)) (vs[t₂ + 1]'ht₂) ↔
        (t₁ < L.tail.length ∧ t₂ = 2 * L.tail.length + 2 * L.cyc.length - 1 - t₁) ∨
        (L.tail.length ≤ t₁ ∧ t₁ < L.tail.length + L.cyc.length ∧ t₂ = t₁ + L.cyc.length)) := by
    intro t₁ t₂ ht₁ ht₂ hlt
    have hclassify : ∀ t (ht : t + 1 < vs.length),
        (∃ (i : ℕ) (hi : i < L.tail.length),
          (t = i ∨ t = 2 * L.tail.length + 2 * L.cyc.length - 1 - i) ∧
          edgeEq (vs[t]'(Nat.lt_of_succ_lt ht)) (vs[t + 1]'ht)
            (L.stem[i]'(by rw [L.stem_length]; omega))
            (L.stem[i + 1]'(by rw [L.stem_length]; omega))) ∨
        (∃ (r : ℕ) (hr : r < L.cyc.length),
          (t = L.tail.length + r ∨ t = L.tail.length + L.cyc.length + r) ∧
          edgeEq (vs[t]'(Nat.lt_of_succ_lt ht)) (vs[t + 1]'ht)
            (L.cyc[r]'hr) (L.cyc[(r + 1) % L.cyc.length]'(Nat.mod_lt _ (by omega)))) := by
      intro t ht
      by_cases h1 : t < L.tail.length
      · left; refine ⟨t, h1, Or.inl rfl, Or.inl ⟨L.oddLassoWalk_getElem_stem1 (by omega),
          L.oddLassoWalk_getElem_stem1 (by omega)⟩⟩
      · by_cases h2 : t < L.tail.length + 2 * L.cyc.length
        · right
          refine ⟨(t - L.tail.length) % L.cyc.length, Nat.mod_lt _ (by omega), ?_, ?_⟩
          · by_cases hlap : t < L.tail.length + L.cyc.length
            · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · right
              have hrem : (t - L.tail.length) % L.cyc.length =
                  t - L.tail.length - L.cyc.length := by
                have hsub : t - L.tail.length =
                    (t - L.tail.length - L.cyc.length) + L.cyc.length := by omega
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          · refine Or.inl ⟨L.oddLassoWalk_getElem_cyc (by omega) (by omega), ?_⟩
            rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
            have hmod : (t + 1 - L.tail.length) % L.cyc.length =
                ((t - L.tail.length) % L.cyc.length + 1) % L.cyc.length := by
              rw [show t + 1 - L.tail.length = (t - L.tail.length) + 1 by omega]
              exact ((Nat.mod_modEq _ _).add_right 1).symm
            simp only [hmod]
        · left
          set i := 2 * L.tail.length + 2 * L.cyc.length - 1 - t
          refine ⟨i, by omega, Or.inr (by omega), Or.inr ⟨?_, ?_⟩⟩
          · rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
            congr 1; omega
          · rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
            congr 1; omega
    constructor
    · intro heq
      rcases hclassify t₁ ht₁ with ⟨i₁, hi₁, ht1_eq, he1⟩ | ⟨r₁, hr₁, ht1_eq, he1⟩ <;>
      rcases hclassify t₂ ht₂ with ⟨i₂, hi₂, ht2_eq, he2⟩ | ⟨r₂, hr₂, ht2_eq, he2⟩
      · have hst := edgeEq_trans (edgeEq_comm.mp he1) (edgeEq_trans heq he2)
        have := L.stem_edge_inj hi₁ hi₂ hst
        subst this
        rcases ht1_eq with rfl | rfl <;> rcases ht2_eq with rfl | rfl <;> omega
      · exact absurd (edgeEq_trans (edgeEq_comm.mp he1) (edgeEq_trans heq he2))
          (L.stem_edge_ne_cyc_edge hi₁ hr₂)
      · exact absurd (edgeEq_trans (edgeEq_comm.mp he2) (edgeEq_trans (edgeEq_comm.mp heq) he1))
          (L.stem_edge_ne_cyc_edge hi₂ hr₁)
      · have hcy := edgeEq_trans (edgeEq_comm.mp he1) (edgeEq_trans heq he2)
        have := L.cyc_edge_inj hr₁ hr₂ hcy
        subst this
        rcases ht1_eq with rfl | rfl <;> rcases ht2_eq with rfl | rfl <;> omega
    · rintro (⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩)
      · rw [L.oddLassoWalk_getElem_stem1 (by omega), L.oddLassoWalk_getElem_stem1 (by omega),
          L.oddLassoWalk_getElem_stem2 (by omega) (by omega),
          L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
        right; constructor <;> (congr 1; omega)
      · rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega),
          L.oddLassoWalk_getElem_cyc (by omega) (by omega),
          L.oddLassoWalk_getElem_cyc (by omega) (by omega),
          L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
        left
        have hm1 : (t₁ + L.cyc.length - L.tail.length) % L.cyc.length =
            (t₁ - L.tail.length) % L.cyc.length := by
          rw [show t₁ + L.cyc.length - L.tail.length = (t₁ - L.tail.length) + L.cyc.length by omega,
            Nat.add_mod_right]
        have hm2 : (t₁ + L.cyc.length + 1 - L.tail.length) % L.cyc.length =
            (t₁ + 1 - L.tail.length) % L.cyc.length := by
          rw [show t₁ + L.cyc.length + 1 - L.tail.length =
            (t₁ + 1 - L.tail.length) + L.cyc.length by omega, Nat.add_mod_right]
        exact ⟨by simp only [hm1], by simp only [hm2]⟩
  have hdyn_wt : ∀ t (ht : t + 1 < vs.length),
      (walkGraphAt G hG.isBinaryWeighted vs t).1.weight (vs[t]'(Nat.lt_of_succ_lt ht))
        (vs[t + 1]'ht) = if (t + L.tail.length) % 2 = 0 then 1 else 2 := by
    intro t ht
    by_cases h1 : t < L.tail.length
    · rw [walkGraphAt_weight_of_not_used G hG.isBinaryWeighted vs t (fun j hj hjt h ↦ by
        have := (hedge_eq_iff j t hj ht hjt).mp (edgeEq_comm.mp h); omega)]
      rw [L.oddLassoWalk_getElem_stem1 (by omega), L.oddLassoWalk_getElem_stem1 (by omega),
        hw.2.2.2 t h1]
      split_ifs <;> omega
    · by_cases h2 : t < L.tail.length + L.cyc.length
      · rw [walkGraphAt_weight_of_not_used G hG.isBinaryWeighted vs t (fun j hj hjt h ↦ by
          have := (hedge_eq_iff j t hj ht hjt).mp (edgeEq_comm.mp h); omega)]
        rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega),
          L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
        have hm1 : (t - L.tail.length) % L.cyc.length = t - L.tail.length :=
          Nat.mod_eq_of_lt (by omega)
        have hm2 : (t + 1 - L.tail.length) % L.cyc.length =
            (t - L.tail.length + 1) % L.cyc.length := by
          congr 1; omega
        simp only [hm1, hm2]
        rw [hw.2.2.1 (t - L.tail.length) (by omega)]
        split_ifs <;> omega
      · by_cases h3 : t < L.tail.length + 2 * L.cyc.length
        · set r := t - L.cyc.length
          have hmatch : edgeEq (vs[t]'(Nat.lt_of_succ_lt ht)) (vs[t + 1]'ht)
              (vs[r]'(by omega)) (vs[r + 1]'(by omega)) :=
            edgeEq_comm.mp ((hedge_eq_iff r t (by omega) ht (by omega)).mpr
              (Or.inr ⟨by omega, by omega, by omega⟩))
          rw [walkGraphAt_weight_of_used_once G hG.isBinaryWeighted vs t r (by omega) (by omega)
            (hstep_adj t ht) hmatch (fun j hj hjt hjr h ↦ by
              have := (hedge_eq_iff j t hj ht hjt).mp (edgeEq_comm.mp h); omega)]
          rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega),
            L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
          have hm1 : (t - L.tail.length) % L.cyc.length = t - L.tail.length - L.cyc.length := by
            have hsub : t - L.tail.length =
                (t - L.tail.length - L.cyc.length) + L.cyc.length := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (t + 1 - L.tail.length) % L.cyc.length =
              ((t - L.tail.length - L.cyc.length) + 1) % L.cyc.length := by
            have hsub : t + 1 - L.tail.length =
                ((t - L.tail.length - L.cyc.length) + 1) + L.cyc.length := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right]
          simp only [hm1, hm2]
          rw [hw.2.2.1 (t - L.tail.length - L.cyc.length) (by omega)]
          split_ifs <;> omega
        · set r := 2 * L.tail.length + 2 * L.cyc.length - 1 - t
          have hmatch : edgeEq (vs[t]'(Nat.lt_of_succ_lt ht)) (vs[t + 1]'ht)
              (vs[r]'(by omega)) (vs[r + 1]'(by omega)) :=
            edgeEq_comm.mp ((hedge_eq_iff r t (by omega) ht (by omega)).mpr
              (Or.inl ⟨by omega, by omega⟩))
          rw [walkGraphAt_weight_of_used_once G hG.isBinaryWeighted vs t r (by omega) (by omega)
            (hstep_adj t ht) hmatch (fun j hj hjt hjr h ↦ by
              have := (hedge_eq_iff j t hj ht hjt).mp (edgeEq_comm.mp h); omega)]
          rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega),
            L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
          have heq : 2 * L.tail.length + 2 * L.cyc.length - t = r + 1 := by omega
          have heq2 : 2 * L.tail.length + 2 * L.cyc.length - (t + 1) = r := by omega
          simp only [heq, heq2]
          rw [G.weight_symm, hw.2.2.2 r (by omega)]
          split_ifs <;> omega
  have hfirst : vs[0]'(by omega) = L.tail[0]'(by omega) := by
    rw [L.oddLassoWalk_getElem_stem1 (by omega), L.stem_getElem_lt (by omega)]
  have hlast : vs[vs.length - 1]'(by omega) = L.tail[0]'(by omega) := by
    rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega)]
    have h0 : 2 * L.tail.length + 2 * L.cyc.length - (vs.length - 1) = 0 := by omega
    simp only [h0]
    exact L.stem_getElem_lt (by omega)
  exact singleTrail_of_dynamicWalk hG.isBinaryWeighted vs (by omega) hfirst hlast
    (fun j hj hj0 hj1 ↦ by
      by_cases h1 : j < L.tail.length
      · rw [L.oddLassoWalk_getElem_stem1 (by omega), L.stem_getElem_lt h1]
        exact L.tail_mid_isInterior hG hj0 h1
      · by_cases h2 : j ≤ L.tail.length + 2 * L.cyc.length
        · rw [L.oddLassoWalk_getElem_cyc (by omega) h2]
          exact L.cyc_isInterior hG (Nat.mod_lt _ (by omega))
        · rw [L.oddLassoWalk_getElem_stem2 (by omega) (by omega), L.stem_getElem_lt (by omega)]
          exact L.tail_mid_isInterior hG (by omega) (by omega))
    hstep_adj
    (fun j hj ↦ by
      by_cases h1 : j + 2 ≤ L.tail.length
      · rw [L.oddLassoWalk_getElem_stem1 (t := j + 2) h1,
          L.oddLassoWalk_getElem_stem1 (t := j) (by omega)]
        intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
          (by rw [L.stem_length]; omega) h; omega
      · by_cases h2 : j + 1 = L.tail.length
        · rw [L.oddLassoWalk_getElem_cyc (t := j + 2) (by omega) (by omega),
            L.oddLassoWalk_getElem_stem1 (t := j) (by omega), L.stem_getElem_lt (by omega)]
          exact fun h ↦ L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega)) h.symm
        · by_cases h3 : j + 2 ≤ L.tail.length + 2 * L.cyc.length
          · rw [L.oddLassoWalk_getElem_cyc (t := j + 2) (by omega) h3,
              L.oddLassoWalk_getElem_cyc (t := j) (by omega) (by omega)]
            intro h
            have hidx := L.cyc_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
            have hmod : (j + 2 - L.tail.length) % L.cyc.length =
                ((j - L.tail.length) % L.cyc.length + 2) % L.cyc.length := by
              rw [show j + 2 - L.tail.length = (j - L.tail.length) + 2 by omega]
              exact ((Nat.mod_modEq _ _).add_right 2).symm
            rw [hmod] at hidx
            set x := (j - L.tail.length) % L.cyc.length
            have hx : x < L.cyc.length := Nat.mod_lt _ (by omega)
            by_cases hlt2 : x + 2 < L.cyc.length
            · rw [Nat.mod_eq_of_lt hlt2] at hidx; omega
            · have : (x + 2) % L.cyc.length = x + 2 - L.cyc.length := by
                have hadd : x + 2 = (x + 2 - L.cyc.length) + L.cyc.length := by omega
                conv_lhs => rw [hadd]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          · by_cases h4 : j + 1 = L.tail.length + 2 * L.cyc.length
            · rw [L.oddLassoWalk_getElem_stem2 (t := j + 2) (by omega) (by omega),
                L.stem_getElem_lt (by omega),
                L.oddLassoWalk_getElem_cyc (t := j) (by omega) (by omega)]
              exact fun h ↦ L.tail_disjoint_cyc (by omega) (Nat.mod_lt _ (by omega)) h
            · rw [L.oddLassoWalk_getElem_stem2 (t := j + 2) (by omega) (by omega),
                L.oddLassoWalk_getElem_stem2 (t := j) (by omega) (by omega)]
              intro h; have := L.stem_inj (by rw [L.stem_length]; omega)
                (by rw [L.stem_length]; omega) h; omega)
    (fun j hj ↦ by
      rw [hdyn_wt j (by omega), hdyn_wt (j + 1) hj]
      split_ifs <;> omega)

/-- An odd-cycle alternating lasso implies `¬ G.IsStronglyDeterministic`. -/
public theorem not_stronglyDeterministic_of_oddLasso (hG : G.IsSolitonGraph)
    (hodd : L.cyc.length % 2 = 1) : ¬ G.IsStronglyDeterministic := by
  intro hdet
  rw [WeightedGraph.isStronglyDeterministic_iff] at hdet
  let u₀ := L.tail[0]'(by have := L.tail_pos; omega)
  let b := Burst.single (u₀, u₀)
  have hb_for : IsBurstFor G b := by
    rw [isBurstFor_iff]; intro i; rw [Burst.single_symbol]
    exact ⟨L.first_exterior, L.first_exterior⟩
  let L' := L.revOddCycle hG hodd
  have hodd' : L'.cyc.length % 2 = 1 := by
    change ((List.finRange L.cyc.length).map _).length % 2 = 1
    simpa using hodd
  have htr1 := L.oddLassoTrail_isTotalLegal hG hodd
  have htr2 := L'.oddLassoTrail_isTotalLegal hG hodd'
  have hB_for : IsBurstSetFor G {b} :=
    (isBurstSetFor_iff G {b}).mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff] at h; subst h; exact hb_for
  have hauto := (automatonIsStronglyDeterministic_iff G {b}).mp (hdet {b} hB_for)
  have heq : buildSingleTrail G hG.isBinaryWeighted L.oddLassoWalk =
      buildSingleTrail G hG.isBinaryWeighted L'.oddLassoWalk :=
    hauto G (self_mem_states _ _) b (Set.mem_singleton b) _ _ htr1 htr2
  have hp := L.tail_pos
  have hL := L.cyc_ge_three
  have hidx1 :
      L.tail.length + 1 < (buildSingleTrail G hG.isBinaryWeighted L.oddLassoWalk).length := by
    rw [buildSingleTrail_length, L.oddLassoWalk_length]; omega
  have hidx2 :
      L.tail.length + 1 < (buildSingleTrail G hG.isBinaryWeighted L'.oddLassoWalk).length := by
    rw [← heq]; exact hidx1
  have hcfg : (buildSingleTrail G hG.isBinaryWeighted L.oddLassoWalk)[L.tail.length + 1]'hidx1 =
      (buildSingleTrail G hG.isBinaryWeighted L'.oddLassoWalk)[L.tail.length + 1]'hidx2 := by
    simp only [heq]
  have hp1 :
      ((buildSingleTrail G hG.isBinaryWeighted L.oddLassoWalk)[L.tail.length + 1]'hidx1).pos 0 =
      .node (L.cyc[1]'(by omega)) := by
    rw [buildSingleTrail_getElem_lt _ _ _ (by rw [L.oddLassoWalk_length]; omega)]
    dsimp only
    rw [L.oddLassoWalk_getElem_cyc (by omega) (by omega)]
    have : (L.tail.length + 1 - L.tail.length) % L.cyc.length = 1 := by
      rw [show L.tail.length + 1 - L.tail.length = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    simp only [this]
  have hp2 :
      ((buildSingleTrail G hG.isBinaryWeighted L'.oddLassoWalk)[L.tail.length + 1]'hidx2).pos 0 =
      .node (L.cyc[L.cyc.length - 1]'(by omega)) := by
    have hL'len : L'.cyc.length = L.cyc.length := by
      change ((List.finRange L.cyc.length).map _).length = L.cyc.length; simp
    have hL'tail : L'.tail = L.tail := rfl
    rw [buildSingleTrail_getElem_lt _ _ _ (by rw [L'.oddLassoWalk_length, hL'tail, hL'len]; omega)]
    dsimp only
    rw [L'.oddLassoWalk_getElem_cyc (by rw [hL'tail]; omega) (by rw [hL'tail, hL'len]; omega)]
    have hmod1 : (L.tail.length + 1 - L'.tail.length) % L'.cyc.length = 1 := by
      rw [hL'tail, hL'len, show L.tail.length + 1 - L.tail.length = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hmod1]
    congr 1
    change ((List.finRange L.cyc.length).map _)[1]'(by simp; omega) = _
    simp only [List.getElem_map, List.getElem_finRange]
    have hsub : (L.cyc.length - 1) % L.cyc.length = L.cyc.length - 1 := Nat.mod_eq_of_lt (by omega)
    simp only [Fin.val_cast, hsub]
  have hnode := congrArg (fun c ↦ c.pos 0) hcfg
  rw [hp1, hp2] at hnode
  have hidx_eq := L.cyc_inj (by omega) (by omega) (SolitonPos.node.inj hnode)
  omega

end AlternatingLasso

end Papers.arxiv_2409_06969

end
