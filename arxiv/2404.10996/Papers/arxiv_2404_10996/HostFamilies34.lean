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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees
public import Papers.arxiv_2404_10996.AuxTrees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Host Graph Families $H^{(3)}_s$ and $H^{(4)}_s$ and Exclusions of $S_7(1,0,1)$ and $S_8^{(2)}$

This module formalizes the host graph families $H^{(3)}_s$ (`hostH3`) and $H^{(4)}_s$ (`hostH4`),
their structural properties, automorphisms, and induced-tree exclusion theorems for Egawa and
Furuya (`arXiv:2404.10996`) on `SimpleGraph` carriers under standard Lean axioms:
- Gadget $A'$ (`hostAPrime`), host family $H^{(3)}_s$ (`hostH3`), connectedness, $\{C_3, C_4\}$-
  freeness, minimum degree $\ge 3$, symmetries, and $S_7(1,0,1)$-freeness (`lem_nec_H3_1`).
- Gadget $B$ (`hostB`), host family $H^{(4)}_s$ (`hostH4`), connectedness, $\{C_3, C_4\}$-freeness,
  minimum degree $\ge 3$, $P_6$-freeness of $B_i \cup \{z\}$, and $S_8^{(2)}$-freeness
  (`lem_nec_H4_1`).

## Source correspondence
- Section 2:
  constructions of $A'$, $H^{(3)}_s$, and $H^{(4)}_s$, Lemma 2.4, and Lemma 2.5.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

private lemma three_le_ncard_neighborSet_of_three_adj {V : Type*} {G : SimpleGraph V}
    {v a b c : V} [Finite (G.neighborSet v)] (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ (G.neighborSet v).ncard := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    rintro x (rfl | rfl | rfl); exacts [ha, hb, hc]
  have hcard : ({a, b, c} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private def memTriple {α : Type*} (x : α) (t : α × α × α) : Prop :=
  x = t.1 ∨ x = t.2.1 ∨ x = t.2.2
private instance {α : Type*} [DecidableEq α] (x : α) (t : α × α × α) :
    Decidable (memTriple x t) :=
  inferInstanceAs <| Decidable (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2)
private lemma no_c3_of_triple {α : Type*} {R : α → α → Prop} {t : α × α × α} {v w : α}
    (hw : memTriple w t) (hvw : R v w) (hno : ¬ R v t.1 ∧ ¬ R v t.2.1 ∧ ¬ R v t.2.2) : False := by
  rcases hw with rfl | rfl | rfl; exacts [hno.1 hvw, hno.2.1 hvw, hno.2.2 hvw]
private lemma no_c4_of_triple {α : Type*} {R : α → α → Prop} {t : α × α × α} {v x y : α}
    (hxy : x ≠ y) (hx : memTriple x t) (hy : memTriple y t) (hvx : R v x) (hvy : R v y)
    (hno : ¬ (R v t.1 ∧ R v t.2.1) ∧ ¬ (R v t.1 ∧ R v t.2.2) ∧ ¬ (R v t.2.1 ∧ R v t.2.2)) :
    False := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  exacts [hxy rfl, hno.1 ⟨hvx, hvy⟩, hno.2.1 ⟨hvx, hvy⟩, hno.1 ⟨hvy, hvx⟩, hxy rfl,
    hno.2.2 ⟨hvx, hvy⟩, hno.2.1 ⟨hvy, hvx⟩, hno.2.2 ⟨hvy, hvx⟩, hxy rfl]

/-! ### 1. The Gadget $A'$, the Host Graph Family $H^{(3)}_s$, and Structural Properties -/

section HostH3

/-- Vertex carrier `Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 4)` of the $14$-vertex gadget $A'$:
two terminal vertices `u_j` (`.inl j`), four layer-one vertices `v_{j,h}` (`.inr (.inl (j, h))`),
and eight inner vertices `w_{j,k}` (`.inr (.inr (j, k))`). -/
abbrev HostAPrimeVert : Type := Fin 2 ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 4)

/-- Involution on `Fin 4` encoding cross-layer adjacencies between `w_{0,k}` and `w_{1,k'}` in
`hostAPrime`: `0 ↔ 0`, `1 ↔ 2`, `2 ↔ 1`, `3 ↔ 3`. -/
@[expose] def hostAPrimeCross : Fin 4 → Fin 4 | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3

/-- Unapplied specification of `hostAPrimeCross`. -/
theorem hostAPrimeCross_def :
    hostAPrimeCross = fun k ↦ match k with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 := rfl
/-- Evaluation of `hostAPrimeCross` on `0`. -/
@[simp, grind =] theorem hostAPrimeCross_zero : hostAPrimeCross 0 = 0 := rfl
/-- Evaluation of `hostAPrimeCross` on `1`. -/
@[simp, grind =] theorem hostAPrimeCross_one : hostAPrimeCross 1 = 2 := rfl
/-- Evaluation of `hostAPrimeCross` on `2`. -/
@[simp, grind =] theorem hostAPrimeCross_two : hostAPrimeCross 2 = 1 := rfl
/-- Evaluation of `hostAPrimeCross` on `3`. -/
@[simp, grind =] theorem hostAPrimeCross_three : hostAPrimeCross 3 = 3 := rfl

/-- The $14$-vertex gadget graph $A'$ with $20$ undirected edges:
- `u_j` (`.inl j`) adjacent to `v_{j,h}` (`.inr (.inl (j, h))`) for `j, h : Fin 2`;
- `v_{j,h}` adjacent to `w_{j,k}` (`.inr (.inr (j, k))`) iff `k.1 / 2 = h.1`;
- vertical spline edges `w_{j,k} — w_{j,k'}` iff `(k.1 + 2) % 4 = k'.1`;
- cross edges `w_{j,k} — w_{j',k'}` for `j ≠ j'` iff `k' = hostAPrimeCross k`. -/
@[expose] def hostAPrime : SimpleGraph HostAPrimeVert where
  Adj
    | .inl j, .inr (.inl (j', _)) => j = j'
    | .inr (.inl (j, _)), .inl j' => j = j'
    | .inr (.inl (j, h)), .inr (.inr (j', k)) => j = j' ∧ k.1 / 2 = h.1
    | .inr (.inr (j, k)), .inr (.inl (j', h)) => j = j' ∧ k.1 / 2 = h.1
    | .inr (.inr (j, k)), .inr (.inr (j', k')) =>
      (j = j' ∧ (k.1 + 2) % 4 = k'.1) ∨ (j ≠ j' ∧ k' = hostAPrimeCross k)
    | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
    | .inr (.inl _), .inr (.inl _) => False
  symm.symm
    | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => Eq.symm
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => fun ⟨hj, hk⟩ ↦ ⟨hj.symm, hk⟩
    | .inr (.inr (j, k)), .inr (.inr (j', k')) => by dsimp; revert j j' k k'; decide
    | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
    | .inr (.inl _), .inr (.inl _) => id
  loopless.irrefl
    | .inl _ | .inr (.inl _) => id
    | .inr (.inr (j, k)) => by dsimp; revert j k; decide

/-- Unapplied adjacency specification of `hostAPrime`. -/
theorem hostAPrime_def :
    hostAPrime.Adj = fun x y ↦ match x, y with
      | .inl j, .inr (.inl (j', _)) => j = j'
      | .inr (.inl (j, _)), .inl j' => j = j'
      | .inr (.inl (j, h)), .inr (.inr (j', k)) => j = j' ∧ k.1 / 2 = h.1
      | .inr (.inr (j, k)), .inr (.inl (j', h)) => j = j' ∧ k.1 / 2 = h.1
      | .inr (.inr (j, k)), .inr (.inr (j', k')) =>
        (j = j' ∧ (k.1 + 2) % 4 = k'.1) ∨ (j ≠ j' ∧ k' = hostAPrimeCross k)
      | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
      | .inr (.inl _), .inr (.inl _) => False := rfl

/-- Non-adjacency between `u`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_u_u {j j' : Fin 2} :
    hostAPrime.Adj (.inl j) (.inl j') ↔ False := Iff.rfl
/-- Adjacency between `u`-vertices and `v`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_u_v {j j' h : Fin 2} :
    hostAPrime.Adj (.inl j) (.inr (.inl (j', h))) ↔ j = j' := Iff.rfl
/-- Adjacency between `v`-vertices and `u`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_v_u {j j' h : Fin 2} :
    hostAPrime.Adj (.inr (.inl (j, h))) (.inl j') ↔ j = j' := Iff.rfl
/-- Non-adjacency between `u`-vertices and `w`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_u_w {j j' : Fin 2} {k : Fin 4} :
    hostAPrime.Adj (.inl j) (.inr (.inr (j', k))) ↔ False := Iff.rfl
/-- Non-adjacency between `w`-vertices and `u`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_w_u {j j' : Fin 2} {k : Fin 4} :
    hostAPrime.Adj (.inr (.inr (j, k))) (.inl j') ↔ False := Iff.rfl
/-- Non-adjacency among `v`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_v_v {p q : Fin 2 × Fin 2} :
    hostAPrime.Adj (.inr (.inl p)) (.inr (.inl q)) ↔ False := Iff.rfl
/-- Adjacency between `v`-vertices and `w`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_v_w {j j' h : Fin 2} {k : Fin 4} :
    hostAPrime.Adj (.inr (.inl (j, h))) (.inr (.inr (j', k))) ↔ j = j' ∧ k.1 / 2 = h.1 := Iff.rfl
/-- Adjacency between `w`-vertices and `v`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_w_v {j j' h : Fin 2} {k : Fin 4} :
    hostAPrime.Adj (.inr (.inr (j, k))) (.inr (.inl (j', h))) ↔ j = j' ∧ k.1 / 2 = h.1 := Iff.rfl
/-- Adjacency among `w`-vertices in `hostAPrime`. -/
@[simp, grind =] theorem hostAPrime_adj_w_w {j j' : Fin 2} {k k' : Fin 4} :
    hostAPrime.Adj (.inr (.inr (j, k))) (.inr (.inr (j', k'))) ↔
      (j = j' ∧ (k.1 + 2) % 4 = k'.1) ∨ (j ≠ j' ∧ k' = hostAPrimeCross k) := Iff.rfl

/-- Adjacency in `hostAPrime` is decidable. -/
instance instDecidableRelHostAPrimeAdj : DecidableRel hostAPrime.Adj
  | .inl j, .inr (.inl (j', _)) => inferInstanceAs <| Decidable (j = j')
  | .inr (.inl (j, _)), .inl j' => inferInstanceAs <| Decidable (j = j')
  | .inr (.inl (j, h)), .inr (.inr (j', k)) => inferInstanceAs <| Decidable (j = j' ∧ k.1 / 2 = h.1)
  | .inr (.inr (j, k)), .inr (.inl (j', h)) => inferInstanceAs <| Decidable (j = j' ∧ k.1 / 2 = h.1)
  | .inr (.inr (j, k)), .inr (.inr (j', k')) =>
    inferInstanceAs <|
      Decidable ((j = j' ∧ (k.1 + 2) % 4 = k'.1) ∨ (j ≠ j' ∧ k' = hostAPrimeCross k))
  | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
  | .inr (.inl _), .inr (.inl _) => isFalse id

private def fin14ToAP : Fin 14 → HostAPrimeVert
  | 0 => .inl 0 | 1 => .inl 1
  | 2 => .inr (.inl (0, 0)) | 3 => .inr (.inl (0, 1))
  | 4 => .inr (.inl (1, 0)) | 5 => .inr (.inl (1, 1))
  | 6 => .inr (.inr (0, 0)) | 7 => .inr (.inr (0, 1))
  | 8 => .inr (.inr (0, 2)) | 9 => .inr (.inr (0, 3))
  | 10 => .inr (.inr (1, 0)) | 11 => .inr (.inr (1, 1))
  | 12 => .inr (.inr (1, 2)) | 13 => .inr (.inr (1, 3))

private lemma fin14ToAP_surj : Function.Surjective fin14ToAP := by
  rintro (j | ⟨j, h⟩ | ⟨j, k⟩)
  · fin_cases j; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · fin_cases j <;> fin_cases h; exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · fin_cases j <;> fin_cases k
    exacts [⟨6, rfl⟩, ⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩, ⟨10, rfl⟩, ⟨11, rfl⟩, ⟨12, rfl⟩, ⟨13, rfl⟩]

/-- The vertex set `HostAPrimeVert` has cardinality `14`. -/
theorem card_hostAPrimeVert : Fintype.card HostAPrimeVert = 14 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Vertex carrier `Fin s × HostAPrimeVert` of $H^{(3)}_s$: `s` copies of the $14$-vertex gadget
$A'$. -/
abbrev HostH3Vert (s : ℕ) : Type := Fin s × HostAPrimeVert

/-- The host graph $H^{(3)}_s$ on `Fin s × HostAPrimeVert`, obtained from `s` disjoint copies of
`hostAPrime` by adding cyclic inter-gadget edges between `(i, .inl 1)` ($u^{(i)}_2$) and
`((i + 1) mod s, .inl 0)` ($u^{(i+1)}_1$). -/
@[expose] def hostH3 (s : ℕ) : SimpleGraph (HostH3Vert s) where
  Adj p q :=
    (p.1 = q.1 ∧ hostAPrime.Adj p.2 q.2) ∨
      ((p.1.1 + 1) % s = q.1.1 ∧ p.2 = .inl 1 ∧ q.2 = .inl 0) ∨
      ((q.1.1 + 1) % s = p.1.1 ∧ p.2 = .inl 0 ∧ q.2 = .inl 1)
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    exacts [Or.inl ⟨h1.symm, h2.symm⟩, Or.inr (Or.inr ⟨h1, h3, h2⟩), Or.inr (Or.inl ⟨h1, h3, h2⟩)]
  loopless.irrefl p h := by
    rcases h with ⟨_, h2⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩
    exacts [hostAPrime.loopless.irrefl p.2 h2, absurd (Sum.inl.inj (h2.symm.trans h3)) (by decide),
      absurd (Sum.inl.inj (h2.symm.trans h3)) (by decide)]

/-- Unapplied adjacency specification of `hostH3 s`. -/
theorem hostH3_def (s : ℕ) :
    (hostH3 s).Adj = fun p q ↦
      (p.1 = q.1 ∧ hostAPrime.Adj p.2 q.2) ∨
        ((p.1.1 + 1) % s = q.1.1 ∧ p.2 = .inl 1 ∧ q.2 = .inl 0) ∨
        ((q.1.1 + 1) % s = p.1.1 ∧ p.2 = .inl 0 ∧ q.2 = .inl 1) := rfl

/-- Pointwise adjacency characterization in `hostH3 s`. -/
@[simp, grind =] theorem hostH3_adj {s : ℕ} {p q : HostH3Vert s} :
    (hostH3 s).Adj p q ↔
      (p.1 = q.1 ∧ hostAPrime.Adj p.2 q.2) ∨
        ((p.1.1 + 1) % s = q.1.1 ∧ p.2 = .inl 1 ∧ q.2 = .inl 0) ∨
        ((q.1.1 + 1) % s = p.1.1 ∧ p.2 = .inl 0 ∧ q.2 = .inl 1) := Iff.rfl

private lemma hostH3_adj_in {s : ℕ} (i : Fin s) {a b : HostAPrimeVert}
    (h : hostAPrime.Adj a b) : (hostH3 s).Adj (i, a) (i, b) := Or.inl ⟨rfl, h⟩

/-- Adjacency in `hostH3 s` is decidable. -/
instance instDecidableRelHostH3Adj (s : ℕ) : DecidableRel (hostH3 s).Adj :=
  fun p q ↦ inferInstanceAs <| Decidable
    ((p.1 = q.1 ∧ hostAPrime.Adj p.2 q.2) ∨
      ((p.1.1 + 1) % s = q.1.1 ∧ p.2 = .inl 1 ∧ q.2 = .inl 0) ∨
      ((q.1.1 + 1) % s = p.1.1 ∧ p.2 = .inl 0 ∧ q.2 = .inl 1))

/-- The vertex set `HostH3Vert s` has cardinality `14 * s`. -/
theorem card_hostH3Vert (s : ℕ) : Fintype.card (HostH3Vert s) = 14 * s := by
  rw [Fintype.card_prod, Fintype.card_fin, card_hostAPrimeVert, Nat.mul_comm]

private def fin2Flip : Fin 2 → Fin 2 | 0 => 1 | 1 => 0
private def hostH3Next {s : ℕ} (hs : 1 ≤ s) (i : Fin s) : Fin s := ⟨(i.1 + 1) % s, Nat.mod_lt _ hs⟩
private def hostH3Prev {s : ℕ} (hs : 1 ≤ s) (i : Fin s) : Fin s :=
  ⟨(i.1 + s - 1) % s, Nat.mod_lt _ hs⟩

private lemma mod_succ_eq_iff_prev {s : ℕ} (hs : 1 ≤ s) (i i' : Fin s) :
    (i'.1 + 1) % s = i.1 ↔ i' = hostH3Prev hs i := by
  rcases i with ⟨iv, hiv⟩; rcases i' with ⟨iv', hiv'⟩
  rw [Fin.ext_iff]; dsimp [hostH3Prev]
  rcases Nat.eq_zero_or_pos iv with rfl | hpos <;>
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hiv') with rfl | hlt
  · rw [Nat.zero_add, Nat.sub_add_cancel hs, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; simp
  · rw [Nat.zero_add, Nat.mod_eq_of_lt (a := iv' + 1) (by omega),
      Nat.mod_eq_of_lt (a := s - 1) (by omega)]; omega
  · rw [Nat.sub_add_cancel hs, Nat.mod_self, show iv + s - 1 = (iv - 1) + s by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (a := iv' + 1) (by omega), show iv + s - 1 = (iv - 1) + s by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma hostAPrime_reachable_u0 (a : HostAPrimeVert) : hostAPrime.Reachable (.inl 0) a := by
  have hv0 : ∀ h : Fin 2, hostAPrime.Reachable (.inl 0) (.inr (.inl (0, h))) :=
    fun _ ↦ Adj.reachable rfl
  have hw0 : ∀ k : Fin 4, hostAPrime.Reachable (.inl 0) (.inr (.inr (0, k))) := fun k ↦
    (hv0 ⟨k.1 / 2, by omega⟩).trans (Adj.reachable ⟨rfl, rfl⟩)
  have hw1 : ∀ k : Fin 4, hostAPrime.Reachable (.inl 0) (.inr (.inr (1, k))) := fun k ↦
    (hw0 (hostAPrimeCross k)).trans (Adj.reachable (Or.inr ⟨by decide, by revert k; decide⟩))
  have hv1 : ∀ h : Fin 2, hostAPrime.Reachable (.inl 0) (.inr (.inl (1, h))) := by
    intro h; fin_cases h
    exacts [(hw1 0).trans (Adj.reachable ⟨rfl, rfl⟩), (hw1 2).trans (Adj.reachable ⟨rfl, rfl⟩)]
  rcases a with j | ⟨j, h⟩ | ⟨j, k⟩ <;> fin_cases j
  exacts [.refl _, (hv1 0).trans (Adj.reachable rfl), hv0 h, hv1 h, hw0 k, hw1 k]

private lemma hostH3_reachable_in_gadget {s : ℕ} (i : Fin s) {a b : HostAPrimeVert}
    (h : hostAPrime.Reachable a b) : (hostH3 s).Reachable (i, a) (i, b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons hab _ ih => exact (Adj.reachable (Or.inl ⟨rfl, hab⟩)).trans ih

/-- For every `s ≥ 1`, `hostH3 s` is connected. -/
theorem connected_hostH3 {s : ℕ} (hs : 1 ≤ s) : (hostH3 s).Connected := by
  let i₀ : Fin s := ⟨0, hs⟩
  have hstep_mod :
      ∀ m : ℕ, (hostH3 s).Reachable (i₀, .inl 0) (⟨m % s, Nat.mod_lt _ hs⟩, .inl 0) := by
    intro m; induction m with
    | zero => rw [show (⟨0 % s, Nat.mod_lt _ hs⟩ : Fin s) = i₀ from Fin.ext (Nat.zero_mod s)]
    | succ m ih =>
      let im : Fin s := ⟨m % s, Nat.mod_lt _ hs⟩
      have hu1 := hostH3_reachable_in_gadget im (hostAPrime_reachable_u0 (.inl 1))
      have hbridge : (hostH3 s).Adj (im, .inl 1) (⟨(m + 1) % s, Nat.mod_lt _ hs⟩, .inl 0) :=
        Or.inr (Or.inl ⟨by dsimp [im]; rw [Nat.mod_add_mod], rfl, rfl⟩)
      exact ih.trans (hu1.trans hbridge.reachable)
  have hreach : ∀ p : HostH3Vert s, (hostH3 s).Reachable (i₀, .inl 0) p := by
    rintro ⟨i, a⟩
    have h0 := hstep_mod i.1
    rw [show (⟨i.1 % s, Nat.mod_lt _ hs⟩ : Fin s) = i from Fin.ext (Nat.mod_eq_of_lt i.2)] at h0
    exact h0.trans (hostH3_reachable_in_gadget i (hostAPrime_reachable_u0 a))
  exact @Connected.mk _ _ (fun p q ↦ (hreach p).symm.trans (hreach q)) ⟨(i₀, .inl 0)⟩

private def hostAPrimeClosed : SimpleGraph HostAPrimeVert where
  Adj a b := hostAPrime.Adj a b ∨ (a = .inl 1 ∧ b = .inl 0) ∨ (a = .inl 0 ∧ b = .inl 1)
  symm.symm _ _ h := by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl h.symm, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
  loopless.irrefl a h := by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [hostAPrime.loopless.irrefl a h, absurd (Sum.inl.inj (h1.symm.trans h2)) (by decide),
      absurd (Sum.inl.inj (h1.symm.trans h2)) (by decide)]

private instance : DecidableRel hostAPrimeClosed.Adj :=
  fun a b ↦ inferInstanceAs <|
    Decidable (hostAPrime.Adj a b ∨ (a = .inl 1 ∧ b = .inl 0) ∨ (a = .inl 0 ∧ b = .inl 1))

private def hostAPrimeClosedTriple :
    HostAPrimeVert → HostAPrimeVert × HostAPrimeVert × HostAPrimeVert
  | .inl 0 => (.inr (.inl (0, 0)), .inr (.inl (0, 1)), .inl 1)
  | .inl 1 => (.inr (.inl (1, 0)), .inr (.inl (1, 1)), .inl 0)
  | .inr (.inl (j, 0)) => (.inl j, .inr (.inr (j, 0)), .inr (.inr (j, 1)))
  | .inr (.inl (j, 1)) => (.inl j, .inr (.inr (j, 2)), .inr (.inr (j, 3)))
  | .inr (.inr (j, 0)) => (.inr (.inl (j, 0)), .inr (.inr (j, 2)), .inr (.inr (fin2Flip j, 0)))
  | .inr (.inr (j, 1)) => (.inr (.inl (j, 0)), .inr (.inr (j, 3)), .inr (.inr (fin2Flip j, 2)))
  | .inr (.inr (j, 2)) => (.inr (.inl (j, 1)), .inr (.inr (j, 0)), .inr (.inr (fin2Flip j, 1)))
  | .inr (.inr (j, 3)) => (.inr (.inl (j, 1)), .inr (.inr (j, 1)), .inr (.inr (fin2Flip j, 3)))

private lemma hostAPrimeClosed_mem_triple (a b : HostAPrimeVert) :
    memTriple b (hostAPrimeClosedTriple a) ↔ hostAPrimeClosed.Adj a b := by
  obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private lemma hostAPrimeClosed_no_c3_aux (a b : HostAPrimeVert) :
    hostAPrimeClosed.Adj a b →
      ¬ hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).1 ∧
        ¬ hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.1 ∧
        ¬ hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.2 := by
  obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private lemma hostAPrimeClosed_no_c4_aux (a b : HostAPrimeVert) :
    a ≠ b →
      ¬ (hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).1 ∧
          hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.1) ∧
        ¬ (hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).1 ∧
            hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.2) ∧
        ¬ (hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.1 ∧
            hostAPrimeClosed.Adj b (hostAPrimeClosedTriple a).2.2) := by
  obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private lemma hostH3_adj_imp_closed {s : ℕ} {p q : HostH3Vert s} (h : (hostH3 s).Adj p q) :
    hostAPrimeClosed.Adj p.2 q.2 := by
  rcases h with ⟨_, h⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  exacts [Or.inl h, Or.inr (Or.inl ⟨h1, h2⟩), Or.inr (Or.inr ⟨h1, h2⟩)]

private lemma hostH3_snd_inj_of_adj {s : ℕ} {x p q : HostH3Vert s}
    (hp : (hostH3 s).Adj x p) (hq : (hostH3 s).Adj x q) (heq : p.2 = q.2) : p = q := by
  have hs : 1 ≤ s := Nat.one_le_of_lt x.1.2
  refine Prod.ext ?_ heq
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hx2, hp2⟩ | ⟨hp1, hx2, hp2⟩ <;>
    rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hx2', hq2⟩ | ⟨hq1, hx2', hq2⟩
  exacts [hp1.symm.trans hq1, by rw [hx2', heq, hq2] at hp2; exact False.elim hp2,
    by rw [hx2', heq, hq2] at hp2; exact False.elim hp2,
    by rw [hx2, ← heq, hp2] at hq2; exact False.elim hq2, Fin.ext (hp1.symm.trans hq1),
    absurd (Sum.inl.inj (hx2.symm.trans hx2')) (by decide),
    by rw [hx2, ← heq, hp2] at hq2; exact False.elim hq2,
    absurd (Sum.inl.inj (hx2.symm.trans hx2')) (by decide),
    ((mod_succ_eq_iff_prev hs x.1 p.1).mp hp1).trans
      ((mod_succ_eq_iff_prev hs x.1 q.1).mp hq1).symm]

/-- For every `s : ℕ`, `hostH3 s` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_hostH3 (s : ℕ) : IsC3C4Free (hostH3 s) := by
  rw [isC3C4Free_iff_forall_adj]
  refine ⟨fun u v w huv hvw huw ↦ ?_, fun u v x y huv hxy hux huy hvx hvy ↦ ?_⟩
  · exact no_c3_of_triple
      ((hostAPrimeClosed_mem_triple u.2 w.2).mpr (hostH3_adj_imp_closed huw))
      (hostH3_adj_imp_closed hvw) (hostAPrimeClosed_no_c3_aux u.2 v.2 (hostH3_adj_imp_closed huv))
  · have huv2 : u.2 ≠ v.2 := fun h ↦ huv (hostH3_snd_inj_of_adj hux.symm hvx.symm h)
    exact no_c4_of_triple (fun h ↦ hxy (hostH3_snd_inj_of_adj hux huy h))
      ((hostAPrimeClosed_mem_triple u.2 x.2).mpr (hostH3_adj_imp_closed hux))
      ((hostAPrimeClosed_mem_triple u.2 y.2).mpr (hostH3_adj_imp_closed huy))
      (hostH3_adj_imp_closed hvx) (hostH3_adj_imp_closed hvy)
      (hostAPrimeClosed_no_c4_aux u.2 v.2 huv2)

/-- For every `s ≥ 1`, `hostH3 s` has minimum degree at least `3`. -/
theorem three_le_minDegree_hostH3 {s : ℕ} (hs : 1 ≤ s) : 3 ≤ (hostH3 s).minDegree := by
  have : Nonempty (HostH3Vert s) := ⟨(⟨0, hs⟩, .inl 0)⟩
  rw [three_le_minDegree_iff_ncard_neighborSet]; rintro ⟨i, j | ⟨j, h⟩ | ⟨j, k⟩⟩
  · fin_cases j
    exacts [three_le_ncard_neighborSet_of_three_adj (a := (i, .inr (.inl (0, 0))))
        (b := (i, .inr (.inl (0, 1)))) (c := (hostH3Prev hs i, .inl 1)) (Or.inl ⟨rfl, rfl⟩)
        (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr ⟨(mod_succ_eq_iff_prev hs i (hostH3Prev hs i)).mpr rfl, rfl, rfl⟩))
        (by simp) (by simp) (by simp),
      three_le_ncard_neighborSet_of_three_adj (a := (i, .inr (.inl (1, 0))))
        (b := (i, .inr (.inl (1, 1)))) (c := (hostH3Next hs i, .inl 0)) (Or.inl ⟨rfl, rfl⟩)
        (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by simp) (by simp) (by simp)]
  · fin_cases h
    exacts [three_le_ncard_neighborSet_of_three_adj (a := (i, .inl j))
        (b := (i, .inr (.inr (j, 0)))) (c := (i, .inr (.inr (j, 1)))) (Or.inl ⟨rfl, rfl⟩)
        (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp) (by simp),
      three_le_ncard_neighborSet_of_three_adj (a := (i, .inl j)) (b := (i, .inr (.inr (j, 2))))
        (c := (i, .inr (.inr (j, 3)))) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩)
        (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp) (by simp)]
  · have hcross : hostAPrime.Adj (.inr (.inr (j, k)))
        (.inr (.inr (fin2Flip j, hostAPrimeCross k))) := by revert j k; decide
    have hne : (j, (⟨(k.1 + 2) % 4, by omega⟩ : Fin 4)) ≠ (fin2Flip j, hostAPrimeCross k) :=
      fun heq ↦ (by decide : ∀ x : Fin 2, x ≠ fin2Flip x) j (congrArg Prod.fst heq)
    exact three_le_ncard_neighborSet_of_three_adj (a := (i, .inr (.inl (j, ⟨k.1 / 2, by omega⟩))))
      (b := (i, .inr (.inr (j, ⟨(k.1 + 2) % 4, by omega⟩))))
      (c := (i, .inr (.inr (fin2Flip j, hostAPrimeCross k)))) (Or.inl ⟨rfl, rfl, rfl⟩)
      (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (Or.inl ⟨rfl, hcross⟩) (by simp) (by simp) (by simp [hne])

/-- If `1 ≤ s` and `¬ (H ⊴ hostH3 s)`, then `hostH3 s` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
theorem isInG3Tilde_hostH3_of_not_isIndContained {W : Type*} {H : SimpleGraph W} {s : ℕ}
    (hs : 1 ≤ s) (hfree : ¬ (H ⊴ hostH3 s)) : IsInG3Tilde (hostH3 s) H :=
  isInG3Tilde_iff_minDegree.mpr
    ⟨connected_hostH3 hs, isC3C4Free_hostH3 s, hfree, three_le_minDegree_hostH3 hs⟩

/-! ### 2. Symmetries of $A'$ and $H^{(3)}_s$ and Exclusion of $S_7(1,0,1)$ -/

private def hostAPrimeLRFlip : HostAPrimeVert → HostAPrimeVert
  | .inl j => .inl (fin2Flip j) | .inr (.inl (j, h)) => .inr (.inl (fin2Flip j, h))
  | .inr (.inr (j, k)) => .inr (.inr (fin2Flip j, k))
private lemma hostAPrimeLRFlip_invol (a : HostAPrimeVert) :
    hostAPrimeLRFlip (hostAPrimeLRFlip a) = a := by
  obtain ⟨x, rfl⟩ := fin14ToAP_surj a; revert x; decide
private lemma hostAPrimeLRFlip_adj (a b : HostAPrimeVert) :
    hostAPrime.Adj (hostAPrimeLRFlip a) (hostAPrimeLRFlip b) ↔ hostAPrime.Adj a b := by
  obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private def hostAPrimeInnerSwap : HostAPrimeVert → HostAPrimeVert
  | .inl j => .inl j
  | .inr (.inl (0, h)) => .inr (.inl (0, h))
  | .inr (.inl (1, h)) => .inr (.inl (1, fin2Flip h))
  | .inr (.inr (0, k)) => .inr (.inr (0, match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2))
  | .inr (.inr (1, k)) => .inr (.inr (1, match k with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1))

private def hostAPrimeInnerSwapIso : hostAPrime ≃g hostAPrime where
  toFun := hostAPrimeInnerSwap
  invFun := hostAPrimeInnerSwap
  left_inv a := by obtain ⟨x, rfl⟩ := fin14ToAP_surj a; revert x; decide
  right_inv a := by obtain ⟨x, rfl⟩ := fin14ToAP_surj a; revert x; decide
  map_rel_iff' {a b} := by
    obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private def hostAPrimeOuterSwap : HostAPrimeVert → HostAPrimeVert
  | .inl j => .inl j
  | .inr (.inl (0, h)) => .inr (.inl (0, fin2Flip h))
  | .inr (.inl (1, h)) => .inr (.inl (1, h))
  | .inr (.inr (0, k)) => .inr (.inr (0, match k with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1))
  | .inr (.inr (1, k)) => .inr (.inr (1, match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2))

private def hostAPrimeOuterSwapIso : hostAPrime ≃g hostAPrime where
  toFun := hostAPrimeOuterSwap
  invFun := hostAPrimeOuterSwap
  left_inv a := by obtain ⟨x, rfl⟩ := fin14ToAP_surj a; revert x; decide
  right_inv a := by obtain ⟨x, rfl⟩ := fin14ToAP_surj a; revert x; decide
  map_rel_iff' {a b} := by
    obtain ⟨x, rfl⟩ := fin14ToAP_surj a; obtain ⟨y, rfl⟩ := fin14ToAP_surj b; revert x y; decide

private def hostH3LocalIso {s : ℕ} (i₀ : Fin s) (φ : hostAPrime ≃g hostAPrime)
    (hu0 : φ (.inl 0) = .inl 0) (hu1 : φ (.inl 1) = .inl 1) : hostH3 s ≃g hostH3 s where
  toFun p := (p.1, if p.1 = i₀ then φ p.2 else p.2)
  invFun p := (p.1, if p.1 = i₀ then φ.symm p.2 else p.2)
  left_inv := fun ⟨_, _⟩ ↦ by dsimp; split_ifs <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by dsimp; split_ifs <;> simp
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨i', b⟩
    have hfix (u : HostAPrimeVert) (hu : φ u = u) (j : Fin s) (x : HostAPrimeVert) :
        (if j = i₀ then φ x else x) = u ↔ x = u := by
      split_ifs; exacts [⟨fun h ↦ φ.injective (h.trans hu.symm), fun h ↦ h ▸ hu⟩, Iff.rfl]
    simp only [hostH3_adj, Equiv.coe_fn_mk, hfix _ hu0, hfix _ hu1]
    refine or_congr_left (and_congr_right fun h ↦ ?_)
    subst h; split_ifs; exacts [φ.map_rel_iff, Iff.rfl]

/-- Local Klein-four automorphism of `hostH3 s` acting solely on gadget `i₀` by fixing `u_0`,
`u_1`, `v_{0,0}`, `v_{0,1}`, swapping `v_{1,0} ↔ v_{1,1}`, swapping `w_{0,0} ↔ w_{0,1}` and
`w_{0,2} ↔ w_{0,3}`, and swapping `w_{1,0} ↔ w_{1,2}` and `w_{1,1} ↔ w_{1,3}`. -/
def hostH3InnerSwapIso {s : ℕ} (i₀ : Fin s) : hostH3 s ≃g hostH3 s :=
  hostH3LocalIso i₀ hostAPrimeInnerSwapIso rfl rfl

/-- Local Klein-four automorphism of `hostH3 s` acting solely on gadget `i₀` by fixing `u_0`,
`u_1`, `v_{1,0}`, `v_{1,1}`, swapping `v_{0,0} ↔ v_{0,1}`, swapping `w_{0,0} ↔ w_{0,2}` and
`w_{0,1} ↔ w_{0,3}`, and swapping `w_{1,0} ↔ w_{1,1}` and `w_{1,2} ↔ w_{1,3}`. -/
def hostH3OuterSwapIso {s : ℕ} (i₀ : Fin s) : hostH3 s ≃g hostH3 s :=
  hostH3LocalIso i₀ hostAPrimeOuterSwapIso rfl rfl

private lemma hostH3InnerSwapIso_self {s : ℕ} (i₀ : Fin s) (a : HostAPrimeVert) :
    hostH3InnerSwapIso i₀ (i₀, a) = (i₀, hostAPrimeInnerSwap a) := by
  simp [hostH3InnerSwapIso, hostH3LocalIso, hostAPrimeInnerSwapIso]
private lemma hostH3OuterSwapIso_self {s : ℕ} (i₀ : Fin s) (a : HostAPrimeVert) :
    hostH3OuterSwapIso i₀ (i₀, a) = (i₀, hostAPrimeOuterSwap a) := by
  simp [hostH3OuterSwapIso, hostH3LocalIso, hostAPrimeOuterSwapIso]

private def finShiftEquiv {s : ℕ} (hs : 1 ≤ s) (c : ℕ) : Fin s ≃ Fin s where
  toFun x := ⟨(x.1 + c % s) % s, Nat.mod_lt _ hs⟩
  invFun x := ⟨(x.1 + (s - c % s)) % s, Nat.mod_lt _ hs⟩
  left_inv x := Fin.ext <| by
    dsimp; have hsum : c % s + (s - c % s) = s := Nat.add_sub_of_le (Nat.mod_lt c hs).le
    rw [Nat.mod_add_mod, Nat.add_assoc, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  right_inv x := Fin.ext <| by
    dsimp; have hsum : (s - c % s) + c % s = s := Nat.sub_add_cancel (Nat.mod_lt c hs).le
    rw [Nat.mod_add_mod, Nat.add_assoc, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]

/-- Cyclic shift automorphism `(i, a) ↦ ((i + c) mod s, a)` of `hostH3 s` for `1 ≤ s`. -/
def hostH3ShiftIso {s : ℕ} (hs : 1 ≤ s) (c : ℕ) : hostH3 s ≃g hostH3 s where
  toEquiv := Equiv.prodCongrLeft fun _ ↦ finShiftEquiv hs c
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨i', b⟩
    let sh := finShiftEquiv hs c
    have hmod : ∀ x y : Fin s, ((sh x).1 + 1) % s = (sh y).1 ↔ (x.1 + 1) % s = y.1 := fun x y ↦ by
      have hlhs : ((sh x).1 + 1) % s = (sh ⟨(x.1 + 1) % s, Nat.mod_lt _ hs⟩).1 := by
        dsimp [sh, finShiftEquiv]; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
      rw [hlhs, ← Fin.ext_iff, sh.injective.eq_iff, Fin.ext_iff]
    change (hostH3 s).Adj (sh i, a) (sh i', b) ↔ (hostH3 s).Adj (i, a) (i', b)
    simp only [hostH3_adj, sh.injective.eq_iff, hmod]

/-- Global reflection automorphism `(i, a) ↦ (s - 1 - i, hostAPrimeLRFlip a)` of `hostH3 s` for
`1 ≤ s`. -/
def hostH3ReflectIso {s : ℕ} (hs : 1 ≤ s) : hostH3 s ≃g hostH3 s where
  toFun p := (⟨s - 1 - p.1.1, by omega⟩, hostAPrimeLRFlip p.2)
  invFun p := (⟨s - 1 - p.1.1, by omega⟩, hostAPrimeLRFlip p.2)
  left_inv p := Prod.ext (Fin.ext (by have := p.1.2; dsimp; omega)) (hostAPrimeLRFlip_invol p.2)
  right_inv p := Prod.ext (Fin.ext (by have := p.1.2; dsimp; omega)) (hostAPrimeLRFlip_invol p.2)
  map_rel_iff' := by
    rintro ⟨i, a⟩ ⟨i', b⟩
    have hidx : (⟨s - 1 - i.1, by omega⟩ : Fin s) = ⟨s - 1 - i'.1, by omega⟩ ↔ i = i' := by
      rcases i with ⟨iv, hiv⟩; rcases i' with ⟨iv', hiv'⟩
      rw [Fin.ext_iff, Fin.ext_iff]; dsimp; omega
    have hflip0 (x : HostAPrimeVert) : hostAPrimeLRFlip x = .inl 0 ↔ x = .inl 1 := by
      obtain ⟨t, rfl⟩ := fin14ToAP_surj x; revert t; decide
    have hflip1 (x : HostAPrimeVert) : hostAPrimeLRFlip x = .inl 1 ↔ x = .inl 0 := by
      obtain ⟨t, rfl⟩ := fin14ToAP_surj x; revert t; decide
    have hmod : ∀ x y : Fin s,
        (s - 1 - x.1 + 1) % s = s - 1 - y.1 ↔ (y.1 + 1) % s = x.1 := by
      rintro ⟨xv, hxv⟩ ⟨yv, hyv⟩; dsimp
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hyv) with rfl | hy_lt <;>
        rcases Nat.eq_zero_or_pos xv with rfl | hxpos
      · rw [Nat.sub_self, Nat.sub_zero, Nat.sub_add_cancel hs, Nat.mod_self]
      · rw [Nat.sub_self, Nat.sub_add_cancel hs, Nat.mod_self,
          Nat.mod_eq_of_lt (a := s - 1 - xv + 1) (by omega)]; omega
      · rw [Nat.sub_zero, Nat.sub_add_cancel hs, Nat.mod_self,
          Nat.mod_eq_of_lt (a := yv + 1) (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (a := s - 1 - xv + 1) (by omega),
          Nat.mod_eq_of_lt (a := yv + 1) (by omega)]; omega
    simp only [hostH3_adj, Equiv.coe_fn_mk, hidx, hostAPrimeLRFlip_adj a b, hflip0, hflip1, hmod]
    tauto

private lemma exists_aut_hostH3_normalize {s : ℕ} (hs : 1 ≤ s) (p : HostH3Vert s) :
    ∃ e : hostH3 s ≃g hostH3 s, e p = (⟨0, hs⟩, .inr (.inr (0, 0))) ∨
      e p = (⟨0, hs⟩, .inr (.inl (0, 0))) ∨ e p = (⟨0, hs⟩, .inl 0) := by
  let i₀ : Fin s := ⟨0, hs⟩
  have hshift (i : Fin s) (a : HostAPrimeVert) : hostH3ShiftIso hs (s - i.1) (i, a) = (i₀, a) := by
    refine Prod.ext (Fin.ext ?_) rfl; change (i.1 + (s - i.1) % s) % s = 0
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [hi0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (a := s - i.1) (by have := i.2; omega), Nat.add_sub_of_le i.2.le,
        Nat.mod_self]
  have hj0 : ∃ (e₀ : hostH3 s ≃g hostH3 s) (i : Fin s),
      e₀ p = (i, .inl 0) ∨ (∃ h : Fin 2, e₀ p = (i, .inr (.inl (0, h)))) ∨
        (∃ k : Fin 4, e₀ p = (i, .inr (.inr (0, k)))) := by
    rcases p with ⟨i, j | ⟨j, h⟩ | ⟨j, k⟩⟩ <;> fin_cases j
    exacts [⟨Iso.refl, i, Or.inl rfl⟩, ⟨hostH3ReflectIso hs, _, Or.inl rfl⟩,
      ⟨Iso.refl, i, Or.inr (Or.inl ⟨h, rfl⟩)⟩, ⟨hostH3ReflectIso hs, _, Or.inr (Or.inl ⟨h, rfl⟩)⟩,
      ⟨Iso.refl, i, Or.inr (Or.inr ⟨k, rfl⟩)⟩, ⟨hostH3ReflectIso hs, _, Or.inr (Or.inr ⟨k, rfl⟩)⟩]
  obtain ⟨e₀, i, hu | ⟨h, hv⟩ | ⟨k, hw⟩⟩ := hj0
  · refine ⟨(hostH3ShiftIso hs (s - i.1)).comp e₀, Or.inr (Or.inr ?_)⟩
    change hostH3ShiftIso hs (s - i.1) (e₀ p) = _; rw [hu, hshift]
  · let e₁ := (hostH3ShiftIso hs (s - i.1)).comp e₀
    have hp : e₁ p = (i₀, .inr (.inl (0, h))) := by
      change hostH3ShiftIso hs (s - i.1) (e₀ p) = _; rw [hv, hshift]
    fin_cases h
    exacts [⟨e₁, Or.inr (Or.inl hp)⟩, ⟨(hostH3OuterSwapIso i₀).comp e₁, Or.inr (Or.inl <| by
      change hostH3OuterSwapIso i₀ (e₁ p) = _; rw [hp, hostH3OuterSwapIso_self]; rfl)⟩]
  · let e₁ := (hostH3ShiftIso hs (s - i.1)).comp e₀
    have hp : e₁ p = (i₀, .inr (.inr (0, k))) := by
      change hostH3ShiftIso hs (s - i.1) (e₀ p) = _; rw [hw, hshift]
    fin_cases k
    · exact ⟨e₁, Or.inl hp⟩
    · exact ⟨(hostH3InnerSwapIso i₀).comp e₁, Or.inl <| by
        change hostH3InnerSwapIso i₀ (e₁ p) = _; rw [hp, hostH3InnerSwapIso_self]; rfl⟩
    · exact ⟨(hostH3OuterSwapIso i₀).comp e₁, Or.inl <| by
        change hostH3OuterSwapIso i₀ (e₁ p) = _; rw [hp, hostH3OuterSwapIso_self]; rfl⟩
    · exact ⟨(hostH3OuterSwapIso i₀).comp ((hostH3InnerSwapIso i₀).comp e₁), Or.inl <| by
        change hostH3OuterSwapIso i₀ (hostH3InnerSwapIso i₀ (e₁ p)) = _
        rw [hp, hostH3InnerSwapIso_self, hostH3OuterSwapIso_self]; rfl⟩

private abbrev S7Pred : Fin 7 → Bool := fun k ↦ decide (k.1 = 3 ∨ k.1 = 5)
private abbrev S7Vert : Type := TreeSnVert 7 S7Pred
private def s7_u1 : S7Vert := .inl (.inl 0)
private def s7_u2 : S7Vert := .inl (.inl 1)
private def s7_u3 : S7Vert := .inl (.inl 2)
private def s7_u4 : S7Vert := .inl (.inl 3)
private def s7_u5 : S7Vert := .inl (.inl 4)
private def s7_u6 : S7Vert := .inl (.inl 5)
private def s7_u7 : S7Vert := .inl (.inl 6)
private def s7_v3 : S7Vert := .inl (.inr 0)
private def s7_v3' : S7Vert := .inl (.inr 1)
private def s7_w4 : S7Vert := .inr ⟨3, by decide⟩
private def s7_w6 : S7Vert := .inr ⟨5, by decide⟩
private def s7SwapArmsFun : S7Vert → S7Vert
  | .inl (.inl 0) => .inl (.inr 1) | .inl (.inl 1) => .inl (.inr 0)
  | .inl (.inr 0) => .inl (.inl 1) | .inl (.inr 1) => .inl (.inl 0) | x => x
private def s7SwapArmsIso : treeS7_101 ≃g treeS7_101 where
  toFun := s7SwapArmsFun
  invFun := s7SwapArmsFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := fun {a b} ↦ (by decide : ∀ p : S7Vert × S7Vert,
    treeS7_101.Adj (s7SwapArmsFun p.1) (s7SwapArmsFun p.2) ↔ treeS7_101.Adj p.1 p.2) (a, b)

private abbrev apU (j : Fin 2) : HostAPrimeVert := .inl j
private abbrev apV (j h : Fin 2) : HostAPrimeVert := .inr (.inl (j, h))
private abbrev apW (j : Fin 2) (k : Fin 4) : HostAPrimeVert := .inr (.inr (j, k))

private lemma hostH3_nbrs_u0 {s : ℕ} (hs : 1 ≤ s) (i : Fin s) (q : HostH3Vert s) :
    (hostH3 s).Adj (i, apU 0) q ↔
      q = (i, apV 0 0) ∨ q = (i, apV 0 1) ∨ q = (hostH3Prev hs i, apU 1) := by
  rcases q with ⟨i', b⟩
  have h1 : hostAPrime.Adj (apU 0) b ↔ b = apV 0 0 ∨ b = apV 0 1 := by
    obtain ⟨x, rfl⟩ := fin14ToAP_surj b; revert x; decide
  simp only [hostH3_adj, h1, mod_succ_eq_iff_prev hs i i', show apU 0 = apU 1 ↔ False by decide,
    false_and, true_and, Prod.mk.injEq, eq_comm (a := i)]; tauto

private lemma hostH3_nbrs_u1 {s : ℕ} (hs : 1 ≤ s) (i : Fin s) (q : HostH3Vert s) :
    (hostH3 s).Adj (i, apU 1) q ↔
      q = (i, apV 1 0) ∨ q = (i, apV 1 1) ∨ q = (hostH3Next hs i, apU 0) := by
  rcases q with ⟨i', b⟩
  have h1 : hostAPrime.Adj (apU 1) b ↔ b = apV 1 0 ∨ b = apV 1 1 := by
    obtain ⟨x, rfl⟩ := fin14ToAP_surj b; revert x; decide
  have hnext : (i.1 + 1) % s = i'.1 ↔ i' = hostH3Next hs i := by
    rw [Fin.ext_iff]; dsimp [hostH3Next]; exact eq_comm
  simp only [hostH3_adj, h1, hnext, show apU 1 = apU 0 ↔ False by decide, false_and, true_and,
    Prod.mk.injEq, eq_comm (a := i)]; tauto

private lemma h3N {s : ℕ} (i : Fin s) (a b₁ b₂ b₃ : HostAPrimeVert)
    (h : (a ≠ apU 0 ∧ a ≠ apU 1) ∧ ∀ x : Fin 14, hostAPrime.Adj a (fin14ToAP x) ↔
      fin14ToAP x = b₁ ∨ fin14ToAP x = b₂ ∨ fin14ToAP x = b₃) (q : HostH3Vert s) :
    (hostH3 s).Adj (i, a) q ↔ q = (i, b₁) ∨ q = (i, b₂) ∨ q = (i, b₃) := by
  rcases q with ⟨i', b⟩; obtain ⟨x, rfl⟩ := fin14ToAP_surj b
  simp only [hostH3_adj, h.1.1, h.1.2, false_and, h.2 x, Prod.mk.injEq, eq_comm (a := i)]; tauto

private lemma one_neighbor_eq_or {V : Type*} {G : SimpleGraph V} {x a b c u : V}
    (h3 : ∀ q, G.Adj x q ↔ q = a ∨ q = b ∨ q = c) (hu : G.Adj x u) (hua : u ≠ a) :
    u = b ∨ u = c := by
  rcases (h3 u).mp hu with rfl | rfl | rfl; exacts [False.elim (hua rfl), Or.inl rfl, Or.inr rfl]
private lemma two_neighbors_eq_pair {V : Type*} {G : SimpleGraph V} {x a b c u v : V}
    (h3 : ∀ q, G.Adj x q ↔ q = a ∨ q = b ∨ q = c)
    (hu : G.Adj x u) (hv : G.Adj x v) (hua : u ≠ a) (hva : v ≠ a) (huv : u ≠ v) :
    (u = b ∧ v = c) ∨ (u = c ∧ v = b) := by
  rcases one_neighbor_eq_or h3 hu hua with rfl | rfl <;>
    rcases one_neighbor_eq_or h3 hv hva with rfl | rfl
  exacts [False.elim (huv rfl), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, False.elim (huv rfl)]

private lemma s7_adj_at {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (a b : S7Vert) {x : V} (hx : F a = x) (h : treeS7_101.Adj a b) : G.Adj x (F b) :=
  hx ▸ F.map_rel_iff.mpr h
private lemma s7_nadj {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (a b : S7Vert) (h : ¬ treeS7_101.Adj a b) : ¬ G.Adj (F a) (F b) := mt F.map_rel_iff.mp h
private lemma s7_ne {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (a b : S7Vert) (h : a ≠ b) : F a ≠ F b := F.injective.ne h
private lemma s7_ne_at {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (a b : S7Vert) {x : V} (hx : F b = x) (h : a ≠ b) : F a ≠ x := hx ▸ F.injective.ne h

private lemma s7_arm_end_forced {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (mid tip : S7Vert) {x p q₁ q₂ r s₀ : V} (hx : F s7_u3 = x) (hp : F mid = p)
    (hq : (F s7_u5 = q₁ ∧ F s7_w4 = q₂) ∨ (F s7_u5 = q₂ ∧ F s7_w4 = q₁))
    (hN : ∀ z, G.Adj p z ↔ z = x ∨ z = r ∨ z = s₀) (hr : G.Adj r q₁ ∨ G.Adj r q₂)
    (hadj : treeS7_101.Adj mid tip) (hne : tip ≠ s7_u3)
    (hn5 : ¬ treeS7_101.Adj tip s7_u5) (hn4 : ¬ treeS7_101.Adj tip s7_w4) : F tip = s₀ := by
  rcases one_neighbor_eq_or hN (s7_adj_at F mid tip hp hadj) (s7_ne_at F tip s7_u3 hx hne)
    with h | h
  · rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [False.elim (hr.elim (h ▸ s7_nadj F tip s7_u5 hn5) (h ▸ s7_nadj F tip s7_w4 hn4)),
      False.elim (hr.elim (h ▸ s7_nadj F tip s7_w4 hn4) (h ▸ s7_nadj F tip s7_u5 hn5))]
  · exact h

private lemma kill_two_arms {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    {x p₁ p₂ q₁ q₂ r₁ s₁ r₂ s₂ : V} (hx : F s7_u3 = x)
    (hp : (F s7_u2 = p₁ ∧ F s7_v3 = p₂) ∨ (F s7_u2 = p₂ ∧ F s7_v3 = p₁))
    (hq : (F s7_u5 = q₁ ∧ F s7_w4 = q₂) ∨ (F s7_u5 = q₂ ∧ F s7_w4 = q₁))
    (hN1 : ∀ z, G.Adj p₁ z ↔ z = x ∨ z = r₁ ∨ z = s₁)
    (hN2 : ∀ z, G.Adj p₂ z ↔ z = x ∨ z = r₂ ∨ z = s₂)
    (hr1 : G.Adj r₁ q₁ ∨ G.Adj r₁ q₂) (hr2 : G.Adj r₂ q₁ ∨ G.Adj r₂ q₂)
    (hs12 : G.Adj s₁ s₂) : False := by
  have aux (H : treeS7_101 ↪g G) (hHx : H s7_u3 = x) (hp₁ : H s7_u2 = p₁) (hp₂ : H s7_v3 = p₂)
      (hHq : (H s7_u5 = q₁ ∧ H s7_w4 = q₂) ∨ (H s7_u5 = q₂ ∧ H s7_w4 = q₁)) : False := by
    have hu1 := s7_arm_end_forced H s7_u2 s7_u1 hHx hp₁ hHq hN1 hr1
      (by decide) (by decide) (by decide) (by decide)
    have hv3' := s7_arm_end_forced H s7_v3 s7_v3' hHx hp₂ hHq hN2 hr2
      (by decide) (by decide) (by decide) (by decide)
    exact s7_nadj H s7_u1 s7_v3' (by decide) (hu1 ▸ hv3' ▸ hs12)
  rcases hp with ⟨hp₁, hp₂⟩ | ⟨hp₂, hp₁⟩
  exacts [aux F hx hp₁ hp₂ hq, aux (F.comp s7SwapArmsIso.toEmbedding) hx hp₁ hp₂ hq]

private lemma s7_two_kids {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (p prev u v : S7Vert) {xp xa b c : V} (hp : F p = xp) (hprev : F prev = xa)
    (hN : ∀ q, G.Adj xp q ↔ q = xa ∨ q = b ∨ q = c) (hu : treeS7_101.Adj p u)
    (hv : treeS7_101.Adj p v) (hup : u ≠ prev) (hvp : v ≠ prev) (huv : u ≠ v) :
    (F u = b ∧ F v = c) ∨ (F u = c ∧ F v = b) :=
  two_neighbors_eq_pair hN (s7_adj_at F p u hp hu) (s7_adj_at F p v hp hv)
    (s7_ne_at F u prev hprev hup) (s7_ne_at F v prev hprev hvp) (s7_ne F u v huv)
private lemma s7_u3_arms {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G) {x a b c : V}
    (hx : F s7_u3 = x) (hu4 : F s7_u4 = a) (hN : ∀ q, G.Adj x q ↔ q = a ∨ q = b ∨ q = c) :
    (F s7_u2 = b ∧ F s7_v3 = c) ∨ (F s7_u2 = c ∧ F s7_v3 = b) :=
  s7_two_kids F s7_u3 s7_u4 s7_u2 s7_v3 hx hu4 hN
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma s7_u4_kids {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G) {x y b c : V}
    (hx : F s7_u3 = x) (hu4 : F s7_u4 = y) (hN : ∀ q, G.Adj y q ↔ q = x ∨ q = b ∨ q = c) :
    (F s7_u5 = b ∧ F s7_w4 = c) ∨ (F s7_u5 = c ∧ F s7_w4 = b) :=
  s7_two_kids F s7_u4 s7_u3 s7_u5 s7_w4 hu4 hx hN
    (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma s7_u6_kids {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G) {y z b c : V}
    (hu5 : F s7_u5 = y) (hu6 : F s7_u6 = z) (hN : ∀ q, G.Adj z q ↔ q = y ∨ q = b ∨ q = c) :
    (F s7_u7 = b ∧ F s7_w6 = c) ∨ (F s7_u7 = c ∧ F s7_w6 = b) :=
  s7_two_kids F s7_u6 s7_u5 s7_u7 s7_w6 hu6 hu5 hN
    (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma s7_pair_nadj_kill {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    {x y w : S7Vert} {b c z : V} (hp : (F x = b ∧ F y = c) ∨ (F x = c ∧ F y = b)) (hw : F w = z)
    (hnx : ¬ treeS7_101.Adj x w) (hny : ¬ treeS7_101.Adj y w) (hadj : G.Adj c z) : False := by
  rcases hp with ⟨_, rfl⟩ | ⟨rfl, _⟩
  exacts [s7_nadj F y w hny (hw ▸ hadj), s7_nadj F x w hnx (hw ▸ hadj)]

private lemma s7_force_other {V : Type*} {G : SimpleGraph V} (F : treeS7_101 ↪g G)
    (u : S7Vert) {p prev w : S7Vert} {xp xa xb xc wz : V}
    (hp : F p = xp) (hprev : F prev = xa) (hw : F w = wz)
    (hN : ∀ q, G.Adj xp q ↔ q = xa ∨ q = xb ∨ q = xc)
    (hpu : treeS7_101.Adj p u) (hne : u ≠ prev) (hnw : ¬ treeS7_101.Adj u w)
    (hadj : G.Adj xb wz) : F u = xc := by
  rcases one_neighbor_eq_or hN (s7_adj_at F p u hp hpu) (s7_ne_at F u prev hprev hne) with h | h
  exacts [False.elim (s7_nadj F u w hnw (h ▸ hw ▸ hadj)), h]

private lemma not_hostH3_case_w00 {s : ℕ} (i₀ : Fin s) (F : treeS7_101 ↪g hostH3 s)
    (hx : F s7_u3 = (i₀, apW 0 0)) : False := by
  have hNx := h3N i₀ (apW 0 0) (apV 0 0) (apW 0 2) (apW 1 0) (by decide)
  rcases (hNx (F s7_u4)).mp (s7_adj_at F s7_u3 s7_u4 hx (by decide)) with hu4 | hu4 | hu4
  · exact kill_two_arms F hx (s7_u3_arms F hx hu4 hNx)
      (s7_u4_kids F hx hu4 (h3N i₀ (apV 0 0) (apW 0 0) (apU 0) (apW 0 1) (by decide)))
      (h3N i₀ (apW 0 2) (apW 0 0) (apV 0 1) (apW 1 1) (by decide))
      (h3N i₀ (apW 1 0) (apW 0 0) (apW 1 2) (apV 1 0) (by decide))
      (Or.inl (hostH3_adj_in i₀ (by decide))) (Or.inr (hostH3_adj_in i₀ (by decide)))
      (hostH3_adj_in i₀ (by decide))
  · exact kill_two_arms F hx
      (s7_u3_arms F hx hu4 (h3N i₀ (apW 0 0) (apW 0 2) (apV 0 0) (apW 1 0) (by decide)))
      (s7_u4_kids F hx hu4 (h3N i₀ (apW 0 2) (apW 0 0) (apV 0 1) (apW 1 1) (by decide)))
      (h3N i₀ (apV 0 0) (apW 0 0) (apU 0) (apW 0 1) (by decide))
      (h3N i₀ (apW 1 0) (apW 0 0) (apV 1 0) (apW 1 2) (by decide))
      (Or.inl (hostH3_adj_in i₀ (by decide))) (Or.inr (hostH3_adj_in i₀ (by decide)))
      (hostH3_adj_in i₀ (by decide))
  · exact kill_two_arms F hx
      (s7_u3_arms F hx hu4 (h3N i₀ (apW 0 0) (apW 1 0) (apV 0 0) (apW 0 2) (by decide)))
      (s7_u4_kids F hx hu4 (h3N i₀ (apW 1 0) (apW 0 0) (apV 1 0) (apW 1 2) (by decide)))
      (h3N i₀ (apV 0 0) (apW 0 0) (apW 0 1) (apU 0) (by decide))
      (h3N i₀ (apW 0 2) (apW 0 0) (apW 1 1) (apV 0 1) (by decide))
      (Or.inr (hostH3_adj_in i₀ (by decide))) (Or.inl (hostH3_adj_in i₀ (by decide)))
      (hostH3_adj_in i₀ (by decide))

private lemma not_hostH3_case_v00_w01 {s : ℕ} (i₀ : Fin s) (F : treeS7_101 ↪g hostH3 s)
    (hx : F s7_u3 = (i₀, apV 0 0)) (hu4 : F s7_u4 = (i₀, apW 0 1))
    (hu2 : F s7_u2 = (i₀, apU 0)) (hv3 : F s7_v3 = (i₀, apW 0 0)) : False := by
  have hq := s7_u4_kids F hx hu4 (h3N i₀ (apW 0 1) (apV 0 0) (apW 0 3) (apW 1 2) (by decide))
  have hv3'_eq : F s7_v3' = (i₀, apW 0 2) := by
    rcases one_neighbor_eq_or (h3N i₀ (apW 0 0) (apV 0 0) (apW 0 2) (apW 1 0) (by decide))
        (s7_adj_at F s7_v3 s7_v3' hv3 (by decide))
        (s7_ne_at F s7_v3' s7_u3 hx (by decide)) with h | h
    exacts [h, False.elim (s7_pair_nadj_kill F hq h (by decide) (by decide)
      (hostH3_adj_in i₀ (by decide)))]
  rcases hq with ⟨hu5, hw4⟩ | ⟨hu5, hw4⟩
  · have hu6 := s7_force_other F s7_u6 hu5 hu4 hu2
      (h3N i₀ (apW 0 3) (apW 0 1) (apV 0 1) (apW 1 3) (by decide))
      (by decide) (by decide) (by decide) (hostH3_adj_in i₀ (by decide))
    exact s7_pair_nadj_kill F
      (s7_u6_kids F hu5 hu6 (h3N i₀ (apW 1 3) (apW 0 3) (apV 1 1) (apW 1 1) (by decide)))
      hv3'_eq (by decide) (by decide) (hostH3_adj_in i₀ (by decide))
  · have hu6 := s7_force_other F s7_u6 hu5 hu4 hv3
      (h3N i₀ (apW 1 2) (apW 0 1) (apW 1 0) (apV 1 1) (by decide))
      (by decide) (by decide) (by decide) (hostH3_adj_in i₀ (by decide))
    exact s7_pair_nadj_kill F
      (s7_u6_kids F hu5 hu6 (h3N i₀ (apV 1 1) (apW 1 2) (apU 1) (apW 1 3) (by decide)))
      hw4 (by decide) (by decide) (hostH3_adj_in i₀ (by decide))

private lemma not_hostH3_case_v00 {s : ℕ} (hs : 1 ≤ s) (i₀ : Fin s)
    (F : treeS7_101 ↪g hostH3 s) (hx : F s7_u3 = (i₀, apV 0 0)) : False := by
  have hNx := h3N i₀ (apV 0 0) (apU 0) (apW 0 0) (apW 0 1) (by decide)
  have finish_w01 (G : treeS7_101 ↪g hostH3 s)
      (hGx : G s7_u3 = (i₀, apV 0 0)) (hGu4 : G s7_u4 = (i₀, apW 0 1)) : False := by
    rcases s7_u3_arms G hGx hGu4 (h3N i₀ (apV 0 0) (apW 0 1) (apU 0) (apW 0 0) (by decide))
      with ⟨hu2, hv3⟩ | ⟨hu2, hv3⟩
    exacts [not_hostH3_case_v00_w01 i₀ G hGx hGu4 hu2 hv3,
      not_hostH3_case_v00_w01 i₀ (G.comp s7SwapArmsIso.toEmbedding) hGx hGu4 hv3 hu2]
  rcases (hNx (F s7_u4)).mp (s7_adj_at F s7_u3 s7_u4 hx (by decide)) with hu4 | hu4 | hu4
  · exact kill_two_arms F hx (s7_u3_arms F hx hu4 hNx)
      (s7_u4_kids F hx hu4 (hostH3_nbrs_u0 hs i₀))
      (h3N i₀ (apW 0 0) (apV 0 0) (apW 0 2) (apW 1 0) (by decide))
      (h3N i₀ (apW 0 1) (apV 0 0) (apW 0 3) (apW 1 2) (by decide))
      (Or.inl (hostH3_adj_in i₀ (by decide))) (Or.inl (hostH3_adj_in i₀ (by decide)))
      (hostH3_adj_in i₀ (by decide))
  · exact finish_w01 ((hostH3InnerSwapIso i₀).toEmbedding.comp F)
      (by change hostH3InnerSwapIso i₀ (F s7_u3) = _; rw [hx, hostH3InnerSwapIso_self]; rfl)
      (by change hostH3InnerSwapIso i₀ (F s7_u4) = _; rw [hu4, hostH3InnerSwapIso_self]; rfl)
  · exact finish_w01 F hx hu4

private lemma not_hostH3_case_u0 {s : ℕ} (hs : 1 ≤ s) (i₀ : Fin s)
    (F : treeS7_101 ↪g hostH3 s) (hx : F s7_u3 = (i₀, apU 0)) : False := by
  have hNu0 := hostH3_nbrs_u0 hs i₀
  have kill_v00 (G : treeS7_101 ↪g hostH3 s)
      (hGx : G s7_u3 = (i₀, apU 0)) (hGu4 : G s7_u4 = (i₀, apV 0 0)) : False := by
    have hq := s7_u4_kids G hGx hGu4 (h3N i₀ (apV 0 0) (apU 0) (apW 0 0) (apW 0 1) (by decide))
    have kill_arm (H : treeS7_101 ↪g hostH3 s) (hHx : H s7_u3 = (i₀, apU 0))
        (hHu2 : H s7_u2 = (i₀, apV 0 1))
        (hHq : (H s7_u5 = (i₀, apW 0 0) ∧ H s7_w4 = (i₀, apW 0 1)) ∨
          (H s7_u5 = (i₀, apW 0 1) ∧ H s7_w4 = (i₀, apW 0 0))) : False := by
      rcases one_neighbor_eq_or (h3N i₀ (apV 0 1) (apU 0) (apW 0 2) (apW 0 3) (by decide))
          (s7_adj_at H s7_u2 s7_u1 hHu2 (by decide))
          (s7_ne_at H s7_u1 s7_u3 hHx (by decide)) with h | h
      exacts [s7_pair_nadj_kill H hHq.symm h (by decide) (by decide) (hostH3_adj_in i₀ (by decide)),
        s7_pair_nadj_kill H hHq h (by decide) (by decide) (hostH3_adj_in i₀ (by decide))]
    rcases s7_u3_arms G hGx hGu4 hNu0 with ⟨hu2, _⟩ | ⟨_, hv3⟩
    exacts [kill_arm G hGx hu2 hq, kill_arm (G.comp s7SwapArmsIso.toEmbedding) hGx hv3 hq]
  rcases (hNu0 (F s7_u4)).mp (s7_adj_at F s7_u3 s7_u4 hx (by decide)) with hu4 | hu4 | hu4
  · exact kill_v00 F hx hu4
  · exact kill_v00 ((hostH3OuterSwapIso i₀).toEmbedding.comp F)
      (by change hostH3OuterSwapIso i₀ (F s7_u3) = _; rw [hx, hostH3OuterSwapIso_self]; rfl)
      (by change hostH3OuterSwapIso i₀ (F s7_u4) = _; rw [hu4, hostH3OuterSwapIso_self]; rfl)
  · let ip : Fin s := hostH3Prev hs i₀
    have hip_next : hostH3Next hs ip = i₀ := Fin.ext ((mod_succ_eq_iff_prev hs i₀ ip).mpr rfl)
    have hNu1 (q : HostH3Vert s) : (hostH3 s).Adj (ip, apU 1) q ↔
        q = (i₀, apU 0) ∨ q = (ip, apV 1 0) ∨ q = (ip, apV 1 1) := by
      rw [hostH3_nbrs_u1 hs ip q, hip_next]; tauto
    have finish_v10 (G : treeS7_101 ↪g hostH3 s) (hGu4 : G s7_u4 = (ip, apU 1))
        (hGu5 : G s7_u5 = (ip, apV 1 0)) (hGw4 : G s7_w4 = (ip, apV 1 1)) : False := by
      rcases one_neighbor_eq_or (h3N ip (apV 1 0) (apU 1) (apW 1 0) (apW 1 1) (by decide))
          (s7_adj_at G s7_u5 s7_u6 hGu5 (by decide))
          (s7_ne_at G s7_u6 s7_u4 hGu4 (by decide)) with hu6 | hu6
      · exact s7_pair_nadj_kill G
          (s7_u6_kids G hGu5 hu6 (h3N ip (apW 1 0) (apV 1 0) (apW 0 0) (apW 1 2) (by decide)))
          hGw4 (by decide) (by decide) (hostH3_adj_in ip (by decide))
      · exact s7_pair_nadj_kill G
          (s7_u6_kids G hGu5 hu6 (h3N ip (apW 1 1) (apV 1 0) (apW 0 2) (apW 1 3) (by decide)))
          hGw4 (by decide) (by decide) (hostH3_adj_in ip (by decide))
    rcases s7_u4_kids F hx hu4 hNu1 with ⟨hu5, hw4⟩ | ⟨hu5, hw4⟩
    · exact finish_v10 F hu4 hu5 hw4
    · exact finish_v10 ((hostH3InnerSwapIso ip).toEmbedding.comp F)
        (by change hostH3InnerSwapIso ip (F s7_u4) = _; rw [hu4, hostH3InnerSwapIso_self]; rfl)
        (by change hostH3InnerSwapIso ip (F s7_u5) = _; rw [hu5, hostH3InnerSwapIso_self]; rfl)
        (by change hostH3InnerSwapIso ip (F s7_w4) = _; rw [hw4, hostH3InnerSwapIso_self]; rfl)

/-- For every `s : ℕ`, the host graph `hostH3 s` is $S_7(1,0,1)$-free. -/
theorem not_isIndContained_treeS7_101_hostH3 (s : ℕ) : ¬ (treeS7_101 ⊴ hostH3 s) := by
  rintro ⟨F⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Fin.elim0 (F s7_u3).1
  · obtain ⟨e, hw | hv | hu⟩ := exists_aut_hostH3_normalize hs (F s7_u3)
    · exact not_hostH3_case_w00 ⟨0, hs⟩ (e.toEmbedding.comp F) hw
    · exact not_hostH3_case_v00 hs ⟨0, hs⟩ (e.toEmbedding.comp F) hv
    · exact not_hostH3_case_u0 hs ⟨0, hs⟩ (e.toEmbedding.comp F) hu

/-- Exclusion of $S_7(1,0,1)$ as an induced subgraph of `hostH3 s` (in particular for `s ≥ 4`). -/
theorem lem_nec_H3_1 (s : ℕ) : ¬ (treeS7_101 ⊴ hostH3 s) :=
  not_isIndContained_treeS7_101_hostH3 s

end HostH3

/-! ### 3. The Gadget $B$, the Host Graph Family $H^{(4)}_s$, and Exclusion of $S_8^{(2)}$ -/

section HostH4

/-- Vertex carrier `ZMod 6 ⊕ ZMod 3` of the $9$-vertex gadget $B \simeq H^{(1)}_1$: a $6$-cycle on
`ZMod 6` together with three hub vertices on `ZMod 3`. -/
abbrev HostBVert : Type := ZMod 6 ⊕ ZMod 3

/-- The $9$-vertex gadget graph $B$ consisting of a $6$-cycle on `ZMod 6` joined to three
independent hub vertices `ZMod 3` via `(ZMod.cast j : ZMod 3) = h`. -/
@[expose] def hostB : SimpleGraph HostBVert where
  Adj
    | .inl j, .inl j' => j' = j + 1 ∨ j = j' + 1
    | .inl j, .inr h | .inr h, .inl j => (ZMod.cast j : ZMod 3) = h
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => Or.symm
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl j => fun hj ↦ (by decide : ∀ x : ZMod 6, ¬ (x = x + 1 ∨ x = x + 1)) j hj
    | .inr _ => id

/-- Unapplied adjacency specification of `hostB`. -/
theorem hostB_def :
    hostB.Adj = fun x y ↦ match x, y with
      | .inl j, .inl j' => j' = j + 1 ∨ j = j' + 1
      | .inl j, .inr h | .inr h, .inl j => (ZMod.cast j : ZMod 3) = h
      | .inr _, .inr _ => False := rfl

/-- Cycle-to-cycle adjacency in `hostB`. -/
@[simp, grind =] theorem hostB_adj_inl_inl {j j' : ZMod 6} :
    hostB.Adj (.inl j) (.inl j') ↔ j' = j + 1 ∨ j = j' + 1 := Iff.rfl
/-- Cycle-to-hub adjacency in `hostB`. -/
@[simp, grind =] theorem hostB_adj_inl_inr {j : ZMod 6} {h : ZMod 3} :
    hostB.Adj (.inl j) (.inr h) ↔ (ZMod.cast j : ZMod 3) = h := Iff.rfl
/-- Hub-to-cycle adjacency in `hostB`. -/
@[simp, grind =] theorem hostB_adj_inr_inl {h : ZMod 3} {j : ZMod 6} :
    hostB.Adj (.inr h) (.inl j) ↔ (ZMod.cast j : ZMod 3) = h := Iff.rfl
/-- Hub vertices form an independent set in `hostB`. -/
@[simp, grind =] theorem hostB_adj_inr_inr {h h' : ZMod 3} : hostB.Adj (.inr h) (.inr h') ↔ False :=
  Iff.rfl

/-- Adjacency in `hostB` is decidable. -/
instance instDecidableRelHostBAdj : DecidableRel hostB.Adj
  | .inl j, .inl j' => inferInstanceAs <| Decidable (j' = j + 1 ∨ j = j' + 1)
  | .inl j, .inr h | .inr h, .inl j => inferInstanceAs <| Decidable ((ZMod.cast j : ZMod 3) = h)
  | .inr _, .inr _ => isFalse id

/-- The vertex set `HostBVert` has cardinality `9`. -/
theorem card_hostBVert : Fintype.card HostBVert = 9 := by simp only [Fintype.card_sum, ZMod.card]

/-- Vertex carrier `(Fin s × HostBVert) ⊕ Unit` of $H^{(4)}_s$: `s` copies of `HostBVert` plus a
single apex vertex `.inr ()`. -/
abbrev HostH4Vert (s : ℕ) : Type := (Fin s × HostBVert) ⊕ Unit

/-- The host graph $H^{(4)}_s$ on `(Fin s × HostBVert) ⊕ Unit`, consisting of `s` disjoint copies
of `hostB` together with an apex vertex `.inr ()` adjacent to `.inl (i, .inr h)` ($v^{(i)}_h$) for
all `i : Fin s` and `h : ZMod 3`. -/
@[expose] def hostH4 (s : ℕ) : SimpleGraph (HostH4Vert s) where
  Adj
    | .inl (i, a), .inl (i', b) => i = i' ∧ hostB.Adj a b
    | .inl (_, .inr _), .inr () | .inr (), .inl (_, .inr _) => True
    | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) | .inr (), .inr () => False
  symm.symm
    | .inl _, .inl _ => fun ⟨hi, hab⟩ ↦ ⟨hi.symm, hab.symm⟩
    | .inl (_, .inr _), .inr () | .inr (), .inl (_, .inr _) => id
    | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) | .inr (), .inr () => id
  loopless.irrefl
    | .inl (_, a) => fun ⟨_, ha⟩ ↦ hostB.loopless.irrefl a ha
    | .inr () => id

/-- Unapplied adjacency specification of `hostH4 s`. -/
theorem hostH4_def (s : ℕ) :
    (hostH4 s).Adj = fun x y ↦ match x, y with
      | .inl (i, a), .inl (i', b) => i = i' ∧ hostB.Adj a b
      | .inl (_, .inr _), .inr () | .inr (), .inl (_, .inr _) => True
      | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) | .inr (), .inr () => False := rfl
/-- Gadget-to-gadget adjacency in `hostH4 s`. -/
@[simp, grind =] theorem hostH4_adj_inl_inl {s : ℕ} {i i' : Fin s} {a b : HostBVert} :
    (hostH4 s).Adj (.inl (i, a)) (.inl (i', b)) ↔ i = i' ∧ hostB.Adj a b := Iff.rfl
/-- Non-adjacency between cycle vertices and the apex in `hostH4 s`. -/
@[simp, grind =] theorem hostH4_adj_inl_u_apex {s : ℕ} {i : Fin s} {j : ZMod 6} :
    (hostH4 s).Adj (.inl (i, .inl j)) (.inr ()) ↔ False := Iff.rfl
/-- Non-adjacency between the apex and cycle vertices in `hostH4 s`. -/
@[simp, grind =] theorem hostH4_adj_apex_inl_u {s : ℕ} {i : Fin s} {j : ZMod 6} :
    (hostH4 s).Adj (.inr ()) (.inl (i, .inl j)) ↔ False := Iff.rfl
/-- Adjacency between hub vertices and the apex in `hostH4 s`. -/
@[simp, grind =] theorem hostH4_adj_inl_v_apex {s : ℕ} {i : Fin s} {h : ZMod 3} :
    (hostH4 s).Adj (.inl (i, .inr h)) (.inr ()) ↔ True := Iff.rfl
/-- Adjacency between the apex and hub vertices in `hostH4 s`. -/
@[simp, grind =] theorem hostH4_adj_apex_inl_v {s : ℕ} {i : Fin s} {h : ZMod 3} :
    (hostH4 s).Adj (.inr ()) (.inl (i, .inr h)) ↔ True := Iff.rfl
/-- Irreflexivity on the apex in `hostH4 s`. -/
@[grind =] theorem hostH4_adj_apex_apex {s : ℕ} :
    (hostH4 s).Adj (.inr ()) (.inr ()) ↔ False := Iff.rfl

/-- Adjacency in `hostH4 s` is decidable. -/
instance instDecidableRelHostH4Adj (s : ℕ) : DecidableRel (hostH4 s).Adj
  | .inl (i, a), .inl (i', b) => inferInstanceAs <| Decidable (i = i' ∧ hostB.Adj a b)
  | .inl (_, .inr _), .inr () | .inr (), .inl (_, .inr _) => isTrue trivial
  | .inl (_, .inl _), .inr () | .inr (), .inl (_, .inl _) | .inr (), .inr () => isFalse id

/-- The vertex set `HostH4Vert s` has cardinality `9 * s + 1`. -/
theorem card_hostH4Vert (s : ℕ) : Fintype.card (HostH4Vert s) = 9 * s + 1 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_unique]
  omega

/-- For every `s : ℕ`, `hostH4 s` is connected. -/
theorem connected_hostH4 (s : ℕ) : (hostH4 s).Connected := by
  have hreach : ∀ x : HostH4Vert s, (hostH4 s).Reachable (.inr ()) x := by
    rintro (⟨i, j | h⟩ | ⟨⟩)
    · have h1 : (hostH4 s).Adj (.inr ()) (.inl (i, .inr (ZMod.cast j))) := trivial
      have h2 : (hostH4 s).Adj (.inl (i, .inr (ZMod.cast j))) (.inl (i, .inl j)) := ⟨rfl, rfl⟩
      exact h1.reachable.trans h2.reachable
    · exact Adj.reachable trivial
    · exact .refl _
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-! ### 4. The $10$-Vertex Petersen Block $B_i \cup \{z\}$, $\{C_3, C_4\}$-Freeness, and
$S_8^{(2)}$-Freeness -/

private def p10ToHostB : Fin 9 → HostBVert
  | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inl 4 | 5 => .inl 5
  | 6 => .inr 0 | 7 => .inr 1 | 8 => .inr 2
private def fin9To10 (a : Fin 9) : Fin 10 := ⟨a.1, Nat.lt_trans a.2 (by decide)⟩
private def hostBToFin9 : HostBVert → Fin 9
  | .inl j => ⟨j.val, Nat.lt_trans (ZMod.val_lt j) (by decide)⟩
  | .inr h => ⟨6 + h.val, Nat.add_lt_add_left (ZMod.val_lt h) 6⟩
private def hostBToP10 (a : HostBVert) : Fin 10 := fin9To10 (hostBToFin9 a)

private def p10AdjBool (x y : Fin 10) : Bool :=
  match x, y with
  | 9, 6 | 9, 7 | 9, 8 | 6, 9 | 7, 9 | 8, 9 => true
  | ⟨a, _⟩, ⟨b, _⟩ =>
    if ha9 : a < 9 then
      if hb9 : b < 9 then decide (hostB.Adj (p10ToHostB ⟨a, ha9⟩) (p10ToHostB ⟨b, hb9⟩))
      else false
    else false

private def petersen10 : SimpleGraph (Fin 10) where
  Adj x y := p10AdjBool x y = true
  symm.symm x y := by revert x y; decide
  loopless.irrefl x := by revert x; decide
private instance : DecidableRel petersen10.Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (p10AdjBool x y = true)

private def p10Triple : Fin 10 → Fin 10 × Fin 10 × Fin 10
  | 0 => (1, 5, 6) | 1 => (0, 2, 7) | 2 => (1, 3, 8)
  | 3 => (2, 4, 6) | 4 => (3, 5, 7) | 5 => (4, 0, 8)
  | 6 => (0, 3, 9) | 7 => (1, 4, 9) | 8 => (2, 5, 9) | 9 => (6, 7, 8)

private lemma p10_mem_triple :
    ∀ p : Fin 10 × Fin 10, memTriple p.2 (p10Triple p.1) ↔ petersen10.Adj p.1 p.2 := by decide
private lemma p10_no_c3 :
    ∀ p : Fin 10 × Fin 10, petersen10.Adj p.1 p.2 →
      ¬ petersen10.Adj p.2 (p10Triple p.1).1 ∧
        ¬ petersen10.Adj p.2 (p10Triple p.1).2.1 ∧
        ¬ petersen10.Adj p.2 (p10Triple p.1).2.2 := by decide
private lemma p10_no_c4 :
    ∀ p : Fin 10 × Fin 10, p.1 ≠ p.2 →
      ¬ (petersen10.Adj p.2 (p10Triple p.1).1 ∧ petersen10.Adj p.2 (p10Triple p.1).2.1) ∧
        ¬ (petersen10.Adj p.2 (p10Triple p.1).1 ∧ petersen10.Adj p.2 (p10Triple p.1).2.2) ∧
        ¬ (petersen10.Adj p.2 (p10Triple p.1).2.1 ∧ petersen10.Adj p.2 (p10Triple p.1).2.2) := by
  decide

private lemma hostBToP10_inj : Function.Injective hostBToP10 := by decide
private lemma hostBToP10_adj :
    ∀ p : HostBVert × HostBVert,
      petersen10.Adj (hostBToP10 p.1) (hostBToP10 p.2) ↔ hostB.Adj p.1 p.2 := by decide
private lemma hostBToP10_ne_nine (a : HostBVert) : hostBToP10 a ≠ 9 :=
  Fin.ne_of_val_ne (Nat.ne_of_lt (hostBToFin9 a).2)
private def hostH4ToP10 {s : ℕ} : HostH4Vert s → Fin 10 | .inl (_, a) => hostBToP10 a | .inr () => 9

private lemma hostH4_adj_imp_p10 {s : ℕ} {x y : HostH4Vert s} (h : (hostH4 s).Adj x y) :
    petersen10.Adj (hostH4ToP10 x) (hostH4ToP10 y) := by
  rcases x with ⟨i, a⟩ | ⟨⟩ <;> rcases y with ⟨i', b⟩ | ⟨⟩
  · exact (hostBToP10_adj (a, b)).mpr h.2
  · rcases a with j | h0
    exacts [False.elim h, (by decide : ∀ h0 : ZMod 3, petersen10.Adj (hostBToP10 (.inr h0)) 9) h0]
  · rcases b with j | h0
    exacts [False.elim h, (by decide : ∀ h0 : ZMod 3, petersen10.Adj 9 (hostBToP10 (.inr h0))) h0]
  · exact False.elim h

private lemma hostH4ToP10_inj_of_common {s : ℕ} {u v x y : HostH4Vert s}
    (huv : u ≠ v) (hux : (hostH4 s).Adj u x) (huy : (hostH4 s).Adj u y)
    (hvx : (hostH4 s).Adj v x) (hvy : (hostH4 s).Adj v y)
    (heq : hostH4ToP10 x = hostH4ToP10 y) : x = y := by
  rcases x with ⟨ix, ax⟩ | ⟨⟩ <;> rcases y with ⟨iy, ay⟩ | ⟨⟩
  · obtain rfl : ax = ay := hostBToP10_inj heq
    rcases u with ⟨iu, au⟩ | ⟨⟩
    · rw [← hux.1, ← huy.1]
    · rcases v with ⟨iv, av⟩ | ⟨⟩
      exacts [by rw [← hvx.1, ← hvy.1], False.elim (huv rfl)]
  · exact absurd heq (hostBToP10_ne_nine ax)
  · exact absurd heq.symm (hostBToP10_ne_nine ay)
  · rfl

/-- For every `s : ℕ`, `hostH4 s` is $\{C_3, C_4\}$-free. -/
theorem isC3C4Free_hostH4 (s : ℕ) : IsC3C4Free (hostH4 s) := by
  rw [isC3C4Free_iff_forall_adj]
  refine ⟨fun u v w huv hvw huw ↦ ?_, fun u v x y huv hxy hux huy hvx hvy ↦ ?_⟩
  · exact no_c3_of_triple
      ((p10_mem_triple (hostH4ToP10 u, hostH4ToP10 w)).mpr (hostH4_adj_imp_p10 huw))
      (hostH4_adj_imp_p10 hvw)
      (p10_no_c3 (hostH4ToP10 u, hostH4ToP10 v) (hostH4_adj_imp_p10 huv))
  · have hxy' : hostH4ToP10 x ≠ hostH4ToP10 y :=
      fun h ↦ hxy (hostH4ToP10_inj_of_common huv hux huy hvx hvy h)
    have huv' : hostH4ToP10 u ≠ hostH4ToP10 v :=
      fun h ↦ huv (hostH4ToP10_inj_of_common hxy hux.symm hvx.symm huy.symm hvy.symm h)
    exact no_c4_of_triple hxy'
      ((p10_mem_triple (hostH4ToP10 u, hostH4ToP10 x)).mpr (hostH4_adj_imp_p10 hux))
      ((p10_mem_triple (hostH4ToP10 u, hostH4ToP10 y)).mpr (hostH4_adj_imp_p10 huy))
      (hostH4_adj_imp_p10 hvx) (hostH4_adj_imp_p10 hvy)
      (p10_no_c4 (hostH4ToP10 u, hostH4ToP10 v) huv')

private lemma hostH4_inl_ne {s : ℕ} (i : Fin s) {a b : HostBVert} (hab : a ≠ b) :
    (.inl (i, a) : HostH4Vert s) ≠ .inl (i, b) :=
  fun h ↦ hab (Prod.mk.inj (Sum.inl.inj h)).2

/-- For every `s ≥ 1`, `hostH4 s` has minimum degree at least `3`. -/
theorem three_le_minDegree_hostH4 {s : ℕ} (hs : 1 ≤ s) : 3 ≤ (hostH4 s).minDegree := by
  rw [three_le_minDegree_iff_ncard_neighborSet]
  let i₀ : Fin s := ⟨0, hs⟩
  rintro (⟨i, j | h⟩ | ⟨⟩)
  · refine three_le_ncard_neighborSet_of_three_adj
      (a := .inl (i, .inl (j + 1))) (b := .inl (i, .inl (j - 1)))
      (c := .inl (i, .inr (ZMod.cast j)))
      ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr (by ring)⟩ ⟨rfl, rfl⟩ ?_ (by simp) (by simp)
    exact hostH4_inl_ne i fun h ↦ (by decide : ∀ x : ZMod 6, x + 1 ≠ x - 1) j (Sum.inl.inj h)
  · obtain ⟨h1, h2, hne⟩ := (by decide : ∀ x : ZMod 3,
      hostB.Adj (.inr x) (.inl (x.val : ZMod 6)) ∧
        hostB.Adj (.inr x) (.inl ((x.val : ZMod 6) + 3)) ∧
        (.inl (x.val : ZMod 6) : HostBVert) ≠ .inl ((x.val : ZMod 6) + 3)) h
    exact three_le_ncard_neighborSet_of_three_adj
      (a := .inl (i, .inl (h.val : ZMod 6))) (b := .inl (i, .inl ((h.val : ZMod 6) + 3)))
      (c := .inr ()) ⟨rfl, h1⟩ ⟨rfl, h2⟩ trivial (hostH4_inl_ne i hne) (by simp) (by simp)
  · exact three_le_ncard_neighborSet_of_three_adj
      (a := .inl (i₀, .inr 0)) (b := .inl (i₀, .inr 1)) (c := .inl (i₀, .inr 2))
      trivial trivial trivial (hostH4_inl_ne i₀ (by decide))
      (hostH4_inl_ne i₀ (by decide)) (hostH4_inl_ne i₀ (by decide))

/-- If `1 ≤ s` and `¬ (H ⊴ hostH4 s)`, then `hostH4 s` belongs to
$\tilde{\mathcal{G}}_3(\{C_3, C_4, H\})$. -/
theorem isInG3Tilde_hostH4_of_not_isIndContained {W : Type*} {H : SimpleGraph W} {s : ℕ}
    (hs : 1 ≤ s) (hfree : ¬ (H ⊴ hostH4 s)) : IsInG3Tilde (hostH4 s) H :=
  isInG3Tilde_iff_minDegree.mpr
    ⟨connected_hostH4 s, isC3C4Free_hostH4 s, hfree, three_le_minDegree_hostH4 hs⟩

private def mkP10Iso (f g : Fin 10 → Fin 10) (h1 : Function.LeftInverse g f)
    (h2 : Function.RightInverse g f)
    (h3 : ∀ x y : Fin 10, petersen10.Adj (f x) (f y) ↔ petersen10.Adj x y) :
    petersen10 ≃g petersen10 := ⟨⟨f, g, h1, h2⟩, h3 _ _⟩
private def p10ShiftFun : Fin 10 → Fin 10
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 0 | 6 => 7 | 7 => 8 | 8 => 6 | 9 => 9
private def p10ShiftInv : Fin 10 → Fin 10
  | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 8 | 7 => 6 | 8 => 7 | 9 => 9
private def p10Shift : petersen10 ≃g petersen10 :=
  mkP10Iso p10ShiftFun p10ShiftInv (by decide) (by decide) (by decide)
private def p10NegFun : Fin 10 → Fin 10
  | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | 6 => 6 | 7 => 8 | 8 => 7 | 9 => 9
private def p10Neg : petersen10 ≃g petersen10 :=
  mkP10Iso p10NegFun p10NegFun (by decide) (by decide) (by decide)
private def p10SwapZFun : Fin 10 → Fin 10
  | 9 => 6 | 6 => 9 | 7 => 0 | 0 => 7 | 8 => 3 | 3 => 8 | 4 => 5 | 5 => 4 | x => x
private def p10SwapZ : petersen10 ≃g petersen10 :=
  mkP10Iso p10SwapZFun p10SwapZFun (by decide) (by decide) (by decide)

private lemma exists_aut_p10_apex (x : Fin 10) : ∃ e : petersen10 ≃g petersen10, e x = 9 := by
  let sh := p10Shift; let sw := p10SwapZ
  fin_cases x
  exacts [⟨sw.comp (sh.comp (sh.comp sw)), rfl⟩,
    ⟨sw.comp (sh.comp (sh.comp (sw.comp sh.symm))), rfl⟩,
    ⟨sw.comp (sh.comp (sw.comp sh)), rfl⟩, ⟨sw.comp (sh.comp sw), rfl⟩,
    ⟨sw.comp (sh.comp (sw.comp sh.symm)), rfl⟩, ⟨sw.comp (sh.comp (sh.comp (sw.comp sh))), rfl⟩,
    ⟨sw, rfl⟩, ⟨sw.comp (sh.comp sh), rfl⟩, ⟨sw.comp sh, rfl⟩, ⟨Iso.refl, rfl⟩]

private lemma not_isIndContained_pathGraph_six_p10 : ¬ (pathGraph 6 ⊴ petersen10) := by
  rintro ⟨g₀⟩
  obtain ⟨e₀, he₀⟩ := exists_aut_p10_apex (g₀ 0)
  let g₁ : pathGraph 6 ↪g petersen10 := e₀.toEmbedding.comp g₀
  have hg₁0 : g₁ 0 = 9 := he₀
  have hnorm1 : ∃ g₂ : pathGraph 6 ↪g petersen10, g₂ 0 = 9 ∧ g₂ 1 = 6 := by
    let sh := p10Shift
    rcases (by decide : ∀ x : Fin 10, petersen10.Adj 9 x → x = 6 ∨ x = 7 ∨ x = 8) (g₁ 1)
        (hg₁0 ▸ g₁.map_rel_iff.mpr (by decide)) with h1 | h1 | h1
    exacts [⟨g₁, hg₁0, h1⟩, ⟨(sh.comp sh).toEmbedding.comp g₁,
        by change sh (sh (g₁ 0)) = 9; rw [hg₁0]; rfl, by change sh (sh (g₁ 1)) = 6; rw [h1]; rfl⟩,
      ⟨sh.toEmbedding.comp g₁,
        by change sh (g₁ 0) = 9; rw [hg₁0]; rfl, by change sh (g₁ 1) = 6; rw [h1]; rfl⟩]
  obtain ⟨g₂, hg₂0, hg₂1⟩ := hnorm1
  have hnorm2 : ∃ g₃ : pathGraph 6 ↪g petersen10, g₃ 0 = 9 ∧ g₃ 1 = 6 ∧ g₃ 2 = 0 := by
    let sh3 := p10Shift.comp (p10Shift.comp p10Shift)
    rcases (by decide : ∀ x : Fin 10, petersen10.Adj 6 x → x ≠ 9 → x = 0 ∨ x = 3) (g₂ 2)
        (hg₂1 ▸ g₂.map_rel_iff.mpr (by decide)) (hg₂0 ▸ g₂.injective.ne (by decide)) with h2 | h2
    exacts [⟨g₂, hg₂0, hg₂1, h2⟩, ⟨sh3.toEmbedding.comp g₂,
      by change sh3 (g₂ 0) = 9; rw [hg₂0]; rfl, by change sh3 (g₂ 1) = 6; rw [hg₂1]; rfl,
      by change sh3 (g₂ 2) = 0; rw [h2]; rfl⟩]
  obtain ⟨g₃, hg₃0, hg₃1, hg₃2⟩ := hnorm2
  have hnorm3 : ∃ g : pathGraph 6 ↪g petersen10, g 0 = 9 ∧ g 1 = 6 ∧ g 2 = 0 ∧ g 3 = 1 := by
    rcases (by decide : ∀ x : Fin 10, petersen10.Adj 0 x → x ≠ 6 → x = 1 ∨ x = 5) (g₃ 3)
        (hg₃2 ▸ g₃.map_rel_iff.mpr (by decide)) (hg₃1 ▸ g₃.injective.ne (by decide)) with h3 | h3
    exacts [⟨g₃, hg₃0, hg₃1, hg₃2, h3⟩, ⟨p10Neg.toEmbedding.comp g₃,
      by change p10Neg (g₃ 0) = 9; rw [hg₃0]; rfl, by change p10Neg (g₃ 1) = 6; rw [hg₃1]; rfl,
      by change p10Neg (g₃ 2) = 0; rw [hg₃2]; rfl, by change p10Neg (g₃ 3) = 1; rw [h3]; rfl⟩]
  obtain ⟨g, hg0, hg1, hg2, hg3⟩ := hnorm3
  exact (by decide : ∀ x y : Fin 10, ¬ (petersen10.Adj 1 x ∧ petersen10.Adj x y ∧
      ¬ petersen10.Adj 9 x ∧ ¬ petersen10.Adj 6 x ∧ ¬ petersen10.Adj 0 x ∧
      ¬ petersen10.Adj 9 y ∧ ¬ petersen10.Adj 6 y ∧ ¬ petersen10.Adj 0 y ∧
      ¬ petersen10.Adj 1 y)) (g 4) (g 5)
    ⟨hg3 ▸ g.map_rel_iff.mpr (by decide), g.map_rel_iff.mpr (by decide),
     hg0 ▸ mt g.map_rel_iff.mp (by decide), hg1 ▸ mt g.map_rel_iff.mp (by decide),
     hg2 ▸ mt g.map_rel_iff.mp (by decide), hg0 ▸ mt g.map_rel_iff.mp (by decide),
     hg1 ▸ mt g.map_rel_iff.mp (by decide), hg2 ▸ mt g.map_rel_iff.mp (by decide),
     hg3 ▸ mt g.map_rel_iff.mp (by decide)⟩

private def inP10Block {s : ℕ} (i₀ : Fin s) (x : HostH4Vert s) : Prop :=
  x = .inr () ∨ ∃ a : HostBVert, x = .inl (i₀, a)
private lemma hostH4ToP10_inj_on_block {s : ℕ} {i₀ : Fin s} {x y : HostH4Vert s}
    (hx : inP10Block i₀ x) (hy : inP10Block i₀ y) (heq : hostH4ToP10 x = hostH4ToP10 y) :
    x = y := by
  rcases hx with rfl | ⟨a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩
  exacts [rfl, absurd heq.symm (hostBToP10_ne_nine b), absurd heq (hostBToP10_ne_nine a),
    by rw [hostBToP10_inj heq]]

private lemma hostH4ToP10_adj_iff_on_block {s : ℕ} {i₀ : Fin s} {x y : HostH4Vert s}
    (hx : inP10Block i₀ x) (hy : inP10Block i₀ y) :
    petersen10.Adj (hostH4ToP10 x) (hostH4ToP10 y) ↔ (hostH4 s).Adj x y := by
  refine ⟨fun h ↦ ?_, hostH4_adj_imp_p10⟩
  rcases hx with rfl | ⟨a, rfl⟩ <;> rcases hy with rfl | ⟨b, rfl⟩
  · exact absurd h (by decide : ¬ petersen10.Adj 9 9)
  · rcases b with j | h0
    exacts [absurd h ((by decide : ∀ j : ZMod 6, ¬ petersen10.Adj 9 (hostBToP10 (.inl j))) j),
      trivial]
  · rcases a with j | h0
    exacts [absurd h ((by decide : ∀ j : ZMod 6, ¬ petersen10.Adj (hostBToP10 (.inl j)) 9) j),
      trivial]
  · exact ⟨rfl, (hostBToP10_adj (a, b)).mp h⟩

private lemma not_six_verts_in_p10_block {s : ℕ} (i₀ : Fin s) (P : pathGraph 8 ↪g hostH4 s)
    (d : ℕ) (hd : d + 6 ≤ 8) (hmem : ∀ t : Fin 6, inP10Block i₀ (P ⟨d + t.1, by omega⟩)) :
    False := by
  let f : Fin 6 → Fin 10 := fun t ↦ hostH4ToP10 (P ⟨d + t.1, by omega⟩)
  have hinj : Function.Injective f := fun t₁ t₂ ht ↦ by
    have hfin := P.injective (hostH4ToP10_inj_on_block (hmem t₁) (hmem t₂) ht)
    exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
  refine not_isIndContained_pathGraph_six_p10 ⟨⟨f, hinj⟩, fun {t₁ t₂} ↦ ?_⟩
  change petersen10.Adj (f t₁) (f t₂) ↔ (pathGraph 6).Adj t₁ t₂; dsimp only [f]
  rw [hostH4ToP10_adj_iff_on_block (hmem t₁) (hmem t₂), P.map_rel_iff, pathGraph_adj, pathGraph_adj]
  dsimp; omega

private def treeS82RevFun : Fin 8 ⊕ Fin 2 → Fin 8 ⊕ Fin 2
  | .inl i => .inl ⟨7 - i.1, by omega⟩ | .inr 0 => .inr 1 | .inr 1 => .inr 0
private def treeS82RevIso : treeS82 ≃g treeS82 where
  toFun := treeS82RevFun
  invFun := treeS82RevFun
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := fun {a b} ↦ (by decide : ∀ p : (Fin 8 ⊕ Fin 2) × (Fin 8 ⊕ Fin 2),
    treeS82.Adj (treeS82RevFun p.1) (treeS82RevFun p.2) ↔ treeS82.Adj p.1 p.2) (a, b)

private lemma hostH4_same_gadget_of_adj {s : ℕ} {x y : HostH4Vert s}
    (hxy : (hostH4 s).Adj x y) (hx : x ≠ .inr ()) (hy : y ≠ .inr ()) :
    ∃ (i : Fin s) (a b : HostBVert), x = .inl (i, a) ∧ y = .inl (i, b) := by
  rcases x with ⟨i, a⟩ | ⟨⟩
  · rcases y with ⟨i', b⟩ | ⟨⟩
    exacts [by obtain ⟨rfl, _⟩ := hxy; exact ⟨i, a, b, rfl, rfl⟩, False.elim (hy rfl)]
  · exact False.elim (hx rfl)

private lemma hostH4_segment_same_gadget {s : ℕ} (P : pathGraph 8 ↪g hostH4 s) {l r : ℕ}
    (hlr : l ≤ r) (hr : r < 8)
    (hno : ∀ m : ℕ, (hm : m < 8) → l ≤ m → m ≤ r → P ⟨m, hm⟩ ≠ .inr ()) :
    ∃ i₀ : Fin s, ∀ m : ℕ, (hm : m < 8) → l ≤ m → m ≤ r →
      ∃ a : HostBVert, P ⟨m, hm⟩ = .inl (i₀, a) := by
  obtain ⟨i₀, a₀, hPl⟩ : ∃ (i₀ : Fin s) (a₀ : HostBVert), P ⟨l, by omega⟩ = .inl (i₀, a₀) := by
    rcases hx : P ⟨l, by omega⟩ with ⟨i, a⟩ | ⟨⟩
    exacts [⟨i, a, rfl⟩, False.elim (hno l (by omega) le_rfl hlr hx)]
  refine ⟨i₀, fun m hm hlm hmr ↦ ?_⟩
  have hstep : ∀ d : ℕ, (hd : l + d ≤ r) →
      ∃ a : HostBVert, P ⟨l + d, by omega⟩ = .inl (i₀, a) := by
    intro d; induction d with
    | zero =>
      intro _; have h0 : (⟨l + 0, by omega⟩ : Fin 8) = ⟨l, by omega⟩ := Fin.ext (Nat.add_zero l)
      exact ⟨a₀, h0.symm ▸ hPl⟩
    | succ d ih =>
      intro hd; obtain ⟨ad, had⟩ := ih (by omega)
      have hadj : (hostH4 s).Adj (P ⟨l + d, by omega⟩) (P ⟨l + (d + 1), by omega⟩) :=
        P.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl (by dsimp; omega)))
      obtain ⟨i', _, b, heq1, heq2⟩ := hostH4_same_gadget_of_adj hadj
        (hno (l + d) (by omega) (by omega) (by omega))
        (hno (l + (d + 1)) (by omega) (by omega) hd)
      obtain rfl : i' = i₀ := (Prod.mk.inj (Sum.inl.inj (heq1.symm.trans had))).1
      exact ⟨b, heq2⟩
  obtain ⟨a, ha⟩ := hstep (m - l) (by omega)
  rw [show (⟨l + (m - l), by omega⟩ : Fin 8) = ⟨m, hm⟩ from Fin.ext (by dsimp; omega)] at ha
  exact ⟨a, ha⟩

private lemma zmod6_adj_step (a b : ZMod 6) (h : hostB.Adj (.inl b) (.inl a)) :
    b = a + 1 ∨ b = a - 1 := by rcases h with rfl | rfl; exacts [Or.inr (by ring), Or.inl rfl]

private lemma not_treeS82_hostH4_apex_four {s : ℕ} (f : treeS82 ↪g hostH4 s)
    (h4 : f (.inl 4) = .inr ()) : False := by
  have hne4 (v : Fin 8 ⊕ Fin 2) (hv : v ≠ .inl 4) : f v ≠ .inr () :=
    fun h ↦ hv (f.injective (h.trans h4.symm))
  have hadj34 : (hostH4 s).Adj (f (.inl 3)) (.inr ()) :=
    h4 ▸ f.map_rel_iff.mpr (by decide : treeS82.Adj (.inl 3) (.inl 4))
  obtain ⟨i₁, h₁, hf3⟩ : ∃ (i₁ : Fin s) (h₁ : ZMod 3), f (.inl 3) = .inl (i₁, .inr h₁) := by
    rcases hx : f (.inl 3) with ⟨i, j | h⟩ | ⟨⟩
    exacts [by rw [hx] at hadj34; exact False.elim hadj34, ⟨i, h, rfl⟩,
      by rw [hx] at hadj34; exact False.elim hadj34]
  have step_cyc (v : Fin 8 ⊕ Fin 2) (b : HostBVert) (hv4 : v ≠ .inl 4)
      (hnv4 : ¬ treeS82.Adj v (.inl 4)) (hadj : (hostH4 s).Adj (f v) (.inl (i₁, b))) :
      ∃ j : ZMod 6, f v = .inl (i₁, .inl j) ∧ hostB.Adj (.inl j) b := by
    obtain ⟨i', a, _, hveq, hbeq⟩ := hostH4_same_gadget_of_adj hadj (hne4 v hv4) (by simp)
    obtain rfl : i' = i₁ := (Prod.mk.inj (Sum.inl.inj hbeq)).1.symm
    rcases a with j | h
    · rw [hveq] at hadj; exact ⟨j, hveq, hadj.2⟩
    · exact False.elim (hnv4 (f.map_rel_iff.mp (by rw [hveq, h4]; trivial)))
  obtain ⟨j₁, hf2, hcast1⟩ := step_cyc (.inl 2) (.inr h₁) (by decide) (by decide)
    (hf3 ▸ f.map_rel_iff.mpr (by decide : treeS82.Adj (.inl 2) (.inl 3)))
  obtain ⟨jw, hfw, hcastw⟩ := step_cyc (.inr 0) (.inr h₁) (by decide) (by decide)
    (hf3 ▸ f.map_rel_iff.mpr (by decide : treeS82.Adj (.inr 0) (.inl 3)))
  have hjw_ne : jw ≠ j₁ := fun heq ↦
    (f.injective.ne (by decide : (.inr 0 : Fin 8 ⊕ Fin 2) ≠ .inl 2)) (hfw.trans (heq ▸ hf2.symm))
  have hc1 : (ZMod.cast j₁ : ZMod 3) = h₁ := hcast1
  have hcw : (ZMod.cast jw : ZMod 3) = h₁ := hcastw
  have hjw_eq : jw = j₁ + 3 :=
    (by decide : ∀ a b : ZMod 6, (ZMod.cast b : ZMod 3) = ZMod.cast a → b ≠ a → b = a + 3)
      j₁ jw (hcw.trans hc1.symm) hjw_ne
  obtain ⟨j₂, hf1, hj12⟩ := step_cyc (.inl 1) (.inl j₁) (by decide) (by decide)
    (hf2 ▸ f.map_rel_iff.mpr (by decide : treeS82.Adj (.inl 1) (.inl 2)))
  obtain ⟨j₃, hf0, hj23⟩ := step_cyc (.inl 0) (.inl j₂) (by decide) (by decide)
    (hf1 ▸ f.map_rel_iff.mpr (by decide : treeS82.Adj (.inl 0) (.inl 1)))
  have hj3_ne : j₃ ≠ j₁ := fun heq ↦
    (f.injective.ne (by decide : (.inl 0 : Fin 8 ⊕ Fin 2) ≠ .inl 2)) (hf0.trans (heq ▸ hf2.symm))
  have hadj_3w : jw = j₃ + 1 ∨ j₃ = jw + 1 := by
    rw [hjw_eq]; rcases zmod6_adj_step j₁ j₂ hj12 with rfl | rfl
    · rcases zmod6_adj_step (j₁ + 1) j₃ hj23 with rfl | rfl
      exacts [Or.inl (by ring), False.elim (hj3_ne (by ring))]
    · rcases zmod6_adj_step (j₁ - 1) j₃ hj23 with rfl | rfl
      exacts [False.elim (hj3_ne (by ring)),
        Or.inr ((by decide : ∀ x : ZMod 6, x - 1 - 1 = x + 3 + 1) j₁)]
  exact (by decide : ¬ treeS82.Adj (.inl 0) (.inr 0))
    (f.map_rel_iff.mp (by rw [hf0, hfw]; exact ⟨rfl, hadj_3w⟩))

/-- For every `s : ℕ`, the host graph `hostH4 s` is $S_8^{(2)}$-free. -/
theorem not_isIndContained_treeS82_hostH4 (s : ℕ) : ¬ (treeS82 ⊴ hostH4 s) := by
  rintro ⟨f⟩
  let P : pathGraph 8 ↪g hostH4 s := f.comp ⟨⟨Sum.inl, Sum.inl_injective⟩, treeS82_adj_inl_inl⟩
  have hex_apex : ∃ k : Fin 8, P k = .inr () := by
    by_contra hno; push Not at hno
    obtain ⟨i₀, hseg⟩ := hostH4_segment_same_gadget P (by decide : 0 ≤ 7) (by decide)
      fun m hm _ _ ↦ hno ⟨m, hm⟩
    exact not_six_verts_in_p10_block i₀ P 0 (by decide)
      fun t ↦ Or.inr (hseg (0 + t.1) (by omega) (by omega) (by omega))
  obtain ⟨k, hk⟩ := hex_apex
  have hk_ne (m : Fin 8) (hm : m ≠ k) : P m ≠ .inr () := fun h ↦ hm (P.injective (h.trans hk.symm))
  have hk_lt_five : k.1 < 5 := by
    by_contra hge; push Not at hge
    obtain ⟨i₀, hseg⟩ := hostH4_segment_same_gadget P (by omega : 0 ≤ k.1 - 1) (by omega)
      fun m hm _ hmr ↦ hk_ne ⟨m, hm⟩ (Fin.ne_of_val_ne (by dsimp; omega))
    refine not_six_verts_in_p10_block i₀ P 0 (by decide) fun t ↦ ?_
    rcases lt_or_eq_of_le (by omega : t.1 ≤ k.1) with hlt | heq
    · exact Or.inr (hseg (0 + t.1) (by omega) (by omega) (by omega))
    · have ht_eq : (⟨0 + t.1, by omega⟩ : Fin 8) = k := Fin.ext (by dsimp; omega)
      exact Or.inl ((congrArg P ht_eq).trans hk)
  have hk_gt_two : 2 < k.1 := by
    by_contra hle; push Not at hle
    obtain ⟨i₀, hseg⟩ := hostH4_segment_same_gadget P (by omega : k.1 + 1 ≤ 7) (by decide)
      fun m hm hlm _ ↦ hk_ne ⟨m, hm⟩ (Fin.ne_of_val_ne (by dsimp; omega))
    refine not_six_verts_in_p10_block i₀ P 2 (by decide) fun t ↦ ?_
    rcases eq_or_lt_of_le (by omega : k.1 ≤ 2 + t.1) with heq | hgt
    · have ht_eq : (⟨2 + t.1, by omega⟩ : Fin 8) = k := Fin.ext heq.symm
      exact Or.inl ((congrArg P ht_eq).trans hk)
    · exact Or.inr (hseg (2 + t.1) (by omega) (by omega) (by omega))
  have hk_34 : k = 3 ∨ k = 4 := by fin_cases k <;> simp_all
  rcases hk_34 with rfl | rfl
  exacts [not_treeS82_hostH4_apex_four (f.comp treeS82RevIso.toEmbedding) hk,
    not_treeS82_hostH4_apex_four f hk]

/-- Exclusion of $S_8^{(2)}$ as an induced subgraph of `hostH4 s` (in particular for `s ≥ 3`). -/
theorem lem_nec_H4_1 (s : ℕ) : ¬ (treeS82 ⊴ hostH4 s) :=
  not_isIndContained_treeS82_hostH4 s

end HostH4

end Papers.arxiv_2404_10996
