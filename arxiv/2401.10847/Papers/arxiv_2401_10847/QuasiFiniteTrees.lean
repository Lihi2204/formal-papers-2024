module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Trees and Forbidden Families for Quasi-Finite Realizability

This module constructs, for every integer `r ≥ 1`, the canonical `r`-vertex tree `qfTree r`
and the finite family of connected graphs `qfFamily r` under standard Lean axioms.

For small `r ∈ {1, 2, 3, 4, 5, 7}`, `qfTree r` is `pathGraph r`, and `qfFamily r` collects all
single-edge extensions of `qfTree r` and of `qfTree r ⊕g qfTree r`. For `r ∈ {6} ∪ ℤ_{≥ 8}`,
`qfTree r` is a double star (even `r`) or a 3-spine tree with `2`, `1`, and `r - 6` leaves
(odd `r`), `InQfPrime r` is the local-degree graph class forcing `qfTree r` or a minimal
extension, and `qfFamily r` is the family of minimal connected graphs in `InQfPrime r` not
isomorphic to `qfTree r`.

## Main declarations

- `Papers.arxiv_2401_10847.qfTree`, `Papers.arxiv_2401_10847.isTree_qfTree`.
- `Papers.arxiv_2401_10847.InQfPrime` (+ `_def`, `_iff`, `inQfPrime_iff_of_iso`,
  `InQfPrime.mono`, `inQfPrime_iff_forall_connectedComponent`, `inQfPrime_qfTree`,
  `nonempty_iso_qfTree_of_isContained_inQfPrime`,
  `isEmpty_or_iso_qfTree_of_isContained_inQfPrime`).
- `Papers.arxiv_2401_10847.qfFamily` (+ `_def`, `mem_qfFamily_large_iff`,
  `mem_qfFamily_small_iff`).
- `Papers.arxiv_2401_10847.exists_subset_connected_inQfPrime_card_le`.
- `Papers.arxiv_2401_10847.card_le_two_mul_of_mem_qfFamily`.
- `Papers.arxiv_2401_10847.finite_qfFamily`,
  `Papers.arxiv_2401_10847.connected_of_mem_qfFamily`,
  `Papers.arxiv_2401_10847.ne_bot_of_mem_qfFamily`,
  `Papers.arxiv_2401_10847.familyFree_qfFamily_qfTree`,
  `Papers.arxiv_2401_10847.not_familyFree_qfFamily_qfTree_sup_edge`,
  `Papers.arxiv_2401_10847.not_familyFree_qfFamily_two_qfTree_sup_edge`.
- `Papers.arxiv_2401_10847.exists_mem_qfFamily_isContained_of_inQfPrime_not_iso`,
  `Papers.arxiv_2401_10847.inQfPrime_of_mem_qfFamily`,
  `Papers.arxiv_2401_10847.two_mul_le_of_mem_qfFamily_small_isAcyclic`,
  `Papers.arxiv_2401_10847.card_eq_two_mul_of_mem_qfFamily_small_isAcyclic`.

## Source correspondence

- `main.tex` (`arXiv:2401.10847`), Theorem `\label{quasfinfam}`
  part 2 prerequisites:
  - Canonical trees and local-degree classes (lines 1170–1273): `qfTree`, `isTree_qfTree`,
    `InQfPrime`, `qfFamily`.
  - Claim 4 (lines 1255–1268): `exists_subset_connected_inQfPrime_card_le`.
  - Claim 5 (lines 1270–1272): `card_le_two_mul_of_mem_qfFamily`.
  - Properties 2–5 (lines 1172–1177, 1270–1273): `finite_qfFamily`, `connected_of_mem_qfFamily`,
    `familyFree_qfFamily_qfTree`, `not_familyFree_qfFamily_qfTree_sup_edge`,
    `not_familyFree_qfFamily_two_qfTree_sup_edge`.
  - Claim 7 prerequisites (lines 1370–1376):
    `exists_mem_qfFamily_isContained_of_inQfPrime_not_iso`, `inQfPrime_of_mem_qfFamily`,
    `nonempty_iso_qfTree_of_isContained_inQfPrime`,
    `two_mul_le_of_mem_qfFamily_small_isAcyclic`,
    `card_eq_two_mul_of_mem_qfFamily_small_isAcyclic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open SimpleGraph

/-! ### Canonical Tree `qfTree` -/

section CanonicalTree

/-- The canonical `r`-vertex tree `T_r` on `Fin r`: `pathGraph r` for `r ∈ {1, 2, 3, 4, 5, 7}`,
double star for even `r ∈ {6} ∪ ℤ_{≥ 8}`, and 3-spine `0 - 1 - 2` with `2, 1, r - 6` leaves for
odd `r ≥ 9`. -/
def qfTree (r : ℕ) : SimpleGraph (Fin r) :=
  if r = 6 ∨ 8 ≤ r then
    if r % 2 = 0 then
      { Adj u v :=
          ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ r / 2) ∨
            (u.val = 1 ∧ 2 ≤ r / 2 ∧ r / 2 < v.val)) ∨
          ((v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ r / 2) ∨
            (v.val = 1 ∧ 2 ≤ r / 2 ∧ r / 2 < u.val))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with (⟨_, _, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> omega⟩ }
    else
      { Adj u v :=
          ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 3 ∨ v.val = 4)) ∨
            (u.val = 1 ∧ (v.val = 2 ∨ v.val = 5)) ∨ (u.val = 2 ∧ 6 ≤ v.val)) ∨
          ((v.val = 0 ∧ (u.val = 1 ∨ u.val = 3 ∨ u.val = 4)) ∨
            (v.val = 1 ∧ (u.val = 2 ∨ u.val = 5)) ∨ (v.val = 2 ∧ 6 ≤ u.val))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega⟩ }
  else SimpleGraph.pathGraph r

/-- On small `r ∉ {6} ∪ ℤ_{≥ 8}`, `qfTree r` equals `SimpleGraph.pathGraph r`. -/
theorem qfTree_small_eq {r : ℕ} (hr : ¬ (r = 6 ∨ 8 ≤ r)) :
    qfTree r = SimpleGraph.pathGraph r := by simp [qfTree, hr]

/-- Adjacency characterization of `qfTree r` for even `r ∈ {6} ∪ ℤ_{≥ 8}`. -/
theorem qfTree_even_adj {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (he : Even r) {u v : Fin r} :
    (qfTree r).Adj u v ↔
      (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ r / 2) ∨ (u.val = 1 ∧ r / 2 < v.val) ∨
      (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ r / 2) ∨ (v.val = 1 ∧ r / 2 < u.val) := by
  have hmod : r % 2 = 0 := Nat.even_iff.mp he
  have hhalf : 2 ≤ r / 2 := by omega
  simp only [qfTree, hr, ↓reduceIte, hmod, or_assoc, hhalf, true_and]

/-- Adjacency characterization of `qfTree r` for odd `r ∈ {6} ∪ ℤ_{≥ 8}` (i.e. `r ≥ 9` odd). -/
theorem qfTree_odd_adj {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r) {u v : Fin r} :
    (qfTree r).Adj u v ↔
      (u.val = 0 ∧ (v.val = 1 ∨ v.val = 3 ∨ v.val = 4)) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 5)) ∨ (u.val = 2 ∧ 6 ≤ v.val) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 3 ∨ u.val = 4)) ∨
      (v.val = 1 ∧ (u.val = 2 ∨ u.val = 5)) ∨ (v.val = 2 ∧ 6 ≤ u.val) := by
  have hmod : r % 2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  simp only [qfTree, hr, ↓reduceIte, hmod, or_assoc]

private lemma isTree_of_parent {r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph (Fin r))
    (parent : Fin r → Fin r) (hlt : ∀ v : Fin r, v.val ≠ 0 → (parent v).val < v.val)
    (hadj : ∀ u v : Fin r, G.Adj u v ↔
      (u.val ≠ 0 ∧ parent u = v) ∨ (v.val ≠ 0 ∧ parent v = u)) : G.IsTree := by
  have hreach0 : ∀ n : ℕ, ∀ v : Fin r, v.val = n → G.Reachable ⟨0, hr⟩ v := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hvn
      by_cases hv0 : v.val = 0
      · have : v = ⟨0, hr⟩ := Fin.ext hv0; subst this; exact Reachable.refl _
      · exact (ih (parent v).val (hvn ▸ hlt v hv0) (parent v) rfl).trans
          ((hadj (parent v) v).mpr (Or.inr ⟨hv0, rfl⟩)).reachable
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hconn : G.Connected := ⟨fun u v ↦ (hreach0 u.val u rfl).symm.trans (hreach0 v.val v rfl)⟩
  let e : {v : Fin r // v.val ≠ 0} ≃ G.edgeSet :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨s(parent v, v), (hadj (parent v) v).mpr (Or.inr ⟨hv, rfl⟩)⟩
      invFun := fun ⟨x, hx⟩ ↦ x.fromRelNdrec (sym := G.symm) hx
        (fun u v h ↦ ⟨max u v, fun h0 ↦ by
          have hu0 : u.val = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Fin.val_le_of_le (le_max_left _ _))
          have hv0 : v.val = 0 := Nat.eq_zero_of_le_zero (h0 ▸ Fin.val_le_of_le (le_max_right _ _))
          exact G.ne_of_adj h (Fin.ext (hu0.trans hv0.symm))⟩)
        (fun _ _ _ ↦ Subtype.ext (max_comm _ _))
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (max_eq_right (Fin.le_def.mpr (hlt v hv).le))
      right_inv := fun ⟨x, hx⟩ ↦ by
        induction x using Sym2.ind with | _ u v =>
        apply Subtype.ext; rcases (hadj u v).mp hx with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
        · change s(parent (max u (parent u)), max u (parent u)) = s(u, parent u)
          rw [max_eq_left (Fin.le_def.mpr (hlt u hu).le)]; exact Sym2.eq_swap
        · change s(parent (max (parent v) v), max (parent v) v) = s(parent v, v)
          rw [max_eq_right (Fin.le_def.mpr (hlt v hv).le)] }
  let eFin : {v : Fin r // v.val ≠ 0} ≃ Fin (r - 1) :=
    { toFun := fun ⟨v, _⟩ ↦ ⟨v.val - 1, by omega⟩
      invFun := fun k ↦ ⟨⟨k.val + 1, by omega⟩, by simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun k ↦ Fin.ext (by simp) }
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (Fin r) := by
    rw [← Nat.card_congr e, Nat.card_congr eFin, Nat.card_fin, Nat.card_fin]; omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-- For every integer `r ≥ 1`, `qfTree r` is a tree. -/
theorem isTree_qfTree {r : ℕ} (hr : 1 ≤ r) : (qfTree r).IsTree := by
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · rcases Nat.even_or_odd r with he | ho
    · let parent : Fin r → Fin r := fun v ↦ if v.val ≤ r / 2 then ⟨0, hr⟩ else ⟨1, by omega⟩
      refine isTree_of_parent hr (qfTree r) parent (fun v hv ↦ ?_) (fun u v ↦ ?_)
      · dsimp [parent]; split_ifs <;> dsimp <;> omega
      · rw [qfTree_even_adj h68 he]; constructor
        · rintro (⟨h1, _, h3⟩ | ⟨h1, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, h3⟩)
          · refine Or.inr ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; simp [h3, h1]
          · refine Or.inr ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; split_ifs <;> dsimp <;> omega
          · refine Or.inl ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; simp [h3, h1]
          · refine Or.inl ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; split_ifs <;> dsimp <;> omega
        · rintro (⟨hu, hpu⟩ | ⟨hv, hpv⟩)
          · have hpu' : (parent u).val = v.val := congrArg Fin.val hpu
            dsimp [parent] at hpu'; split_ifs at hpu' with h <;> dsimp at hpu'
            · exact Or.inr (Or.inr (Or.inl ⟨hpu'.symm, by omega, h⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hpu'.symm, by omega⟩))
          · have hpv' : (parent v).val = u.val := congrArg Fin.val hpv
            dsimp [parent] at hpv'; split_ifs at hpv' with h <;> dsimp at hpv'
            · exact Or.inl ⟨hpv'.symm, by omega, h⟩
            · exact Or.inr (Or.inl ⟨hpv'.symm, by omega⟩)
    · let parent : Fin r → Fin r := fun v ↦
        if v.val ≤ 1 then ⟨0, hr⟩ else if v.val = 2 then ⟨1, by omega⟩
        else if v.val ≤ 4 then ⟨0, hr⟩ else if v.val = 5 then ⟨1, by omega⟩ else ⟨2, by omega⟩
      refine isTree_of_parent hr (qfTree r) parent (fun v hv ↦ ?_) (fun u v ↦ ?_)
      · dsimp [parent]; split_ifs <;> dsimp <;> omega
      · rw [qfTree_odd_adj h68 ho]; constructor
        · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, _⟩ | ⟨hv, hu⟩ | ⟨hv, hu⟩ | ⟨hv, _⟩)
          · refine Or.inr ⟨by omega, Fin.ext ?_⟩
            dsimp [parent]; rcases hv with h | h | h <;> simp [h, hu]
          · refine Or.inr ⟨by omega, Fin.ext ?_⟩
            dsimp [parent]; rcases hv with h | h <;> simp [h, hu]
          · refine Or.inr ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; split_ifs <;> dsimp <;> omega
          · refine Or.inl ⟨by omega, Fin.ext ?_⟩
            dsimp [parent]; rcases hu with h | h | h <;> simp [h, hv]
          · refine Or.inl ⟨by omega, Fin.ext ?_⟩
            dsimp [parent]; rcases hu with h | h <;> simp [h, hv]
          · refine Or.inl ⟨by omega, Fin.ext ?_⟩; dsimp [parent]; split_ifs <;> dsimp <;> omega
        · rintro (⟨hu, hpu⟩ | ⟨hv, hpv⟩)
          · have hpu' : (parent u).val = v.val := congrArg Fin.val hpu
            dsimp [parent] at hpu'; split_ifs at hpu' <;> dsimp at hpu' <;> first
              | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpu'.symm, by omega⟩)))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpu'.symm, by omega⟩))))
              | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hpu'.symm, by omega⟩))))
          · have hpv' : (parent v).val = u.val := congrArg Fin.val hpv
            dsimp [parent] at hpv'; split_ifs at hpv' <;> dsimp at hpv' <;> first
              | exact Or.inl ⟨hpv'.symm, by omega⟩
              | exact Or.inr (Or.inl ⟨hpv'.symm, by omega⟩)
              | exact Or.inr (Or.inr (Or.inl ⟨hpv'.symm, by omega⟩))
  · rw [qfTree_small_eq h68]; exact SimpleGraph.isTree_pathGraph.mpr (by omega)

end CanonicalTree

/-! ### Local Degree Class `InQfPrime` -/

section InQfPrime

/-- The local-degree graph property `InQfPrime r G` for `r ∈ {6} ∪ ℤ_{≥ 8}`: for even `r`, every
vertex is adjacent to a vertex of degree at least `r / 2`; for odd `r`, every vertex is either
adjacent to a vertex of degree at least `r - 5` or starts a path of two vertices distinct from it
each of degree at least `3`. -/
def InQfPrime (r : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  if Even r then ∀ v : V, ∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r / 2 ∧ ∀ x ∈ S, G.Adj u x
  else ∀ v : V,
    (∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r - 5 ∧ ∀ x ∈ S, G.Adj u x) ∨
    (∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧
      (∃ S₁ : Finset V, S₁.card = 3 ∧ ∀ x ∈ S₁, G.Adj u x) ∧
      (∃ S₂ : Finset V, S₂.card = 3 ∧ ∀ x ∈ S₂, G.Adj w x))

/-- Definitional unfolding of `InQfPrime`. -/
theorem inQfPrime_def (r : ℕ) {V : Type*} (G : SimpleGraph V) :
    InQfPrime r G =
      if Even r then
        ∀ v : V, ∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r / 2 ∧ ∀ x ∈ S, G.Adj u x
      else ∀ v : V,
        (∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r - 5 ∧ ∀ x ∈ S, G.Adj u x) ∨
        (∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧
          (∃ S₁ : Finset V, S₁.card = 3 ∧ ∀ x ∈ S₁, G.Adj u x) ∧
          (∃ S₂ : Finset V, S₂.card = 3 ∧ ∀ x ∈ S₂, G.Adj w x)) := rfl

/-- Logical characterization of `InQfPrime`. -/
theorem inQfPrime_iff {r : ℕ} {V : Type*} {G : SimpleGraph V} :
    InQfPrime r G ↔
      if Even r then
        ∀ v : V, ∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r / 2 ∧ ∀ x ∈ S, G.Adj u x
      else ∀ v : V,
        (∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r - 5 ∧ ∀ x ∈ S, G.Adj u x) ∨
        (∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧
          (∃ S₁ : Finset V, S₁.card = 3 ∧ ∀ x ∈ S₁, G.Adj u x) ∧
          (∃ S₂ : Finset V, S₂.card = 3 ∧ ∀ x ∈ S₂, G.Adj w x)) := Iff.rfl

/-- Characterization of `InQfPrime r` when `r` is even. -/
theorem inQfPrime_even_iff {r : ℕ} (he : Even r) {V : Type*} {G : SimpleGraph V} :
    InQfPrime r G ↔
      ∀ v : V, ∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r / 2 ∧ ∀ x ∈ S, G.Adj u x := by
  simp [inQfPrime_iff, he]

/-- Characterization of `InQfPrime r` when `r` is odd. -/
theorem inQfPrime_odd_iff {r : ℕ} (ho : Odd r) {V : Type*} {G : SimpleGraph V} :
    InQfPrime r G ↔
      ∀ v : V,
        (∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r - 5 ∧ ∀ x ∈ S, G.Adj u x) ∨
        (∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧
          (∃ S₁ : Finset V, S₁.card = 3 ∧ ∀ x ∈ S₁, G.Adj u x) ∧
          (∃ S₂ : Finset V, S₂.card = 3 ∧ ∀ x ∈ S₂, G.Adj w x)) := by
  have hne : ¬ Even r := Nat.not_even_iff_odd.mpr ho; simp [inQfPrime_iff, hne]

private def InQfPrimeAt (r : ℕ) {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  if Even r then ∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r / 2 ∧ ∀ x ∈ S, G.Adj u x
  else (∃ u : V, G.Adj v u ∧ ∃ S : Finset V, S.card = r - 5 ∧ ∀ x ∈ S, G.Adj u x) ∨
    (∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ w ≠ v ∧
      (∃ S₁ : Finset V, S₁.card = 3 ∧ ∀ x ∈ S₁, G.Adj u x) ∧
      (∃ S₂ : Finset V, S₂.card = 3 ∧ ∀ x ∈ S₂, G.Adj w x))

private lemma inQfPrime_iff_forall_at {r : ℕ} {V : Type*} {G : SimpleGraph V} :
    InQfPrime r G ↔ ∀ v : V, InQfPrimeAt r G v := by
  by_cases he : Even r <;> simp [inQfPrime_def, InQfPrimeAt, he]

private lemma inQfPrimeAt_map {r : ℕ} {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) (hf : Function.Injective f) {v : V₁} (hv : InQfPrimeAt r G₁ v) :
    InQfPrimeAt r G₂ (f v) := by
  by_cases he : Even r <;> simp only [InQfPrimeAt, he, ↓reduceIte] at hv ⊢
  · obtain ⟨u, hvu, S, hSc, hSa⟩ := hv
    refine ⟨f u, f.map_rel hvu, S.map ⟨f, hf⟩, by simpa using hSc, fun y hy ↦ ?_⟩
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact f.map_rel (hSa x hx)
  · rcases hv with ⟨u, hvu, S, hSc, hSa⟩ | ⟨u, w, hvu, huw, hne, ⟨A, ha, hA⟩, ⟨B, hb, hB⟩⟩
    · refine Or.inl ⟨f u, f.map_rel hvu, S.map ⟨f, hf⟩, by simpa using hSc, fun y hy ↦ ?_⟩
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact f.map_rel (hSa x hx)
    · refine Or.inr ⟨f u, f w, f.map_rel hvu, f.map_rel huw, fun h ↦ hne (hf h),
        ⟨A.map ⟨f, hf⟩, by simpa using ha, fun y hy ↦ ?_⟩,
        ⟨B.map ⟨f, hf⟩, by simpa using hb, fun y hy ↦ ?_⟩⟩ <;>
      · rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩; exact f.map_rel (by solve_by_elim)

private lemma inQfPrime_of_hom {r : ℕ} {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : G₁ →g G₂) (hf_inj : Function.Injective f) (hf_surj : Function.Surjective f)
    (hG₁ : InQfPrime r G₁) : InQfPrime r G₂ := by
  rw [inQfPrime_iff_forall_at] at hG₁ ⊢
  intro v₂; obtain ⟨v₁, rfl⟩ := hf_surj v₂; exact inQfPrimeAt_map f hf_inj (hG₁ v₁)

/-- Graph isomorphisms preserve `InQfPrime`. -/
theorem inQfPrime_iff_of_iso {r : ℕ} {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : InQfPrime r G₁ ↔ InQfPrime r G₂ :=
  ⟨inQfPrime_of_hom e.toHom e.injective e.surjective,
    inQfPrime_of_hom e.symm.toHom e.symm.injective e.symm.surjective⟩

/-- Adding edges preserves `InQfPrime`. -/
theorem InQfPrime.mono {r : ℕ} {V : Type*} {G₁ G₂ : SimpleGraph V}
    (hG₁ : InQfPrime r G₁) (hle : G₁ ≤ G₂) : InQfPrime r G₂ :=
  inQfPrime_of_hom (Hom.ofLE hle) Function.injective_id Function.surjective_id hG₁

private lemma inQfPrime_sum {r : ℕ} {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : InQfPrime r G₁) (h₂ : InQfPrime r G₂) : InQfPrime r (G₁ ⊕g G₂) := by
  rw [inQfPrime_iff_forall_at] at h₁ h₂ ⊢
  rintro (v | v)
  · exact inQfPrimeAt_map Embedding.sumInl.toHom Sum.inl_injective (h₁ v)
  · exact inQfPrimeAt_map Embedding.sumInr.toHom Sum.inr_injective (h₂ v)

private lemma lift_finset_to_comp {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent)
    {u : V} (hu : u ∈ C.supp) {S : Finset V} (hS : ∀ x ∈ S, G.Adj u x) :
    ∃ S' : Finset C, S'.card = S.card ∧ ∀ y ∈ S', C.toSimpleGraph.Adj ⟨u, hu⟩ y := by
  have hmem : ∀ x ∈ S, x ∈ C.supp := fun x hx ↦ C.mem_supp_of_adj_mem_supp hu (hS x hx)
  let emb : ↥S ↪ ↥C :=
    ⟨fun x ↦ ⟨x.1, hmem x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥C → V) h)⟩
  refine ⟨S.attach.map emb, by simp, fun y hy ↦ ?_⟩
  rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩; exact hS x.1 x.2

/-- A graph satisfies `InQfPrime r` if and only if each of its connected components does. -/
theorem inQfPrime_iff_forall_connectedComponent {r : ℕ} {V : Type*} {G : SimpleGraph V} :
    InQfPrime r G ↔ ∀ C : G.ConnectedComponent, InQfPrime r C.toSimpleGraph := by
  constructor
  · intro hG C; rw [inQfPrime_iff_forall_at] at hG ⊢; rintro ⟨v, hv⟩
    by_cases he : Even r <;> have hv' := hG v <;> simp only [InQfPrimeAt, he, ↓reduceIte] at hv' ⊢
    · obtain ⟨u, hvu, S, hSc, hSa⟩ := hv'
      have hu : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hvu
      obtain ⟨S', hS'c, hS'a⟩ := lift_finset_to_comp C hu hSa
      exact ⟨⟨u, hu⟩, hvu, S', hS'c.trans hSc, hS'a⟩
    · rcases hv' with ⟨u, hvu, S, hSc, hSa⟩ | ⟨u, w, hvu, huw, hne, ⟨A, ha, hA⟩, ⟨B, hb, hB⟩⟩
      · have hu : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hvu
        obtain ⟨S', hS'c, hS'a⟩ := lift_finset_to_comp C hu hSa
        exact Or.inl ⟨⟨u, hu⟩, hvu, S', hS'c.trans hSc, hS'a⟩
      · have hu : u ∈ C.supp := C.mem_supp_of_adj_mem_supp hv hvu
        have hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huw
        obtain ⟨A', hA'c, hA'a⟩ := lift_finset_to_comp C hu hA
        obtain ⟨B', hB'c, hB'a⟩ := lift_finset_to_comp C hw hB
        exact Or.inr ⟨⟨u, hu⟩, ⟨w, hw⟩, hvu, huw, fun h ↦ hne (congrArg Subtype.val h),
          ⟨A', hA'c.trans ha, hA'a⟩, ⟨B', hB'c.trans hb, hB'a⟩⟩
  · intro hC; rw [inQfPrime_iff_forall_at]; intro v
    exact inQfPrimeAt_map (G.connectedComponentMk v).toSimpleGraph_hom Subtype.val_injective
      ((inQfPrime_iff_forall_at.mp (hC (G.connectedComponentMk v))) ⟨v, rfl⟩)

private lemma inQfPrime_induce_union {r : ℕ} {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h1 : InQfPrime r (G.induce S₁)) (h2 : InQfPrime r (G.induce S₂)) :
    InQfPrime r (G.induce (S₁ ∪ S₂)) := by
  rw [inQfPrime_iff_forall_at] at h1 h2 ⊢
  rintro ⟨v, hv1 | hv2⟩
  · exact inQfPrimeAt_map (G.induceHomOfLE Set.subset_union_left).toHom
      (Set.inclusion_injective Set.subset_union_left) (h1 ⟨v, hv1⟩)
  · exact inQfPrimeAt_map (G.induceHomOfLE Set.subset_union_right).toHom
      (Set.inclusion_injective Set.subset_union_right) (h2 ⟨v, hv2⟩)

private lemma card_neighborFinset_eq_of_bij {r k : ℕ} [DecidableRel (qfTree r).Adj]
    (z : Fin r) (f : Fin k → Fin r) (hinj : Function.Injective f)
    (hmem : ∀ i, (qfTree r).Adj z (f i)) (hsurj : ∀ x, (qfTree r).Adj z x → ∃ i, f i = x) :
    ((qfTree r).neighborFinset z).card = k := by
  classical
  have heq : (qfTree r).neighborFinset z = Finset.univ.map ⟨f, hinj⟩ := by
    ext x; simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨hsurj x, fun ⟨i, hi⟩ ↦ hi ▸ hmem i⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_neighborFinset_even_zero {r : ℕ} [DecidableRel (qfTree r).Adj]
    (hr : r = 6 ∨ 8 ≤ r) (he : Even r) :
    ((qfTree r).neighborFinset ⟨0, by omega⟩).card = r / 2 := by
  have he2 : r = 2 * (r / 2) := by rcases he with ⟨k, rfl⟩; omega
  refine card_neighborFinset_eq_of_bij ⟨0, by omega⟩
    (fun i ↦ ⟨i.val + 1, by have := i.isLt; omega⟩)
    (fun _ _ h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
    (fun i ↦ (qfTree_even_adj hr he).mpr (Or.inl ⟨rfl, by simp, by have := i.isLt; dsimp; omega⟩))
    (fun x hx ↦ ?_)
  rw [qfTree_even_adj hr he] at hx; dsimp at hx
  rcases hx with (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩)
  · exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  all_goals omega

private lemma card_neighborFinset_even_one {r : ℕ} [DecidableRel (qfTree r).Adj]
    (hr : r = 6 ∨ 8 ≤ r) (he : Even r) :
    ((qfTree r).neighborFinset ⟨1, by omega⟩).card = r / 2 := by
  have he2 : r = 2 * (r / 2) := by rcases he with ⟨k, rfl⟩; omega
  refine card_neighborFinset_eq_of_bij ⟨1, by omega⟩
    (fun i ↦ if i.val = 0 then ⟨0, by omega⟩ else ⟨r / 2 + i.val, by have := i.isLt; omega⟩)
    (fun i j h ↦ Fin.ext (by
      have hi := i.isLt; have hj := j.isLt
      have h' := congrArg Fin.val h; dsimp at h'; split_ifs at h' <;> dsimp at h' <;> omega))
    (fun i ↦ by
      rw [qfTree_even_adj hr he]; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega, by omega⟩))
      · simp only [hi, ↓reduceIte]; exact Or.inr (Or.inl ⟨trivial, by omega⟩))
    (fun x hx ↦ ?_)
  rw [qfTree_even_adj hr he] at hx; dsimp at hx
  rcases hx with (⟨_, _⟩ | ⟨_, _⟩ | ⟨hx0, _, _⟩ | ⟨_, _⟩)
  · omega
  · refine ⟨⟨x.val - r / 2, by omega⟩, Fin.ext ?_⟩; have hne : x.val - r / 2 ≠ 0 := by omega
    simp [hne]; omega
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [hx0])⟩
  · omega

private lemma card_neighborFinset_odd_zero {r : ℕ} [DecidableRel (qfTree r).Adj]
    (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r) : ((qfTree r).neighborFinset ⟨0, by omega⟩).card = 3 := by
  have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
  have heq : (qfTree r).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} := by
    ext x; rw [mem_neighborFinset, qfTree_odd_adj hr ho]; dsimp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; constructor
    · rintro (⟨_, h | h | h⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · rintro (h | h | h) <;> exact Or.inl ⟨trivial, by omega⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

private lemma card_neighborFinset_odd_one {r : ℕ} [DecidableRel (qfTree r).Adj]
    (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r) : ((qfTree r).neighborFinset ⟨1, by omega⟩).card = 3 := by
  have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
  have heq : (qfTree r).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩} := by
    ext x; rw [mem_neighborFinset, qfTree_odd_adj hr ho]; dsimp
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; constructor
    · rintro (⟨_, _⟩ | ⟨_, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · rintro (h | h | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, Or.inl trivial⟩)))
      · exact Or.inr (Or.inl ⟨trivial, Or.inl h⟩)
      · exact Or.inr (Or.inl ⟨trivial, Or.inr h⟩)
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]

private lemma card_neighborFinset_odd_two {r : ℕ} [DecidableRel (qfTree r).Adj]
    (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r) :
    ((qfTree r).neighborFinset ⟨2, by omega⟩).card = r - 5 := by
  have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
  refine card_neighborFinset_eq_of_bij ⟨2, by omega⟩
    (fun i ↦ if i.val = 0 then ⟨1, by omega⟩ else ⟨i.val + 5, by have := i.isLt; omega⟩)
    (fun i j h ↦ Fin.ext (by
      have hi := i.isLt; have hj := j.isLt
      have h' := congrArg Fin.val h; dsimp at h'; split_ifs at h' <;> dsimp at h' <;> omega))
    (fun i ↦ by
      rw [qfTree_odd_adj hr ho]; by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, Or.inl trivial⟩))))
      · simp only [hi, ↓reduceIte]; exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)))
    (fun x hx ↦ ?_)
  rw [qfTree_odd_adj hr ho] at hx; dsimp at hx
  rcases hx with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hx1, _⟩ | ⟨_, _⟩)
  · omega
  · omega
  · refine ⟨⟨x.val - 5, by omega⟩, Fin.ext ?_⟩; have hne : x.val - 5 ≠ 0 := by omega
    simp [hne]; omega
  · omega
  · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [hx1])⟩
  · omega

/-- For every `r ∈ {6} ∪ ℤ_{≥ 8}`, the canonical tree `qfTree r` satisfies `InQfPrime r`. -/
theorem inQfPrime_qfTree {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) : InQfPrime r (qfTree r) := by
  classical
  rcases Nat.even_or_odd r with he | ho
  · rw [inQfPrime_even_iff he]; intro v
    let v0 : Fin r := ⟨0, by omega⟩; let v1 : Fin r := ⟨1, by omega⟩
    by_cases hv : v.val = 0
    · exact ⟨v1, (qfTree_even_adj hr he).mpr (Or.inl ⟨hv, by simp [v1], by simp [v1]; omega⟩),
        (qfTree r).neighborFinset v1, card_neighborFinset_even_one hr he,
        fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
    · by_cases hvle : v.val ≤ r / 2
      · exact ⟨v0, (qfTree_even_adj hr he).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hvle⟩))),
          (qfTree r).neighborFinset v0, card_neighborFinset_even_zero hr he,
          fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
      · exact ⟨v1, (qfTree_even_adj hr he).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))),
          (qfTree r).neighborFinset v1, card_neighborFinset_even_one hr he,
          fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
  · have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
    let v0 : Fin r := ⟨0, by omega⟩
    let v1 : Fin r := ⟨1, by omega⟩
    let v2 : Fin r := ⟨2, by omega⟩
    rw [inQfPrime_odd_iff ho]; intro v
    have h01 : (qfTree r).Adj v0 v1 := (qfTree_odd_adj hr ho).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    have h12 : (qfTree r).Adj v1 v2 :=
      (qfTree_odd_adj hr ho).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hS0 : ∃ S : Finset (Fin r), S.card = 3 ∧ ∀ x ∈ S, (qfTree r).Adj v0 x :=
      ⟨(qfTree r).neighborFinset v0, card_neighborFinset_odd_zero hr ho,
        fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
    have hS1 : ∃ S : Finset (Fin r), S.card = 3 ∧ ∀ x ∈ S, (qfTree r).Adj v1 x :=
      ⟨(qfTree r).neighborFinset v1, card_neighborFinset_odd_one hr ho,
        fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
    have hS2 : ∃ S : Finset (Fin r), S.card = r - 5 ∧ ∀ x ∈ S, (qfTree r).Adj v2 x :=
      ⟨(qfTree r).neighborFinset v2, card_neighborFinset_odd_two hr ho,
        fun _ hx ↦ (mem_neighborFinset _ _ _).mp hx⟩
    obtain ⟨S2_3, hS2_3sub, hS2_3card⟩ := Finset.exists_subset_card_eq (show
      3 ≤ ((qfTree r).neighborFinset v2).card by rw [card_neighborFinset_odd_two hr ho]; omega)
    have hS2_3 : ∃ S : Finset (Fin r), S.card = 3 ∧ ∀ x ∈ S, (qfTree r).Adj v2 x :=
      ⟨S2_3, hS2_3card, fun _ hx ↦ (mem_neighborFinset _ _ _).mp (hS2_3sub hx)⟩
    by_cases hv0 : v.val = 0
    · exact Or.inr ⟨v1, v2, (qfTree_odd_adj hr ho).mpr (Or.inl ⟨hv0, Or.inl rfl⟩),
        h12, by simp [Fin.ext_iff, v2, hv0], hS1, hS2_3⟩
    · by_cases hv1 : v.val = 1
      · exact Or.inl ⟨v2, (qfTree_odd_adj hr ho).mpr (Or.inr (Or.inl ⟨hv1, Or.inl rfl⟩)), hS2⟩
      · by_cases hv2 : v.val = 2
        · exact Or.inr ⟨v1, v0, (qfTree_odd_adj hr ho).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl hv2⟩))))),
            h01.symm, by simp [Fin.ext_iff, v0, hv2], hS1, hS0⟩
        · by_cases hv34 : v.val = 3 ∨ v.val = 4
          · exact Or.inr ⟨v0, v1, (qfTree_odd_adj hr ho).mpr
                (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hv34⟩)))),
              h01, by simp [Fin.ext_iff, v1]; omega, hS0, hS1⟩
          · by_cases hv5 : v.val = 5
            · exact Or.inr ⟨v1, v0, (qfTree_odd_adj hr ho).mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr hv5⟩))))),
                h01.symm, by simp [Fin.ext_iff, v0, hv5], hS1, hS0⟩
            · exact Or.inl ⟨v2, (qfTree_odd_adj hr ho).mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))), hS2⟩

private lemma even_qfTree_center_of_card_ge {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (he : Even r)
    {W : Type*} {H : SimpleGraph W} (f : H.Copy (qfTree r)) {u : W}
    {S : Finset W} (hScard : S.card = r / 2) (hSadj : ∀ x ∈ S, H.Adj u x) :
    (f u).val = 0 ∨ (f u).val = 1 := by
  classical
  by_contra hnot; push Not at hnot
  have hinj : Function.Injective f := f.injective
  have him : (S.image f).card = r / 2 := by rw [Finset.card_image_of_injective S hinj, hScard]
  have hsub : S.image f ⊆ if (f u).val ≤ r / 2 then {⟨0, by omega⟩} else {⟨1, by omega⟩} := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hadj : (qfTree r).Adj (f u) (f x) := f.toHom.map_rel (hSadj x hx)
    rw [qfTree_even_adj hr he] at hadj
    split_ifs <;> rcases hadj with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      simp [Fin.ext_iff] <;> omega
  have hle1 : (S.image f).card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
  omega

private lemma odd_qfTree_spine_of_card_ge_three {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r)
    {W : Type*} {H : SimpleGraph W} (f : H.Copy (qfTree r)) {u : W}
    {S : Finset W} (hScard : 3 ≤ S.card) (hSadj : ∀ x ∈ S, H.Adj u x) :
    (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 := by
  classical
  by_contra hnot; push Not at hnot
  have hinj : Function.Injective f := f.injective
  have him : 3 ≤ (S.image f).card := by rwa [Finset.card_image_of_injective S hinj]
  have hsub : S.image f ⊆
      if (f u).val = 3 ∨ (f u).val = 4 then {⟨0, by omega⟩}
      else if (f u).val = 5 then {⟨1, by omega⟩} else {⟨2, by omega⟩} := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hadj : (qfTree r).Adj (f u) (f x) := f.toHom.map_rel (hSadj x hx)
    rw [qfTree_odd_adj hr ho] at hadj
    split_ifs <;> rcases hadj with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;>
      simp [Fin.ext_iff] <;> omega
  have hle1 : (S.image f).card ≤ 1 := (Finset.card_le_card hsub).trans (by split_ifs <;> simp)
  omega

private lemma odd_qfTree_two_of_card_eq {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r)
    {W : Type*} {H : SimpleGraph W} (f : H.Copy (qfTree r)) {u : W}
    {S : Finset W} (hScard : S.card = r - 5) (hSadj : ∀ x ∈ S, H.Adj u x) :
    (f u).val = 2 := by
  classical
  have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
  have hinj : Function.Injective f := f.injective
  rcases odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSadj with h0 | h1 | h2
  · exfalso
    have him : (S.image f).card = r - 5 := by rw [Finset.card_image_of_injective S hinj, hScard]
    have hsub : S.image f ⊆ (qfTree r).neighborFinset ⟨0, by omega⟩ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [mem_neighborFinset, show (⟨0, by omega⟩ : Fin r) = f u from Fin.ext h0.symm]
      exact f.toHom.map_rel (hSadj x hx)
    have hle3 := (Finset.card_le_card hsub).trans_eq (card_neighborFinset_odd_zero hr ho)
    omega
  · exfalso
    have him : (S.image f).card = r - 5 := by rw [Finset.card_image_of_injective S hinj, hScard]
    have hsub : S.image f ⊆ (qfTree r).neighborFinset ⟨1, by omega⟩ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [mem_neighborFinset, show (⟨1, by omega⟩ : Fin r) = f u from Fin.ext h1.symm]
      exact f.toHom.map_rel (hSadj x hx)
    have hle3 := (Finset.card_le_card hsub).trans_eq (card_neighborFinset_odd_one hr ho)
    omega
  · exact h2

private lemma odd_qfTree_adj_spine {r : ℕ} (hr : r = 6 ∨ 8 ≤ r) (ho : Odd r) {u v : Fin r}
    (hadj : (qfTree r).Adj u v) (hu : u.val = 0 ∨ u.val = 1 ∨ u.val = 2)
    (hv : v.val = 0 ∨ v.val = 1 ∨ v.val = 2) :
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ (v.val = 0 ∨ v.val = 2)) ∨
      (u.val = 2 ∧ v.val = 1) := by
  rw [qfTree_odd_adj hr ho] at hadj
  rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
  all_goals rcases hadj with (⟨_, h | h | h⟩ | ⟨_, h | h⟩ | ⟨_, _⟩ |
      ⟨_, h | h | h⟩ | ⟨_, h | h⟩ | ⟨_, _⟩) <;> omega

private lemma image_eq_nbrs {r : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : H.Copy (qfTree r)) {u : W} {S : Finset W} {k : ℕ} (hk : k < r) (hfz : (f u).val = k)
    (N : Finset (Fin r)) (hN : ∀ y : Fin r, (qfTree r).Adj ⟨k, hk⟩ y → y ∈ N)
    (hScard : S.card = N.card) (hSadj : ∀ x ∈ S, H.Adj u x) :
    ∀ y : Fin r, (qfTree r).Adj ⟨k, hk⟩ y → ∃ x ∈ S, f x = y ∧ H.Adj u x := by
  classical
  have hinj : Function.Injective f := f.injective
  have hsub : S.image f ⊆ N := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    refine hN (f x) ?_; rw [show (⟨k, hk⟩ : Fin r) = f u from Fin.ext hfz.symm]
    exact f.toHom.map_rel (hSadj x hx)
  have heq : S.image f = N :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective S hinj, hScard])
  intro y hy; have hym : y ∈ S.image f := heq ▸ hN y hy
  rcases Finset.mem_image.mp hym with ⟨x, hx, hfx⟩; exact ⟨x, hx, hfx, hSadj x hx⟩

private lemma iso_of_copy_surj_adj {r : ℕ} {W : Type*} {H : SimpleGraph W}
    (f : H.Copy (qfTree r)) (hsurj : Function.Surjective f)
    (hadj : ∀ y₁ y₂ : Fin r, (qfTree r).Adj y₁ y₂ →
      ∃ x₁ x₂ : W, f x₁ = y₁ ∧ f x₂ = y₂ ∧ H.Adj x₁ x₂) : Nonempty (H ≃g qfTree r) := by
  let e : W ≃ Fin r := Equiv.ofBijective f ⟨f.injective, hsurj⟩
  refine ⟨⟨e, fun {a b} ↦ ⟨fun h ↦ ?_, fun h ↦ f.toHom.map_rel h⟩⟩⟩
  obtain ⟨x₁, x₂, hx₁, hx₂, hxx⟩ := hadj (e a) (e b) h
  rw [← f.injective hx₁, ← f.injective hx₂]; exact hxx

private lemma nonempty_iso_qfTree_of_isContained_inQfPrime_of_nonempty {r : ℕ}
    (hr : r = 6 ∨ 8 ≤ r) {W : Type*} [Nonempty W] {H : SimpleGraph W}
    (hsub : H ⊑ qfTree r) (hH : InQfPrime r H) : Nonempty (H ≃g qfTree r) := by
  classical
  obtain ⟨f⟩ := hsub; obtain ⟨v₀⟩ := ‹Nonempty W›
  rcases Nat.even_or_odd r with he | ho
  · rw [inQfPrime_even_iff he] at hH
    obtain ⟨u, _, Su, hSuc, hSua⟩ := hH v₀; obtain ⟨w, huw, Sw, hSwc, hSwa⟩ := hH u
    have hfu := even_qfTree_center_of_card_ge hr he f hSuc hSua
    have hfw := even_qfTree_center_of_card_ge hr he f hSwc hSwa
    have hne : f u ≠ f w := fun h ↦ H.ne_of_adj huw (f.injective h)
    have hpair : ∃ u₀ u₁ : W, (f u₀).val = 0 ∧ (f u₁).val = 1 ∧
        (∃ S₀ : Finset W, S₀.card = r / 2 ∧ ∀ x ∈ S₀, H.Adj u₀ x) ∧
        (∃ S₁ : Finset W, S₁.card = r / 2 ∧ ∀ x ∈ S₁, H.Adj u₁ x) := by
      rcases hfu with h1 | h1 <;> rcases hfw with h2 | h2
      · exact False.elim (hne (Fin.ext (h1.trans h2.symm)))
      · exact ⟨u, w, h1, h2, ⟨Su, hSuc, hSua⟩, ⟨Sw, hSwc, hSwa⟩⟩
      · exact ⟨w, u, h2, h1, ⟨Sw, hSwc, hSwa⟩, ⟨Su, hSuc, hSua⟩⟩
      · exact False.elim (hne (Fin.ext (h1.trans h2.symm)))
    obtain ⟨u₀, u₁, hfu0, hfu1, ⟨S₀, hS0c, hS0a⟩, ⟨S₁, hS1c, hS1a⟩⟩ := hpair
    have him0 := image_eq_nbrs f (by omega) hfu0 ((qfTree r).neighborFinset ⟨0, by omega⟩)
      (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
      (hS0c.trans (card_neighborFinset_even_zero hr he).symm) hS0a
    have him1 := image_eq_nbrs f (by omega) hfu1 ((qfTree r).neighborFinset ⟨1, by omega⟩)
      (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
      (hS1c.trans (card_neighborFinset_even_one hr he).symm) hS1a
    refine iso_of_copy_surj_adj f (fun y ↦ ?_) (fun y₁ y₂ hy₁₂ ↦ ?_)
    · by_cases hy0 : y.val = 0
      · exact ⟨u₀, Fin.ext (hfu0.trans hy0.symm)⟩
      · by_cases hyle : y.val ≤ r / 2
        · obtain ⟨x, _, hfx, _⟩ :=
            him0 y ((qfTree_even_adj hr he).mpr (Or.inl ⟨rfl, by omega, hyle⟩)); exact ⟨x, hfx⟩
        · obtain ⟨x, _, hfx, _⟩ :=
            him1 y ((qfTree_even_adj hr he).mpr (Or.inr (Or.inl ⟨rfl, by omega⟩))); exact ⟨x, hfx⟩
    · rw [qfTree_even_adj hr he] at hy₁₂
      rcases hy₁₂ with (⟨hy1, h2, h3⟩ | ⟨hy1, h3⟩ | ⟨hy2, h2, h3⟩ | ⟨hy2, h3⟩)
      · obtain ⟨x, _, hfx, hadj⟩ := him0 y₂ ((qfTree_even_adj hr he).mpr (Or.inl ⟨rfl, h2, h3⟩))
        exact ⟨u₀, x, Fin.ext (hfu0.trans hy1.symm), hfx, hadj⟩
      · obtain ⟨x, _, hfx, hadj⟩ :=
          him1 y₂ ((qfTree_even_adj hr he).mpr (Or.inr (Or.inl ⟨rfl, h3⟩)))
        exact ⟨u₁, x, Fin.ext (hfu1.trans hy1.symm), hfx, hadj⟩
      · obtain ⟨x, _, hfx, hadj⟩ := him0 y₁ ((qfTree_even_adj hr he).mpr (Or.inl ⟨rfl, h2, h3⟩))
        exact ⟨x, u₀, hfx, Fin.ext (hfu0.trans hy2.symm), hadj.symm⟩
      · obtain ⟨x, _, hfx, hadj⟩ :=
          him1 y₁ ((qfTree_even_adj hr he).mpr (Or.inr (Or.inl ⟨rfl, h3⟩)))
        exact ⟨x, u₁, hfx, Fin.ext (hfu1.trans hy2.symm), hadj.symm⟩
  · have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
    rw [inQfPrime_odd_iff ho] at hH
    have hex1 : ∃ u₁ : W, (f u₁).val = 1 := by
      rcases hH v₀ with ⟨u, _, Su, hSuc, hSua⟩ |
          ⟨u, w, _, huw, _, ⟨Su, hSuc, hSua⟩, ⟨Sw, hSwc, hSwa⟩⟩
      · have him2 := image_eq_nbrs f (by omega) (odd_qfTree_two_of_card_eq hr ho f hSuc hSua)
          ((qfTree r).neighborFinset ⟨2, by omega⟩) (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
          (hSuc.trans (card_neighborFinset_odd_two hr ho).symm) hSua
        obtain ⟨x, _, hfx, _⟩ := him2 ⟨1, by omega⟩ ((qfTree_odd_adj hr ho).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))))
        exact ⟨x, congrArg Fin.val hfx⟩
      · have hsp := odd_qfTree_adj_spine hr ho (show (qfTree r).Adj (f u) (f w) from
            f.toHom.map_rel huw) (odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSua)
          (odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSwa)
        rcases hsp with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact ⟨u, h⟩ | exact ⟨w, h⟩
    obtain ⟨u₁, hfu1⟩ := hex1
    have hex2 : ∃ u₂ : W, (f u₂).val = 2 ∧
        ∃ S₂ : Finset W, S₂.card = r - 5 ∧ ∀ x ∈ S₂, H.Adj u₂ x := by
      rcases hH u₁ with ⟨u₂, _, S₂, hS2c, hS2a⟩ |
          ⟨a, b, hua, hab, hbu1, ⟨Sa, hSac, hSaa⟩, ⟨Sb, hSbc, hSba⟩⟩
      · exact ⟨u₂, odd_qfTree_two_of_card_eq hr ho f hS2c hS2a, S₂, hS2c, hS2a⟩
      · exfalso
        have hfa := odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSaa
        have hfb := odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSba
        have h1a := odd_qfTree_adj_spine hr ho (show (qfTree r).Adj (f u₁) (f a) from
          f.toHom.map_rel hua) (Or.inr (Or.inl hfu1)) hfa
        have hab' := odd_qfTree_adj_spine hr ho (show (qfTree r).Adj (f a) (f b) from
          f.toHom.map_rel hab) hfa hfb
        have hne1 : (f b).val ≠ 1 := fun h ↦ hbu1 (f.injective (Fin.ext (h.trans hfu1.symm)))
        omega
    obtain ⟨u₂, hfu2, S₂, hS2c, hS2a⟩ := hex2
    have h01 : ∃ a b : W, (f a).val = 1 ∧ (f b).val = 0 ∧
        (∃ Sa : Finset W, Sa.card = 3 ∧ ∀ x ∈ Sa, H.Adj a x) ∧
        (∃ Sb : Finset W, Sb.card = 3 ∧ ∀ x ∈ Sb, H.Adj b x) := by
      rcases hH u₂ with ⟨a, hua, Sa, hSac, hSaa⟩ |
          ⟨a, b, hua, hab, hbu2, ⟨Sa, hSac, hSaa⟩, ⟨Sb, hSbc, hSba⟩⟩
      · exfalso; have hfa2 := odd_qfTree_two_of_card_eq hr ho f hSac hSaa
        exact H.ne_of_adj hua (f.injective (Fin.ext (hfu2.trans hfa2.symm)))
      · have hfa := odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSaa
        have hfb := odd_qfTree_spine_of_card_ge_three hr ho f (by omega) hSba
        have h2a := odd_qfTree_adj_spine hr ho (show (qfTree r).Adj (f u₂) (f a) from
          f.toHom.map_rel hua) (Or.inr (Or.inr hfu2)) hfa
        have hab' := odd_qfTree_adj_spine hr ho (show (qfTree r).Adj (f a) (f b) from
          f.toHom.map_rel hab) hfa hfb
        have hne2 : (f b).val ≠ 2 := fun h ↦ hbu2 (f.injective (Fin.ext (h.trans hfu2.symm)))
        exact ⟨a, b, by omega, by omega, ⟨Sa, hSac, hSaa⟩, ⟨Sb, hSbc, hSba⟩⟩
    obtain ⟨v₁, v₀', hfv1, hfv0, ⟨S₁, hS1c, hS1a⟩, ⟨S₀, hS0c, hS0a⟩⟩ := h01
    have him0 := image_eq_nbrs f (by omega) hfv0 ((qfTree r).neighborFinset ⟨0, by omega⟩)
      (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
      (hS0c.trans (card_neighborFinset_odd_zero hr ho).symm) hS0a
    have him1 := image_eq_nbrs f (by omega) hfv1 ((qfTree r).neighborFinset ⟨1, by omega⟩)
      (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
      (hS1c.trans (card_neighborFinset_odd_one hr ho).symm) hS1a
    have him2 := image_eq_nbrs f (by omega) hfu2 ((qfTree r).neighborFinset ⟨2, by omega⟩)
      (fun _ hy ↦ (mem_neighborFinset _ _ _).mpr hy)
      (hS2c.trans (card_neighborFinset_odd_two hr ho).symm) hS2a
    refine iso_of_copy_surj_adj f (fun y ↦ ?_) (fun y₁ y₂ hy₁₂ ↦ ?_)
    · by_cases hy0 : y.val = 0
      · exact ⟨v₀', Fin.ext (hfv0.trans hy0.symm)⟩
      · by_cases hy1 : y.val = 1
        · exact ⟨v₁, Fin.ext (hfv1.trans hy1.symm)⟩
        · by_cases hy2 : y.val = 2
          · exact ⟨u₂, Fin.ext (hfu2.trans hy2.symm)⟩
          · by_cases hy34 : y.val = 3 ∨ y.val = 4
            · obtain ⟨x, _, hfx, _⟩ :=
                him0 y ((qfTree_odd_adj hr ho).mpr (Or.inl ⟨rfl, Or.inr hy34⟩)); exact ⟨x, hfx⟩
            · by_cases hy5 : y.val = 5
              · obtain ⟨x, _, hfx, _⟩ :=
                  him1 y ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inl ⟨rfl, Or.inr hy5⟩)))
                exact ⟨x, hfx⟩
              · obtain ⟨x, _, hfx, _⟩ := him2 y
                  ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
                exact ⟨x, hfx⟩
    · rw [qfTree_odd_adj hr ho] at hy₁₂
      rcases hy₁₂ with (⟨hy1, h2⟩ | ⟨hy1, h2⟩ | ⟨hy1, h2⟩ | ⟨hy2, h1⟩ | ⟨hy2, h1⟩ | ⟨hy2, h1⟩)
      · obtain ⟨x, _, hfx, hadj⟩ := him0 y₂ ((qfTree_odd_adj hr ho).mpr (Or.inl ⟨rfl, h2⟩))
        exact ⟨v₀', x, Fin.ext (hfv0.trans hy1.symm), hfx, hadj⟩
      · obtain ⟨x, _, hfx, hadj⟩ := him1 y₂ ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inl ⟨rfl, h2⟩)))
        exact ⟨v₁, x, Fin.ext (hfv1.trans hy1.symm), hfx, hadj⟩
      · obtain ⟨x, _, hfx, hadj⟩ :=
          him2 y₂ ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))))
        exact ⟨u₂, x, Fin.ext (hfu2.trans hy1.symm), hfx, hadj⟩
      · obtain ⟨x, _, hfx, hadj⟩ := him0 y₁ ((qfTree_odd_adj hr ho).mpr (Or.inl ⟨rfl, h1⟩))
        exact ⟨x, v₀', hfx, Fin.ext (hfv0.trans hy2.symm), hadj.symm⟩
      · obtain ⟨x, _, hfx, hadj⟩ := him1 y₁ ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inl ⟨rfl, h1⟩)))
        exact ⟨x, v₁, hfx, Fin.ext (hfv1.trans hy2.symm), hadj.symm⟩
      · obtain ⟨x, _, hfx, hadj⟩ :=
          him2 y₁ ((qfTree_odd_adj hr ho).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))))
        exact ⟨x, u₂, hfx, Fin.ext (hfu2.trans hy2.symm), hadj.symm⟩

/-- Any connected graph contained in `qfTree r` (`r ∈ {6} ∪ ℤ_{≥ 8}`) that satisfies `InQfPrime r`
is isomorphic to `qfTree r`. -/
theorem nonempty_iso_qfTree_of_isContained_inQfPrime {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {W : Type*} {H : SimpleGraph W} (hconn : H.Connected) (hsub : H ⊑ qfTree r)
    (hH : InQfPrime r H) : Nonempty (H ≃g qfTree r) := by
  have : Nonempty W := hconn.nonempty
  exact nonempty_iso_qfTree_of_isContained_inQfPrime_of_nonempty hr hsub hH

/-- Any graph contained in `qfTree r` (`r ∈ {6} ∪ ℤ_{≥ 8}`) that satisfies `InQfPrime r` either
has an empty vertex type or is isomorphic to `qfTree r`. -/
theorem isEmpty_or_iso_qfTree_of_isContained_inQfPrime {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {W : Type*} {H : SimpleGraph W} (hsub : H ⊑ qfTree r) (hH : InQfPrime r H) :
    IsEmpty W ∨ Nonempty (H ≃g qfTree r) := by
  rcases isEmpty_or_nonempty W with h | h
  · exact Or.inl h
  · exact Or.inr (nonempty_iso_qfTree_of_isContained_inQfPrime_of_nonempty hr hsub hH)

end InQfPrime

/-! ### Small Connected Subgraphs in `InQfPrime` -/

section SmallConnectedSubgraphs

private lemma exists_neighborFinset_extending {V : Type*}
    {G : SimpleGraph V} {u : V} {K : Finset V} {d : ℕ}
    (hdeg : ∃ S : Finset V, S.card = d ∧ ∀ x ∈ S, G.Adj u x)
    (hKadj : ∀ x ∈ K, G.Adj u x) (hKd : K.card ≤ d) :
    ∃ A : Finset V, K ⊆ A ∧ A.card = d ∧ ∀ x ∈ A, G.Adj u x := by
  classical
  obtain ⟨S, hScard, hSadj⟩ := hdeg
  have hdiff : d - K.card ≤ ((K ∪ S) \ K).card := by
    rw [Finset.card_sdiff_of_subset Finset.subset_union_left]
    have := hScard ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := K) (s₂ := S))
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint K R :=
    Finset.disjoint_left.mpr fun x hxK hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxK
  refine ⟨K ∪ R, Finset.subset_union_left,
    by rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega, fun x hx ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hxK | hxR
  · exact hKadj x hxK
  · rcases Finset.mem_union.mp (Finset.sdiff_subset (hRsub hxR)) with h | h
    · exact hKadj x h
    · exact hSadj x h

private lemma lift_neighbor_finset_to_induce {V : Type*}
    {G : SimpleGraph V} {S₀ S : Finset V} {u : V} (hu : u ∈ S) (hsub : S₀ ⊆ S)
    (hS₀adj : ∀ x ∈ S₀, G.Adj u x) :
    ∃ S' : Finset (S : Set V), S'.card = S₀.card ∧
      ∀ y ∈ S', (G.induce (S : Set V)).Adj ⟨u, hu⟩ y := by
  classical
  let f : ↥S₀ → ↥(S : Set V) := fun x ↦ ⟨x.1, hsub x.2⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Subtype.ext (by exact congrArg (Subtype.val : ↥(S : Set V) → V) h)
  refine ⟨Finset.univ.image f, ?_, fun y hy ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
  · rcases Finset.mem_image.mp hy with ⟨⟨x, hx⟩, _, rfl⟩; exact hS₀adj x hx

private lemma ind_reach {V : Type*} {G : SimpleGraph V} {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (h : G.Adj x y) :
    (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  Adj.reachable (show (G.induce (S : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)

private lemma two_hub_connected_subset {V : Type*} {G : SimpleGraph V} {v a b : V}
    {d : ℕ} (hd : 2 ≤ d) (hva : G.Adj v a) (hab : G.Adj a b)
    (ha : ∃ S : Finset V, S.card = d ∧ ∀ x ∈ S, G.Adj a x)
    (hb : ∃ S : Finset V, S.card = d ∧ ∀ x ∈ S, G.Adj b x) :
    ∃ S : Finset V, v ∈ S ∧ (G.induce (S : Set V)).Connected ∧ S.card ≤ 2 * d ∧
      ∀ z (hz : z ∈ S), ∃ u : ↥(S : Set V), (G.induce (S : Set V)).Adj ⟨z, hz⟩ u ∧
        ∃ T : Finset ↥(S : Set V), T.card = d ∧ ∀ x ∈ T, (G.induce (S : Set V)).Adj u x := by
  classical
  obtain ⟨A, hKA, hAc, hAa⟩ := exists_neighborFinset_extending ha (K := {v, b}) (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> first | exact hva.symm | exact hab) (Finset.card_le_two.trans hd)
  obtain ⟨B, hKB, hBc, hBa⟩ := exists_neighborFinset_extending hb (K := {a})
    (fun x hx ↦ by simp only [Finset.mem_singleton] at hx; exact hx ▸ hab.symm) (by simp; omega)
  let S := A ∪ B
  have hvS : v ∈ S := Finset.mem_union_left B (hKA (by simp))
  have haS : a ∈ S := Finset.mem_union_right A (hKB (by simp))
  have hbS : b ∈ S := Finset.mem_union_left B (hKA (by simp))
  have hconn : (G.induce (S : Set V)).Connected := by
    rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨⟨v, hvS⟩⟩⟩
    have hr : ∀ z (hz : z ∈ S), (G.induce (S : Set V)).Reachable ⟨a, haS⟩ ⟨z, hz⟩ := by
      rintro z hz; rcases Finset.mem_union.mp hz with hzA | hzB
      · exact ind_reach haS hz (hAa z hzA)
      · exact (ind_reach haS hbS hab).trans (ind_reach hbS hz (hBa z hzB))
    exact (hr x.1 x.2).symm.trans (hr y.1 y.2)
  obtain ⟨As, hAsc, hAsa⟩ := lift_neighbor_finset_to_induce haS Finset.subset_union_left hAa
  obtain ⟨Bs, hBsc, hBsa⟩ := lift_neighbor_finset_to_induce hbS Finset.subset_union_right hBa
  refine ⟨S, hvS, hconn, (Finset.card_union_le A B).trans (by omega), fun z hz ↦ ?_⟩
  rcases Finset.mem_union.mp hz with hzA | hzB
  · exact ⟨⟨a, haS⟩, (hAa z hzA).symm, As, hAsc.trans hAc, hAsa⟩
  · exact ⟨⟨b, hbS⟩, (hBa z hzB).symm, Bs, hBsc.trans hBc, hBsa⟩

private def OddBranchSpec {V : Type*} (r : ℕ) (G : SimpleGraph V) (w c : V)
    (Sw : Finset V) : Prop :=
  (Sw.card = r - 5 ∧ ∀ x ∈ Sw, G.Adj c x) ∨
  (∃ (d : V) (C D : Finset V), G.Adj c d ∧ d ≠ w ∧ d ∈ C ∧
    C.card = 3 ∧ (∀ x ∈ C, G.Adj c x) ∧ D.card = 3 ∧ (∀ x ∈ D, G.Adj d x) ∧
    C ⊆ Sw ∧ D ⊆ Sw ∧ ∀ x ∈ Sw, x ∈ C ∨ x ∈ D)

private lemma odd_branch_witness {r : ℕ} (ho : Odd r) {V : Type*}
    {G : SimpleGraph V} (hG : InQfPrime r G) (w : V) :
    ∃ (c : V) (Sw : Finset V),
      G.Adj w c ∧ Sw.card ≤ max (r - 5) 6 ∧ OddBranchSpec r G w c Sw := by
  classical
  rw [inQfPrime_odd_iff ho] at hG
  rcases hG w with ⟨c, hwc, S, hScard, hSadj⟩ |
      ⟨c, d, hwc, hcd, hdw, ⟨C₀, hC₀c, hC₀a⟩, ⟨D, hDc, hDa⟩⟩
  · exact ⟨c, S, hwc, by omega, Or.inl ⟨hScard, hSadj⟩⟩
  · obtain ⟨C, hdC, hCc, hCa⟩ := exists_neighborFinset_extending ⟨C₀, hC₀c, hC₀a⟩ (K := {d})
      (fun x hx ↦ by simp only [Finset.mem_singleton] at hx; exact hx ▸ hcd) (by simp)
    exact ⟨c, C ∪ D, hwc, (Finset.card_union_le C D).trans (by omega),
      Or.inr ⟨d, C, D, hcd, hdw, hdC (Finset.mem_singleton_self d), hCc, hCa, hDc, hDa,
        Finset.subset_union_left, Finset.subset_union_right, fun x hx ↦ Finset.mem_union.mp hx⟩⟩

private lemma odd_branch_reach {r : ℕ} {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {w c : V} {Sw : Finset V} (hw : w ∈ S) (hc : c ∈ S) (hSw : Sw ⊆ S) (hwc : G.Adj w c)
    (hspec : OddBranchSpec r G w c Sw) :
    ∀ x (hx : x ∈ Sw), (G.induce (S : Set V)).Reachable ⟨w, hw⟩ ⟨x, hSw hx⟩ := by
  intro x hx; have h1 := ind_reach hw hc hwc
  rcases hspec with ⟨_, hSadj⟩ | ⟨d, C, D, hcd, _, hdC, _, hCa, _, hDa, _, _, hCD⟩
  · exact h1.trans (ind_reach hc (hSw hx) (hSadj x hx))
  · rcases hCD x hx with hxC | hxD
    · exact h1.trans (ind_reach hc (hSw hx) (hCa x hxC))
    · have hdS : d ∈ S := hSw (‹C ⊆ Sw› hdC)
      exact (h1.trans (ind_reach hc hdS hcd)).trans (ind_reach hdS (hSw hx) (hDa x hxD))

private lemma odd_branch_inQfPrime_at {r : ℕ} (ho : Odd r) {V : Type*}
    {G : SimpleGraph V} {S : Finset V} {w w' c : V} {Sw Aw Aw' : Finset V}
    (hw : w ∈ S) (hw' : w' ∈ S) (hc : c ∈ S) (hSw : Sw ⊆ S) (hAw : Aw ⊆ S) (hAw' : Aw' ⊆ S)
    (hww' : G.Adj w w') (hwc : G.Adj w c) (hAw_c : Aw.card = 3) (hAw_a : ∀ x ∈ Aw, G.Adj w x)
    (hAw'_c : Aw'.card = 3) (hAw'_a : ∀ x ∈ Aw', G.Adj w' x) (hspec : OddBranchSpec r G w c Sw) :
    InQfPrimeAt r (G.induce (S : Set V)) ⟨w, hw⟩ ∧
    ∀ z (hz : z ∈ Sw), z ≠ w' → InQfPrimeAt r (G.induce (S : Set V)) ⟨z, hSw hz⟩ := by
  have hne : ¬ Even r := Nat.not_even_iff_odd.mpr ho
  obtain ⟨Aw_s, hAw_sc, hAw_sa⟩ := lift_neighbor_finset_to_induce hw hAw hAw_a
  obtain ⟨Aw'_s, hAw'_sc, hAw'_sa⟩ := lift_neighbor_finset_to_induce hw' hAw' hAw'_a
  simp only [InQfPrimeAt, hne, ↓reduceIte]
  rcases hspec with ⟨hSwc, hSwa⟩ | ⟨d, C, D, hcd, hdw, hdC, hCc, hCa, hDc, hDa, hCsub, hDsub, hCD⟩
  · obtain ⟨Sw_s, hSw_sc, hSw_sa⟩ := lift_neighbor_finset_to_induce hc hSw hSwa
    exact ⟨Or.inl ⟨⟨c, hc⟩, hwc, Sw_s, hSw_sc.trans hSwc, hSw_sa⟩,
      fun z hz _ ↦ Or.inl ⟨⟨c, hc⟩, (hSwa z hz).symm, Sw_s, hSw_sc.trans hSwc, hSw_sa⟩⟩
  · have hdS : d ∈ S := hSw (hCsub hdC)
    obtain ⟨C_s, hC_sc, hC_sa⟩ := lift_neighbor_finset_to_induce hc (hCsub.trans hSw) hCa
    obtain ⟨D_s, hD_sc, hD_sa⟩ := lift_neighbor_finset_to_induce hdS (hDsub.trans hSw) hDa
    refine ⟨Or.inr ⟨⟨c, hc⟩, ⟨d, hdS⟩, hwc, hcd, fun h ↦ hdw (congrArg Subtype.val h),
      ⟨C_s, hC_sc.trans hCc, hC_sa⟩, ⟨D_s, hD_sc.trans hDc, hD_sa⟩⟩, fun z hz hzw' ↦ ?_⟩
    rcases hCD z hz with hzC | hzD
    · by_cases hzd : z = d
      · subst hzd; exact Or.inr ⟨⟨c, hc⟩, ⟨w, hw⟩, hcd.symm, hwc.symm,
          fun h ↦ hdw (congrArg Subtype.val h).symm,
          ⟨C_s, hC_sc.trans hCc, hC_sa⟩, ⟨Aw_s, hAw_sc.trans hAw_c, hAw_sa⟩⟩
      · exact Or.inr ⟨⟨c, hc⟩, ⟨d, hdS⟩, (hCa z hzC).symm, hcd,
          fun h ↦ hzd (congrArg Subtype.val h).symm,
          ⟨C_s, hC_sc.trans hCc, hC_sa⟩, ⟨D_s, hD_sc.trans hDc, hD_sa⟩⟩
    · by_cases hzc : z = c
      · subst hzc; exact Or.inr ⟨⟨w, hw⟩, ⟨w', hw'⟩, hwc.symm, hww',
          fun h ↦ hzw' (congrArg Subtype.val h).symm,
          ⟨Aw_s, hAw_sc.trans hAw_c, hAw_sa⟩, ⟨Aw'_s, hAw'_sc.trans hAw'_c, hAw'_sa⟩⟩
      · exact Or.inr ⟨⟨d, hdS⟩, ⟨c, hc⟩, (hDa z hzD).symm, hcd.symm,
          fun h ↦ hzc (congrArg Subtype.val h).symm,
          ⟨D_s, hD_sc.trans hDc, hD_sa⟩, ⟨C_s, hC_sc.trans hCc, hC_sa⟩⟩

private lemma exists_finset_connected_inQfPrime_card_le {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {V : Type*} {G : SimpleGraph V} (hG : InQfPrime r G) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ (G.induce (S : Set V)).Connected ∧
      InQfPrime r (G.induce (S : Set V)) ∧ S.card ≤ 2 * r := by
  classical
  rcases Nat.even_or_odd r with he | ho
  · rw [inQfPrime_even_iff he] at hG
    obtain ⟨a, hva, ha⟩ := hG v; obtain ⟨b, hab, hb⟩ := hG a
    obtain ⟨S, hvS, hconn, hcard, hwit⟩ :=
      two_hub_connected_subset (d := r / 2) (by omega) hva hab ha hb
    refine ⟨S, hvS, hconn, ?_, by omega⟩
    rw [inQfPrime_even_iff he]; rintro ⟨z, hz⟩; exact hwit z hz
  · have hr9 : 9 ≤ r := by rcases ho with ⟨k, rfl⟩; omega
    have hG' := hG; rw [inQfPrime_odd_iff ho] at hG'
    rcases hG' v with ⟨a, hva, ha⟩ | ⟨a, b, hva, hab, _, ha, hb⟩
    · rcases hG' a with ⟨b, hab, hb⟩ | ⟨b, c, hab, hbc, hca, hb, ⟨C, hCc, hCa⟩⟩
      · obtain ⟨S, hvS, hconn, hcard, hwit⟩ :=
          two_hub_connected_subset (d := r - 5) (by omega) hva hab ha hb
        refine ⟨S, hvS, hconn, ?_, by omega⟩
        rw [inQfPrime_odd_iff ho]; rintro ⟨z, hz⟩; exact Or.inl (hwit z hz)
      · obtain ⟨A, hKA, hAc, hAa⟩ := exists_neighborFinset_extending ha (K := {v, b})
          (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> first | exact hva.symm | exact hab)
          (Finset.card_le_two.trans (by omega))
        obtain ⟨B, hKB, hBc, hBa⟩ := exists_neighborFinset_extending hb (K := {a, c})
          (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> first | exact hab.symm | exact hbc)
          (Finset.card_le_two.trans (by omega))
        let S := A ∪ B ∪ C
        have hAsub : A ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
        have hBsub : B ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
        have hvS : v ∈ S := hAsub (hKA (by simp))
        have haS : a ∈ S := hBsub (hKB (by simp))
        have hbS : b ∈ S := hAsub (hKA (by simp))
        have hcS : c ∈ S := hBsub (hKB (by simp))
        have hconn : (G.induce (S : Set V)).Connected := by
          rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨⟨v, hvS⟩⟩⟩
          have hr : ∀ z (hz : z ∈ S), (G.induce (S : Set V)).Reachable ⟨b, hbS⟩ ⟨z, hz⟩ := by
            intro z hz; rcases Finset.mem_union.mp hz with hzAB | hzC
            · rcases Finset.mem_union.mp hzAB with hzA | hzB
              · exact (ind_reach hbS haS hab.symm).trans (ind_reach haS hz (hAa z hzA))
              · exact ind_reach hbS hz (hBa z hzB)
            · exact (ind_reach hbS hcS hbc).trans (ind_reach hcS hz (hCa z hzC))
          exact (hr x.1 x.2).symm.trans (hr y.1 y.2)
        obtain ⟨A₃, hA₃subA, hA₃c⟩ := Finset.exists_subset_card_eq (show 3 ≤ A.card by omega)
        obtain ⟨As, hAsc, hAsa⟩ := lift_neighbor_finset_to_induce haS hAsub hAa
        obtain ⟨As3, hAs3c, hAs3a⟩ := lift_neighbor_finset_to_induce haS
          (hA₃subA.trans hAsub) (fun x hx ↦ hAa x (hA₃subA hx))
        obtain ⟨Bs, hBsc, hBsa⟩ := lift_neighbor_finset_to_induce hbS hBsub hBa
        obtain ⟨Cs, hCsc, hCsa⟩ := lift_neighbor_finset_to_induce hcS Finset.subset_union_right hCa
        refine ⟨S, hvS, hconn, ?_, ((Finset.card_union_le _ C).trans
          (Nat.add_le_add_right (Finset.card_union_le A B) C.card)).trans (by omega)⟩
        rw [inQfPrime_odd_iff ho]; rintro ⟨z, hz⟩
        rcases Finset.mem_union.mp hz with hzAB | hzC
        · rcases Finset.mem_union.mp hzAB with hzA | hzB
          · exact Or.inl ⟨⟨a, haS⟩, (hAa z hzA).symm, As, hAsc.trans hAc, hAsa⟩
          · by_cases hza : z = a
            · subst hza; exact Or.inr ⟨⟨b, hbS⟩, ⟨c, hcS⟩, hab, hbc,
                fun h ↦ hca (congrArg Subtype.val h), ⟨Bs, hBsc.trans hBc, hBsa⟩,
                ⟨Cs, hCsc.trans hCc, hCsa⟩⟩
            · exact Or.inr ⟨⟨b, hbS⟩, ⟨a, haS⟩, (hBa z hzB).symm, hab.symm,
                fun h ↦ hza (congrArg Subtype.val h).symm, ⟨Bs, hBsc.trans hBc, hBsa⟩,
                ⟨As3, hAs3c.trans hA₃c, hAs3a⟩⟩
        · by_cases hzb : z = b
          · subst hzb; exact Or.inl ⟨⟨a, haS⟩, hab.symm, As, hAsc.trans hAc, hAsa⟩
          · exact Or.inr ⟨⟨c, hcS⟩, ⟨b, hbS⟩, (hCa z hzC).symm, hbc.symm,
              fun h ↦ hzb (congrArg Subtype.val h).symm, ⟨Cs, hCsc.trans hCc, hCsa⟩,
              ⟨Bs, hBsc.trans hBc, hBsa⟩⟩
    · obtain ⟨ca, Sa, haca, hSac, haSpec⟩ := odd_branch_witness ho hG a
      obtain ⟨cb, Sb, hbcb, hSbc, hbSpec⟩ := odd_branch_witness ho hG b
      obtain ⟨A, hKA, hAc, hAa⟩ := exists_neighborFinset_extending ha (K := {v, b, ca})
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> first | exact hva.symm | exact hab | exact haca)
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
      obtain ⟨B, hKB, hBc, hBa⟩ := exists_neighborFinset_extending hb (K := {a, cb})
        (fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> first | exact hab.symm | exact hbcb)
        (Finset.card_le_two.trans (by omega))
      let S := A ∪ B ∪ Sa ∪ Sb
      have hAsub : A ⊆ S :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hBsub : B ⊆ S :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hSasub : Sa ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
      have hSbsub : Sb ⊆ S := Finset.subset_union_right
      have hvS : v ∈ S := hAsub (hKA (by simp))
      have haS : a ∈ S := hBsub (hKB (by simp))
      have hbS : b ∈ S := hAsub (hKA (by simp))
      have hcaS : ca ∈ S := hAsub (hKA (by simp))
      have hcbS : cb ∈ S := hBsub (hKB (by simp))
      have hconn : (G.induce (S : Set V)).Connected := by
        rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨⟨v, hvS⟩⟩⟩
        have hr : ∀ z (hz : z ∈ S), (G.induce (S : Set V)).Reachable ⟨a, haS⟩ ⟨z, hz⟩ := by
          intro z hz; rcases Finset.mem_union.mp hz with hz1 | hzSb
          · rcases Finset.mem_union.mp hz1 with hzAB | hzSa
            · rcases Finset.mem_union.mp hzAB with hzA | hzB
              · exact ind_reach haS hz (hAa z hzA)
              · exact (ind_reach haS hbS hab).trans (ind_reach hbS hz (hBa z hzB))
            · exact odd_branch_reach haS hcaS hSasub haca haSpec z hzSa
          · exact (ind_reach haS hbS hab).trans
              (odd_branch_reach hbS hcbS hSbsub hbcb hbSpec z hzSb)
        exact (hr x.1 x.2).symm.trans (hr y.1 y.2)
      obtain ⟨As, hAsc, hAsa⟩ := lift_neighbor_finset_to_induce haS hAsub hAa
      obtain ⟨Bs, hBsc, hBsa⟩ := lift_neighbor_finset_to_induce hbS hBsub hBa
      have hbrA := odd_branch_inQfPrime_at ho haS hbS hcaS hSasub hAsub hBsub hab haca
        hAc hAa hBc hBa haSpec
      have hbrB := odd_branch_inQfPrime_at ho hbS haS hcbS hSbsub hBsub hAsub hab.symm hbcb
        hBc hBa hAc hAa hbSpec
      have hprime : InQfPrime r (G.induce (S : Set V)) := by
        rw [inQfPrime_iff_forall_at]; rintro ⟨z, hz⟩
        have hnot : ¬ Even r := Nat.not_even_iff_odd.mpr ho
        by_cases hza : z = a
        · subst hza; exact hbrA.1
        · by_cases hzb : z = b
          · subst hzb; exact hbrB.1
          · rcases Finset.mem_union.mp hz with hz1 | hzSb
            · rcases Finset.mem_union.mp hz1 with hzAB | hzSa
              · rcases Finset.mem_union.mp hzAB with hzA | hzB
                · simp only [InQfPrimeAt, hnot, ↓reduceIte]
                  exact Or.inr ⟨⟨a, haS⟩, ⟨b, hbS⟩, (hAa z hzA).symm, hab,
                    fun h ↦ hzb (congrArg Subtype.val h).symm,
                    ⟨As, hAsc.trans hAc, hAsa⟩, ⟨Bs, hBsc.trans hBc, hBsa⟩⟩
                · simp only [InQfPrimeAt, hnot, ↓reduceIte]
                  exact Or.inr ⟨⟨b, hbS⟩, ⟨a, haS⟩, (hBa z hzB).symm, hab.symm,
                    fun h ↦ hza (congrArg Subtype.val h).symm,
                    ⟨Bs, hBsc.trans hBc, hBsa⟩, ⟨As, hAsc.trans hAc, hAsa⟩⟩
              · exact hbrA.2 z hzSa hzb
            · exact hbrB.2 z hzSb hza
      have hcard : S.card ≤ 2 * r := by
        have hSle : S.card ≤ A.card + B.card + Sa.card + Sb.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le A B) _)) _)
        have hmax : max (r - 5) 6 ≤ r - 3 := by
          rcases le_or_gt (r - 5) 6 with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h.le]; omega
        omega
      exact ⟨S, hvS, hconn, hprime, hcard⟩

/-- For all `r ∈ {6} ∪ ℤ_{≥ 8}` and every vertex `v` of a graph `G` satisfying
`InQfPrime r G`, there exists a vertex subset `S` with `v ∈ S` such that `G.induce S` is
connected, satisfies `InQfPrime r`, and has `S.ncard ≤ 2 * r`. -/
theorem exists_subset_connected_inQfPrime_card_le {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {V : Type*} {G : SimpleGraph V} (hG : InQfPrime r G) (v : V) :
    ∃ S : Set V, v ∈ S ∧ (G.induce S).Connected ∧ InQfPrime r (G.induce S) ∧
      S.ncard ≤ 2 * r := by
  classical
  obtain ⟨S, hv, hconn, hprime, hcard⟩ := exists_finset_connected_inQfPrime_card_le hr hG v
  exact ⟨(S : Set V), hv, hconn, hprime, by simpa using hcard⟩

end SmallConnectedSubgraphs

/-! ### Forbidden Family `qfFamily` and Its Structural Properties -/

section ForbiddenFamily

/-- The finite forbidden family of connected graphs associated with `qfTree r` for `r ≥ 1`. -/
def qfFamily (r : ℕ) : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
  if r = 6 ∨ 8 ≤ r then
    {F : Σ m : ℕ, SimpleGraph (Fin m) |
      F.2.Connected ∧ InQfPrime r F.2 ∧ IsEmpty (F.2 ≃g qfTree r) ∧
        ∀ (m' : ℕ) (H : SimpleGraph (Fin m')),
          m' < F.1 → H.Connected → InQfPrime r H → IsEmpty (H ≃g qfTree r) → ¬ (H ⊑ F.2)}
  else
    {F : Σ m : ℕ, SimpleGraph (Fin m) |
      (∃ (u v : Fin r), u ≠ v ∧ ¬ (qfTree r).Adj u v ∧
        F = ⟨r, qfTree r ⊔ SimpleGraph.edge u v⟩) ∨
      (∃ (u v : Fin r),
        F = ⟨r + r, ((qfTree r ⊕g qfTree r) ⊔
          SimpleGraph.edge (Sum.inl u) (Sum.inr v)).map finSumFinEquiv.toEmbedding⟩)}

/-- Definitional unfolding of `qfFamily`. -/
theorem qfFamily_def (r : ℕ) :
    qfFamily r =
      if r = 6 ∨ 8 ≤ r then
        {F : Σ m : ℕ, SimpleGraph (Fin m) |
          F.2.Connected ∧ InQfPrime r F.2 ∧ IsEmpty (F.2 ≃g qfTree r) ∧
            ∀ (m' : ℕ) (H : SimpleGraph (Fin m')),
              m' < F.1 → H.Connected → InQfPrime r H → IsEmpty (H ≃g qfTree r) → ¬ (H ⊑ F.2)}
      else
        {F : Σ m : ℕ, SimpleGraph (Fin m) |
          (∃ (u v : Fin r), u ≠ v ∧ ¬ (qfTree r).Adj u v ∧
            F = ⟨r, qfTree r ⊔ SimpleGraph.edge u v⟩) ∨
          (∃ (u v : Fin r),
            F = ⟨r + r, ((qfTree r ⊕g qfTree r) ⊔
              SimpleGraph.edge (Sum.inl u) (Sum.inr v)).map finSumFinEquiv.toEmbedding⟩)} := rfl

/-- Membership characterization for `qfFamily r` when `r ∈ {6} ∪ ℤ_{≥ 8}`. -/
theorem mem_qfFamily_large_iff {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} :
    F ∈ qfFamily r ↔
      F.2.Connected ∧ InQfPrime r F.2 ∧ IsEmpty (F.2 ≃g qfTree r) ∧
        ∀ (m' : ℕ) (H : SimpleGraph (Fin m')),
          m' < F.1 → H.Connected → InQfPrime r H → IsEmpty (H ≃g qfTree r) → ¬ (H ⊑ F.2) := by
  simp [qfFamily, hr]

/-- Membership characterization for `qfFamily r` when `r ∉ {6} ∪ ℤ_{≥ 8}`. -/
theorem mem_qfFamily_small_iff {r : ℕ} (hr : ¬ (r = 6 ∨ 8 ≤ r))
    {F : Σ m : ℕ, SimpleGraph (Fin m)} :
    F ∈ qfFamily r ↔
      (∃ (u v : Fin r), u ≠ v ∧ ¬ (qfTree r).Adj u v ∧
        F = ⟨r, qfTree r ⊔ SimpleGraph.edge u v⟩) ∨
      (∃ (u v : Fin r),
        F = ⟨r + r, ((qfTree r ⊕g qfTree r) ⊔
          SimpleGraph.edge (Sum.inl u) (Sum.inr v)).map finSumFinEquiv.toEmbedding⟩) := by
  simp [qfFamily, hr]

private lemma mem_of_walk_closed {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : ∀ ⦃a b : V⦄, a ∈ s → G.Adj a b → b ∈ s) {u v : V} (p : G.Walk u v) (hu : u ∈ s) :
    v ∈ s := by
  induction p with
  | nil => exact hu
  | @cons _ w _ huw _ ih => exact ih (hs hu huw)

private lemma connected_induce_union {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h1 : (G.induce S₁).Connected) (h2 : (G.induce S₂).Connected)
    {x : V} (hx : x ∈ S₁) {y : V} (hy : y ∈ S₂)
    (hbridge : (G.induce (S₁ ∪ S₂)).Reachable ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  rw [connected_iff]; refine ⟨fun u v ↦ ?_, ⟨⟨x, Or.inl hx⟩⟩⟩
  have hreach : ∀ w : ↥(S₁ ∪ S₂), (G.induce (S₁ ∪ S₂)).Reachable ⟨x, Or.inl hx⟩ w := by
    rintro ⟨w, hw1 | hw2⟩
    · exact (h1 ⟨x, hx⟩ ⟨w, hw1⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
    · exact hbridge.trans
        ((h2 ⟨y, hy⟩ ⟨w, hw2⟩).map (G.induceHomOfLE Set.subset_union_right).toHom)
  exact (hreach u).symm.trans (hreach v)

private lemma card_finset_induce_eq {r : ℕ} {V : Type*} {G : SimpleGraph V} {U : Finset V}
    (e : G.induce (U : Set V) ≃g qfTree r) : U.card = r := by
  have hcard := e.card_eq
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    Set.ncard_coe_finset] at hcard
  exact hcard

private def induceIsoOfEqUniv {V : Type*} (G : SimpleGraph V) {s : Set V}
    (hs : s = Set.univ) : G.induce s ≃g G := by
  subst hs; exact G.induceUnivIso

private lemma exists_subset_connected_inQfPrime_not_iso_card_le {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : InQfPrime r G) (hiso : IsEmpty (G ≃g qfTree r)) :
    ∃ S : Finset V, (G.induce (S : Set V)).Connected ∧ InQfPrime r (G.induce (S : Set V)) ∧
      IsEmpty (G.induce (S : Set V) ≃g qfTree r) ∧ S.card ≤ 2 * r := by
  classical
  choose S hS_mem hS_conn hS_prime hS_card using
    fun v : V ↦ exists_finset_connected_inQfPrime_card_le hr hG v
  by_cases hnot : ∃ v : V, IsEmpty (G.induce (S v : Set V) ≃g qfTree r)
  · obtain ⟨v, hv⟩ := hnot; exact ⟨S v, hS_conn v, hS_prime v, hv, hS_card v⟩
  · push Not at hnot
    have hisoS : ∀ v : V, Nonempty (G.induce (S v : Set V) ≃g qfTree r) := hnot
    have hcardS : ∀ v : V, (S v).card = r := fun v ↦ card_finset_induce_eq (hisoS v).some
    by_cases hinter : ∃ v w : V, S v ≠ S w ∧ ¬ Disjoint (S v) (S w)
    · obtain ⟨v, w, hne, hnd⟩ := hinter
      rw [Finset.not_disjoint_iff] at hnd; obtain ⟨x₀, hxv, hxw⟩ := hnd
      have hUeq : ((S v ∪ S w : Finset V) : Set V) = (S v : Set V) ∪ (S w : Set V) :=
        Finset.coe_union _ _
      have hUgt : r < (S v ∪ S w).card := by
        by_contra hle; push Not at hle
        exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
          (by rw [hcardS v]; exact hle)).trans (Finset.eq_of_subset_of_card_le
            Finset.subset_union_right (by rw [hcardS w]; exact hle)).symm)
      exact ⟨S v ∪ S w,
        hUeq ▸ connected_induce_union (hS_conn v) (hS_conn w) hxv hxw (Reachable.refl _),
        hUeq ▸ inQfPrime_induce_union (hS_prime v) (hS_prime w),
        ⟨fun e ↦ by have := card_finset_induce_eq e; omega⟩,
        (Finset.card_union_le _ _).trans (by rw [hcardS v, hcardS w]; omega)⟩
    · push Not at hinter
      by_cases hedge : ∃ v w : V, S v ≠ S w ∧ ∃ x ∈ S v, ∃ y ∈ S w, G.Adj x y
      · obtain ⟨v, w, hne, x, hx, y, hy, hxy⟩ := hedge
        have hUeq : ((S v ∪ S w : Finset V) : Set V) = (S v : Set V) ∪ (S w : Set V) :=
          Finset.coe_union _ _
        have hUcard : (S v ∪ S w).card = 2 * r := by
          rw [Finset.card_union_of_disjoint (hinter v w hne), hcardS v, hcardS w]; omega
        exact ⟨S v ∪ S w,
          hUeq ▸ connected_induce_union (hS_conn v) (hS_conn w) hx hy
            (Adj.reachable (show (G.induce _).Adj ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ from hxy)),
          hUeq ▸ inQfPrime_induce_union (hS_prime v) (hS_prime w),
          ⟨fun e ↦ by have := card_finset_induce_eq e; omega⟩, hUcard.le⟩
      · push Not at hedge; exfalso; obtain ⟨v₀⟩ := hconn.nonempty
        have hclosed : ∀ ⦃a b : V⦄, a ∈ (S v₀ : Set V) → G.Adj a b → b ∈ (S v₀ : Set V) := by
          intro a b ha hab
          have heq : S v₀ = S b := by by_contra hne; exact hedge v₀ b hne a ha b (hS_mem b) hab
          rw [heq]; exact hS_mem b
        have huniv : (S v₀ : Set V) = Set.univ := by
          ext z; simp only [Set.mem_univ, iff_true]
          obtain ⟨p⟩ := hconn v₀ z; exact mem_of_walk_closed hclosed p (hS_mem v₀)
        exact hiso.false ((induceIsoOfEqUniv G huniv).symm.trans (hisoS v₀).some)

/-- For every `r ∈ {6} ∪ ℤ_{≥ 8}`, every graph in `qfFamily r` has at most `2 * r` vertices. -/
theorem card_le_two_mul_of_mem_qfFamily {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ qfFamily r) : F.1 ≤ 2 * r := by
  classical
  rw [mem_qfFamily_large_iff hr] at hF
  rcases hF with ⟨hconn, hprime, hiso, hmin⟩
  obtain ⟨S, hSconn, hSprime, hSiso, hScard⟩ :=
    exists_subset_connected_inQfPrime_not_iso_card_le hr hconn hprime hiso
  by_contra hgt; push Not at hgt
  let e : (S : Set (Fin F.1)) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let H : SimpleGraph (Fin S.card) := (F.2.induce (S : Set (Fin F.1))).map e.toEmbedding
  have eIso : F.2.induce (S : Set (Fin F.1)) ≃g H := Iso.map e _
  exact hmin S.card H (by omega) (eIso.connected_iff.mp hSconn)
    ((inQfPrime_iff_of_iso eIso).mp hSprime) ⟨fun eH ↦ hSiso.false (eIso.trans eH)⟩
    ((eIso.symm.isContained).trans (Embedding.induce (S : Set (Fin F.1))).isContained)

private lemma exists_mem_qfFamily_isContained_of_finite {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : InQfPrime r G) (hiso : IsEmpty (G ≃g qfTree r)) :
    ∃ F ∈ qfFamily r, F.2 ⊑ G := by
  classical
  let M : Set ℕ := {m : ℕ | ∃ H : SimpleGraph (Fin m),
    H.Connected ∧ InQfPrime r H ∧ IsEmpty (H ≃g qfTree r) ∧ H ⊑ G}
  have hMne : M.Nonempty := by
    let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let H : SimpleGraph (Fin (Nat.card V)) := G.map e.toEmbedding
    have eIso : G ≃g H := Iso.map e G
    exact ⟨Nat.card V, H, eIso.connected_iff.mp hconn, (inQfPrime_iff_of_iso eIso).mp hG,
      ⟨fun eH ↦ hiso.false (eIso.trans eH)⟩, eIso.symm.isContained⟩
  obtain ⟨H₀, hH₀conn, hH₀prime, hH₀iso, hH₀sub⟩ := Nat.sInf_mem hMne
  refine ⟨⟨sInf M, H₀⟩, (mem_qfFamily_large_iff hr).mpr
    ⟨hH₀conn, hH₀prime, hH₀iso, fun m' H' hm' h'conn h'prime h'iso h'sub ↦ ?_⟩, hH₀sub⟩
  dsimp only at hm'
  have hle : sInf M ≤ m' := Nat.sInf_le ⟨H', h'conn, h'prime, h'iso, h'sub.trans hH₀sub⟩
  omega

/-- For `r ∈ {6} ∪ ℤ_{≥ 8}`, every connected graph satisfying `InQfPrime r` and not isomorphic to
`qfTree r` contains a graph in `qfFamily r`. -/
theorem exists_mem_qfFamily_isContained_of_inQfPrime_not_iso {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : InQfPrime r G) (hiso : IsEmpty (G ≃g qfTree r)) :
    ∃ F ∈ qfFamily r, F.2 ⊑ G := by
  obtain ⟨S, hSconn, hSprime, hSiso, _⟩ :=
    exists_subset_connected_inQfPrime_not_iso_card_le hr hconn hG hiso
  obtain ⟨F, hFmem, hFsub⟩ := exists_mem_qfFamily_isContained_of_finite hr hSconn hSprime hSiso
  exact ⟨F, hFmem, hFsub.trans (Embedding.induce (S : Set V)).isContained⟩

/-- Every graph in `qfFamily r` (`r ∈ {6} ∪ ℤ_{≥ 8}`) satisfies `InQfPrime r`. -/
theorem inQfPrime_of_mem_qfFamily {r : ℕ} (hr : r = 6 ∨ 8 ≤ r)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ qfFamily r) : InQfPrime r F.2 :=
  ((mem_qfFamily_large_iff hr).mp hF).2.1

/-- For every `r : ℕ`, `qfFamily r` is finite. -/
theorem finite_qfFamily (r : ℕ) : (qfFamily r).Finite := by
  classical
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · have hfin : ∀ m : ℕ, Finite (SimpleGraph (Fin m)) := fun m ↦
      Finite.of_injective (fun G : SimpleGraph (Fin m) ↦ G.Adj) (fun _ _ h ↦ SimpleGraph.ext h)
    have hsub : qfFamily r ⊆
        ⋃ m ∈ (Finset.range (2 * r + 1) : Set ℕ),
          Set.range (fun G : SimpleGraph (Fin m) ↦ (⟨m, G⟩ : Σ k, SimpleGraph (Fin k))) := by
      intro F hF; have hle : F.1 ≤ 2 * r := card_le_two_mul_of_mem_qfFamily h68 hF
      exact Set.mem_iUnion₂.mpr ⟨F.1, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
        F.2, rfl⟩
    exact ((Finset.finite_toSet _).biUnion fun _ _ ↦ Set.finite_range _).subset hsub
  · have hsub : qfFamily r ⊆
        Set.range (fun p : Fin r × Fin r ↦
          (⟨r, qfTree r ⊔ SimpleGraph.edge p.1 p.2⟩ : Σ m, SimpleGraph (Fin m))) ∪
        Set.range (fun p : Fin r × Fin r ↦
          (⟨r + r, ((qfTree r ⊕g qfTree r) ⊔
            SimpleGraph.edge (Sum.inl p.1) (Sum.inr p.2)).map finSumFinEquiv.toEmbedding⟩ :
              Σ m, SimpleGraph (Fin m))) := by
      intro F hF; rw [mem_qfFamily_small_iff h68] at hF
      rcases hF with ⟨u, v, _, _, rfl⟩ | ⟨u, v, rfl⟩
      · exact Or.inl ⟨(u, v), rfl⟩
      · exact Or.inr ⟨(u, v), rfl⟩
    exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub

/-- For every integer `r ≥ 1`, every graph in `qfFamily r` is connected. -/
theorem connected_of_mem_qfFamily {r : ℕ} (hr : 1 ≤ r)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ qfFamily r) : F.2.Connected := by
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · exact ((mem_qfFamily_large_iff h68).mp hF).1
  · rw [mem_qfFamily_small_iff h68] at hF
    have hTconn : (qfTree r).Connected := (isTree_qfTree hr).connected
    rcases hF with ⟨u, v, _, _, rfl⟩ | ⟨u, v, rfl⟩
    · exact hTconn.mono le_sup_left
    · exact ((Iso.map finSumFinEquiv _).connected_iff).mp (hTconn.sum_sup_edge hTconn)

/-- For every integer `r ≥ 1`, every graph in `qfFamily r` has at least one edge. -/
theorem ne_bot_of_mem_qfFamily {r : ℕ} (hr : 1 ≤ r)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ qfFamily r) : F.2 ≠ ⊥ := by
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · obtain ⟨_, hprime, _, _⟩ := (mem_qfFamily_large_iff h68).mp hF
    obtain ⟨v⟩ := (connected_of_mem_qfFamily hr hF).nonempty; intro hbot
    rcases Nat.even_or_odd r with he | ho
    · obtain ⟨u, hvu, _⟩ := (inQfPrime_even_iff he).mp hprime v; rw [hbot] at hvu; exact hvu
    · rcases (inQfPrime_odd_iff ho).mp hprime v with ⟨u, hvu, _⟩ | ⟨u, _, hvu, _⟩ <;>
        · rw [hbot] at hvu; exact hvu
  · rw [mem_qfFamily_small_iff h68] at hF
    rcases hF with ⟨u, v, hne, _, rfl⟩ | ⟨u, v, rfl⟩
    · intro hbot
      have hadj : (qfTree r ⊔ SimpleGraph.edge u v).Adj u v :=
        Or.inr ((edge_adj (s := u) (t := v) u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
      dsimp at hbot; rw [hbot] at hadj; exact hadj
    · intro hbot
      have hadj : (((qfTree r ⊕g qfTree r) ⊔
          SimpleGraph.edge (Sum.inl u) (Sum.inr v)).map finSumFinEquiv.toEmbedding).Adj
          (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) := by
        rw [map_adj]; exact ⟨Sum.inl u, Sum.inr v, Or.inr ((edge_adj (s := Sum.inl u)
          (t := Sum.inr v) _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩), rfl, rfl⟩
      dsimp at hbot hadj; rw [hbot] at hadj; exact hadj

/-- For every integer `r ≥ 1`, `qfTree r` is `(qfFamily r)`-free. -/
theorem familyFree_qfFamily_qfTree {r : ℕ} (hr : 1 ≤ r) :
    FamilyFree (qfFamily r) (qfTree r) := by
  rw [familyFree_iff]; intro F hF ⟨f⟩
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · obtain ⟨hconn, hprime, hiso, _⟩ := (mem_qfFamily_large_iff h68).mp hF
    exact hiso.false (nonempty_iso_qfTree_of_isContained_inQfPrime h68 hconn ⟨f⟩ hprime).some
  · rw [mem_qfFamily_small_iff h68] at hF
    rcases hF with ⟨u, v, hne, hadj, rfl⟩ | ⟨u, v, rfl⟩
    · classical
      have hcard_f : Fintype.card (qfTree r ⊔ SimpleGraph.edge u v).edgeSet ≤
          Fintype.card (qfTree r).edgeSet := Fintype.card_le_of_embedding f.mapEdgeSet
      rw [← Set.toFinset_card, ← Set.toFinset_card] at hcard_f
      change (qfTree r ⊔ SimpleGraph.edge u v).edgeFinset.card ≤
        (qfTree r).edgeFinset.card at hcard_f
      rw [card_edgeFinset_sup_edge (qfTree r) hadj hne] at hcard_f; omega
    · have hle := Fintype.card_le_of_embedding f.toEmbedding
      dsimp at hle; simp only [Fintype.card_fin] at hle; omega

/-- For every integer `r ≥ 1`, adding any missing edge to `qfTree r` destroys
`(qfFamily r)`-freeness. -/
theorem not_familyFree_qfFamily_qfTree_sup_edge {r : ℕ} (hr : 1 ≤ r)
    {u v : Fin r} (hne : u ≠ v) (hadj : ¬ (qfTree r).Adj u v) :
    ¬ FamilyFree (qfFamily r) (qfTree r ⊔ SimpleGraph.edge u v) := by
  rw [familyFree_iff]; push Not
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · let G := qfTree r ⊔ SimpleGraph.edge u v
    have hconn : G.Connected := (isTree_qfTree hr).connected.mono le_sup_left
    have hprime : InQfPrime r G := (inQfPrime_qfTree h68).mono le_sup_left
    have hiso : IsEmpty (G ≃g qfTree r) := ⟨fun e ↦ by
      classical
      have hcard_e : Fintype.card G.edgeSet = Fintype.card (qfTree r).edgeSet :=
        Fintype.card_congr e.mapEdgeSet
      rw [← Set.toFinset_card, ← Set.toFinset_card] at hcard_e
      change G.edgeFinset.card = (qfTree r).edgeFinset.card at hcard_e
      rw [card_edgeFinset_sup_edge (qfTree r) hadj hne] at hcard_e; omega⟩
    exact exists_mem_qfFamily_isContained_of_inQfPrime_not_iso h68 hconn hprime hiso
  · refine ⟨⟨r, qfTree r ⊔ SimpleGraph.edge u v⟩, ?_, IsContained.refl _⟩
    exact (mem_qfFamily_small_iff h68).mpr (Or.inl ⟨u, v, hne, hadj, rfl⟩)

/-- For every integer `r ≥ 1`, adding any edge between two disjoint copies of `qfTree r` destroys
`(qfFamily r)`-freeness. -/
theorem not_familyFree_qfFamily_two_qfTree_sup_edge {r : ℕ} (hr : 1 ≤ r) (u v : Fin r) :
    ¬ FamilyFree (qfFamily r)
      ((qfTree r ⊕g qfTree r) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)) := by
  rw [familyFree_iff]; push Not
  let G := (qfTree r ⊕g qfTree r) ⊔ SimpleGraph.edge (Sum.inl u) (Sum.inr v)
  by_cases h68 : r = 6 ∨ 8 ≤ r
  · have hconn : G.Connected :=
      (isTree_qfTree hr).connected.sum_sup_edge (isTree_qfTree hr).connected
    have hprime : InQfPrime r G :=
      (inQfPrime_sum (inQfPrime_qfTree h68) (inQfPrime_qfTree h68)).mono le_sup_left
    have hiso : IsEmpty (G ≃g qfTree r) := ⟨fun e ↦ by
      have hcard := e.card_eq; simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega⟩
    exact exists_mem_qfFamily_isContained_of_inQfPrime_not_iso h68 hconn hprime hiso
  · refine ⟨⟨r + r, G.map finSumFinEquiv.toEmbedding⟩, ?_,
      (Iso.map finSumFinEquiv G).symm.isContained⟩
    exact (mem_qfFamily_small_iff h68).mpr (Or.inr ⟨u, v, rfl⟩)

/-- For small `r ∈ {1, 2, 3, 4, 5, 7}`, any acyclic graph in `qfFamily r` has `2 * r` vertices. -/
theorem card_eq_two_mul_of_mem_qfFamily_small_isAcyclic {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ¬ (r = 6 ∨ 8 ≤ r)) {F : Σ m : ℕ, SimpleGraph (Fin m)}
    (hF : F ∈ qfFamily r) (hacyc : F.2.IsAcyclic) : F.1 = 2 * r := by
  rw [mem_qfFamily_small_iff hr] at hF
  rcases hF with ⟨u, v, hne, hadj, rfl⟩ | ⟨_, _, rfl⟩
  · exfalso; classical
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    have htree := isTree_qfTree hr1
    have hcard : (qfTree r ⊔ SimpleGraph.edge u v).edgeSet.ncard = r := by
      have h1 : (qfTree r).edgeSet.ncard + 1 = r := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using htree.ncard_edgeSet_add_one
      have h2 : (qfTree r ⊔ SimpleGraph.edge u v).edgeSet.ncard =
          (qfTree r ⊔ SimpleGraph.edge u v).edgeFinset.card := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      have h3 : (qfTree r).edgeSet.ncard = (qfTree r).edgeFinset.card := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      rw [h2, card_edgeFinset_sup_edge (qfTree r) hadj hne, ← h3]; exact h1
    obtain ⟨_, c, hc⟩ := exists_isCycle_of_card_le (G := qfTree r ⊔ SimpleGraph.edge u v)
      (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin])
    exact hacyc c hc
  · dsimp; omega

/-- For small `r ∈ {1, 2, 3, 4, 5, 7}`, any acyclic graph in `qfFamily r` has at least `2 * r`
vertices. -/
theorem two_mul_le_of_mem_qfFamily_small_isAcyclic {r : ℕ} (hr1 : 1 ≤ r)
    (hr : ¬ (r = 6 ∨ 8 ≤ r)) {F : Σ m : ℕ, SimpleGraph (Fin m)}
    (hF : F ∈ qfFamily r) (hacyc : F.2.IsAcyclic) : 2 * r ≤ F.1 :=
  (card_eq_two_mul_of_mem_qfFamily_small_isAcyclic hr1 hr hF hacyc).ge

end ForbiddenFamily

end Papers.arxiv_2401_10847
