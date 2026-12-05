module
/- Source paper attribution (adapted work):
   Authors: Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Title: "Induced even cycles in locally sparse graphs", arXiv:2411.12659 (v1),
   https://arxiv.org/abs/2411.12659v1 (2024).
   Copyright © 2024 Laihao Ding, Jun Gao, Hong Liu, Bingyu Luan, and Shumin Sun.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties per Section 5 of CC BY 4.0 (Disclaimer of Warranties).
   Modification notice: This Lean 4 file is an AI-generated formalization adapted from the
   source preprint; adaptation implies no endorsement by the original authors. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Bipartite and Host Graphs on Bad Admissible Path Families

This module formalizes the definitions, edge lower bound, and subgraph inclusion in Sections 5.1
and 5.2 of Ding, Gao, Liu, Luan, and Sun, *"Induced even cycles in locally sparse graphs"*
(`arXiv:2411.12659v1`), in Lean with standard axioms (see
`Papers.arxiv_2411_12659.AuxiliarySparseness` for the pair bounds and `(1 / 4, 16 * β * t)`-local
sparseness of `auxGraphGamma`):

1. **Auxiliary bipartite graph `H` (`Papers.arxiv_2411_12659.auxGraphH`)**: given a finite
   family `F'` of ordered induced `s`-paths in `G`, `auxPartA F'` and `auxPartB F'` collect their
   `(s - 1)`-th and `s`-th vertices, `auxPhi` projects `auxPartA F' ⊕ auxPartB F'` to `V` with
   fiber size at most `2`, and `auxGraphH F'` records the final edges `(f (s - 1), f s)` of paths
   `f ∈ F'`, satisfying `#(auxGraphH F').edgeFinset ≥ γ * t * |V(H)| / 2`
   (`Papers.arxiv_2411_12659.card_edgeFinset_auxGraphH_ge`).
2. **Four-type auxiliary host graph `Γ` (`Papers.arxiv_2411_12659.auxGraphGamma`)**: constructed
   on `auxPartA F' ⊕ auxPartB F'` from four adjacency relations (`auxType1Adj`, `auxType2Adj`,
   `auxType3Adj`, `auxType4Adj`) with `auxGraphH F' ≤ auxGraphGamma G F' Py ε' γ t`
   (`Papers.arxiv_2411_12659.auxGraphH_le_auxGraphGamma`).

## Main declarations

* `Papers.arxiv_2411_12659.auxPhi`, `Papers.arxiv_2411_12659.card_filter_auxPhi_eq_le`,
  `Papers.arxiv_2411_12659.auxPartA`, `Papers.arxiv_2411_12659.auxPartB`,
  `Papers.arxiv_2411_12659.auxGraphH`,
  `Papers.arxiv_2411_12659.card_edgeFinset_auxGraphH_ge`.
* `Papers.arxiv_2411_12659.auxType1Adj`, `Papers.arxiv_2411_12659.auxType2Adj`,
  `Papers.arxiv_2411_12659.auxType2Adj_symm`, `Papers.arxiv_2411_12659.auxType3Adj`,
  `Papers.arxiv_2411_12659.auxType4Adj`,
  `Papers.arxiv_2411_12659.auxType4Adj_of_auxGraphH_adj`,
  `Papers.arxiv_2411_12659.auxGraphGamma`,
  `Papers.arxiv_2411_12659.auxGraphH_le_auxGraphGamma`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Sections 5.1–5.2):
* : `Papers.arxiv_2411_12659.auxPartA`,
  `Papers.arxiv_2411_12659.auxPartB`, `Papers.arxiv_2411_12659.auxPhi`,
  `Papers.arxiv_2411_12659.card_filter_auxPhi_eq_le`,
  `Papers.arxiv_2411_12659.auxGraphH`,
  `Papers.arxiv_2411_12659.card_edgeFinset_auxGraphH_ge`.
* : `Papers.arxiv_2411_12659.auxType1Adj`,
  `Papers.arxiv_2411_12659.auxType2Adj`, `Papers.arxiv_2411_12659.auxType3Adj`,
  `Papers.arxiv_2411_12659.auxType4Adj`,
  `Papers.arxiv_2411_12659.auxType4Adj_of_auxGraphH_adj`,
  `Papers.arxiv_2411_12659.auxGraphGamma`,
  `Papers.arxiv_2411_12659.auxGraphH_le_auxGraphGamma`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Auxiliary Bipartite Graph on Terminal Edges -/

section AuxPhi

variable {V : Type*}

/-- Canonical vertex projection `A' ⊕ B' → V` forgetting which part of the disjoint sum a vertex
copy came from. -/
def auxPhi {A' B' : Finset V} : A' ⊕ B' → V := Sum.elim Subtype.val Subtype.val

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxPhi`. -/
theorem auxPhi_def {A' B' : Finset V} :
    (auxPhi : A' ⊕ B' → V) = Sum.elim Subtype.val Subtype.val := by
  rfl

/-- Evaluation of `Papers.arxiv_2411_12659.auxPhi` on left-part vertices `Sum.inl a`. -/
@[simp, grind =]
theorem auxPhi_inl {A' B' : Finset V} (a : A') : auxPhi (B' := B') (Sum.inl a) = a.1 := by
  rfl

/-- Evaluation of `Papers.arxiv_2411_12659.auxPhi` on right-part vertices `Sum.inr b`. -/
@[simp, grind =]
theorem auxPhi_inr {A' B' : Finset V} (b : B') : auxPhi (A' := A') (Sum.inr b) = b.1 := by
  rfl

/-- Every vertex `w : V` has at most two preimages under `auxPhi` in any finset
`S : Finset (A' ⊕ B')` (at most one in `A'` and at most one in `B'`). -/
theorem card_filter_auxPhi_eq_le [DecidableEq V] {A' B' : Finset V}
    (S : Finset (A' ⊕ B')) (w : V) : #(S.filter fun u ↦ auxPhi u = w) ≤ 2 := by
  have hinj : #(S.filter fun u ↦ auxPhi u = w) ≤ #(univ : Finset Bool) := by
    refine card_le_card_of_injOn Sum.isRight (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_
    rintro (a₁ | b₁) h₁ (a₂ | b₂) h₂ htag
    · rw [mem_coe, mem_filter] at h₁ h₂
      exact congrArg Sum.inl (Subtype.ext (h₁.2.trans h₂.2.symm))
    · cases htag
    · cases htag
    · rw [mem_coe, mem_filter] at h₁ h₂
      exact congrArg Sum.inr (Subtype.ext (h₁.2.trans h₂.2.symm))
  simpa using hinj

end AuxPhi

section AuxGraphH

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s : ℕ}

/-- Finset of `(s - 1)`-th vertices `f (s - 1)` of paths `f` in `F'`. -/
def auxPartA (F' : Finset (pathGraph (s + 1) ↪g G)) : Finset V :=
  F'.image fun f ↦ f ⟨s - 1, Nat.sub_lt_succ s 1⟩

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxPartA`. -/
theorem auxPartA_def (F' : Finset (pathGraph (s + 1) ↪g G)) :
    auxPartA F' = F'.image fun f ↦ f ⟨s - 1, Nat.sub_lt_succ s 1⟩ := by
  rfl

/-- Membership characterization for `Papers.arxiv_2411_12659.auxPartA`. -/
@[simp, grind =]
theorem mem_auxPartA {F' : Finset (pathGraph (s + 1) ↪g G)} {v : V} :
    v ∈ auxPartA F' ↔ ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = v := by
  rw [auxPartA_def, mem_image]

/-- Finset of `s`-th (terminal) vertices `f s` of paths `f` in `F'`. -/
def auxPartB (F' : Finset (pathGraph (s + 1) ↪g G)) : Finset V :=
  F'.image fun f ↦ f ⟨s, Nat.lt_succ_self s⟩

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxPartB`. -/
theorem auxPartB_def (F' : Finset (pathGraph (s + 1) ↪g G)) :
    auxPartB F' = F'.image fun f ↦ f ⟨s, Nat.lt_succ_self s⟩ := by
  rfl

/-- Membership characterization for `Papers.arxiv_2411_12659.auxPartB`. -/
@[simp, grind =]
theorem mem_auxPartB {F' : Finset (pathGraph (s + 1) ↪g G)} {v : V} :
    v ∈ auxPartB F' ↔ ∃ f ∈ F', f ⟨s, Nat.lt_succ_self s⟩ = v := by
  rw [auxPartB_def, mem_image]

/-- Auxiliary bipartite graph on `auxPartA F' ⊕ auxPartB F'` joining `Sum.inl a` and `Sum.inr b`
whenever some path `f ∈ F'` has `(s - 1)`-th vertex `a.1` and `s`-th vertex `b.1`. -/
def auxGraphH (F' : Finset (pathGraph (s + 1) ↪g G)) :
    SimpleGraph (auxPartA F' ⊕ auxPartB F') where
  Adj
    | Sum.inl a, Sum.inr b =>
        ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = a.1 ∧ f ⟨s, Nat.lt_succ_self s⟩ = b.1
    | Sum.inr b, Sum.inl a =>
        ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = a.1 ∧ f ⟨s, Nat.lt_succ_self s⟩ = b.1
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (a₁ | b₁) (a₂ | b₂) h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

/-- Adjacency of `auxGraphH F'` between left vertex `Sum.inl a` and right vertex `Sum.inr b`. -/
@[simp, grind =]
theorem auxGraphH_adj_inl_inr {F' : Finset (pathGraph (s + 1) ↪g G)}
    (a : auxPartA F') (b : auxPartB F') :
    (auxGraphH F').Adj (Sum.inl a) (Sum.inr b) ↔
      ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = a.1 ∧ f ⟨s, Nat.lt_succ_self s⟩ = b.1 := by
  rfl

/-- Adjacency of `auxGraphH F'` between right vertex `Sum.inr b` and left vertex `Sum.inl a`. -/
@[simp, grind =]
theorem auxGraphH_adj_inr_inl {F' : Finset (pathGraph (s + 1) ↪g G)}
    (b : auxPartB F') (a : auxPartA F') :
    (auxGraphH F').Adj (Sum.inr b) (Sum.inl a) ↔
      ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = a.1 ∧ f ⟨s, Nat.lt_succ_self s⟩ = b.1 := by
  rfl

/-- `auxGraphH F'` has no edges within the left part `Sum.inl`. -/
@[simp]
theorem not_auxGraphH_adj_inl_inl {F' : Finset (pathGraph (s + 1) ↪g G)} (a₁ a₂ : auxPartA F') :
    ¬ (auxGraphH F').Adj (Sum.inl a₁) (Sum.inl a₂) := by
  exact id

/-- `auxGraphH F'` has no edges within the right part `Sum.inr`. -/
@[simp]
theorem not_auxGraphH_adj_inr_inr {F' : Finset (pathGraph (s + 1) ↪g G)} (b₁ b₂ : auxPartB F') :
    ¬ (auxGraphH F').Adj (Sum.inr b₁) (Sum.inr b₂) := by
  exact id

/-- Full adjacency characterization for `Papers.arxiv_2411_12659.auxGraphH`. -/
theorem auxGraphH_def (F' : Finset (pathGraph (s + 1) ↪g G)) (u v : auxPartA F' ⊕ auxPartB F') :
    (auxGraphH F').Adj u v ↔
      ∃ a b, ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧
        ∃ f ∈ F', f ⟨s - 1, Nat.sub_lt_succ s 1⟩ = a.1 ∧ f ⟨s, Nat.lt_succ_self s⟩ = b.1 := by
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact iff_of_false (not_auxGraphH_adj_inl_inl a₁ a₂)
      (by rintro ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩, -⟩ <;> cases h)
  · rw [auxGraphH_adj_inl_inr]
    refine ⟨fun h ↦ ⟨a₁, b₂, Or.inl ⟨rfl, rfl⟩, h⟩, ?_⟩
    rintro ⟨a, b, ⟨ha, hb⟩ | ⟨ha, _⟩, h⟩
    · cases ha; cases hb; exact h
    · cases ha
  · rw [auxGraphH_adj_inr_inl]
    refine ⟨fun h ↦ ⟨a₂, b₁, Or.inr ⟨rfl, rfl⟩, h⟩, ?_⟩
    rintro ⟨a, b, ⟨hb, _⟩ | ⟨hb, ha⟩, h⟩
    · cases hb
    · cases hb; cases ha; exact h
  · exact iff_of_false (not_auxGraphH_adj_inr_inr b₁ b₂)
      (by rintro ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩, -⟩ <;> cases h)

/-- Edge lower bound for `auxGraphH F'`: if `3 ≤ s`, every path in `F'` shares its first `s`
vertices with at least `γ * t` paths in `F'`, and each `b : auxPartB F'` admits at least `γ * t`
pairwise internally vertex-disjoint paths in `F'` ending at `b.1`, then `auxGraphH F'` has minimum
degree at least `γ * t` and hence at least `γ * t * |V(auxGraphH F')| / 2` edges. -/
theorem card_edgeFinset_auxGraphH_ge (hs : 3 ≤ s) {F' : Finset (pathGraph (s + 1) ↪g G)}
    [DecidableRel (auxGraphH F').Adj] {γ t : ℝ}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G))
    (hpref : ∀ f ∈ F', γ * t ≤
      (#(F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)) : ℝ))
    (hPy : ∀ b : auxPartB F', Py b ⊆ F' ∧ γ * t ≤ (#(Py b) : ℝ) ∧
      (∀ f ∈ Py b, f ⟨s, Nat.lt_succ_self s⟩ = b.1) ∧
      (∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
        ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)) :
    γ * t * (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) / 2 ≤
      (#(auxGraphH F').edgeFinset : ℝ) := by
  let H := auxGraphH F'
  have hdeg : ∀ u : auxPartA F' ⊕ auxPartB F', γ * t ≤ (H.degree u : ℝ) := by
    rintro (a | b)
    · obtain ⟨f, hfF', hfa⟩ := mem_auxPartA.mp a.2
      let Sf := F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)
      have hSf_le : #Sf ≤ H.degree (Sum.inl a) := by
        rw [← card_neighborFinset_eq_degree]
        refine card_le_card_of_injOn
          (fun f' ↦ if hf' : f' ∈ F' then
              Sum.inr ⟨f' ⟨s, Nat.lt_succ_self s⟩, mem_auxPartB.mpr ⟨f', hf', rfl⟩⟩
            else Sum.inl a)
          (fun f' hf' ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
        · obtain ⟨hf'F', hf'eq⟩ := mem_filter.mp (mem_coe.mp hf')
          simp only [hf'F', ↓reduceDIte, mem_coe, mem_neighborFinset, H, auxGraphH_adj_inl_inr]
          have hs1 : (⟨s - 1, Nat.sub_lt_succ s 1⟩ : Fin (s + 1)) =
              Fin.castSucc ⟨s - 1, by omega⟩ := rfl
          exact ⟨f', hf'F', by rw [hs1, hf'eq, ← hs1, hfa], rfl⟩
        · obtain ⟨hf₁F', hf₁eq⟩ := mem_filter.mp (mem_coe.mp hf₁)
          obtain ⟨hf₂F', hf₂eq⟩ := mem_filter.mp (mem_coe.mp hf₂)
          simp only [hf₁F', hf₂F', ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at heq
          ext k
          by_cases hk : k.1 < s
          · exact (hf₁eq ⟨k.1, hk⟩).trans (hf₂eq ⟨k.1, hk⟩).symm
          · have hk2 : k.1 < s + 1 := k.2
            have hks : k = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp; omega)
            rw [hks, heq]
      exact (hpref f hfF').trans (Nat.cast_le.mpr hSf_le)
    · obtain ⟨hsub, hcard, hend, hdisj⟩ := hPy b
      have hPy_le : #(Py b) ≤ H.degree (Sum.inr b) := by
        rw [← card_neighborFinset_eq_degree]
        refine card_le_card_of_injOn
          (fun f ↦ if hf : f ∈ F' then
              Sum.inl ⟨f ⟨s - 1, Nat.sub_lt_succ s 1⟩, mem_auxPartA.mpr ⟨f, hf, rfl⟩⟩
            else Sum.inr b)
          (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
        · have hfPy : f ∈ Py b := mem_coe.mp hf
          have hfF' : f ∈ F' := hsub hfPy
          simp only [hfF', ↓reduceDIte, mem_coe, mem_neighborFinset, H, auxGraphH_adj_inr_inl]
          exact ⟨f, hfF', rfl, hend f hfPy⟩
        · have hf₁Py : f₁ ∈ Py b := mem_coe.mp hf₁
          have hf₂Py : f₂ ∈ Py b := mem_coe.mp hf₂
          simp only [hsub hf₁Py, hsub hf₂Py, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at heq
          by_contra hne
          exact hdisj f₁ hf₁Py f₂ hf₂Py hne ⟨s - 1, Nat.sub_lt_succ s 1⟩
            ⟨s - 1, Nat.sub_lt_succ s 1⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega) heq
      exact hcard.trans (Nat.cast_le.mpr hPy_le)
  have htwice :
      (∑ u : auxPartA F' ⊕ auxPartB F', (H.degree u : ℝ)) = 2 * (#H.edgeFinset : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  have hsum :
      γ * t * (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) ≤ 2 * (#H.edgeFinset : ℝ) :=
    (by simp [mul_comm] : _ = ∑ _u : auxPartA F' ⊕ auxPartB F', (γ * t)).le.trans
      ((sum_le_sum fun u _ ↦ hdeg u).trans_eq htwice)
  linarith

end AuxGraphH

/-! ### 2. Four-Type Adjacency Relations and Auxiliary Host Graph `auxGraphGamma` -/

section AuxTypes1And4

variable {V : Type*} [DecidableEq V]

/-- Type-1 adjacency on `auxPartA F' ⊕ auxPartB F'`: joins `Sum.inl a` and `Sum.inr b` whenever
`a.1 = b.1` (the two copies represent the same vertex of `G`). -/
def auxType1Adj {G : SimpleGraph V} {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (u v : auxPartA F' ⊕ auxPartB F') : Prop :=
  ∃ a b, ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧ a.1 = b.1

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxType1Adj`. -/
theorem auxType1Adj_def {G : SimpleGraph V} {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (u v : auxPartA F' ⊕ auxPartB F') :
    auxType1Adj u v =
      (∃ a b, ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧
        a.1 = b.1) := by
  rfl

/-- Characterization of `auxType1Adj` between `Sum.inl a` and `Sum.inr b`. -/
@[simp, grind =]
theorem auxType1Adj_inl_inr {G : SimpleGraph V} {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (a : auxPartA F') (b : auxPartB F') :
    auxType1Adj (Sum.inl a) (Sum.inr b) ↔ a.1 = b.1 := by
  rw [auxType1Adj_def]
  refine ⟨?_, fun hab ↦ ⟨a, b, Or.inl ⟨rfl, rfl⟩, hab⟩⟩
  rintro ⟨_, _, ⟨ha, hb⟩ | ⟨ha, _⟩, hab⟩
  · cases ha; cases hb; exact hab
  · cases ha

/-- Characterization of `auxType1Adj` between `Sum.inr b` and `Sum.inl a`. -/
@[simp, grind =]
theorem auxType1Adj_inr_inl {G : SimpleGraph V} {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (b : auxPartB F') (a : auxPartA F') :
    auxType1Adj (Sum.inr b) (Sum.inl a) ↔ a.1 = b.1 := by
  rw [auxType1Adj_def]
  refine ⟨?_, fun hab ↦ ⟨a, b, Or.inr ⟨rfl, rfl⟩, hab⟩⟩
  rintro ⟨_, _, ⟨hb, _⟩ | ⟨hb, ha⟩, hab⟩
  · cases hb
  · cases hb; cases ha; exact hab

/-- `auxType1Adj` never holds between two left-part vertices `Sum.inl`. -/
@[simp]
theorem not_auxType1Adj_inl_inl {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (a₁ a₂ : auxPartA F') :
    ¬ auxType1Adj (Sum.inl a₁) (Sum.inl a₂) := by
  rw [auxType1Adj_def]; rintro ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩, -⟩ <;> cases h

/-- `auxType1Adj` never holds between two right-part vertices `Sum.inr`. -/
@[simp]
theorem not_auxType1Adj_inr_inr {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (b₁ b₂ : auxPartB F') :
    ¬ auxType1Adj (Sum.inr b₁) (Sum.inr b₂) := by
  rw [auxType1Adj_def]; rintro ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩, -⟩ <;> cases h

private lemma auxType1Adj_symm {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} {u v : auxPartA F' ⊕ auxPartB F'}
    (h : auxType1Adj u v) : auxType1Adj v u :=
  let ⟨a, b, huv, hab⟩ := h
  ⟨a, b, huv.symm.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩), hab⟩

private lemma auxType1Adj_irrefl {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (u : auxPartA F' ⊕ auxPartB F') :
    ¬ auxType1Adj u u := by
  rcases u with a | b <;> simp

/-- Type-4 adjacency on `auxPartA F' ⊕ auxPartB F'`: pullback of `G.Adj` along `auxPhi`. -/
def auxType4Adj (G : SimpleGraph V) {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (u v : auxPartA F' ⊕ auxPartB F') : Prop :=
  G.Adj (auxPhi u) (auxPhi v)

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxType4Adj`. -/
theorem auxType4Adj_def (G : SimpleGraph V) {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    (u v : auxPartA F' ⊕ auxPartB F') :
    auxType4Adj G u v = G.Adj (auxPhi u) (auxPhi v) := by
  rfl

/-- Logical characterization of `Papers.arxiv_2411_12659.auxType4Adj`. -/
@[simp, grind =]
theorem auxType4Adj_iff {G : SimpleGraph V} {s : ℕ} {F' : Finset (pathGraph (s + 1) ↪g G)}
    {u v : auxPartA F' ⊕ auxPartB F'} :
    auxType4Adj G u v ↔ G.Adj (auxPhi u) (auxPhi v) := by
  rfl

/-- For `1 ≤ s`, every edge of `auxGraphH F'` is a type-4 edge (`G.Adj (auxPhi u) (auxPhi v)`). -/
theorem auxType4Adj_of_auxGraphH_adj {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    {F' : Finset (pathGraph (s + 1) ↪g G)} {u v : auxPartA F' ⊕ auxPartB F'}
    (hadj : (auxGraphH F').Adj u v) :
    auxType4Adj G u v := by
  have hp : (pathGraph (s + 1)).Adj ⟨s - 1, Nat.sub_lt_succ s 1⟩ ⟨s, Nat.lt_succ_self s⟩ :=
    pathGraph_adj.mpr (Or.inl (by dsimp; omega))
  rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
  · exact False.elim (not_auxGraphH_adj_inl_inl a₁ a₂ hadj)
  · obtain ⟨f, _, hfa, hfb⟩ := (auxGraphH_adj_inl_inr a₁ b₂).mp hadj
    rw [auxType4Adj_iff, auxPhi_inl, auxPhi_inr, ← hfa, ← hfb]
    exact f.map_rel_iff.mpr hp
  · obtain ⟨f, _, hfa, hfb⟩ := (auxGraphH_adj_inr_inl b₁ a₂).mp hadj
    rw [auxType4Adj_iff, auxPhi_inr, auxPhi_inl, ← hfa, ← hfb]
    exact (f.map_rel_iff.mpr hp).symm
  · exact False.elim (not_auxGraphH_adj_inr_inr b₁ b₂ hadj)

end AuxTypes1And4

section AuxGraphGamma

variable {V : Type*} [DecidableEq V]

/-- Type-2 adjacency on `auxPartA F' ⊕ auxPartB F'`: joins `Sum.inl a` and `Sum.inr b` when
`a.1 ≠ b.1` and at least `ε' * γ * t` paths in `Py b` have an internal vertex `G`-adjacent to
`a.1`. -/
def auxType2Adj {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') : Prop :=
  ∃ a b, ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧ a.1 ≠ b.1 ∧
    ε' * γ * t ≤
      (#((Py b).filter fun f ↦
        ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) a.1) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxType2Adj`. -/
theorem auxType2Adj_def {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') :
    auxType2Adj Py ε' γ t u v =
      (∃ a b, ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧ a.1 ≠ b.1 ∧
        ε' * γ * t ≤
          (#((Py b).filter fun f ↦
            ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) a.1) : ℝ)) := by
  rfl

/-- Characterization of `auxType2Adj` between `Sum.inl a` and `Sum.inr b`. -/
@[simp, grind =]
theorem auxType2Adj_inl_inr {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (a : auxPartA F') (b : auxPartB F') :
    auxType2Adj Py ε' γ t (Sum.inl a) (Sum.inr b) ↔
      a.1 ≠ b.1 ∧ ε' * γ * t ≤
        (#((Py b).filter fun f ↦
          ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) a.1) : ℝ) := by
  rw [auxType2Adj_def]
  refine ⟨?_, fun h ↦ ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩⟩
  rintro ⟨_, _, ⟨ha, hb⟩ | ⟨ha, _⟩, h⟩
  · cases ha; cases hb; exact h
  · cases ha

/-- Characterization of `auxType2Adj` between `Sum.inr b` and `Sum.inl a`. -/
@[simp, grind =]
theorem auxType2Adj_inr_inl {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (b : auxPartB F') (a : auxPartA F') :
    auxType2Adj Py ε' γ t (Sum.inr b) (Sum.inl a) ↔
      a.1 ≠ b.1 ∧ ε' * γ * t ≤
        (#((Py b).filter fun f ↦
          ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) a.1) : ℝ) := by
  rw [auxType2Adj_def]
  refine ⟨?_, fun h ↦ ⟨a, b, Or.inr ⟨rfl, rfl⟩, h⟩⟩
  rintro ⟨_, _, ⟨hb, _⟩ | ⟨hb, ha⟩, h⟩
  · cases hb
  · cases hb; cases ha; exact h

/-- `auxType2Adj` never holds between two left-part vertices `Sum.inl`. -/
@[simp]
theorem not_auxType2Adj_inl_inl {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) (a₁ a₂ : auxPartA F') :
    ¬ auxType2Adj Py ε' γ t (Sum.inl a₁) (Sum.inl a₂) := by
  rw [auxType2Adj_def]; rintro ⟨_, _, ⟨_, h⟩ | ⟨h, _⟩, -⟩ <;> cases h

/-- `auxType2Adj` never holds between two right-part vertices `Sum.inr`. -/
@[simp]
theorem not_auxType2Adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) (b₁ b₂ : auxPartB F') :
    ¬ auxType2Adj Py ε' γ t (Sum.inr b₁) (Sum.inr b₂) := by
  rw [auxType2Adj_def]; rintro ⟨_, _, ⟨h, _⟩ | ⟨_, h⟩, -⟩ <;> cases h

/-- Symmetry of `auxType2Adj`. -/
theorem auxType2Adj_symm {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {ε' γ t : ℝ}
    {u v : auxPartA F' ⊕ auxPartB F'} (h : auxType2Adj Py ε' γ t u v) :
    auxType2Adj Py ε' γ t v u := by
  rw [auxType2Adj_def] at h ⊢
  obtain ⟨a, b, huv, hne, hge⟩ := h
  exact ⟨a, b, huv.symm.imp (fun h' ↦ ⟨h'.2, h'.1⟩) (fun h' ↦ ⟨h'.2, h'.1⟩), hne, hge⟩

private lemma auxType2Adj_irrefl {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u : auxPartA F' ⊕ auxPartB F') : ¬ auxType2Adj Py ε' γ t u u := by
  rcases u with a | b <;> simp

/-- Type-3 adjacency on `auxPartA F' ⊕ auxPartB F'`: joins distinct `Sum.inr b₁` and `Sum.inr b₂`
when at least `ε' * γ * t` paths in `Py b₁` have an internal vertex `G`-adjacent to `b₂.1` or
symmetrically in `Py b₂` to `b₁.1`. -/
def auxType3Adj {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') : Prop :=
  ∃ b₁ b₂, b₁ ≠ b₂ ∧ u = Sum.inr b₁ ∧ v = Sum.inr b₂ ∧
    (ε' * γ * t ≤
      (#((Py b₁).filter fun f ↦
        ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₂.1) : ℝ) ∨
    ε' * γ * t ≤
      (#((Py b₂).filter fun f ↦
        ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₁.1) : ℝ))

/-- Definitional expansion of `Papers.arxiv_2411_12659.auxType3Adj`. -/
theorem auxType3Adj_def {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') :
    auxType3Adj Py ε' γ t u v =
      (∃ b₁ b₂, b₁ ≠ b₂ ∧ u = Sum.inr b₁ ∧ v = Sum.inr b₂ ∧
        (ε' * γ * t ≤
          (#((Py b₁).filter fun f ↦
            ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₂.1) : ℝ) ∨
        ε' * γ * t ≤
          (#((Py b₂).filter fun f ↦
            ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₁.1) : ℝ))) := by
  rfl

/-- Characterization of `auxType3Adj` between right-part vertices `Sum.inr b₁` and
`Sum.inr b₂`. -/
@[simp, grind =]
theorem auxType3Adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) (b₁ b₂ : auxPartB F') :
    auxType3Adj Py ε' γ t (Sum.inr b₁) (Sum.inr b₂) ↔
      b₁ ≠ b₂ ∧
        (ε' * γ * t ≤
          (#((Py b₁).filter fun f ↦
            ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₂.1) : ℝ) ∨
        ε' * γ * t ≤
          (#((Py b₂).filter fun f ↦
            ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) b₁.1) : ℝ)) := by
  rw [auxType3Adj_def]
  exact ⟨by rintro ⟨_, _, hne, h1, h2, hor⟩; cases h1; cases h2; exact ⟨hne, hor⟩,
    fun ⟨hne, hor⟩ ↦ ⟨b₁, b₂, hne, rfl, rfl, hor⟩⟩

/-- `auxType3Adj` never holds when the left argument lies in `Sum.inl`. -/
@[simp]
theorem not_auxType3Adj_inl_left {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (a : auxPartA F') (v : auxPartA F' ⊕ auxPartB F') :
    ¬ auxType3Adj Py ε' γ t (Sum.inl a) v := by
  rw [auxType3Adj_def]; rintro ⟨_, _, _, h, -⟩; cases h

/-- `auxType3Adj` never holds when the right argument lies in `Sum.inl`. -/
@[simp]
theorem not_auxType3Adj_inl_right {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u : auxPartA F' ⊕ auxPartB F') (a : auxPartA F') :
    ¬ auxType3Adj Py ε' γ t u (Sum.inl a) := by
  rw [auxType3Adj_def]; rintro ⟨_, _, _, _, h, -⟩; cases h

private lemma auxType3Adj_symm {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {ε' γ t : ℝ}
    {u v : auxPartA F' ⊕ auxPartB F'} (h : auxType3Adj Py ε' γ t u v) :
    auxType3Adj Py ε' γ t v u := by
  obtain ⟨b₁, b₂, hne, rfl, rfl, hor⟩ := h; exact ⟨b₂, b₁, hne.symm, rfl, rfl, hor.symm⟩

private lemma auxType3Adj_irrefl {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u : auxPartA F' ⊕ auxPartB F') : ¬ auxType3Adj Py ε' γ t u u := by
  rcases u with a | b <;> simp

/-- Auxiliary host graph `Γ` on `auxPartA F' ⊕ auxPartB F'` whose edge relation is the union of
type-1, type-2, type-3, and type-4 adjacencies. -/
def auxGraphGamma (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) :
    SimpleGraph (auxPartA F' ⊕ auxPartB F') where
  Adj u v :=
    auxType1Adj u v ∨ auxType2Adj Py ε' γ t u v ∨ auxType3Adj Py ε' γ t u v ∨ auxType4Adj G u v
  symm := ⟨fun _ _ h ↦ h.imp auxType1Adj_symm
    (fun h2 ↦ h2.imp auxType2Adj_symm
      (fun h3 ↦ h3.imp auxType3Adj_symm fun h4 ↦ h4.symm))⟩
  loopless := ⟨fun u h ↦ h.elim (auxType1Adj_irrefl u) fun h2 ↦ h2.elim
    (auxType2Adj_irrefl Py ε' γ t u) fun h3 ↦ h3.elim (auxType3Adj_irrefl Py ε' γ t u)
      (G.loopless.irrefl (auxPhi u))⟩

/-- Definitional expansion of adjacency in `Papers.arxiv_2411_12659.auxGraphGamma`. -/
theorem auxGraphGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') :
    (auxGraphGamma G F' Py ε' γ t).Adj u v =
      (auxType1Adj u v ∨ auxType2Adj Py ε' γ t u v ∨
        auxType3Adj Py ε' γ t u v ∨ auxType4Adj G u v) := by
  rfl

/-- Logical characterization of adjacency in `Papers.arxiv_2411_12659.auxGraphGamma`. -/
@[simp, grind =]
theorem auxGraphGamma_adj {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {ε' γ t : ℝ}
    {u v : auxPartA F' ⊕ auxPartB F'} :
    (auxGraphGamma G F' Py ε' γ t).Adj u v ↔
      auxType1Adj u v ∨ auxType2Adj Py ε' γ t u v ∨
        auxType3Adj Py ε' γ t u v ∨ auxType4Adj G u v := by
  rfl

/-- `auxGraphH F'` is a spanning subgraph of `auxGraphGamma G F' Py ε' γ t`. -/
theorem auxGraphH_le_auxGraphGamma (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) :
    auxGraphH F' ≤ auxGraphGamma G F' Py ε' γ t := by
  intro u v hadj; rw [auxGraphGamma_adj]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rcases u with a₁ | b₁ <;> rcases v with a₂ | b₂
    · exact False.elim (not_auxGraphH_adj_inl_inl a₁ a₂ hadj)
    · obtain ⟨f, _, hfa, hfb⟩ := (auxGraphH_adj_inl_inr a₁ b₂).mp hadj
      exact Or.inl ((auxType1Adj_inl_inr a₁ b₂).mpr (hfa.symm.trans hfb))
    · obtain ⟨f, _, hfa, hfb⟩ := (auxGraphH_adj_inr_inl b₁ a₂).mp hadj
      exact Or.inl ((auxType1Adj_inr_inl b₁ a₂).mpr (hfa.symm.trans hfb))
    · exact False.elim (not_auxGraphH_adj_inr_inr b₁ b₂ hadj)
  · exact Or.inr (Or.inr (Or.inr (auxType4Adj_of_auxGraphH_adj hs_pos hadj)))

end AuxGraphGamma

end Papers.arxiv_2411_12659
