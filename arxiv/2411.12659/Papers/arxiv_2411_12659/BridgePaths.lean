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

public import Papers.arxiv_2411_12659.AuxiliaryGraphs
public import Papers.arxiv_2411_12659.PathGluing

import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparse.InducedTree
import Mathlib.Tactic.Linarith
import Papers.arxiv_2411_12659.AuxiliarySparseness

/-!
# Pruned Auxiliary Subgraph, Induced Bridge Paths, and Cycle Gluing

This module formalizes Section 5.3 of Ding, Gao, Liu, Luan, and Sun,
*"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), using only standard Lean
axioms:

1. **Pruned bipartite subgraph `H'` (`Papers.arxiv_2411_12659.auxGraphHPrime`)**: obtained from
   `auxGraphH F'` by deleting all type-2 edges of `auxGraphGamma`, retaining at least
   `#H.edgeFinset - |E₂|` edges (`Papers.arxiv_2411_12659.card_edgeFinset_auxGraphHPrime_ge`).
2. **Projected bridge paths (`Papers.arxiv_2411_12659.inducedPath_of_auxGraphHPrime_path`)**:
   every `Γ`-induced path in `H'` with endpoints in `auxPartB F'` projects under `auxPhi` to an
   induced path `p` in `G` that avoids `x`, has no edges to `x`, and meets few paths in `Py b₁`
   and `Py b_m`.
3. **Gluing into an induced `2 * ℓ`-cycle**
   (`Papers.arxiv_2411_12659.exists_glued_inducedCycle_of_auxGraphHPrime_path`,
   `Papers.arxiv_2411_12659.hasInducedCycle_of_pruned_badAdmissible_family`): sieving `Py b₁` and
   `Py b_m` against `p`, applying `(1 - ε₀, β * t)`-local sparseness to find two internally
   non-adjacent paths, and combining with host-induced path embedding in `(H', Γ)` yields an
   induced cycle of length `2 * ℓ` in `G`.

## Main declarations

* `Papers.arxiv_2411_12659.auxGraphHPrime`,
  `Papers.arxiv_2411_12659.auxGraphHPrime_le_auxGraphH`,
  `Papers.arxiv_2411_12659.auxGraphHPrime_le_auxGraphGamma`,
  `Papers.arxiv_2411_12659.card_edgeFinset_auxGraphHPrime_ge`.
* `Papers.arxiv_2411_12659.inducedPath_of_auxGraphHPrime_path`.
* `Papers.arxiv_2411_12659.exists_glued_inducedCycle_of_auxGraphHPrime_path`.
* `Papers.arxiv_2411_12659.hasInducedCycle_of_pruned_badAdmissible_family`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 5.3):
* : `Papers.arxiv_2411_12659.auxGraphHPrime`,
  `Papers.arxiv_2411_12659.card_edgeFinset_auxGraphHPrime_ge`,
  `Papers.arxiv_2411_12659.inducedPath_of_auxGraphHPrime_path`.
* : `Papers.arxiv_2411_12659.exists_glued_inducedCycle_of_auxGraphHPrime_path`,
  `Papers.arxiv_2411_12659.hasInducedCycle_of_pruned_badAdmissible_family`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Pruned Bipartite Subgraph `auxGraphHPrime` -/

section AuxGraphHPrime

variable {V : Type*} [DecidableEq V]

/-- Spanning subgraph `H'` of `auxGraphH F'` obtained by removing all type-2 edges of
`auxGraphGamma`. -/
def auxGraphHPrime (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) :
    SimpleGraph (auxPartA F' ⊕ auxPartB F') where
  Adj u v := (auxGraphH F').Adj u v ∧ ¬ auxType2Adj Py ε' γ t u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h2 ↦ h.2 (auxType2Adj_symm h2)⟩⟩
  loopless := ⟨fun u h ↦ (auxGraphH F').loopless.irrefl u h.1⟩

/-- Definitional expansion of adjacency in `Papers.arxiv_2411_12659.auxGraphHPrime`. -/
theorem auxGraphHPrime_def (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') :
    (auxGraphHPrime G F' Py ε' γ t).Adj u v =
      ((auxGraphH F').Adj u v ∧ ¬ auxType2Adj Py ε' γ t u v) := by
  rfl

/-- Logical characterization of adjacency in `Papers.arxiv_2411_12659.auxGraphHPrime`. -/
@[simp, grind =]
theorem auxGraphHPrime_adj {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {ε' γ t : ℝ}
    {u v : auxPartA F' ⊕ auxPartB F'} :
    (auxGraphHPrime G F' Py ε' γ t).Adj u v ↔
      (auxGraphH F').Adj u v ∧ ¬ auxType2Adj Py ε' γ t u v := by
  rfl

/-- `auxGraphHPrime` is a spanning subgraph of `auxGraphH`. -/
theorem auxGraphHPrime_le_auxGraphH (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) :
    auxGraphHPrime G F' Py ε' γ t ≤ auxGraphH F' :=
  fun _ _ h ↦ (auxGraphHPrime_adj.mp h).1

/-- `auxGraphHPrime` is a spanning subgraph of `auxGraphGamma`. -/
theorem auxGraphHPrime_le_auxGraphGamma (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) :
    auxGraphHPrime G F' Py ε' γ t ≤ auxGraphGamma G F' Py ε' γ t :=
  (auxGraphHPrime_le_auxGraphH G F' Py ε' γ t).trans (auxGraphH_le_auxGraphGamma G F' Py ε' γ t)

/-- `auxGraphHPrime` has no edges inside `auxPartA`. -/
theorem not_auxGraphHPrime_adj_inl_inl {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) (a₁ a₂ : auxPartA F') :
    ¬ (auxGraphHPrime G F' Py ε' γ t).Adj (Sum.inl a₁) (Sum.inl a₂) :=
  fun h ↦ not_auxGraphH_adj_inl_inl a₁ a₂ (auxGraphHPrime_adj.mp h).1

/-- `auxGraphHPrime` has no edges inside `auxPartB`. -/
theorem not_auxGraphHPrime_adj_inr_inr {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ) (b₁ b₂ : auxPartB F') :
    ¬ (auxGraphHPrime G F' Py ε' γ t).Adj (Sum.inr b₁) (Sum.inr b₂) :=
  fun h ↦ not_auxGraphH_adj_inr_inr b₁ b₂ (auxGraphHPrime_adj.mp h).1

/-- Deleting type-2 edges from `auxGraphH F'` loses at most the number of undirected type-2 edges
of `auxGraphGamma`. -/
theorem card_edgeFinset_auxGraphHPrime_ge (G : SimpleGraph V) [DecidableRel G.Adj] {s : ℕ}
    (F' : Finset (pathGraph (s + 1) ↪g G))
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    [DecidableRel (auxGraphH F').Adj] [DecidableRel (auxGraphHPrime G F' Py ε' γ t).Adj] :
    (#(auxGraphH F').edgeFinset : ℝ) -
        ({e : Sym2 (auxPartA F' ⊕ auxPartB F') |
          ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard : ℝ) ≤
      (#(auxGraphHPrime G F' Py ε' γ t).edgeFinset : ℝ) := by
  let H := auxGraphH F'; let H' := auxGraphHPrime G F' Py ε' γ t
  have hpart : #H.edgeFinset ≤ #(H.edgeFinset \ H'.edgeFinset) + #H'.edgeFinset := by
    have hsub : H.edgeFinset ⊆ (H.edgeFinset \ H'.edgeFinset) ∪ H'.edgeFinset := by
      rw [sdiff_union_self_eq_union]; exact subset_union_left
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsdiff : #(H.edgeFinset \ H'.edgeFinset) ≤
      {e : Sym2 (auxPartA F' ⊕ auxPartB F') |
        ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨u, v⟩ he; obtain ⟨hH, hnotH'⟩ := mem_sdiff.mp (mem_coe.mp he)
    rw [mem_edgeFinset] at hH hnotH'
    exact ⟨u, v, rfl, by by_contra hn2; exact hnotH' (auxGraphHPrime_adj.mpr ⟨hH, hn2⟩)⟩
  have hpartR : (#H.edgeFinset : ℝ) ≤
      ({e : Sym2 (auxPartA F' ⊕ auxPartB F') |
        ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard : ℝ) + (#H'.edgeFinset : ℝ) := by
    exact_mod_cast hpart.trans (Nat.add_le_add_right hsdiff _)
  linarith

end AuxGraphHPrime

/-! ### 2. Projected Bridge Paths and Induced Cycle Gluing -/

section BridgePathsAndGluing

private lemma disjoint_internal_images_bridge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} {f₁ f₂ : pathGraph (s + 1) ↪g G}
    (hdisj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) :
    Disjoint ((univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f₁)
      ((univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f₂) := by
  rw [Finset.disjoint_left]; intro _ hv₁ hv₂
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv₁; obtain ⟨j, hj, hij⟩ := mem_image.mp hv₂
  obtain ⟨_, hi0, his⟩ := mem_filter.mp hi; obtain ⟨_, hj0, hjs⟩ := mem_filter.mp hj
  exact hdisj i j hi0 his hj0 hjs hij.symm

private lemma card_biUnion_internal_images_bridge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : ℕ} (hs : 1 ≤ s) (P : Finset (pathGraph (s + 1) ↪g G))
    (hdisj : ∀ f₁ ∈ P, ∀ f₂ ∈ P, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) :
    #(P.biUnion fun f ↦ (univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f) =
      #P * (s - 1) := by
  rw [card_biUnion (fun f₁ hf₁ f₂ hf₂ hne ↦
    disjoint_internal_images_bridge (hdisj f₁ hf₁ f₂ hf₂ hne))]
  have hInt : #(univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s) = s - 1 := by
    have hset : (univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s) =
        (univ : Finset (Fin (s - 1))).image fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (s + 1)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨h0, hs'⟩ ↦ ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        by rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
    rw [hset, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
      card_univ, Fintype.card_fin]
  have heach : ∀ f ∈ P,
      #((univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f) = s - 1 := fun f _ ↦ by
    rw [card_image_of_injective _ f.injective, hInt]
  rw [sum_congr rfl heach, sum_const, smul_eq_mul]

/-- Bridge-path projection properties: if `3 ≤ s`, all paths in `F'` start at `x`, each `Py b` is
pairwise internally vertex-disjoint, and
`z : pathGraph (m_even + 1) ↪g auxGraphGamma G F' Py ε' γ t` has all edges in `auxGraphHPrime` and
endpoints `Sum.inr b₁`, `Sum.inr b_m`, then projecting along `auxPhi` yields an induced
`m_even`-path `p : pathGraph (m_even + 1) ↪g G` such that:
(a) `p k = auxPhi (z k)` for every `k`;
(b) for `b ∈ {b₁, b_m}` and every `k` with `z k ≠ Sum.inr b`, strictly fewer than `ε' * γ * t`
    paths in `Py b` contain an internal vertex adjacent to `p k` in `G`;
(c) for `b ∈ {b₁, b_m}` and every `k` with `z k ≠ Sum.inr b`, at most one path in `Py b` contains
    `p k` as an internal vertex; and
(d) no vertex of `p` equals or is `G`-adjacent to `x`. -/
theorem inducedPath_of_auxGraphHPrime_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s m_even : ℕ} (hs : 3 ≤ s) {x : V}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (hF'_start : ∀ f ∈ F', f ⟨0, Nat.zero_lt_succ s⟩ = x)
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)}
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)
    {ε' γ t : ℝ} (z : pathGraph (m_even + 1) ↪g auxGraphGamma G F' Py ε' γ t)
    (hzH' : ∀ ⦃k₁ k₂ : Fin (m_even + 1)⦄, (pathGraph (m_even + 1)).Adj k₁ k₂ →
      (auxGraphHPrime G F' Py ε' γ t).Adj (z k₁) (z k₂))
    {b₁ b_m : auxPartB F'} (hz0 : z ⟨0, Nat.zero_lt_succ m_even⟩ = Sum.inr b₁)
    (hzm : z ⟨m_even, Nat.lt_succ_self m_even⟩ = Sum.inr b_m) :
    ∃ p : pathGraph (m_even + 1) ↪g G,
      (∀ k : Fin (m_even + 1), p k = auxPhi (z k)) ∧
      (∀ b : auxPartB F', (b = b₁ ∨ b = b_m) → ∀ k : Fin (m_even + 1), z k ≠ Sum.inr b →
        (#((Py b).filter fun f ↦
          ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) (p k)) : ℝ) < ε' * γ * t) ∧
      (∀ b : auxPartB F', (b = b₁ ∨ b = b_m) → ∀ k : Fin (m_even + 1), z k ≠ Sum.inr b →
        #((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ f i = p k) ≤ 1) ∧
      (∀ k : Fin (m_even + 1), p k ≠ x ∧ ¬ G.Adj x (p k)) := by
  have hadj_iff : ∀ k₁ k₂ : Fin (m_even + 1),
      G.Adj (auxPhi (z k₁)) (auxPhi (z k₂)) ↔ (pathGraph (m_even + 1)).Adj k₁ k₂ := fun k₁ k₂ ↦
    ⟨fun hadjG ↦ z.map_rel_iff.mp
        (auxGraphGamma_adj.mpr (Or.inr (Or.inr (Or.inr (auxType4Adj_iff.mpr hadjG))))),
      fun hadjP ↦ auxType4Adj_iff.mp
        (auxType4Adj_of_auxGraphH_adj (by omega) (auxGraphHPrime_adj.mp (hzH' hadjP)).1)⟩
  have hinj : Function.Injective (fun k : Fin (m_even + 1) ↦ auxPhi (z k)) := by
    intro k₁ k₂ heq; dsimp only at heq; by_contra hne
    by_cases hadjP : (pathGraph (m_even + 1)).Adj k₁ k₂
    · have hadjG := (hadj_iff k₁ k₂).mpr hadjP; rw [heq] at hadjG; exact G.loopless.irrefl _ hadjG
    · have htype1 : auxType1Adj (z k₁) (z k₂) := by
        rcases hzk₁ : z k₁ with a₁ | b'₁ <;> rcases hzk₂ : z k₂ with a₂ | b'₂
        · rw [hzk₁, hzk₂, auxPhi_inl, auxPhi_inl] at heq
          exact False.elim (hne (z.injective (by rw [hzk₁, hzk₂, Subtype.ext heq])))
        · rw [hzk₁, hzk₂, auxPhi_inl, auxPhi_inr] at heq
          exact (auxType1Adj_inl_inr a₁ b'₂).mpr heq
        · rw [hzk₁, hzk₂, auxPhi_inr, auxPhi_inl] at heq
          exact (auxType1Adj_inr_inl b'₁ a₂).mpr heq.symm
        · rw [hzk₁, hzk₂, auxPhi_inr, auxPhi_inr] at heq
          exact False.elim (hne (z.injective (by rw [hzk₁, hzk₂, Subtype.ext heq])))
      exact hadjP (z.map_rel_iff.mp (auxGraphGamma_adj.mpr (Or.inl htype1)))
  let p : pathGraph (m_even + 1) ↪g G :=
    { toFun := fun k ↦ auxPhi (z k), inj' := hinj, map_rel_iff' := fun {k₁ k₂} ↦ hadj_iff k₁ k₂ }
  refine ⟨p, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro b hb k hzk_ne
    obtain ⟨k₀, hzk₀⟩ : ∃ k₀ : Fin (m_even + 1), z k₀ = Sum.inr b :=
      hb.elim (fun h ↦ ⟨⟨0, Nat.zero_lt_succ m_even⟩, h ▸ hz0⟩)
        (fun h ↦ ⟨⟨m_even, Nat.lt_succ_self m_even⟩, h ▸ hzm⟩)
    have hphi_ne : auxPhi (z k) ≠ b.1 := by
      simpa [p, hzk₀] using p.injective.ne (fun h : k = k₀ ↦ hzk_ne (h ▸ hzk₀))
    by_contra! hge
    rcases hzk : z k with a | b'
    · rw [hzk, auxPhi_inl] at hphi_ne
      have h2 : auxType2Adj Py ε' γ t (z k) (z k₀) := by
        rw [hzk, hzk₀, auxType2Adj_inl_inr]; exact ⟨hphi_ne, by simpa [p, hzk] using hge⟩
      exact (auxGraphHPrime_adj.mp
        (hzH' (z.map_rel_iff.mp (auxGraphGamma_adj.mpr (Or.inr (Or.inl h2)))))).2 h2
    · have hb'_ne : b' ≠ b := fun h ↦ by subst h; exact hzk_ne hzk
      have h3 : auxType3Adj Py ε' γ t (z k₀) (z k) := by
        rw [hzk₀, hzk, auxType3Adj_inr_inr]
        exact ⟨hb'_ne.symm, Or.inl (by simpa [p, hzk] using hge)⟩
      have hadjH := (auxGraphHPrime_adj.mp
        (hzH' (z.map_rel_iff.mp (auxGraphGamma_adj.mpr (Or.inr (Or.inr (Or.inl h3))))))).1
      rw [hzk₀, hzk] at hadjH; exact not_auxGraphH_adj_inr_inr b b' hadjH
  · intro b _ k _
    refine card_le_one_iff.mpr fun {f₁ f₂} hf₁ hf₂ ↦ ?_
    obtain ⟨hf₁Py, i, hi0, his, hfi⟩ := mem_filter.mp hf₁
    obtain ⟨hf₂Py, j, hj0, hjs, hfj⟩ := mem_filter.mp hf₂
    by_contra hne
    exact hPy_disj b f₁ hf₁Py f₂ hf₂Py hne i j hi0 his hj0 hjs (hfi.trans hfj.symm)
  · intro k; change auxPhi (z k) ≠ x ∧ ¬ G.Adj x (auxPhi (z k))
    rcases z k with a | b
    · obtain ⟨f, hfF', hfa⟩ := mem_auxPartA.mp a.2
      rw [auxPhi_inl, ← hfa, ← hF'_start f hfF']
      refine ⟨f.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)), fun hadj ↦ ?_⟩
      have hadjP := pathGraph_adj.mp (f.map_rel_iff.mp hadj); dsimp at hadjP; omega
    · obtain ⟨f, hfF', hfb⟩ := mem_auxPartB.mp b.2
      rw [auxPhi_inr, ← hfb, ← hF'_start f hfF']
      refine ⟨f.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)), fun hadj ↦ ?_⟩
      have hadjP := pathGraph_adj.mp (f.map_rel_iff.mp hadj); dsimp at hadjP; omega

/-- Gluing two paths from `Py b₁` and `Py b_m` onto the projected `H'`-bridge path to form an
induced `2 * ℓ`-cycle in `G`. -/
theorem exists_glued_inducedCycle_of_auxGraphHPrime_path {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s ℓ : ℕ} (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) {x : V}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (hF'_start : ∀ f ∈ F', f ⟨0, Nat.zero_lt_succ s⟩ = x)
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {β γ t ε₀ ε' : ℝ}
    (hPy_sub : ∀ b : auxPartB F', Py b ⊆ F') (hPy_card : ∀ b : auxPartB F', γ * t ≤ (#(Py b) : ℝ))
    (hPy_end : ∀ b : auxPartB F', ∀ f ∈ Py b, f ⟨s, Nat.lt_succ_self s⟩ = b.1)
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)
    (ht : 0 < t) (hβt : 0 < β * t) (hβγ_half : 2 * β ≤ ((s - 1 : ℕ) : ℝ) * γ)
    (hprune_ub : ((2 * (ℓ - s) : ℕ) : ℝ) * (ε' * γ * t + 1) ≤ γ * t / 2)
    (hε₀_s : ε₀ * ((s - 1 : ℕ) : ℝ) ^ 2 < 1) (hG : G.IsLocallySparse (1 - ε₀) (β * t))
    (z : pathGraph (2 * (ℓ - s) + 1) ↪g auxGraphGamma G F' Py ε' γ t)
    (hzH' : ∀ ⦃k₁ k₂ : Fin (2 * (ℓ - s) + 1)⦄, (pathGraph (2 * (ℓ - s) + 1)).Adj k₁ k₂ →
      (auxGraphHPrime G F' Py ε' γ t).Adj (z k₁) (z k₂))
    {b₁ b_m : auxPartB F'} (hz0 : z ⟨0, Nat.zero_lt_succ _⟩ = Sum.inr b₁)
    (hzm : z ⟨2 * (ℓ - s), Nat.lt_succ_self _⟩ = Sum.inr b_m) :
    ∃ f₁ ∈ Py b₁, ∃ f₂ ∈ Py b_m, ∃ c : cycleGraph (2 * ℓ) ↪g G,
      Finset.univ.map c.toEmbedding =
        Finset.univ.map f₁.toEmbedding ∪ Finset.univ.map f₂.toEmbedding ∪
          Finset.univ.image (fun k ↦ auxPhi (z k)) := by
  obtain ⟨p, hp_eq, hp_adj_ub, hp_mem_ub, hx_p⟩ :=
    inducedPath_of_auxGraphHPrime_path hs hF'_start hPy_disj z hzH' hz0 hzm
  let m_even := 2 * (ℓ - s)
  let K₁ : Finset (Fin (m_even + 1)) := univ.filter fun k ↦ 0 < k.1
  let K₂ : Finset (Fin (m_even + 1)) := univ.filter fun k ↦ k.1 < m_even
  have hK₁_card : #K₁ = m_even := by
    have hset : K₁ =
        (univ : Finset (Fin m_even)).image fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (m_even + 1)) := by
      ext k; simp only [K₁, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        by rintro ⟨j, rfl⟩; dsimp; omega⟩
    rw [hset, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
      card_univ, Fintype.card_fin]
  have hK₂_card : #K₂ = m_even := by
    have hset : K₂ =
        (univ : Finset (Fin m_even)).image fun j ↦ (⟨j.1, by omega⟩ : Fin (m_even + 1)) := by
      ext k; simp only [K₂, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
    rw [hset, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      card_univ, Fintype.card_fin]
  let Bad (b : auxPartB F') (k : Fin (m_even + 1)) : Finset (pathGraph (s + 1) ↪g G) :=
    ((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) (p k)) ∪
    ((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ f i = p k)
  have hBad_card : ∀ b : auxPartB F', (b = b₁ ∨ b = b_m) →
      ∀ k : Fin (m_even + 1), z k ≠ Sum.inr b → (#(Bad b k) : ℝ) ≤ ε' * γ * t + 1 := by
    intro b hb k hzk
    have hR : (#(Bad b k) : ℝ) ≤
        (#((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) (p k)) : ℝ) +
        (#((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ f i = p k) : ℝ) := by
      exact_mod_cast card_union_le _ _
    have h2 : (#((Py b).filter fun f ↦ ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ f i = p k) : ℝ) ≤
        1 := by exact_mod_cast hp_mem_ub b hb k hzk
    linarith [(hp_adj_ub b hb k hzk).le]
  let Py₁' := Py b₁ \ K₁.biUnion (Bad b₁); let Py₂' := Py b_m \ K₂.biUnion (Bad b_m)
  have hPy₁'_ge : γ * t / 2 ≤ (#Py₁' : ℝ) := by
    have hpart : #(Py b₁) ≤ #Py₁' + #(K₁.biUnion (Bad b₁)) := by
      have hsub : Py b₁ ⊆ Py₁' ∪ K₁.biUnion (Bad b₁) := by
        dsimp only [Py₁']; rw [sdiff_union_self_eq_union]; exact subset_union_left
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hbiU : (#(K₁.biUnion (Bad b₁)) : ℝ) ≤ ((m_even : ℕ) : ℝ) * (ε' * γ * t + 1) := by
      have h1 : (#(K₁.biUnion (Bad b₁)) : ℝ) ≤ ∑ k ∈ K₁, (#(Bad b₁ k) : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∀ k ∈ K₁, (#(Bad b₁ k) : ℝ) ≤ ε' * γ * t + 1 := fun k hk ↦
        hBad_card b₁ (Or.inl rfl) k fun hzk ↦ by
          have hk_val := congrArg Fin.val (z.injective (hzk.trans hz0.symm))
          have hk_pos := (mem_filter.mp hk).2; dsimp at hk_val; omega
      exact h1.trans ((sum_le_sum h2).trans_eq (by rw [sum_const, hK₁_card, nsmul_eq_mul]))
    have hpartR : (#(Py b₁) : ℝ) ≤ (#Py₁' : ℝ) + (#(K₁.biUnion (Bad b₁)) : ℝ) := by
      exact_mod_cast hpart
    linarith [hPy_card b₁]
  have hPy₂'_ge : γ * t / 2 ≤ (#Py₂' : ℝ) := by
    have hpart : #(Py b_m) ≤ #Py₂' + #(K₂.biUnion (Bad b_m)) := by
      have hsub : Py b_m ⊆ Py₂' ∪ K₂.biUnion (Bad b_m) := by
        dsimp only [Py₂']; rw [sdiff_union_self_eq_union]; exact subset_union_left
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hbiU : (#(K₂.biUnion (Bad b_m)) : ℝ) ≤ ((m_even : ℕ) : ℝ) * (ε' * γ * t + 1) := by
      have h1 : (#(K₂.biUnion (Bad b_m)) : ℝ) ≤ ∑ k ∈ K₂, (#(Bad b_m k) : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∀ k ∈ K₂, (#(Bad b_m k) : ℝ) ≤ ε' * γ * t + 1 := fun k hk ↦
        hBad_card b_m (Or.inr rfl) k fun hzk ↦ by
          have hk_val := congrArg Fin.val (z.injective (hzk.trans hzm.symm))
          have hk_lt := (mem_filter.mp hk).2; dsimp [m_even] at hk_val hk_lt; omega
      exact h1.trans ((sum_le_sum h2).trans_eq (by rw [sum_const, hK₂_card, nsmul_eq_mul]))
    have hpartR : (#(Py b_m) : ℝ) ≤ (#Py₂' : ℝ) + (#(K₂.biUnion (Bad b_m)) : ℝ) := by
      exact_mod_cast hpart
    linarith [hPy_card b_m]
  let If (f : pathGraph (s + 1) ↪g G) : Finset V :=
    (univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f
  let V₁ : Finset V := Py₁'.biUnion If; let V₂ : Finset V := Py₂'.biUnion If
  have hV₁_card : (#V₁ : ℝ) = ((s - 1 : ℕ) : ℝ) * (#Py₁' : ℝ) := by
    have hnat := card_biUnion_internal_images_bridge (by omega) Py₁'
      (fun f₁ hf₁ f₂ hf₂ hne ↦ hPy_disj b₁ f₁ (sdiff_subset hf₁) f₂ (sdiff_subset hf₂) hne)
    exact (Nat.cast_inj.mpr hnat).trans (by push_cast; ring)
  have hV₂_card : (#V₂ : ℝ) = ((s - 1 : ℕ) : ℝ) * (#Py₂' : ℝ) := by
    have hnat := card_biUnion_internal_images_bridge (by omega) Py₂'
      (fun f₁ hf₁ f₂ hf₂ hne ↦ hPy_disj b_m f₁ (sdiff_subset hf₁) f₂ (sdiff_subset hf₂) hne)
    exact (Nat.cast_inj.mpr hnat).trans (by push_cast; ring)
  have hV₁_ge : β * t ≤ (#V₁ : ℝ) := by
    rw [hV₁_card]
    exact (by ring : β * t = (2 * β) * (t / 2)).le.trans
      ((mul_le_mul_of_nonneg_right hβγ_half (by positivity)).trans
        ((by ring : _ = ((s - 1 : ℕ) : ℝ) * (γ * t / 2)).le.trans
          (mul_le_mul_of_nonneg_left hPy₁'_ge (Nat.cast_nonneg _))))
  have hV₂_ge : β * t ≤ (#V₂ : ℝ) := by
    rw [hV₂_card]
    exact (by ring : β * t = (2 * β) * (t / 2)).le.trans
      ((mul_le_mul_of_nonneg_right hβγ_half (by positivity)).trans
        ((by ring : _ = ((s - 1 : ℕ) : ℝ) * (γ * t / 2)).le.trans
          (mul_le_mul_of_nonneg_left hPy₂'_ge (Nat.cast_nonneg _))))
  have hex_pair : ∃ f₁ ∈ Py₁', ∃ f₂ ∈ Py₂',
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → ¬ G.Adj (f₁ i) (f₂ j) := by
    by_contra hno; push Not at hno
    let Block (q : (pathGraph (s + 1) ↪g G) × (pathGraph (s + 1) ↪g G)) : Finset (V × V) :=
      (If q.1 ×ˢ If q.2).filter fun vw ↦ G.Adj vw.1 vw.2
    have hBlock_disj : ((Py₁' ×ˢ Py₂' : Finset _) : Set _).PairwiseDisjoint Block := by
      rintro ⟨f₁, f₂⟩ hq ⟨f₁', f₂'⟩ hq' hne
      obtain ⟨hf₁, hf₂⟩ := mem_product.mp hq; obtain ⟨hf₁', hf₂'⟩ := mem_product.mp hq'
      change Disjoint (Block (f₁, f₂)) (Block (f₁', f₂')); rw [Finset.disjoint_left]
      rintro ⟨v, w⟩ hvw hvw'
      obtain ⟨hv, hw⟩ := mem_product.mp (mem_filter.mp hvw).1
      obtain ⟨hv', hw'⟩ := mem_product.mp (mem_filter.mp hvw').1
      have heq₁ : f₁ = f₁' := by
        by_contra hne₁
        exact Finset.disjoint_left.mp (disjoint_internal_images_bridge
          (hPy_disj b₁ f₁ (sdiff_subset hf₁) f₁' (sdiff_subset hf₁') hne₁)) hv hv'
      have heq₂ : f₂ = f₂' := by
        by_contra hne₂
        exact Finset.disjoint_left.mp (disjoint_internal_images_bridge
          (hPy_disj b_m f₂ (sdiff_subset hf₂) f₂' (sdiff_subset hf₂') hne₂)) hw hw'
      exact hne (Prod.ext heq₁ heq₂)
    have hBlock_sub : (Py₁' ×ˢ Py₂').biUnion Block ⊆ G.interedges V₁ V₂ := by
      rintro ⟨v, w⟩ hvw; obtain ⟨⟨f₁, f₂⟩, hq, hmem⟩ := mem_biUnion.mp hvw
      obtain ⟨hf₁, hf₂⟩ := mem_product.mp hq; obtain ⟨hprod, hadj⟩ := mem_filter.mp hmem
      obtain ⟨hv, hw⟩ := mem_product.mp hprod
      exact G.mk_mem_interedges_iff.mpr
        ⟨mem_biUnion.mpr ⟨f₁, hf₁, hv⟩, mem_biUnion.mpr ⟨f₂, hf₂, hw⟩, hadj⟩
    have hBlock_pos : ∀ q ∈ Py₁' ×ˢ Py₂', 1 ≤ #(Block q) := by
      rintro ⟨f₁, f₂⟩ hq; obtain ⟨hf₁, hf₂⟩ := mem_product.mp hq
      obtain ⟨i, j, hi0, his, hj0, hjs, hadj⟩ := hno f₁ hf₁ f₂ hf₂
      exact card_pos.mpr ⟨(f₁ i, f₂ j), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem f₁ (mem_filter.mpr ⟨mem_univ i, hi0, his⟩),
          mem_image_of_mem f₂ (mem_filter.mpr ⟨mem_univ j, hj0, hjs⟩)⟩, hadj⟩⟩
    have hinter_ge_nat : #Py₁' * #Py₂' ≤ #(G.interedges V₁ V₂) :=
      (by simp [card_product] : #Py₁' * #Py₂' = ∑ _q ∈ Py₁' ×ˢ Py₂', 1).le.trans
        ((sum_le_sum hBlock_pos).trans
          ((card_biUnion hBlock_disj).symm.le.trans (card_le_card hBlock_sub)))
    have hinter_ge : (#Py₁' : ℝ) * (#Py₂' : ℝ) ≤ (#(G.interedges V₁ V₂) : ℝ) := by
      exact_mod_cast hinter_ge_nat
    have hsp := hG.card_interedges_le hV₁_ge hV₂_ge
    rw [show 1 - (1 - ε₀) = ε₀ by ring, hV₁_card, hV₂_card] at hsp
    have hPy_prod_pos : 0 < (#Py₁' : ℝ) * (#Py₂' : ℝ) := by
      have hV₁_pos := hβt.trans_le hV₁_ge; have hV₂_pos := hβt.trans_le hV₂_ge
      rw [hV₁_card] at hV₁_pos; rw [hV₂_card] at hV₂_pos
      have hs1_nn : 0 ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_pos (pos_of_mul_pos_right hV₁_pos hs1_nn) (pos_of_mul_pos_right hV₂_pos hs1_nn)
    have hstrict : ε₀ * (((s - 1 : ℕ) : ℝ) * (#Py₁' : ℝ)) * (((s - 1 : ℕ) : ℝ) * (#Py₂' : ℝ)) <
        1 * ((#Py₁' : ℝ) * (#Py₂' : ℝ)) :=
      (by ring : _ = (ε₀ * ((s - 1 : ℕ) : ℝ) ^ 2) * ((#Py₁' : ℝ) * (#Py₂' : ℝ))).le.trans_lt
        (mul_lt_mul_of_pos_right hε₀_s hPy_prod_pos)
    linarith
  obtain ⟨f₁, hf₁_mem, f₂, hf₂_mem, hno_int_adj⟩ := hex_pair
  obtain ⟨hf₁Py, hf₁_good⟩ := mem_sdiff.mp hf₁_mem
  obtain ⟨hf₂Py, hf₂_good⟩ := mem_sdiff.mp hf₂_mem
  have hf₁0 : f₁ ⟨0, by omega⟩ = x := hF'_start f₁ (hPy_sub b₁ hf₁Py)
  have hf₂0 : f₂ ⟨0, by omega⟩ = x := hF'_start f₂ (hPy_sub b_m hf₂Py)
  have hf₁s : f₁ ⟨s, by omega⟩ = p ⟨0, by omega⟩ := by
    rw [hPy_end b₁ f₁ hf₁Py, hp_eq, hz0, auxPhi_inr]
  have hf₂s : f₂ ⟨s, by omega⟩ = p ⟨2 * (ℓ - s), by omega⟩ := by
    rw [hPy_end b_m f₂ hf₂Py, hp_eq, hzm, auxPhi_inr]
  have hf₁_p : ∀ (i : Fin (s + 1)), 0 < i.1 → i.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), 0 < k.1 → f₁ i ≠ p k ∧ ¬ G.Adj (f₁ i) (p k) :=
    fun i hi0 his k hk0 ↦ ⟨fun heq ↦ hf₁_good (mem_biUnion.mpr
        ⟨k, mem_filter.mpr ⟨mem_univ k, hk0⟩,
          mem_union.mpr (Or.inr (mem_filter.mpr ⟨hf₁Py, i, hi0, his, heq⟩))⟩),
      fun hadj ↦ hf₁_good (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk0⟩,
        mem_union.mpr (Or.inl (mem_filter.mpr ⟨hf₁Py, i, hi0, his, hadj⟩))⟩)⟩
  have hf₂_p : ∀ (j : Fin (s + 1)), 0 < j.1 → j.1 < s →
      ∀ (k : Fin (2 * (ℓ - s) + 1)), k.1 < 2 * (ℓ - s) → f₂ j ≠ p k ∧ ¬ G.Adj (f₂ j) (p k) :=
    fun j hj0 hjs k hkm ↦ ⟨fun heq ↦ hf₂_good (mem_biUnion.mpr
        ⟨k, mem_filter.mpr ⟨mem_univ k, hkm⟩,
          mem_union.mpr (Or.inr (mem_filter.mpr ⟨hf₂Py, j, hj0, hjs, heq⟩))⟩),
      fun hadj ↦ hf₂_good (mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hkm⟩,
        mem_union.mpr (Or.inl (mem_filter.mpr ⟨hf₂Py, j, hj0, hjs, hadj⟩))⟩)⟩
  let c := gluedCycleEmbedding hs hsℓ p f₁ f₂ hf₁0 hf₁s hf₂0 hf₂s hx_p hf₁_p hf₂_p hno_int_adj
  have hp_map : univ.map p.toEmbedding = univ.image (fun k ↦ auxPhi (z k)) := by
    ext v; simp [hp_eq]
  exact ⟨f₁, hf₁Py, f₂, hf₂Py, c, (map_gluedCycleEmbedding ..).trans (by rw [hp_map])⟩

/-- **Section 5 Pipeline Theorem**: for `3 ≤ s ≤ ℓ`, under `0 < ε₀ ≤ ε_max` and `M_γ * β ≤ γ`
(`0 < t`), if `G` is `(1 - ε₀, β * t)`-locally sparse and `F'` is a nonempty finite family of
induced `s`-paths starting at `x` such that every path in `F'` shares its first `s` vertices with
at least `γ * t` paths in `F'` and every terminal vertex `b : auxPartB F'` admits a subfamily
`Py b ⊆ F'` of at least `γ * t` pairwise internally vertex-disjoint paths ending at `b.1`, then `G`
contains an induced cycle of length `2 * ℓ`. -/
theorem hasInducedCycle_of_pruned_badAdmissible_family {s ℓ : ℕ} (hs : 3 ≤ s) (hsℓ : s ≤ ℓ) :
    ∃ ε_max : ℝ, 0 < ε_max ∧ ∀ {ε₀ : ℝ}, 0 < ε₀ → ε₀ ≤ ε_max →
      ∃ M_γ : ℝ, 1 < M_γ ∧ ∀ {β γ t : ℝ}, 0 < t → M_γ * β ≤ γ →
        ∀ {V : Type u} [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj] {x : V}
          (F' : Finset (pathGraph (s + 1) ↪g G))
          (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)),
          G.IsLocallySparse (1 - ε₀) (β * t) → F'.Nonempty →
          (∀ f ∈ F', f ⟨0, Nat.zero_lt_succ s⟩ = x) →
          (∀ f ∈ F', γ * t ≤
            (#(F'.filter fun f' ↦ ∀ i : Fin s, f' (Fin.castSucc i) = f (Fin.castSucc i)) : ℝ)) →
          (∀ b : auxPartB F', Py b ⊆ F' ∧ γ * t ≤ (#(Py b) : ℝ) ∧
            (∀ f ∈ Py b, f ⟨s, Nat.lt_succ_self s⟩ = b.1) ∧
            (∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
              ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)) →
          G.HasInducedCycle (2 * ℓ) := by
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let denom_prune : ℝ := max 1 (8 * ((2 * (ℓ - s) : ℕ) : ℝ) * ((s - 1 : ℕ) : ℝ))
  have hdenom_pos : 0 < denom_prune := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let ε_max : ℝ := min (1 / 64) (min (1 / (2 * ((s - 1 : ℕ) : ℝ) ^ 2)) (1 / denom_prune))
  refine ⟨ε_max, lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
    fun {ε₀} hε₀_pos hε₀_ub ↦ ?_⟩
  obtain ⟨C', hC'_gt1, hC'_tree⟩ :=
    exists_hasHostInducedCopy_pathGraph.{u} (2 * (ℓ - s) + 2) (by norm_num : (0 : ℝ) < 1 / 4)
  let M_γ : ℝ := max (32 * C' + 4) (max 1 (4 * ((2 * (ℓ - s) : ℕ) : ℝ)))
  have hM_γ_gt1 : 1 < M_γ := by
    have h1 : 32 * C' + 4 ≤ M_γ := le_max_left _ _
    linarith
  refine ⟨M_γ, hM_γ_gt1,
    fun {β γ t} ht hMγ {V} _ G _ {x} F' Py hG hF'_ne hF'_start hpref hPy ↦ ?_⟩
  classical
  obtain ⟨f₀, hf₀⟩ := hF'_ne
  have hε₀_64 : ε₀ ≤ 1 / 64 := hε₀_ub.trans (min_le_left _ _)
  have hadj₀ : G.Adj (f₀ ⟨0, by omega⟩) (f₀ ⟨1, by omega⟩) :=
    f₀.map_rel_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
  have hβt : 1 < β * t := hG.one_lt_of_adj (by linarith : 0 < 1 - ε₀) hadj₀
  have hβ_pos : 0 < β := pos_of_mul_pos_left (by linarith) ht.le
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hMγ
  let r : ℕ := ⌈γ * t⌉₊; let γ' : ℝ := (r : ℝ) / t
  have hγ't : γ' * t = (r : ℝ) := div_mul_cancel₀ (r : ℝ) ht.ne'
  have hγ_le_γ' : γ ≤ γ' := (le_div_iff₀ ht).mpr (Nat.le_ceil (γ * t))
  choose Py' hPy'_sub hPy'_card using fun b ↦
    exists_subset_card_eq (Nat.ceil_le.mpr (hPy b).2.1 : r ≤ #(Py b))
  have hPy'_cardR : ∀ b : auxPartB F', (#(Py' b) : ℝ) = γ' * t := fun b ↦ by
    rw [hPy'_card b, hγ't]
  have hPy'_F' : ∀ b : auxPartB F', Py' b ⊆ F' := fun b ↦ (hPy'_sub b).trans (hPy b).1
  have hPy'_end : ∀ b : auxPartB F', ∀ f ∈ Py' b, f ⟨s, Nat.lt_succ_self s⟩ = b.1 :=
    fun b f hf ↦ (hPy b).2.2.1 f (hPy'_sub b hf)
  have hPy'_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py' b, ∀ f₂ ∈ Py' b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j :=
    fun b f₁ hf₁ f₂ hf₂ hne ↦ (hPy b).2.2.2 f₁ (hPy'_sub b hf₁) f₂ (hPy'_sub b hf₂) hne
  let ε : ℝ := 2 * ε₀; let ε' : ℝ := ((s - 1 : ℕ) : ℝ) * ε
  have hε₀ε : ε₀ < ε := by dsimp [ε]; linarith
  have hε_32 : ε ≤ 1 / 32 := by dsimp [ε]; linarith
  have hs1_ge2 : (2 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ s - 1)
  have hβ_le_γ : β ≤ γ := by
    have h1 : 1 * β ≤ M_γ * β :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hβ_pos.le
    linarith
  have h2β_sγ' : 2 * β ≤ ((s - 1 : ℕ) : ℝ) * γ' :=
    (mul_le_mul_of_nonneg_right hs1_ge2 hβ_pos.le).trans
      ((mul_le_mul_of_nonneg_left hβ_le_γ hs1_pos.le).trans
        (mul_le_mul_of_nonneg_left hγ_le_γ' hs1_pos.le))
  have hβ_sγ' : β ≤ ((s - 1 : ℕ) : ℝ) * γ' := by linarith
  let Γ := auxGraphGamma G F' Py' ε' γ' t; let H' := auxGraphHPrime G F' Py' ε' γ' t
  have hΓ_sparse :=
    isLocallySparse_auxGraphGamma hs ht hβt hβ_sγ' hε₀ε hε_32 rfl hG hPy'_cardR hPy'_disj
  have hH_edges := card_edgeFinset_auxGraphH_ge hs Py hpref hPy
  have hE2_le := card_type2_edges_le hs ht (by linarith) hβ_sγ' hε₀ε rfl hG hPy'_cardR hPy'_disj
  have hH'_diff := card_edgeFinset_auxGraphHPrime_ge G F' Py' ε' γ' t
  have hH'_edges : C' * (16 * β * t) * (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) ≤
      (#H'.edgeFinset : ℝ) := by
    have hM1 := (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ_pos.le).trans hMγ
    have hcoeff : C' * (16 * β * t) ≤ γ * t / 2 - 2 * β * t := by
      linarith [mul_le_mul_of_nonneg_right hM1 ht.le]
    have hprod := mul_le_mul_of_nonneg_right hcoeff
      (Nat.cast_nonneg (Fintype.card (auxPartA F' ⊕ auxPartB F')))
    dsimp only [H'] at *; linarith
  have : Nonempty (auxPartA F' ⊕ auxPartB F') :=
    ⟨Sum.inr ⟨f₀ ⟨s, Nat.lt_succ_self s⟩, mem_auxPartB.mpr ⟨f₀, hf₀, rfl⟩⟩⟩
  obtain ⟨z, b₁, b_m, hzH', hz0, hzm⟩ :=
    exists_hostInduced_even_subpath_inr
      (not_auxGraphHPrime_adj_inl_inl Py' ε' γ' t) (not_auxGraphHPrime_adj_inr_inr Py' ε' γ' t)
      (ℓ - s) (hC'_tree Γ H' (by positivity : 0 < 16 * β * t) hΓ_sparse
        (auxGraphHPrime_le_auxGraphGamma G F' Py' ε' γ' t) hH'_edges)
  have hprune_ub : ((2 * (ℓ - s) : ℕ) : ℝ) * (ε' * γ' * t + 1) ≤ γ' * t / 2 := by
    have hε'_quarter : ((2 * (ℓ - s) : ℕ) : ℝ) * ε' ≤ 1 / 4 := by
      have h2 := (le_div_iff₀ hdenom_pos).mp
        (hε₀_ub.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h4 := (mul_le_mul_of_nonneg_left (le_max_right _ _) hε₀_pos.le).trans h2
      dsimp only [ε', ε]; linarith
    have hm_quarter : ((2 * (ℓ - s) : ℕ) : ℝ) ≤ γ' * t / 4 := by
      have h1 : 4 * ((2 * (ℓ - s) : ℕ) : ℝ) ≤ M_γ := (le_max_right _ _).trans (le_max_right _ _)
      have h2 := mul_le_mul_of_nonneg_left hβt.le
        (by positivity : 0 ≤ 4 * ((2 * (ℓ - s) : ℕ) : ℝ))
      have h3 : (4 * ((2 * (ℓ - s) : ℕ) : ℝ)) * (β * t) ≤ M_γ * (β * t) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h4 := mul_le_mul_of_nonneg_right (hMγ.trans hγ_le_γ') ht.le
      linarith
    have hγ't_nn : 0 ≤ γ' * t := mul_nonneg (hγ_pos.le.trans hγ_le_γ') ht.le
    calc
      ((2 * (ℓ - s) : ℕ) : ℝ) * (ε' * γ' * t + 1)
        = (((2 * (ℓ - s) : ℕ) : ℝ) * ε') * (γ' * t) + ((2 * (ℓ - s) : ℕ) : ℝ) := by ring
      _ ≤ (1 / 4) * (γ' * t) + γ' * t / 4 :=
          add_le_add (mul_le_mul_of_nonneg_right hε'_quarter hγ't_nn) hm_quarter
      _ = γ' * t / 2 := by ring
  have hε₀_s : ε₀ * ((s - 1 : ℕ) : ℝ) ^ 2 < 1 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ((s - 1 : ℕ) : ℝ) ^ 2)).mp
      (hε₀_ub.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 < ε₀ * ((s - 1 : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨_, _, _, _, c, _⟩ :=
    exists_glued_inducedCycle_of_auxGraphHPrime_path hs hsℓ hF'_start hPy'_F'
      (fun b ↦ (hPy'_cardR b).ge) hPy'_end hPy'_disj ht (by linarith) h2β_sγ'
      hprune_ub hε₀_s hG z hzH' hz0 hzm
  exact (G.hasInducedCycle_iff (2 * ℓ)).mpr ⟨c⟩

end BridgePathsAndGluing

end Papers.arxiv_2411_12659
