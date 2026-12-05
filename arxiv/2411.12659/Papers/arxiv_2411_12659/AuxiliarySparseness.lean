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

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Pair Counts and Local Sparseness of the Auxiliary Host Graph

This module proves the edge-counting and local-sparseness bounds for the four-type auxiliary host
graph `Papers.arxiv_2411_12659.auxGraphGamma` in Section 5.2 of Ding, Gao, Liu, Luan, and Sun,
*"Induced even cycles in locally sparse graphs"* (`arXiv:2411.12659v1`), in Lean with standard
axioms:

1. **Directed orientation and type-2/type-3 edge bounds**: orienting type-2 and type-3 edges via
   an auxiliary digraph `auxArcD` with in-degree at most `2 * β * t` (from `(1 - ε₀, β * t)`-local
   sparseness and neighborhood sieving in `G`) bounds ordered type-2/type-3 pairs between `M` and
   `N` (`#M ≤ #N`) by `8 * β * t * #N` (`Papers.arxiv_2411_12659.card_auxType23_pairs_le`) and
   total undirected type-2 edges by `2 * β * t * |V(Γ)|`
   (`Papers.arxiv_2411_12659.card_type2_edges_le`).
2. **Local sparseness of `auxGraphGamma`**: combining the type-1, type-2/type-3, and type-4 pair
   bounds proves that `auxGraphGamma G F' Py ε' γ t` is `(1 / 4, 16 * β * t)`-locally sparse
   (`Papers.arxiv_2411_12659.isLocallySparse_auxGraphGamma`).

## Main declarations

* `Papers.arxiv_2411_12659.card_auxType23_pairs_le`
* `Papers.arxiv_2411_12659.card_type2_edges_le`
* `Papers.arxiv_2411_12659.isLocallySparse_auxGraphGamma`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12659v1`, Section 5.2):
* : `Papers.arxiv_2411_12659.card_auxType23_pairs_le`
* : `Papers.arxiv_2411_12659.isLocallySparse_auxGraphGamma`,
  `Papers.arxiv_2411_12659.card_type2_edges_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12659

open Finset SimpleGraph

/-! ### 1. Fiber-Projection and Type-1 / Type-4 Pair Bounds -/

section FiberAndPairBounds

variable {V : Type*}

private lemma card_le_two_mul_card_image_auxPhi [DecidableEq V] {A' B' : Finset V}
    (S : Finset (A' ⊕ B')) : #S ≤ 2 * #(S.image auxPhi) := by
  rw [card_eq_sum_card_image auxPhi S]
  exact (sum_le_sum fun w _ ↦ card_filter_auxPhi_eq_le S w).trans_eq
    (by rw [sum_const, smul_eq_mul, mul_comm])

private lemma card_auxType1_pairs_le [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} (M N : Finset (auxPartA F' ⊕ auxPartB F')) :
    ({p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType1Adj p.1 p.2}.ncard : ℝ) ≤ 2 * (#M : ℝ) := by
  let E1 := (M ×ˢ N).filter fun p ↦ auxPhi p.1 = auxPhi p.2
  have hsub : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType1Adj p.1 p.2} ⊆ (E1 : Set _) := by
    rintro ⟨u, v⟩ ⟨huM, hvN, hadj⟩
    rw [auxType1Adj_def] at hadj
    rcases hadj with ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hab⟩
    · refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨huM, hvN⟩, ?_⟩)
      rw [auxPhi_inl, auxPhi_inr]; exact hab
    · refine mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨huM, hvN⟩, ?_⟩)
      rw [auxPhi_inr, auxPhi_inl]; exact hab.symm
  have hsum : #E1 = ∑ u ∈ M, #(N.filter fun v ↦ auxPhi v = auxPhi u) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← card_filter]
    exact congrArg card (filter_congr fun _ _ ↦ eq_comm)
  have hnat : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType1Adj p.1 p.2}.ncard ≤ 2 * #M :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_coe_finset _).le.trans (hsum.le.trans
        ((sum_le_sum fun u _ ↦ card_filter_auxPhi_eq_le N (auxPhi u)).trans_eq
          (by rw [sum_const, smul_eq_mul, mul_comm]))))
  exact_mod_cast hnat

private lemma card_auxType4_pairs_le [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)} {β t ε₀ ε : ℝ} (hε₀ε : ε₀ < ε)
    (hG : G.IsLocallySparse (1 - ε₀) (β * t)) {M N : Finset (auxPartA F' ⊕ auxPartB F')}
    (hM : 16 * β * t ≤ (#M : ℝ)) (hN : 16 * β * t ≤ (#N : ℝ)) (hβt : 1 < β * t) :
    ({p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType4Adj G p.1 p.2}.ncard : ℝ) ≤ 4 * ε * (#M : ℝ) * (#N : ℝ) := by
  classical
  let M' := M.image auxPhi; let N' := N.image auxPhi
  let E4 := (M ×ˢ N).filter fun p ↦ G.Adj (auxPhi p.1) (auxPhi p.2)
  have hnc : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType4Adj G p.1 p.2}.ncard = #E4 := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [E4, mem_product, and_assoc]
  rw [hnc]
  have hE4_le : #E4 ≤ 4 * #(G.interedges M' N') := by
    rw [card_eq_sum_card_image (fun p ↦ (auxPhi p.1, auxPhi p.2)) E4]
    have himg_sub : E4.image (fun p ↦ (auxPhi p.1, auxPhi p.2)) ⊆ G.interedges M' N' := by
      intro q hq; obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hq
      obtain ⟨hpMN, hadj⟩ := mem_filter.mp hp; obtain ⟨huM, hvN⟩ := mem_product.mp hpMN
      exact G.mk_mem_interedges_iff.mpr ⟨mem_image_of_mem _ huM, mem_image_of_mem _ hvN, hadj⟩
    have hfib : ∀ q ∈ E4.image (fun p ↦ (auxPhi p.1, auxPhi p.2)),
        #(E4.filter fun p ↦ (auxPhi p.1, auxPhi p.2) = q) ≤ 4 := by
      rintro ⟨w₁, w₂⟩ _
      have hsub_prod : E4.filter (fun p ↦ (auxPhi p.1, auxPhi p.2) = (w₁, w₂)) ⊆
          (M.filter fun u ↦ auxPhi u = w₁) ×ˢ (N.filter fun v ↦ auxPhi v = w₂) := by
        rintro ⟨u, v⟩ hp; obtain ⟨hpE4, heq⟩ := mem_filter.mp hp
        obtain ⟨huM, hvN⟩ := mem_product.mp (mem_filter.mp hpE4).1
        obtain ⟨hw₁, hw₂⟩ := Prod.mk.inj heq
        exact mem_product.mpr ⟨mem_filter.mpr ⟨huM, hw₁⟩, mem_filter.mpr ⟨hvN, hw₂⟩⟩
      exact (card_le_card hsub_prod).trans ((card_product _ _).le.trans
        (Nat.mul_le_mul (card_filter_auxPhi_eq_le M w₁) (card_filter_auxPhi_eq_le N w₂)))
    exact (sum_le_sum hfib).trans
      ((by rw [sum_const, smul_eq_mul, mul_comm] : _ = _).le.trans
        (Nat.mul_le_mul_left 4 (card_le_card himg_sub)))
  have hM'_ge : β * t ≤ (#M' : ℝ) := by
    have h2 : (#M : ℝ) ≤ 2 * (#M' : ℝ) := by exact_mod_cast card_le_two_mul_card_image_auxPhi M
    linarith
  have hN'_ge : β * t ≤ (#N' : ℝ) := by
    have h2 : (#N : ℝ) ≤ 2 * (#N' : ℝ) := by exact_mod_cast card_le_two_mul_card_image_auxPhi N
    linarith
  have hsp := hG.card_interedges_le hM'_ge hN'_ge
  rw [show 1 - (1 - ε₀) = ε₀ by ring] at hsp
  have hε_nn : 0 ≤ ε := by
    by_contra! hε_neg
    have hneg : ε₀ * (#M' : ℝ) * (#N' : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hε₀ε.trans hε_neg) (by linarith)) (by linarith)
    linarith [Nat.cast_nonneg (α := ℝ) #(G.interedges M' N')]
  have hinter : (#(G.interedges M' N') : ℝ) ≤ ε * (#M : ℝ) * (#N : ℝ) :=
    (by linarith : (#(G.interedges M' N') : ℝ) ≤ ε₀ * ((#M' : ℝ) * (#N' : ℝ))).trans
      ((mul_le_mul_of_nonneg_right hε₀ε.le (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul (Nat.cast_le.mpr card_image_le)
          (Nat.cast_le.mpr card_image_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            hε_nn).trans_eq (by ring)))
  have hE4_R : (#E4 : ℝ) ≤ 4 * (#(G.interedges M' N') : ℝ) := by exact_mod_cast hE4_le
  linarith

private lemma card_internalIndices {s : ℕ} (hs : 1 ≤ s) :
    #(univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s) = s - 1 := by
  have hset : (univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s) =
      (univ : Finset (Fin (s - 1))).image fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (s + 1)) := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨h0, hs'⟩ ↦ ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩,
      by rintro ⟨j, rfl⟩; exact ⟨by dsimp; omega, by dsimp; omega⟩⟩
  rw [hset, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
    card_univ, Fintype.card_fin]

private lemma disjoint_internal_images [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    {f₁ f₂ : pathGraph (s + 1) ↪g G}
    (hdisj : ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) :
    Disjoint ((univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f₁)
      ((univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f₂) := by
  rw [Finset.disjoint_left]; intro _ hv₁ hv₂
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv₁; obtain ⟨j, hj, hij⟩ := mem_image.mp hv₂
  obtain ⟨_, hi0, his⟩ := mem_filter.mp hi; obtain ⟨_, hj0, hjs⟩ := mem_filter.mp hj
  exact hdisj i j hi0 his hj0 hjs hij.symm

end FiberAndPairBounds

/-! ### 2. Directed Orientation, Type-2/Type-3 Edge Bounds, and Local Sparseness -/

section Sparseness

variable {V : Type*} [DecidableEq V]

private def auxArcD {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    (Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)) (ε' γ t : ℝ)
    (u v : auxPartA F' ⊕ auxPartB F') : Prop :=
  ∃ b : auxPartB F', v = Sum.inr b ∧ auxPhi u ≠ b.1 ∧
    ε' * γ * t ≤
      (#((Py b).filter fun f ↦
        ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) (auxPhi u)) : ℝ)

private lemma auxArcD_or_swap_of_type23 {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)} {ε' γ t : ℝ}
    {u v : auxPartA F' ⊕ auxPartB F'}
    (h : auxType2Adj Py ε' γ t u v ∨ auxType3Adj Py ε' γ t u v) :
    auxArcD Py ε' γ t u v ∨ auxArcD Py ε' γ t v u := by
  rw [auxType2Adj_def, auxType3Adj_def] at h
  rcases h with ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne, hge⟩ | ⟨b₁, b₂, hne, rfl, rfl, h1 | h2⟩
  · exact Or.inl ⟨b, rfl, by simpa using hne, by simpa using hge⟩
  · exact Or.inr ⟨b, rfl, by simpa using hne, by simpa using hge⟩
  · exact Or.inr ⟨b₁, rfl, by simpa using fun (h : b₂.1 = b₁.1) ↦ hne (Subtype.ext h.symm),
      by simpa using h1⟩
  · exact Or.inl ⟨b₂, rfl, by simpa using fun (h : b₁.1 = b₂.1) ↦ hne (Subtype.ext h),
      by simpa using h2⟩

private lemma card_inNeighbors_auxArcD_le {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hs : 3 ≤ s) {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)}
    {β γ t ε₀ ε ε' : ℝ} (ht : 0 < t) (hβt : 0 < β * t)
    (hβγ : β ≤ ((s - 1 : ℕ) : ℝ) * γ) (hε₀ε : ε₀ < ε) (hε' : ε' = ((s - 1 : ℕ) : ℝ) * ε)
    (hG : G.IsLocallySparse (1 - ε₀) (β * t))
    (hPy_card : ∀ b : auxPartB F', (#(Py b) : ℝ) = γ * t)
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)
    (v : auxPartA F' ⊕ auxPartB F') :
    ({u : auxPartA F' ⊕ auxPartB F' | auxArcD Py ε' γ t u v}.ncard : ℝ) ≤ 2 * β * t := by
  classical
  let InSet := univ.filter fun u : auxPartA F' ⊕ auxPartB F' ↦ auxArcD Py ε' γ t u v
  have hnc : {u : auxPartA F' ⊕ auxPartB F' | auxArcD Py ε' γ t u v}.ncard = #InSet := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [InSet]
  rw [hnc]
  rcases v with a | b
  · have hempty : InSet = ∅ := filter_eq_empty_iff.mpr fun _ _ ⟨_, hb, _⟩ ↦ by cases hb
    rw [hempty, card_empty, Nat.cast_zero]; linarith
  · let R : Finset V := InSet.image auxPhi
    have hIn_le : (#InSet : ℝ) ≤ 2 * (#R : ℝ) := by
      exact_mod_cast card_le_two_mul_card_image_auxPhi InSet
    let If (f : pathGraph (s + 1) ↪g G) : Finset V :=
      (univ.filter fun i : Fin (s + 1) ↦ 0 < i.1 ∧ i.1 < s).image f
    let S : Finset V := (Py b).biUnion If
    have hIf_disj : (Py b : Set (pathGraph (s + 1) ↪g G)).PairwiseDisjoint If :=
      fun f₁ hf₁ f₂ hf₂ hne ↦ disjoint_internal_images (hPy_disj b f₁ hf₁ f₂ hf₂ hne)
    have hIf_card : ∀ f : pathGraph (s + 1) ↪g G, #(If f) = s - 1 := fun f ↦ by
      rw [card_image_of_injective _ f.injective, card_internalIndices (by omega)]
    have hS_card : (#S : ℝ) = ((s - 1 : ℕ) : ℝ) * γ * t := by
      have hnat : #S = #(Py b) * (s - 1) := by rw [card_biUnion hIf_disj]; simp [hIf_card]
      calc
        (#S : ℝ) = (#(Py b) : ℝ) * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        _ = ((s - 1 : ℕ) : ℝ) * γ * t := by rw [hPy_card b]; ring
    have hS_ge_βt : β * t ≤ (#S : ℝ) := hS_card ▸ mul_le_mul_of_nonneg_right hβγ ht.le
    have hR_many : ∀ w ∈ R, (1 - (1 - ε₀)) * (#S : ℝ) < (#(S.filter (G.Adj w)) : ℝ) := by
      intro w hw
      obtain ⟨u, hu_mem, rfl⟩ := mem_image.mp hw
      obtain ⟨_, ⟨b', hb_eq, _, hge⟩⟩ := mem_filter.mp hu_mem; cases Sum.inr.inj hb_eq
      let GoodF := (Py b).filter fun f ↦
        ∃ i : Fin (s + 1), 0 < i.1 ∧ i.1 < s ∧ G.Adj (f i) (auxPhi u)
      have hdisj' : (GoodF : Set (pathGraph (s + 1) ↪g G)).PairwiseDisjoint
          (fun f ↦ (If f).filter (G.Adj (auxPhi u))) :=
        fun f₁ hf₁ f₂ hf₂ hne ↦ Disjoint.mono (filter_subset _ _) (filter_subset _ _)
          (hIf_disj (mem_filter.mp hf₁).1 (mem_filter.mp hf₂).1 hne)
      have hsub : GoodF.biUnion (fun f ↦ (If f).filter (G.Adj (auxPhi u))) ⊆
          S.filter (G.Adj (auxPhi u)) := fun z hz ↦ by
        obtain ⟨f, hfGood, hz_f⟩ := mem_biUnion.mp hz
        obtain ⟨hz_If, hadj_z⟩ := mem_filter.mp hz_f
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨f, (mem_filter.mp hfGood).1, hz_If⟩, hadj_z⟩
      have hpos_each : ∀ f ∈ GoodF, 1 ≤ #((If f).filter (G.Adj (auxPhi u))) := fun f hfGood ↦ by
        obtain ⟨_, i, hi0, his, hadj_i⟩ := mem_filter.mp hfGood
        exact card_pos.mpr ⟨f i, mem_filter.mpr
          ⟨mem_image_of_mem f (mem_filter.mpr ⟨mem_univ i, hi0, his⟩), hadj_i.symm⟩⟩
      have hGood_le : #GoodF ≤ #(S.filter (G.Adj (auxPhi u))) :=
        (by simp : #GoodF = ∑ _f ∈ GoodF, 1).le.trans ((sum_le_sum hpos_each).trans
          ((card_biUnion hdisj').symm.le.trans (card_le_card hsub)))
      have hε'S : ε' * γ * t = ε * (#S : ℝ) := by rw [hε', hS_card]; ring
      have hlt : (1 - (1 - ε₀)) * (#S : ℝ) < ε * (#S : ℝ) := by
        rw [show 1 - (1 - ε₀) = ε₀ by ring]
        exact mul_lt_mul_of_pos_right hε₀ε (hβt.trans_le hS_ge_βt)
      exact hlt.trans_le ((hε'S ▸ hge).trans (Nat.cast_le.mpr hGood_le))
    have hR_lt := hG.card_lt_of_forall_many_neighbors hS_ge_βt hβt hR_many
    linarith

/-- Upper bound on ordered type-2 and type-3 edge pairs between `M` and `N` (`#M ≤ #N`): at most
`8 * β * t * #N` pairs `(u, v) ∈ M × N` satisfy `auxType2Adj` or `auxType3Adj`. -/
theorem card_auxType23_pairs_le {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s)
    {F' : Finset (pathGraph (s + 1) ↪g G)} {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)}
    {β γ t ε₀ ε ε' : ℝ} (ht : 0 < t) (hβt : 0 < β * t)
    (hβγ : β ≤ ((s - 1 : ℕ) : ℝ) * γ) (hε₀ε : ε₀ < ε) (hε' : ε' = ((s - 1 : ℕ) : ℝ) * ε)
    (hG : G.IsLocallySparse (1 - ε₀) (β * t))
    (hPy_card : ∀ b : auxPartB F', (#(Py b) : ℝ) = γ * t)
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j)
    {M N : Finset (auxPartA F' ⊕ auxPartB F')} (hMN : #M ≤ #N) :
    ({p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧
        (auxType2Adj Py ε' γ t p.1 p.2 ∨ auxType3Adj Py ε' γ t p.1 p.2)}.ncard : ℝ) ≤
      8 * β * t * (#N : ℝ) := by
  classical
  let Q := M ∪ N
  let E23 := (M ×ˢ N).filter fun p ↦
    auxType2Adj Py ε' γ t p.1 p.2 ∨ auxType3Adj Py ε' γ t p.1 p.2
  have hnc : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧
        (auxType2Adj Py ε' γ t p.1 p.2 ∨ auxType3Adj Py ε' γ t p.1 p.2)}.ncard = #E23 := by
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [E23, mem_product, and_assoc]
  rw [hnc]
  let ArcsQ := (Q ×ˢ Q).filter fun p ↦ auxArcD Py ε' γ t p.1 p.2
  let ArcsQSwap := (Q ×ˢ Q).filter fun p ↦ auxArcD Py ε' γ t p.2 p.1
  have hsub : E23 ⊆ ArcsQ ∪ ArcsQSwap := fun p hp ↦ by
    obtain ⟨hpMN, h23⟩ := mem_filter.mp hp; obtain ⟨hpM, hpN⟩ := mem_product.mp hpMN
    have hpQ : p ∈ Q ×ˢ Q := mem_product.mpr ⟨subset_union_left hpM, subset_union_right hpN⟩
    exact (auxArcD_or_swap_of_type23 h23).elim
      (fun h1 ↦ mem_union.mpr (Or.inl (mem_filter.mpr ⟨hpQ, h1⟩)))
      (fun h2 ↦ mem_union.mpr (Or.inr (mem_filter.mpr ⟨hpQ, h2⟩)))
  have hswap_eq : #ArcsQSwap = #ArcsQ := by
    refine card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, ?_, p.swap_swap⟩) <;>
    · obtain ⟨hpQ, hadj⟩ := mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hpQ
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp2, hp1⟩, hadj⟩
  have hArcsQ_le : (#ArcsQ : ℝ) ≤ 2 * β * t * (#Q : ℝ) := by
    have hsum : #ArcsQ = ∑ v ∈ Q, #(Q.filter fun u ↦ auxArcD Py ε' γ t u v) := by
      rw [card_filter, sum_product_right]; exact sum_congr rfl fun v _ ↦ (card_filter _ Q).symm
    have hv_le : ∀ v ∈ Q, (#(Q.filter fun u ↦ auxArcD Py ε' γ t u v) : ℝ) ≤ 2 * β * t :=
      fun v _ ↦ (Nat.cast_le.mpr (by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun _ hu ↦ (mem_filter.mp (mem_coe.mp hu)).2)
          (Set.toFinite _))).trans
        (card_inNeighbors_auxArcD_le hs ht hβt hβγ hε₀ε hε' hG hPy_card hPy_disj v)
    rw [hsum, Nat.cast_sum]
    exact (sum_le_sum hv_le).trans_eq (by simp [mul_comm])
  have hE23_le : (#E23 : ℝ) ≤ 2 * (#ArcsQ : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans_eq (by rw [hswap_eq, two_mul]))
  have hQ_le : (#Q : ℝ) ≤ 2 * (#N : ℝ) := by
    exact_mod_cast (card_union_le M N).trans (by omega : #M + #N ≤ 2 * #N)
  calc
    (#E23 : ℝ) ≤ 2 * (2 * β * t * (#Q : ℝ)) :=
      hE23_le.trans (mul_le_mul_of_nonneg_left hArcsQ_le zero_le_two)
    _ = (4 * β * t) * (#Q : ℝ) := by ring
    _ ≤ (4 * β * t) * (2 * (#N : ℝ)) := mul_le_mul_of_nonneg_left hQ_le (by linarith)
    _ = 8 * β * t * (#N : ℝ) := by ring

/-- Upper bound on the total number of undirected type-2 edges: at most
`2 * β * t * |V(auxGraphGamma)|`. -/
theorem card_type2_edges_le {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hs : 3 ≤ s)
    {F' : Finset (pathGraph (s + 1) ↪g G)} {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)}
    {β γ t ε₀ ε ε' : ℝ} (ht : 0 < t) (hβt : 0 < β * t)
    (hβγ : β ≤ ((s - 1 : ℕ) : ℝ) * γ) (hε₀ε : ε₀ < ε) (hε' : ε' = ((s - 1 : ℕ) : ℝ) * ε)
    (hG : G.IsLocallySparse (1 - ε₀) (β * t))
    (hPy_card : ∀ b : auxPartB F', (#(Py b) : ℝ) = γ * t)
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) :
    ({e : Sym2 (auxPartA F' ⊕ auxPartB F') |
      ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard : ℝ) ≤
      2 * β * t * (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) := by
  classical
  let E2Pairs := ((univ : Finset (auxPartA F')) ×ˢ (univ : Finset (auxPartB F'))).filter fun p ↦
    auxArcD Py ε' γ t (Sum.inl p.1) (Sum.inr p.2)
  have hsub : {e : Sym2 (auxPartA F' ⊕ auxPartB F') |
      ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v} ⊆
      ((E2Pairs.image fun p ↦ s(Sum.inl p.1, Sum.inr p.2)) : Set _) := by
    rintro _ ⟨u, v, rfl, h2⟩
    rw [auxType2Adj_def] at h2
    rcases h2 with ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne, hge⟩
    · exact mem_coe.mpr (mem_image.mpr ⟨(a, b),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          ⟨b, rfl, by simpa using hne, by simpa using hge⟩⟩, rfl⟩)
    · exact mem_coe.mpr (mem_image.mpr ⟨(a, b),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
          ⟨b, rfl, by simpa using hne, by simpa using hge⟩⟩, Sym2.eq_swap⟩)
  have hnc_le : {e : Sym2 (auxPartA F' ⊕ auxPartB F') |
      ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard ≤ #E2Pairs :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_coe_finset _).le.trans card_image_le)
  have hsum : #E2Pairs = ∑ b : auxPartB F', #(univ.filter fun a : auxPartA F' ↦
      auxArcD Py ε' γ t (Sum.inl a) (Sum.inr b)) := by
    rw [card_filter, sum_product_right]; exact sum_congr rfl fun b _ ↦ (card_filter _ univ).symm
  have hb_le : ∀ b : auxPartB F', (#(univ.filter fun a : auxPartA F' ↦
      auxArcD Py ε' γ t (Sum.inl a) (Sum.inr b)) : ℝ) ≤ 2 * β * t := fun b ↦ by
    have h1 : #(univ.filter fun a : auxPartA F' ↦ auxArcD Py ε' γ t (Sum.inl a) (Sum.inr b)) ≤
        {u : auxPartA F' ⊕ auxPartB F' | auxArcD Py ε' γ t u (Sum.inr b)}.ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Sum.inl_injective]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ ⟨a, ha, rfl⟩; exact (mem_filter.mp (mem_coe.mp ha)).2
    exact (Nat.cast_le.mpr h1).trans
      (card_inNeighbors_auxArcD_le hs ht hβt hβγ hε₀ε hε' hG hPy_card hPy_disj (Sum.inr b))
  have hB_le_sum : (Fintype.card (auxPartB F') : ℝ) ≤
      (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) := by
    rw [Fintype.card_sum]; exact_mod_cast Nat.le_add_left _ _
  calc
    ({e : Sym2 (auxPartA F' ⊕ auxPartB F') |
        ∃ u v, e = s(u, v) ∧ auxType2Adj Py ε' γ t u v}.ncard : ℝ)
      ≤ (#E2Pairs : ℝ) := Nat.cast_le.mpr hnc_le
    _ = ∑ b : auxPartB F', (#(univ.filter fun a : auxPartA F' ↦
          auxArcD Py ε' γ t (Sum.inl a) (Sum.inr b)) : ℝ) := by rw [hsum, Nat.cast_sum]
    _ ≤ (2 * β * t) * (Fintype.card (auxPartB F') : ℝ) :=
        (sum_le_sum fun b _ ↦ hb_le b).trans_eq (by simp [mul_comm])
    _ ≤ (2 * β * t) * (Fintype.card (auxPartA F' ⊕ auxPartB F') : ℝ) :=
        mul_le_mul_of_nonneg_left hB_le_sum (by linarith)

/-- Local sparseness of `Papers.arxiv_2411_12659.auxGraphGamma`: under `3 ≤ s`, `0 < t`,
`1 < β * t`, `β ≤ (s - 1) * γ`, `ε₀ < ε ≤ 1 / 32`, `ε' = (s - 1) * ε`, `(1 - ε₀, β * t)`-local
sparseness of `G`, and `#(Py b) = γ * t` internally vertex-disjoint paths per `b`, the auxiliary
host graph `auxGraphGamma G F' Py ε' γ t` is `(1 / 4, 16 * β * t)`-locally sparse. -/
theorem isLocallySparse_auxGraphGamma {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hs : 3 ≤ s) {F' : Finset (pathGraph (s + 1) ↪g G)}
    {Py : auxPartB F' → Finset (pathGraph (s + 1) ↪g G)}
    {β γ t ε₀ ε ε' : ℝ} (ht : 0 < t) (hβt : 1 < β * t)
    (hβγ : β ≤ ((s - 1 : ℕ) : ℝ) * γ) (hε₀ε : ε₀ < ε) (hε : ε ≤ 1 / 32)
    (hε' : ε' = ((s - 1 : ℕ) : ℝ) * ε) (hG : G.IsLocallySparse (1 - ε₀) (β * t))
    (hPy_card : ∀ b : auxPartB F', (#(Py b) : ℝ) = γ * t)
    (hPy_disj : ∀ b : auxPartB F', ∀ f₁ ∈ Py b, ∀ f₂ ∈ Py b, f₁ ≠ f₂ →
      ∀ (i j : Fin (s + 1)), 0 < i.1 → i.1 < s → 0 < j.1 → j.1 < s → f₁ i ≠ f₂ j) :
    (auxGraphGamma G F' Py ε' γ t).IsLocallySparse (1 / 4) (16 * β * t) := by
  let Γ := auxGraphGamma G F' Py ε' γ t
  have hordered : ∀ M N : Finset (auxPartA F' ⊕ auxPartB F'),
      #M ≤ #N → 16 * β * t ≤ (#M : ℝ) → 16 * β * t ≤ (#N : ℝ) →
      ({p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
        p.1 ∈ M ∧ p.2 ∈ N ∧ Γ.Adj p.1 p.2}.ncard : ℝ) ≤
        (1 - 1 / 4) * (#M : ℝ) * (#N : ℝ) := by
    intro M N hMN hM hN
    let S1 := {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType1Adj p.1 p.2}
    let S23 := {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ (auxType2Adj Py ε' γ t p.1 p.2 ∨ auxType3Adj Py ε' γ t p.1 p.2)}
    let S4 := {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
      p.1 ∈ M ∧ p.2 ∈ N ∧ auxType4Adj G p.1 p.2}
    have hsub : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
        p.1 ∈ M ∧ p.2 ∈ N ∧ Γ.Adj p.1 p.2} ⊆ S1 ∪ S23 ∪ S4 := by
      rintro p ⟨hpM, hpN, h⟩; rcases auxGraphGamma_adj.mp h with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨hpM, hpN, h1⟩)
      · exact Or.inl (Or.inr ⟨hpM, hpN, Or.inl h2⟩)
      · exact Or.inl (Or.inr ⟨hpM, hpN, Or.inr h3⟩)
      · exact Or.inr ⟨hpM, hpN, h4⟩
    have hnc_sum : ({p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
        p.1 ∈ M ∧ p.2 ∈ N ∧ Γ.Adj p.1 p.2}.ncard : ℝ) ≤
        (S1.ncard : ℝ) + (S23.ncard : ℝ) + (S4.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
    have h1 := card_auxType1_pairs_le M N
    have h23 := card_auxType23_pairs_le hs ht (by linarith) hβγ hε₀ε hε' hG hPy_card hPy_disj hMN
    have h4 := card_auxType4_pairs_le hε₀ε hG hM hN hβt
    have hN_nn : 0 ≤ (#N : ℝ) := Nat.cast_nonneg _
    have hMN_nn : 0 ≤ (#M : ℝ) * (#N : ℝ) := mul_nonneg (Nat.cast_nonneg _) hN_nn
    have hMN_R : (#M : ℝ) ≤ (#N : ℝ) := Nat.cast_le.mpr hMN
    have h1' : 2 * (#M : ℝ) ≤ (1 / 8) * (#M : ℝ) * (#N : ℝ) :=
      (by linarith : 2 * (#M : ℝ) ≤ 2 * (#N : ℝ)).trans
        ((mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (1 / 8) * (#M : ℝ)) hN_nn).trans_eq
          (by ring))
    have h23' : 8 * β * t * (#N : ℝ) ≤ (1 / 2) * (#M : ℝ) * (#N : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith : 8 * β * t ≤ (1 / 2) * (#M : ℝ)) hN_nn).trans_eq
        (by ring)
    have h4' : 4 * ε * (#M : ℝ) * (#N : ℝ) ≤ (1 / 8) * (#M : ℝ) * (#N : ℝ) := by
      calc
        4 * ε * (#M : ℝ) * (#N : ℝ) = (4 * ε) * ((#M : ℝ) * (#N : ℝ)) := by ring
        _ ≤ (1 / 8) * ((#M : ℝ) * (#N : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) hMN_nn
        _ = (1 / 8) * (#M : ℝ) * (#N : ℝ) := by ring
    dsimp only [S1, S23, S4] at hnc_sum; linarith
  rw [isLocallySparse_iff]
  intro M N hM hN
  rcases le_total #M #N with hMN | hNM
  · exact hordered M N hMN hM hN
  · have hswap : {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
        p.1 ∈ M ∧ p.2 ∈ N ∧ Γ.Adj p.1 p.2}.ncard =
        {p : (auxPartA F' ⊕ auxPartB F') × (auxPartA F' ⊕ auxPartB F') |
          p.1 ∈ N ∧ p.2 ∈ M ∧ Γ.Adj p.1 p.2}.ncard := by
      rw [← Set.ncard_image_of_injective _ Prod.swap_injective]; congr 1; ext ⟨v, u⟩
      simp only [Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, b, ⟨ha, hb, hadj⟩, hbu, hav⟩ ↦
          ⟨hbu ▸ hb, hav ▸ ha, (hav ▸ hbu ▸ hadj).symm⟩,
        fun ⟨hv, hu, hadj⟩ ↦ ⟨u, v, ⟨hu, hv, hadj.symm⟩, rfl, rfl⟩⟩
    rw [hswap, show (1 - 1 / 4 : ℝ) * (#M : ℝ) * (#N : ℝ) =
      (1 - 1 / 4) * (#N : ℝ) * (#M : ℝ) by ring]
    exact hordered N M hNM hN hM

end Sparseness

end Papers.arxiv_2411_12659
