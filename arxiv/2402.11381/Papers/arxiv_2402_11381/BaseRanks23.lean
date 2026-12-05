/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic
public import Papers.arxiv_2402_11381.Weld
public import Papers.arxiv_2402_11381.TranspositionLike
public import Papers.arxiv_2402_11381.LayerExtension
public import Papers.arxiv_2402_11381.PathSplicing
public import Papers.arxiv_2402_11381.InductionCase1
public import Papers.arxiv_2402_11381.InductionStep

/-!
# Base Ranks 2 and 3 of Theorem 1.5

This module formalizes parts `(a)` and `(b)` of the proof of Theorem 1.5 in `arXiv:2402.11381`,
establishing Hamiltonian laceability for
bipartite rank-`2` even-or-unit transposition-like graphs and side-prescribed `2`-to-`2` paired
disjoint path coverability for bipartite rank-`3` even-or-unit transposition-like graphs.

## Main declarations

* `Papers.arxiv_2402_11381.evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable`:
  side-prescribed `1`-PDPC coverability for every bipartition of a rank-`2` even-or-unit
  transposition-like graph.
* `Papers.arxiv_2402_11381.evenOrUnitTranspositionLike_rank_two_hamiltonianLaceable`:
  Theorem 1.5(a): every bipartite rank-`2` even-or-unit
  transposition-like graph is Hamiltonian-laceable.
* `Papers.arxiv_2402_11381.evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable`:
  Theorem 1.5(b): every bipartite rank-`3` even-or-unit
  transposition-like graph admits a `2`-PDPC for every choice of `2`-subsets `S ⊆ V₁`, `T ⊆ V₂`.

## Source correspondence

* `main.tex` (`\label{thm:transpositionDPC}`, parts `(a)` and `(b)`,
  `\label{item:baserank2}` and `\label{item:baserank3}`):
  * Part `(a)` (Cases 1–2): `evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable`,
    `evenOrUnitTranspositionLike_rank_two_hamiltonianLaceable`.
  * Part `(b)` (Cases 1–6): `evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Helpers

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

private lemma adj_layerNeighbor_of_mem {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}
    (hw : IsWeld G L) {i j : ι} (hij : i ≠ j) {v : V} (hv : v ∈ L i) :
    G.Adj v (hw.layerNeighbor v j) :=
  hw.adj_layerNeighbor (by rw [hw.layerIndex_eq_iff.mpr hv]; exact hij.symm)

private lemma exists_ne_layer {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j₀ : Fin ℓ) : ∃ j₁ : Fin ℓ, j₀ ≠ j₁ := by
  have hlt : ({j₀} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    simp only [Finset.card_singleton, Fintype.card_fin]; omega
  obtain ⟨j₁, hj₁⟩ := exists_not_mem_finset_of_card_lt hlt
  exact ⟨j₁, fun h ↦ hj₁ (by simp [h])⟩

private lemma exists_third_layer {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j₁ j₂ : Fin ℓ) :
    ∃ j₃ : Fin ℓ, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
  classical
  have hle : ({j₁, j₂} : Finset (Fin ℓ)).card ≤ 2 := Finset.card_le_two
  have hlt : ({j₁, j₂} : Finset (Fin ℓ)).card < Fintype.card (Fin ℓ) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨j₃, hj₃⟩ := exists_not_mem_finset_of_card_lt hlt
  exact ⟨j₃, fun h ↦ hj₃ (by simp [h]), fun h ↦ hj₃ (by simp [h])⟩

private lemma mem_layer_or_of_layerWeight_eq_two {V : Type*} {ℓ : ℕ} {L : Fin ℓ → Set V}
    {s t : Fin 2 → V} {j : Fin ℓ} (hwj : layerWeight L s t j = 2) (i : Fin 2) :
    s i ∈ L j ∨ t i ∈ L j := by
  classical
  rw [layerWeight_def] at hwj
  have hsub : (Finset.univ.filter fun r : Fin 2 ↦ s r ∈ L j ∨ t r ∈ L j) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hwj)
  have hi : i ∈ Finset.univ.filter fun r : Fin 2 ↦ s r ∈ L j ∨ t r ∈ L j := by
    rw [hsub]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

private lemma layerWeight_eq_two_of_two_mem {V : Type*} {ℓ : ℕ} {L : Fin ℓ → Set V}
    {s t : Fin 2 → V} {j : Fin ℓ} (h0 : s 0 ∈ L j ∨ t 0 ∈ L j) (h1 : s 1 ∈ L j ∨ t 1 ∈ L j) :
    layerWeight L s t j = 2 := by
  classical
  rw [layerWeight_def]
  have hsub : (Finset.univ.filter fun r : Fin 2 ↦ s r ∈ L j ∨ t r ∈ L j) = Finset.univ :=
    Finset.filter_eq_self.mpr fun r _ ↦ by
      rcases fin2_eq_zero_or_one r with rfl | rfl
      exacts [h0, h1]
  rw [hsub, Finset.card_univ, Fintype.card_fin]

private lemma exists_perm_split_layer {V : Type*} {ℓ : ℕ} {L : Fin ℓ → Set V}
    {s t : Fin 2 → V} {j : Fin ℓ} (hwj : layerWeight L s t j = 2)
    (hs_not : ∃ i, s i ∉ L j) (ht_not : ∃ i, t i ∉ L j) :
    ∃ e : Equiv.Perm (Fin 2), (s ∘ e) 0 ∈ L j ∧ (t ∘ e) 1 ∈ L j ∧
      (s ∘ e) 1 ∉ L j ∧ (t ∘ e) 0 ∉ L j := by
  obtain ⟨is_out, his_out⟩ := hs_not
  let e : Equiv.Perm (Fin 2) := Equiv.swap is_out 1
  have hw' : layerWeight L (s ∘ e) (t ∘ e) j = 2 := by
    rw [layerWeight_comp_equiv L s t e j]; exact hwj
  have hs1 : (s ∘ e) 1 ∉ L j := by simpa [e] using his_out
  have ht1 : (t ∘ e) 1 ∈ L j := (mem_layer_or_of_layerWeight_eq_two hw' 1).resolve_left hs1
  have ht0 : (t ∘ e) 0 ∉ L j := by
    obtain ⟨it, hit⟩ := ht_not
    have hit' : (t ∘ e) (e.symm it) ∉ L j := by simpa using hit
    rcases fin2_eq_zero_or_one (e.symm it) with h0 | h1
    · rwa [h0] at hit'
    · exact absurd ht1 (h1 ▸ hit')
  exact ⟨e, (mem_layer_or_of_layerWeight_eq_two hw' 0).resolve_right ht0, ht1, hs1, ht0⟩

private lemma hasPairedPathCover_fin2_of_layer_walks {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {L : Fin ℓ → Set V} (hw : IsWeld G L) (hbip : G.IsBipartite)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (J : Finset (Fin ℓ)) {s t : Fin 2 → V}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i r, s i ≠ t r)
    (P₀ : G.Walk (s 0) (t 0)) (P₁ : G.Walk (s 1) (t 1))
    (hP₀ : P₀.IsPath) (hP₁ : P₁.IsPath) (hdisj : P₀.support.Disjoint P₁.support)
    (hsub₀ : ∀ w ∈ P₀.support, w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j)
    (hsub₁ : ∀ w ∈ P₁.support, w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j)
    (hcov : ∀ w ∈ ⋃ j ∈ (J : Set (Fin ℓ)), L j, w ∈ P₀.support ∨ w ∈ P₁.support) :
    G.HasPairedPathCover s t := by
  let P : ∀ i : Fin 2, G.Walk (s i) (t i) := fun i ↦
    if h : i = 0 then P₀.copy (by rw [h]) (by rw [h])
    else P₁.copy (by rw [(fin2_eq_zero_or_one i).resolve_left h])
      (by rw [(fin2_eq_zero_or_one i).resolve_left h])
  have h0s : ∀ w, w ∈ (P 0).support ↔ w ∈ P₀.support := fun w ↦ by simp [P]
  have h1s : ∀ w, w ∈ (P 1).support ↔ w ∈ P₁.support := fun w ↦ by simp [P]
  refine hw.hasPairedPathCover_of_layer_walks hbip hlace heq_ex J (by decide : 1 ≤ 2)
    hs ht hst P (fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [P, hP₀, hP₁])
    ?_ (fun i w hwP ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl
      exacts [hsub₀ w ((h0s w).mp hwP), hsub₁ w ((h1s w).mp hwP)])
    (fun w hwU ↦ (hcov w hwU).elim (fun h ↦ ⟨0, (h0s w).mpr h⟩) (fun h ↦ ⟨1, (h1s w).mpr h⟩))
  intro i₁ i₂ hne
  rcases fin2_eq_zero_or_one i₁ with rfl | rfl <;>
    rcases fin2_eq_zero_or_one i₂ with rfl | rfl
  · exact absurd rfl hne
  · exact List.disjoint_left.mpr fun w h0 h1 ↦
      List.disjoint_left.mp hdisj ((h0s w).mp h0) ((h1s w).mp h1)
  · exact List.disjoint_left.mpr fun w h1 h0 ↦
      List.disjoint_left.mp hdisj ((h0s w).mp h0) ((h1s w).mp h1)
  · exact absurd rfl hne

private lemma hasPairedPathCover_fin2_three_layers {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} {L : Fin ℓ → Set V} (hw : IsWeld G L) (hbip : G.IsBipartite)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (j₁ j₂ j₃ : Fin ℓ) {s t : Fin 2 → V}
    (hs : s.Injective) (ht : t.Injective) (hst : ∀ i r, s i ≠ t r)
    (P₀ : G.Walk (s 0) (t 0)) (P₁ : G.Walk (s 1) (t 1))
    (hP₀ : P₀.IsPath) (hP₁ : P₁.IsPath) (hdisj : P₀.support.Disjoint P₁.support)
    (hsub₀ : ∀ w ∈ P₀.support, w ∈ L j₁ ∨ w ∈ L j₂ ∨ w ∈ L j₃)
    (hsub₁ : ∀ w ∈ P₁.support, w ∈ L j₁ ∨ w ∈ L j₂ ∨ w ∈ L j₃)
    (hcov₁ : ∀ w ∈ L j₁, w ∈ P₀.support ∨ w ∈ P₁.support)
    (hcov₂ : ∀ w ∈ L j₂, w ∈ P₀.support ∨ w ∈ P₁.support)
    (hcov₃ : ∀ w ∈ L j₃, w ∈ P₀.support ∨ w ∈ P₁.support) :
    G.HasPairedPathCover s t := by
  have toU : ∀ {w}, w ∈ L j₁ ∨ w ∈ L j₂ ∨ w ∈ L j₃ →
      w ∈ ⋃ j ∈ (({j₁, j₂, j₃} : Finset (Fin ℓ)) : Set (Fin ℓ)), L j := by
    rintro w (h | h | h) <;> exact Set.mem_biUnion (by simp) h
  refine hasPairedPathCover_fin2_of_layer_walks hw hbip hlace heq_ex {j₁, j₂, j₃}
    hs ht hst P₀ P₁ hP₀ hP₁ hdisj (fun w hw ↦ toU (hsub₀ w hw)) (fun w hw ↦ toU (hsub₁ w hw))
    fun w hwU ↦ ?_
  obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
  have hj' : j = j₁ ∨ j = j₂ ∨ j = j₃ := by simpa using hj
  rcases hj' with h1 | h2 | h3
  · exact hcov₁ w (h1 ▸ hwj)
  · exact hcov₂ w (h2 ▸ hwj)
  · exact hcov₃ w (h3 ▸ hwj)

private lemma split_layer_two_black {V : Type*} [Finite V] {G : SimpleGraph V}
    {ℓ : ℕ} {L : Fin ℓ → Set V} {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {j : Fin ℓ}
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hpos_V₂ : 0 < (L j ∩ V₂).ncard) {a b : V} (hab : a ≠ b)
    (haL : a ∈ L j) (hbL : b ∈ L j) (ha₁ : a ∈ V₁) (hb₁ : b ∈ V₁) :
    ∃ (v₁ v₂ : V) (A₁ : G.Walk a v₁) (A₂ : G.Walk b v₂),
      v₁ ∈ L j ∧ v₂ ∈ L j ∧ v₁ ∈ V₂ ∧ v₂ ∈ V₂ ∧ v₁ ≠ v₂ ∧
      A₁.IsPath ∧ A₂.IsPath ∧ A₁.support.Disjoint A₂.support ∧
      (∀ w ∈ A₁.support, w ∈ L j) ∧ (∀ w ∈ A₂.support, w ∈ L j) ∧
      (∀ w ∈ L j, w ∈ A₁.support ∨ w ∈ A₂.support) := by
  obtain ⟨v₂, hv₂L, hv₂V₂⟩ := (Set.ncard_pos (Set.toFinite (L j ∩ V₂))).mp hpos_V₂
  obtain ⟨Pbar, hPbar_path, hPbar_sub, hPbar_cov⟩ :=
    layer_ham_path_of_opp_color hcov haL hv₂L (Or.inl ⟨ha₁, hv₂V₂⟩)
  obtain ⟨v₁, hv₁b, A₁, A₂, -, hA₁, hA₂, hA_disj, hA_supp⟩ :=
    hPbar_path.split_before_mem (hPbar_cov b hbL) hab.symm
  have hA₁_sub : ∀ w ∈ A₁.support, w ∈ L j := fun w hw ↦ hPbar_sub w ((hA_supp w).mpr (Or.inl hw))
  have hA₂_sub : ∀ w ∈ A₂.support, w ∈ L j := fun w hw ↦ hPbar_sub w ((hA_supp w).mpr (Or.inr hw))
  refine ⟨v₁, v₂, A₁, A₂, hA₁_sub v₁ (Walk.end_mem_support A₁), hv₂L,
    hbip.mem_of_mem_adj hb₁ hv₁b.symm, hv₂V₂, fun hEq ↦ List.disjoint_left.mp hA_disj
      (Walk.end_mem_support A₁) (hEq ▸ Walk.end_mem_support A₂),
    hA₁, hA₂, hA_disj, hA₁_sub, hA₂_sub, fun w hw ↦ (hA_supp w).mp (hPbar_cov w hw)⟩

private lemma exists_equitable_of_laceable_even {W : Type*} {H : SimpleGraph W}
    (hlace : H.IsHamiltonianLaceable) (heven : Even (Nat.card W)) :
    ∃ A B : Set W, H.IsEquitableBipartition A B := by
  rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def] at hlace
  obtain ⟨A, B, hW⟩ := hlace
  have : Finite W := hW.finite
  have hBip : H.IsFullBipartition A B := hW.isFullBipartition
  have hdiff : Int.natAbs ((A.ncard : ℤ) - (B.ncard : ℤ)) ≤ 1 := hW.natAbs_sub_le
  have hsum : A.ncard + B.ncard = Nat.card W := by
    rw [← Set.ncard_union_eq hBip.disjoint (Set.toFinite A) (Set.toFinite B),
      hBip.union_eq, Set.ncard_univ]
  obtain ⟨k, hk⟩ := heven
  exact ⟨A, B, ⟨inferInstance, hBip, by omega⟩⟩

end Helpers

section RankTwo

/-- Side-prescribed `1`-PDPC coverability for rank-`2` even-or-unit transposition-like graphs:
for any bipartition `(V₁, V₂)` of a rank-`2` even-or-unit transposition-like graph `G`, every
black-white pair `(s 0, t 0)` is connected by a Hamiltonian path. -/
theorem evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable {V : Type*}
    {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hG : IsEvenOrUnitTranspositionLike G 2) (hbip : G.IsFullBipartition V₁ V₂) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ 1 := by
  rw [isBipartitePairedPathCoverableWith_def]
  refine ⟨hbip, fun s t hs_inj ht_inj hs_V₁ ht_V₂ ↦ ?_⟩
  have : Finite V := hG.finite
  obtain ⟨ℓ, L, hℓ, hw, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp hG
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  have hpos : 0 < (L j₀).ncard :=
    (Set.ncard_pos (Set.toFinite (L j₀))).mpr ⟨_, hw.layerNeighbor_mem (s 0) j₀⟩
  rcases (isEvenOrUnitTranspositionLike_one.mp (hlayers j₀)).2 with h1 | heven
  · -- Case 1: `|L j| = 1` for all `j`, so `G ≅ K_ℓ`, hence `ℓ = 2` and `G = K_2`.
    have hcard1 : ∀ j : Fin ℓ, (L j).ncard = 1 := fun j ↦ by
      rw [hw.ncard_layer_eq j j₀, ← Nat.card_coe_set_eq, h1]
    have hsub : ∀ j : Fin ℓ, ∀ x y, x ∈ L j → y ∈ L j → x = y := fun j x y hx hy ↦ by
      have : Subsingleton ↥(L j) :=
        Finite.card_le_one_iff_subsingleton.mp (by rw [Nat.card_coe_set_eq, hcard1 j])
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥(L j)) ⟨y, hy⟩)
    have hℓ_eq : ℓ = 2 := by
      by_contra hne2
      have hℓ3 : 3 ≤ ℓ := by omega
      let i0 : Fin ℓ := ⟨0, by omega⟩
      let i1 : Fin ℓ := ⟨1, by omega⟩
      let i2 : Fin ℓ := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      let v0 : V := hw.layerNeighbor (s 0) i0
      let v1 : V := hw.layerNeighbor v0 i1
      let v2 : V := hw.layerNeighbor v0 i2
      have hv0 : v0 ∈ L i0 := hw.layerNeighbor_mem (s 0) i0
      have hv1 : v1 ∈ L i1 := hw.layerNeighbor_mem v0 i1
      have hv2 : v2 ∈ L i2 := hw.layerNeighbor_mem v0 i2
      have hadj01 : G.Adj v0 v1 := adj_layerNeighbor_of_mem hw h01 hv0
      have hadj02 : G.Adj v0 v2 := adj_layerNeighbor_of_mem hw h02 hv0
      have hadj12 : G.Adj v1 v2 := by
        rw [← hsub i2 _ _ (hw.layerNeighbor_mem v1 i2) hv2]
        exact adj_layerNeighbor_of_mem hw h12 hv1
      rcases hbip.mem_or_mem v0 with h0V₁ | h0V₂
      · exact Set.disjoint_left.mp hbip.disjoint
          (hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj h0V₁ hadj01) hadj12)
          (hbip.mem_of_mem_adj h0V₁ hadj02)
      · exact Set.disjoint_left.mp hbip.disjoint
          (hbip.mem_of_mem_adj' h0V₂ hadj02)
          (hbip.mem_of_mem_adj (hbip.mem_of_mem_adj' h0V₂ hadj01) hadj12)
    let ja : Fin ℓ := hw.layerIndex (s 0)
    let jb : Fin ℓ := hw.layerIndex (t 0)
    have hjab : ja ≠ jb := fun hEq ↦
      hst 0 0 (hsub ja (s 0) (t 0) (hw.mem_layerIndex (s 0)) (hEq ▸ hw.mem_layerIndex (t 0)))
    have hadj_st : G.Adj (s 0) (t 0) := by
      rw [← hsub jb _ _ (hw.layerNeighbor_mem (s 0) jb) (hw.mem_layerIndex (t 0))]
      exact adj_layerNeighbor_of_mem hw hjab (hw.mem_layerIndex (s 0))
    rw [hasPairedPathCover_def]
    refine ⟨hs_inj, ht_inj, hst, fun i ↦ (edgeWalk hadj_st).copy
        (by rw [Subsingleton.elim i 0]) (by rw [Subsingleton.elim i 0]),
      fun i ↦ by simp [isPath_edgeWalk], fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne,
      fun w ↦ ?_⟩
    have hidx : hw.layerIndex w = ja ∨ hw.layerIndex w = jb := by
      have hne_val : ja.val ≠ jb.val := fun h ↦ hjab (Fin.ext h)
      have hval : (hw.layerIndex w).val = ja.val ∨ (hw.layerIndex w).val = jb.val := by
        have := (hw.layerIndex w).isLt; have := ja.isLt; have := jb.isLt; omega
      exact hval.imp Fin.ext Fin.ext
    refine ⟨0, ?_⟩
    simp only [Walk.support_copy, support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false]
    rcases hidx with hwa | hwb
    · exact Or.inl (hsub ja w (s 0) (hwa ▸ hw.mem_layerIndex w) (hw.mem_layerIndex (s 0)))
    · exact Or.inr (hsub jb w (t 0) (hwb ▸ hw.mem_layerIndex w) (hw.mem_layerIndex (t 0)))
  · -- Case 2: `|L j|` is even (and `≥ 2`) for all `j`.
    have hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable := fun j ↦
      (hlayers j).isTranspositionLike.isHamiltonianLaceable_of_bipartite_one
        (hbip.induce (L j)).isBipartite
    have heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B := fun j ↦
      exists_equitable_of_laceable_even (hlace j) (by rwa [hw.natCard_layer_eq j j₀])
    have hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1 := fun j ↦
      isBipartitePairedPathCoverableWith_layer_one hbip (hlace j) (heq_ex j)
    let j₁ : Fin ℓ := hw.layerIndex (s 0)
    let j₂ : Fin ℓ := hw.layerIndex (t 0)
    by_cases hj₁₂ : j₁ = j₂
    · obtain ⟨Q, hQ_path, hQ_sub, hQ_cov⟩ := layer_ham_path_of_opp_color (hcov j₁)
        (hw.mem_layerIndex (s 0)) (hj₁₂ ▸ hw.mem_layerIndex (t 0)) (Or.inl ⟨hs_V₁ 0, ht_V₂ 0⟩)
      refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex {j₁} le_rfl
        hs_inj ht_inj hst (fun i ↦ Q.copy (by rw [Subsingleton.elim i 0])
          (by rw [Subsingleton.elim i 0]))
        (fun i ↦ by simpa using hQ_path) (fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne)
        (fun i w hwQ ↦ Set.mem_biUnion (Finset.mem_singleton_self j₁)
          (hQ_sub w (by simpa using hwQ))) (fun w hwU ↦ ?_)
      obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
      rw [Finset.mem_coe, Finset.mem_singleton] at hj
      exact ⟨0, by simpa using hQ_cov w (hj ▸ hwj)⟩
    · have hpos_j₁ : 0 < (L j₁).ncard := by rwa [hw.ncard_layer_eq j₁ j₀]
      have hheq := ncard_layer_inter_bipartition_eq_of_equitable
        (isEquitableBipartition_induce_of_preconnected hbip (hlace j₁).preconnected (heq_ex j₁))
      obtain ⟨v, hv_j₁, hv_V₂⟩ := (Set.ncard_pos (Set.toFinite (L j₁ ∩ V₂))).mp (by omega)
      let u : V := hw.layerNeighbor v j₂
      have hadj_vu : G.Adj v u := adj_layerNeighbor_of_mem hw hj₁₂ hv_j₁
      obtain ⟨Q₁, hQ₁_path, hQ₁_sub, hQ₁_cov⟩ := layer_ham_path_of_opp_color (hcov j₁)
        (hw.mem_layerIndex (s 0)) hv_j₁ (Or.inl ⟨hs_V₁ 0, hv_V₂⟩)
      obtain ⟨Q₂, hQ₂_path, hQ₂_sub, hQ₂_cov⟩ := layer_ham_path_of_opp_color (hcov j₂)
        (hw.layerNeighbor_mem v j₂) (hw.mem_layerIndex (t 0))
        (Or.inl ⟨hbip.mem_of_mem_adj' hv_V₂ hadj_vu, ht_V₂ 0⟩)
      let Q : G.Walk (s 0) (t 0) := glue2 Q₁ Q₂ hadj_vu
      have hQ_path : Q.IsPath :=
        isPath_glue2 hQ₁_path hQ₂_path hadj_vu (hw.disjoint_support_of_layers hj₁₂ hQ₁_sub hQ₂_sub)
      refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex {j₁, j₂} le_rfl
        hs_inj ht_inj hst (fun i ↦ Q.copy (by rw [Subsingleton.elim i 0])
          (by rw [Subsingleton.elim i 0]))
        (fun i ↦ by simpa using hQ_path) (fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne)
        (fun i w hwQ ↦ ?_) (fun w hwU ↦ ?_)
      · simp only [Walk.support_copy, Q, mem_support_glue2] at hwQ
        exact hwQ.elim (fun h ↦ Set.mem_biUnion (by simp) (hQ₁_sub w h))
          (fun h ↦ Set.mem_biUnion (by simp) (hQ₂_sub w h))
      · obtain ⟨j, hj, hwj⟩ := Set.mem_iUnion₂.mp hwU
        have hj' : j = j₁ ∨ j = j₂ := by simpa using hj
        refine ⟨0, ?_⟩
        simp only [Walk.support_copy, Q, mem_support_glue2]
        exact hj'.elim (fun h ↦ Or.inl (hQ₁_cov w (h ▸ hwj)))
          (fun h ↦ Or.inr (hQ₂_cov w (h ▸ hwj)))

/-- Every bipartite rank-`2` even-or-unit transposition-like graph is Hamiltonian-laceable. -/
theorem evenOrUnitTranspositionLike_rank_two_hamiltonianLaceable {V : Type*} {G : SimpleGraph V}
    (hG : IsEvenOrUnitTranspositionLike G 2) (hbip : G.IsBipartite) :
    G.IsHamiltonianLaceable := by
  obtain ⟨V₁, V₂, hBip⟩ := hbip.exists_isFullBipartition
  have hEq : G.IsEquitableBipartition V₁ V₂ :=
    hG.isTranspositionLike.isEquitableBipartition (by decide) hBip
  rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def]
  exact ⟨V₁, V₂, (isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith
    hEq).mp (evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable hG hBip)⟩

private lemma evenOrUnitTranspositionLike_rank_two_isBipartitePairedPathCoverable {V : Type*}
    {G : SimpleGraph V} (hG : IsEvenOrUnitTranspositionLike G 2) (hbip : G.IsBipartite) :
    G.IsBipartitePairedPathCoverable 1 := by
  obtain ⟨V₁, V₂, hBip⟩ := hbip.exists_isFullBipartition
  exact ⟨V₁, V₂, hG.isTranspositionLike.isEquitableBipartition (by decide) hBip,
    evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable hG hBip⟩

end RankTwo

section RankThreeCases

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Rank-`3` `2`-PDPC when all endpoints lie in a single layer: `S ∪ T ⊆ L j₀`. -/
private theorem rank3_case2 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 2 ≤ ℓ)
    (hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin 2 → V} (hs_inj : s.Injective) (ht_inj : t.Injective) (hst : ∀ i r, s i ≠ t r)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs₀ : ∀ i, s i ∈ L j₀) (ht₀ : ∀ i, t i ∈ L j₀) :
    G.HasPairedPathCover s t := by
  obtain ⟨j₁, hj₀₁⟩ := exists_ne_layer hℓ j₀
  obtain ⟨Pbar, hPbar_path, hPbar_sub, hPbar_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₀) (hs₀ 0) (ht₀ 0) (Or.inl ⟨hs_V₁ 0, ht_V₂ 0⟩)
  obtain ⟨x, y, A₁, A₂, M, hopp, hA₁, hA₂, hM, hd₁₂, hd₁M, hd₂M, hsupp⟩ :=
    split_path_at_two_opp_color hbip (hs_V₁ 0) (ht_V₂ 0) (hs_V₁ 1) (ht_V₂ 1) hPbar_path
      (hPbar_cov _ (hs₀ 1)) (hPbar_cov _ (ht₀ 1))
      (hs_inj.ne (by decide)) (ht_inj.ne (by decide))
  have hA₁_sub : ∀ w ∈ A₁.support, w ∈ L j₀ := fun w hw ↦ hPbar_sub w ((hsupp w).mpr (Or.inl hw))
  have hA₂_sub : ∀ w ∈ A₂.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub w ((hsupp w).mpr (Or.inr (Or.inl hw)))
  have hM_sub : ∀ w ∈ M.support, w ∈ L j₀ := fun w hw ↦
    hPbar_sub w ((hsupp w).mpr (Or.inr (Or.inr hw)))
  obtain ⟨H, hadjx, hadjy, hH_path, hH_sub, hH_cov⟩ :=
    cross_layer_ham_path hw hbip hj₀₁ (hcov j₁)
      (hA₁_sub x (Walk.end_mem_support A₁)) (hA₂_sub y (Walk.start_mem_support A₂)) hopp
  let P₀ : G.Walk (s 0) (t 0) := glue3 A₁ H A₂ hadjx hadjy.symm
  refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₀ j₁ j₁
    hs_inj ht_inj hst P₀ M ?_ hM ?_ ?_ (fun w hwM ↦ Or.inl (hM_sub w hwM)) ?_ ?_ ?_
  · exact isPath_glue3 hA₁ hH_path hA₂ hadjx hadjy.symm
      (hw.disjoint_support_of_layers hj₀₁ hA₁_sub hH_sub) hd₁₂
      (hw.disjoint_support_of_layers hj₀₁.symm hH_sub hA₂_sub)
  · refine List.disjoint_left.mpr fun w hw₀ hwM ↦ ?_
    rcases (mem_support_glue3 A₁ H A₂ hadjx hadjy.symm w).mp hw₀ with h1 | hH | h2
    · exact List.disjoint_left.mp hd₁M h1 hwM
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₀₁.symm) (hH_sub w hH) (hM_sub w hwM)
    · exact List.disjoint_left.mp hd₂M h2 hwM
  · intro w hw₀
    rcases (mem_support_glue3 A₁ H A₂ hadjx hadjy.symm w).mp hw₀ with h1 | hH | h2
    exacts [Or.inl (hA₁_sub w h1), Or.inr (Or.inl (hH_sub w hH)), Or.inl (hA₂_sub w h2)]
  · intro w hwj
    rcases (hsupp w).mp (hPbar_cov w hwj) with h1 | h2 | hM'
    · exact Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inl h1))
    · exact Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inr h2)))
    · exact Or.inr hM'
  · exact fun w hwj ↦ Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inl (hH_cov w hwj))))
  · exact fun w hwj ↦ Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inl (hH_cov w hwj))))

/-- Rank-`3` `2`-PDPC when black and white endpoints lie in two distinct layers:
`S ⊆ L j₁` and `T ⊆ L j₂` with `j₁ ≠ j₂`. -/
private theorem rank3_case3 (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 3 ≤ ℓ)
    (hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hpos_V₂ : ∀ j : Fin ℓ, 0 < (L j ∩ V₂).ncard)
    {s t : Fin 2 → V} (hs_inj : s.Injective) (ht_inj : t.Injective) (hst : ∀ i r, s i ≠ t r)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂) (hs₁ : ∀ i, s i ∈ L j₁) (ht₂ : ∀ i, t i ∈ L j₂) :
    G.HasPairedPathCover s t := by
  obtain ⟨j₃, hj₃₁, hj₃₂⟩ := exists_third_layer hℓ j₁ j₂
  obtain ⟨v₁, v₂, A₁, A₂, hv₁_j₁, hv₂_j₁, hv₁_V₂, hv₂_V₂, hv₁₂,
      hA₁, hA₂, hA_disj, hA₁_sub, hA₂_sub, hA_cov⟩ :=
    split_layer_two_black hbip (hcov j₁) (hpos_V₂ j₁) (hs_inj.ne (by decide))
      (hs₁ 0) (hs₁ 1) (hs_V₁ 0) (hs_V₁ 1)
  have hadj_v₁ : G.Adj v₁ (hw.layerNeighbor v₁ j₂) := adj_layerNeighbor_of_mem hw hj₁₂ hv₁_j₁
  have hadj_v₂ : G.Adj v₂ (hw.layerNeighbor v₂ j₂) := adj_layerNeighbor_of_mem hw hj₁₂ hv₂_j₁
  have hv₁s_V₁ : hw.layerNeighbor v₁ j₂ ∈ V₁ := hbip.mem_of_mem_adj' hv₁_V₂ hadj_v₁
  have hv₂s_V₁ : hw.layerNeighbor v₂ j₂ ∈ V₁ := hbip.mem_of_mem_adj' hv₂_V₂ hadj_v₂
  have hv₂s_ne : hw.layerNeighbor v₂ j₂ ≠ hw.layerNeighbor v₁ j₂ := fun hEq ↦
    hv₁₂ ((hw.layerNeighbor_eq_layerNeighbor_iff hv₂_j₁ hv₁_j₁).mp hEq).symm
  obtain ⟨Phat, hPhat_path, hPhat_sub, hPhat_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₂) (hw.layerNeighbor_mem v₁ j₂) (ht₂ 0)
      (Or.inl ⟨hv₁s_V₁, ht_V₂ 0⟩)
  obtain ⟨x, y, B₁, B₂, M, hopp, hB₁, hB₂, hM, hdB₁₂, hdB₁M, hdB₂M, hB_supp⟩ :=
    split_path_at_two_opp_color hbip hv₁s_V₁ (ht_V₂ 0) hv₂s_V₁ (ht_V₂ 1) hPhat_path
      (hPhat_cov _ (hw.layerNeighbor_mem v₂ j₂)) (hPhat_cov _ (ht₂ 1))
      hv₂s_ne (ht_inj.ne (by decide))
  have hB₁_sub : ∀ w ∈ B₁.support, w ∈ L j₂ := fun w hw ↦ hPhat_sub w ((hB_supp w).mpr (Or.inl hw))
  have hB₂_sub : ∀ w ∈ B₂.support, w ∈ L j₂ := fun w hw ↦
    hPhat_sub w ((hB_supp w).mpr (Or.inr (Or.inl hw)))
  have hM_sub : ∀ w ∈ M.support, w ∈ L j₂ := fun w hw ↦
    hPhat_sub w ((hB_supp w).mpr (Or.inr (Or.inr hw)))
  obtain ⟨H, hadjx, hadjy, hH_path, hH_sub, hH_cov⟩ :=
    cross_layer_ham_path hw hbip hj₃₂.symm (hcov j₃)
      (hB₁_sub x (Walk.end_mem_support B₁)) (hB₂_sub y (Walk.start_mem_support B₂)) hopp
  let P₀ : G.Walk (s 0) (t 0) := glue4 A₁ B₁ H B₂ hadj_v₁ hadjx hadjy.symm
  let P₁ : G.Walk (s 1) (t 1) := glue2 A₂ M hadj_v₂
  refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₁ j₂ j₃
    hs_inj ht_inj hst P₀ P₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact isPath_glue4 hA₁ hB₁ hH_path hB₂ hadj_v₁ hadjx hadjy.symm
      (hw.disjoint_support_of_layers hj₁₂ hA₁_sub hB₁_sub)
      (hw.disjoint_support_of_layers hj₃₁.symm hA₁_sub hH_sub)
      (hw.disjoint_support_of_layers hj₁₂ hA₁_sub hB₂_sub)
      (hw.disjoint_support_of_layers hj₃₂.symm hB₁_sub hH_sub) hdB₁₂
      (hw.disjoint_support_of_layers hj₃₂ hH_sub hB₂_sub)
  · exact isPath_glue2 hA₂ hM hadj_v₂ (hw.disjoint_support_of_layers hj₁₂ hA₂_sub hM_sub)
  · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
    rcases (mem_support_glue4 A₁ B₁ H B₂ hadj_v₁ hadjx hadjy.symm w).mp hw₀ with
        h1 | h2 | h3 | h4 <;>
      rcases (mem_support_glue2 A₂ M hadj_v₂ w).mp hw₁ with hA | hM'
    · exact List.disjoint_left.mp hA_disj h1 hA
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hA₁_sub w h1) (hM_sub w hM')
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) (hB₁_sub w h2) (hA₂_sub w hA)
    · exact List.disjoint_left.mp hdB₁M h2 hM'
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₁) (hH_sub w h3) (hA₂_sub w hA)
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₂) (hH_sub w h3) (hM_sub w hM')
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) (hB₂_sub w h4) (hA₂_sub w hA)
    · exact List.disjoint_left.mp hdB₂M h4 hM'
  · intro w hw₀
    rcases (mem_support_glue4 A₁ B₁ H B₂ hadj_v₁ hadjx hadjy.symm w).mp hw₀ with h1 | h2 | h3 | h4
    exacts [Or.inl (hA₁_sub w h1), Or.inr (Or.inl (hB₁_sub w h2)),
      Or.inr (Or.inr (hH_sub w h3)), Or.inr (Or.inl (hB₂_sub w h4))]
  · intro w hw₁
    rcases (mem_support_glue2 A₂ M hadj_v₂ w).mp hw₁ with hA | hM'
    exacts [Or.inl (hA₂_sub w hA), Or.inr (Or.inl (hM_sub w hM'))]
  · intro w hwj
    rcases hA_cov w hwj with h1 | h2
    · exact Or.inl ((mem_support_glue4 _ _ _ _ _ _ _ w).mpr (Or.inl h1))
    · exact Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inl h2))
  · intro w hwj
    rcases (hB_supp w).mp (hPhat_cov w hwj) with h1 | h2 | hM'
    · exact Or.inl ((mem_support_glue4 _ _ _ _ _ _ _ w).mpr (Or.inr (Or.inl h1)))
    · exact Or.inl ((mem_support_glue4 _ _ _ _ _ _ _ w).mpr (Or.inr (Or.inr (Or.inr h2))))
    · exact Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inr hM'))
  · exact fun w hwj ↦
      Or.inl ((mem_support_glue4 _ _ _ _ _ _ _ w).mpr (Or.inr (Or.inr (Or.inl (hH_cov w hwj)))))

/-- Normalized one-sided rank-`3` `2`-PDPC with `S ⊆ L j₀`, `t 1 ∉ L j₀`, and `w_j ≤ 1` for all
`j ≠ j₀`. -/
private theorem rank3_case4_norm (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 3 ≤ ℓ)
    (hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hpos_V₂ : ∀ j : Fin ℓ, 0 < (L j ∩ V₂).ncard)
    {s t : Fin 2 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ : Fin ℓ} (hs₀ : ∀ i, s i ∈ L j₀) (ht1_not : t 1 ∉ L j₀)
    (hother : ∀ j : Fin ℓ, j ≠ j₀ → layerWeight L s t j ≤ 1) :
    G.HasPairedPathCover s t := by
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  by_cases ht0 : t 0 ∈ L j₀
  · -- Subcase `t 0 ∈ L j₀`, `t 1 ∈ L j₁` (`j₁ ≠ j₀`), auxiliary layer `j₂ ∉ {j₀, j₁}`.
    let j₁ : Fin ℓ := hw.layerIndex (t 1)
    have hj₁₀ : j₁ ≠ j₀ := fun hEq ↦ ht1_not (hEq ▸ hw.mem_layerIndex (t 1))
    obtain ⟨j₂, hj₂₀, hj₂₁⟩ := exists_third_layer hℓ j₀ j₁
    obtain ⟨Pbar, hPbar_path, hPbar_sub, hPbar_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₀) (hs₀ 0) ht0 (Or.inl ⟨hs_V₁ 0, ht_V₂ 0⟩)
    obtain ⟨u₁, v₂, v₁, Q₁, Q₂, -, hv₂s, -, hu₁_V₁, hv₂_V₂, hv₁_V₂,
        hQ₁, hQ₂, hdQ₁₂, hdQ₁_m, hdQ₂_m, hsupp⟩ :=
      split_path_at_black_interior hbip (hs_V₁ 0) (hs_V₁ 1) hPbar_path
        (hPbar_cov _ (hs₀ 1)) (hs_inj.ne (by decide)) (hst 1 0)
    have hQ₁_sub : ∀ w ∈ Q₁.support, w ∈ L j₀ := fun w hw ↦ hPbar_sub w ((hsupp w).mpr (Or.inl hw))
    have hQ₂_sub : ∀ w ∈ Q₂.support, w ∈ L j₀ := fun w hw ↦
      hPbar_sub w ((hsupp w).mpr (Or.inr (Or.inr hw)))
    have hv₂_j₀ : v₂ ∈ L j₀ := hPbar_sub v₂ ((hsupp v₂).mpr (Or.inr (Or.inl (by simp))))
    obtain ⟨H₂, hadj_u₁, hadj_v₁, hH₂_path, hH₂_sub, hH₂_cov⟩ :=
      cross_layer_ham_path hw hbip hj₂₀.symm (hcov j₂)
        (hQ₁_sub u₁ (Walk.end_mem_support Q₁)) (hQ₂_sub v₁ (Walk.start_mem_support Q₂))
        (Or.inl ⟨hu₁_V₁, hv₁_V₂⟩)
    have hadj_v₂ : G.Adj v₂ (hw.layerNeighbor v₂ j₁) := adj_layerNeighbor_of_mem hw hj₁₀.symm hv₂_j₀
    obtain ⟨H₁, hH₁_path, hH₁_sub, hH₁_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₁) (hw.layerNeighbor_mem v₂ j₁)
        (hw.mem_layerIndex (t 1)) (Or.inl ⟨hbip.mem_of_mem_adj' hv₂_V₂ hadj_v₂, ht_V₂ 1⟩)
    let E : G.Walk (s 1) v₂ := edgeWalk hv₂s.symm
    have hE_supp : ∀ w, w ∈ E.support ↔ w ∈ [v₂, s 1] := fun w ↦ by simp [E, or_comm]
    have hE_sub : ∀ w ∈ E.support, w ∈ L j₀ := fun w hw ↦
      hPbar_sub w ((hsupp w).mpr (Or.inr (Or.inl ((hE_supp w).mp hw))))
    let P₀ : G.Walk (s 0) (t 0) := glue3 Q₁ H₂ Q₂ hadj_u₁ hadj_v₁.symm
    let P₁ : G.Walk (s 1) (t 1) := glue2 E H₁ hadj_v₂
    refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₀ j₁ j₂
      hs_inj ht_inj hst P₀ P₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue3 hQ₁ hH₂_path hQ₂ hadj_u₁ hadj_v₁.symm
        (hw.disjoint_support_of_layers hj₂₀.symm hQ₁_sub hH₂_sub) hdQ₁₂
        (hw.disjoint_support_of_layers hj₂₀ hH₂_sub hQ₂_sub)
    · exact isPath_glue2 (isPath_edgeWalk hv₂s.symm) hH₁_path hadj_v₂
        (hw.disjoint_support_of_layers hj₁₀.symm hE_sub hH₁_sub)
    · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
      rcases (mem_support_glue3 Q₁ H₂ Q₂ hadj_u₁ hadj_v₁.symm w).mp hw₀ with h1 | hH | h2 <;>
        rcases (mem_support_glue2 E H₁ hadj_v₂ w).mp hw₁ with hE | hH₁'
      · exact List.disjoint_left.mp hdQ₁_m h1 ((hE_supp w).mp hE)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀.symm) (hQ₁_sub w h1) (hH₁_sub w hH₁')
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₀) (hH₂_sub w hH) (hE_sub w hE)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₁) (hH₂_sub w hH) (hH₁_sub w hH₁')
      · exact List.disjoint_left.mp hdQ₂_m h2 ((hE_supp w).mp hE)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀.symm) (hQ₂_sub w h2) (hH₁_sub w hH₁')
    · intro w hw₀
      rcases (mem_support_glue3 Q₁ H₂ Q₂ hadj_u₁ hadj_v₁.symm w).mp hw₀ with h1 | hH | h2
      exacts [Or.inl (hQ₁_sub w h1), Or.inr (Or.inr (hH₂_sub w hH)), Or.inl (hQ₂_sub w h2)]
    · intro w hw₁
      rcases (mem_support_glue2 E H₁ hadj_v₂ w).mp hw₁ with hE | hH₁'
      exacts [Or.inl (hE_sub w hE), Or.inr (Or.inl (hH₁_sub w hH₁'))]
    · intro w hwj
      rcases (hsupp w).mp (hPbar_cov w hwj) with h1 | hM | h2
      · exact Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inl h1))
      · exact Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inl ((hE_supp w).mpr hM)))
      · exact Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inr h2)))
    · exact fun w hwj ↦ Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inr (hH₁_cov w hwj)))
    · exact fun w hwj ↦
        Or.inl ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inl (hH₂_cov w hwj))))
  · -- Subcase `t 0 ∉ L j₀`, so `t 0 ∈ L j₁` and `t 1 ∈ L j₂` lie in distinct layers `≠ j₀`.
    let j₁ : Fin ℓ := hw.layerIndex (t 0)
    let j₂ : Fin ℓ := hw.layerIndex (t 1)
    have hj₁₀ : j₁ ≠ j₀ := fun hEq ↦ ht0 (hEq ▸ hw.mem_layerIndex (t 0))
    have hj₂₀ : j₂ ≠ j₀ := fun hEq ↦ ht1_not (hEq ▸ hw.mem_layerIndex (t 1))
    have hj₁₂ : j₁ ≠ j₂ := fun hEq ↦ by
      have hw1 : layerWeight L s t j₁ = 2 := layerWeight_eq_two_of_two_mem
        (Or.inr (hw.mem_layerIndex (t 0))) (Or.inr (hEq ▸ hw.mem_layerIndex (t 1)))
      have hle := hother j₁ hj₁₀; omega
    obtain ⟨v₁, v₂, A₁, A₂, hv₁_j₀, hv₂_j₀, hv₁_V₂, hv₂_V₂, -,
        hA₁, hA₂, hA_disj, hA₁_sub, hA₂_sub, hA_cov⟩ :=
      split_layer_two_black hbip (hcov j₀) (hpos_V₂ j₀) (hs_inj.ne (by decide))
        (hs₀ 0) (hs₀ 1) (hs_V₁ 0) (hs_V₁ 1)
    have hadj_v₁ : G.Adj v₁ (hw.layerNeighbor v₁ j₁) := adj_layerNeighbor_of_mem hw hj₁₀.symm hv₁_j₀
    have hadj_v₂ : G.Adj v₂ (hw.layerNeighbor v₂ j₂) := adj_layerNeighbor_of_mem hw hj₂₀.symm hv₂_j₀
    obtain ⟨H₁, hH₁_path, hH₁_sub, hH₁_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₁) (hw.layerNeighbor_mem v₁ j₁)
        (hw.mem_layerIndex (t 0)) (Or.inl ⟨hbip.mem_of_mem_adj' hv₁_V₂ hadj_v₁, ht_V₂ 0⟩)
    obtain ⟨H₂, hH₂_path, hH₂_sub, hH₂_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₂) (hw.layerNeighbor_mem v₂ j₂)
        (hw.mem_layerIndex (t 1)) (Or.inl ⟨hbip.mem_of_mem_adj' hv₂_V₂ hadj_v₂, ht_V₂ 1⟩)
    let P₀ : G.Walk (s 0) (t 0) := glue2 A₁ H₁ hadj_v₁
    let P₁ : G.Walk (s 1) (t 1) := glue2 A₂ H₂ hadj_v₂
    refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₀ j₁ j₂
      hs_inj ht_inj hst P₀ P₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact isPath_glue2 hA₁ hH₁_path hadj_v₁
        (hw.disjoint_support_of_layers hj₁₀.symm hA₁_sub hH₁_sub)
    · exact isPath_glue2 hA₂ hH₂_path hadj_v₂
        (hw.disjoint_support_of_layers hj₂₀.symm hA₂_sub hH₂_sub)
    · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
      rcases (mem_support_glue2 A₁ H₁ hadj_v₁ w).mp hw₀ with h1 | hH₁' <;>
        rcases (mem_support_glue2 A₂ H₂ hadj_v₂ w).mp hw₁ with h2 | hH₂'
      · exact List.disjoint_left.mp hA_disj h1 h2
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₀.symm) (hA₁_sub w h1) (hH₂_sub w hH₂')
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀) (hH₁_sub w hH₁') (hA₂_sub w h2)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hH₁_sub w hH₁') (hH₂_sub w hH₂')
    · intro w hw₀
      rcases (mem_support_glue2 A₁ H₁ hadj_v₁ w).mp hw₀ with h1 | hH₁'
      exacts [Or.inl (hA₁_sub w h1), Or.inr (Or.inl (hH₁_sub w hH₁'))]
    · intro w hw₁
      rcases (mem_support_glue2 A₂ H₂ hadj_v₂ w).mp hw₁ with h2 | hH₂'
      exacts [Or.inl (hA₂_sub w h2), Or.inr (Or.inr (hH₂_sub w hH₂'))]
    · intro w hwj
      rcases hA_cov w hwj with h1 | h2
      · exact Or.inl ((mem_support_glue2 _ _ _ w).mpr (Or.inl h1))
      · exact Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inl h2))
    · exact fun w hwj ↦ Or.inl ((mem_support_glue2 _ _ _ w).mpr (Or.inr (hH₁_cov w hwj)))
    · exact fun w hwj ↦ Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inr (hH₂_cov w hwj)))

/-- Normalized rank-`3` `2`-PDPC with `s 0, t 1 ∈ L j₀`, `t 0 ∈ L j₁`, and `s 1 ∈ L j₂` for
pairwise distinct layers `j₀, j₁, j₂`. -/
private theorem rank3_case5_norm (hw : IsWeld G L) [Finite V] {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂)
    (hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    (hcard : ∀ j : Fin ℓ, 2 ≤ (L j).ncard)
    (hsplit : ∀ j : Fin ℓ, (L j ∩ V₁).ncard = (L j ∩ V₂).ncard ∧ 2 * (L j ∩ V₁).ncard = (L j).ncard)
    {s t : Fin 2 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₀ j₁ j₂ : Fin ℓ} (hj₁₀ : j₁ ≠ j₀) (hj₂₀ : j₂ ≠ j₀) (hj₁₂ : j₁ ≠ j₂)
    (hs0_j₀ : s 0 ∈ L j₀) (ht1_j₀ : t 1 ∈ L j₀) (ht0_j₁ : t 0 ∈ L j₁) (hs1_j₂ : s 1 ∈ L j₂) :
    G.HasPairedPathCover s t := by
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  rcases eq_or_lt_of_le (hcard j₀) with hcard2 | hcard_gt2
  · -- Subcase `|L j| = 2`: `P₀ = s 0 — v — (u ~ t 0)`, `P₁ = s 1 — t 1`.
    have huniq_col : ∀ (j : Fin ℓ) (C : Set V), (L j ∩ C).ncard = 1 →
        ∀ x y, x ∈ L j → x ∈ C → y ∈ L j → y ∈ C → x = y := fun j C h1 x y hxL hxC hyL hyC ↦ by
      have : Subsingleton ↥(L j ∩ C) :=
        Finite.card_le_one_iff_subsingleton.mp (by rw [Nat.card_coe_set_eq, h1])
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hxL, hxC⟩ : ↥(L j ∩ C)) ⟨y, hyL, hyC⟩)
    have hcol1 : ∀ j : Fin ℓ, (L j ∩ V₁).ncard = 1 ∧ (L j ∩ V₂).ncard = 1 := fun j ↦ by
      have hc : (L j).ncard = 2 := by rw [hw.ncard_layer_eq j j₀, ← hcard2]
      have ⟨h1, h2⟩ := hsplit j; omega
    let v : V := hw.layerNeighbor (s 0) j₂
    have hv_j₂ : v ∈ L j₂ := hw.layerNeighbor_mem (s 0) j₂
    have hadj_s0_v : G.Adj (s 0) v := adj_layerNeighbor_of_mem hw hj₂₀.symm hs0_j₀
    have hv_V₂ : v ∈ V₂ := hbip.mem_of_mem_adj (hs_V₁ 0) hadj_s0_v
    have hadj_v_u : G.Adj v (hw.layerNeighbor v j₁) := adj_layerNeighbor_of_mem hw hj₁₂.symm hv_j₂
    obtain ⟨Q₁, hQ₁_path, hQ₁_sub, hQ₁_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₁) (hw.layerNeighbor_mem v j₁) ht0_j₁
        (Or.inl ⟨hbip.mem_of_mem_adj' hv_V₂ hadj_v_u, ht_V₂ 0⟩)
    have hadj_s1_t1 : G.Adj (s 1) (t 1) := by
      have hadj := adj_layerNeighbor_of_mem hw hj₂₀ hs1_j₂
      rw [← huniq_col j₀ V₂ (hcol1 j₀).2 _ _ (hw.layerNeighbor_mem (s 1) j₀)
        (hbip.mem_of_mem_adj (hs_V₁ 1) hadj) ht1_j₀ (ht_V₂ 1)]
      exact hadj
    let P₀ : G.Walk (s 0) (t 0) := glue2 (edgeWalk hadj_s0_v) Q₁ hadj_v_u
    let P₁ : G.Walk (s 1) (t 1) := edgeWalk hadj_s1_t1
    refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₀ j₁ j₂
      hs_inj ht_inj hst P₀ P₁ ?_ (isPath_edgeWalk hadj_s1_t1) ?_ ?_ ?_ ?_ ?_ ?_
    · refine isPath_glue2 (isPath_edgeWalk hadj_s0_v) hQ₁_path hadj_v_u
        (List.disjoint_left.mpr fun w hwE hwQ ↦ ?_)
      simp only [support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hwE
      rcases hwE with rfl | rfl
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀.symm) hs0_j₀ (hQ₁_sub _ hwQ)
      · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) hv_j₂ (hQ₁_sub _ hwQ)
    · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
      simp only [P₀, P₁, mem_support_glue2, support_edgeWalk, List.mem_cons, List.not_mem_nil,
        or_false] at hw₀ hw₁
      rcases hw₁ with rfl | rfl
      · rcases hw₀ with (hEq | hEq) | hQ
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₀) hs1_j₂ (hEq ▸ hs0_j₀)
        · exact Set.disjoint_left.mp hbip.disjoint (hs_V₁ 1) (hEq ▸ hv_V₂)
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) hs1_j₂ (hQ₁_sub _ hQ)
      · rcases hw₀ with (hEq | hEq) | hQ
        · exact hst 0 1 hEq.symm
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₀.symm) ht1_j₀ (hEq ▸ hv_j₂)
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀.symm) ht1_j₀ (hQ₁_sub _ hQ)
    · intro w hw₀
      simp only [P₀, mem_support_glue2, support_edgeWalk, List.mem_cons, List.not_mem_nil,
        or_false] at hw₀
      rcases hw₀ with (rfl | rfl) | hQ
      exacts [Or.inl hs0_j₀, Or.inr (Or.inr hv_j₂), Or.inr (Or.inl (hQ₁_sub w hQ))]
    · intro w hw₁
      simp only [P₁, support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rcases hw₁ with rfl | rfl
      exacts [Or.inr (Or.inr hs1_j₂), Or.inl ht1_j₀]
    · intro w hwj
      rcases hbip.mem_or_mem w with hw₁ | hw₂
      · exact Or.inl (by simp [P₀, huniq_col j₀ V₁ (hcol1 j₀).1 w (s 0) hwj hw₁ hs0_j₀ (hs_V₁ 0)])
      · exact Or.inr (by simp [P₁, huniq_col j₀ V₂ (hcol1 j₀).2 w (t 1) hwj hw₂ ht1_j₀ (ht_V₂ 1)])
    · exact fun w hwj ↦ Or.inl ((mem_support_glue2 _ _ _ w).mpr (Or.inr (hQ₁_cov w hwj)))
    · intro w hwj
      rcases hbip.mem_or_mem w with hw₁ | hw₂
      · exact Or.inr (by simp [P₁, huniq_col j₂ V₁ (hcol1 j₂).1 w (s 1) hwj hw₁ hs1_j₂ (hs_V₁ 1)])
      · exact Or.inl (by simp [P₀, huniq_col j₂ V₂ (hcol1 j₂).2 w v hwj hw₂ hv_j₂ hv_V₂])
  · -- Subcase `|L j₀| > 2`: split Hamiltonian path `s 0 ~ t 1` after its first edge `s 0 — v`.
    obtain ⟨Pbar, hPbar_path, hPbar_sub, hPbar_cov⟩ :=
      layer_ham_path_of_opp_color (hcov j₀) hs0_j₀ ht1_j₀ (Or.inl ⟨hs_V₁ 0, ht_V₂ 1⟩)
    obtain ⟨v, hadj_s0_v, Q₁, hv_V₂, hQ₁_path, hs0_not_Q₁, hPbar_supp⟩ :=
      split_first_edge_of_opp_color hbip (hs_V₁ 0) (ht_V₂ 1) hPbar_path
    cases Q₁ with
    | nil =>
      exfalso
      have hsub_pair : L j₀ ⊆ {s 0, t 1} := fun w hw ↦ by
        rcases (hPbar_supp w).mp (hPbar_cov w hw) with rfl | hwQ
        · exact Or.inl rfl
        · simp only [Walk.support_nil, List.mem_singleton] at hwQ; exact Or.inr hwQ
      have hle : (L j₀).ncard ≤ 2 :=
        (Set.ncard_le_ncard hsub_pair (Set.toFinite _)).trans
          ((Set.ncard_insert_le (s 0) {t 1}).trans (by simp))
      omega
    | @cons _ u _ hvu B =>
      have hB_path : B.IsPath := hQ₁_path.of_cons
      have hv_not_B : v ∉ B.support := ((Walk.cons_isPath_iff hvu B).mp hQ₁_path).2
      have hs0_not_B : s 0 ∉ B.support := fun h ↦ hs0_not_Q₁ (by simp [Walk.support_cons, h])
      have hu_V₁ : u ∈ V₁ := hbip.mem_of_mem_adj' hv_V₂ hvu
      have hB_sub : ∀ w ∈ B.support, w ∈ L j₀ := fun w hw ↦
        hPbar_sub w ((hPbar_supp w).mpr (Or.inr (by simp [Walk.support_cons, hw])))
      have hv_j₀ : v ∈ L j₀ := hPbar_sub v ((hPbar_supp v).mpr (Or.inr (Walk.start_mem_support _)))
      have hu_j₀ : u ∈ L j₀ := hB_sub u (Walk.start_mem_support B)
      let A : G.Walk (s 0) v := edgeWalk hadj_s0_v
      have hA_sub : ∀ w ∈ A.support, w ∈ L j₀ := fun w hw ↦ by
        simp only [A, support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw.elim (fun h ↦ h ▸ hs0_j₀) (fun h ↦ h ▸ hv_j₀)
      have hAB_disj : A.support.Disjoint B.support := List.disjoint_left.mpr fun w hwA hwB ↦ by
        simp only [A, support_edgeWalk, List.mem_cons, List.not_mem_nil, or_false] at hwA
        exact hwA.elim (fun h ↦ hs0_not_B (h ▸ hwB)) (fun h ↦ hv_not_B (h ▸ hwB))
      have hadj_v : G.Adj v (hw.layerNeighbor v j₁) := adj_layerNeighbor_of_mem hw hj₁₀.symm hv_j₀
      have hadj_u : G.Adj u (hw.layerNeighbor u j₂) := adj_layerNeighbor_of_mem hw hj₂₀.symm hu_j₀
      obtain ⟨H₁, hH₁_path, hH₁_sub, hH₁_cov⟩ :=
        layer_ham_path_of_opp_color (hcov j₁) (hw.layerNeighbor_mem v j₁) ht0_j₁
          (Or.inl ⟨hbip.mem_of_mem_adj' hv_V₂ hadj_v, ht_V₂ 0⟩)
      obtain ⟨H₂, hH₂_path, hH₂_sub, hH₂_cov⟩ :=
        layer_ham_path_of_opp_color (hcov j₂) hs1_j₂ (hw.layerNeighbor_mem u j₂)
          (Or.inl ⟨hs_V₁ 1, hbip.mem_of_mem_adj hu_V₁ hadj_u⟩)
      let P₀ : G.Walk (s 0) (t 0) := glue2 A H₁ hadj_v
      let P₁ : G.Walk (s 1) (t 1) := glue2 H₂ B hadj_u.symm
      refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₀ j₁ j₂
        hs_inj ht_inj hst P₀ P₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact isPath_glue2 (isPath_edgeWalk hadj_s0_v) hH₁_path hadj_v
          (hw.disjoint_support_of_layers hj₁₀.symm hA_sub hH₁_sub)
      · exact isPath_glue2 hH₂_path hB_path hadj_u.symm
          (hw.disjoint_support_of_layers hj₂₀ hH₂_sub hB_sub)
      · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
        rcases (mem_support_glue2 A H₁ hadj_v w).mp hw₀ with hA | hH₁' <;>
          rcases (mem_support_glue2 H₂ B hadj_u.symm w).mp hw₁ with hH₂' | hB
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₂₀.symm) (hA_sub w hA) (hH₂_sub w hH₂')
        · exact List.disjoint_left.mp hAB_disj hA hB
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hH₁_sub w hH₁') (hH₂_sub w hH₂')
        · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₀) (hH₁_sub w hH₁') (hB_sub w hB)
      · intro w hw₀
        rcases (mem_support_glue2 A H₁ hadj_v w).mp hw₀ with hA | hH₁'
        exacts [Or.inl (hA_sub w hA), Or.inr (Or.inl (hH₁_sub w hH₁'))]
      · intro w hw₁
        rcases (mem_support_glue2 H₂ B hadj_u.symm w).mp hw₁ with hH₂' | hB
        exacts [Or.inr (Or.inr (hH₂_sub w hH₂')), Or.inl (hB_sub w hB)]
      · intro w hwj
        rcases (hPbar_supp w).mp (hPbar_cov w hwj) with rfl | hwQ
        · exact Or.inl (by simp [P₀, A])
        · simp only [Walk.support_cons, List.mem_cons] at hwQ
          rcases hwQ with rfl | hwB
          · exact Or.inl (by simp [P₀, A])
          · exact Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inr hwB))
      · exact fun w hwj ↦ Or.inl ((mem_support_glue2 _ _ _ w).mpr (Or.inr (hH₁_cov w hwj)))
      · exact fun w hwj ↦ Or.inr ((mem_support_glue2 _ _ _ w).mpr (Or.inl (hH₂_cov w hwj)))

/-- Normalized rank-`3` `2`-PDPC with `s 0, t 1 ∈ L j₁` and `s 1, t 0 ∈ L j₂` (`j₁ ≠ j₂`). -/
private theorem rank3_case6_norm (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) (hℓ : 3 ≤ ℓ)
    (hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1)
    (hlace : ∀ j : Fin ℓ, (G.induce (L j)).IsHamiltonianLaceable)
    (heq_ex : ∀ j : Fin ℓ, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B)
    {s t : Fin 2 → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    {j₁ j₂ : Fin ℓ} (hj₁₂ : j₁ ≠ j₂)
    (hs0_j₁ : s 0 ∈ L j₁) (ht1_j₁ : t 1 ∈ L j₁) (hs1_j₂ : s 1 ∈ L j₂) (ht0_j₂ : t 0 ∈ L j₂) :
    G.HasPairedPathCover s t := by
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  obtain ⟨j₃, hj₃₁, hj₃₂⟩ := exists_third_layer hℓ j₁ j₂
  let u₁ : V := hw.layerNeighbor (t 0) j₁
  have hadj_t0_u1 : G.Adj (t 0) u₁ := adj_layerNeighbor_of_mem hw hj₁₂.symm ht0_j₂
  have hu₁_V₁ : u₁ ∈ V₁ := hbip.mem_of_mem_adj' (ht_V₂ 0) hadj_t0_u1
  have hu₁_ne_t1 : u₁ ≠ t 1 := fun hEq ↦ Set.disjoint_left.mp hbip.disjoint hu₁_V₁ (hEq ▸ ht_V₂ 1)
  obtain ⟨Pbar, hPbar_path, hPbar_sub, hPbar_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₁) hs0_j₁ ht1_j₁ (Or.inl ⟨hs_V₁ 0, ht_V₂ 1⟩)
  obtain ⟨Phat, hPhat_path, hPhat_sub, hPhat_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₂) hs1_j₂ ht0_j₂ (Or.inl ⟨hs_V₁ 1, ht_V₂ 0⟩)
  obtain ⟨v₂, hu₁v₂, A₁, A₂, -, hA₁, hA₂, hA_disj, hA_supp⟩ :=
    hPbar_path.split_after_mem (hPbar_cov u₁ (hw.layerNeighbor_mem _ _)) hu₁_ne_t1
  have hA₁_sub : ∀ w ∈ A₁.support, w ∈ L j₁ := fun w hw ↦ hPbar_sub w ((hA_supp w).mpr (Or.inl hw))
  have hA₂_sub : ∀ w ∈ A₂.support, w ∈ L j₁ := fun w hw ↦ hPbar_sub w ((hA_supp w).mpr (Or.inr hw))
  have hv₂_j₁ : v₂ ∈ L j₁ := hA₂_sub v₂ (Walk.start_mem_support A₂)
  have hv₂_V₂ : v₂ ∈ V₂ := hbip.mem_of_mem_adj hu₁_V₁ hu₁v₂
  obtain ⟨u₂, _, B₁, hu₂_V₁, hB₁, ht0_not_B₁, hB_supp⟩ :=
    split_last_edge_of_opp_color hbip (hs_V₁ 1) (ht_V₂ 0) hPhat_path
  have hB₁_sub : ∀ w ∈ B₁.support, w ∈ L j₂ := fun w hw ↦ hPhat_sub w ((hB_supp w).mpr (Or.inl hw))
  have hu₂_j₂ : u₂ ∈ L j₂ := hB₁_sub u₂ (Walk.end_mem_support B₁)
  have hadj_u₂ : G.Adj u₂ (hw.layerNeighbor u₂ j₃) := adj_layerNeighbor_of_mem hw hj₃₂.symm hu₂_j₂
  have hadj_v₂ : G.Adj v₂ (hw.layerNeighbor v₂ j₃) := adj_layerNeighbor_of_mem hw hj₃₁.symm hv₂_j₁
  obtain ⟨H₃, hH₃_path, hH₃_sub, hH₃_cov⟩ :=
    layer_ham_path_of_opp_color (hcov j₃) (hw.layerNeighbor_mem u₂ j₃)
      (hw.layerNeighbor_mem v₂ j₃)
      (Or.inr ⟨hbip.mem_of_mem_adj hu₂_V₁ hadj_u₂, hbip.mem_of_mem_adj' hv₂_V₂ hadj_v₂⟩)
  let P₀ : G.Walk (s 0) (t 0) := glue2 A₁ (Walk.nil : G.Walk (t 0) (t 0)) hadj_t0_u1.symm
  let P₁ : G.Walk (s 1) (t 1) := glue3 B₁ H₃ A₂ hadj_u₂ hadj_v₂.symm
  refine hasPairedPathCover_fin2_three_layers hw hbip.isBipartite hlace heq_ex j₁ j₂ j₃
    hs_inj ht_inj hst P₀ P₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine isPath_glue2 hA₁ Walk.IsPath.nil hadj_t0_u1.symm
      (List.disjoint_left.mpr fun w hwA hwN ↦ ?_)
    rw [Walk.support_nil, List.mem_singleton] at hwN
    exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hA₁_sub w hwA) (hwN ▸ ht0_j₂)
  · exact isPath_glue3 hB₁ hH₃_path hA₂ hadj_u₂ hadj_v₂.symm
      (hw.disjoint_support_of_layers hj₃₂.symm hB₁_sub hH₃_sub)
      (hw.disjoint_support_of_layers hj₁₂.symm hB₁_sub hA₂_sub)
      (hw.disjoint_support_of_layers hj₃₁ hH₃_sub hA₂_sub)
  · refine List.disjoint_left.mpr fun w hw₀ hw₁ ↦ ?_
    simp only [P₀, mem_support_glue2, Walk.support_nil, List.mem_singleton] at hw₀
    rcases (mem_support_glue3 B₁ H₃ A₂ hadj_u₂ hadj_v₂.symm w).mp hw₁ with hB₁' | hH₃' | hA₂' <;>
      rcases hw₀ with hA₁' | rfl
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂) (hA₁_sub w hA₁') (hB₁_sub w hB₁')
    · exact ht0_not_B₁ hB₁'
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₁.symm) (hA₁_sub w hA₁') (hH₃_sub w hH₃')
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₃₂.symm) ht0_j₂ (hH₃_sub _ hH₃')
    · exact List.disjoint_left.mp hA_disj hA₁' hA₂'
    · exact Set.disjoint_left.mp (hw.pairwise_disjoint hj₁₂.symm) ht0_j₂ (hA₂_sub _ hA₂')
  · intro w hw₀
    simp only [P₀, mem_support_glue2, Walk.support_nil, List.mem_singleton] at hw₀
    rcases hw₀ with hA₁' | rfl
    exacts [Or.inl (hA₁_sub w hA₁'), Or.inr (Or.inl ht0_j₂)]
  · intro w hw₁
    rcases (mem_support_glue3 B₁ H₃ A₂ hadj_u₂ hadj_v₂.symm w).mp hw₁ with hB₁' | hH₃' | hA₂'
    exacts [Or.inr (Or.inl (hB₁_sub w hB₁')), Or.inr (Or.inr (hH₃_sub w hH₃')),
      Or.inl (hA₂_sub w hA₂')]
  · intro w hwj
    rcases (hA_supp w).mp (hPbar_cov w hwj) with h1 | h2
    · exact Or.inl ((mem_support_glue2 _ _ _ w).mpr (Or.inl h1))
    · exact Or.inr ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inr h2)))
  · intro w hwj
    rcases (hB_supp w).mp (hPhat_cov w hwj) with h1 | rfl
    · exact Or.inr ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inl h1))
    · exact Or.inl (by simp [P₀])
  · exact fun w hwj ↦ Or.inr ((mem_support_glue3 _ _ _ _ _ w).mpr (Or.inr (Or.inl (hH₃_cov w hwj))))

end RankThreeCases

section RankThree

/-- Side-prescribed `2`-to-`2` paired disjoint path coverability at rank `3`: every bipartite
rank-`3` even-or-unit transposition-like graph with full bipartition `(V₁, V₂)` admits a `2`-PDPC
for every choice of `2`-subsets `S ⊆ V₁` and `T ⊆ V₂`. -/
theorem evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable {V : Type*}
    {G : SimpleGraph V} {V₁ V₂ : Set V}
    (hG : IsEvenOrUnitTranspositionLike G 3) (hbip : G.IsFullBipartition V₁ V₂) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ 2 := by
  rw [isBipartitePairedPathCoverableWith_def]
  refine ⟨hbip, fun s t hs_inj ht_inj hs_V₁ ht_V₂ ↦ ?_⟩
  have : Finite V := hG.finite
  obtain ⟨ℓ, L, hℓ, hw, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp hG
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  have hlayers_cov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 1 := fun j ↦
    evenOrUnitTranspositionLike_rank_two_isBipartitePairedPathCoverable
      (hlayers j) (hbip.induce (L j)).isBipartite
  have hcard : ∀ j : Fin ℓ, 2 ≤ (L j).ncard := fun j ↦ by
    have : Nonempty ↥(L j) := ⟨⟨hw.layerNeighbor (s 0) j, hw.layerNeighbor_mem (s 0) j⟩⟩
    have hfac := (hlayers j).isTranspositionLike.factorial_le_natCard
    rw [Nat.card_coe_set_eq] at hfac
    simpa [Nat.factorial] using hfac
  obtain ⟨_, hcov_all, hlace, heq_ex, hsplit⟩ :=
    layer_bipartite_data hbip (by decide : 2 ≤ 2) hlayers_cov (by simpa using hcard)
  have hcov : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) 1 := fun j ↦ hcov_all j 1 le_rfl le_rfl
  have hpos_V₂ : ∀ j : Fin ℓ, 0 < (L j ∩ V₂).ncard := fun j ↦ by
    have ⟨h1, h2⟩ := hsplit j; have := hcard j; omega
  have hpos_V₁ : ∀ j : Fin ℓ, 0 < (L j ∩ V₁).ncard := fun j ↦ by
    have ⟨h1, _⟩ := hsplit j; have := hpos_V₂ j; omega
  rcases layerWeight_six_cases hw (by decide : 1 ≤ 2) s t with
    h1 | ⟨j₀, hs₀, ht₀⟩ | ⟨j₁, j₂, hj₁₂, hs₁, ht₂⟩ |
    ⟨j₀, hsub, hother⟩ | ⟨j₀, hw₀, hs_not, ht_not, hother⟩ |
    ⟨j₁, j₂, hj₁₂, hw₁, hw₂, hs_not₁, ht_not₁⟩
  · exact induction_case1 hw hbip (by decide : 2 ≤ 2) hlayers_cov (by simpa using hcard)
      (fun j ↦ by have := hpos_V₂ j; omega) hs_inj ht_inj hs_V₁ ht_V₂ h1
  · exact rank3_case2 hw hbip (by omega) hcov hlace heq_ex hs_inj ht_inj hst hs_V₁ ht_V₂ hs₀ ht₀
  · exact rank3_case3 hw hbip hℓ hcov hlace heq_ex hpos_V₂ hs_inj ht_inj hst hs_V₁ ht_V₂
      hj₁₂ hs₁ ht₂
  · rcases hsub with ⟨hs₀, ⟨i_out, hi_out⟩⟩ | ⟨ht₀, ⟨i_out, hi_out⟩⟩
    · let e : Equiv.Perm (Fin 2) := Equiv.swap i_out 1
      refine hasPairedPathCover_of_perm e (rank3_case4_norm hw hbip hℓ hcov hlace heq_ex hpos_V₂
        (hs_inj.comp e.injective) (ht_inj.comp e.injective) (fun i ↦ hs_V₁ (e i))
        (fun i ↦ ht_V₂ (e i)) (fun i ↦ hs₀ (e i)) (by simpa [e] using hi_out)
        fun j hj ↦ by rw [layerWeight_comp_equiv L s t e j]; exact hother j hj)
    · let e : Equiv.Perm (Fin 2) := Equiv.swap i_out 1
      refine (hasPairedPathCover_of_perm e (rank3_case4_norm hw hbip.symm hℓ
        (fun j ↦ (hcov j).symm) hlace heq_ex hpos_V₁
        (ht_inj.comp e.injective) (hs_inj.comp e.injective) (fun i ↦ ht_V₂ (e i))
        (fun i ↦ hs_V₁ (e i)) (fun i ↦ ht₀ (e i)) (by simpa [e] using hi_out)
        fun j hj ↦ by
          rw [layerWeight_comp_equiv L t s e j, layerWeight_comm]
          exact hother j hj)).symm
  · obtain ⟨e, hs0_j₀, ht1_j₀, hs1_not, ht0_not⟩ := exists_perm_split_layer hw₀ hs_not ht_not
    let j₁ : Fin ℓ := hw.layerIndex ((t ∘ e) 0)
    let j₂ : Fin ℓ := hw.layerIndex ((s ∘ e) 1)
    have hj₁₀ : j₁ ≠ j₀ := fun hEq ↦ ht0_not (hEq ▸ hw.mem_layerIndex ((t ∘ e) 0))
    have hj₂₀ : j₂ ≠ j₀ := fun hEq ↦ hs1_not (hEq ▸ hw.mem_layerIndex ((s ∘ e) 1))
    have hj₁₂ : j₁ ≠ j₂ := fun hEq ↦ by
      have hw1 : layerWeight L (s ∘ e) (t ∘ e) j₁ = 2 := layerWeight_eq_two_of_two_mem
        (Or.inr (hw.mem_layerIndex ((t ∘ e) 0))) (Or.inl (hEq ▸ hw.mem_layerIndex ((s ∘ e) 1)))
      rw [layerWeight_comp_equiv L s t e j₁] at hw1
      have := hother j₁ hj₁₀; omega
    exact hasPairedPathCover_of_perm e (rank3_case5_norm hw hbip hcov hlace heq_ex hcard hsplit
      (hs_inj.comp e.injective) (ht_inj.comp e.injective) (fun i ↦ hs_V₁ (e i))
      (fun i ↦ ht_V₂ (e i)) hj₁₀ hj₂₀ hj₁₂ hs0_j₀ ht1_j₀ (hw.mem_layerIndex _)
      (hw.mem_layerIndex _))
  · obtain ⟨e, hs0_j₁, ht1_j₁, -, -⟩ := exists_perm_split_layer hw₁ hs_not₁ ht_not₁
    have hw'₂ : layerWeight L (s ∘ e) (t ∘ e) j₂ = 2 := by
      rw [layerWeight_comp_equiv L s t e j₂]; exact hw₂
    have ht0_j₂ : (t ∘ e) 0 ∈ L j₂ := (mem_layer_or_of_layerWeight_eq_two hw'₂ 0).resolve_left
      fun h ↦ hj₁₂ (hw.mem_inj hs0_j₁ h)
    have hs1_j₂ : (s ∘ e) 1 ∈ L j₂ := (mem_layer_or_of_layerWeight_eq_two hw'₂ 1).resolve_right
      fun h ↦ hj₁₂ (hw.mem_inj ht1_j₁ h)
    exact hasPairedPathCover_of_perm e (rank3_case6_norm hw hbip hℓ hcov hlace heq_ex
      (hs_inj.comp e.injective) (ht_inj.comp e.injective) (fun i ↦ hs_V₁ (e i))
      (fun i ↦ ht_V₂ (e i)) hj₁₂ hs0_j₁ ht1_j₁ hs1_j₂ ht0_j₂)

end RankThree

end Papers.arxiv_2402_11381
