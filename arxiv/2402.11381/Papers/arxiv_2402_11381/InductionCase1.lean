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
public import Papers.arxiv_2402_11381.LayerExtension
public import Papers.arxiv_2402_11381.PathSplicing

/-!
# Shared Combinatorial Infrastructure and Case 1 of Proposition 1.6

This module provides reusable multi-layer weld helpers (layer-coverability alignment, avoiding
selection, finset-indexed layer PDPC extraction, and finite-type witness extraction) together with
Case 1 (`w_j ≤ n - 1` for all `j`) of Proposition 1.6, which is also
invoked directly in Theorem 1.5(c) Case 1.

## Main declarations

* `Papers.arxiv_2402_11381.IsWeld.finite_of_layers_pdpc`: deduces `Finite V` from layer
  coverability.
* `Papers.arxiv_2402_11381.layer_bipartite_data`: aligns layer bipartitions and extracts
  `k`-PDPC coverability for all `1 ≤ k ≤ n - 1` and Hamiltonian laceability.
* `Papers.arxiv_2402_11381.exists_injective_mem_avoiding`: selects `k` distinct vertices in a
  target set avoiding a finite forbidden set.
* `Papers.arxiv_2402_11381.hasPairedPathCover_of_perm`: transports `HasPairedPathCover` across
  endpoint index permutations.
* `Papers.arxiv_2402_11381.layer_pdpc_on_finset`: extracts finset-indexed disjoint paths on a
  single weld layer.
* `Papers.arxiv_2402_11381.exists_not_mem_finset_of_card_lt`: finds an element outside a small
  finset.
* `Papers.arxiv_2402_11381.induction_case1`: Proposition 1.6, Case 1 (`w_j ≤ n - 1` for all `j`).

## Source correspondence

* `main.tex` (`\label{prop:inductionDPC}`, Case 1; reused in
  `\label{thm:transpositionDPC}` part `(c)` Case 1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section HelperLemmas

variable {V ι : Type*} {G : SimpleGraph V} {L : ι → Set V}

/-- If a weld over a finite index type has layers that are `m`-PDPC coverable, then the
ambient vertex type `V` is finite. -/
theorem IsWeld.finite_of_layers_pdpc [Finite ι] (hw : IsWeld G L) {m : ℕ}
    (hlayers : ∀ j : ι, (G.induce (L j)).IsBipartitePairedPathCoverable m) : Finite V :=
  hw.finite_of_layers fun j ↦ by
    obtain ⟨_, _, hEq, _⟩ := (isBipartitePairedPathCoverable_def m).mp (hlayers j)
    exact hEq.finite

/-- Every layer `L j` with `(n - 1)`-PDPC coverability and `2 * (n - 1) ≤ |L j|` is equitable and
`k`-PDPC coverable for every `1 ≤ k ≤ n - 1` with respect to the restricted ambient bipartition
`(V₁, V₂)`. -/
theorem layer_bipartite_data {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 2 ≤ n)
    (hlayers : ∀ j : ι, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : ι, 2 * (n - 1) ≤ (L j).ncard) :
    (∀ j : ι, (G.induce (L j)).IsEquitableBipartition (Subtype.val ⁻¹' V₁)
      (Subtype.val ⁻¹' V₂)) ∧
    (∀ j : ι, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k) ∧
    (∀ j : ι, (G.induce (L j)).IsHamiltonianLaceable) ∧
    (∀ j : ι, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B) ∧
    (∀ j : ι, (L j ∩ V₁).ncard = (L j ∩ V₂).ncard ∧ 2 * (L j ∩ V₁).ncard = (L j).ncard) := by
  have heq_ex : ∀ j : ι, ∃ A B, (G.induce (L j)).IsEquitableBipartition A B := fun j ↦ by
    obtain ⟨A, B, hEq, _⟩ := (isBipartitePairedPathCoverable_def (n - 1)).mp (hlayers j)
    exact ⟨A, B, hEq⟩
  have hcov_all : ∀ j : ι, ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      (G.induce (L j)).IsBipartitePairedPathCoverableWith
        (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) k := fun j k hk hkn ↦ by
    obtain ⟨A, B, hEq, hCov⟩ := (isBipartitePairedPathCoverable_def (n - 1)).mp (hlayers j)
    have hA : n - 1 ≤ A.ncard := by
      have htwo := hEq.natCard_eq_two_mul
      rw [Nat.card_coe_set_eq] at htwo
      have hc := hcard j
      omega
    have hCov_res := isBipartitePairedPathCoverableWith_layer hbip hEq hCov (by omega) hA
    have hpre := hCov.preconnected_of_le (by omega) hEq hA
    have hEq_res := isEquitableBipartition_induce_of_preconnected hbip hpre ⟨A, B, hEq⟩
    have hA_res : n - 1 ≤ (Subtype.val ⁻¹' V₁ : Set ↥(L j)).ncard := by
      have htwo := hEq_res.natCard_eq_two_mul
      rw [Nat.card_coe_set_eq] at htwo
      have hc := hcard j
      omega
    exact hCov_res.mono_of_le hk hkn hA_res hEq_res
  have heq_res : ∀ j : ι, (G.induce (L j)).IsEquitableBipartition
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) := fun j ↦ by
    obtain ⟨A, B, hEq, hCov⟩ := (isBipartitePairedPathCoverable_def (n - 1)).mp (hlayers j)
    have hA : n - 1 ≤ A.ncard := by
      have htwo := hEq.natCard_eq_two_mul
      rw [Nat.card_coe_set_eq] at htwo
      have hc := hcard j
      omega
    exact isEquitableBipartition_induce_of_preconnected hbip
      (hCov.preconnected_of_le (by omega) hEq hA) ⟨A, B, hEq⟩
  have hlace : ∀ j : ι, (G.induce (L j)).IsHamiltonianLaceable := fun j ↦ by
    rw [isHamiltonianLaceable_def, isBalancedPairedPathCoverable_def]
    exact ⟨Subtype.val ⁻¹' V₁, Subtype.val ⁻¹' V₂,
      (isBipartitePairedPathCoverableWith_one_iff_isBalancedPairedPathCoverableWith
        (heq_res j)).mp (hcov_all j 1 le_rfl (by omega))⟩
  exact ⟨heq_res, hcov_all, hlace, heq_ex,
    fun j ↦ ncard_layer_inter_bipartition_eq_of_equitable (heq_res j)⟩

/-- Choosing `k` distinct vertices inside a set `A` avoiding a finite set `F` whenever
`F.card + k ≤ A.ncard`. -/
theorem exists_injective_mem_avoiding [Finite V] {A : Set V} {F : Finset V} {k : ℕ}
    (hcard : F.card + k ≤ A.ncard) :
    ∃ f : Fin k → V, f.Injective ∧ (∀ r, f r ∈ A) ∧ ∀ r, f r ∉ F := by
  classical
  induction k generalizing F with
  | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ k ih =>
    have hF_lt : (F : Set V).ncard < A.ncard := by
      rw [Set.ncard_coe_finset]; omega
    obtain ⟨x, hxA, hxF⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hF_lt
    have hxF' : x ∉ F := by simpa using hxF
    have hcard' : (insert x F).card + k ≤ A.ncard := by
      rw [Finset.card_insert_of_notMem hxF']; omega
    obtain ⟨f₀, hf₀_inj, hf₀_A, hf₀_F⟩ := ih hcard'
    refine ⟨Fin.cons x f₀, ?_, ?_, ?_⟩
    · intro a b hEq
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hEq
          exact absurd (hEq ▸ Finset.mem_insert_self x F) (hf₀_F b')
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_insert_self x F) (hf₀_F a')
        | succ b' =>
          simp only [Fin.cons_succ] at hEq
          exact congrArg Fin.succ (hf₀_inj hEq)
    · intro r
      cases r using Fin.cases with
      | zero => exact hxA
      | succ r' => exact hf₀_A r'
    · intro r
      cases r using Fin.cases with
      | zero => exact hxF'
      | succ r' => exact fun hr' ↦ hf₀_F r' (Finset.mem_insert_of_mem hr')

/-- Transporting a `HasPairedPathCover` across a permutation `e : Equiv.Perm (Fin n)` of the
endpoint indices. -/
theorem hasPairedPathCover_of_perm {n : ℕ} {s t : Fin n → V} (e : Equiv.Perm (Fin n))
    (h : G.HasPairedPathCover (s ∘ e) (t ∘ e)) : G.HasPairedPathCover s t := by
  have heq := h.comp_equiv e.symm
  convert heq using 1 <;> ext i <;> simp

/-- Building a single-layer family of paths indexed by a `Finset (Fin n)` from `layer_pdpc_walks`
when `1 ≤ I.card ≤ n - 1`. -/
theorem layer_pdpc_on_finset {V₁ V₂ : Set V} {j : ι} {n : ℕ}
    (I : Finset (Fin n))
    (hcov : (G.induce (L j)).IsBipartitePairedPathCoverableWith
      (Subtype.val ⁻¹' V₁) (Subtype.val ⁻¹' V₂) I.card)
    {a b : Fin n → V}
    (ha_inj : Set.InjOn a I) (hb_inj : Set.InjOn b I)
    (ha_mem : ∀ r ∈ I, a r ∈ L j) (hb_mem : ∀ r ∈ I, b r ∈ L j)
    (ha_V₁ : ∀ r ∈ I, a r ∈ V₁) (hb_V₂ : ∀ r ∈ I, b r ∈ V₂) :
    ∃ P : ∀ r : Fin n, r ∈ I → G.Walk (a r) (b r),
      (∀ r (hr : r ∈ I), (P r hr).IsPath) ∧
      (∀ r₁ (hr₁ : r₁ ∈ I) r₂ (hr₂ : r₂ ∈ I), r₁ ≠ r₂ →
        (P r₁ hr₁).support.Disjoint (P r₂ hr₂).support) ∧
      (∀ r (hr : r ∈ I), ∀ v ∈ (P r hr).support, v ∈ L j) ∧
      (∀ v ∈ L j, ∃ r, ∃ hr : r ∈ I, v ∈ (P r hr).support) := by
  classical
  let e : Fin I.card ≃ {r : Fin n // r ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let s' : Fin I.card → V := fun k ↦ a (e k).1
  let t' : Fin I.card → V := fun k ↦ b (e k).1
  have hs'_inj : s'.Injective := fun k₁ k₂ hEq ↦
    e.injective (Subtype.ext (ha_inj (e k₁).2 (e k₂).2 hEq))
  have ht'_inj : t'.Injective := fun k₁ k₂ hEq ↦
    e.injective (Subtype.ext (hb_inj (e k₁).2 (e k₂).2 hEq))
  obtain ⟨Q, hQ_path, hQ_disj, hQ_sub, hQ_cov⟩ := layer_pdpc_walks hcov hs'_inj ht'_inj
    (fun k ↦ ha_mem (e k).1 (e k).2) (fun k ↦ hb_mem (e k).1 (e k).2)
    (fun k ↦ ha_V₁ (e k).1 (e k).2) (fun k ↦ hb_V₂ (e k).1 (e k).2)
  let P : ∀ r : Fin n, r ∈ I → G.Walk (a r) (b r) := fun r hr ↦
    (Q (e.symm ⟨r, hr⟩)).copy (by simp [s']) (by simp [t'])
  refine ⟨P, fun r hr ↦ by simp [P, hQ_path], fun r₁ hr₁ r₂ hr₂ hne ↦ ?_,
    fun r hr v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hne' : e.symm ⟨r₁, hr₁⟩ ≠ e.symm ⟨r₂, hr₂⟩ := fun hEq ↦
      hne (congrArg Subtype.val (e.symm.injective hEq))
    simpa [P] using hQ_disj hne'
  · simp only [P, Walk.support_copy] at hv
    exact hQ_sub _ v hv
  · obtain ⟨k, hk⟩ := hQ_cov v hv
    refine ⟨(e k).1, (e k).2, ?_⟩
    simp only [P, Walk.support_copy]
    rwa [Subtype.coe_eta, Equiv.symm_apply_apply]

/-- For any finite type `ι` and a finset `B : Finset ι` of size `< Fintype.card ι`, there exists
an element outside `B`. -/
theorem exists_not_mem_finset_of_card_lt [Fintype ι] {B : Finset ι}
    (h : B.card < Fintype.card ι) : ∃ j : ι, j ∉ B := by
  by_contra hall
  push Not at hall
  have hsub : Finset.univ ⊆ B := fun j _ ↦ hall j
  exact absurd (Finset.card_le_card hsub) (by simpa using Nat.not_le_of_gt h)

/-- Helper lemma: transport a `support` membership across an equality of layer indices `j₁ = j₂`
in a dependent family of walks `Q`. -/
theorem mem_support_of_layer_eq {α : Type*} {P_j : ι → Prop} {A : ι → Finset α}
    {a b : ι → α → V}
    (Q : ∀ j : ι, P_j j → ∀ i : α, i ∈ A j → G.Walk (a j i) (b j i))
    {j₁ j₂ : ι} (hj : j₁ = j₂) (h1 : P_j j₁) (h2 : P_j j₂) {i : α}
    (hi1 : i ∈ A j₁) (hi2 : i ∈ A j₂) {w : V}
    (hw : w ∈ (Q j₁ h1 i hi1).support) : w ∈ (Q j₂ h2 i hi2).support := by
  subst hj; exact hw

end HelperLemmas

section Case1

variable {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} {L : Fin ℓ → Set V}

/-- Low-layer-weight paired path cover on a bipartite weld: if every layer has weight at most
`n - 1` (`w_j ≤ n - 1`) and at least `2 * (n - 1) - 1` white vertices, then `G` admits an
`n`-PDPC between `s` and `t`. -/
theorem induction_case1 (hw : IsWeld G L) {V₁ V₂ : Set V}
    (hbip : G.IsFullBipartition V₁ V₂) {n : ℕ} (hn : 2 ≤ n)
    (hlayers : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable (n - 1))
    (hcard : ∀ j : Fin ℓ, 2 * (n - 1) ≤ (L j).ncard)
    (hmatch_card : ∀ j : Fin ℓ, 2 * (n - 1) - 1 ≤ (L j ∩ V₂).ncard)
    {s t : Fin n → V} (hs_inj : s.Injective) (ht_inj : t.Injective)
    (hs_V₁ : ∀ i, s i ∈ V₁) (ht_V₂ : ∀ i, t i ∈ V₂)
    (hw_le : ∀ j : Fin ℓ, layerWeight L s t j ≤ n - 1) :
    G.HasPairedPathCover s t := by
  classical
  have hfin : Finite V := hw.finite_of_layers_pdpc hlayers
  obtain ⟨_, hcov, hlace, heq_ex, _⟩ := layer_bipartite_data hbip hn hlayers hcard
  have hst : ∀ i r, s i ≠ t r := fun i r hEq ↦
    Set.disjoint_left.mp hbip.disjoint (hs_V₁ i) (hEq ▸ ht_V₂ r)
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ hw.layerIndex (s i) ≠ hw.layerIndex (t i)
  have hbound : ∀ i ∈ I, layerWeight L s t (hw.layerIndex (s i)) +
      layerWeight L s t (hw.layerIndex (t i)) ≤ (L (hw.layerIndex (s i)) ∩ V₂).ncard + 1 := by
    intro i _
    have h1 := hw_le (hw.layerIndex (s i))
    have h2 := hw_le (hw.layerIndex (t i))
    have h3 := hmatch_card (hw.layerIndex (s i))
    omega
  obtain ⟨v, u, hv_mem, hu_eq, hv_t, hu_s, hv_inj, hu_inj⟩ :=
    exists_cross_layer_matching hw I (fun i hi ↦ (Finset.mem_filter.mp hi).2) hbound
  have hu_V₁ : ∀ i ∈ I, u i ∈ V₁ := fun i hi ↦ by
    have hdiff : hw.layerIndex (t i) ≠ hw.layerIndex (v i) := by
      rw [hw.layerIndex_eq_iff.mpr (hv_mem i hi).1]
      exact (Finset.mem_filter.mp hi).2.symm
    rw [hu_eq i hi]
    exact hbip.mem_of_mem_adj' (hv_mem i hi).2 (hw.adj_layerNeighbor hdiff)
  have hu_mem : ∀ i ∈ I, u i ∈ L (hw.layerIndex (t i)) := fun i hi ↦ by
    rw [hu_eq i hi]; exact hw.layerNeighbor_mem _ _
  let Aj : Fin ℓ → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun i : Fin n ↦ s i ∈ L j ∨ t i ∈ L j
  let J : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ 0 < (Aj j).card
  let aL : Fin ℓ → Fin n → V := fun j i ↦ if s i ∈ L j then s i else u i
  let bL : Fin ℓ → Fin n → V := fun j i ↦ if t i ∈ L j then t i else v i
  have hlayer_walks : ∀ j : Fin ℓ, j ∈ J →
      ∃ Q : ∀ i : Fin n, i ∈ Aj j → G.Walk (aL j i) (bL j i),
        (∀ i (hi : i ∈ Aj j), (Q i hi).IsPath) ∧
        (∀ i₁ (hi₁ : i₁ ∈ Aj j) i₂ (hi₂ : i₂ ∈ Aj j), i₁ ≠ i₂ →
          (Q i₁ hi₁).support.Disjoint (Q i₂ hi₂).support) ∧
        (∀ i (hi : i ∈ Aj j), ∀ w ∈ (Q i hi).support, w ∈ L j) ∧
        (∀ w ∈ L j, ∃ i, ∃ hi : i ∈ Aj j, w ∈ (Q i hi).support) := by
    intro j hjJ
    have hpos : 1 ≤ (Aj j).card := (Finset.mem_filter.mp hjJ).2
    have hle : (Aj j).card ≤ n - 1 := hw_le j
    refine layer_pdpc_on_finset (Aj j) (hcov j (Aj j).card hpos hle) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
      by_cases hs₁ : s i₁ ∈ L j <;> by_cases hs₂ : s i₂ ∈ L j
      · simp only [aL, hs₁, hs₂, ↓reduceIte] at hEq; exact hs_inj hEq
      · simp only [aL, hs₁, hs₂, ↓reduceIte] at hEq
        have hi₂I : i₂ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hs₂ (hw.layerIndex_eq_iff.mp
            (hidx.trans (hw.layerIndex_eq_iff.mpr (h2.resolve_left hs₂))))⟩
        exact absurd hEq.symm (hu_s i₂ hi₂I i₁)
      · simp only [aL, hs₁, hs₂, ↓reduceIte] at hEq
        have hi₁I : i₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hs₁ (hw.layerIndex_eq_iff.mp
            (hidx.trans (hw.layerIndex_eq_iff.mpr (h1.resolve_left hs₁))))⟩
        exact absurd hEq (hu_s i₁ hi₁I i₂)
      · simp only [aL, hs₁, hs₂, ↓reduceIte] at hEq
        have hi₁I : i₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hs₁ (hw.layerIndex_eq_iff.mp
            (hidx.trans (hw.layerIndex_eq_iff.mpr (h1.resolve_left hs₁))))⟩
        have hi₂I : i₂ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hs₂ (hw.layerIndex_eq_iff.mp
            (hidx.trans (hw.layerIndex_eq_iff.mpr (h2.resolve_left hs₂))))⟩
        exact hu_inj hi₁I hi₂I hEq
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
      by_cases ht₁ : t i₁ ∈ L j <;> by_cases ht₂ : t i₂ ∈ L j
      · simp only [bL, ht₁, ht₂, ↓reduceIte] at hEq; exact ht_inj hEq
      · simp only [bL, ht₁, ht₂, ↓reduceIte] at hEq
        have hi₂I : i₂ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          ht₂ (hw.layerIndex_eq_iff.mp
            (hidx.symm.trans (hw.layerIndex_eq_iff.mpr (h2.resolve_right ht₂))))⟩
        exact absurd hEq.symm (hv_t i₂ hi₂I i₁)
      · simp only [bL, ht₁, ht₂, ↓reduceIte] at hEq
        have hi₁I : i₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          ht₁ (hw.layerIndex_eq_iff.mp
            (hidx.symm.trans (hw.layerIndex_eq_iff.mpr (h1.resolve_right ht₁))))⟩
        exact absurd hEq (hv_t i₁ hi₁I i₂)
      · simp only [bL, ht₁, ht₂, ↓reduceIte] at hEq
        have hi₁I : i₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          ht₁ (hw.layerIndex_eq_iff.mp
            (hidx.symm.trans (hw.layerIndex_eq_iff.mpr (h1.resolve_right ht₁))))⟩
        have hi₂I : i₂ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          ht₂ (hw.layerIndex_eq_iff.mp
            (hidx.symm.trans (hw.layerIndex_eq_iff.mpr (h2.resolve_right ht₂))))⟩
        exact hv_inj hi₁I hi₂I hEq
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases hsi : s i ∈ L j
      · simp [aL, hsi]
      · simp only [aL, hsi, ↓reduceIte]
        have hti : t i ∈ L j := h.resolve_left hsi
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hsi (hw.layerIndex_eq_iff.mp (hidx.trans (hw.layerIndex_eq_iff.mpr hti)))⟩
        have htidx : hw.layerIndex (t i) = j := hw.layerIndex_eq_iff.mpr hti
        simpa [htidx] using hu_mem i hiI
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases hti : t i ∈ L j
      · simp [bL, hti]
      · simp only [bL, hti, ↓reduceIte]
        have hsi : s i ∈ L j := h.resolve_right hti
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hti (hw.layerIndex_eq_iff.mp (hidx.symm.trans (hw.layerIndex_eq_iff.mpr hsi)))⟩
        have hsidx : hw.layerIndex (s i) = j := hw.layerIndex_eq_iff.mpr hsi
        simpa [hsidx] using (hv_mem i hiI).1
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases hsi : s i ∈ L j
      · simp [aL, hsi, hs_V₁ i]
      · simp only [aL, hsi, ↓reduceIte]
        have hti : t i ∈ L j := h.resolve_left hsi
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hsi (hw.layerIndex_eq_iff.mp (hidx.trans (hw.layerIndex_eq_iff.mpr hti)))⟩
        exact hu_V₁ i hiI
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      by_cases hti : t i ∈ L j
      · simp [bL, hti, ht_V₂ i]
      · simp only [bL, hti, ↓reduceIte]
        have hsi : s i ∈ L j := h.resolve_right hti
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hidx ↦
          hti (hw.layerIndex_eq_iff.mp (hidx.symm.trans (hw.layerIndex_eq_iff.mpr hsi)))⟩
        exact (hv_mem i hiI).2
  choose Q hQ_path hQ_disj hQ_sub hQ_cov using hlayer_walks
  have hs_mem_Aj : ∀ i : Fin n, i ∈ Aj (hw.layerIndex (s i)) := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (hw.mem_layerIndex (s i))⟩
  have ht_mem_Aj : ∀ i : Fin n, i ∈ Aj (hw.layerIndex (t i)) := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (hw.mem_layerIndex (t i))⟩
  have hs_mem_J : ∀ i : Fin n, hw.layerIndex (s i) ∈ J := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨i, hs_mem_Aj i⟩⟩
  have ht_mem_J : ∀ i : Fin n, hw.layerIndex (t i) ∈ J := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨i, ht_mem_Aj i⟩⟩
  let P : ∀ i : Fin n, G.Walk (s i) (t i) := fun i ↦
    if hst_j : hw.layerIndex (s i) = hw.layerIndex (t i) then
      let j := hw.layerIndex (s i)
      (Q j (hs_mem_J i) i (hs_mem_Aj i)).copy
        (by simp [aL, j, hw.mem_layerIndex (s i)])
        (by
          have hti : t i ∈ L j := by dsimp only [j]; rw [hst_j]; exact hw.mem_layerIndex (t i)
          simp [bL, hti])
    else
      let js := hw.layerIndex (s i)
      let jt := hw.layerIndex (t i)
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hst_j⟩
      have hti_not : t i ∉ L js := fun hti ↦ hst_j (hw.layerIndex_eq_iff.mpr hti).symm
      have hsi_not : s i ∉ L jt := fun hsi ↦ hst_j (hw.layerIndex_eq_iff.mpr hsi)
      let p₁ : G.Walk (s i) (v i) := (Q js (hs_mem_J i) i (hs_mem_Aj i)).copy
        (by simp [aL, js, hw.mem_layerIndex (s i)])
        (by simp [bL, hti_not])
      let p₂ : G.Walk (u i) (t i) := (Q jt (ht_mem_J i) i (ht_mem_Aj i)).copy
        (by simp [aL, hsi_not])
        (by simp [bL, jt, hw.mem_layerIndex (t i)])
      have hadj : G.Adj (v i) (u i) := by
        rw [hu_eq i hiI]
        exact hw.adj_layerNeighbor
          (by rw [hw.layerIndex_eq_iff.mpr (hv_mem i hiI).1]; exact Ne.symm hst_j)
      glue2 p₁ p₂ hadj
  have hP_supp : ∀ i w, w ∈ (P i).support ↔
      (w ∈ (Q (hw.layerIndex (s i)) (hs_mem_J i) i (hs_mem_Aj i)).support) ∨
      (hw.layerIndex (s i) ≠ hw.layerIndex (t i) ∧
        w ∈ (Q (hw.layerIndex (t i)) (ht_mem_J i) i (ht_mem_Aj i)).support) := by
    intro i w
    by_cases hst_j : hw.layerIndex (s i) = hw.layerIndex (t i)
    · simp only [P, hst_j, ↓reduceDIte, Walk.support_copy, ne_eq, not_true_eq_false, false_and,
        or_false]
    · simp only [P, hst_j, ↓reduceDIte, mem_support_glue2, Walk.support_copy, ne_eq,
        not_false_eq_true, true_and]
  refine hw.hasPairedPathCover_of_layer_walks hbip.isBipartite hlace heq_ex J (by omega)
    hs_inj ht_inj hst P ?_ ?_ ?_ ?_
  · intro i
    by_cases hst_j : hw.layerIndex (s i) = hw.layerIndex (t i)
    · simp only [P, hst_j, ↓reduceDIte, Walk.isPath_copy]
      exact hQ_path _ _ _ _
    · simp only [P, hst_j, ↓reduceDIte]
      refine isPath_glue2 (by simp [hQ_path]) (by simp [hQ_path]) _ ?_
      exact hw.disjoint_support_of_layers hst_j
        (fun w hw₁ ↦ hQ_sub _ _ _ _ w (by simpa using hw₁))
        (fun w hw₂ ↦ hQ_sub _ _ _ _ w (by simpa using hw₂))
  · intro i₁ i₂ hne
    refine List.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rw [hP_supp] at hw₁ hw₂
    rcases hw₁ with h1s | ⟨_, h1t⟩ <;> rcases hw₂ with h2s | ⟨_, h2t⟩
    · have hj := hw.mem_inj (hQ_sub _ _ _ _ w h1s) (hQ_sub _ _ _ _ w h2s)
      have hi₁_mem : i₁ ∈ Aj (hw.layerIndex (s i₂)) := hj ▸ hs_mem_Aj i₁
      exact List.disjoint_left.mp (hQ_disj _ _ _ hi₁_mem _ (hs_mem_Aj i₂) hne)
        (mem_support_of_layer_eq Q hj _ _ (hs_mem_Aj i₁) hi₁_mem h1s) h2s
    · have hj := hw.mem_inj (hQ_sub _ _ _ _ w h1s) (hQ_sub _ _ _ _ w h2t)
      have hi₁_mem : i₁ ∈ Aj (hw.layerIndex (t i₂)) := hj ▸ hs_mem_Aj i₁
      exact List.disjoint_left.mp (hQ_disj _ _ _ hi₁_mem _ (ht_mem_Aj i₂) hne)
        (mem_support_of_layer_eq Q hj _ _ (hs_mem_Aj i₁) hi₁_mem h1s) h2t
    · have hj := hw.mem_inj (hQ_sub _ _ _ _ w h1t) (hQ_sub _ _ _ _ w h2s)
      have hi₁_mem : i₁ ∈ Aj (hw.layerIndex (s i₂)) := hj ▸ ht_mem_Aj i₁
      exact List.disjoint_left.mp (hQ_disj _ _ _ hi₁_mem _ (hs_mem_Aj i₂) hne)
        (mem_support_of_layer_eq Q hj _ _ (ht_mem_Aj i₁) hi₁_mem h1t) h2s
    · have hj := hw.mem_inj (hQ_sub _ _ _ _ w h1t) (hQ_sub _ _ _ _ w h2t)
      have hi₁_mem : i₁ ∈ Aj (hw.layerIndex (t i₂)) := hj ▸ ht_mem_Aj i₁
      exact List.disjoint_left.mp (hQ_disj _ _ _ hi₁_mem _ (ht_mem_Aj i₂) hne)
        (mem_support_of_layer_eq Q hj _ _ (ht_mem_Aj i₁) hi₁_mem h1t) h2t
  · intro i w hwP
    rcases (hP_supp i w).mp hwP with hws | ⟨_, hwt⟩
    · exact Set.mem_biUnion (hs_mem_J i) (hQ_sub _ _ _ _ w hws)
    · exact Set.mem_biUnion (ht_mem_J i) (hQ_sub _ _ _ _ w hwt)
  · intro w hwU
    obtain ⟨j, hjJ, hwj⟩ := Set.mem_iUnion₂.mp hwU
    obtain ⟨i, hiAj, hwi⟩ := hQ_cov j hjJ w hwj
    refine ⟨i, (hP_supp i w).mpr ?_⟩
    rcases (Finset.mem_filter.mp hiAj).2 with hsi | hti
    · left
      have hj_eq : j = hw.layerIndex (s i) := (hw.layerIndex_eq_iff.mpr hsi).symm
      exact mem_support_of_layer_eq Q hj_eq hjJ (hs_mem_J i) hiAj (hs_mem_Aj i) hwi
    · by_cases hst_j : hw.layerIndex (s i) = hw.layerIndex (t i)
      · left
        have hj_eq : j = hw.layerIndex (s i) :=
          (hw.layerIndex_eq_iff.mpr hti).symm.trans hst_j.symm
        exact mem_support_of_layer_eq Q hj_eq hjJ (hs_mem_J i) hiAj (hs_mem_Aj i) hwi
      · right
        refine ⟨hst_j, ?_⟩
        have hj_eq : j = hw.layerIndex (t i) := (hw.layerIndex_eq_iff.mpr hti).symm
        exact mem_support_of_layer_eq Q hj_eq hjJ (ht_mem_J i) hiAj (ht_mem_Aj i) hwi

end Case1

end Papers.arxiv_2402_11381
