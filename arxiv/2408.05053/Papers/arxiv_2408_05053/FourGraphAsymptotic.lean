module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Ta Sheng Tan, "Odd covers of
   complete graphs and hypergraphs", arXiv:2408.05053, https://arxiv.org/abs/2408.05053, DOI:
   https://doi.org/10.1016/j.ejc.2025.104299. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover
public import PaperLib.Combinatorics.Hypergraph.GrahamPollak
public import Papers.arxiv_2408_05053.ThreeGraphCyclic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Asymptotic Upper Bound for Odd Covers of Complete 4-Uniform Hypergraphs

This module formalizes Section 3 of Imre Leader and Ta Sheng Tan, *"Odd covers of complete graphs
and hypergraphs"* (`arXiv:2408.05053`):

- `productBicliqueOddCoverNumber`: the minimum number `h(m, n)` of products of complete bipartite
  graphs `E(K_{a,b}) × E(K_{c,d})` odd-covering `E(K_m) × E(K_n)`, together with the upper bound
  `h(m, n) ≤ b(m) * b(n) ≤ (m + 2) * (n + 2) / 4`.
- `oddCoverNumber_four_add_le`: the vertex-split recurrence
  `b_4(m₁ + m₂) ≤ b_4(m₁) + b_4(m₂) + b_3(m₁) + b_3(m₂) + h(m₁, m₂)`.
- `oddCoverNumber_four_le_quad_add_log`: strong induction establishing
  `b_4(n) ≤ n^2 / 8 + C * n * log n` for all `n ≥ 2`.
- `oddCoverNumber_four_asymptotic`: Theorem 7, proving
  `b_4(n) ≤ (1 / 4 + ε) * n.choose 2` for all sufficiently large `n`.
- `oddCoverNumber_four_lt_partitionNumber`: the strict separation `b_4(n) < f_4(n)` for
  sufficiently large `n`, answering the question of Buchanan et al. for `r = 4`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2408_05053

section ProductBicliqueOddCover

/-- A finite indexed family `(A_i, B_i, C_i, D_i)_{i ∈ s}` is a *product biclique odd cover* of
`E(K_U) × E(K_W)` if `Disjoint (A i) (B i)` and `Disjoint (C i) (D i)` for every `i ∈ s`, and
every pair of edges `({u₁, u₂}, {w₁, w₂}) ∈ E(K_U) × E(K_W)` belongs to an odd number of the
product bicliques `E(K(A_i, B_i)) × E(K(C_i, D_i))`. -/
def IsProductBicliqueOddCover {U W ι : Type*} [DecidableEq U] [DecidableEq W]
    (s : Finset ι) (A B : ι → Finset U) (C D : ι → Finset W) : Prop :=
  (∀ i ∈ s, Disjoint (A i) (B i) ∧ Disjoint (C i) (D i)) ∧
    ∀ u₁ u₂ : U, u₁ ≠ u₂ → ∀ w₁ w₂ : W, w₁ ≠ w₂ →
      #{i ∈ s | ((u₁ ∈ A i ∧ u₂ ∈ B i) ∨ (u₂ ∈ A i ∧ u₁ ∈ B i)) ∧
        ((w₁ ∈ C i ∧ w₂ ∈ D i) ∨ (w₂ ∈ C i ∧ w₁ ∈ D i))} % 2 = 1

/-- Definitional unfolding of `IsProductBicliqueOddCover`. -/
lemma isProductBicliqueOddCover_def {U W ι : Type*} [DecidableEq U] [DecidableEq W]
    (s : Finset ι) (A B : ι → Finset U) (C D : ι → Finset W) :
    IsProductBicliqueOddCover s A B C D ↔
      (∀ i ∈ s, Disjoint (A i) (B i) ∧ Disjoint (C i) (D i)) ∧
        ∀ u₁ u₂ : U, u₁ ≠ u₂ → ∀ w₁ w₂ : W, w₁ ≠ w₂ →
          #{i ∈ s | ((u₁ ∈ A i ∧ u₂ ∈ B i) ∨ (u₂ ∈ A i ∧ u₁ ∈ B i)) ∧
            ((w₁ ∈ C i ∧ w₂ ∈ D i) ∨ (w₂ ∈ C i ∧ w₁ ∈ D i))} % 2 = 1 :=
  Iff.rfl

/-- The minimum number `h(m, n)` of products of complete bipartite graphs needed to odd-cover
`E(K_m) × E(K_n)`. -/
noncomputable def productBicliqueOddCoverNumber (m n : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ (A B : Fin t → Finset (Fin m)) (C D : Fin t → Finset (Fin n)),
    IsProductBicliqueOddCover Finset.univ A B C D}

/-- Definitional unfolding of `productBicliqueOddCoverNumber`. -/
lemma productBicliqueOddCoverNumber_def (m n : ℕ) :
    productBicliqueOddCoverNumber m n =
      sInf {t : ℕ | ∃ (A B : Fin t → Finset (Fin m)) (C D : Fin t → Finset (Fin n)),
        IsProductBicliqueOddCover Finset.univ A B C D} := rfl

/-- Taking the Cartesian product of optimal biclique odd covers of `K_m` and `K_n` yields
`h(m, n) ≤ b(m) * b(n)`. -/
theorem productBicliqueOddCoverNumber_le_mul (m n : ℕ) :
    productBicliqueOddCoverNumber m n ≤
      SimpleGraph.bicliqueOddCoverNumber m * SimpleGraph.bicliqueOddCoverNumber n := by
  set bm := SimpleGraph.bicliqueOddCoverNumber m
  set bn := SimpleGraph.bicliqueOddCoverNumber n
  obtain ⟨A, B, hcovA⟩ := SimpleGraph.exists_isBicliqueOddCover_bicliqueOddCoverNumber m
  obtain ⟨C, D, hcovC⟩ := SimpleGraph.exists_isBicliqueOddCover_bicliqueOddCoverNumber n
  let e : Fin bm × Fin bn ≃ Fin (bm * bn) := finProdFinEquiv
  let A' : Fin (bm * bn) → Finset (Fin m) := fun idx ↦ A (e.symm idx).1
  let B' : Fin (bm * bn) → Finset (Fin m) := fun idx ↦ B (e.symm idx).1
  let C' : Fin (bm * bn) → Finset (Fin n) := fun idx ↦ C (e.symm idx).2
  let D' : Fin (bm * bn) → Finset (Fin n) := fun idx ↦ D (e.symm idx).2
  refine Nat.sInf_le (show bm * bn ∈ _ from ⟨A', B', C', D', ?_, ?_⟩)
  · intro idx _
    exact ⟨hcovA.1 _ (Finset.mem_univ _), hcovC.1 _ (Finset.mem_univ _)⟩
  · intro u₁ u₂ hu w₁ w₂ hw
    let sU := Finset.univ.filter
      (fun i : Fin bm ↦ (u₁ ∈ A i ∧ u₂ ∈ B i) ∨ (u₂ ∈ A i ∧ u₁ ∈ B i))
    let sW := Finset.univ.filter
      (fun j : Fin bn ↦ (w₁ ∈ C j ∧ w₂ ∈ D j) ∨ (w₂ ∈ C j ∧ w₁ ∈ D j))
    have hcard :
        #{idx ∈ Finset.univ | ((u₁ ∈ A' idx ∧ u₂ ∈ B' idx) ∨ (u₂ ∈ A' idx ∧ u₁ ∈ B' idx)) ∧
          ((w₁ ∈ C' idx ∧ w₂ ∈ D' idx) ∨ (w₂ ∈ C' idx ∧ w₁ ∈ D' idx))} = #sU * #sW := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun idx _ ↦ e.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', B', C', D'] at hidx
        simp only [sU, sW, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hidx
      · intro idx₁ idx₂ _ _ h
        exact e.symm.injective h
      · intro p hp
        simp only [sU, sW, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', B', C', D',
          e.symm_apply_apply]
        exact hp
    rw [hcard, Nat.mul_mod]
    have h1 := hcovA.2 u₁ u₂ hu
    have h2 := hcovC.2 w₁ w₂ hw
    simp only [SimpleGraph.top_adj] at h1 h2
    split_ifs at h1 h2
    rw [h1, h2]

/-- Realization of `productBicliqueOddCoverNumber m n` by an explicit product biclique odd cover. -/
theorem exists_isProductBicliqueOddCover_productBicliqueOddCoverNumber (m n : ℕ) :
    ∃ (A B : Fin (productBicliqueOddCoverNumber m n) → Finset (Fin m))
      (C D : Fin (productBicliqueOddCoverNumber m n) → Finset (Fin n)),
      IsProductBicliqueOddCover Finset.univ A B C D := by
  have hle := productBicliqueOddCoverNumber_le_mul m n
  obtain ⟨A, B, hcovA⟩ := SimpleGraph.exists_isBicliqueOddCover_bicliqueOddCoverNumber m
  obtain ⟨C, D, hcovC⟩ := SimpleGraph.exists_isBicliqueOddCover_bicliqueOddCoverNumber n
  let e : Fin (SimpleGraph.bicliqueOddCoverNumber m) ×
      Fin (SimpleGraph.bicliqueOddCoverNumber n) ≃
      Fin (SimpleGraph.bicliqueOddCoverNumber m * SimpleGraph.bicliqueOddCoverNumber n) :=
    finProdFinEquiv
  have hne : {t : ℕ | ∃ (A' B' : Fin t → Finset (Fin m)) (C' D' : Fin t → Finset (Fin n)),
      IsProductBicliqueOddCover Finset.univ A' B' C' D'}.Nonempty := by
    refine ⟨_, fun idx ↦ A (e.symm idx).1, fun idx ↦ B (e.symm idx).1,
      fun idx ↦ C (e.symm idx).2, fun idx ↦ D (e.symm idx).2,
      fun idx _ ↦ ⟨hcovA.1 _ (Finset.mem_univ _), hcovC.1 _ (Finset.mem_univ _)⟩, ?_⟩
    intro u₁ u₂ hu w₁ w₂ hw
    let sU := Finset.univ.filter
      (fun i ↦ (u₁ ∈ A i ∧ u₂ ∈ B i) ∨ (u₂ ∈ A i ∧ u₁ ∈ B i))
    let sW := Finset.univ.filter
      (fun j ↦ (w₁ ∈ C j ∧ w₂ ∈ D j) ∨ (w₂ ∈ C j ∧ w₁ ∈ D j))
    have hcard :
        #{idx ∈ Finset.univ |
          ((u₁ ∈ A (e.symm idx).1 ∧ u₂ ∈ B (e.symm idx).1) ∨
            (u₂ ∈ A (e.symm idx).1 ∧ u₁ ∈ B (e.symm idx).1)) ∧
          ((w₁ ∈ C (e.symm idx).2 ∧ w₂ ∈ D (e.symm idx).2) ∨
            (w₂ ∈ C (e.symm idx).2 ∧ w₁ ∈ D (e.symm idx).2))} = #sU * #sW := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun idx _ ↦ e.symm idx) ?_ ?_ ?_
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        simp only [sU, sW, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hidx
      · intro idx₁ idx₂ _ _ h
        exact e.symm.injective h
      · intro p hp
        simp only [sU, sW, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.symm_apply_apply]
        exact hp
    rw [hcard, Nat.mul_mod]
    have h1 := hcovA.2 u₁ u₂ hu
    have h2 := hcovC.2 w₁ w₂ hw
    simp only [SimpleGraph.top_adj] at h1 h2
    split_ifs at h1 h2
    rw [h1, h2]
  exact Nat.sInf_mem hne

/-- Upper bound `2 * b(m) ≤ m + 2` for all `m : ℕ`. -/
theorem two_mul_bicliqueOddCoverNumber_le (m : ℕ) :
    2 * SimpleGraph.bicliqueOddCoverNumber m ≤ m + 2 := by
  rcases le_or_gt m 2 with hm2 | hm3
  · have hle1 := SimpleGraph.bicliqueOddCoverNumber_le_bicliquePartitionNumber m
    rcases m with _ | m'
    · have h0 : SimpleGraph.bicliquePartitionNumber 0 = 0 := by
        refine Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ _ from
          ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun u ↦ Fin.elim0 u⟩))
      omega
    · have hgp : SimpleGraph.bicliquePartitionNumber (m' + 1) = m' := by
        simpa using SimpleGraph.grahamPollak_bicliquePartitionNumber (Nat.succ_pos m')
      omega
  · rcases Nat.even_or_odd m with heven | hodd
    · have hodd' : Odd (m + 1) := heven.add_one
      have hsucc := SimpleGraph.bicliqueOddCoverNumber_le_succ m
      have hval := bicliqueOddCoverNumber_odd (by omega : 3 ≤ m + 1) hodd'
      omega
    · have hval := bicliqueOddCoverNumber_odd (by omega : 3 ≤ m) hodd
      omega

/-- Quadratic upper bound `4 * h(m, n) ≤ (m + 2) * (n + 2)` from `h(m, n) ≤ b(m) * b(n)` and
`b(m) ≤ (m + 2) / 2`. -/
theorem four_mul_productBicliqueOddCoverNumber_le (m n : ℕ) :
    4 * productBicliqueOddCoverNumber m n ≤ (m + 2) * (n + 2) := by
  have hmul := productBicliqueOddCoverNumber_le_mul m n
  have hm := two_mul_bicliqueOddCoverNumber_le m
  have hn := two_mul_bicliqueOddCoverNumber_le n
  calc
    4 * productBicliqueOddCoverNumber m n
        ≤ 4 * (SimpleGraph.bicliqueOddCoverNumber m * SimpleGraph.bicliqueOddCoverNumber n) :=
          Nat.mul_le_mul_left 4 hmul
    _ = (2 * SimpleGraph.bicliqueOddCoverNumber m) *
          (2 * SimpleGraph.bicliqueOddCoverNumber n) := by ring
    _ ≤ (m + 2) * (n + 2) := Nat.mul_le_mul hm hn

/-- Upper bound `2 * b_3(m) ≤ m + 1` for all `m : ℕ`. -/
theorem two_mul_threeUniform_oddCoverNumber_le (m : ℕ) :
    2 * TauCeti.UniformHypergraph.oddCoverNumber 3 m ≤ m + 1 := by
  rcases le_or_gt m 2 with hm2 | hm3
  · have h0 : TauCeti.UniformHypergraph.oddCoverNumber 3 m = 0 := by
      refine Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ _ from
        ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun e ↦ ?_⟩))
      have hemp : e ∉ (TauCeti.UniformHypergraph.complete 3 (Fin m)).edges := by
        rw [TauCeti.UniformHypergraph.mem_edges_complete]
        intro hc
        have hle := e.card_le_univ
        simp at hle
        omega
      simp [hemp]
    omega
  · rcases Nat.even_or_odd m with ⟨k, hk_eq⟩ | ⟨k, hk_eq⟩
    · subst hk_eq
      have hval := oddCoverNumber_two_mul (by omega : 2 ≤ k)
      have h2k : k + k = 2 * k := by ring
      rw [h2k, hval]
      omega
    · subst hk_eq
      have hstep := TauCeti.UniformHypergraph.oddCoverNumber_le_oddCoverNumber_vertex_succ 3
        (2 * k + 1)
      have hval := oddCoverNumber_two_mul (by omega : 2 ≤ k + 1)
      have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [heq, hval] at hstep
      omega

end ProductBicliqueOddCover

section VertexSplitRecurrence

open TauCeti.UniformHypergraph

private lemma mem_map_inl_completePartite_edges {r m₁ m₂ : ℕ}
    {P : Fin r → Finset (Fin m₁)} (hdisj : Pairwise (Function.onFun Disjoint P))
    {e : Finset (Fin m₁ ⊕ Fin m₂)} :
    e ∈ (completePartiteOfParts (fun j ↦ (P j).map Function.Embedding.inl)).edges ↔
      (∀ x ∈ e, ∃ u : Fin m₁, x = Sum.inl u) ∧
        e.preimage Sum.inl Sum.inl_injective.injOn ∈ (completePartiteOfParts P).edges := by
  rw [mem_completePartiteOfParts_edges, mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨hcard, _, hall⟩
    have hsub : e ⊆ Finset.univ.biUnion (fun j ↦ (P j).map Function.Embedding.inl) :=
      completePartiteOfParts_subset_biUnion (mem_completePartiteOfParts_edges.mpr
        ⟨hcard, fun a b hab ↦ (Finset.disjoint_map _).mpr (hdisj hab), hall⟩)
    have hall_inl : ∀ x ∈ e, ∃ u : Fin m₁, x = Sum.inl u := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hsub hx) with ⟨j, _, hxj⟩
      rcases Finset.mem_map.mp hxj with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    have hpre_card : (e.preimage Sum.inl Sum.inl_injective.injOn).card = r := by
      have himg : (e.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl = e := by
        ext x
        simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hx
          obtain ⟨u, rfl⟩ := hall_inl x hx
          exact ⟨u, hx, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective] at hcard
      exact hcard
    refine ⟨hall_inl, hpre_card, hdisj, fun j ↦ ?_⟩
    obtain ⟨x, hx⟩ := hall j
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxp⟩
    rcases Finset.mem_map.mp hxp with ⟨u, hup, rfl⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hxe, hup⟩⟩
  · rintro ⟨hall_inl, hpre_card, _, hall⟩
    have himg : (e.preimage Sum.inl Sum.inl_injective.injOn).image Sum.inl = e := by
      ext x
      simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hx
        obtain ⟨u, rfl⟩ := hall_inl x hx
        exact ⟨u, hx, rfl⟩
    refine ⟨?_, fun a b hab ↦ (Finset.disjoint_map _).mpr (hdisj hab), fun j ↦ ?_⟩
    · rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective]
      exact hpre_card
    · obtain ⟨u, hu⟩ := hall j
      rcases Finset.mem_inter.mp hu with ⟨hupre, hup⟩
      exact ⟨Sum.inl u, Finset.mem_inter.mpr
        ⟨Finset.mem_preimage.mp hupre, Finset.mem_map.mpr ⟨u, hup, rfl⟩⟩⟩

private lemma mem_map_inr_completePartite_edges {r m₁ m₂ : ℕ}
    {P : Fin r → Finset (Fin m₂)} (hdisj : Pairwise (Function.onFun Disjoint P))
    {e : Finset (Fin m₁ ⊕ Fin m₂)} :
    e ∈ (completePartiteOfParts (fun j ↦ (P j).map Function.Embedding.inr)).edges ↔
      (∀ x ∈ e, ∃ w : Fin m₂, x = Sum.inr w) ∧
        e.preimage Sum.inr Sum.inr_injective.injOn ∈ (completePartiteOfParts P).edges := by
  rw [mem_completePartiteOfParts_edges, mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨hcard, _, hall⟩
    have hsub : e ⊆ Finset.univ.biUnion (fun j ↦ (P j).map Function.Embedding.inr) :=
      completePartiteOfParts_subset_biUnion (mem_completePartiteOfParts_edges.mpr
        ⟨hcard, fun a b hab ↦ (Finset.disjoint_map _).mpr (hdisj hab), hall⟩)
    have hall_inr : ∀ x ∈ e, ∃ w : Fin m₂, x = Sum.inr w := by
      intro x hx
      rcases Finset.mem_biUnion.mp (hsub hx) with ⟨j, _, hxj⟩
      rcases Finset.mem_map.mp hxj with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    have hpre_card : (e.preimage Sum.inr Sum.inr_injective.injOn).card = r := by
      have himg : (e.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr = e := by
        ext x
        simp only [Finset.mem_image, Finset.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact hw
        · intro hx
          obtain ⟨w, rfl⟩ := hall_inr x hx
          exact ⟨w, hx, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective] at hcard
      exact hcard
    refine ⟨hall_inr, hpre_card, hdisj, fun j ↦ ?_⟩
    obtain ⟨x, hx⟩ := hall j
    rcases Finset.mem_inter.mp hx with ⟨hxe, hxp⟩
    rcases Finset.mem_map.mp hxp with ⟨w, hwp, rfl⟩
    exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hxe, hwp⟩⟩
  · rintro ⟨hall_inr, hpre_card, _, hall⟩
    have himg : (e.preimage Sum.inr Sum.inr_injective.injOn).image Sum.inr = e := by
      ext x
      simp only [Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hx
        obtain ⟨w, rfl⟩ := hall_inr x hx
        exact ⟨w, hx, rfl⟩
    refine ⟨?_, fun a b hab ↦ (Finset.disjoint_map _).mpr (hdisj hab), fun j ↦ ?_⟩
    · rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective]
      exact hpre_card
    · obtain ⟨w, hw⟩ := hall j
      rcases Finset.mem_inter.mp hw with ⟨hwpre, hwp⟩
      exact ⟨Sum.inr w, Finset.mem_inter.mpr
        ⟨Finset.mem_preimage.mp hwpre, Finset.mem_map.mpr ⟨w, hwp, rfl⟩⟩⟩

private lemma card_preimage_sum_add {m₁ m₂ : ℕ} (e : Finset (Fin m₁ ⊕ Fin m₂)) :
    (e.preimage Sum.inl Sum.inl_injective.injOn).card +
      (e.preimage Sum.inr Sum.inr_injective.injOn).card = e.card := by
  have h1 : (e.preimage Sum.inl Sum.inl_injective.injOn).card =
      ((e.preimage Sum.inl Sum.inl_injective.injOn).image
        (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m₂)).card :=
    (Finset.card_image_of_injective _ Sum.inl_injective).symm
  have h2 : (e.preimage Sum.inr Sum.inr_injective.injOn).card =
      ((e.preimage Sum.inr Sum.inr_injective.injOn).image
        (Sum.inr : Fin m₂ → Fin m₁ ⊕ Fin m₂)).card :=
    (Finset.card_image_of_injective _ Sum.inr_injective).symm
  have hdisj : Disjoint
      ((e.preimage Sum.inl Sum.inl_injective.injOn).image
        (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m₂))
      ((e.preimage Sum.inr Sum.inr_injective.injOn).image
        (Sum.inr : Fin m₂ → Fin m₁ ⊕ Fin m₂)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨w, _, hw⟩
    cases hw
  have hunion :
      ((e.preimage Sum.inl Sum.inl_injective.injOn).image
        (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m₂)) ∪
        ((e.preimage Sum.inr Sum.inr_injective.injOn).image
          (Sum.inr : Fin m₂ → Fin m₁ ⊕ Fin m₂)) = e := by
    ext x
    cases x <;> simp
  rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Vertex-split recurrence for `b_4`**: splitting `m₁ + m₂` vertices into two blocks of sizes
`m₁` and `m₂` yields
`b_4(m₁ + m₂) ≤ b_4(m₁) + b_4(m₂) + b_3(m₁) + b_3(m₂) + h(m₁, m₂)`. -/
theorem oddCoverNumber_four_add_le (m₁ m₂ : ℕ) :
    oddCoverNumber 4 (m₁ + m₂) ≤
      oddCoverNumber 4 m₁ + oddCoverNumber 4 m₂ +
        oddCoverNumber 3 m₁ + oddCoverNumber 3 m₂ +
        productBicliqueOddCoverNumber m₁ m₂ := by
  obtain ⟨F₁, hF₁⟩ := exists_isCompletePartiteOddCover_oddCoverNumber 4 m₁
  obtain ⟨F₂, hF₂⟩ := exists_isCompletePartiteOddCover_oddCoverNumber 4 m₂
  obtain ⟨G₁, hG₁⟩ := exists_isCompletePartiteOddCover_oddCoverNumber 3 m₁
  obtain ⟨G₂, hG₂⟩ := exists_isCompletePartiteOddCover_oddCoverNumber 3 m₂
  obtain ⟨A, B, C, D, hH⟩ := exists_isProductBicliqueOddCover_productBicliqueOddCoverNumber m₁ m₂
  let V := Fin m₁ ⊕ Fin m₂
  let Rset : Finset V := Finset.univ.image Sum.inr
  let Lset : Finset V := Finset.univ.image Sum.inl
  let P₁ : Fin (oddCoverNumber 4 m₁) → Fin 4 → Finset V :=
    fun i j ↦ (F₁ i j).map Function.Embedding.inl
  let P₂ : Fin (oddCoverNumber 4 m₂) → Fin 4 → Finset V :=
    fun i j ↦ (F₂ i j).map Function.Embedding.inr
  let P₃ : Fin (oddCoverNumber 3 m₁) → Fin 4 → Finset V :=
    fun i j ↦ if h : j.1 < 3 then (G₁ i ⟨j.1, h⟩).map Function.Embedding.inl else Rset
  let P₄ : Fin (oddCoverNumber 3 m₂) → Fin 4 → Finset V :=
    fun i j ↦ if h : j.1 < 3 then (G₂ i ⟨j.1, h⟩).map Function.Embedding.inr else Lset
  let P₅ : Fin (productBicliqueOddCoverNumber m₁ m₂) → Fin 4 → Finset V :=
    fun i j ↦
      ![(A i).map Function.Embedding.inl,
        (B i).map Function.Embedding.inl,
        (C i).map Function.Embedding.inr,
        (D i).map Function.Embedding.inr] j
  have hP₁_disj : ∀ i, Pairwise (Function.onFun Disjoint (P₁ i)) :=
    fun i a b hab ↦ (Finset.disjoint_map _).mpr (hF₁.1 i (Finset.mem_univ i) hab)
  have hP₂_disj : ∀ i, Pairwise (Function.onFun Disjoint (P₂ i)) :=
    fun i a b hab ↦ (Finset.disjoint_map _).mpr (hF₂.1 i (Finset.mem_univ i) hab)
  have hP₁_c4 : ∀ e : Finset V, e.card = 4 →
      (e.preimage Sum.inl Sum.inl_injective.injOn).card = 4 →
      #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₁ i)).edges} % 2 = 1 := by
    intro e hcard hcL4
    have hall : ∀ x ∈ e, ∃ u : Fin m₁, x = Sum.inl u := by
      intro x hx
      cases x with
      | inl u => exact ⟨u, rfl⟩
      | inr w =>
        have hsum := card_preimage_sum_add e
        have hR1 : 1 ≤ (e.preimage Sum.inr Sum.inr_injective.injOn).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_preimage.mpr hx⟩
        omega
    have hcongr :
        #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₁ i)).edges} =
          #{i ∈ Finset.univ |
            e.preimage Sum.inl Sum.inl_injective.injOn ∈
              (completePartiteOfParts (F₁ i)).edges} := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_map_inl_completePartite_edges (m₂ := m₂) (hF₁.1 i (Finset.mem_univ i))]
      exact and_iff_right hall
    rw [hcongr, hF₁.2 (e.preimage Sum.inl Sum.inl_injective.injOn)]
    simp [hcL4]
  have hP₂_c4 : ∀ e : Finset V, e.card = 4 →
      (e.preimage Sum.inr Sum.inr_injective.injOn).card = 4 →
      #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₂ i)).edges} % 2 = 1 := by
    intro e hcard hcR4
    have hall : ∀ x ∈ e, ∃ w : Fin m₂, x = Sum.inr w := by
      intro x hx
      cases x with
      | inr w => exact ⟨w, rfl⟩
      | inl u =>
        have hsum := card_preimage_sum_add e
        have hL1 : 1 ≤ (e.preimage Sum.inl Sum.inl_injective.injOn).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_preimage.mpr hx⟩
        omega
    have hcongr :
        #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₂ i)).edges} =
          #{i ∈ Finset.univ |
            e.preimage Sum.inr Sum.inr_injective.injOn ∈
              (completePartiteOfParts (F₂ i)).edges} := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_map_inr_completePartite_edges (m₁ := m₁) (hF₂.1 i (Finset.mem_univ i))]
      exact and_iff_right hall
    rw [hcongr, hF₂.2 (e.preimage Sum.inr Sum.inr_injective.injOn)]
    simp [hcR4]
  have hP₃_disj : ∀ i, Pairwise (Function.onFun Disjoint (P₃ i)) := by
    intro i a b hab
    dsimp only [Function.onFun, P₃]
    split_ifs with ha hb hb
    · have hab3 : (⟨a.1, ha⟩ : Fin 3) ≠ ⟨b.1, hb⟩ := fun h ↦
        hab (Fin.ext (Fin.mk.inj h))
      exact (Finset.disjoint_map _).mpr (hG₁.1 i (Finset.mem_univ i) hab3)
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨w, _, hw⟩; cases hw
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨w, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨u, _, hu⟩; cases hu
    · exact absurd (Fin.ext (by omega : a.1 = b.1)) hab
  have hP₄_disj : ∀ i, Pairwise (Function.onFun Disjoint (P₄ i)) := by
    intro i a b hab
    dsimp only [Function.onFun, P₄]
    split_ifs with ha hb hb
    · have hab3 : (⟨a.1, ha⟩ : Fin 3) ≠ ⟨b.1, hb⟩ := fun h ↦
        hab (Fin.ext (Fin.mk.inj h))
      exact (Finset.disjoint_map _).mpr (hG₂.1 i (Finset.mem_univ i) hab3)
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨w, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u, _, hu⟩; cases hu
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨w, _, hw⟩; cases hw
    · exact absurd (Fin.ext (by omega : a.1 = b.1)) hab
  have hP₅_disj : ∀ i, Pairwise (Function.onFun Disjoint (P₅ i)) := by
    have hdisj_lr : ∀ (S : Finset (Fin m₁)) (T : Finset (Fin m₂)),
        Disjoint (S.map Function.Embedding.inl) (T.map Function.Embedding.inr) := by
      intro S T
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_map.mp h1 with ⟨u, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨w, _, hw⟩; cases hw
    intro i a b hab
    have hAB := (hH.1 i (Finset.mem_univ i)).1
    have hCD := (hH.1 i (Finset.mem_univ i)).2
    fin_cases a <;> fin_cases b <;>
      dsimp only [Function.onFun, P₅] at hab ⊢ <;>
      first
      | exact absurd rfl hab
      | exact (Finset.disjoint_map _).mpr hAB
      | exact (Finset.disjoint_map _).mpr hAB.symm
      | exact (Finset.disjoint_map _).mpr hCD
      | exact (Finset.disjoint_map _).mpr hCD.symm
      | exact hdisj_lr _ _
      | exact (hdisj_lr _ _).symm
  have h3_not : ¬((3 : Fin 4).1 < 3) := by decide
  have hP₃_mem : ∀ i (e : Finset V),
      e ∈ (completePartiteOfParts (P₃ i)).edges ↔
        e.card = 4 ∧ (e.preimage Sum.inr Sum.inr_injective.injOn).card = 1 ∧
          e.preimage Sum.inl Sum.inl_injective.injOn ∈ (completePartiteOfParts (G₁ i)).edges := by
    intro i e
    rw [mem_completePartiteOfParts_edges, mem_completePartiteOfParts_edges]
    constructor
    · rintro ⟨hcard, _, hall⟩
      obtain ⟨y, hy⟩ := hall 3
      rcases Finset.mem_inter.mp hy with ⟨hye, hyR⟩
      simp only [P₃, Rset, h3_not, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
        true_and] at hyR
      rcases hyR with ⟨w₀, rfl⟩
      have hG_part : ∀ k : Fin 3,
          ((e.preimage Sum.inl Sum.inl_injective.injOn) ∩ G₁ i k).Nonempty := by
        intro k
        obtain ⟨x, hx⟩ := hall ⟨k.1, by omega⟩
        rcases Finset.mem_inter.mp hx with ⟨hxe, hxk⟩
        simp only [P₃, k.2, ↓reduceDIte, Finset.mem_map] at hxk
        rcases hxk with ⟨u, huk, rfl⟩
        exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hxe, huk⟩⟩
      have hL_ge : 3 ≤ (e.preimage Sum.inl Sum.inl_injective.injOn).card := by
        obtain ⟨u₀, hu₀⟩ := hG_part 0
        obtain ⟨u₁, hu₁⟩ := hG_part 1
        obtain ⟨u₂, hu₂⟩ := hG_part 2
        have hp0 := (Finset.mem_inter.mp hu₀).2
        have hp1 := (Finset.mem_inter.mp hu₁).2
        have hp2 := (Finset.mem_inter.mp hu₂).2
        have hd01 : u₀ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp
          (hG₁.1 i (Finset.mem_univ i) (by decide)) hp0 (h ▸ hp1)
        have hd02 : u₀ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp
          (hG₁.1 i (Finset.mem_univ i) (by decide)) hp0 (h ▸ hp2)
        have hd12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp
          (hG₁.1 i (Finset.mem_univ i) (by decide)) hp1 (h ▸ hp2)
        have hsub : {u₀, u₁, u₂} ⊆ e.preimage Sum.inl Sum.inl_injective.injOn := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hu₀).1
          · exact (Finset.mem_inter.mp hu₁).1
          · exact (Finset.mem_inter.mp hu₂).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]), Finset.card_pair hd12] at hle
        exact hle
      have hR_ge : 1 ≤ (e.preimage Sum.inr Sum.inr_injective.injOn).card :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_preimage.mpr hye⟩
      have hsum := card_preimage_sum_add e
      refine ⟨hcard, by omega, by omega, hG₁.1 i (Finset.mem_univ i), hG_part⟩
    · rintro ⟨hcard, hR1, _, _, hG_part⟩
      refine ⟨hcard, hP₃_disj i, fun j ↦ ?_⟩
      by_cases hj : j.1 < 3
      · obtain ⟨u, hu⟩ := hG_part ⟨j.1, hj⟩
        rcases Finset.mem_inter.mp hu with ⟨hue, hup⟩
        refine ⟨Sum.inl u, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hue, ?_⟩⟩
        simp only [P₃, hj, ↓reduceDIte, Finset.mem_map]
        exact ⟨u, hup, rfl⟩
      · have hj3 : j = 3 := Fin.ext (by omega)
        subst hj3
        have hR_pos : 0 < (e.preimage Sum.inr Sum.inr_injective.injOn).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hR_pos
        exact ⟨Sum.inr w, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hw, by simp [P₃, Rset]⟩⟩
  have hP₄_mem : ∀ i (e : Finset V),
      e ∈ (completePartiteOfParts (P₄ i)).edges ↔
        e.card = 4 ∧ (e.preimage Sum.inl Sum.inl_injective.injOn).card = 1 ∧
          e.preimage Sum.inr Sum.inr_injective.injOn ∈ (completePartiteOfParts (G₂ i)).edges := by
    intro i e
    rw [mem_completePartiteOfParts_edges, mem_completePartiteOfParts_edges]
    constructor
    · rintro ⟨hcard, _, hall⟩
      obtain ⟨y, hy⟩ := hall 3
      rcases Finset.mem_inter.mp hy with ⟨hye, hyL⟩
      simp only [P₄, Lset, h3_not, ↓reduceDIte, Finset.mem_image, Finset.mem_univ,
        true_and] at hyL
      rcases hyL with ⟨u₀, rfl⟩
      have hG_part : ∀ k : Fin 3,
          ((e.preimage Sum.inr Sum.inr_injective.injOn) ∩ G₂ i k).Nonempty := by
        intro k
        obtain ⟨x, hx⟩ := hall ⟨k.1, by omega⟩
        rcases Finset.mem_inter.mp hx with ⟨hxe, hxk⟩
        simp only [P₄, k.2, ↓reduceDIte, Finset.mem_map] at hxk
        rcases hxk with ⟨w, hwk, rfl⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hxe, hwk⟩⟩
      have hR_ge : 3 ≤ (e.preimage Sum.inr Sum.inr_injective.injOn).card := by
        obtain ⟨w₀, hw₀⟩ := hG_part 0
        obtain ⟨w₁, hw₁⟩ := hG_part 1
        obtain ⟨w₂, hw₂⟩ := hG_part 2
        have hp0 := (Finset.mem_inter.mp hw₀).2
        have hp1 := (Finset.mem_inter.mp hw₁).2
        have hp2 := (Finset.mem_inter.mp hw₂).2
        have hd01 : w₀ ≠ w₁ := fun h ↦ Finset.disjoint_left.mp
          (hG₂.1 i (Finset.mem_univ i) (by decide)) hp0 (h ▸ hp1)
        have hd02 : w₀ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp
          (hG₂.1 i (Finset.mem_univ i) (by decide)) hp0 (h ▸ hp2)
        have hd12 : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp
          (hG₂.1 i (Finset.mem_univ i) (by decide)) hp1 (h ▸ hp2)
        have hsub : {w₀, w₁, w₂} ⊆ e.preimage Sum.inr Sum.inr_injective.injOn := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp hw₀).1
          · exact (Finset.mem_inter.mp hw₁).1
          · exact (Finset.mem_inter.mp hw₂).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]), Finset.card_pair hd12] at hle
        exact hle
      have hL_ge : 1 ≤ (e.preimage Sum.inl Sum.inl_injective.injOn).card :=
        Finset.card_pos.mpr ⟨u₀, Finset.mem_preimage.mpr hye⟩
      have hsum := card_preimage_sum_add e
      refine ⟨hcard, by omega, by omega, hG₂.1 i (Finset.mem_univ i), hG_part⟩
    · rintro ⟨hcard, hL1, _, _, hG_part⟩
      refine ⟨hcard, hP₄_disj i, fun j ↦ ?_⟩
      by_cases hj : j.1 < 3
      · obtain ⟨w, hw⟩ := hG_part ⟨j.1, hj⟩
        rcases Finset.mem_inter.mp hw with ⟨hwe, hwp⟩
        refine ⟨Sum.inr w, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hwe, ?_⟩⟩
        simp only [P₄, hj, ↓reduceDIte, Finset.mem_map]
        exact ⟨w, hwp, rfl⟩
      · have hj3 : j = 3 := Fin.ext (by omega)
        subst hj3
        have hL_pos : 0 < (e.preimage Sum.inl Sum.inl_injective.injOn).card := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hL_pos
        exact ⟨Sum.inl u, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mp hu, by simp [P₄, Lset]⟩⟩
  have hP₅_mem : ∀ i (e : Finset V),
      e ∈ (completePartiteOfParts (P₅ i)).edges ↔
        e.card = 4 ∧
          (e.preimage Sum.inl Sum.inl_injective.injOn).card = 2 ∧
          (e.preimage Sum.inr Sum.inr_injective.injOn).card = 2 ∧
          ((e.preimage Sum.inl Sum.inl_injective.injOn) ∩ A i).Nonempty ∧
          ((e.preimage Sum.inl Sum.inl_injective.injOn) ∩ B i).Nonempty ∧
          ((e.preimage Sum.inr Sum.inr_injective.injOn) ∩ C i).Nonempty ∧
          ((e.preimage Sum.inr Sum.inr_injective.injOn) ∩ D i).Nonempty := by
    intro i e
    rw [mem_completePartiteOfParts_edges]
    constructor
    · rintro ⟨hcard, _, hall⟩
      obtain ⟨x0, hx0⟩ := hall 0
      obtain ⟨x1, hx1⟩ := hall 1
      obtain ⟨x2, hx2⟩ := hall 2
      obtain ⟨x3, hx3⟩ := hall 3
      rcases Finset.mem_inter.mp hx0 with ⟨hx0e, hx0p⟩
      rcases Finset.mem_inter.mp hx1 with ⟨hx1e, hx1p⟩
      rcases Finset.mem_inter.mp hx2 with ⟨hx2e, hx2p⟩
      rcases Finset.mem_inter.mp hx3 with ⟨hx3e, hx3p⟩
      dsimp only [P₅] at hx0p hx1p hx2p hx3p
      rcases Finset.mem_map.mp hx0p with ⟨u0, hu0A, rfl⟩
      rcases Finset.mem_map.mp hx1p with ⟨u1, hu1B, rfl⟩
      rcases Finset.mem_map.mp hx2p with ⟨w0, hw0C, rfl⟩
      rcases Finset.mem_map.mp hx3p with ⟨w1, hw1D, rfl⟩
      have hAB := Finset.disjoint_left.mp (hH.1 i (Finset.mem_univ i)).1
      have hCD := Finset.disjoint_left.mp (hH.1 i (Finset.mem_univ i)).2
      have hu01 : u0 ≠ u1 := fun h ↦ hAB hu0A (h ▸ hu1B)
      have hw01 : w0 ≠ w1 := fun h ↦ hCD hw0C (h ▸ hw1D)
      have hL2 : 2 ≤ (e.preimage Sum.inl Sum.inl_injective.injOn).card := by
        have hsub : {u0, u1} ⊆ e.preimage Sum.inl Sum.inl_injective.injOn := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> exact Finset.mem_preimage.mpr ‹_›
        simpa [Finset.card_pair hu01] using Finset.card_le_card hsub
      have hR2 : 2 ≤ (e.preimage Sum.inr Sum.inr_injective.injOn).card := by
        have hsub : {w0, w1} ⊆ e.preimage Sum.inr Sum.inr_injective.injOn := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact Finset.mem_preimage.mpr ‹_›
        simpa [Finset.card_pair hw01] using Finset.card_le_card hsub
      have hsum := card_preimage_sum_add e
      exact ⟨hcard, by omega, by omega,
        ⟨u0, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hx0e, hu0A⟩⟩,
        ⟨u1, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hx1e, hu1B⟩⟩,
        ⟨w0, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hx2e, hw0C⟩⟩,
        ⟨w1, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hx3e, hw1D⟩⟩⟩
    · rintro ⟨hcard, _, _, ⟨u0, hu0⟩, ⟨u1, hu1⟩, ⟨w0, hw0⟩, ⟨w1, hw1⟩⟩
      refine ⟨hcard, hP₅_disj i, fun j ↦ ?_⟩
      fin_cases j
      · refine ⟨Sum.inl u0, Finset.mem_inter.mpr
          ⟨Finset.mem_preimage.mp (Finset.mem_inter.mp hu0).1, ?_⟩⟩
        dsimp only [P₅]
        exact Finset.mem_map.mpr ⟨u0, (Finset.mem_inter.mp hu0).2, rfl⟩
      · refine ⟨Sum.inl u1, Finset.mem_inter.mpr
          ⟨Finset.mem_preimage.mp (Finset.mem_inter.mp hu1).1, ?_⟩⟩
        dsimp only [P₅]
        exact Finset.mem_map.mpr ⟨u1, (Finset.mem_inter.mp hu1).2, rfl⟩
      · refine ⟨Sum.inr w0, Finset.mem_inter.mpr
          ⟨Finset.mem_preimage.mp (Finset.mem_inter.mp hw0).1, ?_⟩⟩
        dsimp only [P₅]
        exact Finset.mem_map.mpr ⟨w0, (Finset.mem_inter.mp hw0).2, rfl⟩
      · refine ⟨Sum.inr w1, Finset.mem_inter.mpr
          ⟨Finset.mem_preimage.mp (Finset.mem_inter.mp hw1).1, ?_⟩⟩
        dsimp only [P₅]
        exact Finset.mem_map.mpr ⟨w1, (Finset.mem_inter.mp hw1).2, rfl⟩
  let ι :=
    ((Fin (oddCoverNumber 4 m₁) ⊕ Fin (oddCoverNumber 4 m₂)) ⊕
      (Fin (oddCoverNumber 3 m₁) ⊕ Fin (oddCoverNumber 3 m₂))) ⊕
      Fin (productBicliqueOddCoverNumber m₁ m₂)
  let P : ι → Fin 4 → Finset V :=
    Sum.elim
      (Sum.elim (Sum.elim P₁ P₂) (Sum.elim P₃ P₄))
      P₅
  have hzero_count :
      ∀ {κ : Type} [Fintype κ] (Q : κ → Fin 4 → Finset V) (e : Finset V),
        (∀ i : κ, e ∉ (completePartiteOfParts (Q i)).edges) →
        #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (Q i)).edges} = 0 := by
    intro κ _ Q e hno
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ ↦ hno i
  have hP_cov : IsCompletePartiteOddCover Finset.univ P (complete 4 V) := by
    refine ⟨?_, ?_⟩
    · rintro (((i | i) | (i | i)) | i) _
      · exact hP₁_disj i
      · exact hP₂_disj i
      · exact hP₃_disj i
      · exact hP₄_disj i
      · exact hP₅_disj i
    · intro e
      have hsplit_card :
          #{idx ∈ Finset.univ | e ∈ (completePartiteOfParts (P idx)).edges} =
            #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₁ i)).edges} +
            #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₂ i)).edges} +
            #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₃ i)).edges} +
            #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₄ i)).edges} +
            #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₅ i)).edges} := by
        simp only [Finset.card_filter, P, ι, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Nat.add_assoc]
        rfl
      rw [hsplit_card]
      by_cases hcard : e.card = 4
      · have hmem_c : e ∈ (complete 4 V).edges := mem_edges_complete.mpr hcard
        simp only [hmem_c, ↓reduceIte]
        have hsum := card_preimage_sum_add e
        set cL := (e.preimage Sum.inl Sum.inl_injective.injOn).card
        set cR := (e.preimage Sum.inr Sum.inr_injective.injOn).card
        have hno1 : cL ≠ 4 → ∀ i, e ∉ (completePartiteOfParts (P₁ i)).edges := fun hne i hm ↦
          hne ((mem_completePartiteOfParts_edges.mp
            ((mem_map_inl_completePartite_edges (m₂ := m₂)
              (hF₁.1 i (Finset.mem_univ i))).mp hm).2).1)
        have hno2 : cR ≠ 4 → ∀ i, e ∉ (completePartiteOfParts (P₂ i)).edges := fun hne i hm ↦
          hne ((mem_completePartiteOfParts_edges.mp
            ((mem_map_inr_completePartite_edges (m₁ := m₁)
              (hF₂.1 i (Finset.mem_univ i))).mp hm).2).1)
        have hno3 : cR ≠ 1 → ∀ i, e ∉ (completePartiteOfParts (P₃ i)).edges := fun hne i hm ↦
          hne ((hP₃_mem i e).mp hm).2.1
        have hno4 : cL ≠ 1 → ∀ i, e ∉ (completePartiteOfParts (P₄ i)).edges := fun hne i hm ↦
          hne ((hP₄_mem i e).mp hm).2.1
        have hno5 : cL ≠ 2 → ∀ i, e ∉ (completePartiteOfParts (P₅ i)).edges := fun hne i hm ↦
          hne ((hP₅_mem i e).mp hm).2.1
        have hcL : cL = 4 ∨ cL = 3 ∨ cL = 2 ∨ cL = 1 ∨ cL = 0 := by omega
        rcases hcL with h4 | h3 | h2 | h1 | h0
        · have hc1 := hP₁_c4 e hcard h4
          rw [hzero_count P₂ e (hno2 (by omega)), hzero_count P₃ e (hno3 (by omega)),
            hzero_count P₄ e (hno4 (by omega)), hzero_count P₅ e (hno5 (by omega))]
          omega
        · have hc3 :
              #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₃ i)).edges} =
                #{i ∈ Finset.univ |
                  e.preimage Sum.inl Sum.inl_injective.injOn ∈
                    (completePartiteOfParts (G₁ i)).edges} := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hP₃_mem]
            exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hcard, by omega, h⟩⟩
          have hG1e := hG₁.2 (e.preimage Sum.inl Sum.inl_injective.injOn)
          have hmem3 : e.preimage Sum.inl Sum.inl_injective.injOn ∈ (complete 3 (Fin m₁)).edges :=
            mem_edges_complete.mpr h3
          simp only [hmem3, ↓reduceIte] at hG1e
          rw [hzero_count P₁ e (hno1 (by omega)), hzero_count P₂ e (hno2 (by omega)),
            hzero_count P₄ e (hno4 (by omega)), hzero_count P₅ e (hno5 (by omega))]
          omega
        · obtain ⟨u₁, u₂, hu12, heL⟩ := Finset.card_eq_two.mp h2
          obtain ⟨w₁, w₂, hw12, heR⟩ := Finset.card_eq_two.mp (by omega : cR = 2)
          have hc5 :
              #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₅ i)).edges} =
                #{i ∈ Finset.univ |
                  ((u₁ ∈ A i ∧ u₂ ∈ B i) ∨ (u₂ ∈ A i ∧ u₁ ∈ B i)) ∧
                  ((w₁ ∈ C i ∧ w₂ ∈ D i) ∨ (w₂ ∈ C i ∧ w₁ ∈ D i))} := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hP₅_mem]
            simp only [hcard, heL, heR, Finset.card_pair hu12, Finset.card_pair hw12, true_and]
            constructor
            · rintro ⟨⟨xA, hxA⟩, ⟨xB, hxB⟩, ⟨yC, hyC⟩, ⟨yD, hyD⟩⟩
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                at hxA hxB hyC hyD
              have hAB := Finset.disjoint_left.mp (hH.1 i (Finset.mem_univ i)).1
              have hCD := Finset.disjoint_left.mp (hH.1 i (Finset.mem_univ i)).2
              rcases hxA with ⟨rfl | rfl, huA⟩ <;> rcases hxB with ⟨rfl | rfl, huB⟩ <;>
                rcases hyC with ⟨rfl | rfl, hwC⟩ <;> rcases hyD with ⟨rfl | rfl, hwD⟩
              all_goals first
                | exact absurd huB (hAB huA)
                | exact absurd hwD (hCD hwC)
                | exact ⟨by simp only [huA, huB, and_true, true_or, or_true],
                    by simp only [hwC, hwD, and_true, true_or, or_true]⟩
            · rintro ⟨(⟨hu1, hu2⟩ | ⟨hu2, hu1⟩), (⟨hw1, hw2⟩ | ⟨hw2, hw1⟩)⟩
              · exact ⟨⟨u₁, Finset.mem_inter.mpr ⟨by simp, hu1⟩⟩,
                  ⟨u₂, Finset.mem_inter.mpr ⟨by simp, hu2⟩⟩,
                  ⟨w₁, Finset.mem_inter.mpr ⟨by simp, hw1⟩⟩,
                  ⟨w₂, Finset.mem_inter.mpr ⟨by simp, hw2⟩⟩⟩
              · exact ⟨⟨u₁, Finset.mem_inter.mpr ⟨by simp, hu1⟩⟩,
                  ⟨u₂, Finset.mem_inter.mpr ⟨by simp, hu2⟩⟩,
                  ⟨w₂, Finset.mem_inter.mpr ⟨by simp, hw2⟩⟩,
                  ⟨w₁, Finset.mem_inter.mpr ⟨by simp, hw1⟩⟩⟩
              · exact ⟨⟨u₂, Finset.mem_inter.mpr ⟨by simp, hu2⟩⟩,
                  ⟨u₁, Finset.mem_inter.mpr ⟨by simp, hu1⟩⟩,
                  ⟨w₁, Finset.mem_inter.mpr ⟨by simp, hw1⟩⟩,
                  ⟨w₂, Finset.mem_inter.mpr ⟨by simp, hw2⟩⟩⟩
              · exact ⟨⟨u₂, Finset.mem_inter.mpr ⟨by simp, hu2⟩⟩,
                  ⟨u₁, Finset.mem_inter.mpr ⟨by simp, hu1⟩⟩,
                  ⟨w₂, Finset.mem_inter.mpr ⟨by simp, hw2⟩⟩,
                  ⟨w₁, Finset.mem_inter.mpr ⟨by simp, hw1⟩⟩⟩
          have hH_odd := hH.2 u₁ u₂ hu12 w₁ w₂ hw12
          rw [hzero_count P₁ e (hno1 (by omega)), hzero_count P₂ e (hno2 (by omega)),
            hzero_count P₃ e (hno3 (by omega)), hzero_count P₄ e (hno4 (by omega))]
          omega
        · have hc4 :
              #{i ∈ Finset.univ | e ∈ (completePartiteOfParts (P₄ i)).edges} =
                #{i ∈ Finset.univ |
                  e.preimage Sum.inr Sum.inr_injective.injOn ∈
                    (completePartiteOfParts (G₂ i)).edges} := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hP₄_mem]
            exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hcard, h1, h⟩⟩
          have hG2e := hG₂.2 (e.preimage Sum.inr Sum.inr_injective.injOn)
          have hmem3 : e.preimage Sum.inr Sum.inr_injective.injOn ∈ (complete 3 (Fin m₂)).edges :=
            mem_edges_complete.mpr (by omega)
          simp only [hmem3, ↓reduceIte] at hG2e
          rw [hzero_count P₁ e (hno1 (by omega)), hzero_count P₂ e (hno2 (by omega)),
            hzero_count P₃ e (hno3 (by omega)), hzero_count P₅ e (hno5 (by omega))]
          omega
        · have hc2 := hP₂_c4 e hcard (by omega)
          rw [hzero_count P₁ e (hno1 (by omega)), hzero_count P₃ e (hno3 (by omega)),
            hzero_count P₄ e (hno4 (by omega)), hzero_count P₅ e (hno5 (by omega))]
          omega
      · have hnot : e ∉ (complete 4 V).edges := by simp [hcard]
        simp only [hnot, ↓reduceIte]
        have hno_card : ∀ {κ : Type} (Q : κ → Fin 4 → Finset V) (i : κ),
            e ∉ (completePartiteOfParts (Q i)).edges := fun Q i hm ↦
          hcard (mem_completePartiteOfParts_edges.mp hm).1
        rw [hzero_count P₁ e (hno_card P₁), hzero_count P₂ e (hno_card P₂),
          hzero_count P₃ e (hno_card P₃), hzero_count P₄ e (hno_card P₄),
          hzero_count P₅ e (hno_card P₅)]
  let eqv := Fintype.equivFin ι
  have hcard_ι : Fintype.card ι =
      oddCoverNumber 4 m₁ + oddCoverNumber 4 m₂ +
        oddCoverNumber 3 m₁ + oddCoverNumber 3 m₂ +
        productBicliqueOddCoverNumber m₁ m₂ := by
    simp [ι, Nat.add_assoc]
  rw [← hcard_ι]
  refine oddCoverNumber_le_of_isCompletePartiteOddCover
    (by simp [V] : Fintype.card V = m₁ + m₂)
    (A := fun idx ↦ P (eqv.symm idx)) ?_
  refine ⟨fun idx _ ↦ hP_cov.1 _ (Finset.mem_univ _), fun e ↦ ?_⟩
  have hcongr :
      #{idx ∈ Finset.univ | e ∈ (completePartiteOfParts (P (eqv.symm idx))).edges} =
        #{idx ∈ Finset.univ | e ∈ (completePartiteOfParts (P idx)).edges} := by
    refine Finset.card_bij (fun idx _ ↦ eqv.symm idx) ?_ ?_ ?_
    · intro idx hidx
      simpa using hidx
    · intro idx₁ idx₂ _ _ h
      exact eqv.symm.injective h
    · intro idx hidx
      refine ⟨eqv idx, ?_, eqv.symm_apply_apply idx⟩
      simpa using hidx
  rw [hcongr]
  exact hP_cov.2 e

end VertexSplitRecurrence

section AsymptoticFourGraph

open TauCeti.UniformHypergraph

/-- Strong-induction bound (`\eqref{eqn_b4}`): there exists `C > 0` such that
`b_4(n) ≤ n^2 / 8 + C * n * log n` for every `n ≥ 2`. -/
theorem oddCoverNumber_four_le_quad_add_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (oddCoverNumber 4 n : ℝ) ≤ (n : ℝ) ^ 2 / 8 + C * (n : ℝ) * Real.log n := by
  refine ⟨10, by norm_num, fun n hn ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 4 with hn4 | hn5
    · have hle_part := oddCoverNumber_le_completePartitePartitionNumber 4 n
      have hpart_le : completePartitePartitionNumber 4 n ≤ 1 := by
        obtain ⟨t, A, hpart⟩ := exists_isCompletePartitePartition_complete 4 n
        rcases le_or_gt n 3 with hn3 | hn4_eq
        · have hemp : (complete 4 (Fin n)).edges = ∅ := by
            ext e
            simp only [mem_edges_complete, Finset.notMem_empty, iff_false]
            intro hc
            have hle := e.card_le_univ
            simp at hle
            omega
          have h0 : completePartitePartitionNumber 4 n = 0 := by
            refine Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ _ from
              ⟨Fin.elim0, fun i _ ↦ Fin.elim0 i, fun e ↦ ?_⟩))
            simp [hemp]
          omega
        · have hn_eq : n = 4 := by omega
          subst hn_eq
          let P : Fin 4 → Finset (Fin 4) := fun j ↦ {j}
          refine Nat.sInf_le (show 1 ∈ _ from ⟨fun _ ↦ P, fun _ _ a b hab ↦ ?_, fun e ↦ ?_⟩)
          · simp [Function.onFun, P, hab]
          · by_cases hc : e.card = 4
            · have he : e = Finset.univ := Finset.eq_univ_of_card e (by simp [hc])
              subst he
              have hm : (Finset.univ : Finset (Fin 4)) ∈ (completePartiteOfParts P).edges := by
                rw [mem_completePartiteOfParts_edges]
                refine ⟨by decide, fun a b hab ↦ ?_, fun j ↦ ⟨j, by simp [P]⟩⟩
                simp [Function.onFun, P, hab]
              simp [hm]
            · have hnot : e ∉ (completePartiteOfParts P).edges :=
                fun h ↦ hc (mem_completePartiteOfParts_edges.mp h).1
              simp [hc, hnot]
      have hb_le_one : (oddCoverNumber 4 n : ℝ) ≤ 1 := by
        exact_mod_cast (hle_part.trans hpart_le)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 8 := by positivity
      nlinarith
    · set m₁ := n / 2
      set m₂ := n - n / 2
      have hm_sum : m₁ + m₂ = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
      have hm₁_ge : 2 ≤ m₁ := by omega
      have hm₂_ge : 2 ≤ m₂ := by omega
      have hm₁_lt : m₁ < n := by omega
      have hm₂_lt : m₂ < n := by omega
      have hrec := oddCoverNumber_four_add_le m₁ m₂
      rw [hm_sum] at hrec
      have ih₁ := ih m₁ hm₁_lt hm₁_ge
      have ih₂ := ih m₂ hm₂_lt hm₂_ge
      have hb3_1 := two_mul_threeUniform_oddCoverNumber_le m₁
      have hb3_2 := two_mul_threeUniform_oddCoverNumber_le m₂
      have hh := four_mul_productBicliqueOddCoverNumber_le m₁ m₂
      have hrec_r :
          (oddCoverNumber 4 n : ℝ) ≤
            (oddCoverNumber 4 m₁ : ℝ) + (oddCoverNumber 4 m₂ : ℝ) +
              (oddCoverNumber 3 m₁ : ℝ) + (oddCoverNumber 3 m₂ : ℝ) +
              (productBicliqueOddCoverNumber m₁ m₂ : ℝ) := by
        exact_mod_cast hrec
      have hb3_1r : (oddCoverNumber 3 m₁ : ℝ) ≤ ((m₁ : ℝ) + 1) / 2 := by
        have : (2 * (oddCoverNumber 3 m₁ : ℝ)) ≤ (m₁ : ℝ) + 1 := by exact_mod_cast hb3_1
        linarith
      have hb3_2r : (oddCoverNumber 3 m₂ : ℝ) ≤ ((m₂ : ℝ) + 1) / 2 := by
        have : (2 * (oddCoverNumber 3 m₂ : ℝ)) ≤ (m₂ : ℝ) + 1 := by exact_mod_cast hb3_2
        linarith
      have hh_r :
          (productBicliqueOddCoverNumber m₁ m₂ : ℝ) ≤
            ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) / 4 := by
        have : 4 * (productBicliqueOddCoverNumber m₁ m₂ : ℝ) ≤
            ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) := by exact_mod_cast hh
        linarith
      have hm_sum_r : (m₁ : ℝ) + (m₂ : ℝ) = (n : ℝ) := by exact_mod_cast hm_sum
      have hm_diff : (m₂ : ℝ) - (m₁ : ℝ) ≤ 1 := by
        have : m₂ ≤ m₁ + 1 := by omega
        have : (m₂ : ℝ) ≤ (m₁ : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hm_nonneg : (0 : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) := by
        have : m₁ ≤ m₂ := by omega
        have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast this
        linarith
      have hquad :
          (m₁ : ℝ) ^ 2 / 8 + (m₂ : ℝ) ^ 2 / 8 + ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) / 4 ≤
            (n : ℝ) ^ 2 / 8 + (n : ℝ) + 9 / 8 := by
        nlinarith [sq_nonneg ((m₂ : ℝ) - (m₁ : ℝ) - 1)]
      have hlog_step : Real.log ((n : ℝ) / 2 + 1 / 2) ≤ Real.log (n : ℝ) - 1 / 3 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hratio : ((n : ℝ) / 2 + 1 / 2) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
          linarith
        have hlog_mono : Real.log ((n : ℝ) / 2 + 1 / 2) ≤ Real.log ((2 / 3 : ℝ) * (n : ℝ)) :=
          Real.log_le_log (by positivity) hratio
        rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at hlog_mono
        have hlog_23 : Real.log (2 / 3 : ℝ) ≤ -(1 / 3 : ℝ) := by
          have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
          linarith
        linarith
      have hm₁_log : Real.log (m₁ : ℝ) ≤ Real.log ((n : ℝ) / 2 + 1 / 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : (2 * m₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
        linarith
      have hm₂_log : Real.log (m₂ : ℝ) ≤ Real.log ((n : ℝ) / 2 + 1 / 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : (2 * m₂ : ℝ) ≤ (n : ℝ) + 1 := by
          have : 2 * m₂ ≤ n + 1 := by omega
          exact_mod_cast this
        linarith
      have hm₁_pos : (0 : ℝ) ≤ (m₁ : ℝ) := by positivity
      have hm₂_pos : (0 : ℝ) ≤ (m₂ : ℝ) := by positivity
      have hlog_sum :
          10 * (m₁ : ℝ) * Real.log m₁ + 10 * (m₂ : ℝ) * Real.log m₂ ≤
            10 * (n : ℝ) * Real.log n - (10 / 3 : ℝ) * (n : ℝ) := by
        have h1 : 10 * (m₁ : ℝ) * Real.log m₁ ≤
            10 * (m₁ : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_left hm₁_log (by positivity)
        have h2 : 10 * (m₂ : ℝ) * Real.log m₂ ≤
            10 * (m₂ : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_left hm₂_log (by positivity)
        have h3 : 10 * (n : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) ≤
            10 * (n : ℝ) * (Real.log (n : ℝ) - 1 / 3) :=
          mul_le_mul_of_nonneg_left hlog_step (by positivity)
        have hlin :
            10 * (m₁ : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) +
              10 * (m₂ : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) =
              10 * (n : ℝ) * Real.log ((n : ℝ) / 2 + 1 / 2) := by
          linear_combination 10 * Real.log ((n : ℝ) / 2 + 1 / 2) * hm_sum_r
        linarith
      have hn5_r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      linarith

/-- **Theorem 7**: `b_4(n) ≤ (1 / 4 + o(1)) * n.choose 2`. -/
theorem oddCoverNumber_four_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (oddCoverNumber 4 n : ℝ) ≤ (1 / 4 + ε) * (Nat.choose n 2 : ℝ) := by
  intro ε hε
  obtain ⟨C, hC_pos, hbound⟩ := oddCoverNumber_four_le_quad_add_log
  obtain ⟨K, hK⟩ := exists_nat_gt ((8 * C + 2) / ε)
  refine ⟨max 4 (K * K + 1), fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by omega
  have h1 := hbound n hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hlog1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have hlog2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      have hsq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt (le_of_lt hn_pos)).symm
      rw [hsq, Real.log_pow]
      norm_num
    linarith
  have hK_sq : (K : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hK2 : (K : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : K * K ≤ n := by omega
      exact_mod_cast (by simpa [sq] using this : (K : ℕ) ^ 2 ≤ n)
    have hsq : (K : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hn_pos)]; exact hK2
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hK_mul : 8 * C + 2 < ε * (K : ℝ) := by
    have := (div_lt_iff₀ hε).mp hK
    linarith
  have hC_sqrt : (2 * C + 1 / 2) * (n : ℝ) * Real.sqrt (n : ℝ) ≤
      ε * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
    have hcoef : 8 * C + 2 ≤ ε * Real.sqrt (n : ℝ) := by nlinarith
    have hmul1 : (8 * C + 2) * Real.sqrt (n : ℝ) ≤ (ε * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg (n : ℝ))
    have hsq_self : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    have hmul2 : (8 * C + 2) * Real.sqrt (n : ℝ) ≤ ε * (n : ℝ) := by
      nlinarith
    have hmul3 : (8 * C + 2) * Real.sqrt (n : ℝ) * (n : ℝ) ≤ (ε * (n : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hmul2 (le_of_lt hn_pos)
    have hn_le_2sub : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
    have hmul4 : (ε * (n : ℝ)) * (n : ℝ) ≤ (ε * (n : ℝ)) * (2 * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hn_le_2sub (by positivity)
    linarith
  have hC_log : C * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * C * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have : C * (n : ℝ) * Real.log (n : ℝ) ≤ C * (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)
    linarith
  have hchoose : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
  have hquad_choose :
      (n : ℝ) ^ 2 / 8 = (1 / 4 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) + (n : ℝ) / 8 := by
    ring
  have hn_le_sqrt : (n : ℝ) / 8 ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h1_le : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hn_pos)]; linarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    nlinarith
  rw [hchoose]
  linarith

/-- Strict separation `b_4(n) < f_4(n)` for all sufficiently large `n`, answering the question of
Buchanan et al. for `r = 4`. -/
theorem oddCoverNumber_four_lt_partitionNumber :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → oddCoverNumber 4 n < completePartitePartitionNumber 4 n := by
  obtain ⟨N₀, hN₀⟩ := oddCoverNumber_four_asymptotic (1 / 24) (by norm_num)
  refine ⟨max N₀ 20, fun n hn ↦ ?_⟩
  have hb := hN₀ n (by omega)
  have hf := alon_fourUniform_partitionNumber_lower n
  have hchoose : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ n by omega)]
    norm_num
  have hf_r : (n : ℝ) * ((n : ℝ) - 3) ≤ 6 * (completePartitePartitionNumber 4 n : ℝ) := by
    have hcast : ((n * (n - 3) : ℕ) : ℝ) ≤ ((6 * completePartitePartitionNumber 4 n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hf
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 3 ≤ n by omega)] at hcast
    push_cast at hcast
    exact hcast
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 20 ≤ n by omega)
  rw [hchoose] at hb
  have hstrict : (oddCoverNumber 4 n : ℝ) < (completePartitePartitionNumber 4 n : ℝ) := by
    nlinarith
  exact_mod_cast hstrict

end AsymptoticFourGraph

end Papers.arxiv_2408_05053
