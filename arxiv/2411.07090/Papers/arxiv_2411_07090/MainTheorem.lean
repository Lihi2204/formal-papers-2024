module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Sijie Ren, Jian Wang, "Positive
   codegree Andr\'{a}sfai--Erd\H{o}s--S\'{o}s theorem for the generalized triangle",
   arXiv:2411.07090, https://arxiv.org/abs/2411.07090. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleDegreeThreshold
public import Papers.arxiv_2411_07090.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Codegree Andrásfai–Erdős–Sós Theorem for the Generalized Triangle

This module formalizes the main theorems, remarks, and corollaries of Liu–Ren–Wang
(`arXiv:2411.07090`, Sections 1 and 2):

1. **Positive codegree Andrásfai–Erdős–Sós theorem for `T_r`** (Theorem 1.2):
   - `Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt`:
     for every `r ≥ 3` and finite vertex type `V` with `(r - 1) * (2 * r + 1) ≤ 2 * |V|`,
     every `T_r`-free `r`-uniform hypergraph `H` on `V` satisfying
     `2 * |V| < (2 * r + 1) * minPosCodegree H` is `r`-partite.
   - `Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt_real`:
     equivalent real-division formulation with `(r - 1) * (2 * r + 1) / 2 ≤ |V|` and
     `2 * |V| / (2 * r + 1) < minPosCodegree H`.
2. **Tightness constructions and Hou et al. consequence** (Remarks after Theorem 1.2):
   - `Papers.arxiv_2411_07090.remark_small_n_clique_plus_isolated` and
     `Papers.arxiv_2411_07090.remark_small_n_sharpness`: optimality of the vertex threshold
     `n ≥ (r - 1)(2r + 1)/2` for all `r + 1 ≤ n < (r - 1)(2r + 1)/2`.
   - `Papers.arxiv_2411_07090.remark_wheelFiveBlowup_sharpness`: optimality of the codegree
     bound `2n / (2r + 1)` via balanced `5`-wheel blowups `W_5^r[2m, ..., 2m, m, ..., m]`.
   - `Papers.arxiv_2411_07090.isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt` and
     `Papers.arxiv_2411_07090.isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt_real`:
     positive answer to the Hou et al. `[HLYZZ22]` question for `r = 3` (`K_4`-free shadow).
3. **Positive codegree Turán number of `T_r`** (Corollary 1.3) and **Minimum-degree theorem
   for `F_5`** (Theorem 1.1):
   - `Papers.arxiv_2411_07090.singlePosCodegreeTuranNumber_genTriangle` and
     `Papers.arxiv_2411_07090.posCodegreeTuranNumber_genTriangle`: `co^+ex(n, T_r) = n / r`.
   - `Papers.arxiv_2411_07090.aes_f5_minDegree` and
     `Papers.arxiv_2411_07090.aes_f5_minDegree_real`
     (restated under standard Lean axioms conditioned on
     `ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis` for the unrefereed
     preprint `arXiv:2410.20832`).
   - `Papers.arxiv_2411_07090.theorem_1_2_joint_nonvacuity`: joint intended-domain
     satisfiability check on `completeRPartite r (r * m)`.

## Main declarations

- `Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt`
- `Papers.arxiv_2411_07090.isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt_real`
- `Papers.arxiv_2411_07090.remark_small_n_sharpness`
- `Papers.arxiv_2411_07090.remark_wheelFiveBlowup_sharpness`
- `Papers.arxiv_2411_07090.isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt`
- `Papers.arxiv_2411_07090.singlePosCodegreeTuranNumber_genTriangle`
- `Papers.arxiv_2411_07090.aes_f5_minDegree`
- `Papers.arxiv_2411_07090.theorem_1_2_joint_nonvacuity`

## Source correspondence

- `CodegreeAES-F5.tex`:
  - Theorem 1.1: `aes_f5_minDegree`, `aes_f5_minDegree_real`.
  - Theorem 1.2:
    `isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt`,
    `isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt_real`.
  - Remarks after Theorem 1.2 (lines 181–236):
    `remark_small_n_clique_plus_isolated`, `remark_small_n_sharpness`,
    `remark_wheelFiveBlowup_sharpness`,
    `isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt`.
  - Corollary 1.3:
    `singlePosCodegreeTuranNumber_genTriangle`, `posCodegreeTuranNumber_genTriangle`.
  - Section 2 Claims: helper lemmas in Section 1 below.

## Formalization Notes

None in Sections 1 and 2 (`Theorem 1.1` takes explicit hypothesis
`ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis` for the unrefereed preprint
`[LRW24]`).
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2411_07090

section ProofOfTheorem12

variable {r : ℕ} {V : Type*} [DecidableEq V]

private def ValidPartFamily (H : UniformHypergraph r V) (n : ℕ)
    (P : Fin r → Finset V) : Prop :=
  Pairwise (Function.onFun Disjoint P) ∧
    (∀ i : Fin r, IsIndepSet H (P i)) ∧
    ∀ i : Fin r, 2 * n < (2 * r + 1) * #(P i)

private lemma exists_validPartFamily (hr : 3 ≤ r) {H : UniformHypergraph r V}
    (hfree : ¬ (genTriangle r).Embeds H) (hcodeg_ge : r ≤ minPosCodegree H)
    {n : ℕ} (hcodeg_gt : 2 * n < (2 * r + 1) * minPosCodegree H)
    {E : Finset V} (hE : E ∈ H.edges) :
    ∃ P : Fin r → Finset V, ValidPartFamily H n P := by
  have hcardE : #E = r := H.edge_card E hE
  let e : Fin r ≃ E := (Equiv.cast (congrArg Fin hcardE.symm)).trans E.equivFin.symm
  let P : Fin r → Finset V := fun i ↦ H.coNeighborhood (E.erase (e i).1)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [Function.onFun, P]
    exact pairwiseDisjoint_coNeighborhood_erase hr hfree hcodeg_ge hE
      (e i).2 (e j).2 (fun hEq ↦ hij (e.injective (Subtype.ext hEq)))
  · intro i
    exact isIndepSet_coNeighborhood_erase hr hfree hcodeg_ge hE (e i).2
  · intro i
    have hmin : minPosCodegree H ≤ #(P i) :=
      minPosCodegree_le_card_coNeighborhood
        (TauCeti.UniformHypergraph.erase_mem_shadow hE (e i).2)
    have hmul : (2 * r + 1) * minPosCodegree H ≤ (2 * r + 1) * #(P i) :=
      Nat.mul_le_mul_left (2 * r + 1) hmin
    omega

private lemma card_compl_biUnion_bound [Fintype V]
    {H : UniformHypergraph r V} {P : Fin r → Finset V}
    (hP : ValidPartFamily H (Fintype.card V) P) :
    (2 * r + 1) * #(univ \ univ.biUnion P) + r ≤ Fintype.card V := by
  rcases hP with ⟨hdisj, _, hsz⟩
  set n := Fintype.card V
  set U := univ.biUnion P
  have hU_sum : #U = ∑ i : Fin r, #(P i) :=
    card_biUnion fun i _ j _ hij ↦ hdisj hij
  have hU_card : #U ≤ n := (card_le_univ U).trans_eq card_univ
  have hU_le : #(univ \ U) + #U = n := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ]
    omega
  have hsum_ge : r * (2 * n + 1) ≤ (2 * r + 1) * #U := by
    calc r * (2 * n + 1)
        = ∑ _i : Fin r, (2 * n + 1) := by rw [sum_const, card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin r, (2 * r + 1) * #(P i) := sum_le_sum fun i _ ↦ hsz i
      _ = (2 * r + 1) * #U := by rw [← mul_sum, hU_sum]
  have htot : (2 * r + 1) * #U + (2 * r + 1) * #(univ \ U) = (2 * r + 1) * n := by
    rw [← mul_add, add_comm #U, hU_le]
  have hexp1 : r * (2 * n + 1) = 2 * r * n + r := by ring
  have hexp2 : (2 * r + 1) * n = 2 * r * n + n := by ring
  nlinarith

private lemma inter_vertexNeighborhood_nonempty_of_max [Fintype V]
    {H : UniformHypergraph r V} {P : Fin r → Finset V}
    (hP : ValidPartFamily H (Fintype.card V) P)
    (hmax : ∀ Q : Fin r → Finset V, ValidPartFamily H (Fintype.card V) Q →
      ∑ i : Fin r, #(Q i) ≤ ∑ i : Fin r, #(P i))
    {v : V} (hvZ : v ∈ univ \ univ.biUnion P) (i₀ : Fin r) :
    (vertexNeighborhood H v ∩ P i₀).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hv_not : ∀ j : Fin r, v ∉ P j := fun j hvj ↦
    (mem_sdiff.mp hvZ).2 (mem_biUnion.mpr ⟨j, mem_univ j, hvj⟩)
  let Q : Fin r → Finset V := Function.update P i₀ (insert v (P i₀))
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    dsimp only [Function.onFun, Q]
    rcases eq_or_ne i₀ i with rfl | hi <;> rcases eq_or_ne i₀ j with rfl | hj
    · exact absurd rfl hij
    · rw [Function.update_self, Function.update_of_ne hj.symm]
      exact disjoint_insert_left.mpr ⟨hv_not j, hP.1 hij⟩
    · rw [Function.update_of_ne hi.symm, Function.update_self]
      exact disjoint_insert_right.mpr ⟨hv_not i, hP.1 hij⟩
    · rw [Function.update_of_ne hi.symm, Function.update_of_ne hj.symm]
      exact hP.1 hij
  have hQ_indep : ∀ i : Fin r, IsIndepSet H (Q i) := by
    intro i
    dsimp only [Q]
    rcases eq_or_ne i₀ i with rfl | hi
    · rw [Function.update_self, isIndepSet_iff_forall_eq]
      intro E hE x hxE y hyE hxQ hyQ
      rcases mem_insert.mp hxQ with rfl | hxP <;> rcases mem_insert.mp hyQ with rfl | hyP
      · rfl
      · have hy_ne : y ≠ x := fun h ↦ hv_not i₀ (h ▸ hyP)
        have hy_nb : y ∈ vertexNeighborhood H x :=
          mem_vertexNeighborhood_iff.mpr ⟨hy_ne, E, hE,
            insert_subset_iff.mpr ⟨hyE, singleton_subset_iff.mpr hxE⟩⟩
        exact absurd (mem_inter.mpr ⟨hy_nb, hyP⟩) (by rw [hemp]; exact notMem_empty y)
      · have hx_ne : x ≠ y := fun h ↦ hv_not i₀ (h ▸ hxP)
        have hx_nb : x ∈ vertexNeighborhood H y :=
          mem_vertexNeighborhood_iff.mpr ⟨hx_ne, E, hE,
            insert_subset_iff.mpr ⟨hxE, singleton_subset_iff.mpr hyE⟩⟩
        exact absurd (mem_inter.mpr ⟨hx_nb, hxP⟩) (by rw [hemp]; exact notMem_empty x)
      · exact (isIndepSet_iff_forall_eq.mp (hP.2.1 i₀)) E hE x hxE y hyE hxP hyP
    · rw [Function.update_of_ne hi.symm]
      exact hP.2.1 i
  have hQ_sz : ∀ i : Fin r, 2 * Fintype.card V < (2 * r + 1) * #(Q i) := by
    intro i
    dsimp only [Q]
    rcases eq_or_ne i₀ i with rfl | hi
    · rw [Function.update_self, card_insert_of_notMem (hv_not i₀)]
      have h1 := hP.2.2 i₀
      have h2 : (2 * r + 1) * #(P i₀) ≤ (2 * r + 1) * (#(P i₀) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    · rw [Function.update_of_ne hi.symm]
      exact hP.2.2 i
  have hle := hmax Q ⟨hQ_disj, hQ_indep, hQ_sz⟩
  have hsum_eq : ∑ i : Fin r, #(Q i) = (∑ i : Fin r, #(P i)) + 1 := by
    have hsplit : ∀ f : Fin r → ℕ,
        ∑ i : Fin r, f i = f i₀ + ∑ i ∈ univ.erase i₀, f i :=
      fun f ↦ (add_sum_erase univ f (mem_univ i₀)).symm
    rw [hsplit (fun i ↦ #(Q i)), hsplit (fun i ↦ #(P i))]
    have hrest : ∑ i ∈ univ.erase i₀, #(Q i) = ∑ i ∈ univ.erase i₀, #(P i) :=
      sum_congr rfl fun i hi ↦ by
        simp only [Q, Function.update_of_ne (mem_erase.mp hi).1]
    rw [hrest]
    simp only [Q, Function.update_self, card_insert_of_notMem (hv_not i₀)]
    omega
  omega

private lemma card_vertexNeighborhood_gt_of_nonempty (hr : 3 ≤ r)
    {H : UniformHypergraph r V} (hfree : ¬ (genTriangle r).Embeds H)
    (hcodeg_ge : r ≤ minPosCodegree H)
    {n : ℕ} (hcodeg_gt : 2 * n < (2 * r + 1) * minPosCodegree H)
    {v : V} (hne : (vertexNeighborhood H v).Nonempty) :
    2 * (r - 1) * n < (2 * r + 1) * #(vertexNeighborhood H v) := by
  obtain ⟨w, hw⟩ := hne
  rcases mem_vertexNeighborhood_iff.mp hw with ⟨_, E, hE, hwvE⟩
  have hvE : v ∈ E := hwvE (mem_insert_of_mem (mem_singleton_self v))
  let E' := E.erase v
  have hE'_card : #E' = r - 1 := by rw [card_erase_of_mem hvE, H.edge_card E hE]
  have hsub : E'.biUnion (fun u ↦ H.coNeighborhood (E.erase u)) ⊆ vertexNeighborhood H v := by
    refine biUnion_subset.mpr fun u hu ↦ ?_
    rcases mem_erase.mp hu with ⟨huv, huE⟩
    exact coNeighborhood_subset_vertexNeighborhood (by omega)
      (TauCeti.UniformHypergraph.erase_mem_shadow hE huE) (mem_erase.mpr ⟨huv.symm, hvE⟩)
  have hdisj : (E' : Set V).PairwiseDisjoint fun u ↦ H.coNeighborhood (E.erase u) :=
    (pairwiseDisjoint_coNeighborhood_erase hr hfree hcodeg_ge hE).subset (erase_subset v E)
  have hle : (r - 1) * minPosCodegree H ≤ #(vertexNeighborhood H v) := by
    calc (r - 1) * minPosCodegree H
        = ∑ _u ∈ E', minPosCodegree H := by rw [sum_const, hE'_card, smul_eq_mul]
      _ ≤ ∑ u ∈ E', #(H.coNeighborhood (E.erase u)) := sum_le_sum fun u hu ↦
          minPosCodegree_le_card_coNeighborhood
            (TauCeti.UniformHypergraph.erase_mem_shadow hE (mem_erase.mp hu).2)
      _ = #(E'.biUnion fun u ↦ H.coNeighborhood (E.erase u)) :=
          (card_biUnion fun u₁ hu₁ u₂ hu₂ hne' ↦ hdisj hu₁ hu₂ hne').symm
      _ ≤ #(vertexNeighborhood H v) := card_le_card hsub
  have hmul : (2 * r + 1) * ((r - 1) * minPosCodegree H) ≤
      (2 * r + 1) * #(vertexNeighborhood H v) := Nat.mul_le_mul_left _ hle
  have hgt' : (r - 1) * (2 * n) < (r - 1) * ((2 * r + 1) * minPosCodegree H) :=
    Nat.mul_lt_mul_of_pos_left hcodeg_gt (by omega)
  have heq1 : (r - 1) * (2 * n) = 2 * (r - 1) * n := by ring
  have heq2 : (r - 1) * ((2 * r + 1) * minPosCodegree H) =
      (2 * r + 1) * ((r - 1) * minPosCodegree H) := by ring
  omega

private def linkPart (H : UniformHypergraph r V) (P : Fin r → Finset V)
    (v : V) (i : Fin r) : Finset (Finset V) :=
  H.shadow.filter fun e ↦ insert v e ∈ H.edges ∧ ∀ j : Fin r, j ≠ i → #(e ∩ P j) = 1

private lemma coNeighborhood_subset_part_union_compl [Fintype V]
    {H : UniformHypergraph r V} {P : Fin r → Finset V}
    (hindep : ∀ k : Fin r, IsIndepSet H (P k)) {v : V} {i : Fin r}
    {e : Finset V} (he : e ∈ linkPart H P v i) :
    H.coNeighborhood e ⊆ P i ∪ (univ \ univ.biUnion P) := by
  intro w hw
  by_cases hwU : w ∈ univ.biUnion P
  · rcases mem_biUnion.mp hwU with ⟨k, _, hwk⟩
    by_cases hki : k = i
    · exact mem_union_left _ (hki ▸ hwk)
    · exfalso
      rcases mem_filter.mp he with ⟨he_sh, _, hparts⟩
      obtain ⟨u, hu⟩ := card_eq_one.mp (hparts k hki)
      rcases mem_inter.mp (hu.symm ▸ mem_singleton_self u) with ⟨hue, huk⟩
      have hw_ins : insert w e ∈ H.edges := mem_coNeighborhood_iff.mp hw
      have hwu : w = u := (isIndepSet_iff_forall_eq.mp (hindep k))
        (insert w e) hw_ins w (mem_insert_self w e) u (mem_insert_of_mem hue) hwk huk
      have hpos : 0 < #e := by
        rw [card_pos]
        exact ⟨u, hue⟩
      have hr1 : 1 ≤ r := by
        have := card_eq_of_mem_iterShadow (iterShadow_one H ▸ he_sh)
        omega
      exact notMem_coNeighborhood_of_card hr1
        (card_eq_of_mem_iterShadow (iterShadow_one H ▸ he_sh)) hw (hwu ▸ hue)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hwU⟩)

private lemma linkPart_nonempty_unique [Fintype V] (hr : 3 ≤ r)
    {H : UniformHypergraph r V} (hfree : ¬ (genTriangle r).Embeds H)
    (hcodeg_ge : r ≤ minPosCodegree H) {P : Fin r → Finset V}
    (hP : ValidPartFamily H (Fintype.card V) P)
    {v : V} (hZ_bound : (2 * r + 1) * #(univ \ univ.biUnion P) + r ≤ Fintype.card V)
    (hR_gt : 2 * (r - 1) * Fintype.card V < (2 * r + 1) * #(vertexNeighborhood H v))
    (hcodeg_gt : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H)
    {i₁ i₂ : Fin r} (h1 : (linkPart H P v i₁).Nonempty)
    (h2 : (linkPart H P v i₂).Nonempty) : i₁ = i₂ := by
  by_contra hi12
  obtain ⟨e₁, he₁⟩ := h1
  obtain ⟨e₂, he₂⟩ := h2
  rcases mem_filter.mp he₁ with ⟨he₁_sh, hE₁, _⟩
  rcases mem_filter.mp he₂ with ⟨he₂_sh, hE₂, _⟩
  have he₁_card : #e₁ = r - 1 := card_eq_of_mem_iterShadow (iterShadow_one H ▸ he₁_sh)
  have he₂_card : #e₂ = r - 1 := card_eq_of_mem_iterShadow (iterShadow_one H ▸ he₂_sh)
  have hv_not₁ : v ∉ e₁ := fun hv ↦ by
    have := H.edge_card (insert v e₁) hE₁
    rw [insert_eq_of_mem hv, he₁_card] at this
    omega
  have hv_not₂ : v ∉ e₂ := fun hv ↦ by
    have := H.edge_card (insert v e₂) hE₂
    rw [insert_eq_of_mem hv, he₂_card] at this
    omega
  have hdisj1 : Disjoint (H.coNeighborhood e₁) (vertexNeighborhood H v) := by
    have her : (insert v e₁).erase v = e₁ := erase_insert hv_not₁
    rw [← her]
    exact disjoint_coNeighborhood_erase_vertexNeighborhood hr hfree hcodeg_ge
      hE₁ (mem_insert_self v e₁)
  have hdisj2 : Disjoint (H.coNeighborhood e₂) (vertexNeighborhood H v) := by
    have her : (insert v e₂).erase v = e₂ := erase_insert hv_not₂
    rw [← her]
    exact disjoint_coNeighborhood_erase_vertexNeighborhood hr hfree hcodeg_ge
      hE₂ (mem_insert_self v e₂)
  set Z := univ \ univ.biUnion P
  have hsub1 : H.coNeighborhood e₁ ⊆ P i₁ ∪ Z :=
    coNeighborhood_subset_part_union_compl hP.2.1 he₁
  have hsub2 : H.coNeighborhood e₂ ⊆ P i₂ ∪ Z :=
    coNeighborhood_subset_part_union_compl hP.2.1 he₂
  have hinter_sub : H.coNeighborhood e₁ ∩ H.coNeighborhood e₂ ⊆ Z := fun w hw ↦ by
    rcases mem_inter.mp hw with ⟨hw1, hw2⟩
    rcases mem_union.mp (hsub1 hw1) with hwP1 | hwZ
    · rcases mem_union.mp (hsub2 hw2) with hwP2 | hwZ
      · exact absurd hwP2 (Finset.disjoint_left.mp (hP.1 hi12) hwP1)
      · exact hwZ
    · exact hwZ
  have hinter_le : #(H.coNeighborhood e₁ ∩ H.coNeighborhood e₂) ≤ #Z :=
    card_le_card hinter_sub
  have hR_disj : Disjoint (vertexNeighborhood H v)
      (H.coNeighborhood e₁ ∪ H.coNeighborhood e₂) :=
    disjoint_union_right.mpr ⟨hdisj1.symm, hdisj2.symm⟩
  have hunion_le : #(vertexNeighborhood H v) +
      #(H.coNeighborhood e₁ ∪ H.coNeighborhood e₂) ≤ Fintype.card V := by
    rw [← card_union_of_disjoint hR_disj]
    exact (card_le_card (subset_univ _)).trans_eq card_univ
  have hadd_card : #(H.coNeighborhood e₁ ∪ H.coNeighborhood e₂) +
      #(H.coNeighborhood e₁ ∩ H.coNeighborhood e₂) =
      #(H.coNeighborhood e₁) + #(H.coNeighborhood e₂) :=
    card_union_add_card_inter _ _
  have hsum_le : #(vertexNeighborhood H v) + #(H.coNeighborhood e₁) +
      #(H.coNeighborhood e₂) ≤ Fintype.card V + #Z := by
    omega
  have hc1 : 2 * Fintype.card V < (2 * r + 1) * #(H.coNeighborhood e₁) :=
    lt_of_lt_of_le hcodeg_gt
      (Nat.mul_le_mul_left _ (minPosCodegree_le_card_coNeighborhood he₁_sh))
  have hc2 : 2 * Fintype.card V < (2 * r + 1) * #(H.coNeighborhood e₂) :=
    lt_of_lt_of_le hcodeg_gt
      (Nat.mul_le_mul_left _ (minPosCodegree_le_card_coNeighborhood he₂_sh))
  have hmul_le : (2 * r + 1) * (#(vertexNeighborhood H v) +
      #(H.coNeighborhood e₁) + #(H.coNeighborhood e₂)) ≤
      (2 * r + 1) * (Fintype.card V + #Z) :=
    Nat.mul_le_mul_left _ hsum_le
  have hexp : 2 * (r - 1) * Fintype.card V + 2 * Fintype.card V + 2 * Fintype.card V =
      (2 * r + 2) * Fintype.card V := by
    have : (r - 1) + 1 + 1 = r + 1 := by omega
    nlinarith
  have hcontra : Fintype.card V + 3 ≤ (2 * r + 1) * #Z := by
    nlinarith
  omega

private lemma exists_edge_linkPart_absurd [Fintype V] (hr : 3 ≤ r)
    {H : UniformHypergraph r V} {P : Fin r → Finset V}
    (hP : ValidPartFamily H (Fintype.card V) P)
    {v : V} (hvZ : v ∈ univ \ univ.biUnion P)
    (hZ_bound : (2 * r + 1) * #(univ \ univ.biUnion P) + r ≤ Fintype.card V)
    (hcodeg_gt : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H)
    {i₀ : Fin r} (hN_ne : (vertexNeighborhood H v ∩ P i₀).Nonempty)
    (hL_empty : ∀ j : Fin r, j ≠ i₀ → linkPart H P v j = ∅) : False := by
  obtain ⟨v₀, hv₀⟩ := hN_ne
  rcases mem_inter.mp hv₀ with ⟨hv₀_nb, hv₀_P⟩
  rcases mem_vertexNeighborhood_iff.mp hv₀_nb with ⟨hv₀v, E₀, hE₀, hv₀vE₀⟩
  let cand : Finset (Finset V) := H.edges.filter fun E ↦ ({v₀, v} : Finset V) ⊆ E
  have hcand_ne : cand.Nonempty := ⟨E₀, mem_filter.mpr ⟨hE₀, hv₀vE₀⟩⟩
  let score : Finset V → ℕ := fun E ↦
    #((univ.erase i₀).filter fun j ↦ (E ∩ P j).Nonempty)
  obtain ⟨E, hE_cand, hE_max⟩ := exists_max_image cand score hcand_ne
  rcases mem_filter.mp hE_cand with ⟨hE, hvv₀E⟩
  have hv₀E : v₀ ∈ E := hvv₀E (mem_insert_self v₀ {v})
  have hvE : v ∈ E := hvv₀E (mem_insert_of_mem (mem_singleton_self v))
  let J : Finset (Fin r) := (univ.erase i₀).filter fun j ↦ (E ∩ P j).Nonempty
  have hv_notP : ∀ k : Fin r, v ∉ P k := fun k hvk ↦
    (mem_sdiff.mp hvZ).2 (mem_biUnion.mpr ⟨k, mem_univ k, hvk⟩)
  have hJ_card_le : #J ≤ r - 2 := by
    have hdisj_fam : (J : Set (Fin r)).PairwiseDisjoint fun j ↦ E ∩ P j := by
      intro j₁ _ j₂ _ hj12
      exact Disjoint.mono inter_subset_right inter_subset_right (hP.1 hj12)
    have hbi_sub : J.biUnion (fun j ↦ E ∩ P j) ⊆ (E.erase v).erase v₀ := by
      intro x hx
      rcases mem_biUnion.mp hx with ⟨j, hjJ, hxEj⟩
      rcases mem_inter.mp hxEj with ⟨hxE, hxPj⟩
      have hji₀ : j ≠ i₀ := (mem_erase.mp (mem_filter.mp hjJ).1).1
      have hxv₀ : x ≠ v₀ := fun h ↦
        Finset.disjoint_left.mp (hP.1 hji₀) hxPj (h ▸ hv₀_P)
      have hxv : x ≠ v := fun h ↦ hv_notP j (h ▸ hxPj)
      exact mem_erase.mpr ⟨hxv₀, mem_erase.mpr ⟨hxv, hxE⟩⟩
    have hsum_eq : #J = #(J.biUnion fun j ↦ E ∩ P j) := by
      rw [card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj_fam hj₁ hj₂ hne]
      have hsum1 : ∑ j ∈ J, #(E ∩ P j) = ∑ _j ∈ J, 1 := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hne : (E ∩ P j).Nonempty := (mem_filter.mp hj).2
        have hle1 : #(E ∩ P j) ≤ 1 := hP.2.1 j E hE
        have hpos : 0 < #(E ∩ P j) := card_pos.mpr hne
        omega
      rw [hsum1, sum_const, smul_eq_mul, mul_one]
    have her_card : #((E.erase v).erase v₀) = r - 2 := by
      have hv₀_er : v₀ ∈ E.erase v := mem_erase.mpr ⟨hv₀v, hv₀E⟩
      rw [card_erase_of_mem hv₀_er, card_erase_of_mem hvE, H.edge_card E hE]
      omega
    exact (hsum_eq.trans_le (card_le_card hbi_sub)).trans_eq her_card
  by_cases hJ_eq : #J = r - 2
  · have hdiff_pos : 0 < #((univ.erase i₀) \ J) := by
      rw [card_sdiff_of_subset (filter_subset _ _), card_erase_of_mem (mem_univ i₀),
        card_fin, hJ_eq]
      omega
    obtain ⟨j_star, hj_star⟩ := card_pos.mp hdiff_pos
    rcases mem_sdiff.mp hj_star with ⟨hj_star_er, hj_star_notJ⟩
    have hj_star_ne : j_star ≠ i₀ := (mem_erase.mp hj_star_er).1
    have hJ_insert : insert j_star J = univ.erase i₀ := by
      refine eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hj_star_er, filter_subset _ _⟩) ?_
      rw [card_insert_of_notMem hj_star_notJ, card_erase_of_mem (mem_univ i₀),
        card_fin, hJ_eq]
      omega
    have he_mem_link : E.erase v ∈ linkPart H P v j_star := by
      refine mem_filter.mpr ⟨TauCeti.UniformHypergraph.erase_mem_shadow hE hvE,
        (insert_erase hvE).symm ▸ hE, fun k hk ↦ ?_⟩
      have hinter_eq : (E.erase v) ∩ P k = E ∩ P k := by
        ext z
        simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hzE⟩, hzP⟩ ↦ ⟨hzE, hzP⟩,
          fun ⟨hzE, hzP⟩ ↦ ⟨⟨fun h ↦ hv_notP k (h ▸ hzP), hzE⟩, hzP⟩⟩
      rw [hinter_eq]
      have hle1 : #(E ∩ P k) ≤ 1 := hP.2.1 k E hE
      have hne_k : (E ∩ P k).Nonempty := by
        rcases eq_or_ne k i₀ with rfl | hki₀
        · exact ⟨v₀, mem_inter.mpr ⟨hv₀E, hv₀_P⟩⟩
        · have hk_er : k ∈ univ.erase i₀ := mem_erase.mpr ⟨hki₀, mem_univ k⟩
          rw [← hJ_insert, mem_insert] at hk_er
          exact (mem_filter.mp (hk_er.resolve_left hk)).2
      have hpos : 0 < #(E ∩ P k) := card_pos.mpr hne_k
      omega
    have hemp := hL_empty j_star hj_star_ne
    rw [hemp] at he_mem_link
    exact notMem_empty _ he_mem_link
  · have hJ_le3 : #J ≤ r - 3 := by omega
    let B : Finset V := {v₀, v} ∪ J.biUnion (fun j ↦ E ∩ P j)
    have hB_card : #B ≤ r - 1 := by
      have hpair2 : #({v₀, v} : Finset V) ≤ 2 := (card_insert_le v₀ {v}).trans (by simp)
      calc #B
          ≤ #({v₀, v} : Finset V) + #(J.biUnion fun j ↦ E ∩ P j) := card_union_le _ _
        _ ≤ 2 + ∑ j ∈ J, #(E ∩ P j) := Nat.add_le_add hpair2 card_biUnion_le
        _ ≤ 2 + ∑ _j ∈ J, 1 := Nat.add_le_add_left (sum_le_sum fun j _ ↦ hP.2.1 j E hE) 2
        _ = 2 + #J := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ r - 1 := by omega
    have hdiff_pos : 0 < #(E \ B) := by
      have hsub : E ∩ B ⊆ B := inter_subset_right
      have h1 := card_sdiff_add_card_inter E B
      have h2 := card_le_card hsub
      rw [H.edge_card E hE] at h1
      omega
    obtain ⟨u, hu⟩ := card_pos.mp hdiff_pos
    rcases mem_sdiff.mp hu with ⟨huE, huB⟩
    have huv₀ : u ≠ v₀ := fun h ↦ huB (mem_union_left _ (h ▸ mem_insert_self v₀ {v}))
    have huv : u ≠ v := fun h ↦
      huB (mem_union_left _ (mem_insert_of_mem (h ▸ mem_singleton_self v)))
    have huJ : ∀ j ∈ J, u ∉ P j := fun j hj huP ↦
      huB (mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨huE, huP⟩⟩))
    let e' := E.erase u
    have he'_sh : e' ∈ H.shadow := TauCeti.UniformHypergraph.erase_mem_shadow hE huE
    have hZ_lt : #(univ \ univ.biUnion P) < #(H.coNeighborhood e') := by
      have hmin : minPosCodegree H ≤ #(H.coNeighborhood e') :=
        minPosCodegree_le_card_coNeighborhood he'_sh
      have h1 : (2 * r + 1) * #(univ \ univ.biUnion P) < (2 * r + 1) * #(H.coNeighborhood e') :=
        by nlinarith
      exact Nat.lt_of_mul_lt_mul_left h1
    obtain ⟨w, hw_co, hw_notZ⟩ := not_subset.mp
      (fun hsub ↦ absurd (card_le_card hsub) (not_le_of_gt hZ_lt))
    have hw_not_e' : w ∉ e' := notMem_coNeighborhood_of_card (by omega)
      (by rw [card_erase_of_mem huE, H.edge_card E hE]) hw_co
    have hwU : w ∈ univ.biUnion P := by
      by_contra h
      exact hw_notZ (mem_sdiff.mpr ⟨mem_univ w, h⟩)
    obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwU
    let E_hat := insert w e'
    have hE_hat : E_hat ∈ H.edges := mem_coNeighborhood_iff.mp hw_co
    have hv₀_e' : v₀ ∈ e' := mem_erase.mpr ⟨huv₀.symm, hv₀E⟩
    have hv_e' : v ∈ e' := mem_erase.mpr ⟨huv.symm, hvE⟩
    have hE_hat_cand : E_hat ∈ cand := mem_filter.mpr ⟨hE_hat, insert_subset_iff.mpr
      ⟨mem_insert_of_mem hv₀_e', singleton_subset_iff.mpr (mem_insert_of_mem hv_e')⟩⟩
    have hki₀ : k ≠ i₀ := fun hk_eq ↦ by
      rw [hk_eq] at hwk
      have hwv₀ : w ≠ v₀ := fun h ↦ hw_not_e' (h ▸ hv₀_e')
      exact hwv₀ ((isIndepSet_iff_forall_eq.mp (hP.2.1 i₀)) E_hat hE_hat
        w (mem_insert_self w e') v₀ (mem_insert_of_mem hv₀_e') hwk hv₀_P)
    have hkJ : k ∉ J := fun hk ↦ by
      obtain ⟨z, hz⟩ := (mem_filter.mp hk).2
      rcases mem_inter.mp hz with ⟨hzE, hzP⟩
      have hzu : z ≠ u := fun h ↦ huJ k hk (h ▸ hzP)
      have hz_e' : z ∈ e' := mem_erase.mpr ⟨hzu, hzE⟩
      have hwz : w ≠ z := fun h ↦ hw_not_e' (h ▸ hz_e')
      exact hwz ((isIndepSet_iff_forall_eq.mp (hP.2.1 k)) E_hat hE_hat
        w (mem_insert_self w e') z (mem_insert_of_mem hz_e') hwk hzP)
    have hJ_sub_hat : insert k J ⊆ (univ.erase i₀).filter fun j ↦ (E_hat ∩ P j).Nonempty := by
      intro j hj
      rw [mem_insert] at hj
      rcases eq_or_ne j k with rfl | hjk
      · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hki₀, mem_univ j⟩,
          ⟨w, mem_inter.mpr ⟨mem_insert_self w e', hwk⟩⟩⟩
      · have hj' : j ∈ J := hj.resolve_left hjk
        obtain ⟨z, hz⟩ := (mem_filter.mp hj').2
        rcases mem_inter.mp hz with ⟨hzE, hzP⟩
        have hzu : z ≠ u := fun h ↦ huJ j hj' (h ▸ hzP)
        exact mem_filter.mpr ⟨(mem_filter.mp hj').1,
          ⟨z, mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hzu, hzE⟩), hzP⟩⟩⟩
    have hlt_score : score E < score E_hat := by
      calc score E
          = #J := rfl
        _ < #(insert k J) := by rw [card_insert_of_notMem hkJ]; exact Nat.lt_succ_self #J
        _ ≤ score E_hat := card_le_card hJ_sub_hat
    exact absurd (hE_max E_hat hE_hat_cand) (not_le_of_gt hlt_score)

end ProofOfTheorem12

/-- For every integer `r ≥ 3` and every finite vertex type `V` with
`(r - 1) * (2 * r + 1) ≤ 2 * Fintype.card V`, every `T_r`-free `r`-uniform hypergraph `H` on `V`
satisfying `2 * Fintype.card V < (2 * r + 1) * minPosCodegree H` is `r`-partite. -/
theorem isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt
    {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (hn : (r - 1) * (2 * r + 1) ≤ 2 * Fintype.card V)
    (H : UniformHypergraph r V)
    (hfree : ¬ (genTriangle r).Embeds H)
    (hcodeg : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H) :
    H.IsRPartite := by
  classical
  by_cases hedge : H.edges.Nonempty
  · obtain ⟨E₀, hE₀⟩ := hedge
    have hcodeg_ge : r ≤ minPosCodegree H := by
      have hmul : (r - 1) * (2 * r + 1) < minPosCodegree H * (2 * r + 1) := by
        rw [Nat.mul_comm (minPosCodegree H) (2 * r + 1)]
        exact lt_of_le_of_lt hn hcodeg
      have hlt : r - 1 < minPosCodegree H := Nat.lt_of_mul_lt_mul_right hmul
      omega
    obtain ⟨P₀, hP₀⟩ := exists_validPartFamily hr hfree hcodeg_ge hcodeg hE₀
    let validFinset : Finset (Fin r → Finset V) :=
      univ.filter fun P ↦ ValidPartFamily H (Fintype.card V) P
    obtain ⟨P, hP_mem, hP_max⟩ := exists_max_image validFinset
      (fun P ↦ ∑ i : Fin r, #(P i)) ⟨P₀, mem_filter.mpr ⟨mem_univ P₀, hP₀⟩⟩
    have hP : ValidPartFamily H (Fintype.card V) P := (mem_filter.mp hP_mem).2
    have hP_max' : ∀ Q : Fin r → Finset V, ValidPartFamily H (Fintype.card V) Q →
        ∑ i : Fin r, #(Q i) ≤ ∑ i : Fin r, #(P i) :=
      fun Q hQ ↦ hP_max Q (mem_filter.mpr ⟨mem_univ Q, hQ⟩)
    by_cases hcov : ∀ v : V, ∃ i : Fin r, v ∈ P i
    · refine isRPartite_of_pairwise_disjoint_nonempty_inter (by omega) hP.1 fun E hE i ↦ ?_
      have hE_sub : E ⊆ univ.biUnion P := fun v _ ↦ by
        obtain ⟨j, hvj⟩ := hcov v
        exact mem_biUnion.mpr ⟨j, mem_univ j, hvj⟩
      have hsum_eq : #E = ∑ j : Fin r, #(E ∩ P j) := by
        calc #E
            = #(E ∩ univ.biUnion P) := by rw [inter_eq_left.mpr hE_sub]
          _ = #(univ.biUnion fun j : Fin r ↦ E ∩ P j) := by rw [inter_biUnion]
          _ = ∑ j : Fin r, #(E ∩ P j) := card_biUnion fun j₁ _ j₂ _ hne ↦
              Disjoint.mono inter_subset_right inter_subset_right (hP.1 hne)
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hcard0 : #(E ∩ P i) = 0 := by rw [hemp, card_empty]
      have hsum_lt : ∑ j : Fin r, #(E ∩ P j) < r := by
        rw [← add_sum_erase univ (fun j ↦ #(E ∩ P j)) (mem_univ i), hcard0, zero_add]
        calc ∑ j ∈ univ.erase i, #(E ∩ P j)
            ≤ ∑ _j ∈ univ.erase i, 1 := sum_le_sum fun j _ ↦ hP.2.1 j E hE
          _ = #(univ.erase i) := by rw [sum_const, smul_eq_mul, mul_one]
          _ = r - 1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
          _ < r := by omega
      have hEr := H.edge_card E hE
      omega
    · exfalso
      push Not at hcov
      obtain ⟨v, hv⟩ := hcov
      have hvZ : v ∈ univ \ univ.biUnion P := mem_sdiff.mpr ⟨mem_univ v, fun h ↦ by
        rcases mem_biUnion.mp h with ⟨j, _, hvj⟩
        exact hv j hvj⟩
      have hZ_bound := card_compl_biUnion_bound hP
      have hN_ne : ∀ j : Fin r, (vertexNeighborhood H v ∩ P j).Nonempty :=
        inter_vertexNeighborhood_nonempty_of_max hP hP_max' hvZ
      have hR_ne : (vertexNeighborhood H v).Nonempty := by
        obtain ⟨w, hw⟩ := hN_ne ⟨0, by omega⟩
        exact ⟨w, (mem_inter.mp hw).1⟩
      have hR_gt := card_vertexNeighborhood_gt_of_nonempty hr hfree hcodeg_ge hcodeg hR_ne
      have huniq : ∀ i₁ i₂ : Fin r, (linkPart H P v i₁).Nonempty →
          (linkPart H P v i₂).Nonempty → i₁ = i₂ := fun i₁ i₂ h1 h2 ↦
        linkPart_nonempty_unique hr hfree hcodeg_ge hP hZ_bound hR_gt hcodeg h1 h2
      have hex_empty : ∃ i₀ : Fin r, ∀ j : Fin r, j ≠ i₀ → linkPart H P v j = ∅ := by
        by_cases hex : ∃ i₀ : Fin r, (linkPart H P v i₀).Nonempty
        · obtain ⟨i₀, hi₀⟩ := hex
          refine ⟨i₀, fun j hji₀ ↦ ?_⟩
          by_contra hne
          exact hji₀ (huniq j i₀ (nonempty_iff_ne_empty.mpr hne) hi₀)
        · push Not at hex
          exact ⟨⟨0, by omega⟩, fun j _ ↦ hex j⟩
      obtain ⟨i₀, hL_empty⟩ := hex_empty
      exact exists_edge_linkPart_absurd hr hP hvZ hZ_bound hcodeg (hN_ne i₀) hL_empty
  · rw [not_nonempty_iff_eq_empty] at hedge
    have hempty : H = empty r V := by
      ext e
      simp [hedge]
    rw [hempty]
    exact isRPartite_empty r (by omega) V

/-- Real-division form: for every integer `r ≥ 3` and every finite vertex type `V` with
`((r - 1 : ℝ) * (2 * r + 1 : ℝ)) / 2 ≤ (Fintype.card V : ℝ)`, every `T_r`-free `r`-uniform
hypergraph `H` on `V` satisfying
`(2 * (Fintype.card V : ℝ)) / (2 * r + 1 : ℝ) < (minPosCodegree H : ℝ)` is `r`-partite. -/
theorem isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt_real
    {r : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    (hn : ((r - 1 : ℝ) * (2 * r + 1 : ℝ)) / 2 ≤ (Fintype.card V : ℝ))
    (H : UniformHypergraph r V)
    (hfree : ¬ (genTriangle r).Embeds H)
    (hcodeg : (2 * (Fintype.card V : ℝ)) / (2 * r + 1 : ℝ) < (minPosCodegree H : ℝ)) :
    H.IsRPartite := by
  have hn_nat : (r - 1) * (2 * r + 1) ≤ 2 * Fintype.card V := by
    have h1 : ((r - 1 : ℝ) * (2 * r + 1 : ℝ)) ≤ 2 * (Fintype.card V : ℝ) := by linarith
    refine Nat.cast_le (α := ℝ).mp ?_
    push_cast [show 1 ≤ r by omega]
    exact h1
  have hcodeg_nat : 2 * Fintype.card V < (2 * r + 1) * minPosCodegree H := by
    have hpos : (0 : ℝ) < (2 * r + 1 : ℝ) := by positivity
    rw [div_lt_iff₀ hpos] at hcodeg
    refine Nat.cast_lt (α := ℝ).mp ?_
    push_cast
    linarith only [hcodeg]
  exact isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt hr hn_nat H hfree hcodeg_nat

section RemarksAndCorollaries

/-- The `r`-uniform hypergraph `K_{2r-2}^{(r)} ⊔ \overline{K_{n - (2r-2)}}` on `Fin n`, whose
hyperedges are all `r`-element subsets of `{0, ..., 2r - 3}`. -/
def smallOrderCounterexample (r n : ℕ) : UniformHypergraph r (Fin n) where
  edges := (univ.powersetCard r).filter fun e : Finset (Fin n) ↦ ∀ v ∈ e, v.1 < 2 * r - 2
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `(smallOrderCounterexample r n).edges`. -/
lemma smallOrderCounterexample_edges_def (r n : ℕ) :
    (smallOrderCounterexample r n).edges =
      (univ.powersetCard r).filter fun e : Finset (Fin n) ↦ ∀ v ∈ e, v.1 < 2 * r - 2 := rfl

/-- Membership characterization for hyperedges of `smallOrderCounterexample r n`. -/
@[simp, grind =] lemma mem_edges_smallOrderCounterexample_iff {r n : ℕ}
    {e : Finset (Fin n)} :
    e ∈ (smallOrderCounterexample r n).edges ↔ #e = r ∧ ∀ v ∈ e, v.1 < 2 * r - 2 := by
  simp [smallOrderCounterexample, mem_powersetCard]

/-- For `3 ≤ r` and `2 * r - 2 ≤ n` with `2 * n < (r - 1) * (2 * r + 1)`, the `r`-graph
`smallOrderCounterexample r n` is `T_r`-free, satisfies `minPosCodegree H = r - 1` (hence
`2 * n < (2 * r + 1) * minPosCodegree H`), and is not `r`-partite. -/
theorem remark_small_n_clique_plus_isolated {r n : ℕ} (hr : 3 ≤ r) (hlo : 2 * r - 2 ≤ n)
    (hhi : 2 * n < (r - 1) * (2 * r + 1)) :
    let H := smallOrderCounterexample r n
    ¬ (genTriangle r).Embeds H ∧
      minPosCodegree H = r - 1 ∧
      2 * n < (2 * r + 1) * minPosCodegree H ∧
      ¬ H.IsRPartite := by
  intro H
  let U : Finset (Fin n) := univ.filter fun v : Fin n ↦ v.1 < 2 * r - 2
  have hU_card : #U = 2 * r - 2 := by
    refine Eq.trans ?_ (card_range (2 * r - 2))
    refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ mem_range.mpr (mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
  have hfree : ¬ (genTriangle r).Embeds H := by
    rw [embeds_genTriangle_iff (by omega) H]
    rintro ⟨S, x, y, T, hS, hT, hxS, hyS, hxy, hST, hxT, hyT, h1, h2, h3⟩
    have hsub : insert x (insert y (S ∪ T)) ⊆ U := by
      intro z hz
      refine mem_filter.mpr ⟨mem_univ z, ?_⟩
      simp only [mem_insert, mem_union] at hz
      rcases hz with rfl | rfl | hzS | hzT
      · exact (mem_edges_smallOrderCounterexample_iff.mp h1).2 z (mem_insert_self z S)
      · exact (mem_edges_smallOrderCounterexample_iff.mp h2).2 z (mem_insert_self z S)
      · exact (mem_edges_smallOrderCounterexample_iff.mp h1).2 z (mem_insert_of_mem hzS)
      · exact (mem_edges_smallOrderCounterexample_iff.mp h3).2 z
          (mem_insert_of_mem (mem_insert_of_mem hzT))
    have hx_not : x ∉ insert y (S ∪ T) := fun h ↦ by
      simp only [mem_insert, mem_union] at h
      rcases h with rfl | h | h <;> contradiction
    have hy_not : y ∉ S ∪ T := fun h ↦ (mem_union.mp h).elim hyS hyT
    have hcard_le := card_le_card hsub
    rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not,
      card_union_of_disjoint hST, hS, hT, hU_card] at hcard_le
    omega
  have hcodeg : minPosCodegree H = r - 1 := by
    obtain ⟨E₀, hE₀U, hE₀card⟩ := exists_subset_card_eq (s := U) (n := r) (by omega)
    have hE₀ : E₀ ∈ H.edges := mem_edges_smallOrderCounterexample_iff.mpr
      ⟨hE₀card, fun v hv ↦ (mem_filter.mp (hE₀U hv)).2⟩
    obtain ⟨v₀, hv₀⟩ := card_pos.mp (by rw [hE₀card]; omega : 0 < #E₀)
    have hsh_ne : H.shadow.Nonempty :=
      ⟨E₀.erase v₀, TauCeti.UniformHypergraph.erase_mem_shadow hE₀ hv₀⟩
    have hco_all : ∀ e ∈ H.shadow, #(H.coNeighborhood e) = r - 1 := fun e he ↦ by
      rcases mem_shadow_iff_exists_erase.mp he with ⟨E, hE, u, huE, rfl⟩
      rcases mem_edges_smallOrderCounterexample_iff.mp hE with ⟨hEcard, hEU⟩
      have her_sub : E.erase u ⊆ U := fun z hz ↦
        mem_filter.mpr ⟨mem_univ z, hEU z (mem_erase.mp hz).2⟩
      have her_card : #(E.erase u) = r - 1 := by rw [card_erase_of_mem huE, hEcard]
      have hco_eq : H.coNeighborhood (E.erase u) = U \ (E.erase u) := by
        ext w
        rw [mem_coNeighborhood_iff, mem_edges_smallOrderCounterexample_iff, mem_sdiff, mem_filter]
        constructor
        · rintro ⟨hcard_ins, hsub_ins⟩
          have hw_not : w ∉ E.erase u := fun hw ↦ by
            rw [insert_eq_of_mem hw, her_card] at hcard_ins
            omega
          exact ⟨⟨mem_univ w, hsub_ins w (mem_insert_self w _)⟩, hw_not⟩
        · rintro ⟨⟨_, hwU⟩, hw_not⟩
          refine ⟨by rw [card_insert_of_notMem hw_not, her_card]; omega, fun z hz ↦ ?_⟩
          rcases mem_insert.mp hz with rfl | hz
          · exact hwU
          · exact hEU z (mem_erase.mp hz).2
      rw [hco_eq, card_sdiff_of_subset her_sub, hU_card, her_card]
      omega
    rw [minPosCodegree_eq_iff hsh_ne]
    exact ⟨fun e he ↦ (hco_all e he).ge,
      ⟨E₀.erase v₀, TauCeti.UniformHypergraph.erase_mem_shadow hE₀ hv₀,
        (hco_all _ (TauCeti.UniformHypergraph.erase_mem_shadow hE₀ hv₀)).le⟩⟩
  have hnot_part : ¬ H.IsRPartite := by
    rw [isRPartite_iff_exists_injOn]
    rintro ⟨c, hc⟩
    have hlt : Fintype.card (Fin r) < Fintype.card U := by
      rw [Fintype.card_fin, Fintype.card_coe, hU_card]
      omega
    obtain ⟨⟨u, huU⟩, ⟨v, hvU⟩, huv, hcu⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun x : U ↦ c x.1) hlt
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    have huvU : ({u, v} : Finset (Fin n)) ⊆ U :=
      insert_subset_iff.mpr ⟨huU, singleton_subset_iff.mpr hvU⟩
    obtain ⟨T, hTU, hTcard⟩ := exists_subset_card_eq (s := U \ {u, v}) (n := r - 2)
      (by rw [card_sdiff_of_subset huvU, hU_card, card_pair huv']; omega)
    let S : Finset (Fin n) := insert u (insert v T)
    have hSuv : ({u, v} : Finset (Fin n)) ⊆ S :=
      insert_subset_iff.mpr ⟨mem_insert_self u _,
        singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self v T))⟩
    have hSU : S ⊆ U := insert_subset_iff.mpr
      ⟨huU, insert_subset_iff.mpr ⟨hvU, hTU.trans sdiff_subset⟩⟩
    have huT : u ∉ T := fun h ↦ (mem_sdiff.mp (hTU h)).2 (mem_insert_self u {v})
    have hvT : v ∉ T := fun h ↦
      (mem_sdiff.mp (hTU h)).2 (mem_insert_of_mem (mem_singleton_self v))
    have hScard : #S = r := by
      rw [card_insert_of_notMem (fun h ↦ (mem_insert.mp h).elim huv' huT),
        card_insert_of_notMem hvT, hTcard]
      omega
    have hS : S ∈ H.edges := mem_edges_smallOrderCounterexample_iff.mpr
      ⟨hScard, fun z hz ↦ (mem_filter.mp (hSU hz)).2⟩
    exact huv' (hc S hS (hSuv (mem_insert_self u {v}))
      (hSuv (mem_insert_of_mem (mem_singleton_self v))) hcu)
  refine ⟨hfree, hcodeg, ?_, hnot_part⟩
  rw [hcodeg, Nat.mul_comm (2 * r + 1) (r - 1)]
  exact hhi

/-- Small-order threshold optimality across the full range `r + 1 ≤ n` with
`2 * n < (r - 1) * (2 * r + 1)` (`3 ≤ r`): there exists an `n`-vertex `T_r`-free `r`-uniform
hypergraph `H` with `2 * n < (2 * r + 1) * minPosCodegree H` that is not `r`-partite. -/
theorem remark_small_n_sharpness {r n : ℕ} (hr : 3 ≤ r) (hlo : r + 1 ≤ n)
    (hhi : 2 * n < (r - 1) * (2 * r + 1)) :
    ∃ H : UniformHypergraph r (Fin n),
      ¬ (genTriangle r).Embeds H ∧
      2 * n < (2 * r + 1) * minPosCodegree H ∧
      ¬ H.IsRPartite := by
  by_cases hn2 : 2 * r - 2 ≤ n
  · obtain ⟨hfree, _, hcodeg, hnot_part⟩ := remark_small_n_clique_plus_isolated hr hn2 hhi
    exact ⟨smallOrderCounterexample r n, hfree, hcodeg, hnot_part⟩
  · refine ⟨complete r (Fin n), ?_, ?_, ?_⟩
    · rw [embeds_iff]
      rintro ⟨f, hf⟩
      have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      omega
    · have hcodeg_ge : n - (r - 1) ≤ minPosCodegree (complete r (Fin n)) := by
        by_cases hsh : (complete r (Fin n)).shadow.Nonempty
        · refine (le_minPosCodegree_iff hsh).mpr fun e he ↦ ?_
          have he_card : #e = r - 1 :=
            card_eq_of_mem_iterShadow (iterShadow_one (complete r (Fin n)) ▸ he)
          have hsub : univ \ e ⊆ (complete r (Fin n)).coNeighborhood e := fun w hw ↦ by
            rw [mem_coNeighborhood_iff, mem_edges_complete,
              card_insert_of_notMem (mem_sdiff.mp hw).2, he_card]
            omega
          calc n - (r - 1)
              = #(univ \ e) := by
                rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he_card]
            _ ≤ #((complete r (Fin n)).coNeighborhood e) := card_le_card hsub
        · rw [not_nonempty_iff_eq_empty] at hsh
          exfalso
          obtain ⟨E, _, hE⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
            (n := r) (by simp; omega)
          obtain ⟨v, hv⟩ := card_pos.mp (by rw [hE]; omega : 0 < #E)
          have hmem : E.erase v ∈ (complete r (Fin n)).shadow :=
            TauCeti.UniformHypergraph.erase_mem_shadow (mem_edges_complete.mpr hE) hv
          rw [hsh] at hmem
          exact notMem_empty _ hmem
      have hmul1 : (2 * r + 1) * (n - (r - 1)) ≤
          (2 * r + 1) * minPosCodegree (complete r (Fin n)) :=
        Nat.mul_le_mul_left _ hcodeg_ge
      have hmul2 : 2 * n < (2 * r + 1) * (n - (r - 1)) := by
        zify [show r - 1 ≤ n by omega, show 1 ≤ r by omega]
        nlinarith
      omega
    · exact not_isRPartite_complete (by omega) (by rw [Fintype.card_fin]; omega)

/-- Codegree threshold optimality via `5`-wheel blowups: for every `r ≥ 3` and `m ≥ 1`, the
blowup `W_5^r[2m, ..., 2m, m, ..., m]` has `(2 * r + 1) * m` vertices, is `T_r`-free, has
minimum positive codegree `2 * m` (so `(2 * r + 1) * minPosCodegree H = 2 * n`), and is not
`r`-partite. -/
theorem remark_wheelFiveBlowup_sharpness {r : ℕ} (hr : 3 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    let x : Fin (r - 2) → ℕ := fun _ ↦ 2 * m
    let y : Fin 5 → ℕ := fun _ ↦ m
    let H := wheelFiveHypergraphBlowup r x y
    Fintype.card ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) =
        (2 * r + 1) * m ∧
      ¬ (genTriangle r).Embeds H ∧
      minPosCodegree H = 2 * m ∧
      (2 * r + 1) * minPosCodegree H =
        2 * Fintype.card ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) ∧
      ¬ H.IsRPartite := by
  intro x y H
  have hcard : Fintype.card ((Σ i : Fin (r - 2), Fin (x i)) ⊕ (Σ j : Fin 5, Fin (y j))) =
      (2 * r + 1) * m := by
    rw [card_wheelFiveHypergraphBlowup_verts]
    simp only [x, y, sum_const, card_fin, smul_eq_mul]
    have hmul : (r - 2) * (2 * m) + 5 * m = (2 * (r - 2) + 5) * m := by ring
    rw [hmul, show 2 * (r - 2) + 5 = 2 * r + 1 by omega]
  have hmin : minPosCodegree H = 2 * m :=
    minPosCodegree_wheelFiveHypergraphBlowup_balanced (by omega) hm
  refine ⟨hcard, not_embeds_genTriangle_wheelFiveHypergraphBlowup (by omega) x y, hmin, ?_,
    not_isRPartite_wheelFiveHypergraphBlowup (by omega)
      (fun _ ↦ by dsimp [x]; omega) (fun _ ↦ by dsimp [y]; omega)⟩
  rw [hcard, hmin]
  ring

/-- Every `3`-uniform hypergraph whose `2`-shadow graph is `K_4`-free is `F_5`-free. -/
theorem not_embeds_generalizedTriangle_of_cliqueFree_shadowGraph
    {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hcl : H.shadowGraph.CliqueFree 4) :
    ¬ generalizedTriangle.Embeds H := by
  rw [← genTriangle_three_eq_generalizedTriangle]
  intro hemb
  have hnot : ¬ H.shadowGraph.CliqueFree (3 + 1) :=
    not_cliqueFree_shadowGraph_of_embeds (by decide) hemb
      (not_cliqueFree_shadowGraph_genTriangle (r := 3) (by decide))
  exact hnot hcl

/-- Natural-number form for `K_4`-free `2`-shadows (without saturation): for every finite vertex
type `V` with `7 ≤ Fintype.card V`, every `3`-uniform hypergraph `H` on `V` with
`H.shadowGraph.CliqueFree 4` and `2 * Fintype.card V < 7 * minPosCodegree H` is `3`-partite. -/
theorem isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 7 ≤ Fintype.card V) (H : UniformHypergraph 3 V)
    (hcl : H.shadowGraph.CliqueFree 4)
    (hcodeg : 2 * Fintype.card V < 7 * minPosCodegree H) :
    H.IsTripartite3 := by
  rw [← isRPartite_three_iff_isTripartite3]
  refine isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt (by decide)
    (by omega) H ?_ hcodeg
  rw [genTriangle_three_eq_generalizedTriangle]
  exact not_embeds_generalizedTriangle_of_cliqueFree_shadowGraph hcl

/-- Real-division form for `K_4`-free `2`-shadows (without saturation): for every finite vertex
type `V` with `7 ≤ Fintype.card V`, every `3`-uniform hypergraph `H` on `V` with
`H.shadowGraph.CliqueFree 4` and
`(2 : ℝ) * (Fintype.card V : ℝ) / 7 < (minPosCodegree H : ℝ)` is `3`-partite. -/
theorem isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt_real
    {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 7 ≤ Fintype.card V) (H : UniformHypergraph 3 V)
    (hcl : H.shadowGraph.CliqueFree 4)
    (hcodeg : (2 : ℝ) * (Fintype.card V : ℝ) / 7 < (minPosCodegree H : ℝ)) :
    H.IsTripartite3 := by
  rw [div_lt_iff₀ (by norm_num)] at hcodeg
  have hcodeg_nat : 2 * Fintype.card V < 7 * minPosCodegree H := by
    refine Nat.cast_lt (α := ℝ).mp ?_
    push_cast
    linarith only [hcodeg]
  exact isTripartite3_of_cliqueFree_shadowGraph_of_minPosCodegree_gt hn H hcl hcodeg_nat

/-- Single-hypergraph positive codegree Turán number of `genTriangle r`: for every `r ≥ 3` and `n`
with `(r - 1) * (2 * r + 1) ≤ 2 * n`, `singlePosCodegreeTuranNumber (genTriangle r) n = n / r`. -/
theorem singlePosCodegreeTuranNumber_genTriangle {r n : ℕ} (hr : 3 ≤ r)
    (hn : (r - 1) * (2 * r + 1) ≤ 2 * n) :
    singlePosCodegreeTuranNumber (genTriangle r) n = n / r := by
  have hrn : r ≤ n := by
    have h1 : (r - 1) * 7 ≤ (r - 1) * (2 * r + 1) :=
      Nat.mul_le_mul_left (r - 1) (by omega)
    omega
  have hne : (genTriangle r).edges.Nonempty := by
    rw [genTriangle_edges_eq (by omega)]
    exact ⟨_, mem_insert_self _ _⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hfree, hEq⟩ :=
      exists_not_embeds_minPosCodegree_eq_singlePosCodegreeTuranNumber hne n
    rw [← hEq]
    by_contra! hgt
    have hmul1 : n < r * minPosCodegree H := by
      have hdiv := Nat.div_add_mod n r
      have hmod : n % r < r := Nat.mod_lt n (by omega)
      have hsucc : n / r + 1 ≤ minPosCodegree H := hgt
      have hmul : r * (n / r + 1) ≤ r * minPosCodegree H := Nat.mul_le_mul_left r hsucc
      nlinarith
    have hcodeg_gt : 2 * Fintype.card (Fin n) < (2 * r + 1) * minPosCodegree H := by
      rw [Fintype.card_fin]
      nlinarith
    have hpart := isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt hr
      (by simpa [Fintype.card_fin] using hn) H hfree hcodeg_gt
    have hle := minPosCodegree_le_div_of_isRPartite (by omega) hpart
    rw [Fintype.card_fin] at hle
    omega
  · let G := completeRPartite r n
    have hpart : G.IsRPartite := isRPartite_completeRPartite (by omega) n
    have hfree : ¬ (genTriangle r).Embeds G := not_embeds_genTriangle_of_isRPartite (by omega) hpart
    have hle := minPosCodegree_le_singlePosCodegreeTuranNumber_of_fintype hfree
    rwa [Fintype.card_fin, minPosCodegree_completeRPartite (by omega) hrn] at hle

/-- Family positive codegree Turán number of `{genTriangle r}`: for every `r ≥ 3` and `n` with
`(r - 1) * (2 * r + 1) ≤ 2 * n`,
`posCodegreeTuranNumber r (singletonFamily (genTriangle r)) n = n / r`. -/
theorem posCodegreeTuranNumber_genTriangle {r n : ℕ} (hr : 3 ≤ r)
    (hn : (r - 1) * (2 * r + 1) ≤ 2 * n) :
    posCodegreeTuranNumber r (singletonFamily (genTriangle r)) n = n / r :=
  singlePosCodegreeTuranNumber_genTriangle hr hn

/-- Named hypothesis for the minimum-degree Andrásfai–Erdős–Sós theorem for `F_5`
(`arXiv:2410.20832`, Theorem 1.1): every finite nonempty `F_5`-free `3`-uniform hypergraph `H`
on `V` with `5000 ≤ Fintype.card V` and `4 * (Fintype.card V) ^ 2 < 45 * H.minDegree` is
`3`-partite. -/
def ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V],
    5000 ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V,
      ¬ generalizedTriangle.Embeds H →
      4 * (Fintype.card V) ^ 2 < 45 * H.minDegree →
      H.IsTripartite3

/-- Minimum-degree Andrásfai–Erdős–Sós theorem for `F_5` (natural-number form, conditional on
`F5MinDegreeThresholdHypothesis` for the unrefereed preprint `arXiv:2410.20832`): for every finite
nonempty vertex type `V` with `5000 ≤ Fintype.card V`, every `F_5`-free `3`-uniform hypergraph `H`
on `V` with `4 * (Fintype.card V) ^ 2 < 45 * H.minDegree` is `3`-partite. -/
theorem aes_f5_minDegree.{u}
    (hHyp : ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis.{u})
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (hN : 5000 ≤ Fintype.card V) (H : UniformHypergraph 3 V)
    (hfree : ¬ generalizedTriangle.Embeds H)
    (hdeg : 4 * (Fintype.card V) ^ 2 < 45 * H.minDegree) :
    H.IsTripartite3 :=
  hHyp hN H hfree hdeg

/-- Minimum-degree Andrásfai–Erdős–Sós theorem for `F_5` (real-division form, conditional on
`F5MinDegreeThresholdHypothesis` for the unrefereed preprint `arXiv:2410.20832`): for every finite
nonempty vertex type `V` with `5000 ≤ Fintype.card V`, every `F_5`-free `3`-uniform hypergraph `H`
on `V` with `(4 : ℝ) * (Fintype.card V : ℝ) ^ 2 / 45 < (H.minDegree : ℝ)` is `3`-partite. -/
theorem aes_f5_minDegree_real.{u}
    (hHyp : ExtremalGraphTheory.UniformHypergraph.F5MinDegreeThresholdHypothesis.{u})
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (hN : 5000 ≤ Fintype.card V) (H : UniformHypergraph 3 V)
    (hfree : ¬ generalizedTriangle.Embeds H)
    (hdeg : (4 : ℝ) * (Fintype.card V : ℝ) ^ 2 / 45 < (H.minDegree : ℝ)) :
    H.IsTripartite3 := by
  refine hHyp hN H hfree ?_
  have h : (4 : ℝ) * (Fintype.card V : ℝ) ^ 2 < 45 * (H.minDegree : ℝ) := by linarith
  exact_mod_cast h

/-- Intended-domain joint non-vacuity check for the `F_5` minimum-degree threshold theorem:
for every `m ≥ 1667`, `balancedTripartite3 (3 * m)` on `Fin (3 * m)` simultaneously satisfies
`5000 ≤ Fintype.card (Fin (3 * m))`, `¬ generalizedTriangle.Embeds H`,
`4 * (Fintype.card (Fin (3 * m))) ^ 2 < 45 * H.minDegree`, and `H.IsTripartite3`. -/
theorem aes_f5_minDegree_joint_nonvacuity (m : ℕ) (hm : 1667 ≤ m) :
    let _ : Nonempty (Fin (3 * m)) := ⟨⟨0, by omega⟩⟩
    let H := balancedTripartite3 (3 * m)
    5000 ≤ Fintype.card (Fin (3 * m)) ∧
      ¬ generalizedTriangle.Embeds H ∧
      4 * (Fintype.card (Fin (3 * m))) ^ 2 < 45 * H.minDegree ∧
      H.IsTripartite3 := by
  intro _ H
  obtain ⟨hfree, _, hdeg, htri⟩ :=
    PaperLib.Combinatorics.ExtremalGraphTheory.balancedTripartite3_three_mul_minDegree_gt
      m (by omega)
  exact ⟨by rw [Fintype.card_fin]; omega, hfree, hdeg, htri⟩

/-- Intended-domain joint non-vacuity check for the positive codegree `T_r` threshold theorem:
for every `r ≥ 3` and `m ≥ r + 1`, the balanced complete `r`-partite `r`-graph
`completeRPartite r (r * m)` on `Fin (r * m)` simultaneously satisfies every hypothesis and
the conclusion of `isRPartite_of_not_embeds_genTriangle_of_minPosCodegree_gt`. -/
theorem theorem_1_2_joint_nonvacuity {r m : ℕ} (hr : 3 ≤ r) (hm : r + 1 ≤ m) :
    let H := completeRPartite r (r * m)
    (r - 1) * (2 * r + 1) ≤ 2 * Fintype.card (Fin (r * m)) ∧
      ¬ (genTriangle r).Embeds H ∧
      2 * Fintype.card (Fin (r * m)) < (2 * r + 1) * minPosCodegree H ∧
      H.IsRPartite := by
  intro H
  have hpart : H.IsRPartite := isRPartite_completeRPartite (by omega) (r * m)
  have hfree : ¬ (genTriangle r).Embeds H := not_embeds_genTriangle_of_isRPartite (by omega) hpart
  have hrn : r ≤ r * m := Nat.le_mul_of_pos_right r (by omega)
  have hrm : r * (r + 1) ≤ r * m := Nat.mul_le_mul_left r hm
  have hmin : minPosCodegree H = m := by
    rw [minPosCodegree_completeRPartite (by omega) hrn, Nat.mul_div_cancel_left m (by omega)]
  refine ⟨?_, hfree, ?_, hpart⟩
  · rw [Fintype.card_fin]
    zify [show 1 ≤ r by omega]
    nlinarith
  · rw [Fintype.card_fin, hmin]
    nlinarith

end RemarksAndCorollaries

end Papers.arxiv_2411_07090
