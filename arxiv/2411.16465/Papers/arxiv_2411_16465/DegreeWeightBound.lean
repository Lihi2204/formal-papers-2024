module

/- Source paper attribution (adapted work):
   Adapted from: Raphael Steiner, "Fractional chromatic number vs. Hall ratio",
   arXiv:2411.16465 (v1), https://arxiv.org/abs/2411.16465 (Combinatorica,
   https://doi.org/10.1007/s00493-025-00164-0). Copyright (c) 2024 Raphael Steiner,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Papers.arxiv_2411_16465.BlockSparsity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Constant Hall Ratio, Subgraph Degree Weights, and Large Fractional Chromatic Number

This module formalizes Lemma 4.1, Theorem 1.5, Problem 1.4, and Theorem 1.1 of Raphael Steiner,
*Fractional chromatic number vs. Hall ratio* (`arXiv:2411.16465v1`), under standard Lean axioms.

From the high-probability sparsity `Papers.arxiv_2411_16465.HasSecFourSparsity` established in
`Papers.arxiv_2411_16465.BlockSparsity`, we deduce via $2$-degeneracy and $4$-coloring that for
every fixed $\delta > 0$, with probability tending to $1$, the unbalanced block random graph
satisfies $\rho(G) \le 4 + \delta$ and $\alpha(G, \mathrm{deg}_H) \ge |E(H)| / (4 + \delta)$ for
every subgraph $H \subseteq G$. Combining with the fractional chromatic number lower bound resolves
Problem 1.4 (Problem 5 of Dvořák, Ossona de Mendez, and Wu) with constant $c = 5$.

## Main declarations

- **Probabilistic Hall ratio and degree-weight bounds**:
  `Papers.arxiv_2411_16465.hallRatio_and_degWeight_of_hasSecFourSparsity` and
  `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_hallRatio_and_degWeight`.
- **Main results**:
  `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_hallRatio_degWeight`,
  `Papers.arxiv_2411_16465.DvorakDegreeWeightProblem`,
  `Papers.arxiv_2411_16465.dvorakDegreeWeightProblem_def`,
  `Papers.arxiv_2411_16465.dvorakDegreeWeightProblem`, and
  `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le_eighteen`.

## Source correspondence

- `arXiv:2411.16465v1`, Section 4:
  - Lemma 4.1: `Papers.arxiv_2411_16465.hallRatio_and_degWeight_of_hasSecFourSparsity`,
    `Papers.arxiv_2411_16465.tendsto_blockRandomMeasure_hallRatio_and_degWeight`.
- `arXiv:2411.16465v1`, Section 1:
  - Theorem 1.5:
    `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_hallRatio_degWeight`.
  - Problem 1.4: `Papers.arxiv_2411_16465.DvorakDegreeWeightProblem`,
    `Papers.arxiv_2411_16465.dvorakDegreeWeightProblem`.
  - Theorem 1.1:
    `Papers.arxiv_2411_16465.exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le_eighteen`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16465

open Function MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset Topology

/-! ### 1. Deterministic Hall Ratio and Degree-Weight Bounds from Sparsity (Lemma 4.1) -/

section LemmaFourOne

private lemma bounds_no_isolated_of_hasSecFourSparsity {α : Type*} {n : ℕ}
    (hb : SecFourParamBounds n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h10 : 10 ≤ (secFourNumBlocks n : ℝ) * δ)
    (B : Fin (secFourNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B))
    (hB : ∀ i, #(B i) = secFourBlockSizes n i)
    {G : SimpleGraph ↥(blockUnion B)}
    (hpos : 0 < inhomogeneousWeight (blockEdgeProb B hdisj) G)
    (hsp : HasSecFourSparsity B hdisj G)
    (H : G.Subgraph) (hH_ne : H.verts.Nonempty)
    (hno_iso : ∀ v ∈ H.verts, (H.neighborSet v).Nonempty) :
    (H.verts.ncard : ℝ) / (4 + δ) ≤ (H.coe.indepNum : ℝ) ∧
      ∃ I : Finset ↥(blockUnion B), G.IsIndepSet (I : Set ↥(blockUnion B)) ∧
        (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ) := by
  classical
  let V := ↥(blockUnion B)
  let k : ℕ := secFourNumBlocks n
  let s : ℕ := H.verts.ncard
  have hs_pos : 1 ≤ s := (Set.ncard_pos (Set.toFinite H.verts)).mpr hH_ne
  have hk_pos : 1 ≤ k := by have := hb.numBlocks_ge_three; omega
  let i0 : Fin k := ⟨0, hk_pos⟩
  have hs_lt_top : s ≤ k ^ 5 * secFourBlockSizes n i0 := by
    have hV_le : s ≤ ∑ j : Fin k, secFourBlockSizes n j := by
      calc
        s ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        _ = ∑ j : Fin k, #(B j) := fintypeCard_blockUnion hdisj
        _ = ∑ j : Fin k, secFourBlockSizes n j := Finset.sum_congr rfl fun j _ ↦ hB j
    have hsum_le_kb0 : ∑ j : Fin k, secFourBlockSizes n j ≤ k * secFourBlockSizes n i0 := by
      calc
        ∑ j : Fin k, secFourBlockSizes n j ≤ ∑ _j : Fin k, secFourBlockSizes n i0 :=
          Finset.sum_le_sum fun j _ ↦
            hb.antitone_sizes (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
        _ = k * secFourBlockSizes n i0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hV_le.trans (hsum_le_kb0.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) k)))
  let Sidx : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ s ≤ k ^ 5 * secFourBlockSizes n j
  have hi0_mem : i0 ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt_top⟩
  let i : Fin k := Sidx.max' ⟨i0, hi0_mem⟩
  have hi_ub : s ≤ k ^ 5 * secFourBlockSizes n i :=
    (Finset.mem_filter.mp (Finset.max'_mem Sidx ⟨i0, hi0_mem⟩)).2
  have hi_lb : k ^ 5 * secFourNextBlockSize n i < s := by
    by_cases hnext : i.1 + 1 < k
    · rw [secFourNextBlockSize_of_lt hnext]
      by_contra hge; push Not at hge
      have hle_max := Finset.le_max' Sidx ⟨i.1 + 1, hnext⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
      simp only [Fin.le_def] at hle_max; omega
    · rw [secFourNextBlockSize_of_ge hnext, mul_zero]; omega
  let X : Set V := H.verts ∩ {u : V | blockIndex hdisj u < i}
  let X' : Set V := H.verts ∩ {u : V | blockIndex hdisj u ≤ i}
  have hcol3 : (G.induce X).Colorable 3 := by
    refine colorable_three_of_no_dense_subgraph G X fun ⟨H', hH'ne, hH'sub, hH'e⟩ ↦ ?_
    refine hsp.1 i ⟨H', hH'ne, ?_, hH'sub.trans Set.inter_subset_right, hH'e⟩
    calc
      H'.verts.ncard ≤ X.ncard := Set.ncard_le_ncard hH'sub (Set.toFinite X)
      _ ≤ H.verts.ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite H.verts)
      _ ≤ k ^ 5 * secFourBlockSizes n i := hi_ub
  have hdiff_sub : X' \ X ⊆ {u : V | blockIndex hdisj u = i} := by
    rintro u ⟨⟨_, hle⟩, hnot⟩
    exact le_antisymm hle (not_lt.mp fun hlt ↦ hnot ⟨‹_›, hlt⟩)
  obtain ⟨c4⟩ := colorable_four_of_indep_last G X X' hcol3
    ((isIndepSet_block_of_pos_weight hdisj hpos i).mono hdiff_sub)
  let X'fin : Finset V := (Set.toFinite X').toFinset
  have hX'fin_coe : (X'fin : Set V) = X' := (Set.toFinite X').coe_toFinset
  let colClass : Fin 4 → Finset V := fun a ↦
    X'fin.filter fun u : V ↦ if hu : u ∈ X' then c4 ⟨u, hu⟩ = a else False
  have hI_sub_X' : ∀ a : Fin 4, (colClass a : Set V) ⊆ X' := fun a u hu ↦ by
    rw [← hX'fin_coe]; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hu).1
  have hI_indep : ∀ a : Fin 4, G.IsIndepSet (colClass a : Set V) :=
    fun a u hu v hv _ hadj ↦ by
      have hu' := Finset.mem_filter.mp hu; have hv' := Finset.mem_filter.mp hv
      have huX' : u ∈ X' := hX'fin_coe ▸ Finset.mem_coe.mpr hu'.1
      have hvX' : v ∈ X' := hX'fin_coe ▸ Finset.mem_coe.mpr hv'.1
      have hcu : c4 ⟨u, huX'⟩ = a := by simpa [huX'] using hu'.2
      have hcv : c4 ⟨v, hvX'⟩ = a := by simpa [hvX'] using hv'.2
      have hadjX' : (G.induce X').Adj ⟨u, huX'⟩ ⟨v, hvX'⟩ := hadj
      exact c4.valid hadjX' (hcu.trans hcv.symm)
  have hI_part : X'fin = Finset.univ.biUnion colClass := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colClass, Finset.mem_filter]
    refine ⟨fun hu ↦ ?_, fun ⟨_, hu, _⟩ ↦ hu⟩
    have huX' : u ∈ X' := hX'fin_coe ▸ Finset.mem_coe.mpr hu
    exact ⟨c4 ⟨u, huX'⟩, hu, by simp [huX']⟩
  have hI_disj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint colClass :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun u hua hub ↦ by
      have huX' : u ∈ X' := hX'fin_coe ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hua).1
      have hca : c4 ⟨u, huX'⟩ = a := by simpa [huX'] using (Finset.mem_filter.mp hua).2
      have hcb : c4 ⟨u, huX'⟩ = b := by simpa [huX'] using (Finset.mem_filter.mp hub).2
      exact hab (hca.symm.trans hcb)
  have hX'_card_sum : (X'.ncard : ℝ) = ∑ a : Fin 4, (#(colClass a) : ℝ) := by
    rw [← hX'fin_coe, Set.ncard_coe_finset, hI_part, Finset.card_biUnion hI_disj, Nat.cast_sum]
  have hrest_le : (H.verts \ X').ncard ≤ k * secFourNextBlockSize n i := by
    have hsub_lat : H.verts \ X' ⊆ {u : V | i < blockIndex hdisj u} := by
      rintro u ⟨huH, hnotX'⟩
      by_contra hnotlt
      have hle_i : blockIndex hdisj u ≤ i := not_lt.mp hnotlt
      exact hnotX' ⟨huH, hle_i⟩
    calc
      (H.verts \ X').ncard ≤ ({u : V | i < blockIndex hdisj u}).ncard :=
        Set.ncard_le_ncard hsub_lat (Set.toFinite _)
      _ ≤ k * secFourNextBlockSize n i := by
        by_cases hnext : i.1 + 1 < k
        · rw [secFourNextBlockSize_of_lt hnext]
          let latIdx : Finset (Fin k) := Finset.univ.filter (i < ·)
          have hlat_fin : Finset.univ.filter (fun u : V ↦ i < blockIndex hdisj u) =
              latIdx.biUnion fun j ↦ Finset.univ.filter (fun u : V ↦ blockIndex hdisj u = j) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, latIdx]
            exact ⟨fun hu ↦ ⟨blockIndex hdisj u, hu, rfl⟩, fun ⟨_, hj, hEq⟩ ↦ hEq ▸ hj⟩
          have hlat_disj : (latIdx : Set (Fin k)).PairwiseDisjoint
              (fun j ↦ Finset.univ.filter (fun u : V ↦ blockIndex hdisj u = j)) :=
            fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun u hua hub ↦
              hab ((Finset.mem_filter.mp hua).2.symm.trans (Finset.mem_filter.mp hub).2)
          have hnc1 : ({u : V | i < blockIndex hdisj u}).ncard =
              #(Finset.univ.filter (fun u : V ↦ i < blockIndex hdisj u)) := by
            rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
          rw [hnc1, hlat_fin, Finset.card_biUnion hlat_disj]
          calc
            ∑ j ∈ latIdx, #(Finset.univ.filter (fun u : V ↦ blockIndex hdisj u = j))
                ≤ ∑ _j ∈ latIdx, secFourBlockSizes n ⟨i.1 + 1, hnext⟩ := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hnc2 : #(Finset.univ.filter (fun u : V ↦ blockIndex hdisj u = j)) =
                      ({u : V | blockIndex hdisj u = j}).ncard := by
                    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
                  rw [hnc2, ncard_blockIndex_eq hdisj j, hB j]
                  exact hb.antitone_sizes (Fin.le_iff_val_le_val.mpr
                    (Nat.succ_le_of_lt (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)))
            _ = #latIdx * secFourBlockSizes n ⟨i.1 + 1, hnext⟩ := by
                  rw [Finset.sum_const, smul_eq_mul]
            _ ≤ k * secFourBlockSizes n ⟨i.1 + 1, hnext⟩ :=
                  Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
        · rw [secFourNextBlockSize_of_ge hnext, mul_zero]
          have hempty : {u : V | i < blockIndex hdisj u} = ∅ := by
            ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            have hu := (blockIndex hdisj u).2; simp only [Fin.le_def]; omega
          rw [hempty, Set.ncard_empty]
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_next_le : ((k * secFourNextBlockSize n i : ℕ) : ℝ) ≤ (δ / 5) * (s : ℝ) := by
    have h1 : ((k * secFourNextBlockSize n i : ℕ) : ℝ) * (k : ℝ) ≤ (s : ℝ) := by
      have hnat : (k * secFourNextBlockSize n i) * k ≤ k ^ 5 * secFourNextBlockSize n i := by
        calc
          (k * secFourNextBlockSize n i) * k = k ^ 2 * secFourNextBlockSize n i := by ring
          _ ≤ k ^ 5 * secFourNextBlockSize n i :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk_pos (by omega : 2 ≤ 5))
      exact_mod_cast hnat.trans hi_lb.le
    have h2 : ((k * secFourNextBlockSize n i : ℕ) : ℝ) ≤ (s : ℝ) / (k : ℝ) :=
      (le_div_iff₀ hk_rpos).mpr h1
    have h3 : (s : ℝ) / (k : ℝ) ≤ (δ / 5) * (s : ℝ) := by
      rw [div_le_iff₀ hk_rpos]
      have hkδ : 10 ≤ (k : ℝ) * δ := h10
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact h2.trans h3
  have hs_le_X' : (s : ℝ) ≤ (X'.ncard : ℝ) + (δ / 5) * (s : ℝ) := by
    have hsub_fin : X'fin ⊆ (Set.toFinite H.verts).toFinset := fun u hu ↦
      (Set.toFinite H.verts).mem_toFinset.mpr
        ((hX'fin_coe ▸ Finset.mem_coe.mp hu : u ∈ X').1)
    have hdiff_eq : (Set.toFinite H.verts).toFinset \ X'fin =
        (Set.toFinite (H.verts \ X')).toFinset := by
      ext u
      simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_sdiff]
      rw [← Finset.mem_coe, hX'fin_coe]
    have hpart_nat := Finset.card_sdiff_add_card_eq_card hsub_fin
    rw [hdiff_eq, ← Set.ncard_coe_finset, (Set.toFinite (H.verts \ X')).coe_toFinset,
      ← Set.ncard_coe_finset, hX'fin_coe, ← Set.ncard_coe_finset,
      (Set.toFinite H.verts).coe_toFinset] at hpart_nat
    have hpartR : ((H.verts \ X').ncard : ℝ) + (X'.ncard : ℝ) = (s : ℝ) := by
      exact_mod_cast hpart_nat
    have hrestR : ((H.verts \ X').ncard : ℝ) ≤ ((k * secFourNextBlockSize n i : ℕ) : ℝ) := by
      exact_mod_cast hrest_le
    linarith
  have hfive_step : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 4 * b + (δ / 5) * a → a ≤ b * (4 + δ) := by
    intro a b ha _ hab
    have h4 : 4 * a ≤ (4 + δ) * (4 * b) := by
      have h1 : (1 - δ / 5) * a ≤ 4 * b := by linarith
      have h2 : (4 + δ) * ((1 - δ / 5) * a) ≤ (4 + δ) * (4 * b) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h3 : 4 * a ≤ (4 + δ) * ((1 - δ / 5) * a) := by
        have hdiff : (4 + δ) * ((1 - δ / 5) * a) - 4 * a = a * δ * (1 - δ) / 5 := by ring
        have hnn : 0 ≤ a * δ * (1 - δ) / 5 :=
          div_nonneg (mul_nonneg (mul_nonneg ha hδ.le) (by linarith)) (by norm_num)
        linarith
      linarith
    linarith [show (4 + δ) * (4 * b) = 4 * (b * (4 + δ)) by ring]
  refine ⟨?_, ?_⟩
  · obtain ⟨a₁, _, ha₁⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun a ↦ (#(colClass a) : ℝ)) ⟨0, Finset.mem_univ 0⟩
    have hsum_le_four : (X'.ncard : ℝ) ≤ 4 * (#(colClass a₁) : ℝ) := by
      rw [hX'_card_sum]
      calc
        ∑ a : Fin 4, (#(colClass a) : ℝ) ≤ ∑ _a : Fin 4, (#(colClass a₁) : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ ha₁ a (Finset.mem_univ a)
        _ = 4 * (#(colClass a₁) : ℝ) := by simp
    let Ia₁_H : Finset H.verts := Finset.univ.filter fun x : H.verts ↦ x.1 ∈ colClass a₁
    have hIa₁_card : #Ia₁_H = #(colClass a₁) :=
      Finset.card_bij (fun x _ ↦ x.1)
        (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (hI_sub_X' a₁ hu).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
    have hIa₁_indep : H.coe.IsIndepSet (Ia₁_H : Set H.verts) := fun x hx y hy hxy hadj ↦
      hI_indep a₁ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        (Subtype.coe_ne_coe.mpr hxy) (H.adj_sub hadj)
    have hind_ge : (#(colClass a₁) : ℝ) ≤ (H.coe.indepNum : ℝ) := by
      rw [← hIa₁_card]; exact_mod_cast hIa₁_indep.card_le_indepNum
    rw [div_le_iff₀ (by linarith)]
    refine hfive_step (H.verts.ncard : ℝ) (H.coe.indepNum : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    dsimp only [s] at hs_le_X'; linarith
  · let touched : Fin 4 → Finset (Sym2 V) := fun a ↦
      ((Set.toFinite H.edgeSet).toFinset).filter fun e ↦ ∃ v ∈ colClass a, v ∈ e
    have htouched_ncard : ∀ a : Fin 4,
        ({e ∈ H.edgeSet | ∃ v ∈ colClass a, v ∈ e}.ncard : ℝ) = (#(touched a) : ℝ) := fun a ↦ by
      have heq : {e ∈ H.edgeSet | ∃ v ∈ colClass a, v ∈ e} = (touched a : Set (Sym2 V)) := by
        ext e
        simp only [touched, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
      rw [heq, Set.ncard_coe_finset]
    let F : Finset (Sym2 V) :=
      ((Set.toFinite H.edgeSet).toFinset).filter fun e ↦ ∀ u ∈ e, i < blockIndex hdisj u
    have hcover : (Set.toFinite H.edgeSet).toFinset \ F ⊆ Finset.univ.biUnion touched := by
      intro e he
      obtain ⟨heH_fin, hnotF⟩ := Finset.mem_sdiff.mp he
      have heH : e ∈ H.edgeSet := (Set.toFinite H.edgeSet).mem_toFinset.mp heH_fin
      simp only [F, Finset.mem_filter, heH_fin, true_and, not_forall, not_lt] at hnotF
      obtain ⟨u, hue, hui⟩ := hnotF
      induction e using Sym2.ind with | _ x y =>
      have hadjH : H.Adj x y := Subgraph.mem_edgeSet.mp heH
      have huH : u ∈ H.verts := by
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact H.edge_vert hadjH
        · exact H.edge_vert hadjH.symm
      have huX' : u ∈ X' := ⟨huH, hui⟩
      have huI : u ∈ colClass (c4 ⟨u, huX'⟩) := Finset.mem_filter.mpr
        ⟨(Set.toFinite X').mem_toFinset.mpr huX', by simp [huX']⟩
      exact Finset.mem_biUnion.mpr ⟨c4 ⟨u, huX'⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨heH_fin, u, huI, hue⟩⟩
    obtain ⟨a₂, _, ha₂⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun a ↦ (#(touched a) : ℝ)) ⟨0, Finset.mem_univ 0⟩
    have hedge_sub_F : (H.edgeSet.ncard : ℝ) - (#F : ℝ) ≤ 4 * (#(touched a₂) : ℝ) := by
      have hsdiff_eq := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun e ↦ ∀ u ∈ e, i < blockIndex hdisj u)
          ((Set.toFinite H.edgeSet).toFinset))
      have hH_eq : #((Set.toFinite H.edgeSet).toFinset) = H.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, (Set.toFinite H.edgeSet).coe_toFinset]
      have hsdiff_le : #((Set.toFinite H.edgeSet).toFinset \ F) ≤ #(Finset.univ.biUnion touched) :=
        Finset.card_le_card hcover
      have hle_nat : H.edgeSet.ncard ≤ #(Finset.univ.biUnion touched) + #F :=
        hH_eq ▸ hsdiff_eq ▸ Nat.add_le_add_right hsdiff_le #F
      have hcard_union : #(Finset.univ.biUnion touched) ≤ ∑ a : Fin 4, #(touched a) :=
        Finset.card_biUnion_le
      have hle_real : (H.edgeSet.ncard : ℝ) ≤ (∑ a : Fin 4, (#(touched a) : ℝ)) + (#F : ℝ) := by
        have h1 : (H.edgeSet.ncard : ℝ) ≤ ((∑ a : Fin 4, #(touched a)) + #F : ℕ) := by
          exact_mod_cast hle_nat.trans (Nat.add_le_add_right hcard_union _)
        push_cast at h1; exact h1
      have hsum4 : ∑ a : Fin 4, (#(touched a) : ℝ) ≤ 4 * (#(touched a₂) : ℝ) := by
        calc
          ∑ a : Fin 4, (#(touched a) : ℝ) ≤ ∑ _a : Fin 4, (#(touched a₂) : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ ha₂ a (Finset.mem_univ a)
          _ = 4 * (#(touched a₂) : ℝ) := by simp
      linarith
    have hs_le_two_edges : (s : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) := by
      have hsum_ge : s ≤ ∑ v ∈ (Set.toFinite H.verts).toFinset, H.spanningCoe.degree v := by
        calc
          s = #((Set.toFinite H.verts).toFinset) := by
                rw [← Set.ncard_coe_finset, (Set.toFinite H.verts).coe_toFinset]
          _ = ∑ _v ∈ (Set.toFinite H.verts).toFinset, 1 := by simp
          _ ≤ ∑ v ∈ (Set.toFinite H.verts).toFinset, H.spanningCoe.degree v := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                obtain ⟨w, hw⟩ := hno_iso v ((Set.toFinite H.verts).mem_toFinset.mp hv)
                exact Finset.card_pos.mpr ⟨w, by simpa using hw⟩
      have hhand := H.spanningCoe.sum_degrees_eq_twice_card_edges
      have hsub_sum : ∑ v ∈ (Set.toFinite H.verts).toFinset, H.spanningCoe.degree v ≤
          ∑ v : V, H.spanningCoe.degree v :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hE_eq : #H.spanningCoe.edgeFinset = H.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset, H.edgeSet_spanningCoe]
      have hnat : s ≤ 2 * H.edgeSet.ncard := by dsimp only [s] at hsum_ge; linarith
      exact_mod_cast hnat
    have hF_le : (#F : ℝ) ≤ (δ / 5) * (H.edgeSet.ncard : ℝ) := by
      have hF_sub_G : (F : Set (Sym2 V)) ⊆ {e ∈ G.edgeSet | ∀ u ∈ e, i < blockIndex hdisj u} := by
        intro e he; obtain ⟨heH, hall⟩ := Finset.mem_filter.mp he
        exact ⟨H.edgeSet_subset ((Set.toFinite H.edgeSet).mem_toFinset.mp heH), hall⟩
      have hF_le_sp : (#F : ℝ) ≤ (k : ℝ) ^ 4 * (secFourNextBlockSize n i : ℝ) := by
        rw [← Set.ncard_coe_finset]
        have h1 := (Nat.cast_le (α := ℝ).mpr
          (Set.ncard_le_ncard hF_sub_G (Set.toFinite _))).trans (hsp.2 i)
        simpa [k] using h1
      have hF_lt_s : (#F : ℝ) ≤ (s : ℝ) / (k : ℝ) := by
        have hk4_s : (k : ℝ) * ((k : ℝ) ^ 4 * (secFourNextBlockSize n i : ℝ)) ≤ (s : ℝ) := by
          have hreal : ((k ^ 5 * secFourNextBlockSize n i : ℕ) : ℝ) ≤ (s : ℝ) := by
            exact_mod_cast hi_lb.le
          push_cast at hreal
          linarith [show (k : ℝ) ^ 5 * (secFourNextBlockSize n i : ℝ) =
            (k : ℝ) * ((k : ℝ) ^ 4 * (secFourNextBlockSize n i : ℝ)) by ring]
        have h1 : (#F : ℝ) * (k : ℝ) ≤ (s : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hF_le_sp hk_rpos.le; linarith
        exact (le_div_iff₀ hk_rpos).mpr h1
      calc
        (#F : ℝ) ≤ (s : ℝ) / (k : ℝ) := hF_lt_s
        _ ≤ (2 * (H.edgeSet.ncard : ℝ)) / (k : ℝ) :=
              div_le_div_of_nonneg_right hs_le_two_edges hk_rpos.le
        _ ≤ (δ / 5) * (H.edgeSet.ncard : ℝ) := by
              rw [div_le_iff₀ hk_rpos]
              have hkδ : 10 ≤ (k : ℝ) * δ := h10
              have hE_nn : (0 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := Nat.cast_nonneg _
              have hprod : 10 * (H.edgeSet.ncard : ℝ) ≤
                  ((k : ℝ) * δ) * (H.edgeSet.ncard : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith : (10 : ℝ) ≤ (k : ℝ) * δ) hE_nn
              linarith [show ((k : ℝ) * δ) * (H.edgeSet.ncard : ℝ) =
                5 * ((δ / 5) * (H.edgeSet.ncard : ℝ) * (k : ℝ)) by ring]
    refine ⟨colClass a₂, hI_indep a₂, ?_⟩
    rw [htouched_ncard a₂, div_le_iff₀ (by linarith)]
    refine hfive_step (H.edgeSet.ncard : ℝ) (#(touched a₂) : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    linarith

private lemma restrict_nonisolated_subgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    ∃ H₀ : G.Subgraph, H₀.verts ⊆ H.verts ∧ H₀.edgeSet = H.edgeSet ∧
      ∀ v ∈ H₀.verts, (H₀.neighborSet v).Nonempty := by
  let H₀ : G.Subgraph :=
    { verts := {v ∈ H.verts | (H.neighborSet v).Nonempty}
      Adj := H.Adj
      adj_sub := H.adj_sub
      edge_vert := fun hadj ↦ ⟨H.edge_vert hadj, _, hadj⟩
      symm := H.symm }
  have hE : H₀.edgeSet = H.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v => rfl
  exact ⟨H₀, fun _ hv ↦ hv.1, hE, fun _ hv ↦ hv.2⟩

/-- For fixed `δ > 0` and sufficiently large `n`, any graph `G` with positive weight under
`blockEdgeProb B hdisj` and satisfying `HasSecFourSparsity B hdisj G` has `G.hallRatio ≤ 4 + δ` and
`(H.edgeSet.ncard : ℝ) / (4 + δ) ≤ G.weightedIndepNum H.degWeight` for every subgraph `H` of `G`. -/
theorem hallRatio_and_degWeight_of_hasSecFourSparsity {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {α : Type*}
      (B : Fin (secFourNumBlocks n) → Finset α) (hdisj : Pairwise (Disjoint on B)),
      (∀ i, #(B i) = secFourBlockSizes n i) →
      ∀ {G : SimpleGraph ↥(blockUnion B)},
      0 < inhomogeneousWeight (blockEdgeProb B hdisj) G →
      HasSecFourSparsity B hdisj G →
      G.hallRatio ≤ 4 + δ ∧
        ∀ H : G.Subgraph, (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ G.weightedIndepNum H.degWeight := by
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'le : δ' ≤ δ := min_le_left δ 1
  filter_upwards [eventually_secFourParamBounds, eventually_secFourNumBlocks_mul_ge hδ' 10] with
    n hb h10 α B hdisj hB G hpos hsp
  classical
  refine ⟨hallRatio_le_of_forall_subgraph (by linarith) fun H hH_ne ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨H₀, hH₀_sub, hH₀_edges, hH₀_no_iso⟩ := restrict_nonisolated_subgraph H
    by_cases hH₀_ne : H₀.verts.Nonempty
    · obtain ⟨hbound₀, _⟩ :=
        bounds_no_isolated_of_hasSecFourSparsity hb hδ' hδ'1 h10 B hdisj hB hpos hsp H₀ hH₀_ne
          hH₀_no_iso
      obtain ⟨T₀, hT₀⟩ := H₀.coe.exists_isNIndepSet_indepNum
      let rem : Finset ↥(blockUnion B) := (Set.toFinite (H.verts \ H₀.verts)).toFinset
      let T : Finset H.verts :=
        Finset.univ.filter fun x : H.verts ↦ x.1 ∈ H₀.verts ∧ ∃ y ∈ T₀, y.1 = x.1
      let Trem : Finset H.verts :=
        Finset.univ.filter fun x : H.verts ↦ x.1 ∈ rem
      have hdisj_T : Disjoint T Trem := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have hxH₀ : x.1 ∈ H₀.verts := (Finset.mem_filter.mp hx₁).2.1
        have hxrem : x.1 ∈ H.verts \ H₀.verts :=
          (Set.toFinite (H.verts \ H₀.verts)).mem_toFinset.mp (Finset.mem_filter.mp hx₂).2
        exact hxrem.2 hxH₀
      have hT_card : #T = #T₀ :=
        Finset.card_bij (fun x hx ↦ (⟨x.1, (Finset.mem_filter.mp hx).2.1⟩ : H₀.verts))
          (fun x hx ↦ by
            obtain ⟨y, hy, hEq⟩ := (Finset.mem_filter.mp hx).2.2
            have : (⟨x.1, (Finset.mem_filter.mp hx).2.1⟩ : H₀.verts) = y := Subtype.ext hEq.symm
            rwa [this])
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H₀.verts → _) h))
          (fun y hy ↦ by
            refine ⟨(⟨y.1, hH₀_sub y.2⟩ : H.verts), ?_, rfl⟩
            simp [T, y.2, hy])
      have hTrem_card : #Trem = (H.verts \ H₀.verts).ncard := by
        have hbij : #Trem = #rem :=
          Finset.card_bij (fun x _ ↦ x.1)
            (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun u hu ↦
              ⟨(⟨u, ((Set.toFinite (H.verts \ H₀.verts)).mem_toFinset.mp hu).1⟩ : H.verts),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
        rw [hbij, ← Set.ncard_coe_finset, (Set.toFinite (H.verts \ H₀.verts)).coe_toFinset]
      have hInd_union : H.coe.IsIndepSet ((T ∪ Trem : Finset H.verts) : Set H.verts) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxT | hxR <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyT | hyR
        · obtain ⟨y₁, hy₁, hEq₁⟩ := (Finset.mem_filter.mp hxT).2.2
          obtain ⟨y₂, hy₂, hEq₂⟩ := (Finset.mem_filter.mp hyT).2.2
          have hyne : y₁ ≠ y₂ :=
            fun h ↦ hxy (Subtype.ext (hEq₁.symm.trans ((congrArg Subtype.val h).trans hEq₂)))
          have he : s(y₁.1, y₂.1) ∈ H₀.edgeSet := by
            rw [hH₀_edges, Subgraph.mem_edgeSet, hEq₁, hEq₂]; exact hadj
          exact hT₀.isIndepSet hy₁ hy₂ hyne (Subgraph.mem_edgeSet.mp he)
        · have hyrem := (Set.toFinite (H.verts \ H₀.verts)).mem_toFinset.mp
            (Finset.mem_filter.mp hyR).2
          have he : s(y.1, x.1) ∈ H₀.edgeSet := by
            rw [hH₀_edges, Subgraph.mem_edgeSet]; exact hadj.symm
          exact hyrem.2 (H₀.edge_vert (Subgraph.mem_edgeSet.mp he))
        · have hxrem := (Set.toFinite (H.verts \ H₀.verts)).mem_toFinset.mp
            (Finset.mem_filter.mp hxR).2
          have he : s(x.1, y.1) ∈ H₀.edgeSet := by
            rw [hH₀_edges, Subgraph.mem_edgeSet]; exact hadj
          exact hxrem.2 (H₀.edge_vert (Subgraph.mem_edgeSet.mp he))
        · have hxrem := (Set.toFinite (H.verts \ H₀.verts)).mem_toFinset.mp
            (Finset.mem_filter.mp hxR).2
          have he : s(x.1, y.1) ∈ H₀.edgeSet := by
            rw [hH₀_edges, Subgraph.mem_edgeSet]; exact hadj
          exact hxrem.2 (H₀.edge_vert (Subgraph.mem_edgeSet.mp he))
      have hind_le : (H₀.coe.indepNum : ℝ) + ((H.verts \ H₀.verts).ncard : ℝ) ≤
          (H.coe.indepNum : ℝ) := by
        have hcard_u : #(T ∪ Trem) = H₀.coe.indepNum + (H.verts \ H₀.verts).ncard := by
          rw [Finset.card_union_of_disjoint hdisj_T, hT_card, hT₀.card_eq, hTrem_card]
        exact_mod_cast hcard_u ▸ hInd_union.card_le_indepNum
      have hpart_v : (H.verts.ncard : ℝ) =
          ((H.verts \ H₀.verts).ncard : ℝ) + (H₀.verts.ncard : ℝ) := by
        exact_mod_cast (Set.ncard_sdiff_add_ncard_of_subset hH₀_sub (Set.toFinite H.verts)).symm
      rw [div_le_iff₀ (by linarith)] at hbound₀
      have : Nonempty H.verts := hH_ne.to_subtype
      rw [div_le_iff₀ (Nat.cast_pos.mpr H.coe.one_le_indepNum_of_nonempty)]
      have hrem_nn : (0 : ℝ) ≤ ((H.verts \ H₀.verts).ncard : ℝ) := Nat.cast_nonneg _
      have h0_nn : (0 : ℝ) ≤ (H₀.coe.indepNum : ℝ) := Nat.cast_nonneg _
      calc
        (H.verts.ncard : ℝ)
            = ((H.verts \ H₀.verts).ncard : ℝ) + (H₀.verts.ncard : ℝ) := hpart_v
        _ ≤ ((H.verts \ H₀.verts).ncard : ℝ) + (H₀.coe.indepNum : ℝ) * (4 + δ') := by
              linarith
        _ ≤ ((H.verts \ H₀.verts).ncard : ℝ) * (4 + δ) + (H₀.coe.indepNum : ℝ) * (4 + δ) := by
              nlinarith
        _ = ((H₀.coe.indepNum : ℝ) + ((H.verts \ H₀.verts).ncard : ℝ)) * (4 + δ) := by ring
        _ ≤ (H.coe.indepNum : ℝ) * (4 + δ) :=
              mul_le_mul_of_nonneg_right hind_le (by linarith)
        _ = (4 + δ) * (H.coe.indepNum : ℝ) := mul_comm _ _
    · have hempty_E : H.edgeSet = ∅ := by
        rw [← hH₀_edges]
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hadj; exact hH₀_ne ⟨u, H₀.edge_vert hadj⟩
      have hInd_all : H.coe.IsIndepSet ((Finset.univ : Finset H.verts) : Set H.verts) := by
        intro x _ y _ _ hadj
        have he : s(x.1, y.1) ∈ H.edgeSet := Subgraph.mem_edgeSet.mpr hadj
        rw [hempty_E] at he; exact he
      have hind_ge : (H.verts.ncard : ℝ) ≤ (H.coe.indepNum : ℝ) := by
        have hcard : #(Finset.univ : Finset H.verts) = H.verts.ncard := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ,
            ← Set.ncard_image_of_injective _ Subtype.val_injective, Set.image_univ,
            Subtype.range_coe]
        exact_mod_cast hcard ▸ hInd_all.card_le_indepNum
      have : Nonempty H.verts := hH_ne.to_subtype
      have hind_pos : (0 : ℝ) < (H.coe.indepNum : ℝ) :=
        Nat.cast_pos.mpr H.coe.one_le_indepNum_of_nonempty
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_comm (H.coe.indepNum : ℝ) (4 + δ)]
  · obtain ⟨H₀, _, hH₀_edges, hH₀_no_iso⟩ := restrict_nonisolated_subgraph H
    by_cases hH₀_ne : H₀.verts.Nonempty
    · obtain ⟨_, I, hI_ind, hI_touch⟩ :=
        bounds_no_isolated_of_hasSecFourSparsity hb hδ' hδ'1 h10 B hdisj hB hpos hsp H₀ hH₀_ne
          hH₀_no_iso
      rw [hH₀_edges] at hI_touch
      have h1 : (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ (H.edgeSet.ncard : ℝ) / (4 + δ') :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      exact h1.trans
        ((H.le_weightedIndepNum_degWeight_iff_exists_indepSet_touched).mpr ⟨I, hI_ind, hI_touch⟩)
    · have hempty_E : H.edgeSet = ∅ := by
        rw [← hH₀_edges]
        ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hadj; exact hH₀_ne ⟨u, H₀.edge_vert hadj⟩
      rw [hempty_E, Set.ncard_empty, Nat.cast_zero, zero_div]
      exact G.weightedIndepNum_nonneg H.degWeight

/-- For every fixed `δ > 0`, with probability tending to `1` as `n → ∞`, the unbalanced block
random graph satisfies `G.hallRatio ≤ 4 + δ` and every subgraph `H` of `G` admits an independent
set in `G` touching at least `|E(H)| / (4 + δ)` edges of `H`. -/
theorem tendsto_blockRandomMeasure_hallRatio_and_degWeight {δ : ℝ} (hδ : 0 < δ)
    (B : ∀ n : ℕ, Fin (secFourNumBlocks n) → Finset ℕ)
    (hdisj : ∀ n : ℕ, Pairwise (Disjoint on B n))
    (hB : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, #(B n i) = secFourBlockSizes n i) :
    Filter.Tendsto
      (fun n : ℕ ↦ (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          G.hallRatio ≤ 4 + δ ∧
          ∀ H : G.Subgraph, ∃ I : Finset ↥(blockUnion (B n)),
            G.IsIndepSet (I : Set ↥(blockUnion (B n))) ∧
            (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ)})
      Filter.atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_blockRandomMeasure_hasSecFourSparsity B hdisj hB) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hallRatio_and_degWeight_of_hasSecFourSparsity hδ, hB] with n hdet hBn
  let V := ↥(blockUnion (B n))
  let Good : Set (SimpleGraph V) :=
    {G | G.hallRatio ≤ 4 + δ ∧ ∀ H : G.Subgraph, ∃ I : Finset V,
      G.IsIndepSet (I : Set V) ∧
      (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ)}
  let Sp : Set (SimpleGraph V) := {G | HasSecFourSparsity (B n) (hdisj n) G}
  let PosW : Set (SimpleGraph V) := {G | 0 < inhomogeneousWeight (blockEdgeProb (B n) (hdisj n)) G}
  have hsub : Sp ∩ PosW ⊆ Good := by
    rintro G ⟨hspG, hposG⟩
    obtain ⟨hhall, hdeg⟩ := hdet (B n) (hdisj n) hBn hposG hspG
    exact ⟨hhall, fun H ↦ (H.le_weightedIndepNum_degWeight_iff_exists_indepSet_touched).mp (hdeg H)⟩
  have hae_pos : ∀ᵐ G ∂(blockRandomMeasure (B n) (hdisj n)), G ∈ PosW := by
    rw [blockRandomMeasure_def, ae_iff_inhomogeneousRandomMeasure]
    exact fun _ hpos ↦ hpos
  have hcompl_zero : (blockRandomMeasure (B n) (hdisj n)).real PosWᶜ = 0 := by
    have h0 : blockRandomMeasure (B n) (hdisj n) PosWᶜ = 0 := ae_iff.mp hae_pos
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hSp_le : (blockRandomMeasure (B n) (hdisj n)).real Sp ≤
      (blockRandomMeasure (B n) (hdisj n)).real (Sp ∩ PosW) := by
    have hcov : Sp ⊆ (Sp ∩ PosW) ∪ PosWᶜ := fun G hG ↦ by
      by_cases hp : G ∈ PosW
      · exact Or.inl ⟨hG, hp⟩
      · exact Or.inr hp
    have h1 := measureReal_mono (μ := blockRandomMeasure (B n) (hdisj n)) hcov (measure_ne_top _ _)
    have h2 := measureReal_union_le (μ := blockRandomMeasure (B n) (hdisj n)) (Sp ∩ PosW) PosWᶜ
    linarith
  exact hSp_le.trans (measureReal_mono hsub (measure_ne_top _ _))

end LemmaFourOne

/-! ### 2. Main Theorems and Resolution of Problem 1.4 -/

section MainTheorems

private lemma eventually_log_log_div_le_numBlocks_div :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))) ≤
        (secFourNumBlocks n : ℝ) / (10 * Real.log (secFourNumBlocks n : ℝ)) := by
  have hL2 : ∀ᶠ n : ℕ in Filter.atTop, 100 ≤ Real.log (Real.log (n : ℝ)) :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (Filter.eventually_ge_atTop 100)
  filter_upwards [eventually_secFourParamBounds, hL2] with n hb h100
  have hk_def := secFourNumBlocks_def n
  have hL₁_ge3 : (3 : ℝ) ≤ Real.log (n : ℝ) :=
    (by exact_mod_cast hb.numBlocks_ge_three : (3 : ℝ) ≤ (secFourNumBlocks n : ℝ)).trans
      (secFourNumBlocks_le_log n)
  generalize Real.log (n : ℝ) = L₁ at h100 hk_def hL₁_ge3 ⊢
  generalize hL₂_eq : Real.log L₁ = L₂ at h100 ⊢
  let L₃ : ℝ := Real.log L₂
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_pos : 0 < L₃ := Real.log_pos (by linarith)
  have hlog4_lt : Real.log (4 : ℝ) < 7 / 5 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hdiv_ge : L₂ / 5 + 1 ≤ Real.logb 4 L₁ / 3 := by
    rw [Real.logb, hL₂_eq]
    have h1 : L₂ / (7 / 5) ≤ L₂ / Real.log 4 :=
      div_le_div_of_nonneg_left hL₂_pos.le hlog4_pos hlog4_lt.le
    linarith
  have hk_ge_L2 : L₂ / 5 ≤ (secFourNumBlocks n : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (Real.logb 4 L₁ / 3)
    rw [hk_def]; linarith
  have hk_le_L2 : (secFourNumBlocks n : ℝ) ≤ L₂ := by
    have hfl := Nat.floor_le (div_nonneg
      (Real.logb_nonneg (by norm_num : (1 : ℝ) < 4) (by linarith : (1 : ℝ) ≤ L₁))
      (by norm_num : (0 : ℝ) ≤ 3))
    rw [hk_def]
    have hdiv_le : Real.logb 4 L₁ / 3 ≤ L₂ := by
      rw [Real.logb, hL₂_eq]
      have hlog4_ge1 : 1 ≤ Real.log (4 : ℝ) := by
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      calc
        L₂ / Real.log 4 / 3 ≤ L₂ / 1 / 3 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hL₂_pos.le zero_lt_one hlog4_ge1)
            (by norm_num)
        _ ≤ L₂ := by linarith
    exact hfl.trans hdiv_le
  have hk3 : (3 : ℝ) ≤ (secFourNumBlocks n : ℝ) := by exact_mod_cast hb.numBlocks_ge_three
  have hk_pos : (0 : ℝ) < (secFourNumBlocks n : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (secFourNumBlocks n : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_three_gt_d9]) (Real.log_le_log (by norm_num) hk3)
  have hlogk_le_L3 : Real.log (secFourNumBlocks n : ℝ) ≤ L₃ :=
    Real.log_le_log hk_pos hk_le_L2
  calc
    L₂ / (50 * L₃) = (L₂ / 5) / (10 * L₃) := by ring
    _ ≤ (secFourNumBlocks n : ℝ) / (10 * L₃) :=
          div_le_div_of_nonneg_right hk_ge_L2 (by positivity)
    _ ≤ (secFourNumBlocks n : ℝ) / (10 * Real.log (secFourNumBlocks n : ℝ)) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hlogk_le_L3 (by norm_num))

private lemma tendsto_log_log_div_log_log_log_atTop :
    Filter.Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))))
      Filter.atTop Filter.atTop := by
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt x / 100) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using
      Real.tendsto_sqrt_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 100⁻¹)
  have hbound : Filter.Tendsto (fun x : ℝ ↦ x / (50 * Real.log x)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsqrt
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have hsq : Real.sqrt x ^ (2 : ℕ) = x := Real.sq_sqrt hx_pos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      push_cast; rfl
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    calc
      Real.sqrt x / 100 = x / (100 * Real.sqrt x) := by
        rw [div_eq_div_iff (by norm_num) (by positivity)]
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        calc
          Real.sqrt x * (100 * Real.sqrt x) = 100 * Real.sqrt x ^ 2 := by ring
          _ = 100 * x := by rw [hsq]
          _ = x * 100 := by ring
      _ ≤ x / (50 * Real.log x) :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) (by linarith)
  exact hbound.comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- For every fixed `δ > 0` and every sufficiently large integer `n`, there exists an `n`-vertex
graph `G` with `χ_f(G) ≥ log log n / (50 log log log n)`, `ρ(G) ≤ 4 + δ`, and
`α(G, deg_H) ≥ |E(H)| / (4 + δ)` for every subgraph `H ⊆ G`. -/
theorem exists_graph_fractionalChromaticNumber_hallRatio_degWeight :
    ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
      Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))) ≤
        G.fractionalChromaticNumber ∧
      G.hallRatio ≤ 4 + δ ∧
      ∀ H : G.Subgraph, (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ G.weightedIndepNum H.degWeight := by
  intro δ hδ
  let b : ∀ n : ℕ, Fin (secFourNumBlocks n) → ℕ := fun n i ↦
    max (secFourNumBlocks n) (secFourBlockSizes n i)
  let B : ∀ n : ℕ, Fin (secFourNumBlocks n) → Finset ℕ := fun n ↦
    (exists_pairwise_disjoint_finset_of_sizes (b n)).choose
  have hdisj : ∀ n : ℕ, Pairwise (Disjoint on B n) := fun n ↦
    (exists_pairwise_disjoint_finset_of_sizes (b n)).choose_spec.1
  have hB : ∀ n : ℕ, ∀ i, #(B n i) = b n i := fun n ↦
    (exists_pairwise_disjoint_finset_of_sizes (b n)).choose_spec.2
  have hanti : ∀ n : ℕ, Antitone (fun i : Fin (secFourNumBlocks n) ↦ #(B n i)) :=
    fun n i j hij ↦ by
      dsimp only; rw [hB n i, hB n j]; exact max_le_max_left _ (antitone_secFourBlockSizes n hij)
  have hmin : ∀ n : ℕ, ∀ i : Fin (secFourNumBlocks n), secFourNumBlocks n ≤ #(B n i) := fun n i ↦ by
    rw [hB n i]; exact le_max_left _ _
  have hB_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ i, #(B n i) = secFourBlockSizes n i := by
    filter_upwards [eventually_secFourParamBounds] with n hb i
    rw [hB n i]; exact max_eq_right (hb.size_ge_numBlocks i)
  have hprob_chi := tendsto_blockRandomMeasure_fractionalChromaticNumber_gt
    (l := Filter.atTop) tendsto_secFourNumBlocks_atTop B hdisj hanti hmin
  have hprob_sp := tendsto_blockRandomMeasure_hallRatio_and_degWeight hδ B hdisj hB_ev
  have hgt1 : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) <
      (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          (secFourNumBlocks n : ℝ) / (10 * Real.log (secFourNumBlocks n : ℝ)) <
            G.fractionalChromaticNumber} :=
    hprob_chi.eventually (eventually_gt_nhds (by norm_num))
  have hgt2 : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) <
      (blockRandomMeasure (B n) (hdisj n)).real
        {G : SimpleGraph ↥(blockUnion (B n)) |
          G.hallRatio ≤ 4 + δ ∧
          ∀ H : G.Subgraph, ∃ I : Finset ↥(blockUnion (B n)),
            G.IsIndepSet (I : Set ↥(blockUnion (B n))) ∧
            (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ)} :=
    hprob_sp.eventually (eventually_gt_nhds (by norm_num))
  filter_upwards [eventually_secFourParamBounds, eventually_log_log_div_le_numBlocks_div,
    hB_ev, hgt1, hgt2] with n hb hlog_bound hBn hp1 hp2
  let V := ↥(blockUnion (B n))
  let E₁ : Set (SimpleGraph V) :=
    {G | (secFourNumBlocks n : ℝ) / (10 * Real.log (secFourNumBlocks n : ℝ)) <
      G.fractionalChromaticNumber}
  let E₂ : Set (SimpleGraph V) :=
    {G | G.hallRatio ≤ 4 + δ ∧
      ∀ H : G.Subgraph, ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
        (H.edgeSet.ncard : ℝ) / (4 + δ) ≤ ({e ∈ H.edgeSet | ∃ v ∈ I, v ∈ e}.ncard : ℝ)}
  have hinter_pos : 0 < (blockRandomMeasure (B n) (hdisj n)).real (E₁ ∩ E₂) := by
    have h1 := measureReal_union_le (μ := blockRandomMeasure (B n) (hdisj n)) E₁ E₂
    have h2 : (blockRandomMeasure (B n) (hdisj n)).real (E₁ ∪ E₂) +
        (blockRandomMeasure (B n) (hdisj n)).real (E₁ ∩ E₂) =
        (blockRandomMeasure (B n) (hdisj n)).real E₁ +
        (blockRandomMeasure (B n) (hdisj n)).real E₂ :=
      measureReal_union_add_inter (Set.toFinite E₂).measurableSet
    have h3 : (blockRandomMeasure (B n) (hdisj n)).real (E₁ ∪ E₂) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    linarith
  have hinter_ne : (E₁ ∩ E₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨G₀, hG₀_chi, hG₀_hall, hG₀_deg⟩ := hinter_ne
  have hk_pos : 0 < secFourNumBlocks n := by have := hb.numBlocks_ge_three; omega
  have hb0_pos : 0 < #(B n ⟨0, hk_pos⟩) := by
    rw [hBn]; have := hb.size_ge_numBlocks ⟨0, hk_pos⟩; omega
  have hV_nonempty : Nonempty V := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hb0_pos
    exact ⟨⟨x, mem_blockUnion_iff.mpr ⟨⟨0, hk_pos⟩, hx⟩⟩⟩
  have hcard_le : Fintype.card V ≤ n := by
    rw [fintypeCard_blockUnion (hdisj n)]
    calc
      ∑ i, #(B n i) = ∑ i, secFourBlockSizes n i := Finset.sum_congr rfl fun i _ ↦ hBn i
      _ ≤ n := hb.sum_sizes_le
  let m : ℕ := n - Fintype.card V
  let G_pad : SimpleGraph (V ⊕ Fin m) := G₀ ⊕g (⊥ : SimpleGraph (Fin m))
  let e : (V ⊕ Fin m) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, m]; omega)
  let G : SimpleGraph (Fin n) := SimpleGraph.map e.toEmbedding G_pad
  have hiso : G_pad ≃g G := Iso.map e G_pad
  have hchi_G : Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))) ≤
      G.fractionalChromaticNumber := by
    rw [← hiso.fractionalChromaticNumber_eq, fractionalChromaticNumber_sum_bot_of_nonempty G₀]
    exact hlog_bound.trans hG₀_chi.le
  have hhall_G : G.hallRatio ≤ 4 + δ := by
    rw [← hiso.hallRatio_eq, hallRatio_sum_bot_of_nonempty G₀]
    exact hG₀_hall
  have hc_pos : 0 < 2 * (4 + δ) := by linarith
  have h2div : 2 / (2 * (4 + δ)) = 1 / (4 + δ) := by field_simp
  have hdeg_G₀ : ∀ H : G₀.Subgraph, (H.edgeSet.ncard : ℝ) / (4 + δ) ≤
      G₀.weightedIndepNum H.degWeight := fun H ↦
    (H.le_weightedIndepNum_degWeight_iff_exists_indepSet_touched).mpr (hG₀_deg H)
  have hdeg_G₀' : ∀ H : G₀.Subgraph, H.verts.Nonempty →
      (∑ v : V, H.degWeight v) / G₀.weightedIndepNum H.degWeight ≤ 2 * (4 + δ) :=
    (forall_subgraph_degWeight_div_le_iff_mul_ncard_edgeSet hc_pos).mpr fun H ↦ by
      rw [h2div, one_div_mul_eq_div]; exact hdeg_G₀ H
  have hdeg_pad : ∀ H : G_pad.Subgraph, H.verts.Nonempty →
      (∑ x : V ⊕ Fin m, H.degWeight x) / G_pad.weightedIndepNum H.degWeight ≤ 2 * (4 + δ) :=
    (forall_subgraph_degWeight_sum_bot G₀ hc_pos).mpr hdeg_G₀'
  have hdeg_G' : ∀ H : G.Subgraph, H.verts.Nonempty →
      (∑ v : Fin n, H.degWeight v) / G.weightedIndepNum H.degWeight ≤ 2 * (4 + δ) :=
    (hiso.forall_subgraph_degWeight_iff (2 * (4 + δ))).mp hdeg_pad
  have hdeg_G : ∀ H : G.Subgraph, (H.edgeSet.ncard : ℝ) / (4 + δ) ≤
      G.weightedIndepNum H.degWeight := fun H ↦ by
    have h := (forall_subgraph_degWeight_div_le_iff_mul_ncard_edgeSet hc_pos).mp hdeg_G' H
    rwa [h2div, one_div_mul_eq_div] at h
  exact ⟨G, hchi_G, hhall_G, hdeg_G⟩

/-- Problem 5 of Dvořák, Ossona de Mendez, and Wu: there exists a constant `c > 0` such that
graphs `G` of arbitrarily large fractional chromatic number exist with `ρ(G) ≤ c` and
`α(H, deg_H) ≥ |E(H)| / c` for every subgraph `H ⊆ G`. -/
def DvorakDegreeWeightProblem : Prop :=
  ∃ c > (0 : ℝ), ∀ C > (0 : ℝ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    C ≤ G.fractionalChromaticNumber ∧
    G.hallRatio ≤ c ∧
    ∀ H : G.Subgraph, [Fintype H.verts] →
      (H.edgeSet.ncard : ℝ) / c ≤ H.coe.weightedIndepNum (fun u ↦ H.degWeight u.1)

/-- Definitional expansion of `DvorakDegreeWeightProblem`. -/
theorem dvorakDegreeWeightProblem_def :
    DvorakDegreeWeightProblem =
      (∃ c > (0 : ℝ), ∀ C > (0 : ℝ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        C ≤ G.fractionalChromaticNumber ∧
        G.hallRatio ≤ c ∧
        ∀ H : G.Subgraph, [Fintype H.verts] →
          (H.edgeSet.ncard : ℝ) / c ≤ H.coe.weightedIndepNum (fun u ↦ H.degWeight u.1)) := by rfl

/-- Affirmative resolution of `DvorakDegreeWeightProblem` with constant `c = 5`. -/
theorem dvorakDegreeWeightProblem : DvorakDegreeWeightProblem := by
  refine ⟨5, by norm_num, fun C _ ↦ ?_⟩
  have hev_C : ∀ᶠ n : ℕ in Filter.atTop,
      C ≤ Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))) :=
    tendsto_log_log_div_log_log_log_atTop.eventually (Filter.eventually_ge_atTop C)
  obtain ⟨n, hC, G, hchi, hhall, hdeg⟩ :=
    (hev_C.and (exists_graph_fractionalChromaticNumber_hallRatio_degWeight 1 zero_lt_one)).exists
  refine ⟨n, G, hC.trans hchi, by linarith, fun H _ ↦ ?_⟩
  have h1 : (H.edgeSet.ncard : ℝ) / 5 ≤ G.weightedIndepNum H.degWeight := by
    have := hdeg H; linarith
  exact h1.trans H.weightedIndepNum_degWeight_le_coe

/-- Graphs with bounded Hall ratio (`ρ(G) ≤ 18`) and arbitrarily large fractional chromatic
number exist for every threshold `C > 0`. -/
theorem exists_graph_fractionalChromaticNumber_ge_and_hallRatio_le_eighteen :
    ∀ C > (0 : ℝ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      C ≤ G.fractionalChromaticNumber ∧ G.hallRatio ≤ 18 := by
  intro C _
  have hev_C : ∀ᶠ n : ℕ in Filter.atTop,
      C ≤ Real.log (Real.log (n : ℝ)) / (50 * Real.log (Real.log (Real.log (n : ℝ)))) :=
    tendsto_log_log_div_log_log_log_atTop.eventually (Filter.eventually_ge_atTop C)
  obtain ⟨n, hCn, G, hchi, hhall, _⟩ :=
    (hev_C.and (exists_graph_fractionalChromaticNumber_hallRatio_degWeight 1 zero_lt_one)).exists
  exact ⟨n, G, hCn.trans hchi, by linarith⟩

end MainTheorems

end Papers.arxiv_2411_16465
