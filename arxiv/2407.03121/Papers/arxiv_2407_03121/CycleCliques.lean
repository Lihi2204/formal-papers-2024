module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.HypergraphRegularity.ContainerTransference
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2407_03121.CycleBucketing

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Dependent Random Choice, Spencer's Hypergraph Bound, and Cycle-vs-Clique Theorems

This module formalizes Section 3 (together with Theorem 2 from Section 1) of Dhruv Mubayi and
Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs* (`arXiv:2407.03121v1`,
lines 120–124 and 226–362):

1. **Dependent random choice (`\label{drc}`, Lemma 2, lines 305–310)**:
   `exists_subset_commonNeighbors_ge_of_interedges_ge` and its disjoint-part specialization
   `exists_subset_commonNeighbors_ge_of_disjoint_interedges_ge`.
2. **Hypergraph strong independent sets and average-degree threshold (`\label{spencer}`, Lemma 3,
   lines 312–314)**:
   counterexamples (`not_forall_exists_isStrongIndep_of_pos_avgDegree`, both at $k = 2, n = 4$ and
   on the $3$-cycle hypergraph of a connected $K_4$-free $10$-vertex graph) showing that
   Spencer's lower bound $(1 - 1/k) n / d^{1/(k-1)}$ requires clamping average degree at $1$ when
   $0 < d < 1$, together with the sharp repaired bounds
   `exists_isStrongIndep_card_ge_max_avgDegree` and
   `exists_isStrongIndep_card_ge_of_one_le_avgDegree`.
3. **Polynomial savings for $f_{F, K_4}(n)$ when $F$ contains a cycle (`\label{c4}`, Theorem 5,
   lines 230–233 and 319–361)**:
   `exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained` and
   `exists_eps_gt_div_hundred_erdosRogers_completeGraph_four`.
4. **Polynomial savings for $f_{F, K_s}(n)$ (`s ≥ 4`) when $F$ contains a cycle (`\label{c4k4}`,
   Theorem 2, lines 120–124 and 235–254)**:
   `exists_rpow_le_erdosRogers_completeGraph_of_cycleGraph_isContained`.

## Main declarations

- `card_interedges_eq_card_edgeFinset_filter_of_disjoint`,
  `exists_subset_commonNeighbors_ge_of_interedges_ge`,
  `exists_subset_commonNeighbors_ge_of_disjoint_interedges_ge`
- `not_forall_exists_isStrongIndep_of_pos_avgDegree`,
  `exists_isStrongIndep_card_ge_max_avgDegree`,
  `exists_isStrongIndep_card_ge_of_one_le_avgDegree`
- `exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained`,
  `exists_eps_gt_div_hundred_erdosRogers_completeGraph_four`
- `exists_rpow_le_erdosRogers_completeGraph_of_cycleGraph_isContained`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Sections 1 and 3):
  - `\label{drc}` (Lemma 2, lines 305–310):
    `exists_subset_commonNeighbors_ge_of_interedges_ge`,
    `exists_subset_commonNeighbors_ge_of_disjoint_interedges_ge`.
  - `\label{spencer}` (Lemma 3, lines 312–314):
    `not_forall_exists_isStrongIndep_of_pos_avgDegree`,
    `exists_isStrongIndep_card_ge_max_avgDegree`,
    `exists_isStrongIndep_card_ge_of_one_le_avgDegree`.
  - `\label{c4}` (Theorem 5, lines 230–233 and 319–361):
    `exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained`,
    `exists_eps_gt_div_hundred_erdosRogers_completeGraph_four`.
  - `\label{c4k4}` (Theorem 2, lines 120–124 and 235–254):
    `exists_rpow_le_erdosRogers_completeGraph_of_cycleGraph_isContained`.

## Formalization Notes

- `\label{spencer}` (`arXiv:2407.03121v1`, Lemma 3, lines 312–314): states the independent-set
  lower bound $(1 - 1/k) n / d^{1/(k-1)}$ under $d > 0$ rather than $d \ge 1$ (or
  $\max(d, 1)$). When $0 < d < (1 - 1/k)^{k - 1}$, the expression $(1 - 1/k) n / d^{1/(k-1)}$
  strictly exceeds $n = |V|$; see `not_forall_exists_isStrongIndep_of_pos_avgDegree` and the
  repaired bounds `exists_isStrongIndep_card_ge_max_avgDegree` and
  `exists_isStrongIndep_card_ge_of_one_le_avgDegree`.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset Filter SimpleGraph TauCeti TauCeti.UniformHypergraph
open scoped Asymptotics

/-! ### 1. Dependent Random Choice -/

section DependentRandomChoice

/-- When `X` and `Y` are disjoint vertex subsets of a finite graph `G`, `#(G.interedges X Y)`
equals the number of unordered edges `{x, y} ∈ G.edgeFinset` with `x ∈ X` and `y ∈ Y`. -/
theorem card_interedges_eq_card_edgeFinset_filter_of_disjoint {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (hdisj : Disjoint X Y) :
    #(G.interedges X Y) = #(G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)) := by
  refine card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hadj⟩ := G.mem_interedges_iff.mp hp
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, x, hx, y, hy, rfl⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
    have hx₁ : x₁ ∈ X := (G.mem_interedges_iff.mp hp₁).1
    have hy₂ : y₂ ∈ Y := (G.mem_interedges_iff.mp hp₂).2.1
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hx₁ hy₂)
  · intro e he
    rcases (mem_filter.mp he).2 with ⟨x, hx, y, hy, rfl⟩
    have hadj : G.Adj x y := mem_edgeFinset.mp (mem_filter.mp he).1
    exact ⟨(x, y), G.mk_mem_interedges_iff.mpr ⟨hx, hy, hadj⟩, rfl⟩

/-- **Dependent random choice** (general bipartite/ordered-pair form, without requiring `X` and `Y`
to be disjoint): for nonempty finite vertex subsets `X, Y : Finset V`, `0 ≤ γ`, `1 ≤ s`, and
`γ * #X * #Y ≤ #(G.interedges X Y)`, there exists `Z ⊆ Y` of size at least `(1 / 2) * γ ^ s * #Y`
in which every pair of distinct vertices shares at least `γ * #X * (#Y) ^ (-1 / s)` common
neighbors in `X`. -/
theorem exists_subset_commonNeighbors_ge_of_interedges_ge {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (hX : X.Nonempty) (hY : Y.Nonempty) {γ : ℝ}
    (hγ : 0 ≤ γ) {s : ℕ} (hs : 1 ≤ s)
    (he : γ * (#X : ℝ) * (#Y : ℝ) ≤ (#(G.interedges X Y) : ℝ)) :
    ∃ Z ⊆ Y,
      (1 / 2 : ℝ) * γ ^ s * (#Y : ℝ) ≤ (#Z : ℝ) ∧
      ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
        γ * (#X : ℝ) * (#Y : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) ≤
          (#(X.filter fun x ↦ G.Adj z₁ x ∧ G.Adj z₂ x) : ℝ) := by
  classical
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY.card_pos
  let Ω : Finset (Fin s → V) := Fintype.piFinset fun _ : Fin s ↦ X
  have hΩ_card : #Ω = #X ^ s := by simp [Ω]
  have hΩ_ne : Ω.Nonempty := by
    rw [← card_pos, hΩ_card]
    exact pow_pos hX.card_pos s
  let YT (T : Fin s → V) : Finset V := Y.filter fun y ↦ ∀ i : Fin s, G.Adj y (T i)
  have hsum_YT_nat : ∑ T ∈ Ω, #(YT T) = ∑ y ∈ Y, #(nbIn G X y) ^ s := by
    have h1 : ∀ T ∈ Ω, #(YT T) = ∑ y ∈ Y, if ∀ i : Fin s, G.Adj y (T i) then 1 else 0 :=
      fun T _ ↦ card_filter _ _
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← card_filter]
    have hpi : Ω.filter (fun T ↦ ∀ i : Fin s, G.Adj y (T i)) =
        Fintype.piFinset fun _ : Fin s ↦ nbIn G X y := by
      ext T
      simp only [Ω, nbIn_def, mem_filter, Fintype.mem_piFinset, forall_and]
    rw [hpi, Fintype.card_piFinset, prod_const, card_fin]
  have hsum_YT_ge : γ ^ s * (#X : ℝ) ^ s * (#Y : ℝ) ≤ ∑ T ∈ Ω, (#(YT T) : ℝ) := by
    have hmean_ge : γ * (#X : ℝ) ≤ ∑ y ∈ Y, (#Y : ℝ)⁻¹ * (#(nbIn G X y) : ℝ) := by
      rw [← mul_sum]
      have hdeg_sum : (∑ y ∈ Y, (#(nbIn G X y) : ℝ)) = (#(G.interedges X Y) : ℝ) := by
        exact_mod_cast (card_interedges_eq_sum_right G X Y).symm
      rw [hdeg_sum, inv_mul_eq_div, le_div_iff₀ hY_pos]
      exact he
    have hjensen :
        (∑ y ∈ Y, (#Y : ℝ)⁻¹ * (#(nbIn G X y) : ℝ)) ^ s ≤
          ∑ y ∈ Y, (#Y : ℝ)⁻¹ * (#(nbIn G X y) : ℝ) ^ s :=
      Real.pow_arith_mean_le_arith_mean_pow Y (fun _ ↦ (#Y : ℝ)⁻¹)
        (fun y ↦ (#(nbIn G X y) : ℝ)) (fun _ _ ↦ by positivity)
        (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hY_pos.ne'])
        (fun _ _ ↦ Nat.cast_nonneg _) s
    have hpow := (pow_le_pow_left₀ (by positivity) hmean_ge s).trans hjensen
    rw [← mul_sum, mul_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hY_pos.le
    have hcancel : (#Y : ℝ) * ((#Y : ℝ)⁻¹ * ∑ y ∈ Y, (#(nbIn G X y) : ℝ) ^ s) =
        ∑ y ∈ Y, (#(nbIn G X y) : ℝ) ^ s := by
      rw [← mul_assoc, mul_inv_cancel₀ hY_pos.ne', one_mul]
    rw [hcancel] at hmul
    have hcast : (∑ y ∈ Y, (#(nbIn G X y) : ℝ) ^ s) = ∑ T ∈ Ω, (#(YT T) : ℝ) := by
      exact_mod_cast hsum_YT_nat.symm
    linarith
  let m : ℝ := γ * (#X : ℝ) * (#Y : ℝ) ^ (-(1 : ℝ) / (s : ℝ))
  let CN (P : Finset V) : Finset V := X.filter fun x ↦ ∀ z ∈ P, G.Adj z x
  let Bad : Finset (Finset V) := (Y.powersetCard 2).filter fun P ↦ (#(CN P) : ℝ) < m
  let BadT (T : Fin s → V) : Finset (Finset V) := Bad.filter fun P ↦ P ⊆ YT T
  have hsum_Bad_nat : ∑ T ∈ Ω, #(BadT T) = ∑ P ∈ Bad, #(CN P) ^ s := by
    have h1 : ∀ T ∈ Ω, #(BadT T) = ∑ P ∈ Bad, if P ⊆ YT T then 1 else 0 :=
      fun T _ ↦ card_filter _ _
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun P hP ↦ ?_
    have hPY : P ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hP).1).1
    rw [← card_filter]
    have hpi : Ω.filter (fun T ↦ P ⊆ YT T) = Fintype.piFinset fun _ : Fin s ↦ CN P := by
      ext T
      simp only [Ω, YT, CN, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun ⟨hTX, hsub⟩ i ↦ ⟨hTX i, fun z hz ↦ (mem_filter.mp (hsub hz)).2 i⟩,
        fun h ↦ ⟨fun i ↦ (h i).1, fun z hz ↦ mem_filter.mpr ⟨hPY hz, fun i ↦ (h i).2 z hz⟩⟩⟩
    rw [hpi, Fintype.card_piFinset, prod_const, card_fin]
  have hm_pow : m ^ s = γ ^ s * (#X : ℝ) ^ s / (#Y : ℝ) := by
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · have hs_ne : s ≠ 0 := by omega
      simp [m, zero_pow hs_ne]
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      dsimp [m]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((#Y : ℝ) ^ _), ← Real.rpow_mul hY_pos.le,
        neg_div, neg_mul, div_mul_cancel₀ _ hs_pos.ne', Real.rpow_neg_one, ← div_eq_mul_inv]
  have hBad_card_le : (#Bad : ℝ) ≤ (#Y : ℝ) ^ 2 / 2 := by
    have h1 : #Bad ≤ (#Y).choose 2 :=
      (card_le_card (filter_subset _ _)).trans_eq (card_powersetCard 2 Y)
    have h2 : 2 * (#Y).choose 2 ≤ #Y ^ 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 * (#Y * (#Y - 1) / 2) ≤ #Y * (#Y - 1) := Nat.mul_div_le _ 2
      have hmul : #Y * (#Y - 1) ≤ #Y ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul_left (#Y) (Nat.sub_le (#Y) 1)
      exact hdiv.trans hmul
    have h2' : (2 : ℝ) * (#Bad : ℝ) ≤ (#Y : ℝ) ^ 2 := by
      have : 2 * #Bad ≤ #Y ^ 2 := (Nat.mul_le_mul_left 2 h1).trans h2
      exact_mod_cast this
    linarith
  have hsum_Bad_le : ∑ T ∈ Ω, (#(BadT T) : ℝ) ≤ (1 / 2 : ℝ) * γ ^ s * (#X : ℝ) ^ s * (#Y : ℝ) := by
    have hcast : ∑ T ∈ Ω, (#(BadT T) : ℝ) = ∑ P ∈ Bad, (#(CN P) : ℝ) ^ s := by
      exact_mod_cast hsum_Bad_nat
    rw [hcast]
    calc ∑ P ∈ Bad, (#(CN P) : ℝ) ^ s
        ≤ ∑ _P ∈ Bad, m ^ s := sum_le_sum fun P hP ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (mem_filter.mp hP).2.le s
      _ = (#Bad : ℝ) * m ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((#Y : ℝ) ^ 2 / 2) * (γ ^ s * (#X : ℝ) ^ s / (#Y : ℝ)) := by
          rw [hm_pow]; gcongr
      _ = (1 / 2 : ℝ) * γ ^ s * (#X : ℝ) ^ s * (#Y : ℝ) := by
          field_simp
  obtain ⟨T₀, _, hT₀⟩ :
      ∃ T₀ ∈ Ω, (1 / 2 : ℝ) * γ ^ s * (#Y : ℝ) ≤ (#(YT T₀) : ℝ) - (#(BadT T₀) : ℝ) := by
    by_contra! hlt
    have hstrict :
        ∑ T ∈ Ω, ((#(YT T) : ℝ) - (#(BadT T) : ℝ)) <
          ∑ _T ∈ Ω, (1 / 2 : ℝ) * γ ^ s * (#Y : ℝ) :=
      sum_lt_sum_of_nonempty hΩ_ne hlt
    rw [sum_sub_distrib, sum_const, hΩ_card, nsmul_eq_mul] at hstrict
    push_cast at hstrict
    linarith
  have hP_ne : ∀ P ∈ BadT T₀, P.Nonempty := fun P hP ↦ by
    rw [← card_pos, (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hP).1).1).2]; omega
  let delVert (x : {P // P ∈ BadT T₀}) : V := (hP_ne x.1 x.2).choose
  have hdel_mem (x : {P // P ∈ BadT T₀}) : delVert x ∈ x.1 := (hP_ne x.1 x.2).choose_spec
  let D : Finset V := (BadT T₀).attach.image delVert
  have hD_sub : D ⊆ YT T₀ := by
    intro v hv
    rcases mem_image.mp hv with ⟨x, -, rfl⟩
    exact (mem_filter.mp x.2).2 (hdel_mem x)
  refine ⟨YT T₀ \ D, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have hD_card : (#D : ℝ) ≤ (#(BadT T₀) : ℝ) :=
      by exact_mod_cast card_image_le.trans_eq card_attach
    rw [card_sdiff_of_subset hD_sub, Nat.cast_sub (card_le_card hD_sub)]
    linarith
  · intro z₁ hz₁ z₂ hz₂ hne
    have hz₁_YT : z₁ ∈ YT T₀ := (mem_sdiff.mp hz₁).1
    have hz₂_YT : z₂ ∈ YT T₀ := (mem_sdiff.mp hz₂).1
    have hP_Y : ({z₁, z₂} : Finset V) ∈ Y.powersetCard 2 :=
      mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨(mem_filter.mp hz₁_YT).1, singleton_subset_iff.mpr (mem_filter.mp hz₂_YT).1⟩,
        card_pair hne⟩
    have hP_not_Bad : ({z₁, z₂} : Finset V) ∉ Bad := by
      intro hBad
      have hBadT : ({z₁, z₂} : Finset V) ∈ BadT T₀ :=
        mem_filter.mpr ⟨hBad, insert_subset_iff.mpr ⟨hz₁_YT, singleton_subset_iff.mpr hz₂_YT⟩⟩
      let x : {P // P ∈ BadT T₀} := ⟨{z₁, z₂}, hBadT⟩
      have hxD : delVert x ∈ D := mem_image.mpr ⟨x, mem_attach _ _, rfl⟩
      rcases mem_insert.mp (hdel_mem x) with h1 | h2
      · exact (mem_sdiff.mp (h1 ▸ hz₁)).2 hxD
      · exact (mem_sdiff.mp ((mem_singleton.mp h2) ▸ hz₂)).2 hxD
    have hm_le : m ≤ (#(CN {z₁, z₂}) : ℝ) := by
      by_contra! hlt
      exact hP_not_Bad (mem_filter.mpr ⟨hP_Y, hlt⟩)
    have hCN_eq : CN {z₁, z₂} = X.filter (fun x ↦ G.Adj z₁ x ∧ G.Adj z₂ x) := by
      ext x
      simp only [CN, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    rwa [← hCN_eq]

/-- Disjoint-set specialization of dependent random choice: if `X` and `Y` are disjoint nonempty
vertex subsets of `G` with `γ * #X * #Y ≤ #(G.interedges X Y)`, there exists `Z ⊆ Y` of size at
least `(1 / 2) * γ ^ s * #Y` in which every pair of distinct vertices shares at least
`γ * #X * (#Y) ^ (-1 / s)` common neighbors in `X`. -/
theorem exists_subset_commonNeighbors_ge_of_disjoint_interedges_ge {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {X Y : Finset V} (_hdisj : Disjoint X Y) (hX : X.Nonempty)
    (hY : Y.Nonempty) {γ : ℝ} (hγ : 0 ≤ γ) {s : ℕ} (hs : 1 ≤ s)
    (he : γ * (#X : ℝ) * (#Y : ℝ) ≤ (#(G.interedges X Y) : ℝ)) :
    ∃ Z ⊆ Y,
      (1 / 2 : ℝ) * γ ^ s * (#Y : ℝ) ≤ (#Z : ℝ) ∧
      ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
        γ * (#X : ℝ) * (#Y : ℝ) ^ (-(1 : ℝ) / (s : ℝ)) ≤
          (#(X.filter fun x ↦ G.Adj z₁ x ∧ G.Adj z₂ x) : ℝ) :=
  exists_subset_commonNeighbors_ge_of_interedges_ge G hX hY hγ hs he

end DependentRandomChoice

/-! ### 2. Hypergraph Independent Sets: Low-Average-Degree Counterexamples & Sharp Repair -/

section SpencerBound

private def tadpoleTenGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u.val ≤ 2 ∧ v.val ≤ 2 ∧ u ≠ v) ∨ (u.val ≥ 2 ∧ v.val = u.val + 1) ∨
      (v.val ≥ 2 ∧ u.val = v.val + 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hne⟩ | h1 | h2
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun v h ↦ by rcases h with ⟨_, _, hne⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega⟩

private instance instDecidableRelTadpoleTenGraph : DecidableRel tadpoleTenGraph.Adj := fun u v ↦ by
  unfold tadpoleTenGraph; infer_instance

private lemma connected_tadpoleTenGraph : tadpoleTenGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ m : ℕ, (hm : m < 10) → tadpoleTenGraph.Reachable 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl 0
    | succ m ih =>
      intro hm
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with h0 | h1 | hm2
      · subst h0
        rw [show (⟨0 + 1, hm⟩ : Fin 10) = 1 from Fin.ext rfl]
        exact SimpleGraph.Adj.reachable (by decide)
      · subst h1
        rw [show (⟨1 + 1, hm⟩ : Fin 10) = 2 from Fin.ext rfl]
        exact SimpleGraph.Adj.reachable (by decide)
      · exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hm2, rfl⟩)))
  exact (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)

private lemma completeGraph_four_free_tadpoleTenGraph :
    (⊤ : SimpleGraph (Fin 4)).Free tadpoleTenGraph := by
  rintro ⟨c⟩
  have hdeg_ge3 : ∀ i : Fin 4, 3 ≤ tadpoleTenGraph.degree (c i) := by
    intro i
    let S : Finset (Fin 10) := ((univ : Finset (Fin 4)).erase i).image c
    have hsub : S ⊆ tadpoleTenGraph.neighborFinset (c i) := by
      intro w hw
      rcases mem_image.mp hw with ⟨j, hj, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact c.toHom.map_adj ((SimpleGraph.top_adj i j).mpr (mem_erase.mp hj).1.symm)
    have hcard : #S = 3 := by
      have hinj : Function.Injective (c : Fin 4 → Fin 10) := c.injective
      rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ i)]
      decide
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard]
    exact card_le_card hsub
  have honly2 : ∀ u : Fin 10, 3 ≤ tadpoleTenGraph.degree u → u = 2 := by
    decide
  have h02 : c 0 = 2 := honly2 (c 0) (hdeg_ge3 0)
  have h12 : c 1 = 2 := honly2 (c 1) (hdeg_ge3 1)
  exact absurd (c.injective (h02.trans h12.symm)) (by decide)

private def tadpoleCycleHypergraph : UniformHypergraph 3 (Fin 10) where
  edges := ((univ : Finset (Fin 10)).powersetCard 3).filter fun S ↦
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → tadpoleTenGraph.Adj u v
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma edges_tadpoleCycleHypergraph :
    tadpoleCycleHypergraph.edges = {{0, 1, 2}} := by
  ext S
  change S ∈ ((univ : Finset (Fin 10)).powersetCard 3).filter
    (fun S ↦ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → tadpoleTenGraph.Adj u v) ↔ S ∈ ({{0, 1, 2}} : Finset _)
  rw [mem_filter, mem_powersetCard, mem_singleton]
  refine ⟨fun ⟨⟨_, hcard⟩, hclique⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have hsub : S ⊆ {0, 1, 2} := by
      intro x hx
      let m := S.max' ⟨x, hx⟩
      have hmS : m ∈ S := max'_mem S ⟨x, hx⟩
      have hxm : x ≤ m := le_max' S x hx
      have hm_le2 : m.val ≤ 2 := by
        by_contra! hm3
        have hsub_m : S.erase m ⊆ {⟨m.val - 1, by omega⟩} := by
          intro y hy
          rcases mem_erase.mp hy with ⟨hym, hyS⟩
          have hym_le : y ≤ m := le_max' S y hyS
          have hym_lt : y.val < m.val :=
            lt_of_le_of_ne (Fin.le_def.mp hym_le) (fun h ↦ hym (Fin.ext h))
          have hadj := hclique y hyS m hmS hym
          rw [mem_singleton]
          ext
          rcases hadj with ⟨_, hm2, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ <;> dsimp at * <;> omega
        have hcard_erase : #(S.erase m) = 2 := by rw [card_erase_of_mem hmS, hcard]
        have hle1 : #(S.erase m) ≤ 1 := (card_le_card hsub_m).trans_eq (card_singleton _)
        omega
      have hx_le2 : x.val ≤ 2 := le_trans (Fin.le_def.mp hxm) hm_le2
      rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h0 | h1 | h2
      · rw [show x = 0 from Fin.ext h0]; decide
      · rw [show x = 1 from Fin.ext h1]; decide
      · rw [show x = 2 from Fin.ext h2]; decide
    exact eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  · subst hEq
    refine ⟨⟨subset_univ _, by decide⟩, ?_⟩
    decide

/-- Counterexamples to the unguarded `0 < H.avgDegree` Spencer bound:
1. At `k = 2, n = 4`, the single-edge `2`-uniform hypergraph `{{0, 1}}` on `Fin 4` has average
   degree `1 / 2 > 0`, `(1 - 1 / 2) * 4 / (1 / 2) ^ 1 = 4`, and maximum strong independent set
   size `3 < 4`.
2. At `k = 3, n = 10` (in the intended domain of cycle hypergraphs of connected $K_4$-free graphs),
   there exists a connected $K_4$-free graph on `Fin 10` whose $3$-cycle hypergraph `H` has
   `0 < H.avgDegree` (`d = 3 / 10`), whereas `(1 - 1 / 3) * 10 / d ^ (1 / 2) > 10 = |V|`, so no
   subset of `Fin 10` can reach the unguarded bound. -/
theorem not_forall_exists_isStrongIndep_of_pos_avgDegree :
    (∃ H : UniformHypergraph 2 (Fin 4), 0 < H.avgDegree ∧
      ¬ ∃ I : Finset (Fin 4), H.IsStrongIndep I ∧
        (1 - 1 / (2 : ℝ)) * (Fintype.card (Fin 4) : ℝ) /
          H.avgDegree ^ ((1 : ℝ) / ((2 : ℝ) - 1)) ≤ (#I : ℝ)) ∧
    (∃ (G : SimpleGraph (Fin 10)) (H : UniformHypergraph 3 (Fin 10)),
      G.Connected ∧ (⊤ : SimpleGraph (Fin 4)).Free G ∧
      (∀ e : Finset (Fin 10), e ∈ H.edges ↔
        #e = 3 ∧ SimpleGraph.cycleGraph 3 ⊑ G.induce (e : Set (Fin 10))) ∧
      0 < H.avgDegree ∧
      (Fintype.card (Fin 10) : ℝ) <
        (1 - 1 / (3 : ℝ)) * (Fintype.card (Fin 10) : ℝ) /
          H.avgDegree ^ ((1 : ℝ) / ((3 : ℝ) - 1)) ∧
      ¬ ∃ I : Finset (Fin 10), H.IsStrongIndep I ∧
        (1 - 1 / (3 : ℝ)) * (Fintype.card (Fin 10) : ℝ) /
          H.avgDegree ^ ((1 : ℝ) / ((3 : ℝ) - 1)) ≤ (#I : ℝ)) := by
  refine ⟨?_, ?_⟩
  · let H₂ : UniformHypergraph 2 (Fin 4) :=
      ⟨{{0, 1}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩
    have havg : H₂.avgDegree = 1 / 2 := by
      rw [avgDegree_def, Fintype.card_fin]
      have hcard : #H₂.edges = 1 := by decide
      rw [hcard]; norm_num
    refine ⟨H₂, by rw [havg]; norm_num, ?_⟩
    rintro ⟨I, hInd, hle⟩
    rw [havg, Fintype.card_fin] at hle
    norm_num at hle
    have hcard4 : 4 ≤ #I := by exact_mod_cast hle
    have hI_univ : I = univ := eq_of_subset_of_card_le (subset_univ I) (by simpa using hcard4)
    exact (H₂.isStrongIndep_iff.mp hInd) {0, 1} (by simp [H₂]) (hI_univ ▸ subset_univ _)
  · refine ⟨tadpoleTenGraph, tadpoleCycleHypergraph, connected_tadpoleTenGraph,
      completeGraph_four_free_tadpoleTenGraph, ?_, ?_, ?_, ?_⟩
    · intro e
      change e ∈ ((univ : Finset (Fin 10)).powersetCard 3).filter
        (fun S ↦ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → tadpoleTenGraph.Adj u v) ↔ _
      rw [mem_filter, mem_powersetCard]
      refine ⟨fun ⟨⟨_, hcard⟩, hcl⟩ ↦ ⟨hcard, ?_⟩, fun ⟨hcard, ⟨c⟩⟩ ↦ ⟨⟨subset_univ _, hcard⟩, ?_⟩⟩
      · let eqv : Fin 3 ≃ e :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
        refine ⟨⟨⟨eqv, fun {i j} hij ↦ ?_⟩, eqv.injective⟩⟩
        exact hcl (eqv i).1 (eqv i).2 (eqv j).1 (eqv j).2
          (fun h ↦ hij.ne (eqv.injective (Subtype.ext h)))
      · intro u hu v hv huv
        let img : Finset (Fin 10) := (univ : Finset (Fin 3)).image fun i ↦ (c i).1
        have himg_sub : img ⊆ e := by
          intro z hz; rcases mem_image.mp hz with ⟨i, -, rfl⟩; exact (c i).2
        have himg_card : #img = 3 :=
          (card_image_of_injective _ (fun i j h ↦ c.injective (Subtype.ext h))).trans (by simp)
        have himg_eq : img = e := eq_of_subset_of_card_le himg_sub (by omega)
        rcases mem_image.mp (himg_eq.symm ▸ hu) with ⟨i, -, rfl⟩
        rcases mem_image.mp (himg_eq.symm ▸ hv) with ⟨j, -, rfl⟩
        have hij : i ≠ j := fun h ↦ huv (congrArg (fun k ↦ (c k).1) h)
        have hadjC : (SimpleGraph.cycleGraph 3).Adj i j := by
          rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj]; exact hij
        exact c.toHom.map_adj hadjC
    · rw [avgDegree_def, edges_tadpoleCycleHypergraph, card_singleton, Fintype.card_fin]
      norm_num
    · have havg : tadpoleCycleHypergraph.avgDegree = 3 / 10 := by
        rw [avgDegree_def, edges_tadpoleCycleHypergraph, card_singleton, Fintype.card_fin]
        norm_num
      rw [havg, Fintype.card_fin]
      have hpow_pos : (0 : ℝ) < (3 / 10 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) := by positivity
      rw [lt_div_iff₀ hpow_pos]
      have hsq :
          (↑(10 : ℕ) * (3 / 10 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1))) ^ 2 <
            ((1 - 1 / (3 : ℝ)) * ↑(10 : ℕ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((3 / 10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [show 0 ≤ (1 - 1 / (3 : ℝ)) * (10 : ℝ) by norm_num]
    · have havg : tadpoleCycleHypergraph.avgDegree = 3 / 10 := by
        rw [avgDegree_def, edges_tadpoleCycleHypergraph, card_singleton, Fintype.card_fin]
        norm_num
      rintro ⟨I, -, hle⟩
      have hI_le : (#I : ℝ) ≤ (Fintype.card (Fin 10) : ℝ) := by
        exact_mod_cast (card_le_univ I)
      have hpow_pos : (0 : ℝ) < (3 / 10 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) := by positivity
      rw [havg, Fintype.card_fin] at hle
      rw [Fintype.card_fin] at hI_le
      have hmul : (1 - 1 / (3 : ℝ)) * 10 ≤ 10 * (3 / 10 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1)) := by
        have := (div_le_iff₀ hpow_pos).mp (hle.trans hI_le)
        linarith
      have hsq :
          (10 * (3 / 10 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1))) ^ 2 <
            ((1 - 1 / (3 : ℝ)) * 10) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((3 / 10 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (1 - 1 / (3 : ℝ)) * 10) hmul 2]

/-- **Sharp Spencer hypergraph independent-set bound** (clamped at `max H.avgDegree 1` so it holds
for all average degrees, including `0 ≤ H.avgDegree < 1`): for every `2 ≤ k` and every `k`-uniform
hypergraph `H` on a nonempty finite vertex type `V`, there exists a strong independent set
`I : Finset V` of size at least `(1 - 1 / k) * |V| / (max H.avgDegree 1) ^ (1 / (k - 1))`. -/
theorem exists_isStrongIndep_card_ge_max_avgDegree {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (H : UniformHypergraph k V) (hk : 2 ≤ k) :
    ∃ I : Finset V, H.IsStrongIndep I ∧
      (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) /
          (max H.avgDegree 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ (#I : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set D : ℝ := max H.avgDegree 1
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := by linarith
  set q : ℝ := D ^ (-(1 : ℝ) / ((k : ℝ) - 1))
  have hq0 : 0 ≤ q := Real.rpow_nonneg hD_pos.le _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD_ge1
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk1_pos.le)
  obtain ⟨I, hInd, hI_ge⟩ := H.exists_isStrongIndep_card_ge (by omega) hq0 hq1
  refine ⟨I, hInd, ?_⟩
  have hedges_le : (#H.edges : ℝ) ≤ D * (Fintype.card V : ℝ) / (k : ℝ) := by
    have havg_le : H.avgDegree ≤ D := le_max_left _ _
    rw [avgDegree_def, div_le_iff₀ hn_pos] at havg_le
    rw [le_div_iff₀ hk_pos]
    linarith
  have hqkD : q ^ k * D = q := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, ← Real.rpow_add_one hD_pos.ne']
    congr 1
    field_simp
    ring
  have hsub_ge :
      (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) * q ≤
        q * (Fintype.card V : ℝ) - q ^ k * (#H.edges : ℝ) := by
    have hmul : q ^ k * (#H.edges : ℝ) ≤ q ^ k * (D * (Fintype.card V : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hedges_le (pow_nonneg hq0 k)
    have hrw : q ^ k * (D * (Fintype.card V : ℝ) / (k : ℝ)) =
        q * (Fintype.card V : ℝ) / (k : ℝ) := by
      rw [← mul_div_assoc, ← mul_assoc, hqkD]
    linarith [show (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) * q =
      q * (Fintype.card V : ℝ) - q * (Fintype.card V : ℝ) / (k : ℝ) by ring]
  have hq_div :
      (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) / D ^ ((1 : ℝ) / ((k : ℝ) - 1)) =
        (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) * q := by
    dsimp [q]
    rw [neg_div, Real.rpow_neg hD_pos.le, div_eq_mul_inv]
  exact (hq_div.trans_le hsub_ge).trans hI_ge

/-- Specialization of Spencer's hypergraph independent-set bound when `1 ≤ H.avgDegree`: every
`k`-uniform hypergraph (`2 ≤ k`) on a nonempty finite vertex type `V` with `1 ≤ H.avgDegree`
contains a strong independent set of size at least
`(1 - 1 / k) * |V| / H.avgDegree ^ (1 / (k - 1))`. -/
theorem exists_isStrongIndep_card_ge_of_one_le_avgDegree {k : ℕ} {V : Type*} [Fintype V]
    [Nonempty V] (H : UniformHypergraph k V) (hk : 2 ≤ k) (hd : 1 ≤ H.avgDegree) :
    ∃ I : Finset V, H.IsStrongIndep I ∧
      (1 - 1 / (k : ℝ)) * (Fintype.card V : ℝ) /
          H.avgDegree ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤ (#I : ℝ) := by
  obtain ⟨I, hInd, hI⟩ := exists_isStrongIndep_card_ge_max_avgDegree H hk
  exact ⟨I, hInd, by rwa [max_eq_left hd] at hI⟩

end SpencerBound

/-! ### 3. Cycle-vs-Clique Polynomial Savings (Theorems 5 and 2) -/

section CycleCliqueLowerBound

private lemma cycleGraph_free_induce_of_isIndepSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {I : Set V} (hI : G.IsIndepSet I) :
    (cycleGraph k).Free (G.induce I) := by
  rintro ⟨c⟩
  have : NeZero k := ⟨by omega⟩
  let u : Fin k := ⟨0, by omega⟩
  let w : Fin k := ⟨1, by omega⟩
  have huw : (cycleGraph k).Adj u w := by
    have h01 : u + 1 = w := by
      ext; simp [u, w, Nat.mod_eq_of_lt (by omega : 1 < k)]
    rw [← h01]; exact TauCeti.cycleGraph_adj_add_one hk u
  have hadj : G.Adj (c u).1 (c w).1 := c.toHom.map_adj huw
  exact hI (c u).2 (c w).2 (G.ne_of_adj hadj) hadj

private lemma completeGraph_free_induce_subset {V : Type*} (G : SimpleGraph V)
    {s : ℕ} (hfree : (⊤ : SimpleGraph (Fin (s + 1))).Free G) (v₀ : V)
    (N : Finset V) (hN : ∀ w ∈ N, G.Adj v₀ w) :
    (⊤ : SimpleGraph (Fin s)).Free (G.induce (N : Set V)) := by
  rintro ⟨c⟩
  let f : Fin (s + 1) → V := Fin.cases v₀ (fun i ↦ (c i).1)
  have hf_succ : ∀ i : Fin s, f i.succ = (c i).1 := fun _ ↦ rfl
  have hadj0 : ∀ i : Fin s, G.Adj v₀ (c i).1 := fun i ↦ hN _ (mem_coe.mp (c i).2)
  have hf_inj : Function.Injective f := by
    intro a b hEq
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · exact hb.symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hb
        have hj := hadj0 j
        rw [← hf_succ j, ← hEq] at hj
        exact False.elim (G.loopless.irrefl v₀ hj)
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha
      by_cases hb : b = 0
      · subst hb
        have hi := hadj0 i
        rw [← hf_succ i, hEq] at hi
        exact False.elim (G.loopless.irrefl v₀ hi)
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hb
        rw [hf_succ i, hf_succ j] at hEq
        exact congrArg Fin.succ (c.injective (Subtype.ext hEq))
  apply hfree
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩⟩
  have hne : a ≠ b := (top_adj a b).mp hab
  by_cases ha : a = 0
  · subst ha
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
    exact hadj0 j
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr ha
    by_cases hb : b = 0
    · subst hb
      exact (hadj0 i).symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hb
      have hij : i ≠ j := fun h ↦ hne (congrArg Fin.succ h)
      exact c.toHom.map_adj ((top_adj i j).mpr hij)

private lemma isIndepSet_commonNeighbors_of_completeGraph_four_free {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (⊤ : SimpleGraph (Fin 4)).Free G)
    (X : Finset V) {z₁ z₂ : V} (hz : G.Adj z₁ z₂) :
    G.IsIndepSet (X.filter (fun x ↦ G.Adj z₁ x ∧ G.Adj z₂ x) : Set V) := by
  intro u hu w hw huw hadj
  rw [mem_coe, mem_filter] at hu hw
  let f : Fin 4 → V := ![z₁, z₂, u, w]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact absurd hij (G.ne_of_adj hz)
    · exact absurd hij (G.ne_of_adj hu.2.1)
    · exact absurd hij (G.ne_of_adj hw.2.1)
    · exact absurd hij (G.ne_of_adj hz).symm
    · rfl
    · exact absurd hij (G.ne_of_adj hu.2.2)
    · exact absurd hij (G.ne_of_adj hw.2.2)
    · exact absurd hij (G.ne_of_adj hu.2.1).symm
    · exact absurd hij (G.ne_of_adj hu.2.2).symm
    · rfl
    · exact absurd hij huw
    · exact absurd hij (G.ne_of_adj hw.2.1).symm
    · exact absurd hij (G.ne_of_adj hw.2.2).symm
    · exact absurd hij huw.symm
    · rfl
  apply hfree
  refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, hf_inj⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [top_adj, ne_eq, not_true_eq_false] at hij <;>
    dsimp [f]
  · exact hz
  · exact hu.2.1
  · exact hw.2.1
  · exact hz.symm
  · exact hu.2.2
  · exact hw.2.2
  · exact hu.2.1.symm
  · exact hu.2.2.symm
  · exact hadj
  · exact hw.2.1.symm
  · exact hw.2.2.symm
  · exact hadj.symm

private lemma cycleVerts_eq_image {V : Type*} [DecidableEq V] {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k ↪ V) :
    ((cycleGraph k).edgeFinset.image (Sym2.map f)).biUnion Sym2.toFinset =
      (univ : Finset (Fin k)).image f := by
  ext x
  simp only [mem_biUnion, mem_image, mem_edgeFinset, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    induction e using Sym2.ind with
    | _ u w =>
      change x ∈ Sym2.toFinset s(f u, f w) at hx
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨u, rfl⟩
      · exact ⟨w, rfl⟩
  · rintro ⟨u, rfl⟩
    have : NeZero k := ⟨by omega⟩
    have hadj : (cycleGraph k).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hk u
    exact ⟨s(f u, f (u + 1)), ⟨s(u, u + 1), hadj, rfl⟩, by simp⟩

private lemma exists_cycleHypergraph_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    ∃ ℋ : UniformHypergraph k V,
      (∀ I : Finset V, ℋ.IsStrongIndep I → (cycleGraph k).Free (G.induce (I : Set V))) ∧
      k * #ℋ.edges ≤ Fintype.card V * (univ.sup fun v : V ↦ #(cyclesThrough G k v)) := by
  let edgesSet : Finset (Finset V) :=
    univ.biUnion fun v : V ↦ (cyclesThrough G k v).image fun E ↦ E.biUnion Sym2.toFinset
  have hcard : ∀ e ∈ edgesSet, #e = k := by
    intro e he
    rcases mem_biUnion.mp he with ⟨v, -, hev⟩
    rcases mem_image.mp hev with ⟨E, hE, rfl⟩
    obtain ⟨f, -, -, rfl⟩ := (mem_cyclesThrough_iff hk).mp hE
    rw [cycleVerts_eq_image hk f, card_image_of_injective _ f.injective, card_fin]
  let ℋ : UniformHypergraph k V := ⟨edgesSet, hcard⟩
  refine ⟨ℋ, ?_, ?_⟩
  · intro I hInd ⟨c⟩
    let f : Fin k ↪ V := c.toEmbedding.trans (Function.Embedding.subtype _)
    let E : Finset (Sym2 V) := (cycleGraph k).edgeFinset.image (Sym2.map f)
    have hE_mem : E ∈ cyclesThrough G k (f ⟨0, by omega⟩) := by
      rw [mem_cyclesThrough_iff hk]
      exact ⟨f, mem_image_of_mem _ (mem_univ _), fun u w huw ↦ c.toHom.map_adj huw, rfl⟩
    have he_mem : E.biUnion Sym2.toFinset ∈ ℋ.edges :=
      mem_biUnion.mpr ⟨f ⟨0, by omega⟩, mem_univ _, mem_image_of_mem _ hE_mem⟩
    have he_sub : E.biUnion Sym2.toFinset ⊆ I := by
      rw [cycleVerts_eq_image hk f]
      intro x hx
      rcases mem_image.mp hx with ⟨i, -, rfl⟩
      exact (c i).2
    exact (ℋ.isStrongIndep_iff.mp hInd) _ he_mem he_sub
  · let fcyc : V → ℕ := fun v ↦ #(cyclesThrough G k v)
    let Δ : ℕ := univ.sup fcyc
    have hdeg_le : ∀ v : V, #{e ∈ ℋ.edges | v ∈ e} ≤ Δ := by
      intro v
      have hsub : {e ∈ ℋ.edges | v ∈ e} ⊆
          (cyclesThrough G k v).image (fun E ↦ E.biUnion Sym2.toFinset) := by
        intro e he
        rcases mem_filter.mp he with ⟨heH, hve⟩
        rcases mem_biUnion.mp heH with ⟨w, -, hew⟩
        rcases mem_image.mp hew with ⟨E, hE, rfl⟩
        obtain ⟨f, -, hadj, rfl⟩ := (mem_cyclesThrough_iff hk).mp hE
        rw [cycleVerts_eq_image hk f] at hve
        refine mem_image_of_mem _ ((mem_cyclesThrough_iff hk).mpr ?_)
        exact ⟨f, hve, hadj, rfl⟩
      have hle_sup : fcyc v ≤ Δ := le_sup (mem_univ v)
      exact (card_le_card hsub).trans (card_image_le.trans hle_sup)
    have hsum : k * #ℋ.edges = ∑ v : V, #{e ∈ ℋ.edges | v ∈ e} := by
      have h1 : k * #ℋ.edges = ∑ e ∈ ℋ.edges, #e := by
        calc k * #ℋ.edges = ∑ _e ∈ ℋ.edges, k := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = ∑ e ∈ ℋ.edges, #e := sum_congr rfl fun e he ↦ (ℋ.edge_card e he).symm
      rw [h1]
      simp_rw [card_eq_sum_ones, sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
    calc k * #ℋ.edges = ∑ v : V, #{e ∈ ℋ.edges | v ∈ e} := hsum
      _ ≤ ∑ _v : V, Δ := sum_le_sum fun v _ ↦ hdeg_le v
      _ = Fintype.card V * Δ := by rw [sum_const, card_univ, smul_eq_mul]

private lemma rpow_logb_two_eventually_le (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, (2 * Real.logb 2 (n : ℝ)) ^ k ≤ (n : ℝ) ^ η := by
  have hη' : 0 < η / ((k : ℝ) + 1) := by positivity
  have ho := (isLittleO_log_rpow_atTop hη').comp_tendsto tendsto_natCast_atTop_atTop
  have hbound := ho.bound (show (0 : ℝ) < Real.log 2 / 2 by
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num))
  filter_upwards [hbound, Filter.eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn_ge1),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn
  have hlogb_le : 2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (η / ((k : ℝ) + 1)) := by
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  calc (2 * Real.logb 2 (n : ℝ)) ^ k
      ≤ ((n : ℝ) ^ (η / ((k : ℝ) + 1))) ^ k := pow_le_pow_left₀ (by positivity) hlogb_le k
    _ = (n : ℝ) ^ ((k : ℝ) * (η / ((k : ℝ) + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
    _ ≤ (n : ℝ) ^ η := by
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Polynomial savings for $f_{F, K_4}(n)$ when $F$ contains a cycle** (`\label{c4}`, Theorem 5,
lines 230–233 and 319–361): if $F$ contains a cycle of length $k \ge 3$, then setting
$\epsilon_k = 1 / (100 (k - 1)) > 1 / (100 k)$, we have
`f_{F, K_4}(n) ≥ (1 / 4) * n ^ (1 / 3 + ε_k)` for all sufficiently large `n`. -/
theorem exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained
    {W : Type*} {F : SimpleGraph W} {k : ℕ} (hk : 3 ≤ k)
    (hcyc : cycleGraph k ⊑ F) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ ((1 : ℝ) / 3 + 1 / (100 * ((k : ℝ) - 1))) ≤
          (erdosRogers F (⊤ : SimpleGraph (Fin 4)) n : ℝ) := by
  have hW_ne : Nonempty W := let ⟨c⟩ := hcyc; ⟨c ⟨0, by omega⟩⟩
  have hCk_ne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let ε : ℝ := 1 / (100 * ((k : ℝ) - 1))
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 / 200 := by
    dsimp [ε]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h23_lo : (1 : ℝ) / 2 ≤ (2 : ℝ) / 3 - ε := by linarith
  have h23_hi : (2 : ℝ) / 3 + 2 * ε ≤ 1 := by linarith
  have hev_log := rpow_logb_two_eventually_le k (show (0 : ℝ) < 1 / 600 by norm_num)
  have hev_two : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3 - ε)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < (2 : ℝ) / 3 - ε)).comp
        tendsto_natCast_atTop_atTop
    exact hlim.eventually_ge_atTop 2
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log, hev_two] with n hn3 hn_log hn_two
  have hmono_nat : erdosRogers (cycleGraph k) (⊤ : SimpleGraph (Fin 4)) n ≤
      erdosRogers F (⊤ : SimpleGraph (Fin 4)) n :=
    erdosRogers_mono_left (⊤ : SimpleGraph (Fin 4)) hcyc n
  have hmono : (erdosRogers (cycleGraph k) (⊤ : SimpleGraph (Fin 4)) n : ℝ) ≤
      (erdosRogers F (⊤ : SimpleGraph (Fin 4)) n : ℝ) := by exact_mod_cast hmono_nat
  refine le_trans ?_ hmono
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have htarget_nonneg : 0 ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by positivity
  suffices hgraph : ∀ H : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 4)).Free H →
      ∃ S : Finset (Fin n), (cycleGraph k).Free (H.induce (S : Set (Fin n))) ∧
        (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ (#S : ℝ) by
    have hceil : Nat.ceil ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ≤
        erdosRogers (cycleGraph k) (⊤ : SimpleGraph (Fin 4)) n := by
      rw [le_erdosRogers_iff]
      refine ⟨?_, fun H hH ↦ ?_⟩
      · obtain ⟨S, _, hS_card⟩ := hgraph ⊥ (fun h ↦ by
          obtain ⟨c⟩ := h
          exact c.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1))
        exact (Nat.ceil_le.mpr hS_card).trans ((card_le_univ S).trans_eq (Fintype.card_fin n))
      · obtain ⟨S, hS_free, hS_card⟩ := hgraph H hH
        exact ⟨S, Nat.ceil_le.mpr hS_card, hS_free⟩
    dsimp only [ε] at hceil
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  intro H hH_free
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let degFn : Fin n → ℕ := fun v ↦ H.degree v
  let d : ℕ := univ.sup degFn
  have hd_max : ∀ v : Fin n, H.degree v ≤ d := fun v ↦ le_sup (f := degFn) (mem_univ v)
  obtain ⟨v_max, -, hv_max⟩ := exists_mem_eq_sup univ univ_nonempty degFn
  by_cases hd_small : (d : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3 - ε)
  · obtain ⟨I, hI_ind, hI_card⟩ := exists_isIndepSet_card_mul_add_one_ge H hd_max
    rw [Fintype.card_fin] at hI_card
    refine ⟨I, cycleGraph_free_induce_of_isIndepSet hk hI_ind, ?_⟩
    have hn_rpow_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := Real.one_le_rpow hn_ge1 (by linarith)
    have hd1_le : (d : ℝ) + 1 ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by linarith
    have hn_split : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3 + ε) * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hmul : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) ≤
        (#I : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
      have hI_cardR : (n : ℝ) ≤ (#I : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hI_card
      have h1 : (n : ℝ) ≤ (#I : ℝ) * (2 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε)) :=
        hI_cardR.trans (mul_le_mul_of_nonneg_left hd1_le (Nat.cast_nonneg _))
      linarith
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ (#I : ℝ) :=
      le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn_pos _)
    linarith [show 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε) by positivity]
  push Not at hd_small
  by_cases hd_large : (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε) ≤ (d : ℝ)
  · let N : Finset (Fin n) := H.neighborFinset v_max
    have hN_card : #N = d := (H.card_neighborFinset_eq_degree v_max).trans hv_max.symm
    have hN_free : (⊤ : SimpleGraph (Fin 3)).Free (H.induce (N : Set (Fin n))) :=
      completeGraph_free_induce_subset H hH_free v_max N fun w hw ↦
        (mem_neighborFinset H v_max w).mp hw
    let eN : Fin d ≃ N := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN_card])).symm
    let H_N : SimpleGraph (Fin d) := SimpleGraph.comap (fun i : Fin d ↦ (eN i).1) H
    have hHN_free : (⊤ : SimpleGraph (Fin 3)).Free H_N := by
      rintro ⟨c⟩
      apply hN_free
      refine ⟨⟨⟨fun i ↦ eN (c i), fun {i j} hij ↦ c.toHom.map_adj hij⟩, ?_⟩⟩
      exact eN.injective.comp c.injective
    obtain ⟨J, hJ_card, hJ_free⟩ :=
      exists_free_induce_card_ge_erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3))
        (V := Fin d) hHN_free
    rw [Fintype.card_fin] at hJ_card
    have hd_sq : d ≤ 2 * (#J) ^ 2 :=
      (le_two_mul_erdosRogers_completeGraph_two_three_sq d).trans (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left hJ_card 2))
    let I : Finset (Fin n) := J.image fun i : Fin d ↦ (eN i).1
    have hI_card : #I = #J := card_image_of_injective _ (Subtype.val_injective.comp eN.injective)
    have hI_ind : H.IsIndepSet (I : Set (Fin n)) := by
      intro u hu w hw huw hadj
      rw [mem_coe, mem_image] at hu hw
      rcases hu with ⟨i, hiJ, rfl⟩
      rcases hw with ⟨j, hjJ, rfl⟩
      have hij : i ≠ j := fun h ↦ huw (congrArg (fun idx ↦ (eN idx).1) h)
      apply hJ_free
      refine ⟨⟨⟨![⟨i, hiJ⟩, ⟨j, hjJ⟩], fun {a b} hab ↦ ?_⟩, ?_⟩⟩
      · fin_cases a <;> fin_cases b <;> simp only [top_adj, ne_eq, not_true_eq_false] at hab
        · exact hadj
        · exact hadj.symm
      · intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp at hab <;>
          first | rfl | exact absurd (Subtype.mk.inj hab) hij |
            exact absurd (Subtype.mk.inj hab).symm hij
    refine ⟨I, cycleGraph_free_induce_of_isIndepSet hk hI_ind, ?_⟩
    have hd_sqR : (d : ℝ) ≤ 2 * (#I : ℝ) ^ 2 := by
      rw [hI_card]; exact_mod_cast hd_sq
    have hsq_le : ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ^ 2 ≤ (#I : ℝ) ^ 2 := by
      have hpow2 : ((n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      calc ((1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ^ 2
          = (1 / 16 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3 + ε)) ^ 2 := by ring
        _ = (1 / 16 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε) := by rw [hpow2]
        _ ≤ (1 / 16 : ℝ) * (d : ℝ) := by gcongr
        _ ≤ (1 / 16 : ℝ) * (2 * (#I : ℝ) ^ 2) := by gcongr
        _ ≤ (#I : ℝ) ^ 2 := by nlinarith [sq_nonneg (#I : ℝ)]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hsqrt
  push Not at hd_large
  have hd_gt2 : (2 : ℝ) < (d : ℝ) := hn_two.trans_lt hd_small
  have hd_ge2 : 2 ≤ d := by exact_mod_cast hd_gt2.le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_le_n : d ≤ n := by
    have hlt_n : (d : ℝ) < (n : ℝ) := hd_large.trans_le (Real.rpow_le_self_of_one_le hn_ge1 h23_hi)
    exact_mod_cast hlt_n.le
  let cycFn : Fin n → ℕ := fun v ↦ #(cyclesThrough H k v)
  let Δ : ℕ := univ.sup cycFn
  obtain ⟨v₀, -, hv₀⟩ := exists_mem_eq_sup univ univ_nonempty cycFn
  set δ : ℝ := (Δ : ℝ) / (d : ℝ) ^ (k - 1)
  have hδ_nonneg : 0 ≤ δ := by positivity
  by_cases hδ_small : δ < (n : ℝ) ^ (-(1 : ℝ) / 25)
  · obtain ⟨ℋ, hℋ_ind, hℋ_edges⟩ := exists_cycleHypergraph_of_graph H hk
    obtain ⟨I, hInd, hI_ge⟩ := exists_isStrongIndep_card_ge_max_avgDegree ℋ (by omega : 2 ≤ k)
    refine ⟨I, hℋ_ind I hInd, ?_⟩
    have havg_le : ℋ.avgDegree ≤ (Δ : ℝ) := by
      rw [avgDegree_def, Fintype.card_fin, div_le_iff₀ hn_pos, mul_comm]
      have hcast : ((k * #ℋ.edges : ℕ) : ℝ) ≤ ((Fintype.card (Fin n) * Δ : ℕ) : ℝ) := by
        exact_mod_cast hℋ_edges
      rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
        mul_comm (k : ℝ) (#ℋ.edges : ℝ), mul_comm (n : ℝ) (Δ : ℝ)] at hcast
      exact hcast
    have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hΔ_eq : (Δ : ℝ) = δ * (d : ℝ) ^ ((k : ℝ) - 1) := by
      dsimp [δ]
      rw [← hk1_eq, Real.rpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hd_pos.ne')]
    have hD_le : max ℋ.avgDegree 1 ≤
        (n : ℝ) ^ (((k : ℝ) - 1) * ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1)))) := by
      refine max_le ?_ ?_
      · refine havg_le.trans ?_
        rw [hΔ_eq]
        have hδ_le : δ ≤ (n : ℝ) ^ (-(1 : ℝ) / 25) := hδ_small.le
        have hdk_le : (d : ℝ) ^ ((k : ℝ) - 1) ≤ ((n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε)) ^ ((k : ℝ) - 1) :=
          Real.rpow_le_rpow hd_pos.le hd_large.le hk1_pos.le
        calc δ * (d : ℝ) ^ ((k : ℝ) - 1)
            ≤ (n : ℝ) ^ (-(1 : ℝ) / 25) * ((n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε)) ^ ((k : ℝ) - 1) :=
              mul_le_mul hδ_le hdk_le (Real.rpow_nonneg hd_pos.le _) (Real.rpow_nonneg hn_pos.le _)
          _ = (n : ℝ) ^ (-(1 : ℝ) / 25 + ((2 : ℝ) / 3 + 2 * ε) * ((k : ℝ) - 1)) := by
              rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
          _ = (n : ℝ) ^ (((k : ℝ) - 1) * ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1)))) := by
              congr 1; field_simp [hk1_pos.ne']; ring
      · refine Real.one_le_rpow hn_ge1 (mul_nonneg hk1_pos.le ?_)
        have h125 : 1 / (25 * ((k : ℝ) - 1)) ≤ 1 / 50 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
    have hD_pow_le : (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1))) := by
      calc (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((k : ℝ) - 1))
          ≤ ((n : ℝ) ^ (((k : ℝ) - 1) *
              ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1))))) ^ ((1 : ℝ) / ((k : ℝ) - 1)) :=
            Real.rpow_le_rpow (by positivity) hD_le (by positivity)
        _ = (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1))) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp [hk1_pos.ne']
    have hk_factor : (2 : ℝ) / 3 ≤ 1 - 1 / (k : ℝ) := by
      have h13 : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hexp_ge : (1 : ℝ) / 3 + ε ≤
        1 - ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1))) := by
      have h4ε : 4 * ε = 1 / (25 * ((k : ℝ) - 1)) := by
        dsimp [ε]; field_simp [hk1_pos.ne']; ring
      linarith
    rw [Fintype.card_fin] at hI_ge
    calc (1 / 4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε)
        ≤ (2 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
          nlinarith [show 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε) by positivity]
      _ ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε) := by gcongr
      _ ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) ^ (1 - ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1)))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge) (by positivity)
      _ = (1 - 1 / (k : ℝ)) * (n : ℝ) /
            (n : ℝ) ^ ((2 : ℝ) / 3 + 2 * ε - 1 / (25 * ((k : ℝ) - 1))) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one, mul_div_assoc]
      _ ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) / (max ℋ.avgDegree 1) ^ ((1 : ℝ) / ((k : ℝ) - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hD_pow_le
      _ ≤ (#I : ℝ) := hI_ge
  push Not at hδ_small
  have hδ_pos : 0 < δ := (Real.rpow_pos_of_pos hn_pos _).trans_le hδ_small
  have hcyc_v₀ : δ * (d : ℝ) ^ (k - 1) ≤ (#(cyclesThrough H k v₀) : ℝ) := by
    have hΔ_v₀ : Δ = cycFn v₀ := hv₀
    change δ * (d : ℝ) ^ (k - 1) ≤ (cycFn v₀ : ℝ)
    rw [← hΔ_v₀]; dsimp [δ]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hd_pos.ne')]
  obtain ⟨X₀, Y₀, hX₀_ge, hY₀_ge, hinter₀⟩ :=
    exists_dense_interedges_of_cyclesThrough_ge H hd_ge2 hd_max hk hδ_pos hcyc_v₀
  have hXY_symm : ∃ X Y : Finset (Fin n),
      #Y ≤ #X ∧
      δ * (d : ℝ) / (Real.logb 2 (d : ℝ)) ^ (k - 3) ≤ (#Y : ℝ) ∧
      δ * (#X : ℝ) * (#Y : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k ≤ (#(H.interedges X Y) : ℝ) := by
    by_cases hYX : #Y₀ ≤ #X₀
    · exact ⟨X₀, Y₀, hYX, hY₀_ge, hinter₀⟩
    · push Not at hYX
      have : Std.Symm H.Adj := ⟨fun _ _ h ↦ H.adj_symm h⟩
      have hcomm : #(H.interedges Y₀ X₀) = #(H.interedges X₀ Y₀) :=
        Rel.card_interedges_comm (r := H.Adj) Y₀ X₀
      refine ⟨Y₀, X₀, hYX.le, hX₀_ge, ?_⟩
      rw [hcomm]
      have hcommR : δ * (#Y₀ : ℝ) * (#X₀ : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k =
          δ * (#X₀ : ℝ) * (#Y₀ : ℝ) / (2 * Real.logb 2 (d : ℝ)) ^ k := by ring
      rwa [hcommR]
  obtain ⟨X, Y, hYX, hY_ge_log, hinter_dense⟩ := hXY_symm
  set L : ℝ := Real.logb 2 (d : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have h1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    rw [h1]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hd_gt2.le
  set γ : ℝ := δ / (2 * L) ^ k
  have hγ_pos : 0 < γ := by positivity
  have hL_pow_le : L ^ (k - 3) ≤ (2 * L) ^ k :=
    (pow_le_pow_left₀ (by linarith) (by linarith) (k - 3)).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hY_ge_γd : γ * (d : ℝ) ≤ (#Y : ℝ) := by
    have h1 : γ * (d : ℝ) = δ * (d : ℝ) / (2 * L) ^ k := by dsimp [γ]; ring
    rw [h1]
    exact (div_le_div_of_nonneg_left
      (by positivity) (pow_pos (by linarith) (k - 3)) hL_pow_le).trans hY_ge_log
  have hX_ge_γd : γ * (d : ℝ) ≤ (#X : ℝ) := hY_ge_γd.trans (by exact_mod_cast hYX)
  have hY_ne : Y.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos hγ_pos hd_pos).trans_le hY_ge_γd))
  have hX_ne : X.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos hγ_pos hd_pos).trans_le hX_ge_γd))
  have hinter_γ : γ * (#X : ℝ) * (#Y : ℝ) ≤ (#(H.interedges X Y) : ℝ) := by
    have h1 : γ * (#X : ℝ) * (#Y : ℝ) = δ * (#X : ℝ) * (#Y : ℝ) / (2 * L) ^ k := by
      dsimp [γ]; ring
    rwa [h1]
  obtain ⟨Z, -, hZ_card, hZ_cn⟩ :=
    exists_subset_commonNeighbors_ge_of_interedges_ge H hX_ne hY_ne hγ_pos.le
      (by omega : 1 ≤ 3) hinter_γ
  have h2L_le_n : (2 * L) ^ k ≤ (n : ℝ) ^ ((1 : ℝ) / 600) := by
    have hLn : L ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hd_pos (by exact_mod_cast hd_le_n)
    exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans hn_log
  have hγ_ge_n : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ γ := by
    dsimp [γ]
    rw [le_div_iff₀ (pow_pos (by linarith) k)]
    calc (n : ℝ) ^ (-(1 : ℝ) / 24) * (2 * L) ^ k
        ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) * (n : ℝ) ^ ((1 : ℝ) / 600) :=
          mul_le_mul_of_nonneg_left h2L_le_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(1 : ℝ) / 24 + (1 : ℝ) / 600) := by rw [← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (-(1 : ℝ) / 25) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      _ ≤ δ := hδ_small
  by_cases hZ_ind : ∀ u ∈ (Z : Set (Fin n)), ∀ w ∈ (Z : Set (Fin n)), u ≠ w → ¬ H.Adj u w
  · refine ⟨Z, cycleGraph_free_induce_of_isIndepSet hk hZ_ind, ?_⟩
    have hZ_γ4d : (1 / 2 : ℝ) * γ ^ 4 * (d : ℝ) ≤ (#Z : ℝ) := by
      have h1 : (1 / 2 : ℝ) * γ ^ 4 * (d : ℝ) = (1 / 2 : ℝ) * γ ^ 3 * (γ * (d : ℝ)) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hY_ge_γd (by positivity)).trans hZ_card
    have hγ4d_ge : (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ γ ^ 4 * (d : ℝ) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 3 + ε)
          ≤ (n : ℝ) ^ (4 * (-(1 : ℝ) / 24) + ((2 : ℝ) / 3 - ε)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        _ = ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ 4 * (n : ℝ) ^ ((2 : ℝ) / 3 - ε) := by
            rw [Real.rpow_add hn_pos, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 24)),
              ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ γ ^ 4 * (d : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hγ_ge_n 4) hd_small.le
              (Real.rpow_nonneg hn_pos.le _) (pow_nonneg hγ_pos.le 4)
    linarith [show 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε) by positivity]
  · push Not at hZ_ind
    obtain ⟨z₁, hz₁, z₂, hz₂, hne, hadj⟩ := hZ_ind
    let I : Finset (Fin n) := X.filter fun x ↦ H.Adj z₁ x ∧ H.Adj z₂ x
    refine ⟨I, cycleGraph_free_induce_of_isIndepSet hk
      (isIndepSet_commonNeighbors_of_completeGraph_four_free H hH_free X hadj), ?_⟩
    have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
    have hYXR : (#Y : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hYX
    have hI_ge_Y23 : γ * (#Y : ℝ) ^ ((2 : ℝ) / 3) ≤ (#I : ℝ) := by
      have h1 := hZ_cn z₁ hz₁ z₂ hz₂ hne
      have h2 : (#Y : ℝ) ^ ((2 : ℝ) / 3) = (#Y : ℝ) * (#Y : ℝ) ^ (-(1 : ℝ) / (3 : ℕ)) := by
        have hY1 : (#Y : ℝ) = (#Y : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_rhs => lhs; rw [hY1]
        rw [← Real.rpow_add hY_pos]
        congr 1; norm_num
      rw [h2, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYXR hγ_pos.le)
        (Real.rpow_nonneg hY_pos.le _)).trans h1
    have hI_γ53d23 : γ ^ ((5 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) ≤ (#I : ℝ) := by
      have hγpow : γ ^ ((5 : ℝ) / 3) = γ * γ ^ ((2 : ℝ) / 3) := by
        have hγ1 : γ = γ ^ (1 : ℝ) := (Real.rpow_one _).symm
        conv_rhs => lhs; rw [hγ1]
        rw [← Real.rpow_add hγ_pos]
        congr 1; norm_num
      calc γ ^ ((5 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3)
          = γ * (γ * (d : ℝ)) ^ ((2 : ℝ) / 3) := by
            rw [Real.mul_rpow hγ_pos.le hd_pos.le, hγpow, mul_assoc]
        _ ≤ γ * (#Y : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hY_ge_γd (by norm_num))
              hγ_pos.le
        _ ≤ (#I : ℝ) := hI_ge_Y23
    set a_n : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 24)
    set b_n : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3 - ε)
    have ha_nonneg : 0 ≤ a_n := Real.rpow_nonneg hn_pos.le _
    have hb_nonneg : 0 ≤ b_n := Real.rpow_nonneg hn_pos.le _
    have hγ53d23_ge :
        (n : ℝ) ^ ((1 : ℝ) / 3 + ε) ≤ γ ^ ((5 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 3 + ε)
          ≤ (n : ℝ) ^ (((5 : ℝ) / 3) * (-(1 : ℝ) / 24) + ((2 : ℝ) / 3) * ((2 : ℝ) / 3 - ε)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        _ = a_n ^ ((5 : ℝ) / 3) * b_n ^ ((2 : ℝ) / 3) := by
            dsimp only [a_n, b_n]
            rw [Real.rpow_add hn_pos, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le]
            congr 2 <;> ring
        _ ≤ γ ^ ((5 : ℝ) / 3) * (d : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul (Real.rpow_le_rpow ha_nonneg hγ_ge_n (by norm_num))
              (Real.rpow_le_rpow hb_nonneg hd_small.le (by norm_num))
              (Real.rpow_nonneg hb_nonneg _) (Real.rpow_nonneg hγ_pos.le _)
    linarith [show 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε) by positivity]

/-- Existential-exponent form of Theorem 5 (`\label{c4}`, lines 230–233): for any finite graph `F`
containing `cycleGraph k` (`3 ≤ k`), there exists `ε_k > 1 / (100 * k)` such that
`f_{F, K_4}(n) = Ω(n ^ (1 / 3 + ε_k))`. -/
theorem exists_eps_gt_div_hundred_erdosRogers_completeGraph_four
    {W : Type*} {F : SimpleGraph W} {k : ℕ} (hk : 3 ≤ k)
    (hcyc : cycleGraph k ⊑ F) :
    ∃ ε_k : ℝ, 1 / (100 * (k : ℝ)) < ε_k ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) ^ ((1 : ℝ) / 3 + ε_k) ≤
            (erdosRogers F (⊤ : SimpleGraph (Fin 4)) n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine ⟨1 / (100 * ((k : ℝ) - 1)), ?_,
    exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained hk hcyc⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Recursive exponent sequence `α_k(s)` for Theorem 2 (`\label{c4k4}`, lines 237–254):
`α_k(4) = 1 / 3 + 1 / (100 * (k - 1))` and `α_k(s + 1) = 1 - 1 / (1 + α_k(s))`. -/
noncomputable def cycleCliqueExponent (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1 / 3 + 1 / (100 * ((k : ℝ) - 1))
  | s + 1 => 1 - 1 / (1 + cycleCliqueExponent k s)

private lemma cycleCliqueExponent_bounds {k : ℕ} (hk : 3 ≤ k) :
    ∀ {s : ℕ}, 4 ≤ s →
      1 / ((s : ℝ) - 1) + 1 / (100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (s - 4)) ≤
          cycleCliqueExponent k s ∧
        cycleCliqueExponent k s < 1 := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    simp only [cycleCliqueExponent, Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat]
    refine ⟨by norm_num, ?_⟩
    have hε : 1 / (100 * ((k : ℝ) - 1)) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  | succ s hs ih =>
    rcases ih with ⟨ih_lo, ih_lt1⟩
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 4 := ⟨s - 4, by omega⟩
    have hstep : cycleCliqueExponent k (m + 4 + 1) =
        1 - 1 / (1 + cycleCliqueExponent k (m + 4)) := rfl
    rw [hstep]
    set ε : ℝ := 1 / (100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (m + 4 - 4))
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le1 : ε ≤ 1 := by
      have h1 : 1 ≤ (4 : ℝ) ^ (m + 4 - 4) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ 100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (m + 4 - 4) := by nlinarith
      exact div_le_one_of_le₀ h2 (by positivity)
    set t : ℝ := ((m + 4 : ℕ) : ℝ)
    have ht_ge4 : 4 ≤ t := by dsimp [t]; exact_mod_cast (by omega : 4 ≤ m + 4)
    have ht1_pos : 0 < t - 1 := by linarith
    have hden_ge : 1 + (1 / (t - 1) + ε) ≤ 1 + cycleCliqueExponent k (m + 4) := by linarith
    have h1_pos : 0 < 1 + (1 / (t - 1) + ε) := by positivity
    have hrec_ge : 1 - 1 / (1 + (1 / (t - 1) + ε)) ≤
        1 - 1 / (1 + cycleCliqueExponent k (m + 4)) := by
      linarith [one_div_le_one_div_of_le h1_pos hden_ge]
    have halg : 1 - 1 / (1 + (1 / (t - 1) + ε)) =
        1 / t + ε * (t - 1) ^ 2 / (t * (t + ε * (t - 1))) := by
      have hne1 : t + ε * (t - 1) ≠ 0 := by positivity
      have hne2 : t ≠ 0 := by positivity
      field_simp [ht1_pos.ne', hne1, hne2]
      ring
    have hquarter : ε / 4 ≤ ε * (t - 1) ^ 2 / (t * (t + ε * (t - 1))) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hquad : t * (t + ε * (t - 1)) ≤ 4 * (t - 1) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hquad hε_pos.le
      linarith
    have hcast_succ : (((m + 4 + 1 : ℕ) : ℝ) - 1) = t := by
      dsimp [t]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hpow_succ : (4 : ℝ) ^ (m + 4 + 1 - 4) = (4 : ℝ) ^ (m + 4 - 4) * 4 := by
      rw [show m + 4 + 1 - 4 = (m + 4 - 4) + 1 by omega, pow_succ]
    have hε4_eq : 1 / (100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (m + 4 + 1 - 4)) = ε / 4 := by
      rw [hpow_succ]; dsimp [ε]; field_simp [hk1_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [hcast_succ, hε4_eq]
      linarith
    · have hden_pos : 0 < 1 + cycleCliqueExponent k (m + 4) := by linarith
      have : 0 < 1 / (1 + cycleCliqueExponent k (m + 4)) := one_div_pos.mpr hden_pos
      linarith

/-- **Polynomial savings for $f_{F, K_s}(n)$ (`s ≥ 4`) when $F$ contains a cycle** (`\label{c4k4}`,
Theorem 2, lines 120–124 and 235–254): for every $s \ge 4$ and every graph $F$ containing a
cycle $C_k$ ($k \ge 3$),
`f_{F, K_s}(n) = Ω(n ^ (1 / (s - 1) + 1 / (100 * (k - 1) * 4 ^ (s - 4))))`. -/
theorem exists_rpow_le_erdosRogers_completeGraph_of_cycleGraph_isContained
    {W : Type*} {F : SimpleGraph W} {k : ℕ} (hk : 3 ≤ k)
    (hcyc : cycleGraph k ⊑ F) {s : ℕ} (hs : 4 ≤ s) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ ((1 : ℝ) / ((s : ℝ) - 1) +
            1 / (100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (s - 4))) ≤
          (erdosRogers F (⊤ : SimpleGraph (Fin s)) n : ℝ) := by
  have hW_ne : Nonempty W := let ⟨c⟩ := hcyc; ⟨c ⟨0, by omega⟩⟩
  suffices hα : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ (cycleCliqueExponent k s) ≤
          (erdosRogers F (⊤ : SimpleGraph (Fin s)) n : ℝ) by
    obtain ⟨c, hc, hev⟩ := hα
    refine ⟨c, hc, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (cycleCliqueExponent_bounds hk hs).1)
      hc.le).trans hn
  induction s, hs using Nat.le_induction with
  | base =>
    exact exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained hk hcyc
  | succ s hs ih =>
    obtain ⟨c_prev, hc_prev, hev_prev⟩ := ih
    obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp hev_prev
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    let α_prev : ℝ := cycleCliqueExponent k s
    let α_curr : ℝ := cycleCliqueExponent k (s + 1)
    have hα_prev_pos : 0 < α_prev := by
      have h1 := (cycleCliqueExponent_bounds hk hs).1
      have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hden : 0 < 100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (s - 4) :=
        mul_pos (mul_pos (by norm_num) hk1_pos) (pow_pos (by norm_num) _)
      have hterm1 : 0 < 1 / ((s : ℝ) - 1) := one_div_pos.mpr (by linarith)
      have hterm2 : 0 < 1 / (100 * ((k : ℝ) - 1) * (4 : ℝ) ^ (s - 4)) := one_div_pos.mpr hden
      linarith
    have hα_curr_def : α_curr = 1 - 1 / (1 + α_prev) := by
      obtain ⟨m, rfl⟩ : ∃ m, s = m + 4 := ⟨s - 4, by omega⟩
      rfl
    have hα_curr_pos : 0 < α_curr := by
      rw [hα_curr_def, sub_pos, div_lt_one (by linarith)]
      linarith
    have hα_curr_lt1 : α_curr < 1 := (cycleCliqueExponent_bounds hk (by omega)).2
    let c_curr : ℝ := min (1 / 2) c_prev
    have hc_curr : 0 < c_curr := lt_min (by norm_num) hc_prev
    have hev_D₀ : ∀ᶠ n : ℕ in Filter.atTop, (D₀ : ℝ) ≤ (n : ℝ) ^ (1 - α_curr) := by
      have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α_curr)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < 1 - α_curr)).comp tendsto_natCast_atTop_atTop
      exact hlim.eventually_ge_atTop (D₀ : ℝ)
    refine ⟨c_curr, hc_curr, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1, hev_D₀] with n hn1 hn_D₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    suffices hgraph : ∀ H : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin (s + 1))).Free H →
        ∃ S : Finset (Fin n), F.Free (H.induce (S : Set (Fin n))) ∧
          c_curr * (n : ℝ) ^ α_curr ≤ (#S : ℝ) by
      have hceil : Nat.ceil (c_curr * (n : ℝ) ^ α_curr) ≤
          erdosRogers F (⊤ : SimpleGraph (Fin (s + 1))) n := by
        rw [le_erdosRogers_iff]
        refine ⟨?_, fun H hH ↦ ?_⟩
        · obtain ⟨S, _, hS_card⟩ := hgraph ⊥ (fun h ↦ by
            obtain ⟨c⟩ := h
            have h01 : (0 : Fin (s + 1)) ≠ 1 := Fin.ne_of_val_ne (by simp; omega)
            exact c.toHom.map_adj ((top_adj _ _).mpr h01))
          exact (Nat.ceil_le.mpr hS_card).trans ((card_le_univ S).trans_eq (Fintype.card_fin n))
        · obtain ⟨S, hS_free, hS_card⟩ := hgraph H hH
          exact ⟨S, Nat.ceil_le.mpr hS_card, hS_free⟩
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    intro H hH_free
    classical
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let degFn : Fin n → ℕ := fun v ↦ H.degree v
    let d : ℕ := univ.sup degFn
    have hd_max : ∀ v : Fin n, H.degree v ≤ d := fun v ↦ le_sup (f := degFn) (mem_univ v)
    obtain ⟨v_max, -, hv_max⟩ := exists_mem_eq_sup univ univ_nonempty degFn
    by_cases hd_le : (d : ℝ) ≤ (n : ℝ) ^ (1 - α_curr)
    · obtain ⟨I, hI_ind, hI_card⟩ := exists_isIndepSet_card_mul_add_one_ge H hd_max
      rw [Fintype.card_fin] at hI_card
      have hF_free : F.Free (H.induce (I : Set (Fin n))) :=
        fun hFI ↦ cycleGraph_free_induce_of_isIndepSet hk hI_ind (hcyc.trans hFI)
      refine ⟨I, hF_free, ?_⟩
      have hn_rpow_ge1 : 1 ≤ (n : ℝ) ^ (1 - α_curr) := Real.one_le_rpow hn_ge1 (by linarith)
      have hd1_le : (d : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 - α_curr) := by linarith
      have hn_split : (n : ℝ) = (n : ℝ) ^ α_curr * (n : ℝ) ^ (1 - α_curr) := by
        rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
      have hmul : (1 / 2 : ℝ) * (n : ℝ) ^ α_curr * (n : ℝ) ^ (1 - α_curr) ≤
          (#I : ℝ) * (n : ℝ) ^ (1 - α_curr) := by
        have hI_cardR : (n : ℝ) ≤ (#I : ℝ) * ((d : ℝ) + 1) := by exact_mod_cast hI_card
        have h1 : (n : ℝ) ≤ (#I : ℝ) * (2 * (n : ℝ) ^ (1 - α_curr)) :=
          hI_cardR.trans (mul_le_mul_of_nonneg_left hd1_le (Nat.cast_nonneg _))
        linarith
      have hhalf : (1 / 2 : ℝ) * (n : ℝ) ^ α_curr ≤ (#I : ℝ) :=
        le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hn_pos _)
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hhalf
    · push Not at hd_le
      have hd_ge_D₀ : D₀ ≤ d := by
        have : (D₀ : ℝ) ≤ (d : ℝ) := hn_D₀.trans hd_le.le
        exact_mod_cast this
      let N : Finset (Fin n) := H.neighborFinset v_max
      have hN_card : #N = d := (H.card_neighborFinset_eq_degree v_max).trans hv_max.symm
      have hN_free : (⊤ : SimpleGraph (Fin s)).Free (H.induce (N : Set (Fin n))) :=
        completeGraph_free_induce_subset H hH_free v_max N fun w hw ↦
          (mem_neighborFinset H v_max w).mp hw
      let eN : Fin d ≃ N := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hN_card])).symm
      let H_N : SimpleGraph (Fin d) := SimpleGraph.comap (fun i : Fin d ↦ (eN i).1) H
      have hHN_free : (⊤ : SimpleGraph (Fin s)).Free H_N := by
        rintro ⟨c⟩
        apply hN_free
        refine ⟨⟨⟨fun i ↦ eN (c i), fun {i j} hij ↦ c.toHom.map_adj hij⟩, ?_⟩⟩
        exact eN.injective.comp c.injective
      obtain ⟨J, hJ_card, hJ_free⟩ :=
        exists_free_induce_card_ge_erdosRogers F (⊤ : SimpleGraph (Fin s)) (V := Fin d) hHN_free
      rw [Fintype.card_fin] at hJ_card
      let S : Finset (Fin n) := J.image fun i : Fin d ↦ (eN i).1
      have hS_card : #S = #J := card_image_of_injective _ (Subtype.val_injective.comp eN.injective)
      have hS_free : F.Free (H.induce (S : Set (Fin n))) := by
        rintro ⟨c⟩
        apply hJ_free
        let emb : ↥S → ↥J := fun x ↦
          ⟨(mem_image.mp x.2).choose, (mem_image.mp x.2).choose_spec.1⟩
        have hemb_spec : ∀ x : ↥S, (eN (emb x)).1 = x.1 := fun x ↦
          (mem_image.mp x.2).choose_spec.2
        refine ⟨⟨⟨fun w ↦ emb (c w), fun {u w} huw ↦ ?_⟩, ?_⟩⟩
        · change H.Adj (eN (emb (c u))).1 (eN (emb (c w))).1
          rw [hemb_spec, hemb_spec]
          exact c.toHom.map_adj huw
        · intro u w hEq
          apply c.injective
          apply Subtype.ext
          rw [← hemb_spec (c.toHom u), ← hemb_spec (c.toHom w)]
          exact congrArg (fun j : ↥J ↦ (eN j.1).1) hEq
      refine ⟨S, hS_free, ?_⟩
      have hd_prev : c_prev * (d : ℝ) ^ α_prev ≤ (#S : ℝ) := by
        rw [hS_card]
        exact (hD₀ d hd_ge_D₀).trans (by exact_mod_cast hJ_card)
      have hexp_id : (1 - α_curr) * α_prev = α_curr := by
        rw [hα_curr_def]
        have hne : 1 + α_prev ≠ 0 := by linarith
        field_simp [hne]; ring
      have hpow_ge : (n : ℝ) ^ α_curr ≤ (d : ℝ) ^ α_prev := by
        calc (n : ℝ) ^ α_curr
            = ((n : ℝ) ^ (1 - α_curr)) ^ α_prev := by
              rw [← Real.rpow_mul hn_pos.le, hexp_id]
          _ ≤ (d : ℝ) ^ α_prev :=
              Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hd_le.le hα_prev_pos.le
      calc c_curr * (n : ℝ) ^ α_curr
          ≤ c_prev * (n : ℝ) ^ α_curr :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ c_prev * (d : ℝ) ^ α_prev :=
            mul_le_mul_of_nonneg_left hpow_ge hc_prev.le
        _ ≤ (#S : ℝ) := hd_prev

end CycleCliqueLowerBound

end Papers.arxiv_2407_03121

end
