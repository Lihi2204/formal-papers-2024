/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09020.CliqueSeq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5: Lower Bound on `λ(G²)` in Terms of `λ(G)` and Sharpness (`arXiv:2408.09020`)

Formalization of Section 5 of Camino Balbuena and
Peter Dankelmann, *"On the Edge-Connectivity of the Square of a Graph"* (`arXiv:2408.09020`,
`main.tex` L654–773):

1. **Main Theorem (`\label{theo:lambda}`, `theo_lambda`)**: if `G` is a finite `λ`-edge-connected
   graph, then either `G²` is maximally edge-connected or
   `λ(G²) ≥ (1 / 2) * λ ^ (3 / 2) - (1 / 2) * λ`.
   The proof follows Cases 1, 2a, 2b, and 2c of `main.tex` L669–763, defining `A⁺`, `A⁻ = A' \ A⁺`,
   `B⁺`, `B⁻ = B' \ B⁺` so they cleanly partition `A'` and `B'` for all `λ ≥ 2`.
2. **Sharpness Family (`sharpLambdaSeq`, `sharpLambdaGraph`)**: for `λ = k² ≥ 4` (`k ≥ 2`), the
   6-block sequential sum graph `G_λ = K_{k^4} + K_{k^2 - k} + K_k + K_k + K_{k^2 - k} + K_{k^4}`
   is `k²`-edge-connected with `δ(G_λ²) = k⁴ + k² - 1` and `λ(G_λ²) = 2k³ - k²`, hence `G_λ²` is
   not maximally edge-connected, establishing optimality of the exponent `3 / 2`
   (`sharpLambdaGraph_exponent_sharp`).

## Source correspondence

`main.tex` (`arXiv:2408.09020`):
* Section 5: `theo_lambda`.
* Section 5 sharpness family (`G_λ`, `main.tex` L765–773): `sharpLambdaSeq`,
  `sharpLambdaGraph`, `sharpLambdaGraph_isEdgeConnected`, `sharpLambdaGraph_square_minDegree`,
  `sharpLambdaGraph_square_edgeConnectivity`,
  `sharpLambdaGraph_square_not_isMaximallyEdgeConnected`, `sharpLambdaGraph_exponent_sharp`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2408_09020

/-! ### 1. Lower Bound on `λ(G²)` in Terms of `λ(G)` (`theo:lambda`) -/

section TheoLambda

private lemma real_rpow_three_halves (x : ℝ) (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * √x := by
  rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow, mul_comm]

private lemma half_sub_half_eq_half_mul_sqrt (lam : ℕ) :
    (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) =
      (√(lam : ℝ) / 2) * ((lam : ℝ) - √(lam : ℝ)) := by
  have h0 : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
  rw [real_rpow_three_halves _ h0]
  have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt h0
  nlinarith [hsq]

private lemma half_sqrt_le_of_mul_ge {lam a b : ℕ} (hba : b ≤ a)
    (hmul : (lam : ℝ) / 4 ≤ (a : ℝ) * (b : ℝ)) :
    √(lam : ℝ) / 2 ≤ (a : ℝ) := by
  have hr0 : 0 ≤ √(lam : ℝ) := Real.sqrt_nonneg _
  have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
  have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have h4 : √(lam : ℝ) ^ 2 ≤ (2 * (a : ℝ)) ^ 2 := by nlinarith
  nlinarith

private def crossEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y)

private lemma mem_crossEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} {e : Sym2 V} :
    e ∈ crossEdges G X Y ↔ e ∈ G.edgeSet ∧ ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) := by
  simp [crossEdges, SimpleGraph.mem_edgeFinset]

private lemma crossEdges_card_le_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card ≤ X.card * Y.card := by
  have hsub : crossEdges G X Y ⊆ (X ×ˢ Y).image fun p ↦ s(p.1, p.2) := by
    intro e he
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_crossEdges_iff.mp he
    exact Finset.mem_image.mpr ⟨⟨x, y⟩, Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [Finset.card_product]))

private lemma crossEdges_card_le_sum_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    (crossEdges G X Y).card ≤ ∑ x ∈ X, (G.neighborFinset x ∩ Y).card := by
  have hsub : crossEdges G X Y ⊆
      X.biUnion fun x ↦ (G.neighborFinset x ∩ Y).image fun y ↦ s(x, y) := by
    intro e he
    obtain ⟨heG, x, hx, y, hy, rfl⟩ := mem_crossEdges_iff.mp he
    have hadj : G.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using heG
    refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩
    exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hy⟩
  calc
    (crossEdges G X Y).card
        ≤ (X.biUnion fun x ↦ (G.neighborFinset x ∩ Y).image fun y ↦ s(x, y)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, ((G.neighborFinset x ∩ Y).image fun y ↦ s(x, y)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ x ∈ X, (G.neighborFinset x ∩ Y).card :=
      Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le

private lemma edgeBoundaryFinset_W_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U Uplus Vplus : Finset V}
    (hUplus : Uplus ⊆ boundaryIncident (G.edgeBoundaryFinset U) U)
    (hVplus : Vplus ⊆ boundaryIncident (G.edgeBoundaryFinset U) Uᶜ) :
    let S' := G.edgeBoundaryFinset U
    let A' := boundaryIncident S' U
    let B' := boundaryIncident S' Uᶜ
    let Uminus := A' \ Uplus
    let Vminus := B' \ Vplus
    let W := (U \ Uplus) ∪ Vplus
    G.edgeBoundaryFinset W ⊆
      crossEdges G Uplus Vplus ∪ crossEdges G Uminus Vminus ∪
        crossEdges G Uplus (U \ Uplus) ∪ crossEdges G Vplus (Uᶜ \ Vplus) := by
  intro S' A' B' Uminus Vminus W
  have hUplus_U : Uplus ⊆ U := hUplus.trans (boundaryIncident_subset S' U)
  have hVplus_Uc : Vplus ⊆ Uᶜ := hVplus.trans (boundaryIncident_subset S' Uᶜ)
  have hstep : ∀ a b : V, G.Adj a b → a ∈ W → b ∉ W →
      s(a, b) ∈ crossEdges G Uplus Vplus ∪ crossEdges G Uminus Vminus ∪
        crossEdges G Uplus (U \ Uplus) ∪ crossEdges G Vplus (Uᶜ \ Vplus) := by
    intro a b hab haW hbW
    have hab_edge : s(a, b) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hab
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have ha_not_V : a ∉ Vplus := fun h ↦ Finset.mem_compl.mp (hVplus_Uc h) haU
      have ha_diff : a ∈ U \ Uplus := by
        rcases Finset.mem_union.mp haW with h | h
        · exact h
        · exact absurd h ha_not_V
      have hb_plus : b ∈ Uplus := by
        by_contra hb_not
        exact hbW (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hbU, hb_not⟩)))
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      exact mem_crossEdges_iff.mpr
        ⟨hab_edge, b, hb_plus, a, ha_diff, Sym2.eq_swap⟩
    · have ha_not_V : a ∉ Vplus := fun h ↦ Finset.mem_compl.mp (hVplus_Uc h) haU
      have ha_diff : a ∈ U \ Uplus := by
        rcases Finset.mem_union.mp haW with h | h
        · exact h
        · exact absurd h ha_not_V
      have ha_not_plus : a ∉ Uplus := (Finset.mem_sdiff.mp ha_diff).2
      have hb_not_plus : b ∉ Vplus := fun h ↦ hbW (Finset.mem_union.mpr (Or.inr h))
      have heS' : s(a, b) ∈ S' :=
        SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hab, Or.inl ⟨haU, hbU⟩⟩
      have haA' : a ∈ A' :=
        mem_boundaryIncident.mpr ⟨haU, s(a, b), heS', Sym2.mem_mk_left a b⟩
      have hbB' : b ∈ B' :=
        mem_boundaryIncident.mpr ⟨Finset.mem_compl.mpr hbU, s(a, b), heS', Sym2.mem_mk_right a b⟩
      have ha_minus : a ∈ Uminus := Finset.mem_sdiff.mpr ⟨haA', ha_not_plus⟩
      have hb_minus : b ∈ Vminus := Finset.mem_sdiff.mpr ⟨hbB', hb_not_plus⟩
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr ?_)))))
      exact mem_crossEdges_iff.mpr ⟨hab_edge, a, ha_minus, b, hb_minus, rfl⟩
    · have ha_Vplus : a ∈ Vplus := by
        rcases Finset.mem_union.mp haW with h | h
        · exact absurd (Finset.mem_sdiff.mp h).1 haU
        · exact h
      have hb_Uplus : b ∈ Uplus := by
        by_contra hb_not
        exact hbW (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hbU, hb_not⟩)))
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl ?_)))))
      exact mem_crossEdges_iff.mpr ⟨hab_edge, b, hb_Uplus, a, ha_Vplus, Sym2.eq_swap⟩
    · have ha_Vplus : a ∈ Vplus := by
        rcases Finset.mem_union.mp haW with h | h
        · exact absurd (Finset.mem_sdiff.mp h).1 haU
        · exact h
      have hb_not_plus : b ∉ Vplus := fun h ↦ hbW (Finset.mem_union.mpr (Or.inr h))
      have hb_diff : b ∈ Uᶜ \ Vplus :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hbU, hb_not_plus⟩
      refine Finset.mem_union.mpr (Or.inr ?_)
      exact mem_crossEdges_iff.mpr ⟨hab_edge, a, ha_Vplus, b, hb_diff, rfl⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
    · exact hstep x y hxy hx hy
    · rw [Sym2.eq_swap]
      exact hstep y x hxy.symm hy hx

private lemma card_neighborFinset_inter_mul_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj]
    (U : Finset V) (v : V) :
    (G.neighborFinset v ∩ U).card * (G.neighborFinset v \ U).card ≤
      ((G.graphPower 2).edgeBoundaryFinset U).card := by
  let X := G.neighborFinset v ∩ U
  let Y := G.neighborFinset v \ U
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp
    have hne : x ≠ y := fun h ↦ hp.2.2 (h ▸ hp.1.2)
    have hH : (G.graphPower 2).Adj x y :=
      graphPower_two_adj_iff.mpr ⟨hne, Or.inr ⟨v, hp.1.1.symm, hp.2.1⟩⟩
    exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hH, Or.inl ⟨hp.1.2, hp.2.2⟩⟩
  · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_inter, Finset.mem_sdiff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨hxy, _⟩
    · rfl
    · exact absurd hp₁.1.2 (hxy ▸ hp₂.2.2)

private lemma lambda_case1_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] {lam : ℕ}
    (hdeg : ∀ u, lam ≤ G.degree u) (U : Finset V) {v : V} (hv : v ∈ U)
    (hlo : √(lam : ℝ) ≤ (inc v (G.edgeBoundaryFinset U) : ℝ))
    (hhi : (inc v (G.edgeBoundaryFinset U) : ℝ) ≤ (lam : ℝ) - √(lam : ℝ)) :
    (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
  let S' := G.edgeBoundaryFinset U
  have hY : (G.neighborFinset v \ U).card = inc v S' :=
    (inc_edgeBoundaryFinset_of_mem hv).symm
  have hsplit : (G.neighborFinset v ∩ U).card + (G.neighborFinset v \ U).card = G.degree v := by
    rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
  have hmul := card_neighborFinset_inter_mul_sdiff_le G U v
  have hvdeg : lam ≤ G.degree v := hdeg v
  have hX_ge : (lam : ℝ) - (inc v S' : ℝ) ≤ ((G.neighborFinset v ∩ U).card : ℝ) := by
    have hnat : lam - inc v S' ≤ (G.neighborFinset v ∩ U).card := by omega
    have hle : inc v S' ≤ lam := by
      have : (inc v S' : ℝ) ≤ (lam : ℝ) := le_trans hhi (sub_le_self _ (Real.sqrt_nonneg _))
      exact_mod_cast this
    have hsub : ((lam - inc v S' : ℕ) : ℝ) = (lam : ℝ) - (inc v S' : ℝ) := by
      rw [Nat.cast_sub hle]
    rw [← hsub]
    exact_mod_cast hnat
  have hS_ge : ((lam : ℝ) - (inc v S' : ℝ)) * (inc v S' : ℝ) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
    have hmulR : (((G.neighborFinset v ∩ U).card : ℝ) * ((G.neighborFinset v \ U).card : ℝ)) ≤
        (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by exact_mod_cast hmul
    rw [hY] at hmulR
    exact le_trans (mul_le_mul_of_nonneg_right hX_ge (Nat.cast_nonneg _)) hmulR
  have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
  have hr0 : 0 ≤ √(lam : ℝ) := Real.sqrt_nonneg _
  rw [half_sub_half_eq_half_mul_sqrt]
  nlinarith [hsq, hr0, hlo, hhi, hS_ge]

private lemma lambda_plus_set_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] {lam : ℕ} (hlam : 2 ≤ lam)
    (U Uplus : Finset V) (hUU : Uplus ⊆ U)
    (hinc : ∀ v ∈ Uplus, (lam : ℝ) - √(lam : ℝ) < (inc v (G.edgeBoundaryFinset U) : ℝ))
    (hcard : √(lam : ℝ) / 2 ≤ (Uplus.card : ℝ)) :
    (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
  let S' := G.edgeBoundaryFinset U
  have hno : ∀ e ∈ S', ¬ ∀ x ∈ e, x ∈ U := by
    intro e he hall
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_, ⟨_, hy⟩ | ⟨_, hx⟩⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
      · exact hy (hall y (Sym2.mem_mk_right x y))
      · exact hx (hall x (Sym2.mem_mk_left x y))
  have hsum : ∑ v ∈ Uplus, inc v S' ≤ ((G.graphPower 2).edgeBoundaryFinset U).card :=
    (sum_inc_le_card hUU hno).trans (Finset.card_le_card (edgeBoundaryFinset_subset_square G U))
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam)
  have hrle : √(lam : ℝ) ≤ (lam : ℝ) := by
    have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
    nlinarith [Real.sqrt_nonneg (lam : ℝ), hsq, hlam1]
  have hsub0 : 0 ≤ (lam : ℝ) - √(lam : ℝ) := sub_nonneg.mpr hrle
  have hsumR : (Uplus.card : ℝ) * ((lam : ℝ) - √(lam : ℝ)) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
    calc
      (Uplus.card : ℝ) * ((lam : ℝ) - √(lam : ℝ))
          = ∑ _v ∈ Uplus, ((lam : ℝ) - √(lam : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Uplus, (inc v S' : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ (hinc v hv).le
      _ = ((∑ v ∈ Uplus, inc v S' : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by exact_mod_cast hsum
  rw [half_sub_half_eq_half_mul_sqrt]
  exact le_trans (mul_le_mul_of_nonneg_right hcard hsub0) hsumR

private lemma lambda_case2b_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] {lam : ℕ} (hlam : 2 ≤ lam)
    (hdeg : ∀ u, lam ≤ G.degree u) (U Ustar Vminus : Finset V)
    (hUU : Ustar ⊆ U) (hVU : Vminus ⊆ Uᶜ)
    (hadj : ∀ v ∈ Ustar, ∃ w ∈ Vminus, G.Adj v w)
    (hinc : ∀ w ∈ Vminus, (inc w (G.edgeBoundaryFinset U) : ℝ) < √(lam : ℝ))
    (hcard : √(lam : ℝ) / 2 ≤ (Ustar.card : ℝ)) :
    (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
  let S := (G.graphPower 2).edgeBoundaryFinset U
  let S' := G.edgeBoundaryFinset U
  have hinc_v : ∀ v ∈ Ustar, (lam : ℝ) - √(lam : ℝ) < (inc v S : ℝ) := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ := hadj v hv
    have hvU : v ∈ U := hUU hv
    have hwU : w ∉ U := Finset.mem_compl.mp (hVU hw)
    have hnb : (G.neighborFinset w \ U).card ≤ inc v S := by
      rw [inc_def]
      refine Finset.card_le_card_of_injOn (fun u ↦ s(v, u)) ?_ ?_
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
        have hne : v ≠ u := fun h ↦ hu.2 (h ▸ hvU)
        have hH : (G.graphPower 2).Adj v u :=
          graphPower_two_adj_iff.mpr ⟨hne, Or.inr ⟨w, hvw, hu.1⟩⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hH, Or.inl ⟨hvU, hu.2⟩⟩,
            Sym2.mem_mk_left v u⟩)
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_coe, Finset.mem_sdiff] at hu₁ hu₂
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hvu, _⟩
        · rfl
        · exact absurd hvU (hvu ▸ hu₂.2)
    have hsplit : (G.neighborFinset w ∩ U).card + (G.neighborFinset w \ U).card = G.degree w := by
      rw [Finset.card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
    have hinter : (G.neighborFinset w ∩ U).card = inc w S' :=
      (inc_edgeBoundaryFinset_of_notMem hwU).symm
    have hwdeg : lam ≤ G.degree w := hdeg w
    have hlt := hinc w hw
    have hnbR : ((G.neighborFinset w \ U).card : ℝ) ≤ (inc v S : ℝ) := by exact_mod_cast hnb
    have hdegR : (lam : ℝ) ≤ (inc w S' : ℝ) + ((G.neighborFinset w \ U).card : ℝ) := by
      have : lam ≤ inc w S' + (G.neighborFinset w \ U).card := by omega
      exact_mod_cast this
    linarith
  have hno : ∀ e ∈ S, ¬ ∀ x ∈ e, x ∈ U := by
    intro e he hall
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_, ⟨_, hy⟩ | ⟨_, hx⟩⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he
      · exact hy (hall y (Sym2.mem_mk_right x y))
      · exact hx (hall x (Sym2.mem_mk_left x y))
  have hsum : ∑ v ∈ Ustar, inc v S ≤ S.card := sum_inc_le_card hUU hno
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam)
  have hrle : √(lam : ℝ) ≤ (lam : ℝ) := by
    have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
    nlinarith [Real.sqrt_nonneg (lam : ℝ), hsq, hlam1]
  have hsub0 : 0 ≤ (lam : ℝ) - √(lam : ℝ) := sub_nonneg.mpr hrle
  have hsumR : (Ustar.card : ℝ) * ((lam : ℝ) - √(lam : ℝ)) ≤ (S.card : ℝ) := by
    calc
      (Ustar.card : ℝ) * ((lam : ℝ) - √(lam : ℝ))
          = ∑ _v ∈ Ustar, ((lam : ℝ) - √(lam : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Ustar, (inc v S : ℝ) :=
        Finset.sum_le_sum fun v hv ↦ (hinc_v v hv).le
      _ = ((∑ v ∈ Ustar, inc v S : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (S.card : ℝ) := by exact_mod_cast hsum
  rw [half_sub_half_eq_half_mul_sqrt]
  exact le_trans (mul_le_mul_of_nonneg_right hcard hsub0) hsumR

private lemma lambda_case2c_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] {lam : ℕ} (hlam : 2 ≤ lam)
    (U Uplus : Finset V) (hUU : Uplus ⊆ U)
    (hinc : ∀ v ∈ Uplus, (lam : ℝ) - √(lam : ℝ) < (inc v (G.edgeBoundaryFinset U) : ℝ))
    (hcross : (lam : ℝ) / 4 ≤ ((crossEdges G Uplus (U \ Uplus)).card : ℝ)) :
    (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) ≤
      (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
  by_cases hcard : √(lam : ℝ) / 2 ≤ (Uplus.card : ℝ)
  · exact lambda_plus_set_bound hlam U Uplus hUU hinc hcard
  · push Not at hcard
    have hlam0 : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have hsum_le := crossEdges_card_le_sum_neighborFinset G Uplus (U \ Uplus)
    have hUplus_ne : Uplus.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp [crossEdges] at hcross
      linarith
    obtain ⟨v₀, hv₀, hv₀_max⟩ :=
      Finset.exists_max_image Uplus (fun v ↦ (G.neighborFinset v ∩ (U \ Uplus)).card) hUplus_ne
    have hprod_le : (crossEdges G Uplus (U \ Uplus)).card ≤
        Uplus.card * (G.neighborFinset v₀ ∩ (U \ Uplus)).card := by
      refine hsum_le.trans ?_
      calc
        ∑ v ∈ Uplus, (G.neighborFinset v ∩ (U \ Uplus)).card
            ≤ ∑ _v ∈ Uplus, (G.neighborFinset v₀ ∩ (U \ Uplus)).card :=
          Finset.sum_le_sum fun v hv ↦ hv₀_max v hv
        _ = Uplus.card * (G.neighborFinset v₀ ∩ (U \ Uplus)).card := by
          rw [Finset.sum_const, smul_eq_mul]
    have hprodR : (lam : ℝ) / 4 ≤
        (Uplus.card : ℝ) * ((G.neighborFinset v₀ ∩ (U \ Uplus)).card : ℝ) :=
      le_trans hcross (by exact_mod_cast hprod_le)
    have hr_half_le : √(lam : ℝ) / 2 ≤ ((G.neighborFinset v₀ ∩ (U \ Uplus)).card : ℝ) := by
      have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
      have hu_pos : (0 : ℝ) < (Uplus.card : ℝ) := by exact_mod_cast hUplus_ne.card_pos
      nlinarith [hsq, hcard, hprodR, hu_pos,
        Nat.cast_nonneg (α := ℝ) (G.neighborFinset v₀ ∩ (U \ Uplus)).card]
    have hX_ge : √(lam : ℝ) / 2 ≤ ((G.neighborFinset v₀ ∩ U).card : ℝ) := by
      have hsub : G.neighborFinset v₀ ∩ (U \ Uplus) ⊆ G.neighborFinset v₀ ∩ U :=
        Finset.inter_subset_inter_left Finset.sdiff_subset
      exact le_trans hr_half_le (by exact_mod_cast Finset.card_le_card hsub)
    have hY_gt : (lam : ℝ) - √(lam : ℝ) < ((G.neighborFinset v₀ \ U).card : ℝ) := by
      rw [(inc_edgeBoundaryFinset_of_mem (hUU hv₀)).symm]
      exact hinc v₀ hv₀
    have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast (by omega : 1 ≤ lam)
    have hrle : √(lam : ℝ) ≤ (lam : ℝ) := by
      have hsq : √(lam : ℝ) ^ 2 = (lam : ℝ) := Real.sq_sqrt (Nat.cast_nonneg lam)
      nlinarith [Real.sqrt_nonneg (lam : ℝ), hsq, hlam1]
    have hmulR : ((G.neighborFinset v₀ ∩ U).card : ℝ) * ((G.neighborFinset v₀ \ U).card : ℝ) ≤
        (((G.graphPower 2).edgeBoundaryFinset U).card : ℝ) := by
      exact_mod_cast card_neighborFinset_inter_mul_sdiff_le G U v₀
    rw [half_sub_half_eq_half_mul_sqrt]
    exact le_trans
      (mul_le_mul hX_ge hY_gt.le (sub_nonneg.mpr hrle) (Nat.cast_nonneg _)) hmulR

/-- **Square edge-connectivity lower bound in terms of `λ(G)`**
(`main.tex` L664–763): if `G` is a finite `λ`-edge-connected graph, then either `G²` is maximally
edge-connected or `λ(G²) ≥ (1 / 2) * λ ^ (3 / 2) - (1 / 2) * λ`. -/
theorem theo_lambda {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.graphPower 2).Adj]
    {lam : ℕ} (hconn : G.IsEdgeConnected lam) :
    (G.graphPower 2).IsMaximallyEdgeConnected ∨
      ∃ l : ℕ, (G.graphPower 2).edgeConnectivity = (l : ℕ∞) ∧
        (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) ≤ (l : ℝ) := by
  classical
  by_cases hmax : (G.graphPower 2).IsMaximallyEdgeConnected
  · exact Or.inl hmax
  refine Or.inr ?_
  let H := G.graphPower 2
  have hnt : Nontrivial V := SimpleGraph.IsMaximallyEdgeConnected.nontrivial_of_not hmax
  by_cases hlam : lam ≤ 1
  · obtain ⟨S, _, hScard⟩ :=
      SimpleGraph.exists_isMinEdgeCut_encard_eq_edgeConnectivity (G := H)
    refine ⟨S.card, hScard.symm, ?_⟩
    have hle0 : (1 / 2 : ℝ) * (lam : ℝ) ^ ((3 : ℝ) / 2) - (1 / 2 : ℝ) * (lam : ℝ) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlam with rfl | rfl <;> simp
    rw [hle0]
    exact Nat.cast_nonneg S.card
  have hlam2 : 2 ≤ lam := by omega
  have hGconn : G.Connected := hconn.connected (Nat.cast_ne_zero.mpr (by omega))
  have hdeg : ∀ u : V, lam ≤ G.degree u := fun u ↦ by exact_mod_cast hconn.le_degree (u := u)
  obtain ⟨V₁, S, _, _, _, hSeq, _, _, hScard, _, _,
    ⟨v₁, hv₁, hint₁⟩, ⟨v₂, hv₂, hint₂⟩⟩ := exists_square_minCut_decomp hGconn hmax
  refine ⟨S.card, hScard.symm, ?_⟩
  let S' := G.edgeBoundaryFinset V₁
  let A' := boundaryIncident S' V₁
  let B' := boundaryIncident S' V₁ᶜ
  have hS'_sub : S' ⊆ S := by rw [hSeq]; exact edgeBoundaryFinset_subset_square G V₁
  have hS_V₁c : S = H.edgeBoundaryFinset V₁ᶜ := by rw [hSeq, SimpleGraph.edgeBoundaryFinset_compl]
  have hS'_V₁c : S' = G.edgeBoundaryFinset V₁ᶜ := (SimpleGraph.edgeBoundaryFinset_compl G V₁).symm
  by_cases hcase1 : ∃ v ∈ A' ∪ B',
      √(lam : ℝ) ≤ (inc v S' : ℝ) ∧ (inc v S' : ℝ) ≤ (lam : ℝ) - √(lam : ℝ)
  · obtain ⟨v, hv, hlo, hhi⟩ := hcase1
    rcases Finset.mem_union.mp hv with hvA | hvB
    · rw [hSeq]
      exact lambda_case1_bound hdeg V₁ (boundaryIncident_subset S' V₁ hvA) hlo hhi
    · rw [hS_V₁c]
      exact lambda_case1_bound hdeg V₁ᶜ (boundaryIncident_subset S' V₁ᶜ hvB)
        (by simpa [← hS'_V₁c] using hlo) (by simpa [← hS'_V₁c] using hhi)
  · push Not at hcase1
    let Aplus := A'.filter fun v ↦ (lam : ℝ) - √(lam : ℝ) < (inc v S' : ℝ)
    let Bplus := B'.filter fun v ↦ (lam : ℝ) - √(lam : ℝ) < (inc v S' : ℝ)
    let Aminus := A' \ Aplus
    let Bminus := B' \ Bplus
    have hAplus_sub : Aplus ⊆ A' := Finset.filter_subset _ _
    have hBplus_sub : Bplus ⊆ B' := Finset.filter_subset _ _
    have hAminus_sub : Aminus ⊆ A' := Finset.sdiff_subset
    have hBminus_sub : Bminus ⊆ B' := Finset.sdiff_subset
    have hAplus_inc : ∀ v ∈ Aplus, (lam : ℝ) - √(lam : ℝ) < (inc v S' : ℝ) :=
      fun v hv ↦ (Finset.mem_filter.mp hv).2
    have hBplus_inc : ∀ v ∈ Bplus,
        (lam : ℝ) - √(lam : ℝ) < (inc v (G.edgeBoundaryFinset V₁ᶜ) : ℝ) := fun v hv ↦ by
      rw [← hS'_V₁c]; exact (Finset.mem_filter.mp hv).2
    have hAminus_inc : ∀ v ∈ Aminus, (inc v S' : ℝ) < √(lam : ℝ) := fun v hv ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
      by_contra hnot
      exact absurd (hv.2 hv.1) (not_le.mpr (lt_of_not_ge fun h ↦
        not_le.mpr (hcase1 v (Finset.mem_union.mpr (Or.inl hv.1)) (not_lt.mp hnot)) h))
    have hBminus_inc : ∀ v ∈ Bminus, (inc v S' : ℝ) < √(lam : ℝ) := fun v hv ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
      by_contra hnot
      exact absurd (hv.2 hv.1) (not_le.mpr (lt_of_not_ge fun h ↦
        not_le.mpr (hcase1 v (Finset.mem_union.mpr (Or.inr hv.1)) (not_lt.mp hnot)) h))
    let W := (V₁ \ Aplus) ∪ Bplus
    have hv₁_notA' : v₁ ∉ A' := fun h ↦ by
      obtain ⟨_, e, he, hve⟩ := mem_boundaryIncident.mp h
      exact hint₁ e (hS'_sub he) hve
    have hv₂_notB' : v₂ ∉ B' := fun h ↦ by
      obtain ⟨_, e, he, hve⟩ := mem_boundaryIncident.mp h
      exact hint₂ e (hS'_sub he) hve
    have hW_ne : W.Nonempty := ⟨v₁, Finset.mem_union.mpr
      (Or.inl (Finset.mem_sdiff.mpr ⟨hv₁, fun h ↦ hv₁_notA' (hAplus_sub h)⟩))⟩
    have hWc_ne : Wᶜ.Nonempty := ⟨v₂, Finset.mem_compl.mpr fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_compl.mp hv₂ (Finset.mem_sdiff.mp h1).1
      · exact hv₂_notB' (hBplus_sub h2)⟩
    have hW_cut : lam ≤ (G.edgeBoundaryFinset W).card :=
      hconn.le_card_edgeBoundaryFinset hW_ne hWc_ne
    have hcard_T : (G.edgeBoundaryFinset W).card ≤
        (crossEdges G Aplus Bplus).card + (crossEdges G Aminus Bminus).card +
          (crossEdges G Aplus (V₁ \ Aplus)).card + (crossEdges G Bplus (V₁ᶜ \ Bplus)).card :=
      (Finset.card_le_card (edgeBoundaryFinset_W_subset G hAplus_sub hBplus_sub)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hquarter : (lam : ℝ) / 4 ≤ ((crossEdges G Aplus Bplus).card : ℝ) ∨
        (lam : ℝ) / 4 ≤ ((crossEdges G Aminus Bminus).card : ℝ) ∨
        (lam : ℝ) / 4 ≤ ((crossEdges G Aplus (V₁ \ Aplus)).card : ℝ) ∨
        (lam : ℝ) / 4 ≤ ((crossEdges G Bplus (V₁ᶜ \ Bplus)).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hT_R : (lam : ℝ) ≤ ((crossEdges G Aplus Bplus).card : ℝ) +
          ((crossEdges G Aminus Bminus).card : ℝ) +
          ((crossEdges G Aplus (V₁ \ Aplus)).card : ℝ) +
          ((crossEdges G Bplus (V₁ᶜ \ Bplus)).card : ℝ) :=
        by exact_mod_cast hW_cut.trans hcard_T
      linarith
    rcases hquarter with h2a | h2b | h2c1 | h2c2
    · have hmul : (lam : ℝ) / 4 ≤ (Aplus.card : ℝ) * (Bplus.card : ℝ) :=
        le_trans h2a (by exact_mod_cast crossEdges_card_le_mul G Aplus Bplus)
      rcases le_total Bplus.card Aplus.card with hBA | hAB
      · rw [hSeq]
        exact lambda_plus_set_bound hlam2 V₁ Aplus
          (hAplus_sub.trans (boundaryIncident_subset S' V₁))
          hAplus_inc (half_sqrt_le_of_mul_ge hBA hmul)
      · rw [hS_V₁c]
        rw [mul_comm] at hmul
        exact lambda_plus_set_bound hlam2 V₁ᶜ Bplus
          (hBplus_sub.trans (boundaryIncident_subset S' V₁ᶜ)) hBplus_inc
          (half_sqrt_le_of_mul_ge hAB hmul)
    · let Astar := Aminus.filter fun v ↦ ∃ w ∈ Bminus, G.Adj v w
      let Bstar := Bminus.filter fun w ↦ ∃ v ∈ Aminus, G.Adj w v
      have hsub_star : crossEdges G Aminus Bminus ⊆ crossEdges G Astar Bstar := by
        intro e he
        obtain ⟨heG, x, hx, y, hy, rfl⟩ := mem_crossEdges_iff.mp he
        have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using heG
        exact mem_crossEdges_iff.mpr ⟨heG, x, Finset.mem_filter.mpr ⟨hx, y, hy, hxy⟩,
          y, Finset.mem_filter.mpr ⟨hy, x, hx, hxy.symm⟩, rfl⟩
      have hmul : (lam : ℝ) / 4 ≤ (Astar.card : ℝ) * (Bstar.card : ℝ) :=
        le_trans h2b (by exact_mod_cast
          (Finset.card_le_card hsub_star).trans (crossEdges_card_le_mul G Astar Bstar))
      have hAstar_sub : Astar ⊆ V₁ :=
        (Finset.filter_subset _ _).trans (hAminus_sub.trans (boundaryIncident_subset S' V₁))
      have hBstar_sub : Bstar ⊆ V₁ᶜ :=
        (Finset.filter_subset _ _).trans (hBminus_sub.trans (boundaryIncident_subset S' V₁ᶜ))
      have hAminus_sub_V₁ : Aminus ⊆ (V₁ᶜ)ᶜ := by
        rw [compl_compl]; exact hAminus_sub.trans (boundaryIncident_subset S' V₁)
      rcases le_total Bstar.card Astar.card with hBA | hAB
      · rw [hSeq]
        exact lambda_case2b_bound hlam2 hdeg V₁ Astar Bminus hAstar_sub
          (hBminus_sub.trans (boundaryIncident_subset S' V₁ᶜ))
          (fun v hv ↦ (Finset.mem_filter.mp hv).2) hBminus_inc
          (half_sqrt_le_of_mul_ge hBA hmul)
      · rw [hS_V₁c]
        rw [mul_comm] at hmul
        exact lambda_case2b_bound hlam2 hdeg V₁ᶜ Bstar Aminus hBstar_sub hAminus_sub_V₁
          (fun w hw ↦ (Finset.mem_filter.mp hw).2)
          (fun v hv ↦ by simpa [← hS'_V₁c] using hAminus_inc v hv)
          (half_sqrt_le_of_mul_ge hAB hmul)
    · rw [hSeq]
      exact lambda_case2c_bound hlam2 V₁ Aplus (hAplus_sub.trans (boundaryIncident_subset S' V₁))
        hAplus_inc h2c1
    · rw [hS_V₁c]
      exact lambda_case2c_bound hlam2 V₁ᶜ Bplus
        (hBplus_sub.trans (boundaryIncident_subset S' V₁ᶜ)) hBplus_inc h2c2

end TheoLambda

/-! ### 2. Sharpness Family `G_λ` (`λ = k² ≥ 4`) and Exponent `3 / 2` Optimality -/

section SharpnessFamily

/-- Block-size sequence `![k⁴, k² - k, k, k, k² - k, k⁴]` for the sharpness family `G_λ`
(`λ = k² ≥ 4`, `main.tex` L768–769). -/
def sharpLambdaSeq (k : ℕ) : Fin 6 → ℕ :=
  ![k ^ 4, k ^ 2 - k, k, k, k ^ 2 - k, k ^ 4]

/-- Definitional unfolding of `sharpLambdaSeq`. -/
theorem sharpLambdaSeq_def (k : ℕ) :
    sharpLambdaSeq k = ![k ^ 4, k ^ 2 - k, k, k, k ^ 2 - k, k ^ 4] := by rfl

/-- Entrywise evaluation of `sharpLambdaSeq`. -/
@[simp, grind =]
theorem sharpLambdaSeq_apply (k : ℕ) (i : Fin 6) :
    sharpLambdaSeq k i = ![k ^ 4, k ^ 2 - k, k, k, k ^ 2 - k, k ^ 4] i := by rfl

/-- The 6-block sequential sum graph `G_λ` (`λ = k²`, `main.tex` L768–769) witnessing sharpness of
the exponent `3 / 2` in `theo_lambda`. -/
def sharpLambdaGraph (k : ℕ) :
    SimpleGraph (Σ i : Fin 6, Fin (sharpLambdaSeq k i)) :=
  cliqueSeq (sharpLambdaSeq k)

/-- Definitional unfolding of `sharpLambdaGraph`. -/
theorem sharpLambdaGraph_def (k : ℕ) :
    sharpLambdaGraph k = cliqueSeq (sharpLambdaSeq k) := by rfl

/-- Adjacency characterization in `sharpLambdaGraph k`. -/
@[simp, grind =]
theorem sharpLambdaGraph_adj (k : ℕ)
    (x y : Σ i : Fin 6, Fin (sharpLambdaSeq k i)) :
    (sharpLambdaGraph k).Adj x y ↔ (cliqueSeq (sharpLambdaSeq k)).Adj x y := Iff.rfl

/-- Decidable adjacency for `sharpLambdaGraph k`. -/
instance instDecidableRelSharpLambdaGraphAdj (k : ℕ) :
    DecidableRel (sharpLambdaGraph k).Adj :=
  fun x y ↦ decidable_of_iff _ (sharpLambdaGraph_adj k x y).symm

/-- Decidable adjacency for `(sharpLambdaGraph k).graphPower 2`. -/
instance instDecidableRelSharpLambdaGraphSquareAdj (k : ℕ) :
    DecidableRel ((sharpLambdaGraph k).graphPower 2).Adj := fun x y ↦
  decidable_of_iff
    (x ≠ y ∧ ((sharpLambdaGraph k).Adj x y ∨
      ∃ w : Σ i : Fin 6, Fin (sharpLambdaSeq k i),
        (sharpLambdaGraph k).Adj x w ∧ (sharpLambdaGraph k).Adj w y))
    graphPower_two_adj_iff.symm

/-- Every clique block of `sharpLambdaGraph k` is nonempty for `k ≥ 2`. -/
theorem sharpLambdaSeq_pos (k : ℕ) (hk : 2 ≤ k) (i : Fin 6) :
    0 < sharpLambdaSeq k i := by
  have hk2 : k < k ^ 2 := by nlinarith
  have hk4 : 0 < k ^ 4 := by nlinarith
  fin_cases i <;> simp only [sharpLambdaSeq_apply] <;> dsimp <;> omega

/-- `sharpLambdaGraph k` is connected for all `k ≥ 2`. -/
theorem sharpLambdaGraph_connected (k : ℕ) (hk : 2 ≤ k) :
    (sharpLambdaGraph k).Connected :=
  cliqueSeq_connected (by decide) (sharpLambdaSeq_pos k hk)

/-- `G_λ` (`λ = k²`) is `k²`-edge-connected for all `k ≥ 2` (`main.tex` L770). -/
theorem sharpLambdaGraph_isEdgeConnected (k : ℕ) (hk : 2 ≤ k) :
    (sharpLambdaGraph k).IsEdgeConnected (k ^ 2) := by
  rw [sharpLambdaGraph_def]
  refine cliqueSeq_isEdgeConnected (by decide) (k ^ 2) ?_ ?_
  · intro i
    have hkk2 : k ≤ k ^ 2 := by nlinarith
    have hk2 : 4 ≤ k ^ 2 := by nlinarith
    have hk2k4 : k ^ 2 + k ≤ k ^ 4 := by nlinarith
    fin_cases i <;> simp only [sharpLambdaSeq_apply] <;> dsimp <;> omega
  · intro i
    have hkk2 : k ≤ k ^ 2 := by nlinarith
    have hk2k4 : k ^ 2 ≤ k ^ 4 := by nlinarith
    have hk_sub : 1 ≤ k ^ 2 - k := by zify [hkk2]; nlinarith
    have hmul1 : k ^ 2 ≤ k ^ 4 * (k ^ 2 - k) :=
      le_trans hk2k4 (Nat.le_mul_of_pos_right _ hk_sub)
    have hmul2 : k ^ 2 ≤ (k ^ 2 - k) * k := by zify [hkk2]; nlinarith
    have hmul3 : k ^ 2 ≤ k * (k ^ 2 - k) := by zify [hkk2]; nlinarith
    have hmul4 : k ^ 2 ≤ (k ^ 2 - k) * k ^ 4 :=
      le_trans hk2k4 (Nat.le_mul_of_pos_left _ hk_sub)
    fin_cases i <;> simp only [sharpLambdaSeq_apply] <;> dsimp
    · exact hmul1
    · exact hmul2
    · exact le_of_eq (by ring)
    · exact hmul3
    · exact hmul4

private lemma sharpLambdaGraph_square_degree_eq (k : ℕ) (i : Fin 6)
    (u : Fin (sharpLambdaSeq k i))
    [Fintype ↑(((sharpLambdaGraph k).graphPower 2).neighborSet ⟨i, u⟩)] :
    ((sharpLambdaGraph k).graphPower 2).degree ⟨i, u⟩ =
      ((cliqueSeq (sharpLambdaSeq k)).graphPower 2).degree ⟨i, u⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w) ?_ ?_ ?_
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
  · intro _ _ _ _ h; exact h
  · intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩

/-- Minimum degree of `G_λ²` for `λ = k²` (`k ≥ 2`, `main.tex` L771):
`δ(G_λ²) = k⁴ + k² - 1 = λ² + λ - 1`. -/
theorem sharpLambdaGraph_square_minDegree (k : ℕ) (hk : 2 ≤ k)
    [DecidableRel ((sharpLambdaGraph k).graphPower 2).Adj] :
    ((sharpLambdaGraph k).graphPower 2).minDegree = k ^ 4 + k ^ 2 - 1 := by
  have hpos := sharpLambdaSeq_pos k hk
  have : Nonempty (Σ i : Fin 6, Fin (sharpLambdaSeq k i)) := ⟨⟨0, ⟨0, hpos 0⟩⟩⟩
  have hkk2 : k ≤ k ^ 2 := by nlinarith
  have hk4 : 1 ≤ k ^ 4 := by nlinarith
  have hge : k ^ 4 + k ^ 2 - 1 ≤ ((sharpLambdaGraph k).graphPower 2).minDegree := by
    refine SimpleGraph.le_minDegree_of_forall_le_degree _ _ ?_
    rintro ⟨i, u⟩
    rw [sharpLambdaGraph_square_degree_eq, cliqueSeq_graphPower_two_degree hpos]
    fin_cases i <;> simp only [sharpLambdaSeq_apply] <;> dsimp <;> omega
  have h0 : ((sharpLambdaGraph k).graphPower 2).degree ⟨0, ⟨0, hpos 0⟩⟩ = k ^ 4 + k ^ 2 - 1 := by
    rw [sharpLambdaGraph_square_degree_eq, cliqueSeq_graphPower_two_degree hpos]
    change (sharpLambdaSeq k 0 - 1) + 0 + 0 + sharpLambdaSeq k 1 + sharpLambdaSeq k 2 =
      k ^ 4 + k ^ 2 - 1
    simp only [sharpLambdaSeq_apply]; dsimp; omega
  have hm : ((sharpLambdaGraph k).graphPower 2).minDegree ≤
      ((sharpLambdaGraph k).graphPower 2).degree ⟨0, ⟨0, hpos 0⟩⟩ := by
    convert SimpleGraph.minDegree_le_degree ((sharpLambdaGraph k).graphPower 2) ⟨0, ⟨0, hpos 0⟩⟩
  exact le_antisymm (h0 ▸ hm) hge

/-- Edge-connectivity of `G_λ²` for `λ = k²` (`k ≥ 2`, `main.tex` L772):
`λ(G_λ²) = 2k³ - k² = 2λ^(3/2) - λ`. -/
theorem sharpLambdaGraph_square_edgeConnectivity (k : ℕ) (hk : 2 ≤ k) :
    ((sharpLambdaGraph k).graphPower 2).edgeConnectivity =
      ((2 * k ^ 3 - k ^ 2 : ℕ) : ℕ∞) := by
  have hpos := sharpLambdaSeq_pos k hk
  have hkk2 : k ≤ k ^ 2 := by nlinarith
  have hk23 : k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
  have hk4 : 1 ≤ k ^ 4 + k ^ 2 := by nlinarith
  have hmain : 2 * k ^ 3 - k ^ 2 ≤ k ^ 4 + k ^ 2 - 1 := by zify [hk23, hk4]; nlinarith
  have hcut : sharpLambdaSeq k 1 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 4 = 2 * k ^ 3 - k ^ 2 := by
    simp only [sharpLambdaSeq_apply]; dsimp; zify [hkk2, hk23]; ring
  have hLbd : sharpLambdaSeq k 1 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 4 ≤
      sharpLambdaSeq k 0 + sharpLambdaSeq k 1 + sharpLambdaSeq k 2 - 1 := by
    rw [hcut]; simp only [sharpLambdaSeq_apply]; dsimp; omega
  have hRbd : sharpLambdaSeq k 1 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 3 +
      sharpLambdaSeq k 2 * sharpLambdaSeq k 4 ≤
      sharpLambdaSeq k 3 + sharpLambdaSeq k 4 + sharpLambdaSeq k 5 - 1 := by
    rw [hcut]; simp only [sharpLambdaSeq_apply]; dsimp; omega
  rw [sharpLambdaGraph_def]
  have heq := cliqueSeq_sixBlock_square_edgeConnectivity hpos hLbd hRbd
  rwa [hcut] at heq

/-- For every `k ≥ 2`, `G_λ²` (`λ = k²`) is not maximally edge-connected. -/
theorem sharpLambdaGraph_square_not_isMaximallyEdgeConnected (k : ℕ) (hk : 2 ≤ k)
    [DecidableRel ((sharpLambdaGraph k).graphPower 2).Adj] :
    ¬ ((sharpLambdaGraph k).graphPower 2).IsMaximallyEdgeConnected := by
  rw [SimpleGraph.not_isMaximallyEdgeConnected_iff,
    sharpLambdaGraph_square_edgeConnectivity k hk,
    sharpLambdaGraph_square_minDegree k hk]
  norm_cast
  have hk23 : k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
  have hk4 : 1 ≤ k ^ 4 + k ^ 2 := by nlinarith
  zify [hk23, hk4]
  nlinarith

/-- The exponent `3 / 2` in `theo_lambda` is best possible (`main.tex` L765–773):
for every `α > 3 / 2` and `c > 0`, there exist `k ≥ 2` and `l : ℕ` such that `G_λ` (`λ = k²`)
is `λ`-edge-connected, `G_λ²` is not maximally edge-connected, `λ(G_λ²) = l`, and
`l < c * λ ^ α`. -/
theorem sharpLambdaGraph_exponent_sharp {α c : ℝ} (hα : (3 : ℝ) / 2 < α) (hc : 0 < c) :
    ∃ (k l : ℕ), 2 ≤ k ∧ (sharpLambdaGraph k).IsEdgeConnected (k ^ 2) ∧
      ¬ ((sharpLambdaGraph k).graphPower 2).IsMaximallyEdgeConnected ∧
      ((sharpLambdaGraph k).graphPower 2).edgeConnectivity = (l : ℕ∞) ∧
      (l : ℝ) < c * ((k ^ 2 : ℕ) : ℝ) ^ α := by
  let eps : ℝ := 2 * α - 3
  have heps : 0 < eps := by dsimp [eps]; linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt heps
  let M : ℕ := m + 1
  have hM_pos : 0 < M := Nat.succ_pos m
  have hM_lt : (1 : ℝ) / (M : ℝ) < eps := by simpa [M] using hm
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 : ℝ) (2 / c))
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact (by exact_mod_cast this : 2 < N).le
  have hN_c : 2 / c < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let k : ℕ := N ^ M
  have hk : 2 ≤ k := le_trans hN2 (Nat.le_self_pow hM_pos.ne' N)
  let l : ℕ := 2 * k ^ 3 - k ^ 2
  refine ⟨k, l, hk, sharpLambdaGraph_isEdgeConnected k hk,
    sharpLambdaGraph_square_not_isMaximallyEdgeConnected k hk,
    sharpLambdaGraph_square_edgeConnectivity k hk, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hl_le : (l : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
    have hk23 : k ^ 2 ≤ 2 * k ^ 3 := by nlinarith
    have hl_eq : (l : ℝ) = 2 * (k : ℝ) ^ 3 - (k : ℝ) ^ 2 := by
      dsimp [l]; rw [Nat.cast_sub hk23]; push_cast; rfl
    linarith [sq_nonneg (k : ℝ)]
  have hpow_eps : (N : ℝ) ≤ (k : ℝ) ^ eps := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hN_eq : (N : ℝ) = (k : ℝ) ^ ((1 : ℝ) / (M : ℝ)) := by
      have hk_cast : (k : ℝ) = (N : ℝ) ^ M := by dsimp [k]; push_cast; rfl
      rw [hk_cast, ← Real.rpow_natCast, ← Real.rpow_mul hN0, mul_one_div_cancel hM_ne,
        Real.rpow_one]
    exact hN_eq ▸ Real.rpow_le_rpow_of_exponent_le hk1 hM_lt.le
  have h2_lt : (2 : ℝ) < c * (k : ℝ) ^ eps :=
    lt_of_lt_of_le (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hN_c)
      (mul_le_mul_of_nonneg_left hpow_eps hc.le)
  have h_eq_rhs : c * ((k ^ 2 : ℕ) : ℝ) ^ α = c * (k : ℝ) ^ eps * (k : ℝ) ^ 3 := by
    have hk2_cast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ (2 : ℕ) := by push_cast; rfl
    rw [hk2_cast, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    norm_num
    rw [show (2 : ℝ) * α = eps + ((3 : ℕ) : ℝ) by norm_num; dsimp [eps]; ring,
      Real.rpow_add hk_pos, Real.rpow_natCast]
    ring
  rw [h_eq_rhs]
  exact lt_of_le_of_lt hl_le (mul_lt_mul_of_pos_right h2_lt (pow_pos hk_pos 3))

end SharpnessFamily

end Papers.arxiv_2408_09020
