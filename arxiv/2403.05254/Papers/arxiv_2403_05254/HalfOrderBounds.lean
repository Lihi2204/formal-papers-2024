module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Reza Hosseini Dolatabadi,
   Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei, "On the Δ-edge stability number of
   graphs", arXiv:2403.05254 (v2), https://arxiv.org/abs/2403.05254, DOI:
   https://doi.org/10.1016/j.ejc.2025.104167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2403_05254.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2403_05254.MinimumMitigating
import Papers.arxiv_2403_05254.MitigatingSets

/-!
# Half-Order Upper Bounds for the Δ-Edge Stability Number

This module formalizes Section 5 (`\label{sec:1/2-bound}`) of Akbari, Hosseini Dolatabadi,
Jamaali, Klavžar, and Movarraei (`arXiv:2403.05254v2`) on canonical `Mathlib` and `PaperLib`
`SimpleGraph` carriers under standard Lean axioms:

- **Bipartite half-order bound** (Corollary 5.1):
  `two_mul_edgeStability_le_card_of_isBipartite` and `edgeStability_le_half_card_of_isBipartite`.
- **Core saturation from proper Δ-edge coloring of the core** (Theorem 5.2,
  `\label{thm: coloring core}`):
  `exists_isMatching_saturating_core_of_isProperEdgeColoring_core` and
  `exists_isMatching_saturating_core_of_colorable_core`.
- **Class 1 core and Class 1 graph half-order bounds** (Corollary 5.3):
  `two_mul_edgeStability_le_card_of_isClassOne_core`,
  `edgeStability_le_half_card_of_isClassOne_core`,
  `two_mul_edgeStability_le_card_of_isClassOne`, and
  `edgeStability_le_half_card_of_isClassOne`.
- **Factor-criticality at maximum Tutte violators** (Lemma 5.4, `\label{lem: factor critical}`):
  `isFactorCritical_connectedComponent_of_max_isTutteViolator` and
  `exists_max_isTutteViolator_isFactorCritical`.
- **Dense connected half-order ceiling bound** (Theorem 5.5, `\label{thm: dense graph}`):
  `two_mul_edgeStability_le_card_add_one_of_connected_maxDegree_ge` and
  `edgeStability_le_ceil_half_card_of_connected_maxDegree_ge`.
- **Sharpness family for the maximum-degree threshold** (Remark 5.6, Fig. 2
  `\label{fig: tight example}`): `denseSharpnessGraph`, `connected_denseSharpnessGraph`,
  `maxDegree_denseSharpnessGraph`, `edgeStability_denseSharpnessGraph_ge`, and
  `denseSharpnessGraph_sharpness`.
- **Size bound and disconnected counterexample** (Corollary 5.7):
  `disjointTwoTriangles`, `counterexample_size_bound_disconnected`, and
  `edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge`.

## Source correspondence

- Corollary 5.1 (`main.tex`, lines 503–505):
  `two_mul_edgeStability_le_card_of_isBipartite`, `edgeStability_le_half_card_of_isBipartite`.
- Theorem 5.2, `\label{thm: coloring core}` (`main.tex`,
  lines 509–536): `exists_isMatching_saturating_core_of_isProperEdgeColoring_core`,
  `exists_isMatching_saturating_core_of_colorable_core`.
- Corollary 5.3 (`main.tex`, lines 540–542):
  `two_mul_edgeStability_le_card_of_isClassOne_core`,
  `edgeStability_le_half_card_of_isClassOne_core`,
  `two_mul_edgeStability_le_card_of_isClassOne`, `edgeStability_le_half_card_of_isClassOne`.
- Lemma 5.4, `\label{lem: factor critical}` (`main.tex`,
  lines 551–560): `isFactorCritical_connectedComponent_of_max_isTutteViolator`,
  `exists_max_isTutteViolator_isFactorCritical`.
- Theorem 5.5, `\label{thm: dense graph}` (`main.tex`,
  lines 564–587): `two_mul_edgeStability_le_card_add_one_of_connected_maxDegree_ge`,
  `edgeStability_le_ceil_half_card_of_connected_maxDegree_ge`.
- Remark 5.6 and Fig. 2, `\label{fig: tight example}` (`main.tex`,
  lines 590–669): `denseSharpnessGraph`, `connected_denseSharpnessGraph`,
  `maxDegree_denseSharpnessGraph`, `edgeStability_denseSharpnessGraph_ge`,
  `denseSharpnessGraph_sharpness`.
- Corollary 5.7 (`main.tex`, lines 671–675):
  `disjointTwoTriangles`, `counterexample_size_bound_disconnected`,
  `edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge`.

## Formalization notes

- **Corollary 5.7** (`main.tex`, lines 673–675, `arXiv:2403.05254v2`)
  derives `es_Δ(G) ≤ ⌈n / 2⌉` from `|E(G)| ≥ n(n - 2) / 6` via Theorem 5.5
  (`\label{thm: dense graph}`), which assumes `G` is connected, without stating connectedness in
  Corollary 5.7. Without connectedness the bound fails: on `K₃ ⊔ K₃` (`disjointTwoTriangles` on
  `Fin 2 × Fin 3`), `n = 6` and `|E| = 6 ≥ 6(6 - 2) / 6 = 4`, whereas `edgeStability = 4 > 3 =
  ⌈6 / 2⌉` (`counterexample_size_bound_disconnected`). Adding `hconn : G.Connected` gives the sharp
  valid statement (`edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_05254

open Finset SimpleGraph

/-! ### 1. Bipartite Half-Order Bound (Corollary 5.1) -/

section BipartiteBound

variable {V : Type*}

/-- **Bipartite half-order bound** (integer form): for every finite bipartite simple graph `G`,
`2 * edgeStability G ≤ Fintype.card V`. -/
theorem two_mul_edgeStability_le_card_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    2 * edgeStability G ≤ Fintype.card V := by
  classical
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  let X : Finset V := A.toFinset
  let Y : Finset V := Finset.univ \ X
  have hX_indep : G.IsIndepSet (X : Set V) := fun u hu v hv _ hadj ↦ by
    have huA := Set.mem_toFinset.mp (Finset.mem_coe.mp hu)
    have hvA := Set.mem_toFinset.mp (Finset.mem_coe.mp hv)
    exact (hAB.2 hadj).elim (fun h ↦ Set.disjoint_left.mp hAB.1 hvA h.2)
      (fun h ↦ Set.disjoint_left.mp hAB.1 huA h.1)
  have hY_indep : G.IsIndepSet (Y : Set V) := fun u hu v hv _ hadj ↦ by
    have huNotA : u ∉ A := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2
      (Set.mem_toFinset.mpr h)
    have hvNotA : v ∉ A := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).2
      (Set.mem_toFinset.mpr h)
    exact (hAB.2 hadj).elim (fun h ↦ huNotA h.1) (fun h ↦ hvNotA h.2)
  have hX_le : X.card ≤ G.indepNum := hX_indep.card_le_indepNum
  have hY_le : Y.card ≤ G.indepNum := hY_indep.card_le_indepNum
  have hpart : Y.card + X.card = Fintype.card V := by
    simpa [Y] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  have hes := edgeStability_le_card_sub_indepNum G
  omega

/-- **Bipartite half-order bound**: if `G` is a finite bipartite simple graph, then
`(edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2`. -/
theorem edgeStability_le_half_card_of_isBipartite [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have h : (2 : ℝ) * (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_edgeStability_le_card_of_isBipartite hbip
  linarith

end BipartiteBound

/-! ### 2. Shared Cut, Component, and Core-Saturation Helpers -/

section SharedHelpers

variable {V : Type*}

private lemma maxDegree_pos_of_ne_bot_hob [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G ≠ ⊥) : 0 < G.maxDegree :=
  Nat.pos_of_ne_zero (maxDegree_eq_zero_iff.not.mpr hG)

private lemma edgeStability_eq_zero_of_eq_bot [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G = ⊥) : edgeStability G = 0 := by
  subst hG; convert @edgeStability_bot V ‹_›

/-- Number of ordered adjacent pairs `(u, y) ∈ X ×ˢ Y`; equals `e_G(X, Y)` when `Disjoint X Y`. -/
private def cutCard [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : ℕ :=
  ∑ u ∈ X, (G.neighborFinset u ∩ Y).card

private lemma card_filter_prod_adj_eq_cutCard [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    ((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2).card = cutCard G X Y := by
  rw [Finset.card_filter, Finset.sum_product, cutCard]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1; ext y
  simp [G.mem_neighborFinset, and_comm]

private lemma cutCard_le_card_mul_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X S : Finset V) :
    cutCard G X S ≤ S.card * G.maxDegree := by
  rw [← card_filter_prod_adj_eq_cutCard, Finset.card_filter, Finset.sum_product_right]
  calc ∑ s ∈ S, ∑ u ∈ X, (if G.Adj u s then 1 else 0)
      ≤ ∑ s ∈ S, G.degree s := Finset.sum_le_sum fun s _ ↦ by
        rw [← Finset.card_filter, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun u hu ↦ ?_
        exact (G.mem_neighborFinset s u).mpr (Finset.mem_filter.mp hu).2.symm
    _ ≤ ∑ _s ∈ S, G.maxDegree := Finset.sum_le_sum fun s _ ↦ G.degree_le_maxDegree s
    _ = S.card * G.maxDegree := by simp

private noncomputable def delCompVerts [Finite V] {G : SimpleGraph V} {S : Finset V}
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) : Finset V :=
  (Set.toFinite (Subtype.val '' K.supp)).toFinset

private lemma mem_delCompVerts [Finite V] {G : SimpleGraph V} {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} {x : V} :
    x ∈ delCompVerts K ↔ ∃ z ∈ K.supp, z.1 = x := by
  simp [delCompVerts]

private lemma delCompVerts_disj [Finite V] {G : SimpleGraph V} {S : Finset V}
    {K₁ K₂ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent} (hne : K₁ ≠ K₂) :
    Disjoint (delCompVerts K₁) (delCompVerts K₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  obtain ⟨z₁, hz₁, rfl⟩ := mem_delCompVerts.mp hv₁
  obtain ⟨z₂, hz₂, hz₁₂⟩ := mem_delCompVerts.mp hv₂
  exact hne (ConnectedComponent.eq_of_common_vertex hz₁ (Subtype.ext hz₁₂.symm ▸ hz₂))

private lemma delCompVerts_props [Finite V] {G : SimpleGraph V} {S A : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hKA : ∀ z ∈ K.supp, z.1 ∈ (A : Set V)) :
    (delCompVerts K).Nonempty ∧
    (delCompVerts K).card = K.supp.ncard ∧
    delCompVerts K ⊆ A ∧
    Disjoint (delCompVerts K) S ∧
    (∀ u ∈ delCompVerts K, ∀ w, G.Adj u w → w ∈ delCompVerts K ∨ w ∈ S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := K.nonempty_supp
    exact ⟨z.1, mem_delCompVerts.mpr ⟨z, hz, rfl⟩⟩
  · have hcoe : (delCompVerts K : Set V) = Subtype.val '' K.supp := by
      ext x; simp [mem_delCompVerts]
    rw [← Set.ncard_coe_finset, hcoe, Set.ncard_image_of_injective K.supp Subtype.val_injective]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_delCompVerts.mp hx
    exact hKA z hz
  · refine Finset.disjoint_left.mpr fun x hx hxS ↦ ?_
    obtain ⟨z, _, rfl⟩ := mem_delCompVerts.mp hx
    exact z.2.2 hxS
  · intro u hu w hadj
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · left
      obtain ⟨z, hz, rfl⟩ := mem_delCompVerts.mp hu
      let w' : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
        ⟨w, trivial, Finset.mem_coe.not.mpr hwS⟩
      have hadjGS : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.Adj z w' :=
        Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
          ⟨trivial, z.2.2, trivial, w'.2.2, Subgraph.top_adj.mpr hadj⟩)
      exact mem_delCompVerts.mpr ⟨w', (K.mem_supp_congr_adj hadjGS).mp hz, rfl⟩

private lemma two_mul_edgeStability_le_card_of_saturating_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hM : ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts) :
    2 * edgeStability G ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM_match, hM_sat⟩ := hM
  let S : Finset (Sym2 V) := G.edgeFinset.filter (· ∈ M.edgeSet)
  have hcoe : (S : Set (Sym2 V)) = M.edgeSet := by
    ext e; simp only [S, Finset.mem_coe, Finset.mem_filter, mem_edgeFinset]
    exact ⟨And.right, fun he ↦ ⟨M.edgeSet_subset he, he⟩⟩
  have hS_match : G.IsMatchingSet (S : Set (Sym2 V)) := hcoe ▸ hM_match.isMatchingSet_edgeSet
  have hS_mit : IsMitigatingSet G (S : Set (Sym2 V)) := by
    rw [isMitigatingSet_iff_exists_incidence hG hS_match.1]
    intro v hv
    obtain ⟨w, hvw, _⟩ := hM_match (hM_sat hv)
    exact ⟨s(v, w), hcoe.symm ▸ (show s(v, w) ∈ M.edgeSet from hvw), Sym2.mem_mk_left v w⟩
  have hle := edgeStability_le_card_of_isMitigatingSet hS_mit
  have hcard := hS_match.two_mul_card_le_card
  omega

end SharedHelpers

/-! ### 3. Proper Δ-Edge Coloring of the Core and Class 1 Bounds (Theorem 5.2 & Corollary 5.3) -/

section CoreColoringAndClassOne

variable {V : Type*}

private lemma even_card_of_fpf_involution {α : Type*} (s : Finset α)
    (τ : s → s) (hinv : ∀ x, τ (τ x) = x) (hne : ∀ x, τ x ≠ x) :
    Even s.card := by
  classical
  let orb : s → Finset s := fun x ↦ {x, τ x}
  let Orbs : Finset (Finset s) := Finset.univ.image orb
  have hfib : ∀ B ∈ Orbs, (Finset.univ.filter fun x : s ↦ orb x = B).card = 2 := by
    intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    have hset : (Finset.univ.filter fun y : s ↦ orb y = orb x) = {x, τ x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, orb]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · have hy_in : y ∈ ({y, τ y} : Finset s) := Finset.mem_insert_self y {τ y}
        rw [hy] at hy_in
        simpa using hy_in
      rintro (rfl | rfl)
      · rfl
      · rw [hinv x, Finset.pair_comm]
    rw [hset, Finset.card_pair (hne x).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := orb) (s := (Finset.univ : Finset s))
    (t := Orbs) (fun x hx ↦ Finset.mem_image_of_mem orb hx)
  rw [Finset.card_univ, Fintype.card_coe] at hsum
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  exact ⟨Orbs.card, by ring⟩

/-- **Core saturation from proper Δ-edge coloring** (`EdgeLabeling` form): if `G ≠ ⊥` and
`G.induce (core G : Set V)` admits a proper edge coloring with palette `Fin G.maxDegree`, then `G`
admits a matching saturating `core G`. -/
theorem exists_isMatching_saturating_core_of_isProperEdgeColoring_core [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥)
    {c : (G.induce (core G : Set V)).EdgeLabeling (Fin G.maxDegree)}
    (hc : (G.induce (core G : Set V)).IsProperEdgeColoring c) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts := by
  classical
  have hΔ_pos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot_hob hG
  let A : Finset V := core G
  have hc_adj := ((G.induce (A : Set V)).isProperEdgeColoring_iff_forall_adj).mp hc
  let N_in (u : ↥(A : Set V)) : Finset V := G.neighborFinset u.1 ∩ A
  let N_out (u : ↥(A : Set V)) : Finset V := G.neighborFinset u.1 \ A
  let colIn (u : ↥(A : Set V)) : N_in u → Fin G.maxDegree := fun w ↦
    c ⟨s(u, ⟨w.1, (Finset.mem_inter.mp w.2).2⟩),
      (G.mem_neighborFinset u.1 w.1).mp (Finset.mem_inter.mp w.2).1⟩
  have hcolIn_inj (u : ↥(A : Set V)) : Function.Injective (colIn u) := fun w₁ w₂ heq ↦ by
    have hsub := hc_adj u ⟨w₁.1, (Finset.mem_inter.mp w₁.2).2⟩
      ⟨w₂.1, (Finset.mem_inter.mp w₂.2).2⟩
      ((G.mem_neighborFinset u.1 w₁.1).mp (Finset.mem_inter.mp w₁.2).1)
      ((G.mem_neighborFinset u.1 w₂.1).mp (Finset.mem_inter.mp w₂.2).1) heq
    exact Subtype.ext (congrArg (fun z : ↥(A : Set V) ↦ z.1) hsub)
  let usedColors (u : ↥(A : Set V)) : Finset (Fin G.maxDegree) := Finset.univ.image (colIn u)
  let remColors (u : ↥(A : Set V)) : Finset (Fin G.maxDegree) := Finset.univ \ usedColors u
  have hcard_eq (u : ↥(A : Set V)) : (N_out u).card = (remColors u).card := by
    have hpartN : (N_in u).card + (N_out u).card = G.maxDegree := by
      have h1 := Finset.card_inter_add_card_sdiff (G.neighborFinset u.1) A
      rwa [G.card_neighborFinset_eq_degree, mem_core.mp u.2] at h1
    have hused : (usedColors u).card = (N_in u).card := by
      rw [Finset.card_image_of_injective _ (hcolIn_inj u), Finset.card_univ, Fintype.card_coe]
    have hpartC : (remColors u).card + (usedColors u).card = G.maxDegree := by
      simpa [remColors] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (usedColors u))
    omega
  let φ (u : ↥(A : Set V)) : N_out u ≃ remColors u := Finset.equivOfCardEq (hcard_eq u)
  let incColor (u : ↥(A : Set V)) (w : G.neighborFinset u.1) : Fin G.maxDegree :=
    if hwA : w.1 ∈ A then
      c ⟨s(u, ⟨w.1, hwA⟩), (G.mem_neighborFinset u.1 w.1).mp w.2⟩
    else
      (φ u ⟨w.1, Finset.mem_sdiff.mpr ⟨w.2, hwA⟩⟩).1
  have hinc_bij (u : ↥(A : Set V)) : Function.Bijective (incColor u) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun w₁ w₂ heq ↦ ?_, ?_⟩
    · dsimp only [incColor] at heq
      split_ifs at heq with h1 h2 h2
      · have hsub := hc_adj u ⟨w₁.1, h1⟩ ⟨w₂.1, h2⟩
          ((G.mem_neighborFinset u.1 w₁.1).mp w₁.2) ((G.mem_neighborFinset u.1 w₂.1).mp w₂.2) heq
        exact Subtype.ext (congrArg (fun z : ↥(A : Set V) ↦ z.1) hsub)
      · exfalso
        have hrem := (φ u ⟨w₂.1, Finset.mem_sdiff.mpr ⟨w₂.2, h2⟩⟩).2
        have hused : colIn u ⟨w₁.1, Finset.mem_inter.mpr ⟨w₁.2, h1⟩⟩ ∈ usedColors u :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact (Finset.mem_sdiff.mp hrem).2 (heq ▸ hused)
      · exfalso
        have hrem := (φ u ⟨w₁.1, Finset.mem_sdiff.mpr ⟨w₁.2, h1⟩⟩).2
        have hused : colIn u ⟨w₂.1, Finset.mem_inter.mpr ⟨w₂.2, h2⟩⟩ ∈ usedColors u :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact (Finset.mem_sdiff.mp hrem).2 (heq.symm ▸ hused)
      · have hinj := (φ u).injective (Subtype.ext heq)
        exact Subtype.ext (congrArg (fun z : ↥(N_out u) ↦ z.1) hinj)
    · rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, mem_core.mp u.2, Fintype.card_fin]
  have hinc_symm : ∀ (u v : ↥(A : Set V)) (huv : G.Adj u.1 v.1),
      incColor u ⟨v.1, (G.mem_neighborFinset u.1 v.1).mpr huv⟩ =
        incColor v ⟨u.1, (G.mem_neighborFinset v.1 u.1).mpr huv.symm⟩ := by
    intro u v huv
    have huA : u.1 ∈ A := u.2; have hvA : v.1 ∈ A := v.2
    simp only [incColor, huA, hvA, ↓reduceDIte]
    exact congrArg c (Subtype.ext Sym2.eq_swap)
  by_contra hno
  have hnot_tutte : ¬ ∀ S : Set V, G.relOddComponents (A : Set V) S ≤ S.ncard := fun hle ↦
    hno (exists_isMatching_saturating_of_relOddComponents_le hle)
  push Not at hnot_tutte
  obtain ⟨Sset, hSlt⟩ := hnot_tutte
  let S : Finset V := Sset.toFinset
  have hS_coe : (S : Set V) = Sset := Set.coe_toFinset Sset
  let G_S := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let relSet : Set G_S.ConnectedComponent :=
    G_S.oddComponents ∩ {K | ∀ z ∈ K.supp, z.1 ∈ (A : Set V)}
  let ℱ : Finset G_S.ConnectedComponent := relSet.toFinset
  have hℱ_card : S.card + 1 ≤ ℱ.card := by
    have hlt' : (S : Set V).ncard < G.relOddComponents (A : Set V) (S : Set V) := by
      rwa [hS_coe]
    rw [Set.ncard_coe_finset] at hlt'
    have hℱ_eq : ℱ.card = G.relOddComponents (A : Set V) (S : Set V) := by
      rw [← Set.ncard_eq_toFinset_card' relSet, ← relOddComponents_def]
    omega
  have hclaim : ∀ K ∈ ℱ, G.maxDegree ≤ cutCard G (delCompVerts K) S := by
    intro K hKℱ
    obtain ⟨hK_odd, hK_A⟩ := Set.mem_toFinset.mp hKℱ
    obtain ⟨_, hC_card, hC_A, _, hC_closed⟩ := delCompVerts_props (A := A) hK_A
    by_contra hlt
    push Not at hlt
    let C := delCompVerts K
    let cutPairs : Finset (V × V) := (C ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
    have hpair_mem : ∀ p ∈ cutPairs, p.1 ∈ A ∧ G.Adj p.1 p.2 := fun p hp ↦
      ⟨hC_A (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    let cutColors : Finset (Fin G.maxDegree) := cutPairs.attach.image fun ⟨p, hp⟩ ↦
      incColor ⟨p.1, (hpair_mem p hp).1⟩
        ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr (hpair_mem p hp).2⟩
    have hcol_lt : cutColors.card < (Finset.univ : Finset (Fin G.maxDegree)).card := by
      calc cutColors.card
          ≤ cutPairs.attach.card := Finset.card_image_le
        _ = cutCard G C S := by rw [Finset.card_attach, card_filter_prod_adj_eq_cutCard]
        _ < G.maxDegree := hlt
        _ = (Finset.univ : Finset (Fin G.maxDegree)).card := by simp
    obtain ⟨t, _, htNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcol_lt
    let e_u (u : C) := Equiv.ofBijective (incColor ⟨u.1, hC_A u.2⟩) (hinc_bij ⟨u.1, hC_A u.2⟩)
    have hτ_in_C : ∀ u : C, ((e_u u).symm t).1 ∈ C := by
      intro u
      set w := (e_u u).symm t
      have hadj : G.Adj u.1 w.1 := (G.mem_neighborFinset u.1 w.1).mp w.2
      rcases hC_closed u.1 u.2 w.1 hadj with hwC | hwS
      · exact hwC
      · exfalso
        have hp_in : (u.1, w.1) ∈ cutPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨u.2, hwS⟩, hadj⟩
        have heq_t : incColor ⟨u.1, hC_A u.2⟩ w = t := (e_u u).apply_symm_apply t
        exact htNot (heq_t ▸ Finset.mem_image.mpr ⟨⟨(u.1, w.1), hp_in⟩, Finset.mem_attach _ _, rfl⟩)
    let τ : C → C := fun u ↦ ⟨((e_u u).symm t).1, hτ_in_C u⟩
    have hτ_ne : ∀ u : C, τ u ≠ u := fun u h ↦
      G.ne_of_adj ((G.mem_neighborFinset u.1 _).mp ((e_u u).symm t).2)
        (congrArg Subtype.val h).symm
    have hτ_inv : ∀ u : C, τ (τ u) = u := by
      intro u
      set v : C := τ u
      have huv : G.Adj u.1 v.1 := (G.mem_neighborFinset u.1 v.1).mp ((e_u u).symm t).2
      have hcol_uv : incColor ⟨u.1, hC_A u.2⟩ ⟨v.1, (G.mem_neighborFinset u.1 v.1).mpr huv⟩ = t :=
        (e_u u).apply_symm_apply t
      have hcol_vu : incColor ⟨v.1, hC_A v.2⟩
          ⟨u.1, (G.mem_neighborFinset v.1 u.1).mpr huv.symm⟩ = t :=
        (hinc_symm ⟨u.1, hC_A u.2⟩ ⟨v.1, hC_A v.2⟩ huv).symm.trans hcol_uv
      have hsymm_eq : (e_u v).symm t = ⟨u.1, (G.mem_neighborFinset v.1 u.1).mpr huv.symm⟩ :=
        (e_u v).injective (by simpa [e_u] using hcol_vu.symm)
      exact Subtype.ext (congrArg (fun z : ↥(G.neighborFinset v.1) ↦ z.1) hsymm_eq)
    have heven : Even C.card := even_card_of_fpf_involution C τ hτ_inv hτ_ne
    exact (Nat.not_even_iff_odd.mpr hK_odd) (hC_card ▸ heven)
  have hsum_eq : cutCard G (ℱ.biUnion delCompVerts) S = ∑ K ∈ ℱ, cutCard G (delCompVerts K) S :=
    Finset.sum_biUnion fun _ _ _ _ hne ↦ delCompVerts_disj hne
  have hlower : (S.card + 1) * G.maxDegree ≤ cutCard G (ℱ.biUnion delCompVerts) S := by
    rw [hsum_eq]
    calc (S.card + 1) * G.maxDegree
        ≤ ℱ.card * G.maxDegree := Nat.mul_le_mul_right _ hℱ_card
      _ = ∑ _K ∈ ℱ, G.maxDegree := by simp
      _ ≤ ∑ K ∈ ℱ, cutCard G (delCompVerts K) S := Finset.sum_le_sum hclaim
  have hcontra := hlower.trans (cutCard_le_card_mul_maxDegree G (ℱ.biUnion delCompVerts) S)
  rw [add_mul, one_mul] at hcontra
  omega

/-- **Core saturation from Δ-colorability of the core line graph**: if `G ≠ ⊥` and the line graph
of `G.induce (core G : Set V)` is `G.maxDegree`-colorable, then `G` admits a matching saturating
`core G`. -/
theorem exists_isMatching_saturating_core_of_colorable_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥)
    (hcol : (G.induce (core G : Set V)).lineGraph.Colorable G.maxDegree) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (core G : Set V) ⊆ M.verts := by
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  exact exists_isMatching_saturating_core_of_isProperEdgeColoring_core hG hc

/-- **Class 1 core half-order bound** (integer form): if `G.induce (core G : Set V)` is Class 1,
then `2 * edgeStability G ≤ Fintype.card V`. -/
theorem two_mul_edgeStability_le_card_of_isClassOne_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hclass : (G.induce (core G : Set V)).IsClassOne) :
    2 * edgeStability G ≤ Fintype.card V := by
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG]; omega
  · have hdeg_le : (G.induce (core G : Set V)).maxDegree ≤ G.maxDegree := by
      refine maxDegree_le_of_forall_degree_le _ _ fun u ↦ ?_
      have hle : (G.induce (core G : Set V)).degree u ≤ G.degree u.1 := by
        rw [← ncard_neighborSet, ← ncard_neighborSet,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact Set.ncard_le_ncard fun w ⟨x, hx, hxw⟩ ↦ hxw ▸ hx
      exact hle.trans (G.degree_le_maxDegree u.1)
    exact two_mul_edgeStability_le_card_of_saturating_core hG
      (exists_isMatching_saturating_core_of_colorable_core hG
        ((isClassOne_iff_colorable.mp hclass).mono hdeg_le))

/-- **Class 1 core half-order bound**: if `G.induce (core G : Set V)` is Class 1, then
`(edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2`. -/
theorem edgeStability_le_half_card_of_isClassOne_core [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hclass : (G.induce (core G : Set V)).IsClassOne) :
    (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have h : (2 : ℝ) * (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_edgeStability_le_card_of_isClassOne_core hclass
  linarith

/-- **Class 1 graph half-order bound** (integer form): if `G` is Class 1, then
`2 * edgeStability G ≤ Fintype.card V`. -/
theorem two_mul_edgeStability_le_card_of_isClassOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hclass : G.IsClassOne) :
    2 * edgeStability G ≤ Fintype.card V := by
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG]; omega
  · obtain ⟨c, hc⟩ := isClassOne_iff_exists_isProperEdgeColoring.mp hclass
    let emb : G.induce (core G : Set V) ↪g G := Embedding.induce (core G : Set V)
    exact two_mul_edgeStability_le_card_of_saturating_core hG
      (exists_isMatching_saturating_core_of_isProperEdgeColoring_core hG
        (hc.pullback_of_injective emb.toHom emb.injective))

/-- **Class 1 graph half-order bound**: if `G` is Class 1, then
`(edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2`. -/
theorem edgeStability_le_half_card_of_isClassOne [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hclass : G.IsClassOne) :
    (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have h : (2 : ℝ) * (edgeStability G : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_edgeStability_le_card_of_isClassOne hclass
  linarith

end CoreColoringAndClassOne

/-! ### 4. Factor-Criticality at Maximum Tutte Violators (Lemma 5.4) -/

section FactorCriticalLemma

variable {V : Type*}

/-- **Factor-criticality at maximum Tutte violators**: if `S : Finset V` maximizes `Finset.card`
among `{T : Finset V | G.IsTutteViolator (T : Set V)}`, then every connected component of `G - S`
is factor-critical. -/
theorem isFactorCritical_connectedComponent_of_max_isTutteViolator [Finite V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsTutteViolator (S : Set V))
    (hmax : ∀ T : Finset V, G.IsTutteViolator (T : Set V) → T.card ≤ S.card)
    (K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent) :
    K.toSimpleGraph.IsFactorCritical :=
  SimpleGraph.isFactorCritical_connectedComponent_of_max_isTutteViolator hS hmax K

/-- **Existence of a maximum Tutte violator with factor-critical components**: if a finite simple
graph `G` has no perfect matching, then there exists a maximum-cardinality Tutte violator
`S : Finset V` (`o(G - S) > |S|`), and every connected component of `G - S` is factor-critical. -/
theorem exists_max_isTutteViolator_isFactorCritical [Finite V] {G : SimpleGraph V}
    (hnoPM : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ S : Finset V,
      G.IsTutteViolator (S : Set V) ∧
      (∀ T : Finset V, G.IsTutteViolator (T : Set V) → T.card ≤ S.card) ∧
      ∀ K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
        K.toSimpleGraph.IsFactorCritical := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.tutte] at hnoPM
  push Not at hnoPM
  obtain ⟨S₀, hS₀⟩ := hnoPM
  let 𝒱 : Finset (Finset V) := Finset.univ.filter fun T : Finset V ↦ G.IsTutteViolator (T : Set V)
  have h𝒱_ne : 𝒱.Nonempty :=
    ⟨S₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS₀⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image 𝒱 Finset.card h𝒱_ne
  have hS_viol : G.IsTutteViolator (S : Set V) := (Finset.mem_filter.mp hS_mem).2
  have hmax : ∀ T : Finset V, G.IsTutteViolator (T : Set V) → T.card ≤ S.card := fun T hT ↦
    hS_max T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  exact ⟨S, hS_viol, hmax, isFactorCritical_connectedComponent_of_max_isTutteViolator hS_viol hmax⟩

end FactorCriticalLemma

/-! ### 5. Dense Connected Graphs: Theorem 5.5 (`\label{thm: dense graph}`) -/

section DenseGraphs

variable {V : Type*}

private lemma nat_ceil_half_eq (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 0 < k := by omega
      have hdiv : (k + k + 1) / 2 = k := by omega
      rw [hdiv]
      constructor
      · have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
        rw [hcast]; push_cast; linarith
      · push_cast; linarith
    · have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [hdiv, Nat.add_sub_cancel]
      constructor <;> (push_cast; linarith)

private lemma exists_edges_covering_component_erase_of_isFactorCritical [Finite V]
    {G : SimpleGraph V} {S : Finset V}
    {K : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent}
    (hfc : K.toSimpleGraph.IsFactorCritical) (z₀ : K.supp) :
    ∃ M : Finset (Sym2 V),
      (M : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (∀ w ∈ delCompVerts K, w ≠ z₀.1.1 → ∃ e ∈ M, w ∈ e) ∧
      2 * M.card + 1 ≤ (delCompVerts K).card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨τ, hτ_inv, hτ_ne, hτ_adj⟩ := hfc.exists_involution_adj z₀
  let D := {y : K.supp // y ≠ z₀}
  let g : D → Sym2 V := fun x ↦ s(x.1.1.1, (τ x).1.1.1)
  let M : Finset (Sym2 V) := Finset.univ.image g
  have hM_sub : (M : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact Subgraph.coe_adj_sub ((⊤ : G.Subgraph).deleteVerts (S : Set V)) _ _
      ((K.toSimpleGraph_adj x.1.2 (τ x).1.2).mp (hτ_adj x))
  have hM_cov : ∀ w ∈ delCompVerts K, w ≠ z₀.1.1 → ∃ e ∈ M, w ∈ e := by
    intro w hw hwne
    obtain ⟨u, hu, rfl⟩ := mem_delCompVerts.mp hw
    let y : K.supp := ⟨u, hu⟩
    have hyne : y ≠ z₀ := fun h ↦ hwne (congrArg (fun q : K.supp ↦ q.1.1) h)
    exact ⟨g ⟨y, hyne⟩, Finset.mem_image_of_mem g (Finset.mem_univ _), Sym2.mem_mk_left _ _⟩
  have hfib : ∀ e ∈ M, 2 ≤ (Finset.univ.filter fun x : D ↦ g x = e).card := by
    intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    have hpair : ({x, τ x} : Finset D) ⊆ Finset.univ.filter fun y : D ↦ g y = g x := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rw [Finset.mem_singleton.mp hy']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [g, hτ_inv x, Sym2.eq_swap]⟩
    exact (Finset.card_pair (hτ_ne x).symm).symm.le.trans (Finset.card_le_card hpair)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset D)) (t := M)
    (fun x hx ↦ Finset.mem_image_of_mem g hx)
  have h2M : 2 * M.card ≤ Fintype.card D := by
    rw [← Finset.card_univ, hsum]
    calc 2 * M.card = ∑ _e ∈ M, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ M, (Finset.univ.filter fun x : D ↦ g x = e).card := Finset.sum_le_sum hfib
  have hD_card : Fintype.card D + 1 = (delCompVerts K).card := by
    have hposK : 1 ≤ Fintype.card K.supp := Fintype.card_pos_iff.mpr ⟨z₀⟩
    have hc : Fintype.card D = Fintype.card K.supp - Fintype.card {y : K.supp // y = z₀} :=
      Fintype.card_subtype_compl (fun y : K.supp ↦ y = z₀)
    have hsing : Fintype.card {y : K.supp // y = z₀} = 1 := Fintype.card_unique
    have h2 : Fintype.card K.supp = K.supp.ncard :=
      Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq K.supp)
    have h3 : (delCompVerts K).card = K.supp.ncard :=
      (delCompVerts_props (A := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))).2.1
    omega
  exact ⟨M, hM_sub, hM_cov, by omega⟩

private lemma dense_component_claim [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S X : Finset V} (hX_ne : X.Nonempty) (hX_core : X ⊆ core G)
    (hX_closed : ∀ u ∈ X, ∀ w, G.Adj u w → w ∈ X ∨ w ∈ S)
    (hcut : cutCard G X S < G.maxDegree) :
    G.maxDegree + 1 ≤ X.card := by
  have hm_pos : 1 ≤ X.card := Finset.card_pos.mpr hX_ne
  have hdeg_split : ∀ u ∈ X, G.maxDegree ≤ (X.erase u).card + (G.neighborFinset u ∩ S).card := by
    intro u huX
    have hsub : G.neighborFinset u ⊆ X.erase u ∪ (G.neighborFinset u ∩ S) := fun w hw ↦ by
      have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      exact (hX_closed u huX w hadj).elim
        (fun hwX ↦ Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hwX⟩))
        (fun hwS ↦ Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwS⟩))
    calc G.maxDegree = G.degree u := (mem_core.mp (hX_core huX)).symm
      _ = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
      _ ≤ (X.erase u ∪ (G.neighborFinset u ∩ S)).card := Finset.card_le_card hsub
      _ ≤ (X.erase u).card + (G.neighborFinset u ∩ S).card := Finset.card_union_le _ _
  by_cases hm_lt : X.card < G.maxDegree
  · exfalso
    have hper_u : ∀ u ∈ X, G.maxDegree + 1 - X.card ≤ (G.neighborFinset u ∩ S).card :=
      fun u huX ↦ by
        have h1 := hdeg_split u huX; have her := Finset.card_erase_of_mem huX; omega
    have hsum_ge : X.card * (G.maxDegree + 1 - X.card) ≤ cutCard G X S := by
      rw [cutCard]
      calc X.card * (G.maxDegree + 1 - X.card) = ∑ _u ∈ X, (G.maxDegree + 1 - X.card) := by simp
        _ ≤ ∑ u ∈ X, (G.neighborFinset u ∩ S).card := Finset.sum_le_sum hper_u
    set a := X.card - 1; set b := G.maxDegree - X.card
    have hprod : (a + 1) * (b + 1) ≤ cutCard G X S := by
      have ha : a + 1 = X.card := by omega
      have hb : b + 1 = G.maxDegree + 1 - X.card := by omega
      rwa [ha, hb]
    have hΔ_ab : G.maxDegree = a + b + 1 := by omega
    nlinarith
  · push Not at hm_lt
    by_cases hall_pos : ∀ u ∈ X, 1 ≤ (G.neighborFinset u ∩ S).card
    · exfalso
      have hsum_ge : X.card ≤ cutCard G X S := by
        rw [cutCard]
        calc X.card = ∑ _u ∈ X, 1 := by simp
          _ ≤ ∑ u ∈ X, (G.neighborFinset u ∩ S).card := Finset.sum_le_sum hall_pos
      omega
    · push Not at hall_pos
      obtain ⟨v, hvX, hv0⟩ := hall_pos
      have h1 := hdeg_split v hvX; have her := Finset.card_erase_of_mem hvX
      omega

/-- **Dense connected half-order bound** (integer form): if `G` is a connected finite simple graph
with `((Fintype.card V : ℝ) - 2) / 3 ≤ (G.maxDegree : ℝ)`, then
`2 * edgeStability G ≤ Fintype.card V + 1`. -/
theorem two_mul_edgeStability_le_card_add_one_of_connected_maxDegree_ge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ((Fintype.card V : ℝ) - 2) / 3 ≤ (G.maxDegree : ℝ)) :
    2 * edgeStability G ≤ Fintype.card V + 1 := by
  classical
  have hn_bound : Fintype.card V ≤ 3 * G.maxDegree + 2 := by
    have hr : (Fintype.card V : ℝ) ≤ 3 * (G.maxDegree : ℝ) + 2 := by linarith
    exact_mod_cast hr
  by_cases hG : G = ⊥
  · rw [edgeStability_eq_zero_of_eq_bot hG]; omega
  have hΔ_pos : 0 < G.maxDegree := maxDegree_pos_of_ne_bot_hob hG
  let A : Finset V := core G
  by_cases hsat : ∃ M : G.Subgraph, M.IsMatching ∧ (A : Set V) ⊆ M.verts
  · have h := two_mul_edgeStability_le_card_of_saturating_core hG hsat; omega
  have hnot_tutte : ¬ ∀ T : Set V, G.relOddComponents (A : Set V) T ≤ T.ncard := fun hle ↦
    hsat (exists_isMatching_saturating_of_relOddComponents_le hle)
  push Not at hnot_tutte
  obtain ⟨S₀, hS₀⟩ := hnot_tutte
  let 𝒱 : Finset (Finset V) := Finset.univ.filter fun T : Finset V ↦
    (T : Set V).ncard < G.relOddComponents (A : Set V) (T : Set V)
  have h𝒱_ne : 𝒱.Nonempty :=
    ⟨S₀.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS₀⟩⟩
  obtain ⟨S, hS_mem, hS_max_𝒱⟩ := Finset.exists_max_image 𝒱 Finset.card h𝒱_ne
  have hS_viol : (S : Set V).ncard < G.relOddComponents (A : Set V) (S : Set V) :=
    (Finset.mem_filter.mp hS_mem).2
  have hS_max : ∀ T : Finset V,
      (T : Set V).ncard < G.relOddComponents (A : Set V) (T : Set V) → T.card ≤ S.card :=
    fun T hT ↦ hS_max_𝒱 T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  let G_S := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let ℱ : Finset G_S.ConnectedComponent :=
    (G_S.oddComponents ∩ {K | ∀ z ∈ K.supp, z.1 ∈ (A : Set V)}).toFinset
  have hℱ_ge : S.card + 1 ≤ ℱ.card := by
    have hlt' := hS_viol
    rw [Set.ncard_coe_finset] at hlt'
    rwa [← Set.ncard_eq_toFinset_card', ← relOddComponents_def]
  obtain ⟨𝒞, h𝒞_sub, h𝒞_card⟩ := Finset.exists_subset_card_eq hℱ_ge
  have hcomp : ∀ K ∈ 𝒞,
      (delCompVerts K).Nonempty ∧
      delCompVerts K ⊆ A ∧
      Disjoint (delCompVerts K) S ∧
      K.toSimpleGraph.IsFactorCritical ∧
      (∀ u ∈ delCompVerts K, ∀ w, G.Adj u w → w ∈ delCompVerts K ∨ w ∈ S) := by
    intro K hK𝒞
    obtain ⟨hK_odd, hK_A⟩ := Set.mem_toFinset.mp (h𝒞_sub hK𝒞)
    obtain ⟨hne, _, hsubA, hdisjS, hcl⟩ := delCompVerts_props (A := A) hK_A
    exact ⟨hne, hsubA, hdisjS,
      SimpleGraph.isFactorCritical_connectedComponent_of_max_relOddComponents
        hS_viol hS_max hK_odd hK_A, hcl⟩
  let 𝒞_big : Finset G_S.ConnectedComponent :=
    𝒞.filter fun K ↦ G.maxDegree < (delCompVerts K).card
  have hsmall_cut : ∀ K ∈ 𝒞, K ∉ 𝒞_big → G.maxDegree ≤ cutCard G (delCompVerts K) S := by
    intro K hK𝒞 hKnot
    have hle : (delCompVerts K).card ≤ G.maxDegree := by
      simpa [𝒞_big, hK𝒞] using hKnot
    by_contra hlt; push Not at hlt
    obtain ⟨hne, hcore, _, _, hclosed⟩ := hcomp K hK𝒞
    have hbig := dense_component_claim hne hcore hclosed hlt; omega
  have hbig_ge1 : 1 ≤ 𝒞_big.card := by
    by_contra h0
    have hem : 𝒞_big = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall : ∀ K ∈ 𝒞, G.maxDegree ≤ cutCard G (delCompVerts K) S := fun K hK ↦
      hsmall_cut K hK (by simp [hem])
    have hsum_eq : cutCard G (𝒞.biUnion delCompVerts) S =
        ∑ K ∈ 𝒞, cutCard G (delCompVerts K) S :=
      Finset.sum_biUnion fun _ _ _ _ hne ↦ delCompVerts_disj hne
    have hlow : (S.card + 1) * G.maxDegree ≤ cutCard G (𝒞.biUnion delCompVerts) S := by
      rw [hsum_eq, ← h𝒞_card]
      calc 𝒞.card * G.maxDegree = ∑ _K ∈ 𝒞, G.maxDegree := by simp
        _ ≤ ∑ K ∈ 𝒞, cutCard G (delCompVerts K) S := Finset.sum_le_sum hall
    have hcontra := hlow.trans (cutCard_le_card_mul_maxDegree G (𝒞.biUnion delCompVerts) S)
    rw [add_mul, one_mul] at hcontra; omega
  have hbig_le2 : 𝒞_big.card ≤ 2 := by
    by_contra hgt2
    have hsum_big : 𝒞_big.card * (G.maxDegree + 1) ≤ Fintype.card V := by
      calc 𝒞_big.card * (G.maxDegree + 1) = ∑ _K ∈ 𝒞_big, (G.maxDegree + 1) := by simp
        _ ≤ ∑ K ∈ 𝒞_big, (delCompVerts K).card :=
            Finset.sum_le_sum fun K hK ↦ Nat.succ_le_of_lt (Finset.mem_filter.mp hK).2
        _ = (𝒞_big.biUnion delCompVerts).card :=
            (Finset.card_biUnion fun _ _ _ _ hne ↦ delCompVerts_disj hne).symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    nlinarith
  rcases (by omega : 𝒞_big.card = 1 ∨ 𝒞_big.card = 2) with hcard1 | hcard2
  · obtain ⟨K₁, hK₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have hK₁_𝒞 : K₁ ∈ 𝒞 := (Finset.mem_filter.mp (hK₁_eq ▸ Finset.mem_singleton_self K₁)).1
    by_cases hS_empty : S = ∅
    · have hGS_conn : G_S.Connected := by
        let iso : G_S ≃g G :=
          { toFun := fun x ↦ x.1
            invFun := fun v ↦ ⟨v, trivial, by simp [hS_empty]⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {a b} ↦
              ⟨fun h ↦ Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
                  ⟨trivial, a.2.2, trivial, b.2.2, Subgraph.top_adj.mpr h⟩),
               fun h ↦ Subgraph.coe_adj_sub _ _ _ h⟩ }
        exact iso.connected_iff.mpr hconn
      have hK₁_univ : delCompVerts K₁ = Finset.univ := by
        ext v; simp only [mem_delCompVerts, Finset.mem_univ, iff_true]
        let v' : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
          ⟨v, trivial, by simp [hS_empty]⟩
        obtain ⟨z₀, hz₀⟩ := K₁.nonempty_supp
        exact ⟨v', (K₁.mem_supp_iff v').mpr
          ((ConnectedComponent.sound (hGS_conn v' z₀)).trans ((K₁.mem_supp_iff z₀).mp hz₀)), rfl⟩
      obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hG
      obtain ⟨zu, hzu, hzu_eq⟩ := mem_delCompVerts.mp (hK₁_univ ▸ Finset.mem_univ u)
      obtain ⟨M₁, hM₁_sub, hM₁_cov, hM₁_card⟩ :=
        exists_edges_covering_component_erase_of_isFactorCritical (hcomp K₁ hK₁_𝒞).2.2.2.1
          ⟨zu, hzu⟩
      let E : Finset (Sym2 V) := insert s(u, v) M₁
      have hE_sub : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
        rw [Finset.coe_insert]; exact Set.insert_subset huv hM₁_sub
      have hE_mit : IsMitigatingSet G (E : Set (Sym2 V)) := by
        rw [isMitigatingSet_iff_exists_incidence hG hE_sub]
        intro w _
        by_cases hwu : w = u
        · subst hwu
          exact ⟨s(w, v), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
        · obtain ⟨e, heM₁, hwe⟩ := hM₁_cov w (hK₁_univ ▸ Finset.mem_univ w) (hzu_eq ▸ hwu)
          exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem heM₁), hwe⟩
      have hE_card : E.card ≤ M₁.card + 1 := Finset.card_insert_le _ _
      have hle := edgeStability_le_card_of_isMitigatingSet hE_mit
      rw [hK₁_univ, Finset.card_univ] at hM₁_card; omega
    · exfalso
      obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
      let L' : Finset V := (𝒞.erase K₁).biUnion delCompVerts
      have hdisj_L' : Disjoint L' (delCompVerts K₁) := by
        rw [Finset.disjoint_biUnion_left]
        intro K hK; exact delCompVerts_disj (Finset.mem_erase.mp hK).1
      have hcut_L' : S.card * G.maxDegree ≤ cutCard G L' S := by
        have hcard_er : (𝒞.erase K₁).card = S.card := by
          have := Finset.card_erase_of_mem hK₁_𝒞; omega
        have hall : ∀ K ∈ 𝒞.erase K₁, G.maxDegree ≤ cutCard G (delCompVerts K) S := fun K hK ↦
          hsmall_cut K (Finset.mem_erase.mp hK).2 (by simp [hK₁_eq, (Finset.mem_erase.mp hK).1])
        have hsum_eq : cutCard G L' S = ∑ K ∈ 𝒞.erase K₁, cutCard G (delCompVerts K) S :=
          Finset.sum_biUnion fun _ _ _ _ hne ↦ delCompVerts_disj hne
        rw [hsum_eq, ← hcard_er]
        calc (𝒞.erase K₁).card * G.maxDegree = ∑ _K ∈ 𝒞.erase K₁, G.maxDegree := by simp
          _ ≤ ∑ K ∈ 𝒞.erase K₁, cutCard G (delCompVerts K) S := Finset.sum_le_sum hall
      have hcut_union : cutCard G L' S + cutCard G (delCompVerts K₁) S ≤ S.card * G.maxDegree := by
        have hu : cutCard G L' S + cutCard G (delCompVerts K₁) S =
            cutCard G (L' ∪ delCompVerts K₁) S := (Finset.sum_union hdisj_L').symm
        rw [hu]; exact cutCard_le_card_mul_maxDegree G (L' ∪ delCompVerts K₁) S
      have hdir_pos : 0 < directedCutCard G (delCompVerts K₁) :=
        directedCutCard_pos_of_connected hconn (hcomp K₁ hK₁_𝒞).1
          ⟨s₀, Finset.mem_compl.mpr (Finset.disjoint_right.mp (hcomp K₁ hK₁_𝒞).2.2.1 hs₀)⟩
      rw [directedCutCard_eq_sum_sdiff] at hdir_pos
      have hle0 : ∑ x ∈ delCompVerts K₁, (G.neighborFinset x \ delCompVerts K₁).card ≤
          cutCard G (delCompVerts K₁) S := Finset.sum_le_sum fun x hx ↦ Finset.card_le_card
        fun w hw ↦ by
          obtain ⟨hw_adj, hw_not⟩ := Finset.mem_sdiff.mp hw
          exact ((hcomp K₁ hK₁_𝒞).2.2.2.2 x hx w
            ((G.mem_neighborFinset x w).mp hw_adj)).elim
            (fun h1 ↦ (hw_not h1).elim) (fun h2 ↦ Finset.mem_inter.mpr ⟨hw_adj, h2⟩)
      omega
  · obtain ⟨K₁, K₂, hK12_ne, hK12_eq⟩ := Finset.card_eq_two.mp hcard2
    have hK₁_big : K₁ ∈ 𝒞_big := hK12_eq ▸ Finset.mem_insert_self K₁ {K₂}
    have hK₂_big : K₂ ∈ 𝒞_big :=
      hK12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self K₂)
    have hK₁_𝒞 : K₁ ∈ 𝒞 := (Finset.mem_filter.mp hK₁_big).1
    have hK₂_𝒞 : K₂ ∈ 𝒞 := (Finset.mem_filter.mp hK₂_big).1
    have hK₁_card : G.maxDegree + 1 ≤ (delCompVerts K₁).card :=
      Nat.succ_le_of_lt (Finset.mem_filter.mp hK₁_big).2
    have hK₂_card : G.maxDegree + 1 ≤ (delCompVerts K₂).card :=
      Nat.succ_le_of_lt (Finset.mem_filter.mp hK₂_big).2
    let U₁₂ : Finset V := delCompVerts K₁ ∪ delCompVerts K₂
    have hU₁₂_card : 2 * G.maxDegree + 2 ≤ U₁₂.card := by
      rw [Finset.card_union_of_disjoint (delCompVerts_disj hK12_ne)]; omega
    let R : Finset V := Finset.univ \ U₁₂
    have hR_card : R.card ≤ G.maxDegree := by
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U₁₂)
      change R.card + U₁₂.card = (Finset.univ : Finset V).card at hpart
      rw [Finset.card_univ] at hpart; omega
    have hcore_in : A ⊆ U₁₂ ∪ S := by
      intro u huA; by_contra huNot
      have huNotU : u ∉ U₁₂ := fun h ↦ huNot (Finset.mem_union_left S h)
      have huNotS : u ∉ S := fun h ↦ huNot (Finset.mem_union_right U₁₂ h)
      have hnbhd_R : insert u (G.neighborFinset u) ⊆ R := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hwN
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNotU⟩
        · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwU ↦ ?_⟩
          have hadj : G.Adj w u := ((G.mem_neighborFinset u w).mp hwN).symm
          rcases Finset.mem_union.mp hwU with hw1 | hw2
          · exact ((hcomp K₁ hK₁_𝒞).2.2.2.2 w hw1 u hadj).elim
              (fun h ↦ huNotU (Finset.mem_union_left _ h)) huNotS
          · exact ((hcomp K₂ hK₂_𝒞).2.2.2.2 w hw2 u hadj).elim
              (fun h ↦ huNotU (Finset.mem_union_right _ h)) huNotS
      have hins_card : (insert u (G.neighborFinset u)).card = G.maxDegree + 1 := by
        have hnot_self : u ∉ G.neighborFinset u :=
          (G.mem_neighborFinset u u).not.mpr (G.loopless.irrefl u)
        rw [Finset.card_insert_of_notMem hnot_self, G.card_neighborFinset_eq_degree,
          mem_core.mp huA]
      have hle := Finset.card_le_card hnbhd_R; omega
    have hS_card1 : S.card = 1 := by
      have hge1 : 1 ≤ S.card := by
        have hle : 𝒞_big.card ≤ 𝒞.card := Finset.card_filter_le _ _
        omega
      by_contra hne1
      have h3 : ({K₁, K₂} : Finset G_S.ConnectedComponent).card < 𝒞.card := by
        rw [Finset.card_pair hK12_ne]; omega
      obtain ⟨K₃, hK₃_𝒞, hK₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
      have hK31 : K₃ ≠ K₁ := fun h ↦ hK₃_not (Finset.mem_insert.mpr (Or.inl h))
      have hK32 : K₃ ≠ K₂ := fun h ↦ hK₃_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      obtain ⟨w, hw3⟩ := (hcomp K₃ hK₃_𝒞).1
      rcases Finset.mem_union.mp (hcore_in ((hcomp K₃ hK₃_𝒞).2.1 hw3)) with hwU | hwS
      · exact (Finset.mem_union.mp hwU).elim
          (Finset.disjoint_left.mp (delCompVerts_disj hK31) hw3)
          (Finset.disjoint_left.mp (delCompVerts_disj hK32) hw3)
      · exact Finset.disjoint_left.mp (hcomp K₃ hK₃_𝒞).2.2.1 hw3 hwS
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hS_card1
    have hex_edge : ∀ K ∈ 𝒞, ∃ u ∈ delCompVerts K, G.Adj s u := fun K hK𝒞 ↦ by
      have hs_not : s ∉ delCompVerts K :=
        Finset.disjoint_right.mp (hcomp K hK𝒞).2.2.1 (hs_eq ▸ Finset.mem_singleton_self s)
      have hpos := directedCutCard_pos_of_connected hconn (hcomp K hK𝒞).1
        ⟨s, Finset.mem_compl.mpr hs_not⟩
      rw [directedCutCard_def, Finset.card_pos] at hpos
      obtain ⟨⟨u, y⟩, huy⟩ := hpos
      obtain ⟨huy_prod, huy_adj⟩ := Finset.mem_filter.mp huy
      obtain ⟨huK, hyCompl⟩ := Finset.mem_product.mp huy_prod
      rcases (hcomp K hK𝒞).2.2.2.2 u huK y huy_adj with hyK | hyS
      · exact (Finset.mem_compl.mp hyCompl hyK).elim
      · rw [hs_eq, Finset.mem_singleton] at hyS
        exact ⟨u, huK, hyS ▸ huy_adj.symm⟩
    obtain ⟨u₁, hu₁, hsu₁⟩ := hex_edge K₁ hK₁_𝒞
    obtain ⟨u₂, hu₂, hsu₂⟩ := hex_edge K₂ hK₂_𝒞
    obtain ⟨z₁, hz₁, hz₁_eq⟩ := mem_delCompVerts.mp hu₁
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := mem_delCompVerts.mp hu₂
    obtain ⟨M₁, hM₁_sub, hM₁_cov, hM₁_card⟩ :=
      exists_edges_covering_component_erase_of_isFactorCritical (hcomp K₁ hK₁_𝒞).2.2.2.1 ⟨z₁, hz₁⟩
    obtain ⟨M₂, hM₂_sub, hM₂_cov, hM₂_card⟩ :=
      exists_edges_covering_component_erase_of_isFactorCritical (hcomp K₂ hK₂_𝒞).2.2.2.1 ⟨z₂, hz₂⟩
    let E : Finset (Sym2 V) := insert s(s, u₁) (insert s(s, u₂) (M₁ ∪ M₂))
    have hE_sub : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
      simp only [E, Finset.coe_insert, Finset.coe_union]
      exact Set.insert_subset hsu₁ (Set.insert_subset hsu₂ (Set.union_subset hM₁_sub hM₂_sub))
    have hE_mit : IsMitigatingSet G (E : Set (Sym2 V)) := by
      rw [isMitigatingSet_iff_exists_incidence hG hE_sub]
      intro w hwA
      rcases Finset.mem_union.mp (hcore_in hwA) with hwU | hwS
      · rcases Finset.mem_union.mp hwU with hw1 | hw2
        · by_cases hwu₁ : w = u₁
          · subst hwu₁
            exact ⟨s(s, w), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Sym2.mem_mk_right _ _⟩
          · obtain ⟨e, heM₁, hwe⟩ := hM₁_cov w hw1 (hz₁_eq ▸ hwu₁)
            exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ heM₁))), hwe⟩
        · by_cases hwu₂ : w = u₂
          · subst hwu₂
            exact ⟨s(s, w), Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _)), Sym2.mem_mk_right _ _⟩
          · obtain ⟨e, heM₂, hwe⟩ := hM₂_cov w hw2 (hz₂_eq ▸ hwu₂)
            exact ⟨e, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ heM₂))), hwe⟩
      · rw [hs_eq, Finset.mem_singleton] at hwS; subst hwS
        exact ⟨s(w, u₁), Finset.mem_coe.mpr (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
    have hE_card : E.card ≤ M₁.card + M₂.card + 2 := by
      have h1 := Finset.card_insert_le s(s, u₁) (insert s(s, u₂) (M₁ ∪ M₂))
      have h2 := Finset.card_insert_le s(s, u₂) (M₁ ∪ M₂)
      have h3 := Finset.card_union_le M₁ M₂
      dsimp [E]; omega
    have htot_verts : (delCompVerts K₁).card + (delCompVerts K₂).card + 1 ≤ Fintype.card V := by
      have hs_not_U : s ∉ U₁₂ := fun h ↦ (Finset.mem_union.mp h).elim
        (Finset.disjoint_right.mp (hcomp K₁ hK₁_𝒞).2.2.1 (hs_eq ▸ Finset.mem_singleton_self s))
        (Finset.disjoint_right.mp (hcomp K₂ hK₂_𝒞).2.2.1 (hs_eq ▸ Finset.mem_singleton_self s))
      calc (delCompVerts K₁).card + (delCompVerts K₂).card + 1
          = U₁₂.card + 1 := by rw [Finset.card_union_of_disjoint (delCompVerts_disj hK12_ne)]
        _ = (insert s U₁₂).card := (Finset.card_insert_of_notMem hs_not_U).symm
        _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    have hle := edgeStability_le_card_of_isMitigatingSet hE_mit
    omega

/-- **Dense connected half-order ceiling bound**: if `G` is a connected finite simple graph of
order `n = Fintype.card V` and maximum degree `G.maxDegree` satisfying
`((n : ℝ) - 2) / 3 ≤ (G.maxDegree : ℝ)`, then `edgeStability G ≤ ⌈(n : ℝ) / 2⌉₊`. -/
theorem edgeStability_le_ceil_half_card_of_connected_maxDegree_ge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : ((Fintype.card V : ℝ) - 2) / 3 ≤ (G.maxDegree : ℝ)) :
    edgeStability G ≤ ⌈(Fintype.card V : ℝ) / 2⌉₊ := by
  rw [nat_ceil_half_eq]
  have h := two_mul_edgeStability_le_card_add_one_of_connected_maxDegree_ge hconn hdeg
  omega

end DenseGraphs

/-! ### 6. Sharpness Family `G_t` for Theorem 5.5 (Remark 5.6, Fig. 2) -/

section DenseSharpnessFamily

/-- The tightness graph `denseSharpnessGraph t` on vertex set `Unit ⊕ (Fin 3 × Fin t)` of order
`3 * t + 1`: three vertex-disjoint copies of `K_t` minus one edge (between indices `0` and `1` in
each block), together with a central vertex `.inl ()` joined to the six endpoints `(i, 0)` and
`(i, 1)` of the three deleted edges. -/
def denseSharpnessGraph (t : ℕ) : SimpleGraph (Unit ⊕ (Fin 3 × Fin t)) where
  Adj x y := match x, y with
    | .inl (), .inl () => False
    | .inl (), .inr (_, j) => j.1 = 0 ∨ j.1 = 1
    | .inr (_, j), .inl () => j.1 = 0 ∨ j.1 = 1
    | .inr (i₁, j₁), .inr (i₂, j₂) =>
        i₁ = i₂ ∧ j₁ ≠ j₂ ∧ ¬ ((j₁.1 = 0 ∧ j₂.1 = 1) ∨ (j₁.1 = 1 ∧ j₂.1 = 0))
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl u => cases u; cases y <;> exact h
    | inr p =>
      cases y with
      | inl v => cases v; exact h
      | inr q =>
        exact ⟨h.1.symm, h.2.1.symm, fun hd ↦ h.2.2 (hd.elim
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun x h ↦ by cases x with | inl _ => exact h | inr _ => exact h.2.1 rfl⟩

/-- Untagged definitional unfolding of adjacency in `denseSharpnessGraph t`. -/
lemma denseSharpnessGraph_adj_def (t : ℕ) (x y : Unit ⊕ (Fin 3 × Fin t)) :
    (denseSharpnessGraph t).Adj x y ↔
      match x, y with
      | .inl (), .inl () => False
      | .inl (), .inr (_, j) => j.1 = 0 ∨ j.1 = 1
      | .inr (_, j), .inl () => j.1 = 0 ∨ j.1 = 1
      | .inr (i₁, j₁), .inr (i₂, j₂) =>
          i₁ = i₂ ∧ j₁ ≠ j₂ ∧ ¬ ((j₁.1 = 0 ∧ j₂.1 = 1) ∨ (j₁.1 = 1 ∧ j₂.1 = 0)) := by
  rfl

/-- Adjacency at `(.inl (), .inl ())` in `denseSharpnessGraph t` is false. -/
@[grind =]
theorem denseSharpnessGraph_adj_inl_inl (t : ℕ) :
    (denseSharpnessGraph t).Adj (.inl ()) (.inl ()) ↔ False :=
  Iff.rfl

/-- Adjacency between `.inl ()` and `.inr (i, j)` in `denseSharpnessGraph t`. -/
@[simp, grind =]
theorem denseSharpnessGraph_adj_inl_inr (t : ℕ) (i : Fin 3) (j : Fin t) :
    (denseSharpnessGraph t).Adj (.inl ()) (.inr (i, j)) ↔ j.1 = 0 ∨ j.1 = 1 :=
  Iff.rfl

/-- Adjacency between `.inr (i, j)` and `.inl ()` in `denseSharpnessGraph t`. -/
@[simp, grind =]
theorem denseSharpnessGraph_adj_inr_inl (t : ℕ) (i : Fin 3) (j : Fin t) :
    (denseSharpnessGraph t).Adj (.inr (i, j)) (.inl ()) ↔ j.1 = 0 ∨ j.1 = 1 :=
  Iff.rfl

/-- Adjacency between two block vertices in `denseSharpnessGraph t`. -/
@[simp, grind =]
theorem denseSharpnessGraph_adj_inr_inr (t : ℕ) (i₁ i₂ : Fin 3) (j₁ j₂ : Fin t) :
    (denseSharpnessGraph t).Adj (.inr (i₁, j₁)) (.inr (i₂, j₂)) ↔
      i₁ = i₂ ∧ j₁ ≠ j₂ ∧ ¬ ((j₁.1 = 0 ∧ j₂.1 = 1) ∨ (j₁.1 = 1 ∧ j₂.1 = 0)) :=
  Iff.rfl

/-- Decidability of adjacency in `denseSharpnessGraph t`. -/
instance instDecidableRelDenseSharpnessGraphAdj (t : ℕ) :
    DecidableRel (denseSharpnessGraph t).Adj := fun x y ↦
  match x, y with
  | .inl (), .inl () => decidable_of_iff False (denseSharpnessGraph_adj_inl_inl t).symm
  | .inl (), .inr (i, j) =>
      decidable_of_iff (j.1 = 0 ∨ j.1 = 1) (denseSharpnessGraph_adj_inl_inr t i j).symm
  | .inr (i, j), .inl () =>
      decidable_of_iff (j.1 = 0 ∨ j.1 = 1) (denseSharpnessGraph_adj_inr_inl t i j).symm
  | .inr (i₁, j₁), .inr (i₂, j₂) =>
      decidable_of_iff _ (denseSharpnessGraph_adj_inr_inr t i₁ i₂ j₁ j₂).symm

/-- For every `t ≥ 7`, `denseSharpnessGraph t` is connected. -/
theorem connected_denseSharpnessGraph {t : ℕ} (ht : 7 ≤ t) :
    (denseSharpnessGraph t).Connected := by
  have hreach : ∀ x : Unit ⊕ (Fin 3 × Fin t), (denseSharpnessGraph t).Reachable (.inl ()) x := by
    rintro (⟨⟩ | ⟨i, j⟩)
    · exact Reachable.refl _
    · let j₀ : Fin t := ⟨0, by omega⟩
      have hadj₀ : (denseSharpnessGraph t).Adj (.inl ()) (.inr (i, j₀)) := Or.inl rfl
      by_cases hj01 : j.1 = 0 ∨ j.1 = 1
      · exact Adj.reachable hj01
      · have hadj_ij : (denseSharpnessGraph t).Adj (.inr (i, j₀)) (.inr (i, j)) :=
          ⟨rfl, fun h ↦ hj01 (Or.inl (congrArg Fin.val h).symm), by simp only [j₀]; omega⟩
        exact hadj₀.reachable.trans hadj_ij.reachable
  exact Connected.mk (nonempty := ⟨.inl ()⟩) fun x y ↦
    (hreach x).symm.trans (hreach y)

private lemma degree_denseSharpnessGraph_inl {t : ℕ} (ht : 7 ≤ t) :
    (denseSharpnessGraph t).degree (.inl ()) = 6 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let g : Fin 3 × Fin 2 → Unit ⊕ (Fin 3 × Fin t) := fun p ↦ .inr (p.1, ⟨p.2.1, by omega⟩)
  have hg_inj : Function.Injective g := fun p q h ↦ by
    have h' := Prod.mk.inj (Sum.inr.inj h)
    have hval : (⟨p.2.1, by omega⟩ : Fin t) = ⟨q.2.1, by omega⟩ := h'.2
    exact Prod.ext h'.1 (Fin.ext (congrArg (fun z : Fin t ↦ z.1) hval))
  have hset : (denseSharpnessGraph t).neighborFinset (.inl ()) = Finset.univ.image g := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and, g]
    rcases x with ⟨⟨⟩⟩ | ⟨i, j⟩
    · simp
    · simp only [denseSharpnessGraph_adj_inl_inr]
      constructor
      · rintro (hj0 | hj1)
        · exact ⟨(i, 0), by congr 2; exact Fin.ext hj0.symm⟩
        · exact ⟨(i, 1), by congr 2; exact Fin.ext hj1.symm⟩
      · rintro ⟨⟨i', b⟩, heq⟩
        have h' := Prod.mk.inj (Sum.inr.inj heq)
        have hjb : j.1 = b.1 := (congrArg Fin.val h'.2).symm
        fin_cases b <;> simp [hjb]
  rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
  decide

private lemma degree_denseSharpnessGraph_inr {t : ℕ} (ht : 7 ≤ t) (i : Fin 3) (j : Fin t) :
    (denseSharpnessGraph t).degree (.inr (i, j)) = t - 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let g : Fin t → Unit ⊕ (Fin 3 × Fin t) := fun k ↦ .inr (i, k)
  have hg_inj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
  by_cases hj01 : j.1 = 0 ∨ j.1 = 1
  · let j₀ : Fin t := ⟨0, by omega⟩
    let j₁ : Fin t := ⟨1, by omega⟩
    let rest : Finset (Fin t) := (Finset.univ.erase j₀).erase j₁
    have hset : (denseSharpnessGraph t).neighborFinset (.inr (i, j)) =
        insert (.inl ()) (rest.image g) := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_image, rest, Finset.mem_erase,
        Finset.mem_univ, and_true, g]
      rcases x with ⟨⟨⟩⟩ | ⟨i', k⟩
      · simpa using hj01
      · simp only [denseSharpnessGraph_adj_inr_inr, reduceCtorEq, false_or]
        constructor
        · rintro ⟨hii', hjk, hnot⟩
          subst hii'
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · intro hk1; have hk_val : k.1 = 1 := congrArg Fin.val hk1
            have hj_ne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
            omega
          · intro hk0; have hk_val : k.1 = 0 := congrArg Fin.val hk0
            have hj_ne : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
            omega
        · rintro ⟨k', ⟨hk1, hk0⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
          have hk1' : k'.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
          have hk0' : k'.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          exact ⟨rfl, fun h ↦ by have := congrArg Fin.val h; omega, by omega⟩
    have hnot_inl : (.inl () : Unit ⊕ (Fin 3 × Fin t)) ∉ rest.image g := by simp [g]
    have hne10 : j₁ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hrest_card : rest.card = t - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne10, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hset, Finset.card_insert_of_notMem hnot_inl, Finset.card_image_of_injective _ hg_inj,
      hrest_card]
    omega
  · have hset : (denseSharpnessGraph t).neighborFinset (.inr (i, j)) =
        (Finset.univ.erase j).image g := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        g]
      rcases x with ⟨⟨⟩⟩ | ⟨i', k⟩
      · simpa using hj01
      · simp only [denseSharpnessGraph_adj_inr_inr]
        constructor
        · rintro ⟨hii', hjk, _⟩; subst hii'; exact ⟨k, hjk.symm, rfl⟩
        · rintro ⟨k', hkj, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj heq)
          exact ⟨rfl, Ne.symm hkj, by omega⟩
    rw [hset, Finset.card_image_of_injective _ hg_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]

/-- For every `t ≥ 7`, the maximum degree of `denseSharpnessGraph t` is `t - 1`. -/
theorem maxDegree_denseSharpnessGraph {t : ℕ} (ht : 7 ≤ t) :
    (denseSharpnessGraph t).maxDegree = t - 1 := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (⟨⟩ | ⟨i, j⟩)
    · rw [degree_denseSharpnessGraph_inl ht]; omega
    · rw [degree_denseSharpnessGraph_inr ht i j]
  · rw [← degree_denseSharpnessGraph_inr ht 0 ⟨0, by omega⟩]
    exact (denseSharpnessGraph t).degree_le_maxDegree _

private lemma card_block_le_two_mul_filter_mitigating {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G ≠ ⊥) {S : Finset (Sym2 W)}
    (hS : IsMitigatingSet G (S : Set (Sym2 W))) {B : Finset W} (hB_core : B ⊆ core G) :
    B.card ≤ 2 * (S.filter fun e ↦ ∃ v ∈ B, v ∈ e).card := by
  let S_B := S.filter fun e ↦ ∃ v ∈ B, v ∈ e
  have hcov : B ⊆ S_B.biUnion Sym2.toFinset := fun v hvB ↦ by
    obtain ⟨e, heS, hve⟩ := (isMitigatingSet_iff_exists_incidence hG
      hS.subset_edgeSet).mp hS v (hB_core hvB)
    exact Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heS, v, hvB, hve⟩, Sym2.mem_toFinset.mpr hve⟩
  calc B.card ≤ (S_B.biUnion Sym2.toFinset).card := Finset.card_le_card hcov
    _ ≤ ∑ e ∈ S_B, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S_B, 2 := Finset.sum_le_sum fun e _ ↦ by
        rw [Sym2.card_toFinset]; split_ifs <;> decide
    _ = 2 * S_B.card := by simp [mul_comm]

/-- For every odd `t ≥ 7`, `3 * ((t + 1) / 2) ≤ edgeStability (denseSharpnessGraph t)`. -/
theorem edgeStability_denseSharpnessGraph_ge {t : ℕ} (ht_odd : Odd t) (ht : 7 ≤ t) :
    3 * ((t + 1) / 2) ≤ edgeStability (denseSharpnessGraph t) := by
  classical
  let G_t := denseSharpnessGraph t
  have hmax : G_t.maxDegree = t - 1 := maxDegree_denseSharpnessGraph ht
  have hne_bot : G_t ≠ ⊥ := maxDegree_eq_zero_iff.not.mp (by omega)
  obtain ⟨S, hS_mit, hS_card⟩ := exists_isMitigatingSet_card_eq_edgeStability hne_bot
  let B (i : Fin 3) : Finset (Unit ⊕ (Fin 3 × Fin t)) :=
    Finset.univ.image fun j : Fin t ↦ .inr (i, j)
  let S_blk (i : Fin 3) : Finset (Sym2 (Unit ⊕ (Fin 3 × Fin t))) :=
    S.filter fun e ↦ ∃ v ∈ B i, v ∈ e
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S_blk := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨heS, v₁, hv₁, hv₁e⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, v₂, hv₂, hv₂e⟩ := Finset.mem_filter.mp he₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv₂
    have hv_ne : (.inr (i₁, j₁) : Unit ⊕ (Fin 3 × Fin t)) ≠ .inr (i₂, j₂) := fun h ↦
      hne (Prod.mk.inj (Sum.inr.inj h)).1
    have he_eq : e = s(.inr (i₁, j₁), .inr (i₂, j₂)) :=
      (Sym2.mem_and_mem_iff hv_ne).mp ⟨hv₁e, hv₂e⟩
    have hadj : G_t.Adj (.inr (i₁, j₁)) (.inr (i₂, j₂)) := by
      have heG := hS_mit.subset_edgeSet (Finset.mem_coe.mpr heS)
      rwa [he_eq] at heG
    exact hne hadj.1
  have hblk_ge : ∀ i : Fin 3, (t + 1) / 2 ≤ (S_blk i).card := fun i ↦ by
    have hB_card : (B i).card = t := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2,
        Finset.card_univ, Fintype.card_fin]
    have hB_core : B i ⊆ core G_t := fun v hv ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact mem_core.mpr ((degree_denseSharpnessGraph_inr ht i j).trans hmax.symm)
    have h2 := card_block_le_two_mul_filter_mitigating hne_bot hS_mit hB_core
    change (B i).card ≤ 2 * (S_blk i).card at h2
    rw [hB_card] at h2
    obtain ⟨k, rfl⟩ := ht_odd; omega
  rw [← hS_card]
  calc 3 * ((t + 1) / 2) = ∑ _i : Fin 3, ((t + 1) / 2) := by simp
    _ ≤ ∑ i : Fin 3, (S_blk i).card := Finset.sum_le_sum fun i _ ↦ hblk_ge i
    _ = (Finset.univ.biUnion S_blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ S)

/-- **Sharpness of the `(n - 2) / 3` maximum-degree threshold**: for every odd `t ≥ 7`, the graph
`denseSharpnessGraph t` of order `n = 3 * t + 1` is connected, satisfies
`Δ(G_t) = (n - 4) / 3 < (n - 2) / 3`, and has `es_Δ(G_t) ≥ n / 2 + 1`. -/
theorem denseSharpnessGraph_sharpness {t : ℕ} (ht_odd : Odd t) (ht : 7 ≤ t) :
    let n := Fintype.card (Unit ⊕ (Fin 3 × Fin t))
    (denseSharpnessGraph t).Connected ∧
    n = 3 * t + 1 ∧
    ((denseSharpnessGraph t).maxDegree : ℝ) = ((n : ℝ) - 4) / 3 ∧
    (n : ℝ) / 2 + 1 ≤ (edgeStability (denseSharpnessGraph t) : ℝ) := by
  intro n
  have hn : n = 3 * t + 1 := by
    dsimp [n]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]; omega
  have hmax : (denseSharpnessGraph t).maxDegree = t - 1 := maxDegree_denseSharpnessGraph ht
  have hes := edgeStability_denseSharpnessGraph_ge ht_odd ht
  refine ⟨connected_denseSharpnessGraph ht, hn, ?_, ?_⟩
  · rw [hmax, hn]
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [ht1]; push_cast; linarith
  · rw [hn]
    obtain ⟨k, rfl⟩ := ht_odd
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv] at hes
    have hes_r : (3 * (k + 1) : ℝ) ≤ (edgeStability (denseSharpnessGraph (2 * k + 1)) : ℝ) := by
      exact_mod_cast hes
    push_cast; linarith

end DenseSharpnessFamily

/-! ### 7. Size Bound and Disconnected Counterexample (Corollary 5.7) -/

section SizeBound

variable {V : Type*}

/-- The disconnected 6-vertex graph `K₃ ⊔ K₃` on `Fin 2 × Fin 3`, consisting of two vertex-disjoint
triangles. -/
def disjointTwoTriangles : SimpleGraph (Fin 2 × Fin 3) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Untagged definitional unfolding of adjacency in `disjointTwoTriangles`. -/
lemma disjointTwoTriangles_adj_def (p q : Fin 2 × Fin 3) :
    disjointTwoTriangles.Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- Adjacency characterization in `disjointTwoTriangles`. -/
@[simp, grind =]
theorem disjointTwoTriangles_adj (p q : Fin 2 × Fin 3) :
    disjointTwoTriangles.Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 :=
  Iff.rfl

/-- Decidability of adjacency in `disjointTwoTriangles`. -/
instance instDecidableRelDisjointTwoTrianglesAdj :
    DecidableRel disjointTwoTriangles.Adj := fun p q ↦
  decidable_of_iff (p.1 = q.1 ∧ p.2 ≠ q.2) (disjointTwoTriangles_adj p q).symm

/-- **Disconnected counterexample to the unquantified size bound** (`K₃ ⊔ K₃` on `Fin 2 × Fin 3`):
`disjointTwoTriangles` is a finite simple graph with at least one edge of order `n = 6` and size
`|E| = 6 ≥ n(n - 2) / 6 = 4`, yet `edgeStability disjointTwoTriangles = 4 > 3 = ⌈n / 2⌉₊` because
it is disconnected. -/
theorem counterexample_size_bound_disconnected :
    let G := disjointTwoTriangles
    let n := Fintype.card (Fin 2 × Fin 3)
    G ≠ ⊥ ∧
    ¬ G.Connected ∧
    n = 6 ∧
    G.edgeFinset.card = 6 ∧
    ((n : ℝ) * ((n : ℝ) - 2)) / 6 ≤ (G.edgeFinset.card : ℝ) ∧
    edgeStability G = 4 ∧
    ⌈(n : ℝ) / 2⌉₊ < edgeStability G := by
  intro G n
  have hne : G ≠ ⊥ := ne_bot_iff_exists_adj.mpr ⟨(0, 0), (0, 1), by decide⟩
  have hn : n = 6 := by decide
  have hedges : G.edgeFinset.card = 6 := by decide
  have hnot_conn : ¬ G.Connected := by
    intro hconn
    obtain ⟨w⟩ := hconn (0, 0) (1, 0)
    have hwalk : ∀ {p q : Fin 2 × Fin 3}, G.Walk p q → p.1 = q.1 := by
      intro p q wk; induction wk with | nil => rfl | cons hab _ ih => exact hab.1.trans ih
    exact absurd (hwalk w) (by decide)
  have hreg : G.IsRegularOfDegree 2 := fun p ↦ by fin_cases p <;> decide
  have hcore_univ : core G = Finset.univ := core_eq_univ_of_isRegularOfDegree hreg
  have hes_eq : edgeStability G = 4 := by
    apply le_antisymm
    · let S₀ : Finset (Sym2 (Fin 2 × Fin 3)) :=
        {s((0, 0), (0, 1)), s((0, 0), (0, 2)), s((1, 0), (1, 1)), s((1, 0), (1, 2))}
      have hsub : (S₀ : Set (Sym2 (Fin 2 × Fin 3))) ⊆ G.edgeSet := by
        intro e he
        simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl | rfl <;> decide
      have hmit : IsMitigatingSet G (S₀ : Set (Sym2 (Fin 2 × Fin 3))) := by
        rw [isMitigatingSet_iff_exists_incidence hne hsub]
        intro v _; fin_cases v
        · exact ⟨s((0, 0), (0, 1)), by simp [S₀], by decide⟩
        · exact ⟨s((0, 0), (0, 1)), by simp [S₀], by decide⟩
        · exact ⟨s((0, 0), (0, 2)), by simp [S₀], by decide⟩
        · exact ⟨s((1, 0), (1, 1)), by simp [S₀], by decide⟩
        · exact ⟨s((1, 0), (1, 1)), by simp [S₀], by decide⟩
        · exact ⟨s((1, 0), (1, 2)), by simp [S₀], by decide⟩
      exact (edgeStability_le_card_of_isMitigatingSet hmit).trans (by decide)
    · classical
      obtain ⟨S, hS_mit, hS_card⟩ := exists_isMitigatingSet_card_eq_edgeStability hne
      let B (b : Fin 2) : Finset (Fin 2 × Fin 3) := Finset.univ.filter fun p ↦ p.1 = b
      let S_b (b : Fin 2) : Finset (Sym2 (Fin 2 × Fin 3)) := S.filter fun e ↦ ∃ p ∈ B b, p ∈ e
      have hdisj : Disjoint (S_b 0) (S_b 1) := by
        refine Finset.disjoint_left.mpr fun e he0 he1 ↦ ?_
        obtain ⟨heS, p₀, hp₀, hp₀e⟩ := Finset.mem_filter.mp he0
        obtain ⟨_, p₁, hp₁, hp₁e⟩ := Finset.mem_filter.mp he1
        have hp₀_1 : p₀.1 = 0 := (Finset.mem_filter.mp hp₀).2
        have hp₁_1 : p₁.1 = 1 := (Finset.mem_filter.mp hp₁).2
        have hp_ne : p₀ ≠ p₁ := fun h ↦ by have := congrArg Prod.fst h; omega
        have he_eq : e = s(p₀, p₁) := (Sym2.mem_and_mem_iff hp_ne).mp ⟨hp₀e, hp₁e⟩
        have hadj : G.Adj p₀ p₁ := by
          have heG := hS_mit.subset_edgeSet (Finset.mem_coe.mpr heS); rwa [he_eq] at heG
        have := hadj.1; omega
      have h2_le : ∀ b : Fin 2, 2 ≤ (S_b b).card := fun b ↦ by
        have h3 := card_block_le_two_mul_filter_mitigating hne hS_mit
          (B := B b) (fun p _ ↦ hcore_univ ▸ Finset.mem_univ p)
        change (B b).card ≤ 2 * (S_b b).card at h3
        have hB3 : (B b).card = 3 := by fin_cases b <;> decide
        omega
      have hunion_le : (S_b 0).card + (S_b 1).card ≤ S.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset
          (Finset.filter_subset _ S) (Finset.filter_subset _ S))
      have := h2_le 0; have := h2_le 1; omega
  have hceil : ⌈(n : ℝ) / 2⌉₊ = 3 := by rw [hn, nat_ceil_half_eq]
  refine ⟨hne, hnot_conn, hn, hedges, ?_, hes_eq, by omega⟩
  rw [hn, hedges]; norm_num

/-- **Connected size-bound half-order ceiling bound**: if `G` is a connected finite simple graph of
order `n = Fintype.card V` and size `G.edgeFinset.card` satisfying
`((n : ℝ) * ((n : ℝ) - 2)) / 6 ≤ (G.edgeFinset.card : ℝ)`, then
`edgeStability G ≤ ⌈(n : ℝ) / 2⌉₊`. -/
theorem edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hsize : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 2)) / 6 ≤
      (G.edgeFinset.card : ℝ)) :
    edgeStability G ≤ ⌈(Fintype.card V : ℝ) / 2⌉₊ := by
  have _ : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhand_nat : 2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc ∑ v : V, G.degree v
        ≤ ∑ _v : V, G.maxDegree := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
      _ = Fintype.card V * G.maxDegree := by simp
  have hhand_real : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by exact_mod_cast hhand_nat
  have hmul : (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 2) / 3) ≤
      (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by linarith
  exact edgeStability_le_ceil_half_card_of_connected_maxDegree_ge hconn
    (le_of_mul_le_mul_left hmul hn_pos)

/-- Concrete non-vacuity witnesses instantiating the Class 1 (`K₄`), dense connected (`K₃`), and
tightness (`denseSharpnessGraph 7`) regimes. -/
theorem halfOrderBounds_concrete_witnesses :
    ((edgeStability (⊤ : SimpleGraph (Fin 4)) : ℝ) ≤ (Fintype.card (Fin 4) : ℝ) / 2) ∧
    (edgeStability (⊤ : SimpleGraph (Fin 3)) ≤ ⌈(Fintype.card (Fin 3) : ℝ) / 2⌉₊) ∧
    (12 ≤ edgeStability (denseSharpnessGraph 7)) := by
  refine ⟨edgeStability_le_half_card_of_isClassOne isClassOne_top_fin_four, ?_, ?_⟩
  · refine edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge connected_top ?_
    have hc : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    rw [hc, Fintype.card_fin]; norm_num
  · exact edgeStability_denseSharpnessGraph_ge (t := 7) (by decide) (by decide)

end SizeBound

end Papers.arxiv_2403_05254
