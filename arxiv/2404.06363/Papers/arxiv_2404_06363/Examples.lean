/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06363.Density
public import Papers.arxiv_2404_06363.Entropy

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2404_06363.Barriers

/-!
# Canonical Graph Examples: Paw, Diamond, and House Multigraphs

This module formalizes the three canonical graph examples (`pawGraph`, `diamondGraph`, and
`houseGraph`) and the reweighted paw construction illustrating minimizer existence, non-existence,
uniqueness, `(strict) β`-homogeneity, `(strict) 1`-density, and entropy duality for the minimum
Laplacian determinant problem on `Graph (Fin n) (Fin m)` from `arXiv:2404.06363`
(`main.tex`). All results in this module are proved under standard
Lean axioms:

1. **The paw graph and its reweighting**:
   vanishing unweighted determinant infimum (`minDetInf = 0`), non-existence of an unweighted
   minimizer, failure of `1`-density and homogeneity witnessed by the triangle subgraph
   (`oneDensity = 3 / 2 > 4 / 3`), and strict `β`-homogeneity under `(1/3, 2/9, 2/9, 2/9)`
   reweighting with `minDetInf = 3` and a one-parameter family of minimizers (non-unique due to the
   cut vertex).
2. **The diamond graph**:
   biconnectivity, enumeration of all `8` spanning trees (`4` with the diagonal and `4` without),
   closed-form optimal weights `a = (2 / 3) ^ (1 / 5)` with `UST` probabilities `1 / 10` and
   `3 / 20`, constant marginal edge usage `3 / 5`, strict homogeneity and strict `1`-density,
   Shannon entropy `log(10 * (2 / 3) ^ (3 / 5))`, `minDetInf = 10 * (2 / 3) ^ (3 / 5)`, and
   uniqueness of the minimizer on `E(diamondGraph)`.
3. **The house graph**:
   biconnectivity, enumeration of all `11` spanning trees (`9` balanced and `2` unbalanced),
   homogeneity and `1`-density witnessed by the uniform PMF `houseMaxEntropyPMF` on the `9`
   balanced trees, failure of strict homogeneity (both by averaging edge usage over the bottom
   path and via the top triangle subgraph of equal `1`-density `3 / 2`), convergence of
   `exp(H(μ_{σ_a}))` to `9`, `minDetInf = 9`, non-existence of a minimizer, and an explicit
   minimizing sequence.

## Main declarations

- `pawGraph`, `pawWeights`, `pawTriangle`, `pawReweight`, `pawReweightedWeights`,
  `minDetInf_pawGraph_uniformEdgePMF`, `not_exists_isMinDetMinimizer_pawGraph_uniformEdgePMF`,
  `not_isDense_pawGraph`, `not_isHomogeneous_pawGraph`, `isStrictlyBetaHomogeneous_pawReweight`,
  `minDetInf_pawGraph_pawReweight`, `isMinDetMinimizer_pawReweightedWeights`:
  unweighted and reweighted paw graph analysis.
- `diamondGraph`, `diamondWeights`, `diamondOptWeights`, `isBiconnected_diamondGraph`,
  `wustPMF_diamondOptWeights_of_notMem_diag`, `wustPMF_diamondOptWeights_of_mem_diag`,
  `edgeUsage_wustPMF_diamondOptWeights`, `isStrictlyHomogeneous_diamondGraph`,
  `isStrictlyDense_diamondGraph`, `treeEntropy_wustPMF_diamondOptWeights`,
  `minDetInf_diamondGraph_uniformEdgePMF`, `isMinDetMinimizer_diamondOptWeights`,
  `eqOn_diamondOptWeights_of_isMinDetMinimizer`:
  diamond graph optimal weights, entropy duality, and unique minimizer.
- `houseGraph`, `houseWeights`, `houseBalancedTrees`, `houseMaxEntropyPMF`, `houseTriangle`,
  `isBiconnected_houseGraph`, `isHomogeneous_houseGraph`, `isDense_houseGraph`,
  `two_div_three_lt_avg_bottom_edgeUsage_of_isPosTreePMF`,
  `not_isStrictlyHomogeneous_houseGraph`, `not_isStrictlyDense_houseGraph`,
  `tendsto_exp_treeEntropy_wustPMF_houseWeights`, `minDetInf_houseGraph_uniformEdgePMF`,
  `not_exists_isMinDetMinimizer_houseGraph_uniformEdgePMF`, `isMinDetMinSeq_houseWeights`:
  house graph homogeneity, strict-homogeneity barrier, entropy limit, and minimizing sequence.

## Source correspondence

`main.tex` (`arXiv:2404.06363`):
- `\label{ssec:examples}`, reweighted paw, and `1`-density
  (314--336, 378--385, 485--490, 595--598): `pawGraph`, `pawWeights`, `pawTriangle`, `pawReweight`,
  `pawReweightedWeights`, `minDetInf_pawGraph_uniformEdgePMF`,
  `isMinDetMinimizer_pawReweightedWeights`.
- `\label{fig:diamond}`, and `1`-density (337--354, 387--437, 599):
  `diamondGraph`, `diamondWeights`, `diamondOptWeights`, `isMinDetMinimizer_diamondOptWeights`,
  `eqOn_diamondOptWeights_of_isMinDetMinimizer`.
- `\label{fig:house}`, and `1`-density
  (355--376, 439--462, 599--600): `houseGraph`, `houseWeights`, `houseMaxEntropyPMF`,
  `houseTriangle`, `minDetInf_houseGraph_uniformEdgePMF`, `isMinDetMinSeq_houseWeights`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

namespace Papers.arxiv_2404_06363

/-! ### Combinatorial Enumeration Helpers on `Graph (Fin n) (Fin m)` -/

section Helpers

private def reachStep {n m : ℕ} (endFun : Fin m → Sym2 (Fin n)) (S : Finset (Fin m))
    (R : Finset (Fin n)) : Finset (Fin n) :=
  R ∪ Finset.univ.filter fun y ↦ ∃ e ∈ S, ∃ x ∈ R, x ≠ y ∧ s(x, y) = endFun e

private lemma reachable_restrict_of_mem_iterate {n m : ℕ} {G : Graph (Fin (n + 1)) (Fin m)}
    {endFun : Fin m → Sym2 (Fin (n + 1))} (hV : V(G) = Set.univ)
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e) (S : Finset (Fin m)) :
    ∀ k (y : Fin (n + 1)),
      y ∈ (reachStep endFun S)^[k] {0} → (G.restrict (S : Set (Fin m))).Reachable 0 y
  | 0, y, hy => by
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hy
    subst hy; exact Reachable.refl (by simp [hV])
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply', reachStep, Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with hy | ⟨_, e, heS, x, hxR, hxy, hend⟩
    · exact reachable_restrict_of_mem_iterate hV hlk S k y hy
    · have hlink : (G.restrict (S : Set (Fin m))).IsLink e x y :=
        (restrict_isLink G (S : Set (Fin m)) e x y).mpr ⟨heS, (hlk e x y).mpr ⟨hxy, hend⟩⟩
      exact (reachable_restrict_of_mem_iterate hV hlk S k x hxR).trans hlink.reachable

private lemma mem_spanningTreeSets_of_reachStep {n m : ℕ} {G : Graph (Fin (n + 1)) (Fin m)}
    {endFun : Fin m → Sym2 (Fin (n + 1))} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e) {S : Finset (Fin m)}
    (h : S.card = n ∧ (reachStep endFun S)^[n] {0} = Finset.univ) :
    (S : Set (Fin m)) ∈ G.spanningTreeSets := by
  have hVcard : V(G).ncard = n + 1 := by
    rw [hV, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  refine ⟨by rw [hE]; exact subset_univ _, ?_, by rw [ncard_coe_finset, h.1, hVcard]⟩
  refine connected_iff_forall_reachable.mpr ⟨⟨0, by simp [hV]⟩, fun x y _ _ ↦ ?_⟩
  have hrx := reachable_restrict_of_mem_iterate hV hlk S n x (by rw [h.2]; exact Finset.mem_univ x)
  have hry := reachable_restrict_of_mem_iterate hV hlk S n y (by rw [h.2]; exact Finset.mem_univ y)
  exact hrx.symm.trans hry

private lemma not_connected_restrict_of_closed {n m : ℕ} {G : Graph (Fin (n + 1)) (Fin m)}
    {endFun : Fin m → Sym2 (Fin (n + 1))}
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e) {S : Finset (Fin m)}
    {R : Finset (Fin (n + 1))} (h0 : (0 : Fin (n + 1)) ∈ R) {v : Fin (n + 1)} (hv : v ∉ R)
    (hcl : reachStep endFun S R = R) (hV : V(G) = Set.univ) :
    ¬ (G.restrict (S : Set (Fin m))).Connected := by
  intro hconn
  have h0V : (0 : Fin (n + 1)) ∈ V(G.restrict (S : Set (Fin m))) := by
    rw [vertexSet_restrict, hV]; exact mem_univ 0
  have hvV : v ∈ V(G.restrict (S : Set (Fin m))) := by
    rw [vertexSet_restrict, hV]; exact mem_univ v
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hconn.reachable h0V hvV)
  have hwalk : ∀ {a b : Fin (n + 1)}, (G.restrict (S : Set (Fin m))).Walk a b → a ∈ R → b ∈ R := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a u b e hau _ ih =>
      intro ha
      obtain ⟨heS, hauG⟩ := (restrict_isLink G (S : Set (Fin m)) e a u).mp hau
      obtain ⟨hne, hend⟩ := (hlk e a u).mp hauG
      exact ih (by rw [← hcl, reachStep, Finset.mem_union, Finset.mem_filter]
                   exact Or.inr ⟨Finset.mem_univ u, e, heS, a, ha, hne, hend⟩)
  exact hv (hwalk p h0)

private lemma spanningTreeSets_eq_image_of_decide {n m : ℕ} {G : Graph (Fin (n + 1)) (Fin m)}
    {endFun : Fin m → Sym2 (Fin (n + 1))} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e)
    (T : Finset (Finset (Fin m)))
    (hT : ∀ S ∈ T, S.card = n ∧ (reachStep endFun S)^[n] {0} = Finset.univ)
    (hnot : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard n \ T,
      ∃ v : Fin (n + 1), v ∉ (reachStep endFun S)^[n] {0} ∧
        reachStep endFun S ((reachStep endFun S)^[n] {0}) = (reachStep endFun S)^[n] {0}) :
    G.spanningTreeSets = (↑) '' (T : Set (Finset (Fin m))) := by
  have hVcard : V(G).ncard = n + 1 := by
    rw [hV, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h0_iter : ∀ S : Finset (Fin m), ∀ k, (0 : Fin (n + 1)) ∈ (reachStep endFun S)^[k] {0} := by
    intro S k; induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', reachStep, Finset.mem_union]; exact Or.inl ih
  refine Subset.antisymm (fun γ hγ ↦ ?_) ?_
  · obtain ⟨_, hconn, hcard⟩ := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hγ
    have hγfin : γ.Finite := Set.toFinite γ
    let S : Finset (Fin m) := hγfin.toFinset
    have hγS : (S : Set (Fin m)) = γ := hγfin.coe_toFinset
    have hScard : S.card = n := by
      have hc : (S : Set (Fin m)).ncard = S.card := ncard_coe_finset S
      rw [hγS] at hc; omega
    by_cases hST : S ∈ T
    · exact ⟨S, hST, hγS⟩
    · obtain ⟨v, hv, hcl⟩ := hnot S
        (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hST⟩)
      rw [← hγS] at hconn
      exact (not_connected_restrict_of_closed hlk (h0_iter S n) hv hcl hV hconn).elim
  · rintro _ ⟨S, hST, rfl⟩
    exact mem_spanningTreeSets_of_reachStep hV hE hlk (hT S hST)

private def reachStepDel {n m : ℕ} (endFun : Fin m → Sym2 (Fin n)) (v : Fin n)
    (R : Finset (Fin n)) : Finset (Fin n) :=
  R ∪ (Finset.univ.erase v).filter fun y ↦ ∃ e : Fin m, ∃ x ∈ R, x ≠ y ∧ s(x, y) = endFun e

private lemma reachable_deleteVerts_of_mem_iterate {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {endFun : Fin m → Sym2 (Fin n)} (hV : V(G) = Set.univ)
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e)
    (v u₀ : Fin n) (hu₀ : u₀ ≠ v) :
    ∀ k (y : Fin n),
      y ∈ (reachStepDel endFun v)^[k] {u₀} → (G.deleteVerts {v}).Reachable u₀ y
  | 0, y, hy => by
    rw [Function.iterate_zero_apply, Finset.mem_singleton] at hy
    subst hy; exact Reachable.refl (by rw [vertexSet_deleteVerts, hV]; exact ⟨mem_univ y, hu₀⟩)
  | k + 1, y, hy => by
    rw [Function.iterate_succ_apply', reachStepDel, Finset.mem_union, Finset.mem_filter] at hy
    rcases hy with hy | ⟨hyv, e, x, hxR, hxy, hend⟩
    · exact reachable_deleteVerts_of_mem_iterate hV hlk v u₀ hu₀ k y hy
    · have hrx := reachable_deleteVerts_of_mem_iterate hV hlk v u₀ hu₀ k x hxR
      have hxv : x ≠ v := by
        have hxmem := hrx.right_mem; rw [vertexSet_deleteVerts, hV] at hxmem; exact hxmem.2
      exact hrx.trans ((G.deleteVerts_isLink {v}).mpr
        ⟨(hlk e x y).mpr ⟨hxy, hend⟩, hxv, (Finset.mem_erase.mp hyv).1⟩).reachable

private lemma isBiconnected_of_reachStepDel {n m : ℕ} {G : Graph (Fin (n + 2)) (Fin m)}
    {endFun : Fin m → Sym2 (Fin (n + 2))} (hconn : G.Connected) (hV : V(G) = Set.univ)
    (hlk : ∀ e x y, G.IsLink e x y ↔ x ≠ y ∧ s(x, y) = endFun e)
    (hdel : ∀ v : Fin (n + 2),
      (reachStepDel endFun v)^[n + 1] {if v = 0 then 1 else 0} = Finset.univ.erase v) :
    IsBiconnected G := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  rw [isBiconnected_def]
  refine ⟨hconn, ⟨0, by simp [hV], 1, by simp [hV], h01⟩, fun ⟨v, _⟩ hcut ↦ ?_⟩
  obtain ⟨u, w, huv, hwv, -, hnr⟩ := isCutVertex_def.mp hcut
  let u₀ : Fin (n + 2) := if v = 0 then 1 else 0
  have hu₀ : u₀ ≠ v := by
    dsimp only [u₀]
    split_ifs with hv0
    · subst hv0; exact h01.symm
    · exact Ne.symm hv0
  have hru := reachable_deleteVerts_of_mem_iterate hV hlk v u₀ hu₀ (n + 1) u
    (by rw [hdel v]; exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
  have hrw := reachable_deleteVerts_of_mem_iterate hV hlk v u₀ hu₀ (n + 1) w
    (by rw [hdel v]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)
  exact hnr (hru.symm.trans hrw)

private lemma finsum_spanningTrees_eq_sum {n m : ℕ} {G : Graph (Fin n) (Fin m)}
    {T : Finset (Finset (Fin m))} (hst : G.spanningTreeSets = (↑) '' (T : Set (Finset (Fin m))))
    (f : Set (Fin m) → ℝ) :
    (∑ᶠ γ ∈ G.spanningTreeSets, f γ) = ∑ S ∈ T, f (S : Set (Fin m)) := by
  rw [hst, finsum_mem_image Finset.coe_injective.injOn, finsum_mem_coe_finset]

private lemma treeWeight_coe_finset {n m : ℕ} (G : Graph (Fin n) (Fin m)) (σ : Fin m → ℝ)
    (S : Finset (Fin m)) : treeWeight G σ (S : Set (Fin m)) = ∏ e ∈ S, σ e := by
  rw [treeWeight_def, finprod_mem_coe_finset]

private lemma edgeUsageMatrix_coe_finset {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (S : Finset (Fin m)) (e : Fin m) :
    edgeUsageMatrix G (S : Set (Fin m)) e = if e ∈ S then 1 else 0 := by
  by_cases he : e ∈ S <;> simp [he]

private lemma sum_edgeUsageMatrix_mul_const {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (F : Finset (Finset (Fin m))) (e : Fin m) (c : ℝ) :
    (∑ S ∈ F, edgeUsageMatrix G (S : Set (Fin m)) e * c) =
      ((F.filter (e ∈ ·)).card : ℝ) * c := by
  simp_rw [edgeUsageMatrix_coe_finset, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

end Helpers

/-! ### 1. The Paw Graph and Its Reweighting -/

section PawGraph

/-- Edge-endpoint map of the 4-vertex, 4-edge paw graph (`0` is the pendant edge `{0, 1}`, and
`1, 2, 3` form the triangle on `{1, 2, 3}`). -/
def pawEdgeEnds : Fin 4 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(1, 3)
  | 3 => s(2, 3)

@[simp, grind =] theorem pawEdgeEnds_zero : pawEdgeEnds 0 = s(0, 1) := by rfl
@[simp, grind =] theorem pawEdgeEnds_one : pawEdgeEnds 1 = s(1, 2) := by rfl
@[simp, grind =] theorem pawEdgeEnds_two : pawEdgeEnds 2 = s(1, 3) := by rfl
@[simp, grind =] theorem pawEdgeEnds_three : pawEdgeEnds 3 = s(2, 3) := by rfl

/-- The paw graph on `Fin 4` with edge set `Fin 4` (`0` = pendant edge `{0, 1}`, `1, 2, 3` =
triangle on `{1, 2, 3}`). -/
def pawGraph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ s(x, y) = pawEdgeEnds e
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.2.trans h₂.2.symm)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    fin_cases e <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨1, 2, by decide, rfl⟩;
      exact ⟨1, 3, by decide, rfl⟩; exact ⟨2, 3, by decide, rfl⟩]
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp, grind =] theorem vertexSet_pawGraph : V(pawGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_pawGraph : E(pawGraph) = Set.univ := by rfl
@[simp, grind =] theorem pawGraph_isLink_iff (e x y : Fin 4) :
    pawGraph.IsLink e x y ↔ x ≠ y ∧ s(x, y) = pawEdgeEnds e := by rfl

/-- The paw graph is loopless. -/
theorem pawGraph_loopless : pawGraph.Loopless :=
  ⟨fun _ _ hx ↦ ((isLink_self_iff.mpr hx).1 rfl).elim⟩

instance instLooplessPawGraph : pawGraph.Loopless := pawGraph_loopless

/-- The paw graph has `4` vertices. -/
theorem ncard_vertexSet_pawGraph : V(pawGraph).ncard = 4 := by
  rw [vertexSet_pawGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The paw graph has `4` edges. -/
theorem ncard_edgeSet_pawGraph : E(pawGraph).ncard = 4 := by
  rw [edgeSet_pawGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private def pawTreeFinsets : Finset (Finset (Fin 4)) := {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}

private lemma spanningTreeSets_pawGraph_eq_image :
    pawGraph.spanningTreeSets = (↑) '' (pawTreeFinsets : Set (Finset (Fin 4))) :=
  spanningTreeSets_eq_image_of_decide vertexSet_pawGraph edgeSet_pawGraph pawGraph_isLink_iff
    pawTreeFinsets (by decide) (by decide)

/-- The paw graph is connected. -/
theorem pawGraph_connected : pawGraph.Connected := by
  have hmem : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∈ pawGraph.spanningTreeSets := by
    rw [spanningTreeSets_pawGraph_eq_image]; exact ⟨{0, 1, 2}, by decide, rfl⟩
  by_contra hnc
  rw [pawGraph.spanningTreeSets_eq_empty_of_not_connected hnc] at hmem
  exact hmem

/-- The paw graph is not biconnected (vertex `1` separates pendant vertex `0` from `{2, 3}`). -/
theorem not_isBiconnected_pawGraph : ¬ IsBiconnected pawGraph := by
  intro hbi
  refine hbi.not_isCutVertex 1 (isCutVertex_def.mpr
    ⟨0, 2, by decide, by decide, pawGraph_connected.reachable (mem_univ 0) (mem_univ 2), ?_⟩)
  intro hr; obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  have h0 : ∀ {a b : Fin 4}, (pawGraph.deleteVerts {1}).Walk a b → a = 0 → b = 0 := by
    intro a b w; induction w with
    | nil => exact id
    | @cons a u b e hau _ _ =>
      rintro rfl; obtain ⟨hlk, _, hu1⟩ := (pawGraph.deleteVerts_isLink {1}).mp hau
      exact (hu1 (by fin_cases e <;> fin_cases u <;> simp_all [pawEdgeEnds])).elim
  exact absurd (h0 p rfl) (by decide)

/-- The paw graph has exact spanning-tree family `{{0, 1, 2}, {0, 1, 3}, {0, 2, 3}}`. -/
theorem spanningTreeSets_pawGraph :
    pawGraph.spanningTreeSets = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by
  rw [spanningTreeSets_pawGraph_eq_image]; ext γ; simp [pawTreeFinsets]

/-- The paw graph has `3` spanning trees. -/
@[simp] theorem ncard_spanningTreeSets_pawGraph : pawGraph.spanningTreeSets.ncard = 3 := by
  rw [spanningTreeSets_pawGraph_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- Parameterized edge weights on `pawGraph`: `(a ^ 3)⁻¹` on pendant edge `0` and `a` on triangle
edges `1, 2, 3`. -/
noncomputable def pawWeights (a : ℝ) (e : Fin 4) : ℝ :=
  if e = 0 then (a ^ 3)⁻¹ else a

/-- Definitional expansion of `pawWeights`. -/
theorem pawWeights_def (a : ℝ) : pawWeights a = fun e ↦ if e = 0 then (a ^ 3)⁻¹ else a := by rfl

@[simp, grind =] theorem pawWeights_apply (a : ℝ) (e : Fin 4) :
    pawWeights a e = if e = 0 then (a ^ 3)⁻¹ else a := by rfl

/-- For every `a > 0`, `pawWeights a` is feasible for `uniformEdgePMF pawGraph`. -/
theorem pawWeights_mem_minDetFeasible {a : ℝ} (ha : 0 < a) :
    pawWeights a ∈ minDetFeasible pawGraph (uniformEdgePMF pawGraph) := by
  have hpos : IsPosEdgeWeights pawGraph (pawWeights a) := fun e _ ↦ by
    rw [pawWeights_apply]; split_ifs <;> positivity
  refine ⟨hpos, (isBetaNormalized_iff_finsum_mul_log_eq_zero hpos).mpr ?_⟩
  rw [edgeSet_pawGraph, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_four]
  simp only [uniformEdgePMF_apply, ncard_edgeSet_pawGraph, pawWeights_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, Fin.reduceEq, Real.log_inv, Real.log_pow]
  norm_num; ring

private lemma pawTreeWeightSum_eq (σ : Fin 4 → ℝ) :
    treeWeightSum pawGraph σ = σ 0 * σ 1 * σ 2 + σ 0 * σ 1 * σ 3 + σ 0 * σ 2 * σ 3 := by
  rw [treeWeightSum_def, finsum_spanningTrees_eq_sum spanningTreeSets_pawGraph_eq_image]
  simp only [pawTreeFinsets, treeWeight_coe_finset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]; ring

/-- For every `a > 0`, the weighted spanning-tree sum of `pawWeights a` on `pawGraph` is
`3 * a⁻¹`. -/
theorem treeWeightSum_pawWeights {a : ℝ} (ha : 0 < a) :
    treeWeightSum pawGraph (pawWeights a) = 3 * a⁻¹ := by
  rw [pawTreeWeightSum_eq]
  simp only [pawWeights_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  field_simp [ha.ne']; norm_num

/-- As `a → ∞`, `treeWeightSum pawGraph (pawWeights a)` converges to `0`. -/
theorem tendsto_treeWeightSum_pawWeights :
    Tendsto (fun a : ℝ ↦ treeWeightSum pawGraph (pawWeights a)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ ↦ 3 * a⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (3 : ℝ)
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (treeWeightSum_pawWeights ha).symm

/-- The unweighted minimum Laplacian determinant infimum on `pawGraph` is `0`. -/
theorem minDetInf_pawGraph_uniformEdgePMF :
    minDetInf pawGraph (uniformEdgePMF pawGraph) = 0 := by
  refine le_antisymm (ge_of_tendsto tendsto_treeWeightSum_pawWeights ?_)
    (minDetInf_nonneg pawGraph _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact minDetInf_le_of_mem_minDetFeasible (pawWeights_mem_minDetFeasible ha)

/-- No minimizing choice of positive edge weights exists for `pawGraph` under uniform edge
weights. -/
theorem not_exists_isMinDetMinimizer_pawGraph_uniformEdgePMF :
    ¬ ∃ σ, IsMinDetMinimizer pawGraph (uniformEdgePMF pawGraph) σ := by
  rintro ⟨σ, hmin⟩
  obtain ⟨hfeas, heq⟩ := isMinDetMinimizer_iff_eq_minDetInf.mp hmin
  linarith [treeWeightSum_pos pawGraph_connected hfeas.1, minDetInf_pawGraph_uniformEdgePMF]

/-- The triangle subgraph of `pawGraph` induced by removing pendant edge `0` (`{1, 2, 3}`). -/
def pawTriangle : Graph (Fin 4) (Fin 4) := edgeInduce pawGraph {1, 2, 3}

/-- Definitional expansion of `pawTriangle`. -/
theorem pawTriangle_def : pawTriangle = edgeInduce pawGraph {1, 2, 3} := by rfl

private lemma pawTriangle_sets :
    E(pawTriangle) = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      V(pawTriangle) = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  refine ⟨by rw [pawTriangle_def, edgeSet_edgeInduce_of_subset (by simp)]; ext e; simp, ?_⟩
  ext x; rw [pawTriangle_def, mem_vertexSet_edgeInduce_iff]
  refine ⟨fun ⟨e, he, y, hlk⟩ ↦ by fin_cases e <;> fin_cases x <;> fin_cases y <;> simp_all,
    fun hx ↦ ?_⟩
  have h := Finset.mem_coe.mp hx
  fin_cases x <;> [simp at h; exact ⟨1, by simp, 2, (pawGraph_isLink_iff 1 1 2).mpr (by decide)⟩;
    exact ⟨1, by simp, 1, (pawGraph_isLink_iff 1 2 1).mpr (by decide)⟩;
    exact ⟨2, by simp, 1, (pawGraph_isLink_iff 2 3 1).mpr (by decide)⟩]

/-- The triangle subgraph `pawTriangle` belongs to `edgeInducedSubgraphs pawGraph`. -/
theorem pawTriangle_mem_edgeInducedSubgraphs :
    pawTriangle ∈ edgeInducedSubgraphs pawGraph := by
  obtain ⟨hE, hV⟩ := pawTriangle_sets
  have hlk1 : pawTriangle.IsLink 1 1 2 :=
    (pawTriangle_def ▸ edgeInduce_isLink pawGraph _ 1 1 2).mpr
      ⟨(pawGraph_isLink_iff 1 1 2).mpr (by decide), by simp⟩
  have hlk2 : pawTriangle.IsLink 2 1 3 :=
    (pawTriangle_def ▸ edgeInduce_isLink pawGraph _ 2 1 3).mpr
      ⟨(pawGraph_isLink_iff 2 1 3).mpr (by decide), by simp⟩
  refine mem_edgeInducedSubgraphs_iff.mpr
    ⟨pawTriangle_def ▸ isEdgeInducedSubgraph_edgeInduce _ _, ?_, ⟨1, by rw [hE]; decide⟩⟩
  refine connected_iff_forall_reachable.mpr ⟨⟨1, by rw [hV]; decide⟩, fun x y hx hy ↦ ?_⟩
  rw [hV] at hx hy
  have hr1 : ∀ z : Fin 4, z ∈ ({1, 2, 3} : Finset (Fin 4)) → pawTriangle.Reachable 1 z :=
    fun z hz ↦ by
      fin_cases z <;> [simp at hz; exact Reachable.refl (by rw [hV]; decide);
        exact hlk1.reachable; exact hlk2.reachable]
  exact (hr1 x hx).symm.trans (hr1 y hy)

/-- The `1`-density of `pawGraph` is `4 / 3`. -/
theorem oneDensity_pawGraph : oneDensity pawGraph = 4 / 3 := by
  rw [oneDensity_def, ncard_edgeSet_pawGraph, ncard_vertexSet_pawGraph]; norm_num

/-- The `1`-density of `pawTriangle` is `3 / 2`. -/
theorem oneDensity_pawTriangle : oneDensity pawTriangle = 3 / 2 := by
  obtain ⟨hE, hV⟩ := pawTriangle_sets
  have hEc : E(pawTriangle).ncard = 3 := by rw [hE, ncard_coe_finset]; decide
  have hVc : V(pawTriangle).ncard = 3 := by rw [hV, ncard_coe_finset]; decide
  rw [oneDensity_def, hEc, hVc]; norm_num

/-- The triangle subgraph of `pawGraph` has strictly larger `1`-density (`3 / 2 > 4 / 3`) than
`pawGraph`. -/
theorem oneDensity_pawGraph_lt_pawTriangle : oneDensity pawGraph < oneDensity pawTriangle := by
  rw [oneDensity_pawGraph, oneDensity_pawTriangle]; norm_num

/-- The paw graph is not `1`-dense. -/
theorem not_isDense_pawGraph : ¬ IsDense pawGraph := fun hd ↦ by
  linarith [((isDense_iff_oneDensity_le (G := pawGraph)).mp hd).2 pawTriangle
    pawTriangle_mem_edgeInducedSubgraphs, oneDensity_pawGraph_lt_pawTriangle]

/-- The paw graph is not homogeneous. -/
theorem not_isHomogeneous_pawGraph : ¬ IsHomogeneous pawGraph :=
  mt (isDense_iff_isHomogeneous pawGraph_connected).mpr not_isDense_pawGraph

/-- Edge-PMF reweighting on `pawGraph`: `1 / 3` on pendant edge `0` and `2 / 9` on triangle edges
`1, 2, 3`. -/
noncomputable def pawReweight (e : Fin 4) : ℝ :=
  if e = 0 then 1 / 3 else 2 / 9

/-- Definitional expansion of `pawReweight`. -/
theorem pawReweight_def : pawReweight = fun e ↦ if e = 0 then (1 / 3 : ℝ) else 2 / 9 := by rfl

@[simp, grind =] theorem pawReweight_apply (e : Fin 4) :
    pawReweight e = if e = 0 then 1 / 3 else 2 / 9 := by rfl

/-- `pawReweight` is a strictly positive edge probability mass function on `pawGraph`. -/
theorem isPosEdgePMF_pawReweight : IsPosEdgePMF pawGraph pawReweight := by
  rw [isPosEdgePMF_iff]
  refine ⟨fun e _ ↦ by rw [pawReweight_apply]; split_ifs <;> norm_num, ?_⟩
  rw [edgeSet_pawGraph, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_four]
  simp only [pawReweight_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num

/-- One-parameter family of reweighted feasible edge weights on `pawGraph`: `(a ^ 2)⁻¹` on pendant
edge `0` and `a` on triangle edges `1, 2, 3`. -/
noncomputable def pawReweightedWeights (a : ℝ) (e : Fin 4) : ℝ :=
  if e = 0 then (a ^ 2)⁻¹ else a

/-- Definitional expansion of `pawReweightedWeights`. -/
theorem pawReweightedWeights_def (a : ℝ) :
    pawReweightedWeights a = fun e ↦ if e = 0 then (a ^ 2)⁻¹ else a := by rfl

@[simp, grind =] theorem pawReweightedWeights_apply (a : ℝ) (e : Fin 4) :
    pawReweightedWeights a e = if e = 0 then (a ^ 2)⁻¹ else a := by rfl

/-- For every `a > 0`, `pawReweightedWeights a` belongs to `minDetFeasible pawGraph pawReweight`. -/
theorem pawReweightedWeights_mem_minDetFeasible {a : ℝ} (ha : 0 < a) :
    pawReweightedWeights a ∈ minDetFeasible pawGraph pawReweight := by
  have hpos : IsPosEdgeWeights pawGraph (pawReweightedWeights a) := fun e _ ↦ by
    rw [pawReweightedWeights_apply]; split_ifs <;> positivity
  refine ⟨hpos, (isBetaNormalized_iff_finsum_mul_log_eq_zero hpos).mpr ?_⟩
  rw [edgeSet_pawGraph, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_four]
  simp only [pawReweight_apply, pawReweightedWeights_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Real.log_inv, Real.log_pow]
  norm_num; ring

/-- For every `a > 0`, `pawReweightedWeights a` has constant weighted spanning-tree sum `3`. -/
theorem treeWeightSum_pawReweightedWeights {a : ℝ} (ha : 0 < a) :
    treeWeightSum pawGraph (pawReweightedWeights a) = 3 := by
  rw [pawTreeWeightSum_eq]
  simp only [pawReweightedWeights_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  field_simp [ha.ne']; norm_num

/-- Every `pawReweightedWeights a` (`a > 0`) is a global minimizer of the reweighted minimum
determinant problem `(pawGraph, pawReweight)`. -/
theorem isMinDetMinimizer_pawReweightedWeights {a : ℝ} (ha : 0 < a) :
    IsMinDetMinimizer pawGraph pawReweight (pawReweightedWeights a) := by
  refine (isMinDetMinimizer_iff_edgeUsage_wustPMF pawGraph_connected
    isPosEdgePMF_pawReweight.isEdgePMF).mpr ⟨pawReweightedWeights_mem_minDetFeasible ha, ?_⟩
  intro e _
  rw [edgeUsage_wustPMF_eq_div, treeWeightSum_pawReweightedWeights ha, ncard_vertexSet_pawGraph,
    finsum_spanningTrees_eq_sum spanningTreeSets_pawGraph_eq_image]
  have htw : ∀ S ∈ pawTreeFinsets,
      treeWeight pawGraph (pawReweightedWeights a) (S : Set (Fin 4)) = 1 := by
    intro S hS
    simp only [pawTreeFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    all_goals
      rw [treeWeight_coe_finset]
      repeat rw [Finset.prod_insert (by decide)]
      simp only [Finset.prod_singleton, pawReweightedWeights_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]
      field_simp [ha.ne']
  have hsum : (∑ S ∈ pawTreeFinsets,
      edgeUsageMatrix pawGraph (S : Set (Fin 4)) e *
        treeWeight pawGraph (pawReweightedWeights a) (S : Set (Fin 4))) =
      ∑ S ∈ pawTreeFinsets, edgeUsageMatrix pawGraph (S : Set (Fin 4)) e * 1 :=
    Finset.sum_congr rfl fun S hS ↦ by rw [htw S hS]
  have hc : ∀ f : Fin 4, (pawTreeFinsets.filter (f ∈ ·)).card = if f = 0 then 3 else 2 := by
    decide
  rw [hsum, sum_edgeUsageMatrix_mul_const, hc e, pawReweight_apply]
  split_ifs <;> norm_num

/-- Under `pawReweight`, `pawGraph` is strictly `β`-homogeneous. -/
theorem isStrictlyBetaHomogeneous_pawReweight :
    IsStrictlyBetaHomogeneous pawGraph pawReweight :=
  (isMinDetMinimizer_pawReweightedWeights zero_lt_one).isStrictlyBetaHomogeneous
    pawGraph_connected isPosEdgePMF_pawReweight.isEdgePMF

/-- Under `pawReweight`, the minimum determinant infimum on `pawGraph` is `3`. -/
theorem minDetInf_pawGraph_pawReweight :
    minDetInf pawGraph pawReweight = 3 := by
  have hmin := isMinDetMinimizer_pawReweightedWeights (a := 1) zero_lt_one
  rw [← (isMinDetMinimizer_iff_eq_minDetInf.mp hmin).2,
    treeWeightSum_pawReweightedWeights zero_lt_one]

end PawGraph

/-! ### 2. The Diamond Graph -/

section DiamondGraph

/-- Edge-endpoint map of the 4-vertex, 5-edge diamond graph (`0, 1, 2, 3` form the outer 4-cycle
`0-1-2-3-0`, and `4` is the diagonal `{0, 2}`). -/
def diamondEdgeEnds : Fin 5 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 3)
  | 3 => s(3, 0)
  | 4 => s(0, 2)

@[simp, grind =] theorem diamondEdgeEnds_zero : diamondEdgeEnds 0 = s(0, 1) := by rfl
@[simp, grind =] theorem diamondEdgeEnds_one : diamondEdgeEnds 1 = s(1, 2) := by rfl
@[simp, grind =] theorem diamondEdgeEnds_two : diamondEdgeEnds 2 = s(2, 3) := by rfl
@[simp, grind =] theorem diamondEdgeEnds_three : diamondEdgeEnds 3 = s(3, 0) := by rfl
@[simp, grind =] theorem diamondEdgeEnds_four : diamondEdgeEnds 4 = s(0, 2) := by rfl

/-- The diamond graph on `Fin 4` with edge set `Fin 5` (`0, 1, 2, 3` = outer 4-cycle,
`4` = diagonal `{0, 2}`). -/
def diamondGraph : Graph (Fin 4) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ s(x, y) = diamondEdgeEnds e
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.2.trans h₂.2.symm)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    fin_cases e <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨1, 2, by decide, rfl⟩;
      exact ⟨2, 3, by decide, rfl⟩; exact ⟨3, 0, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩]
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp, grind =] theorem vertexSet_diamondGraph : V(diamondGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_diamondGraph : E(diamondGraph) = Set.univ := by rfl
@[simp, grind =] theorem diamondGraph_isLink_iff (e : Fin 5) (x y : Fin 4) :
    diamondGraph.IsLink e x y ↔ x ≠ y ∧ s(x, y) = diamondEdgeEnds e := by rfl

/-- The diamond graph is loopless. -/
theorem diamondGraph_loopless : diamondGraph.Loopless :=
  ⟨fun _ _ hx ↦ ((isLink_self_iff.mpr hx).1 rfl).elim⟩

instance instLooplessDiamondGraph : diamondGraph.Loopless := diamondGraph_loopless

/-- The diamond graph has `4` vertices. -/
theorem ncard_vertexSet_diamondGraph : V(diamondGraph).ncard = 4 := by
  rw [vertexSet_diamondGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The diamond graph has `5` edges. -/
theorem ncard_edgeSet_diamondGraph : E(diamondGraph).ncard = 5 := by
  rw [edgeSet_diamondGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The `1`-density of `diamondGraph` is `5 / 3`. -/
theorem oneDensity_diamondGraph : oneDensity diamondGraph = 5 / 3 := by
  rw [oneDensity_def, ncard_edgeSet_diamondGraph, ncard_vertexSet_diamondGraph]; norm_num

private def diamondOuterFinsets : Finset (Finset (Fin 5)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

private def diamondDiagFinsets : Finset (Finset (Fin 5)) :=
  {{0, 2, 4}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4}}

private def diamondTreeFinsets : Finset (Finset (Fin 5)) :=
  diamondOuterFinsets ∪ diamondDiagFinsets

private lemma spanningTreeSets_diamondGraph_eq_image :
    diamondGraph.spanningTreeSets = (↑) '' (diamondTreeFinsets : Set (Finset (Fin 5))) :=
  spanningTreeSets_eq_image_of_decide vertexSet_diamondGraph edgeSet_diamondGraph
    diamondGraph_isLink_iff diamondTreeFinsets (by decide) (by decide)

/-- The diamond graph is connected. -/
theorem diamondGraph_connected : diamondGraph.Connected := by
  have hmem : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) ∈ diamondGraph.spanningTreeSets := by
    rw [spanningTreeSets_diamondGraph_eq_image]; exact ⟨{0, 1, 2}, by decide, rfl⟩
  by_contra hnc
  rw [diamondGraph.spanningTreeSets_eq_empty_of_not_connected hnc] at hmem
  exact hmem

/-- The diamond graph is biconnected. -/
theorem isBiconnected_diamondGraph : IsBiconnected diamondGraph :=
  isBiconnected_of_reachStepDel diamondGraph_connected vertexSet_diamondGraph
    diamondGraph_isLink_iff (by decide)

/-- The diamond graph has `8` spanning trees. -/
@[simp] theorem ncard_spanningTreeSets_diamondGraph : diamondGraph.spanningTreeSets.ncard = 8 := by
  rw [spanningTreeSets_diamondGraph_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

private lemma diamondDiagTrees_eq_image :
    {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∈ γ} =
      (↑) '' (diamondDiagFinsets : Set (Finset (Fin 5))) := by
  rw [spanningTreeSets_diamondGraph_eq_image]; ext γ; constructor
  · rintro ⟨⟨S, hS, rfl⟩, h4⟩
    have h4S : (4 : Fin 5) ∈ S := h4
    exact ⟨S, by revert S; decide, rfl⟩
  · rintro ⟨S, hSD, rfl⟩
    have hST : S ∈ diamondTreeFinsets ∧ (4 : Fin 5) ∈ S := by revert S; decide
    exact ⟨⟨S, hST.1, rfl⟩, hST.2⟩

private lemma diamondOuterTrees_eq_image :
    {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∉ γ} =
      (↑) '' (diamondOuterFinsets : Set (Finset (Fin 5))) := by
  rw [spanningTreeSets_diamondGraph_eq_image]; ext γ; constructor
  · rintro ⟨⟨S, hS, rfl⟩, h4⟩
    have h4S : (4 : Fin 5) ∉ S := h4
    exact ⟨S, by revert S; decide, rfl⟩
  · rintro ⟨S, hSO, rfl⟩
    have hST : S ∈ diamondTreeFinsets ∧ (4 : Fin 5) ∉ S := by revert S; decide
    exact ⟨⟨S, hST.1, rfl⟩, hST.2⟩

/-- Exactly `4` spanning trees of `diamondGraph` contain the diagonal edge `4`. -/
theorem ncard_spanningTreeSets_diamondGraph_diag :
    {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∈ γ}.ncard = 4 := by
  rw [diamondDiagTrees_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- Exactly `4` spanning trees of `diamondGraph` omit the diagonal edge `4`. -/
theorem ncard_spanningTreeSets_diamondGraph_not_diag :
    {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∉ γ}.ncard = 4 := by
  rw [diamondOuterTrees_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- Parameterized edge weights on `diamondGraph`: `a` on outer cycle edges `0, 1, 2, 3` and
`(a ^ 4)⁻¹` on diagonal edge `4`. -/
noncomputable def diamondWeights (a : ℝ) (e : Fin 5) : ℝ :=
  if e = 4 then (a ^ 4)⁻¹ else a

/-- Definitional expansion of `diamondWeights`. -/
theorem diamondWeights_def (a : ℝ) :
    diamondWeights a = fun e ↦ if e = 4 then (a ^ 4)⁻¹ else a := by rfl

@[simp, grind =] theorem diamondWeights_apply (a : ℝ) (e : Fin 5) :
    diamondWeights a e = if e = 4 then (a ^ 4)⁻¹ else a := by rfl

/-- For every `a > 0`, `diamondWeights a` is feasible for `uniformEdgePMF diamondGraph`. -/
theorem diamondWeights_mem_minDetFeasible {a : ℝ} (ha : 0 < a) :
    diamondWeights a ∈ minDetFeasible diamondGraph (uniformEdgePMF diamondGraph) := by
  have hpos : IsPosEdgeWeights diamondGraph (diamondWeights a) := fun e _ ↦ by
    rw [diamondWeights_apply]; split_ifs <;> positivity
  refine ⟨hpos, (isBetaNormalized_iff_finsum_mul_log_eq_zero hpos).mpr ?_⟩
  rw [edgeSet_diamondGraph, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_five]
  simp only [uniformEdgePMF_apply, ncard_edgeSet_diamondGraph, diamondWeights_apply, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, Real.log_inv, Real.log_pow]
  norm_num; ring

private lemma treeWeight_diamondWeights_outer (a : ℝ) {S : Finset (Fin 5)}
    (hS : S ∈ diamondOuterFinsets) :
    treeWeight diamondGraph (diamondWeights a) (S : Set (Fin 5)) = a ^ 3 := by
  simp only [diamondOuterFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  all_goals
    rw [treeWeight_coe_finset]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, diamondWeights_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring

private lemma treeWeight_diamondWeights_diag {a : ℝ} (ha : 0 < a) {S : Finset (Fin 5)}
    (hS : S ∈ diamondDiagFinsets) :
    treeWeight diamondGraph (diamondWeights a) (S : Set (Fin 5)) = a⁻¹ ^ 2 := by
  simp only [diamondDiagFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl
  all_goals
    rw [treeWeight_coe_finset]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, diamondWeights_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [ha.ne']

/-- For every `a > 0`, `treeWeightSum diamondGraph (diamondWeights a) = 4 * a ^ 3 + 4 * a⁻¹ ^ 2`. -/
theorem treeWeightSum_diamondWeights {a : ℝ} (ha : 0 < a) :
    treeWeightSum diamondGraph (diamondWeights a) = 4 * a ^ 3 + 4 * a⁻¹ ^ 2 := by
  rw [treeWeightSum_def, finsum_spanningTrees_eq_sum spanningTreeSets_diamondGraph_eq_image,
    diamondTreeFinsets, Finset.sum_union (by decide),
    Finset.sum_congr rfl fun S hS ↦ treeWeight_diamondWeights_outer a hS,
    Finset.sum_congr rfl fun S hS ↦ treeWeight_diamondWeights_diag ha hS,
    Finset.sum_const, Finset.sum_const]
  rw [show diamondOuterFinsets.card = 4 by decide, show diamondDiagFinsets.card = 4 by decide,
    nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- Optimal edge weights `diamondWeights ((2 / 3) ^ (1 / 5))` for `diamondGraph` under uniform edge
weights. -/
noncomputable def diamondOptWeights : Fin 5 → ℝ :=
  diamondWeights ((2 / 3 : ℝ) ^ (1 / 5 : ℝ))

/-- Definitional expansion of `diamondOptWeights`. -/
theorem diamondOptWeights_def :
    diamondOptWeights = diamondWeights ((2 / 3 : ℝ) ^ (1 / 5 : ℝ)) := by rfl

@[simp, grind =] theorem diamondOptWeights_apply (e : Fin 5) :
    diamondOptWeights e = diamondWeights ((2 / 3 : ℝ) ^ (1 / 5 : ℝ)) e := by rfl

private lemma diamondOptParam_pows :
    let a₀ : ℝ := (2 / 3 : ℝ) ^ (1 / 5 : ℝ)
    0 < a₀ ∧ a₀ ^ 3 = (2 / 3 : ℝ) ^ (3 / 5 : ℝ) ∧
      a₀⁻¹ ^ 2 = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
  intro a₀
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos h23 _
  have hpow3 : a₀ ^ 3 = (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast a₀ 3, ← Real.rpow_mul h23.le]; norm_num
  have hpow2 : a₀ ^ 2 = (2 / 3 : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast a₀ 2, ← Real.rpow_mul h23.le]; norm_num
  have hprod : a₀ ^ 2 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) = 2 / 3 := by
    rw [hpow2, ← Real.rpow_add h23]; norm_num
  refine ⟨ha₀, hpow3, ?_⟩
  rw [inv_pow, inv_eq_iff_eq_inv.mpr]; field_simp [ha₀.ne']; linarith

/-- At `diamondOptWeights`, the weighted spanning-tree sum on `diamondGraph` equals
`10 * (2 / 3) ^ (3 / 5)`. -/
theorem treeWeightSum_diamondOptWeights :
    treeWeightSum diamondGraph diamondOptWeights = 10 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
  obtain ⟨ha₀, h3, hinv2⟩ := diamondOptParam_pows
  rw [diamondOptWeights_def, treeWeightSum_diamondWeights ha₀, h3, hinv2]; ring

/-- Under `diamondOptWeights`, every spanning tree omitting the diagonal edge `4` has `UST`
probability `1 / 10`. -/
theorem wustPMF_diamondOptWeights_of_notMem_diag {γ : Set (Fin 5)}
    (hγ : γ ∈ diamondGraph.spanningTreeSets) (h4 : (4 : Fin 5) ∉ γ) :
    wustPMF diamondGraph diamondOptWeights γ = 1 / 10 := by
  obtain ⟨S, hSO, rfl⟩ := diamondOuterTrees_eq_image.subset ⟨hγ, h4⟩
  obtain ⟨_, h3, _⟩ := diamondOptParam_pows
  have hc_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by positivity
  rw [wustPMF_of_mem _ _ hγ, treeWeightSum_diamondOptWeights, diamondOptWeights_def,
    treeWeight_diamondWeights_outer _ hSO, h3]
  field_simp [hc_pos.ne']

/-- Under `diamondOptWeights`, every spanning tree containing the diagonal edge `4` has `UST`
probability `3 / 20`. -/
theorem wustPMF_diamondOptWeights_of_mem_diag {γ : Set (Fin 5)}
    (hγ : γ ∈ diamondGraph.spanningTreeSets) (h4 : (4 : Fin 5) ∈ γ) :
    wustPMF diamondGraph diamondOptWeights γ = 3 / 20 := by
  obtain ⟨S, hSD, rfl⟩ := diamondDiagTrees_eq_image.subset ⟨hγ, h4⟩
  obtain ⟨ha₀, _, hinv2⟩ := diamondOptParam_pows
  have hc_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by positivity
  rw [wustPMF_of_mem _ _ hγ, treeWeightSum_diamondOptWeights, diamondOptWeights_def,
    treeWeight_diamondWeights_diag ha₀ hSD, hinv2]
  field_simp [hc_pos.ne']; norm_num

private lemma wustPMF_diamondOptWeights_coe :
    (∀ S ∈ diamondOuterFinsets,
        wustPMF diamondGraph diamondOptWeights (S : Set (Fin 5)) = 1 / 10) ∧
      (∀ S ∈ diamondDiagFinsets,
        wustPMF diamondGraph diamondOptWeights (S : Set (Fin 5)) = 3 / 20) :=
  ⟨fun S hSO ↦
    have hm : (S : Set (Fin 5)) ∈ {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∉ γ} := by
      rw [diamondOuterTrees_eq_image]; exact ⟨S, hSO, rfl⟩
    wustPMF_diamondOptWeights_of_notMem_diag hm.1 hm.2,
   fun S hSD ↦
    have hm : (S : Set (Fin 5)) ∈ {γ ∈ diamondGraph.spanningTreeSets | (4 : Fin 5) ∈ γ} := by
      rw [diamondDiagTrees_eq_image]; exact ⟨S, hSD, rfl⟩
    wustPMF_diamondOptWeights_of_mem_diag hm.1 hm.2⟩

/-- Under `diamondOptWeights`, every edge of `diamondGraph` has marginal `UST` inclusion
probability `3 / 5 = (|V| - 1) / |E|`. -/
theorem edgeUsage_wustPMF_diamondOptWeights (e : Fin 5) :
    edgeUsage diamondGraph (wustPMF diamondGraph diamondOptWeights) e = 3 / 5 := by
  obtain ⟨hO, hD⟩ := wustPMF_diamondOptWeights_coe
  have hsO : (∑ S ∈ diamondOuterFinsets,
      edgeUsageMatrix diamondGraph (S : Set (Fin 5)) e *
        wustPMF diamondGraph diamondOptWeights (S : Set (Fin 5))) =
      ∑ S ∈ diamondOuterFinsets, edgeUsageMatrix diamondGraph (S : Set (Fin 5)) e * (1 / 10) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hO S hS]
  have hsD : (∑ S ∈ diamondDiagFinsets,
      edgeUsageMatrix diamondGraph (S : Set (Fin 5)) e *
        wustPMF diamondGraph diamondOptWeights (S : Set (Fin 5))) =
      ∑ S ∈ diamondDiagFinsets, edgeUsageMatrix diamondGraph (S : Set (Fin 5)) e * (3 / 20) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hD S hS]
  have hcO : ∀ f : Fin 5,
      (diamondOuterFinsets.filter (f ∈ ·)).card = if f = 4 then 0 else 3 := by decide
  have hcD : ∀ f : Fin 5,
      (diamondDiagFinsets.filter (f ∈ ·)).card = if f = 4 then 4 else 2 := by decide
  rw [edgeUsage_def, finsum_spanningTrees_eq_sum spanningTreeSets_diamondGraph_eq_image,
    diamondTreeFinsets, Finset.sum_union (by decide), hsO, hsD,
    sum_edgeUsageMatrix_mul_const, sum_edgeUsageMatrix_mul_const, hcO e, hcD e]
  split_ifs <;> norm_num

/-- `diamondOptWeights` is a global minimizer of the unweighted minimum determinant problem on
`diamondGraph`. -/
theorem isMinDetMinimizer_diamondOptWeights :
    IsMinDetMinimizer diamondGraph (uniformEdgePMF diamondGraph) diamondOptWeights := by
  have hβ := isPosEdgePMF_uniformEdgePMF (G := diamondGraph) ⟨0, by simp⟩
  obtain ⟨ha₀, _, _⟩ := diamondOptParam_pows
  refine (isMinDetMinimizer_iff_edgeUsage_wustPMF diamondGraph_connected hβ.isEdgePMF).mpr
    ⟨diamondOptWeights_def ▸ diamondWeights_mem_minDetFeasible ha₀, fun e _ ↦ ?_⟩
  rw [edgeUsage_wustPMF_diamondOptWeights, ncard_vertexSet_diamondGraph, uniformEdgePMF_apply,
    ncard_edgeSet_diamondGraph]; norm_num

/-- The diamond graph is strictly homogeneous. -/
theorem isStrictlyHomogeneous_diamondGraph : IsStrictlyHomogeneous diamondGraph :=
  (isStrictlyHomogeneous_iff diamondGraph).mpr
    (isMinDetMinimizer_diamondOptWeights.isStrictlyBetaHomogeneous diamondGraph_connected
      (isPosEdgePMF_uniformEdgePMF ⟨0, by simp⟩).isEdgePMF)

/-- The diamond graph is strictly `1`-dense. -/
theorem isStrictlyDense_diamondGraph : IsStrictlyDense diamondGraph :=
  (isStrictlyDense_iff_isStrictlyHomogeneous_and_isBiconnected diamondGraph_connected).mpr
    ⟨isStrictlyHomogeneous_diamondGraph, isBiconnected_diamondGraph⟩

/-- The Shannon entropy of `wustPMF diamondGraph diamondOptWeights` equals
`log(10 * (2 / 3) ^ (3 / 5))`. -/
theorem treeEntropy_wustPMF_diamondOptWeights :
    treeEntropy diamondGraph (wustPMF diamondGraph diamondOptWeights) =
      Real.log (10 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ)) := by
  obtain ⟨hO, hD⟩ := wustPMF_diamondOptWeights_coe
  have hsO : (∑ S ∈ diamondOuterFinsets,
      wustPMF diamondGraph diamondOptWeights ↑S *
        Real.log (wustPMF diamondGraph diamondOptWeights ↑S)) =
      ∑ _ ∈ diamondOuterFinsets, (1 / 10 : ℝ) * Real.log (1 / 10) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hO S hS]
  have hsD : (∑ S ∈ diamondDiagFinsets,
      wustPMF diamondGraph diamondOptWeights ↑S *
        Real.log (wustPMF diamondGraph diamondOptWeights ↑S)) =
      ∑ _ ∈ diamondDiagFinsets, (3 / 20 : ℝ) * Real.log (3 / 20) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hD S hS]
  rw [treeEntropy_def, finsum_spanningTrees_eq_sum spanningTreeSets_diamondGraph_eq_image,
    diamondTreeFinsets, Finset.sum_union (by decide), hsO, hsD, Finset.sum_const, Finset.sum_const,
    show diamondOuterFinsets.card = 4 by decide, show diamondDiagFinsets.card = 4 by decide,
    nsmul_eq_mul, nsmul_eq_mul]
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have hlog10 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
  have hlog320 : Real.log (3 / 20 : ℝ) = -Real.log (2 / 3) - Real.log 10 := by
    rw [show (3 / 20 : ℝ) = (2 / 3 : ℝ)⁻¹ * (10 : ℝ)⁻¹ by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]; ring
  rw [hlog10, hlog320, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h23 _).ne',
    Real.log_rpow h23]
  norm_num; ring

/-- The unweighted minimum determinant infimum on `diamondGraph` equals `10 * (2 / 3) ^ (3 / 5)`. -/
theorem minDetInf_diamondGraph_uniformEdgePMF :
    minDetInf diamondGraph (uniformEdgePMF diamondGraph) = 10 * (2 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
  rw [← (isMinDetMinimizer_iff_eq_minDetInf.mp isMinDetMinimizer_diamondOptWeights).2,
    treeWeightSum_diamondOptWeights]

/-- `diamondOptWeights` is the unique minimizer on `E(diamondGraph)` of the unweighted minimum
determinant problem on `diamondGraph`. -/
theorem eqOn_diamondOptWeights_of_isMinDetMinimizer {σ : Fin 5 → ℝ}
    (hσ : IsMinDetMinimizer diamondGraph (uniformEdgePMF diamondGraph) σ) :
    Set.EqOn σ diamondOptWeights E(diamondGraph) :=
  isBiconnected_diamondGraph.eqOn_of_isMinDetMinimizer (isPosEdgePMF_uniformEdgePMF ⟨0, by simp⟩)
    hσ isMinDetMinimizer_diamondOptWeights

end DiamondGraph

/-! ### 3. The House Graph -/

section HouseGraph

/-- Edge-endpoint map of the 5-vertex, 6-edge house graph (`0, 1, 2` form the top triangle on
`{0, 1, 2}`, and `3, 4, 5` form the bottom 3-edge path `1-3-4-2`). -/
def houseEdgeEnds : Fin 6 → Sym2 (Fin 5)
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(1, 2)
  | 3 => s(1, 3)
  | 4 => s(2, 4)
  | 5 => s(3, 4)

@[simp, grind =] theorem houseEdgeEnds_zero : houseEdgeEnds 0 = s(0, 1) := by rfl
@[simp, grind =] theorem houseEdgeEnds_one : houseEdgeEnds 1 = s(0, 2) := by rfl
@[simp, grind =] theorem houseEdgeEnds_two : houseEdgeEnds 2 = s(1, 2) := by rfl
@[simp, grind =] theorem houseEdgeEnds_three : houseEdgeEnds 3 = s(1, 3) := by rfl
@[simp, grind =] theorem houseEdgeEnds_four : houseEdgeEnds 4 = s(2, 4) := by rfl
@[simp, grind =] theorem houseEdgeEnds_five : houseEdgeEnds 5 = s(3, 4) := by rfl

/-- The house graph on `Fin 5` with edge set `Fin 6` (`0, 1, 2` = top triangle `T`,
`3, 4, 5` = bottom 3-edge path `S`). -/
def houseGraph : Graph (Fin 5) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x ≠ y ∧ s(x, y) = houseEdgeEnds e
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.2.trans h₂.2.symm)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    fin_cases e <;> [exact ⟨0, 1, by decide, rfl⟩; exact ⟨0, 2, by decide, rfl⟩;
      exact ⟨1, 2, by decide, rfl⟩; exact ⟨1, 3, by decide, rfl⟩;
      exact ⟨2, 4, by decide, rfl⟩; exact ⟨3, 4, by decide, rfl⟩]
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp, grind =] theorem vertexSet_houseGraph : V(houseGraph) = Set.univ := by rfl
@[simp, grind =] theorem edgeSet_houseGraph : E(houseGraph) = Set.univ := by rfl
@[simp, grind =] theorem houseGraph_isLink_iff (e : Fin 6) (x y : Fin 5) :
    houseGraph.IsLink e x y ↔ x ≠ y ∧ s(x, y) = houseEdgeEnds e := by rfl

/-- The house graph is loopless. -/
theorem houseGraph_loopless : houseGraph.Loopless :=
  ⟨fun _ _ hx ↦ ((isLink_self_iff.mpr hx).1 rfl).elim⟩

instance instLooplessHouseGraph : houseGraph.Loopless := houseGraph_loopless

/-- The house graph has `5` vertices. -/
theorem ncard_vertexSet_houseGraph : V(houseGraph).ncard = 5 := by
  rw [vertexSet_houseGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The house graph has `6` edges. -/
theorem ncard_edgeSet_houseGraph : E(houseGraph).ncard = 6 := by
  rw [edgeSet_houseGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The `1`-density of `houseGraph` is `3 / 2`. -/
theorem oneDensity_houseGraph : oneDensity houseGraph = 3 / 2 := by
  rw [oneDensity_def, ncard_edgeSet_houseGraph, ncard_vertexSet_houseGraph]; norm_num

/-- Top triangle edge set `T = {0, 1, 2}` of `houseGraph`. -/
def houseTopEdges : Set (Fin 6) := {0, 1, 2}

/-- Definitional expansion of `houseTopEdges`. -/
theorem houseTopEdges_def : houseTopEdges = ({0, 1, 2} : Set (Fin 6)) := by rfl

/-- Bottom 3-edge path `S = {3, 4, 5}` of `houseGraph`. -/
def houseBottomEdges : Set (Fin 6) := {3, 4, 5}

/-- Definitional expansion of `houseBottomEdges`. -/
theorem houseBottomEdges_def : houseBottomEdges = ({3, 4, 5} : Set (Fin 6)) := by rfl

private def houseBalancedFinsets : Finset (Finset (Fin 6)) :=
  {{0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 4, 5},
   {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 4, 5},
   {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}}

private def houseUnbalancedFinsets : Finset (Finset (Fin 6)) :=
  {{0, 3, 4, 5}, {1, 3, 4, 5}}

private def houseTreeFinsets : Finset (Finset (Fin 6)) :=
  houseBalancedFinsets ∪ houseUnbalancedFinsets

private lemma spanningTreeSets_houseGraph_eq_image :
    houseGraph.spanningTreeSets = (↑) '' (houseTreeFinsets : Set (Finset (Fin 6))) :=
  spanningTreeSets_eq_image_of_decide vertexSet_houseGraph edgeSet_houseGraph
    houseGraph_isLink_iff houseTreeFinsets (by decide) (by decide)

/-- The house graph is connected. -/
theorem houseGraph_connected : houseGraph.Connected := by
  have hmem : (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) ∈ houseGraph.spanningTreeSets := by
    rw [spanningTreeSets_houseGraph_eq_image]; exact ⟨{0, 1, 3, 4}, by decide, rfl⟩
  by_contra hnc
  rw [houseGraph.spanningTreeSets_eq_empty_of_not_connected hnc] at hmem
  exact hmem

/-- The house graph is biconnected. -/
theorem isBiconnected_houseGraph : IsBiconnected houseGraph :=
  isBiconnected_of_reachStepDel houseGraph_connected vertexSet_houseGraph
    houseGraph_isLink_iff (by decide)

/-- The house graph has `11` spanning trees. -/
@[simp] theorem ncard_spanningTreeSets_houseGraph : houseGraph.spanningTreeSets.ncard = 11 := by
  rw [spanningTreeSets_houseGraph_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- The `9` balanced spanning trees of `houseGraph` intersecting both `houseTopEdges` and
`houseBottomEdges` in `2` edges. -/
def houseBalancedTrees : Set (Set (Fin 6)) :=
  {γ ∈ houseGraph.spanningTreeSets |
    (γ ∩ houseTopEdges).ncard = 2 ∧ (γ ∩ houseBottomEdges).ncard = 2}

/-- Definitional characterization of `houseBalancedTrees`. -/
@[simp, grind =] theorem mem_houseBalancedTrees_iff (γ : Set (Fin 6)) :
    γ ∈ houseBalancedTrees ↔ γ ∈ houseGraph.spanningTreeSets ∧
      (γ ∩ houseTopEdges).ncard = 2 ∧ (γ ∩ houseBottomEdges).ncard = 2 := by rfl

private lemma ncard_inter_houseEdges_coe (S : Finset (Fin 6)) :
    ((S : Set (Fin 6)) ∩ houseTopEdges).ncard = (S ∩ {0, 1, 2}).card ∧
      ((S : Set (Fin 6)) ∩ houseBottomEdges).ncard = (S ∩ {3, 4, 5}).card := by
  have hT : (S : Set (Fin 6)) ∩ houseTopEdges = ((S ∩ {0, 1, 2} : Finset (Fin 6)) : Set _) := by
    ext e; simp [houseTopEdges_def]
  have hB : (S : Set (Fin 6)) ∩ houseBottomEdges = ((S ∩ {3, 4, 5} : Finset (Fin 6)) : Set _) := by
    ext e; simp [houseBottomEdges_def]
  rw [hT, hB, ncard_coe_finset, ncard_coe_finset]; exact ⟨rfl, rfl⟩

private lemma houseBalancedTrees_eq_image :
    houseBalancedTrees = (↑) '' (houseBalancedFinsets : Set (Finset (Fin 6))) := by
  ext γ; rw [mem_houseBalancedTrees_iff, spanningTreeSets_houseGraph_eq_image]; constructor
  · rintro ⟨⟨S, hST, rfl⟩, hcT, hcB⟩
    rw [(ncard_inter_houseEdges_coe S).1] at hcT
    rw [(ncard_inter_houseEdges_coe S).2] at hcB
    exact ⟨S, by revert S; decide, rfl⟩
  · rintro ⟨S, hSB, rfl⟩
    have hprops : S ∈ houseTreeFinsets ∧ (S ∩ {0, 1, 2}).card = 2 ∧ (S ∩ {3, 4, 5}).card = 2 := by
      revert S; decide
    rw [(ncard_inter_houseEdges_coe S).1, (ncard_inter_houseEdges_coe S).2]
    exact ⟨⟨S, hprops.1, rfl⟩, hprops.2.1, hprops.2.2⟩

private lemma houseUnbalancedTrees_eq_image :
    {γ ∈ houseGraph.spanningTreeSets |
      (γ ∩ houseTopEdges).ncard = 1 ∧ (γ ∩ houseBottomEdges).ncard = 3} =
      (↑) '' (houseUnbalancedFinsets : Set (Finset (Fin 6))) := by
  ext γ; simp only [mem_ofPred_eq, spanningTreeSets_houseGraph_eq_image]; constructor
  · rintro ⟨⟨S, hST, rfl⟩, hcT, hcB⟩
    rw [(ncard_inter_houseEdges_coe S).1] at hcT
    rw [(ncard_inter_houseEdges_coe S).2] at hcB
    exact ⟨S, by revert S; decide, rfl⟩
  · rintro ⟨S, hSU, rfl⟩
    have hprops : S ∈ houseTreeFinsets ∧ (S ∩ {0, 1, 2}).card = 1 ∧ (S ∩ {3, 4, 5}).card = 3 := by
      revert S; decide
    rw [(ncard_inter_houseEdges_coe S).1, (ncard_inter_houseEdges_coe S).2]
    exact ⟨⟨S, hprops.1, rfl⟩, hprops.2.1, hprops.2.2⟩

/-- Exactly `9` spanning trees of `houseGraph` intersect `houseTopEdges` in `2` edges and
`houseBottomEdges` in `2` edges. -/
@[simp] theorem ncard_houseBalancedTrees : houseBalancedTrees.ncard = 9 := by
  rw [houseBalancedTrees_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- Exactly `2` spanning trees of `houseGraph` intersect `houseTopEdges` in `1` edge and
`houseBottomEdges` in all `3` edges. -/
theorem ncard_houseUnbalancedTrees :
    {γ ∈ houseGraph.spanningTreeSets |
      (γ ∩ houseTopEdges).ncard = 1 ∧ (γ ∩ houseBottomEdges).ncard = 3}.ncard = 2 := by
  rw [houseUnbalancedTrees_eq_image, Set.ncard_image_of_injective _ Finset.coe_injective,
    ncard_coe_finset]; decide

/-- Parameterized edge weights on `houseGraph`: `a` on top triangle edges `0, 1, 2` and `a⁻¹` on
bottom path edges `3, 4, 5`. -/
noncomputable def houseWeights (a : ℝ) (e : Fin 6) : ℝ :=
  if e.1 < 3 then a else a⁻¹

/-- Definitional expansion of `houseWeights`. -/
theorem houseWeights_def (a : ℝ) : houseWeights a = fun e ↦ if e.1 < 3 then a else a⁻¹ := by rfl

@[simp, grind =] theorem houseWeights_apply (a : ℝ) (e : Fin 6) :
    houseWeights a e = if e.1 < 3 then a else a⁻¹ := by rfl

/-- For every `a > 0`, `houseWeights a` is feasible for `uniformEdgePMF houseGraph`. -/
theorem houseWeights_mem_minDetFeasible {a : ℝ} (ha : 0 < a) :
    houseWeights a ∈ minDetFeasible houseGraph (uniformEdgePMF houseGraph) := by
  have hpos : IsPosEdgeWeights houseGraph (houseWeights a) := fun e _ ↦ by
    rw [houseWeights_apply]; split_ifs <;> positivity
  refine ⟨hpos, (isBetaNormalized_iff_finsum_mul_log_eq_zero hpos).mpr ?_⟩
  rw [edgeSet_houseGraph, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_six]
  simp only [uniformEdgePMF_apply, ncard_edgeSet_houseGraph, houseWeights_apply,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceLT, ↓reduceIte, Real.log_inv]
  norm_num

private lemma treeWeight_houseWeights_balanced {a : ℝ} (ha : 0 < a) {S : Finset (Fin 6)}
    (hS : S ∈ houseBalancedFinsets) :
    treeWeight houseGraph (houseWeights a) (S : Set (Fin 6)) = 1 := by
  simp only [houseBalancedFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [treeWeight_coe_finset]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, houseWeights_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceLT, ↓reduceIte]
    field_simp [ha.ne']

private lemma treeWeight_houseWeights_unbalanced {a : ℝ} (ha : 0 < a) {S : Finset (Fin 6)}
    (hS : S ∈ houseUnbalancedFinsets) :
    treeWeight houseGraph (houseWeights a) (S : Set (Fin 6)) = (a ^ 2)⁻¹ := by
  simp only [houseUnbalancedFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl
  all_goals
    rw [treeWeight_coe_finset]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, houseWeights_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceLT, ↓reduceIte]
    field_simp [ha.ne']

/-- For every `a > 0`, `treeWeightSum houseGraph (houseWeights a) = 9 + 2 * (a ^ 2)⁻¹`. -/
theorem treeWeightSum_houseWeights {a : ℝ} (ha : 0 < a) :
    treeWeightSum houseGraph (houseWeights a) = 9 + 2 * (a ^ 2)⁻¹ := by
  rw [treeWeightSum_def, finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image,
    houseTreeFinsets, Finset.sum_union (by decide),
    Finset.sum_congr rfl fun S hS ↦ treeWeight_houseWeights_balanced ha hS,
    Finset.sum_congr rfl fun S hS ↦ treeWeight_houseWeights_unbalanced ha hS,
    Finset.sum_const, Finset.sum_const]
  rw [show houseBalancedFinsets.card = 9 by decide,
    show houseUnbalancedFinsets.card = 2 by decide, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- As `a → ∞`, `treeWeightSum houseGraph (houseWeights a)` converges to `9`. -/
theorem tendsto_treeWeightSum_houseWeights :
    Tendsto (fun a : ℝ ↦ treeWeightSum houseGraph (houseWeights a)) atTop (𝓝 9) := by
  have hsq : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlim : Tendsto (fun a : ℝ ↦ (9 : ℝ) + 2 * (a ^ 2)⁻¹) atTop (𝓝 9) := by
    simpa using tendsto_const_nhds.add (hsq.const_mul (2 : ℝ))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (treeWeightSum_houseWeights ha).symm

/-- Uniform probability distribution on the `9` balanced spanning trees of `houseGraph` (`1 / 9` on
`houseBalancedTrees` and `0` elsewhere). -/
noncomputable def houseMaxEntropyPMF (γ : Set (Fin 6)) : ℝ :=
  @ite ℝ (γ ∈ houseBalancedTrees) (Classical.propDecidable _) (1 / 9) 0

/-- Definitional expansion of `houseMaxEntropyPMF`. -/
theorem houseMaxEntropyPMF_def (γ : Set (Fin 6)) :
    houseMaxEntropyPMF γ =
      @ite ℝ (γ ∈ houseBalancedTrees) (Classical.propDecidable _) (1 / 9) 0 := by rfl

@[simp, grind =] theorem houseMaxEntropyPMF_of_mem {γ : Set (Fin 6)}
    (hγ : γ ∈ houseBalancedTrees) : houseMaxEntropyPMF γ = 1 / 9 := by
  simp [houseMaxEntropyPMF_def, hγ]

@[simp, grind =] theorem houseMaxEntropyPMF_of_notMem {γ : Set (Fin 6)}
    (hγ : γ ∉ houseBalancedTrees) : houseMaxEntropyPMF γ = 0 := by
  simp [houseMaxEntropyPMF_def, hγ]

private lemma houseMaxEntropyPMF_coe_balanced {S : Finset (Fin 6)} (hS : S ∈ houseBalancedFinsets) :
    houseMaxEntropyPMF (S : Set (Fin 6)) = 1 / 9 :=
  houseMaxEntropyPMF_of_mem (houseBalancedTrees_eq_image ▸ ⟨S, hS, rfl⟩)

private lemma houseMaxEntropyPMF_coe_unbalanced {S : Finset (Fin 6)}
    (hS : S ∈ houseUnbalancedFinsets) :
    houseMaxEntropyPMF (S : Set (Fin 6)) = 0 := by
  refine houseMaxEntropyPMF_of_notMem ?_
  rw [houseBalancedTrees_eq_image]
  rintro ⟨S', hS', hEq⟩
  have hSS' : S' = S := Finset.coe_injective hEq
  subst hSS'; revert S'; decide

/-- `houseMaxEntropyPMF` is a spanning-tree probability mass function on `houseGraph`. -/
theorem isTreePMF_houseMaxEntropyPMF : IsTreePMF houseGraph houseMaxEntropyPMF := by
  rw [isTreePMF_iff]
  refine ⟨fun γ _ ↦ by by_cases h : γ ∈ houseBalancedTrees <;> simp [h], ?_⟩
  rw [finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image, houseTreeFinsets,
    Finset.sum_union (by decide),
    Finset.sum_congr rfl fun S hS ↦ houseMaxEntropyPMF_coe_balanced hS,
    Finset.sum_congr rfl fun S hS ↦ houseMaxEntropyPMF_coe_unbalanced hS,
    Finset.sum_const, Finset.sum_const_zero, add_zero,
    show houseBalancedFinsets.card = 9 by decide, nsmul_eq_mul]
  norm_num

/-- Every edge of `houseGraph` has marginal edge usage `2 / 3 = (|V| - 1) / |E|` under
`houseMaxEntropyPMF`. -/
theorem edgeUsage_houseMaxEntropyPMF (e : Fin 6) :
    edgeUsage houseGraph houseMaxEntropyPMF e = 2 / 3 := by
  have hsB : (∑ S ∈ houseBalancedFinsets,
      edgeUsageMatrix houseGraph (S : Set (Fin 6)) e * houseMaxEntropyPMF ↑S) =
      ∑ S ∈ houseBalancedFinsets, edgeUsageMatrix houseGraph (S : Set (Fin 6)) e * (1 / 9) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [houseMaxEntropyPMF_coe_balanced hS]
  have hsU : (∑ S ∈ houseUnbalancedFinsets,
      edgeUsageMatrix houseGraph (S : Set (Fin 6)) e * houseMaxEntropyPMF ↑S) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by rw [houseMaxEntropyPMF_coe_unbalanced hS, mul_zero]
  have hcB : ∀ f : Fin 6, (houseBalancedFinsets.filter (f ∈ ·)).card = 6 := by decide
  rw [edgeUsage_def, finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image,
    houseTreeFinsets, Finset.sum_union (by decide), hsB, hsU, add_zero,
    sum_edgeUsageMatrix_mul_const, hcB e]
  norm_num

/-- The house graph is homogeneous. -/
theorem isHomogeneous_houseGraph : IsHomogeneous houseGraph := by
  rw [isHomogeneous_iff, isBetaHomogeneous_iff]
  refine ⟨(isPosEdgePMF_uniformEdgePMF ⟨0, by simp⟩).isEdgePMF, houseMaxEntropyPMF,
    isTreePMF_houseMaxEntropyPMF, fun e _ ↦ ?_⟩
  rw [edgeUsage_houseMaxEntropyPMF, ncard_vertexSet_houseGraph, uniformEdgePMF_apply,
    ncard_edgeSet_houseGraph]; norm_num

/-- The house graph is `1`-dense. -/
theorem isDense_houseGraph : IsDense houseGraph :=
  (isDense_iff_isHomogeneous houseGraph_connected).mpr isHomogeneous_houseGraph

/-- **Bottom-path edge-usage averaging barrier on `houseGraph`.** For every strictly positive
spanning-tree PMF `μ` on `houseGraph`, the average marginal edge usage of `μ` over
`houseBottomEdges` strictly exceeds `2 / 3 = (|V| - 1) / |E|`. -/
theorem two_div_three_lt_avg_bottom_edgeUsage_of_isPosTreePMF {μ : Set (Fin 6) → ℝ}
    (hμ : IsPosTreePMF houseGraph μ) :
    2 / 3 < (1 / 3 : ℝ) * ∑ᶠ e ∈ houseBottomEdges, edgeUsage houseGraph μ e := by
  obtain ⟨hpos, hsum1⟩ := (isPosTreePMF_iff houseGraph μ).mp hμ
  rw [finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image, houseTreeFinsets,
    Finset.sum_union (by decide)] at hsum1
  have hS_coe : houseBottomEdges = (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext e; simp [houseBottomEdges_def]
  rw [hS_coe, finsum_mem_coe_finset]
  have hexp : (∑ e ∈ ({3, 4, 5} : Finset (Fin 6)), edgeUsage houseGraph μ e) =
      ∑ S ∈ houseBalancedFinsets, 2 * μ (S : Set (Fin 6)) +
        ∑ S ∈ houseUnbalancedFinsets, 3 * μ (S : Set (Fin 6)) := by
    have heu : ∀ e : Fin 6, edgeUsage houseGraph μ e =
        ∑ S ∈ houseBalancedFinsets, edgeUsageMatrix houseGraph (S : Set (Fin 6)) e * μ ↑S +
          ∑ S ∈ houseUnbalancedFinsets, edgeUsageMatrix houseGraph (S : Set (Fin 6)) e * μ ↑S :=
      fun e ↦ by
        rw [edgeUsage_def, finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image,
          houseTreeFinsets, Finset.sum_union (by decide)]
    simp_rw [heu, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      simp only [houseBalancedFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; simp only [edgeUsageMatrix_coe_finset]; norm_num
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [← Finset.sum_mul]; congr 1
      simp only [houseUnbalancedFinsets, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      all_goals
        repeat rw [Finset.sum_insert (by decide)]
        rw [Finset.sum_singleton]; simp only [edgeUsageMatrix_coe_finset]; norm_num
  rw [hexp, ← Finset.mul_sum, ← Finset.mul_sum]
  have hposU : 0 < ∑ S ∈ houseUnbalancedFinsets, μ (S : Set (Fin 6)) := by
    refine Finset.sum_pos (fun S hS ↦ hpos (S : Set (Fin 6)) ?_) ⟨{0, 3, 4, 5}, by decide⟩
    rw [spanningTreeSets_houseGraph_eq_image]; exact ⟨S, Finset.mem_union_right _ hS, rfl⟩
  linarith

/-- The house graph is not strictly homogeneous. -/
theorem not_isStrictlyHomogeneous_houseGraph : ¬ IsStrictlyHomogeneous houseGraph := by
  rw [isStrictlyHomogeneous_iff, isStrictlyBetaHomogeneous_iff]
  rintro ⟨_, σ, hσ, hη⟩
  have hlt := two_div_three_lt_avg_bottom_edgeUsage_of_isPosTreePMF
    (isPosTreePMF_wustPMF houseGraph_connected hσ)
  have heu : ∀ e : Fin 6, edgeUsage houseGraph (wustPMF houseGraph σ) e = 2 / 3 := fun e ↦ by
    have h := hη e (by simp)
    rw [ncard_vertexSet_houseGraph, uniformEdgePMF_apply, ncard_edgeSet_houseGraph] at h; linarith
  have hS_coe : houseBottomEdges = (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    ext e; simp [houseBottomEdges_def]
  rw [hS_coe, finsum_mem_coe_finset] at hlt
  simp_rw [heu] at hlt
  rw [Finset.sum_const, show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide, nsmul_eq_mul] at hlt
  norm_num at hlt

/-- The top triangle subgraph of `houseGraph` induced by `houseTopEdges = {0, 1, 2}`. -/
def houseTriangle : Graph (Fin 5) (Fin 6) := edgeInduce houseGraph houseTopEdges

/-- Definitional expansion of `houseTriangle`. -/
theorem houseTriangle_def : houseTriangle = edgeInduce houseGraph houseTopEdges := by rfl

private lemma houseTriangle_sets :
    E(houseTriangle) = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) ∧
      V(houseTriangle) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
  refine ⟨by rw [houseTriangle_def, houseTopEdges_def, edgeSet_edgeInduce_of_subset (by simp)]
             ext e; simp, ?_⟩
  ext x; rw [houseTriangle_def, houseTopEdges_def, mem_vertexSet_edgeInduce_iff]
  refine ⟨fun ⟨e, he, y, hlk⟩ ↦ by fin_cases e <;> fin_cases x <;> fin_cases y <;> simp_all,
    fun hx ↦ ?_⟩
  have h := Finset.mem_coe.mp hx
  fin_cases x <;> [exact ⟨0, by simp, 1, (houseGraph_isLink_iff 0 0 1).mpr (by decide)⟩;
    exact ⟨0, by simp, 0, (houseGraph_isLink_iff 0 1 0).mpr (by decide)⟩;
    exact ⟨1, by simp, 0, (houseGraph_isLink_iff 1 2 0).mpr (by decide)⟩; simp at h; simp at h]

/-- `houseTriangle` belongs to `edgeInducedSubgraphs houseGraph`. -/
theorem houseTriangle_mem_edgeInducedSubgraphs :
    houseTriangle ∈ edgeInducedSubgraphs houseGraph := by
  obtain ⟨hE, hV⟩ := houseTriangle_sets
  have hlk0 : houseTriangle.IsLink 0 0 1 := (houseTriangle_def ▸ edgeInduce_isLink _ _ 0 0 1).mpr
    ⟨(houseGraph_isLink_iff 0 0 1).mpr (by decide), by simp [houseTopEdges_def]⟩
  have hlk1 : houseTriangle.IsLink 1 0 2 := (houseTriangle_def ▸ edgeInduce_isLink _ _ 1 0 2).mpr
    ⟨(houseGraph_isLink_iff 1 0 2).mpr (by decide), by simp [houseTopEdges_def]⟩
  refine mem_edgeInducedSubgraphs_iff.mpr
    ⟨houseTriangle_def ▸ isEdgeInducedSubgraph_edgeInduce _ _, ?_, ⟨0, by rw [hE]; decide⟩⟩
  refine connected_iff_forall_reachable.mpr ⟨⟨0, by rw [hV]; decide⟩, fun x y hx hy ↦ ?_⟩
  rw [hV] at hx hy
  have hr0 : ∀ z : Fin 5, z ∈ ({0, 1, 2} : Finset (Fin 5)) → houseTriangle.Reachable 0 z :=
    fun z hz ↦ by fin_cases z <;> [exact Reachable.refl (by rw [hV]; decide);
      exact hlk0.reachable; exact hlk1.reachable; simp at hz; simp at hz]
  exact (hr0 x hx).symm.trans (hr0 y hy)

/-- `houseTriangle` is a proper subgraph of `houseGraph`. -/
theorem houseTriangle_ne_houseGraph : houseTriangle ≠ houseGraph := fun hEq ↦ by
  have h3 : (3 : Fin 6) ∈ E(houseTriangle) := by rw [hEq]; simp
  rw [houseTriangle_sets.1] at h3; revert h3; decide

/-- The `1`-density of `houseTriangle` equals `3 / 2` (matching `oneDensity houseGraph`). -/
theorem oneDensity_houseTriangle : oneDensity houseTriangle = 3 / 2 := by
  obtain ⟨hE, hV⟩ := houseTriangle_sets
  have hEc : E(houseTriangle).ncard = 3 := by rw [hE, ncard_coe_finset]; decide
  have hVc : V(houseTriangle).ncard = 3 := by rw [hV, ncard_coe_finset]; decide
  rw [oneDensity_def, hEc, hVc]; norm_num

/-- The house graph is not strictly `1`-dense (witnessed by `houseTriangle`). -/
theorem not_isStrictlyDense_houseGraph : ¬ IsStrictlyDense houseGraph := fun hsd ↦ by
  linarith [((isStrictlyDense_iff_oneDensity_lt (G := houseGraph)).mp hsd).2
    houseTriangle houseTriangle_mem_edgeInducedSubgraphs houseTriangle_ne_houseGraph,
    oneDensity_houseGraph, oneDensity_houseTriangle]

/-- Closed-form Shannon entropy of `wustPMF houseGraph (houseWeights a)` for `a > 0`. -/
theorem treeEntropy_wustPMF_houseWeights {a : ℝ} (ha : 0 < a) :
    let Z : ℝ := 9 + 2 * (a ^ 2)⁻¹
    treeEntropy houseGraph (wustPMF houseGraph (houseWeights a)) =
      -(9 * ((1 / Z) * Real.log (1 / Z)) + 2 * (((a ^ 2)⁻¹ / Z) * Real.log ((a ^ 2)⁻¹ / Z))) := by
  intro Z
  have hB : ∀ S ∈ houseBalancedFinsets,
      wustPMF houseGraph (houseWeights a) (S : Set (Fin 6)) = 1 / Z := fun S hS ↦ by
    have hm : (S : Set (Fin 6)) ∈ houseGraph.spanningTreeSets := by
      rw [spanningTreeSets_houseGraph_eq_image]; exact ⟨S, Finset.mem_union_left _ hS, rfl⟩
    rw [wustPMF_of_mem _ _ hm, treeWeight_houseWeights_balanced ha hS,
      treeWeightSum_houseWeights ha]
  have hU : ∀ S ∈ houseUnbalancedFinsets,
      wustPMF houseGraph (houseWeights a) (S : Set (Fin 6)) = (a ^ 2)⁻¹ / Z := fun S hS ↦ by
    have hm : (S : Set (Fin 6)) ∈ houseGraph.spanningTreeSets := by
      rw [spanningTreeSets_houseGraph_eq_image]; exact ⟨S, Finset.mem_union_right _ hS, rfl⟩
    rw [wustPMF_of_mem _ _ hm, treeWeight_houseWeights_unbalanced ha hS,
      treeWeightSum_houseWeights ha]
  have hsB : (∑ S ∈ houseBalancedFinsets,
      wustPMF houseGraph (houseWeights a) ↑S * Real.log (wustPMF houseGraph (houseWeights a) ↑S)) =
      ∑ _ ∈ houseBalancedFinsets, (1 / Z) * Real.log (1 / Z) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hB S hS]
  have hsU : (∑ S ∈ houseUnbalancedFinsets,
      wustPMF houseGraph (houseWeights a) ↑S * Real.log (wustPMF houseGraph (houseWeights a) ↑S)) =
      ∑ _ ∈ houseUnbalancedFinsets, ((a ^ 2)⁻¹ / Z) * Real.log ((a ^ 2)⁻¹ / Z) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hU S hS]
  rw [treeEntropy_def, finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image,
    houseTreeFinsets, Finset.sum_union (by decide), hsB, hsU, Finset.sum_const, Finset.sum_const,
    show houseBalancedFinsets.card = 9 by decide,
    show houseUnbalancedFinsets.card = 2 by decide, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

/-- As `a → ∞`, `exp(treeEntropy houseGraph (wustPMF houseGraph (houseWeights a)))` converges to
`9`. -/
theorem tendsto_exp_treeEntropy_wustPMF_houseWeights :
    Tendsto (fun a : ℝ ↦ Real.exp (treeEntropy houseGraph (wustPMF houseGraph (houseWeights a))))
      atTop (𝓝 9) := by
  have hsq : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  let Z : ℝ → ℝ := fun a ↦ 9 + 2 * (a ^ 2)⁻¹
  have hZ : Tendsto Z atTop (𝓝 9) := by
    simpa [Z] using tendsto_const_nhds.add (hsq.const_mul (2 : ℝ))
  have h1 : Tendsto (fun a : ℝ ↦ 1 / Z a) atTop (𝓝 (1 / 9)) :=
    tendsto_const_nhds.div hZ (by norm_num)
  have h2 : Tendsto (fun a : ℝ ↦ (a ^ 2)⁻¹ / Z a) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hsq.div hZ (by norm_num)
  have hent_lim : Tendsto
      (fun a : ℝ ↦ 9 * Real.negMulLog (1 / Z a) + 2 * Real.negMulLog ((a ^ 2)⁻¹ / Z a))
      atTop (𝓝 (Real.log 9)) := by
    have hval : (9 : ℝ) * Real.negMulLog (1 / 9) + 2 * Real.negMulLog 0 = Real.log 9 := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; norm_num; ring
    rw [← hval]
    exact ((Real.continuous_negMulLog.tendsto _).comp h1).const_mul 9 |>.add
      (((Real.continuous_negMulLog.tendsto _).comp h2).const_mul 2)
  have hent : Tendsto (fun a : ℝ ↦ treeEntropy houseGraph (wustPMF houseGraph (houseWeights a)))
      atTop (𝓝 (Real.log 9)) := by
    refine hent_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    rw [treeEntropy_wustPMF_houseWeights ha]
    simp only [Real.negMulLog_def, Z]; ring
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 9)]
  exact (Real.continuous_exp.tendsto _).comp hent

private lemma houseMaxEntropyPMF_mem_usageCone :
    houseMaxEntropyPMF ∈ usageCone houseGraph (uniformEdgePMF houseGraph) := by
  rw [mem_usageCone_iff]
  refine ⟨isTreePMF_houseMaxEntropyPMF.1, fun e _ ↦ ?_⟩
  rw [edgeUsage_houseMaxEntropyPMF, isTreePMF_houseMaxEntropyPMF.2, ncard_vertexSet_houseGraph,
    uniformEdgePMF_apply, ncard_edgeSet_houseGraph]; norm_num

private lemma treeEntropy_houseMaxEntropyPMF :
    treeEntropy houseGraph houseMaxEntropyPMF = Real.log 9 := by
  have hsB : (∑ S ∈ houseBalancedFinsets,
      houseMaxEntropyPMF ↑S * Real.log (houseMaxEntropyPMF ↑S)) =
      ∑ _ ∈ houseBalancedFinsets, (1 / 9 : ℝ) * Real.log (1 / 9) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [houseMaxEntropyPMF_coe_balanced hS]
  have hsU : (∑ S ∈ houseUnbalancedFinsets,
      houseMaxEntropyPMF ↑S * Real.log (houseMaxEntropyPMF ↑S)) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by rw [houseMaxEntropyPMF_coe_unbalanced hS, zero_mul]
  rw [treeEntropy_def, finsum_spanningTrees_eq_sum spanningTreeSets_houseGraph_eq_image,
    houseTreeFinsets, Finset.sum_union (by decide), hsB, hsU, add_zero, Finset.sum_const,
    show houseBalancedFinsets.card = 9 by decide, nsmul_eq_mul, one_div, Real.log_inv]
  norm_num; ring

/-- The unweighted minimum determinant infimum on `houseGraph` equals `9`. -/
theorem minDetInf_houseGraph_uniformEdgePMF :
    minDetInf houseGraph (uniformEdgePMF houseGraph) = 9 := by
  have hle : minDetInf houseGraph (uniformEdgePMF houseGraph) ≤ 9 := by
    refine ge_of_tendsto tendsto_treeWeightSum_houseWeights ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact minDetInf_le_of_mem_minDetFeasible (houseWeights_mem_minDetFeasible ha)
  have hge : 9 ≤ minDetInf houseGraph (uniformEdgePMF houseGraph) := by
    rw [minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous houseGraph_connected
      (isPosEdgePMF_uniformEdgePMF ⟨0, by simp⟩)
      ((isHomogeneous_iff houseGraph).mp isHomogeneous_houseGraph)]
    have hH := treeEntropy_le_maxEntropyTreePMF isTreePMF_houseMaxEntropyPMF
      houseMaxEntropyPMF_mem_usageCone
    rw [treeEntropy_houseMaxEntropyPMF] at hH
    exact (Real.exp_log (by norm_num : (0 : ℝ) < 9)).symm.trans_le (Real.exp_le_exp.mpr hH)
  linarith

/-- `houseMaxEntropyPMF` coincides with the canonical maximum-entropy tree PMF on `houseGraph` for
`uniformEdgePMF houseGraph`. -/
theorem houseMaxEntropyPMF_eq_maxEntropyTreePMF :
    houseMaxEntropyPMF = maxEntropyTreePMF houseGraph (uniformEdgePMF houseGraph) := by
  have hexp := minDetInf_houseGraph_uniformEdgePMF.symm.trans
    (minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous houseGraph_connected
      (isPosEdgePMF_uniformEdgePMF ⟨0, by simp⟩)
      ((isHomogeneous_iff houseGraph).mp isHomogeneous_houseGraph))
  refine eq_maxEntropyTreePMF_of_treeEntropy_eq isTreePMF_houseMaxEntropyPMF
    houseMaxEntropyPMF_mem_usageCone
    (fun γ hγ ↦ houseMaxEntropyPMF_of_notMem fun hb ↦ hγ hb.1) ?_
  rw [treeEntropy_houseMaxEntropyPMF]
  simpa [Real.log_exp] using congrArg Real.log hexp

/-- No minimizing choice of positive edge weights exists for `houseGraph` under uniform edge
weights. -/
theorem not_exists_isMinDetMinimizer_houseGraph_uniformEdgePMF :
    ¬ ∃ σ, IsMinDetMinimizer houseGraph (uniformEdgePMF houseGraph) σ := by
  rw [exists_isMinDetMinimizer_uniformEdgePMF_iff_isStrictlyHomogeneous houseGraph_connected
    ⟨0, by simp⟩]
  exact not_isStrictlyHomogeneous_houseGraph

/-- `fun k ↦ houseWeights ((k : ℝ) + 1)` is a feasible minimizing sequence for the unweighted
minimum determinant problem on `houseGraph`. -/
theorem isMinDetMinSeq_houseWeights :
    IsMinDetMinSeq houseGraph (uniformEdgePMF houseGraph)
      (fun k ↦ houseWeights ((k : ℝ) + 1)) := by
  rw [isMinDetMinSeq_iff, minDetInf_houseGraph_uniformEdgePMF]
  exact ⟨fun _ ↦ houseWeights_mem_minDetFeasible (by positivity),
    tendsto_treeWeightSum_houseWeights.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩

end HouseGraph

end Papers.arxiv_2404_06363

end
