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

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Laplacian Determinants, Weighted Spanning Trees, and Homogeneity

Foundational definitions and theorems for the parameterized minimum Laplacian determinant problem
on finite connected multigraphs (`Graph α β`): vertex/edge bounds on connected loopless multigraphs,
the spanning-tree edge usage matrix `𝒩(γ, e)`, multiplicative tree weights `σ[γ]` and weighted
spanning-tree sums, `det' L_σ`, Kirchhoff's matrix--tree and eigenvalue-product identities, non-tree
unboundedness, edge/tree PMFs, marginal edge usage `η_μ`, `UST_σ` and weighted Kirchhoff resistance,
`(strict) β`-homogeneity, the minimum determinant problem with `β`-rescaling invariance, `g(σ)`, and
the gradient/Jensen characterization of minimizers.

## Main declarations

- `connected_edgeSet_nonempty_iff_vertexSet_nontrivial`,
  `two_le_ncard_vertexSet_of_edgeSet_nonempty`,
  `exists_mem_spanningTreeSets_of_mem_edgeSet`.
- `edgeUsageMatrix`, `treeWeight`, `treeWeightSum`, `laplacianDet`,
  `treeWeight_eq_finprod_rpow_edgeUsageMatrix`, `treeWeightSum_pos`,
  `laplacianDet_eq_card_mul_treeWeightSum`, `laplacianDet_eq_ncard_mul_treeWeightSum`,
  `isHermitian_weightedLaplacian`, `eigenvaluesInc_weightedLaplacian_zero`,
  `eigenvaluesInc_weightedLaplacian_pos`, `laplacianDet_eq_prod_eigenvaluesInc`,
  `eigenvalues₀_weightedLaplacian_last`, `eigenvalues₀_weightedLaplacian_pos`,
  `laplacianDet_eq_prod_eigenvalues₀`, `unbounded_treeWeightSum_of_not_isTree`.
- `IsPosEdgeWeights`, `IsEdgePMF`, `IsPosEdgePMF`, `uniformEdgePMF`,
  `IsTreePMF`, `IsPosTreePMF`, `edgeUsage`, `wustPMF`,
  `sum_edgeUsage_eq_ncard_sub_one`, `isEdgePMF_edgeUsage_div`,
  `isPosTreePMF_wustPMF`, `edgeUsage_wustPMF_eq_mul_effectiveResistance`,
  `IsBetaHomogeneous`, `IsStrictlyBetaHomogeneous`, `IsHomogeneous`,
  `IsStrictlyHomogeneous`.
- `IsBetaNormalized`, `minDetFeasible`, `minDetInf`, `IsMinDetMinimizer`,
  `IsMinDetMinSeq`, `minDetFeasible_div_finsum`, `sInf_treeWeightSum_rpow_eq`,
  `scaleInvObj`, `normalizeEdgeWeights`, `scaleInvObj_smul_pos`,
  `isMinOn_scaleInvObj_iff_edgeUsage_wustPMF`,
  `isMinDetMinimizer_iff_edgeUsage_wustPMF`,
  `IsMinDetMinimizer.isStrictlyBetaHomogeneous`.

## Source correspondence

`main.tex`:
- `\label{sec:introduction}`,
  `\label{eq:min-det-orig}` (263--304): `edgeUsageMatrix`, `treeWeight`, `treeWeightSum`,
  `laplacianDet`, `laplacianDet_eq_card_mul_treeWeightSum`, `laplacianDet_eq_prod_eigenvaluesInc`,
  `unbounded_treeWeightSum_of_not_isTree`.
- `\label{eq:min-det}`, `\label{rem:rescale-beta}` (470--503):
  `IsPosEdgeWeights`, `IsPosEdgePMF`, `IsBetaNormalized`, `minDetFeasible`, `minDetInf`,
  `IsMinDetMinimizer`, `IsMinDetMinSeq`, `minDetFeasible_div_finsum`, `sInf_treeWeightSum_rpow_eq`.
- `\label{sec:random-trees-edges}`,
  `\label{eq:edge-probabilities-sum}` (494--520, 811--815): `IsEdgePMF`, `IsTreePMF`,
  `IsPosTreePMF`, `edgeUsage`, `sum_edgeUsage_eq_ncard_sub_one`, `isEdgePMF_edgeUsage_div`.
- `\label{ssec:wust}`, `\label{eq:beta-eta}`
  (522--545): `wustPMF`, `isPosTreePMF_wustPMF`, `edgeUsage_wustPMF_eq_mul_effectiveResistance`,
  `IsBetaHomogeneous`, `IsStrictlyBetaHomogeneous`, `IsHomogeneous`, `IsStrictlyHomogeneous`.
- `\label{sec:minimizers}`, `\label{lem:necessary-min}` (608--638):
  `scaleInvObj`, `normalizeEdgeWeights`, `scaleInvObj_smul_pos`,
  `isMinOn_scaleInvObj_iff_edgeUsage_wustPMF`, `isMinDetMinimizer_iff_edgeUsage_wustPMF`,
  `IsMinDetMinimizer.isStrictlyBetaHomogeneous`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Graph Matrix Set Topology
open scoped Graph InnerProductSpace

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Connected Loopless Vertex/Edge Cardinality and Spanning-Tree Coverage -/

section ConnectedCard
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- On a connected loopless multigraph, the edge set is nonempty iff `V(G)` is nontrivial. -/
theorem connected_edgeSet_nonempty_iff_vertexSet_nontrivial [G.Loopless] (hG : G.Connected) :
    E(G).Nonempty ↔ V(G).Nontrivial := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu, v, hv, huv⟩ ↦ ?_⟩
  · obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨u, huv.left_mem, v, huv.right_mem, fun h ↦ G.not_isLoopAt e u (h ▸ huv)⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hu hv)
    cases p with | nil => exact (huv rfl).elim | cons _ ha _ => exact ⟨_, ha.edge_mem⟩

/-- Every finite connected loopless multigraph with at least one edge has at least two vertices. -/
theorem two_le_ncard_vertexSet_of_edgeSet_nonempty [Finite V(G)] [G.Loopless]
    (hG : G.Connected) (hE : E(G).Nonempty) : 2 ≤ V(G).ncard := by
  obtain ⟨u, hu, v, hv, huv⟩ := (connected_edgeSet_nonempty_iff_vertexSet_nontrivial hG).mp hE
  have hle := Set.ncard_le_ncard (pair_subset hu hv) (Set.toFinite V(G))
  rwa [Set.ncard_pair huv] at hle

/-- In a finite connected loopless multigraph, every edge belongs to at least one spanning tree. -/
theorem exists_mem_spanningTreeSets_of_mem_edgeSet [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {e : β} (he : e ∈ E(G)) : ∃ γ ∈ G.spanningTreeSets, e ∈ γ := by
  have : Finite E(G.contractEdges {e}) := by
    rw [edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
  have hpos := ((G.contractEdges_connected_iff {e}).mpr hG).spanningTreeCount_pos
  rw [spanningTreeCount_def, Set.ncard_pos (G.contractEdges {e}).finite_spanningTreeSets] at hpos
  obtain ⟨S, hS⟩ := hpos
  rw [G.mem_spanningTreeSets_contractEdges_singleton_iff he (fun x ↦ G.not_isLoopAt e x)] at hS
  exact ⟨insert e S, hS.2, mem_insert e S⟩

end ConnectedCard

/-! ### 2. Edge Usage Matrix, Tree Weights, `det' L_σ`, Kirchhoff & Non-Tree Unboundedness -/

section MatrixTreeAndSpectrum
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma finprod_mem_split_singleton {S : Set β} (hS : S.Finite) {e₀ : β} (he₀ : e₀ ∈ S)
    (f : β → ℝ) : (∏ᶠ e ∈ S, f e) = f e₀ * ∏ e ∈ (hS.sdiff (t := {e₀})).toFinset, f e := by
  have hsplit : S = insert e₀ (S \ {e₀}) := by rw [insert_sdiff_singleton, insert_eq_of_mem he₀]
  conv_lhs => rw [hsplit, finprod_mem_insert f (by simp) (hS.sdiff (t := {e₀})),
    finprod_mem_eq_finite_toFinset_prod _ (hS.sdiff (t := {e₀}))]

/-- The spanning-tree edge usage indicator `𝒩(γ, e)`, equal to `1` if `e ∈ γ` and `0` otherwise. -/
noncomputable def edgeUsageMatrix (_G : Graph α β) (γ : Set β) (e : β) : ℝ :=
  @ite ℝ (e ∈ γ) (Classical.propDecidable _) 1 0
/-- Definitional expansion of `edgeUsageMatrix`. -/
theorem edgeUsageMatrix_def (G : Graph α β) (γ : Set β) (e : β) :
    edgeUsageMatrix G γ e = @ite ℝ (e ∈ γ) (Classical.propDecidable _) 1 0 := rfl
@[simp, grind =] theorem edgeUsageMatrix_of_mem (G : Graph α β) {γ : Set β} {e : β} (he : e ∈ γ) :
    edgeUsageMatrix G γ e = 1 := by simp [edgeUsageMatrix_def, he]
@[simp, grind =] theorem edgeUsageMatrix_of_notMem (G : Graph α β) {γ : Set β} {e : β}
    (he : e ∉ γ) : edgeUsageMatrix G γ e = 0 := by simp [edgeUsageMatrix_def, he]

/-- Every entry of `edgeUsageMatrix` is nonnegative. -/
theorem edgeUsageMatrix_nonneg (G : Graph α β) (γ : Set β) (e : β) :
    0 ≤ edgeUsageMatrix G γ e := by by_cases he : e ∈ γ <;> simp [he]

/-- Every entry of `edgeUsageMatrix` is at most `1`. -/
theorem edgeUsageMatrix_le_one (G : Graph α β) (γ : Set β) (e : β) :
    edgeUsageMatrix G γ e ≤ 1 := by by_cases he : e ∈ γ <;> simp [he]

/-- Multiplicative edge weight `σ[γ] = ∏_{e ∈ γ} σ(e)` of an edge subset `γ`. -/
noncomputable def treeWeight (_G : Graph α β) (σ : β → ℝ) (γ : Set β) : ℝ := ∏ᶠ e ∈ γ, σ e
/-- Definitional expansion of `treeWeight`. -/
theorem treeWeight_def (G : Graph α β) (σ : β → ℝ) (γ : Set β) :
    treeWeight G σ γ = ∏ᶠ e ∈ γ, σ e := rfl
@[simp, grind =] theorem treeWeight_empty (G : Graph α β) (σ : β → ℝ) :
    treeWeight G σ ∅ = 1 := by simp [treeWeight_def]
@[simp, grind =] theorem treeWeight_one (G : Graph α β) (γ : Set β) :
    treeWeight G (fun _ ↦ (1 : ℝ)) γ = 1 := by simp [treeWeight_def]

/-- Tree weights are nonnegative whenever edge weights are nonnegative on `γ`. -/
theorem treeWeight_nonneg {σ : β → ℝ} {γ : Set β} (hσ : ∀ e ∈ γ, 0 ≤ σ e) :
    0 ≤ treeWeight G σ γ := finprod_nonneg fun e ↦ finprod_nonneg (hσ e)

/-- Every subset `γ ⊆ E(G)` has strictly positive `σ`-weight under positive edge weights. -/
theorem treeWeight_pos [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) {γ : Set β}
    (hγ : γ ⊆ E(G)) : 0 < treeWeight G σ γ := by
  have hfin : γ.Finite := (Set.toFinite E(G)).subset hγ
  rw [treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hfin]
  exact Finset.prod_pos fun e he ↦ hσ e (hγ (hfin.mem_toFinset.mp he))

/-- For every spanning tree `γ`, `σ[γ] = ∏_{e ∈ E(G)} σ(e)^{𝒩(γ, e)}`. -/
theorem treeWeight_eq_finprod_rpow_edgeUsageMatrix [Finite E(G)] {σ : β → ℝ} {γ : Set β}
    (hγ : γ ∈ G.spanningTreeSets) :
    treeWeight G σ γ = ∏ᶠ e ∈ E(G), (σ e) ^ (edgeUsageMatrix G γ e) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hTE : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ).1
  have hγfin : γ.Finite := hEfin.subset hTE
  rw [treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin,
    finprod_mem_eq_finite_toFinset_prod _ hEfin,
    ← Finset.prod_subset (fun e he ↦ hEfin.mem_toFinset.mpr (hTE (hγfin.mem_toFinset.mp he)))
      (fun e _ he ↦ by simp [show e ∉ γ from fun h ↦ he (hγfin.mem_toFinset.mpr h)])]
  exact Finset.prod_congr rfl fun e he ↦ by simp [hγfin.mem_toFinset.mp he]

/-- Under positive edge weights, `log σ[γ] = ∑_{e ∈ E(G)} 𝒩(γ, e) log σ(e)` on spanning trees. -/
theorem log_treeWeight_eq_finsum [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e)
    {γ : Set β} (hγ : γ ∈ G.spanningTreeSets) :
    Real.log (treeWeight G σ γ) = ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * Real.log (σ e) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [treeWeight_eq_finprod_rpow_edgeUsageMatrix (G := G) hγ,
    finprod_mem_eq_finite_toFinset_prod _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    Real.log_prod (fun e he ↦ (Real.rpow_pos_of_pos (hσ e (hEfin.mem_toFinset.mp he)) _).ne')]
  exact Finset.sum_congr rfl fun e he ↦ by
    rw [Real.log_rpow (hσ e (hEfin.mem_toFinset.mp he)), mul_comm]

/-- Total weighted spanning-tree sum `∑_{γ ∈ Γ} σ[γ]`. -/
noncomputable def treeWeightSum (G : Graph α β) (σ : β → ℝ) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, treeWeight G σ γ
/-- Definitional expansion of `treeWeightSum`. -/
theorem treeWeightSum_def (G : Graph α β) (σ : β → ℝ) :
    treeWeightSum G σ = ∑ᶠ γ ∈ G.spanningTreeSets, treeWeight G σ γ := rfl

@[simp] theorem treeWeightSum_one (G : Graph α β) [Finite E(G)] :
    treeWeightSum G (fun _ ↦ (1 : ℝ)) = (G.spanningTreeCount : ℝ) := by
  have hfin := G.finite_spanningTreeSets
  rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [treeWeight_one, Finset.sum_const, nsmul_eq_mul, mul_one, spanningTreeCount_def,
    Set.ncard_eq_toFinset_card G.spanningTreeSets hfin]

/-- Total spanning-tree weight is nonnegative whenever edge weights are nonnegative on `E(G)`. -/
theorem treeWeightSum_nonneg {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 ≤ σ e) : 0 ≤ treeWeightSum G σ :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun hγ ↦
    treeWeight_nonneg (G := G) fun e he ↦ hσ e ((mem_spanningTreeSets_iff.mp hγ).1 he)

/-- On a finite-edge connected multigraph with positive weights, `0 < G.treeWeightSum σ`. -/
theorem treeWeightSum_pos [Finite E(G)] (hG : G.Connected) {σ : β → ℝ}
    (hσ : ∀ e ∈ E(G), 0 < σ e) : 0 < treeWeightSum G σ := by
  have hfin := G.finite_spanningTreeSets
  have hpos := hG.spanningTreeCount_pos
  rw [spanningTreeCount_def, Set.ncard_pos hfin] at hpos; obtain ⟨γ₀, hγ₀⟩ := hpos
  rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine lt_of_lt_of_le (treeWeight_pos (G := G) hσ (mem_spanningTreeSets_iff.mp hγ₀).1) ?_
  exact Finset.single_le_sum (fun γ hγ ↦
      (treeWeight_pos (G := G) hσ (mem_spanningTreeSets_iff.mp (hfin.mem_toFinset.mp hγ)).1).le)
    (hfin.mem_toFinset.mpr hγ₀)

/-- Scaling all edge weights by `c : ℝ` scales each spanning-tree weight by `c ^ (|V(G)| - 1)`. -/
theorem treeWeight_mul_const [Finite V(G)] [Finite E(G)] (c : ℝ) (σ : β → ℝ) {γ : Set β}
    (hγ : γ ∈ G.spanningTreeSets) :
    treeWeight G (fun e ↦ c * σ e) γ = c ^ (V(G).ncard - 1) * treeWeight G σ γ := by
  obtain ⟨hTE, -, hcard⟩ := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hγ
  have hγfin : γ.Finite := (Set.toFinite E(G)).subset hTE
  rw [treeWeight_def, treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin,
    finprod_mem_eq_finite_toFinset_prod _ hγfin, Finset.prod_mul_distrib, Finset.prod_const,
    ← Set.ncard_eq_toFinset_card γ hγfin, show γ.ncard = V(G).ncard - 1 by omega]

/-- Scaling all edge weights by `c : ℝ` scales `treeWeightSum` by `c ^ (|V(G)| - 1)`. -/
theorem treeWeightSum_mul_const [Finite V(G)] [Finite E(G)] (c : ℝ) (σ : β → ℝ) :
    treeWeightSum G (fun e ↦ c * σ e) = c ^ (V(G).ncard - 1) * treeWeightSum G σ := by
  have hfin := G.finite_spanningTreeSets
  rw [treeWeightSum_def, treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ hγ ↦ treeWeight_mul_const (G := G) c σ (hfin.mem_toFinset.mp hγ)

/-- Real-exponent homogeneity of degree `|V(G)| - 1` of `treeWeightSum` on connected multigraphs. -/
theorem treeWeightSum_mul_rpow [Finite V(G)] [Finite E(G)] (hG : G.Connected) (c : ℝ) (σ : β → ℝ) :
    treeWeightSum G (fun e ↦ c * σ e) = c ^ ((V(G).ncard : ℝ) - 1) * treeWeightSum G σ := by
  have hv : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  rw [treeWeightSum_mul_const (G := G) c σ, ← Real.rpow_natCast c (V(G).ncard - 1),
    Nat.cast_sub hv, Nat.cast_one]

/-- The shifted Laplacian determinant `det' L_σ = det(L_σ + |V(G)|⁻¹ J)`. -/
noncomputable def laplacianDet (G : Graph α β) [Fintype V(G)] (σ : β → ℝ) : ℝ :=
  @Matrix.det V(G) (Classical.decEq V(G)) _ ℝ _
    (G.weightedLaplacian σ + (Fintype.card V(G) : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V(G))
/-- Definitional expansion of `laplacianDet`. -/
theorem laplacianDet_def (G : Graph α β) [Fintype V(G)] (σ : β → ℝ) :
    laplacianDet G σ = @Matrix.det V(G) (Classical.decEq V(G)) _ ℝ _
      (G.weightedLaplacian σ +
        (Fintype.card V(G) : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V(G)) := rfl

/-- Under `[DecidableEq α]`, `G.laplacianDet σ` coincides with `(L_σ + |V|⁻¹ J).det`. -/
theorem laplacianDet_eq_det (G : Graph α β) [DecidableEq α] [Fintype V(G)] (σ : β → ℝ) :
    laplacianDet G σ = (G.weightedLaplacian σ +
      (Fintype.card V(G) : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix V(G)).det := by
  rw [laplacianDet_def]; congr!

private lemma sum_weightedLaplacian_row [Fintype V(G)] [Finite E(G)] (σ : β → ℝ) (x : V(G)) :
    ∑ y : V(G), G.weightedLaplacian σ x y = 0 := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), G.weightedLaplacian_apply_self σ x,
    finsum_mem_eq_finite_toFinset_sum _ hEfin]
  have hsum : ∑ y ∈ Finset.univ.erase x, G.weightedLaplacian σ x y =
      -(∑ e ∈ hEfin.toFinset, ∑ y ∈ Finset.univ.erase x,
          @ite ℝ (G.IsLink e x.1 y.1) (Classical.propDecidable _) (σ e) 0) := by
    rw [← Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [G.weightedLaplacian_apply_of_ne σ (Finset.mem_erase.mp hy).1.symm,
        finsum_mem_eq_finite_toFinset_sum _ hEfin]
  rw [hsum, add_neg_eq_zero]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hnl : G.IsNonloopAt e x.1
  · obtain ⟨w, hwx, hxw⟩ := hnl; have hnl' : G.IsNonloopAt e x.1 := ⟨w, hwx, hxw⟩
    simp only [hnl', ↓reduceIte]
    rw [Finset.sum_eq_single ⟨w, hxw.right_mem⟩ (fun y _ hyw ↦ by
        simp [show ¬ G.IsLink e x.1 y.1 from
          fun hlk ↦ hyw (Subtype.ext (hxw.right_unique hlk).symm)])
      (fun h ↦ (h (Finset.mem_erase.mpr
        ⟨fun h' ↦ hwx (congrArg Subtype.val h'), Finset.mem_univ _⟩)).elim)]; simp [hxw]
  · simp only [hnl, ↓reduceIte]; symm
    exact Finset.sum_eq_zero fun y hy ↦ by simp [show ¬ G.IsLink e x.1 y.1 from
      fun hlk ↦ hnl ⟨y.1, fun h ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h), hlk⟩]

/-- **Kirchhoff's weighted matrix--tree theorem for `det' L_σ`.** For any finite multigraph `G` with
a nonempty vertex set and any edge weights `σ : β → ℝ`,
`det(L_σ + |V(G)|⁻¹ J) = |V(G)| * ∑_{γ ∈ Γ} σ[γ]`. -/
theorem laplacianDet_eq_card_mul_treeWeightSum (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    [Nonempty V(G)] (σ : β → ℝ) :
    laplacianDet G σ = (Fintype.card V(G) : ℝ) * treeWeightSum G σ := by
  classical
  rw [laplacianDet_eq_det G σ]; obtain ⟨v₀⟩ := ‹Nonempty V(G)›
  set n : ℝ := (Fintype.card V(G) : ℝ)
  have hn_ne : n ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  let m := Fintype.card {x : V(G) // x ≠ v₀}
  have hm_card : m + 1 = Fintype.card V(G) := by
    have hpos : 0 < Fintype.card V(G) := Fintype.card_pos
    have hm : m = (Finset.univ.erase v₀).card := by
      dsimp only [m]; rw [Fintype.card_subtype]; congr 1; ext x; simp [Finset.mem_erase]
    rw [hm, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
  have hn_eq : n = (m : ℝ) + 1 := by
    change (Fintype.card V(G) : ℝ) = (m : ℝ) + 1; exact_mod_cast hm_card.symm
  let e' : Fin m ≃ {x : V(G) // x ≠ v₀} := (Fintype.equivFin {x : V(G) // x ≠ v₀}).symm
  let e : Fin (m + 1) ≃ V(G) :=
    ⟨Fin.cases v₀ fun i ↦ (e' i).1, fun x ↦ if hx : x = v₀ then 0 else (e'.symm ⟨x, hx⟩).succ,
     fun i ↦ Fin.cases (by simp) (fun j ↦ by simp [(e' j).2]) i,
     fun x ↦ by by_cases hx : x = v₀ <;> simp [hx]⟩
  let A := (G.weightedLaplacian σ + n⁻¹ • ElectricalNetwork.allOnesMatrix V(G)).submatrix e e
  rw [← Matrix.det_submatrix_equiv_self e]; change A.det = n * treeWeightSum G σ
  let U := Matrix.of fun i j : Fin (m + 1) ↦ if i = j then (1 : ℝ) else if j = 0 then 1 else 0
  let W := Matrix.of fun i j : Fin (m + 1) ↦ if i = j then (1 : ℝ) else if j = 0 then -n⁻¹ else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun i j hij ↦ by
      have h := OrderDual.toDual_lt_toDual.mp hij
      simp [U, h.ne, Fin.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h)]]; simp [U]
  have hW_det : W.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular W fun i j hij ↦ by
      have h := OrderDual.toDual_lt_toDual.mp hij
      simp [W, h.ne, Fin.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt h)]]; simp [W]
  have hrowL : ∀ i, ∑ k, G.weightedLaplacian σ (e i) (e k) = 0 :=
    fun i ↦ by rw [e.sum_comp]; exact sum_weightedLaplacian_row (G := G) σ (e i)
  have hcolL : ∀ j, ∑ k, G.weightedLaplacian σ (e k) (e j) = 0 := fun j ↦ by
    rw [Equiv.sum_comp e fun v ↦ G.weightedLaplacian σ v (e j)]
    simp_rw [G.weightedLaplacian_symm σ _ (e j)]; exact sum_weightedLaplacian_row (G := G) σ (e j)
  have hA : ∀ i j, A i j = G.weightedLaplacian σ (e i) (e j) + n⁻¹ :=
    fun i j ↦ by simp [A, ElectricalNetwork.allOnesMatrix_apply]
  have hAU : ∀ i j, (A * U) i j = if j = 0 then 1 else G.weightedLaplacian σ (e i) (e j) + n⁻¹ :=
    fun i j ↦ by
      rw [Matrix.mul_apply]; by_cases hj0 : j = 0
      · subst hj0; have hU0 : ∀ k, U k 0 = 1 := fun k ↦ by by_cases hk : k = 0 <;> simp [U, hk]
        simp only [↓reduceIte, hU0, mul_one, hA, Finset.sum_add_distrib, hrowL i, zero_add,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [← hn_eq, mul_inv_cancel₀ hn_ne]
      · simp only [hj0, ↓reduceIte]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [U, hkj, hj0]) (by simp)]; simp [U, hA]
  let B := Uᵀ * (A * U)
  have hB : ∀ i j, B i j = if i = 0 then (if j = 0 then n else 1)
      else (if j = 0 then 1 else G.weightedLaplacian σ (e i) (e j) + n⁻¹) := fun i j ↦ by
    change (Uᵀ * (A * U)) i j = _; rw [Matrix.mul_apply]; by_cases hi0 : i = 0
    · subst hi0; have hUt0 : ∀ k, Uᵀ 0 k = 1 := fun k ↦ by
        simp only [Matrix.transpose_apply]; by_cases hk : k = 0 <;> simp [U, hk]
      simp only [↓reduceIte, hUt0, one_mul, hAU]; by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]; push_cast; exact hn_eq.symm
      · simp only [hj0, ↓reduceIte, Finset.sum_add_distrib, hcolL j, zero_add, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [← hn_eq, mul_inv_cancel₀ hn_ne]
    · simp only [hi0, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Matrix.transpose_apply, U, hki, hi0])
        (by simp)]; simp [Matrix.transpose_apply, U, hAU]
  let C := W * B
  have hWB : ∀ (r : Fin m) j, C r.succ j = -n⁻¹ * B 0 j + B r.succ j := fun r j ↦ by
    change (W * B) r.succ j = _
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0),
      Finset.sum_eq_single r.succ (fun k hk hkr ↦ by simp [W, hkr.symm, (Finset.mem_erase.mp hk).1])
      (fun h ↦ (h (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero r, Finset.mem_univ _⟩)).elim)]
    simp [W, Fin.succ_ne_zero r]
  have hC0 : C 0 0 = n := by
    change (W * B) 0 0 = n; rw [Matrix.mul_apply, Finset.sum_eq_single 0
      (fun k _ hk0 ↦ by simp [W, hk0, hk0.symm]) (by simp)]; simp [W, hB]
  have hC_sub : C.submatrix Fin.succ Fin.succ = (G.reducedLaplacian σ v₀).submatrix e' e' := by
    ext r s; simp [Matrix.submatrix_apply, reducedLaplacian_apply, hWB r s.succ,
      Fin.succ_ne_zero r, Fin.succ_ne_zero s, hB, e]
  have hdet_eq : C.det = A.det := by
    dsimp only [C, B]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hW_det, hU_det]; ring
  rw [← hdet_eq, Matrix.det_succ_column_zero C, Finset.sum_eq_single 0 (fun i _ hi0 ↦ by
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    simp [hWB r 0, Fin.succ_ne_zero r, hB, inv_mul_cancel₀ hn_ne]) (by simp)]
  simp only [Fin.val_zero, pow_zero, one_mul, hC0, Fin.succAbove_zero, hC_sub,
    Matrix.det_submatrix_equiv_self e', G.det_reducedLaplacian_eq_finsum_finprod σ v₀,
    treeWeightSum_def, treeWeight_def]

/-- `Set.ncard` form of Kirchhoff's matrix--tree theorem on a connected finite multigraph. -/
theorem laplacianDet_eq_ncard_mul_treeWeightSum (hG : G.Connected) [Fintype V(G)] [Finite E(G)]
    (σ : β → ℝ) : laplacianDet G σ = (V(G).ncard : ℝ) * treeWeightSum G σ := by
  have : Nonempty V(G) := hG.nonempty.to_subtype
  rw [laplacianDet_eq_card_mul_treeWeightSum G σ, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

/-- The real weighted Laplacian matrix `G.weightedLaplacian σ` is symmetric (Hermitian). -/
theorem isHermitian_weightedLaplacian (G : Graph α β) (σ : β → ℝ) :
    (G.weightedLaplacian σ).IsHermitian := by
  ext x y; simp [Matrix.conjTranspose_apply, G.weightedLaplacian_symm σ y x]

private lemma weightedLaplacian_eq_resistorNetwork_laplacianMatrix [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 ≤ σ e) :
    G.weightedLaplacian σ = (G.resistorNetwork σ hσ).laplacianMatrix := by
  apply Matrix.mulVec_injective; funext φ x
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent,
    G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian σ hσ φ x]

private lemma psd_and_card_nonzero_eigs [DecidableEq α] [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) :
    (G.weightedLaplacian σ).PosSemidef ∧
      Fintype.card {j : V(G) // (isHermitian_weightedLaplacian G σ).eigenvalues j ≠ 0} =
        Fintype.card V(G) - 1 := by
  let hσ_nn : ∀ e ∈ E(G), 0 ≤ σ e := fun e he ↦ (hσ e he).le
  have hL := weightedLaplacian_eq_resistorNetwork_laplacianMatrix (G := G) hσ_nn
  refine ⟨hL ▸ (G.resistorNetwork σ hσ_nn).posSemidef_laplacianMatrix, ?_⟩
  rw [← (isHermitian_weightedLaplacian G σ).rank_eq_card_non_zero_eigs, hL]
  exact (G.resistorNetwork σ hσ_nn).rank_laplacianMatrix_of_connected
    ((G.resistorNetwork_connected_iff_of_pos σ hσ).mpr hG)

/-- For positive edge weights on a finite connected multigraph, the smallest ascending eigenvalue
of `G.weightedLaplacian σ` is `0`. -/
theorem eigenvaluesInc_weightedLaplacian_zero (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) :
    (isHermitian_weightedLaplacian G σ).eigenvaluesInc
      ⟨0, Fintype.card_pos_iff.mpr hG.nonempty.to_subtype⟩ = 0 := by
  have h0 : 0 < Fintype.card V(G) := Fintype.card_pos_iff.mpr hG.nonempty.to_subtype
  obtain ⟨hpsd, hcard_rk⟩ := psd_and_card_nonzero_eigs (G := G) hG hσ
  have hH := isHermitian_weightedLaplacian G σ; by_contra hne
  have hpos : 0 < hH.eigenvaluesInc ⟨0, h0⟩ :=
    lt_of_le_of_ne (hpsd.eigenvaluesInc_nonneg ⟨0, h0⟩) (Ne.symm hne)
  have hall_pos : ∀ j : V(G), hH.eigenvalues j ≠ 0 := fun j ↦ by
    let idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))).symm j
    change hH.eigenvalues₀ idx ≠ 0; rw [← hH.eigenvaluesInc_rev_eq_eigenvalues₀]
    exact (lt_of_lt_of_le hpos (hH.eigenvaluesInc_mono
      (show (⟨0, h0⟩ : Fin (Fintype.card V(G))) ≤ idx.rev from Nat.zero_le _))).ne'
  rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun j _ ↦ hall_pos j),
    Finset.card_univ] at hcard_rk; omega

/-- For positive edge weights on a finite connected multigraph, the remaining `|V(G)| - 1`
ascending eigenvalues of `G.weightedLaplacian σ` are strictly positive. -/
theorem eigenvaluesInc_weightedLaplacian_pos (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e)
    (i : Fin (Fintype.card V(G) - 1)) :
    0 < (isHermitian_weightedLaplacian G σ).eigenvaluesInc ⟨i.1 + 1, by omega⟩ := by
  have hi_lt := i.2; obtain ⟨hpsd, hcard_rk⟩ := psd_and_card_nonzero_eigs (G := G) hG hσ
  have hH := isHermitian_weightedLaplacian G σ; have hk : 0 < Fintype.card V(G) := by omega
  let r0 : Fin (Fintype.card V(G)) := ⟨0, hk⟩
  let r1 : Fin (Fintype.card V(G)) := ⟨i.1 + 1, by omega⟩
  by_contra hnotpos
  have hr1_zero : hH.eigenvaluesInc r1 = 0 :=
    le_antisymm (not_lt.mp hnotpos) (hpsd.eigenvaluesInc_nonneg r1)
  have hr0_zero : hH.eigenvaluesInc r0 = 0 :=
    eigenvaluesInc_weightedLaplacian_zero hG hσ
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))
  let v0 : V(G) := eqv r0.rev; let v1 : V(G) := eqv r1.rev
  have hv_ne : v0 ≠ v1 := fun h ↦
    Nat.succ_ne_zero i.1 (congrArg Fin.val (Fin.rev_injective (eqv.injective h))).symm
  have hv0_eig : hH.eigenvalues v0 = 0 := by
    change hH.eigenvalues₀ (eqv.symm (eqv r0.rev)) = 0
    rw [eqv.symm_apply_apply, ← hH.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev, hr0_zero]
  have hv1_eig : hH.eigenvalues v1 = 0 := by
    change hH.eigenvalues₀ (eqv.symm (eqv r1.rev)) = 0
    rw [eqv.symm_apply_apply, ← hH.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev, hr1_zero]
  have hsub : Finset.univ.filter (fun j ↦ hH.eigenvalues j ≠ 0) ⊆
      (Finset.univ.erase v0).erase v1 := fun j hj ↦ by
    have hj_ne := (Finset.mem_filter.mp hj).2
    exact Finset.mem_erase.mpr ⟨fun h ↦ hj_ne (h ▸ hv1_eig),
      Finset.mem_erase.mpr ⟨fun h ↦ hj_ne (h ▸ hv0_eig), Finset.mem_univ j⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv_ne.symm, Finset.mem_univ v1⟩),
    Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, ← Fintype.card_subtype,
    hcard_rk] at hle; omega

/-- For positive edge weights on a finite connected multigraph, the last (smallest) antitone
eigenvalue `eigenvalues₀` of `G.weightedLaplacian σ` is `0`. -/
theorem eigenvalues₀_weightedLaplacian_last (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) :
    (isHermitian_weightedLaplacian G σ).eigenvalues₀
      ⟨Fintype.card V(G) - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hG.nonempty.to_subtype)
        Nat.one_pos⟩ = 0 := by
  have h0 : 0 < Fintype.card V(G) := Fintype.card_pos_iff.mpr hG.nonempty.to_subtype
  rw [← (isHermitian_weightedLaplacian G σ).eigenvaluesInc_rev_eq_eigenvalues₀]
  have hrev : (⟨Fintype.card V(G) - 1, by omega⟩ : Fin (Fintype.card V(G))).rev = ⟨0, h0⟩ := by
    ext; simp only [Fin.rev]; omega
  rw [hrev]; exact eigenvaluesInc_weightedLaplacian_zero hG hσ

/-- For positive edge weights on a finite connected multigraph, the first `|V(G)| - 1` antitone
eigenvalues `eigenvalues₀` of `G.weightedLaplacian σ` are strictly positive. -/
theorem eigenvalues₀_weightedLaplacian_pos (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e)
    (i : Fin (Fintype.card V(G) - 1)) :
    0 < (isHermitian_weightedLaplacian G σ).eigenvalues₀ ⟨i.1, by omega⟩ := by
  have hi_lt := i.2; rw [← (isHermitian_weightedLaplacian G σ).eigenvaluesInc_rev_eq_eigenvalues₀]
  let j : Fin (Fintype.card V(G) - 1) := i.rev
  have hrev : (⟨i.1, by omega⟩ : Fin (Fintype.card V(G))).rev = ⟨j.1 + 1, by omega⟩ := by
    ext; simp only [j, Fin.rev]; omega
  rw [hrev]; exact eigenvaluesInc_weightedLaplacian_pos hG hσ j

/-- **Spectral product identity for `det' L_σ` (antitone `eigenvalues₀` indexing).** On a finite
connected multigraph with positive edge weights, `det' L_σ` equals the product of the `|V(G)| - 1`
positive eigenvalues of `L_σ`. -/
theorem laplacianDet_eq_prod_eigenvalues₀ (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) :
    laplacianDet G σ = ∏ i : Fin (Fintype.card V(G) - 1),
      (isHermitian_weightedLaplacian G σ).eigenvalues₀ ⟨i.1, by omega⟩ := by
  let hσ_nn : ∀ e ∈ E(G), 0 ≤ σ e := fun e he ↦ (hσ e he).le
  let N := G.resistorNetwork σ hσ_nn
  have hconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos σ hσ).mpr hG
  have hL_eq := weightedLaplacian_eq_resistorNetwork_laplacianMatrix (G := G) hσ_nn
  have hH := isHermitian_weightedLaplacian G σ
  have hk : 0 < Fintype.card V(G) := Fintype.card_pos_iff.mpr hG.nonempty.to_subtype
  set n : ℝ := (Fintype.card V(G) : ℝ); have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let J := ElectricalNetwork.allOnesMatrix V(G)
  let M := G.weightedLaplacian σ + n⁻¹ • J; let b := hH.eigenvectorBasis
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(G)))
  let r_last : Fin (Fintype.card V(G)) := ⟨Fintype.card V(G) - 1, by omega⟩
  let v_last : V(G) := eqv r_last
  let μ : V(G) → ℝ := fun w ↦ if w = v_last then 1 else hH.eigenvalues w
  have heig_eq : ∀ r, hH.eigenvalues (eqv r) = hH.eigenvalues₀ r := fun r ↦ by
    change hH.eigenvalues₀ (eqv.symm (eqv r)) = _; rw [eqv.symm_apply_apply]
  have hMb : ∀ w : V(G), M.toEuclideanLin (b w) = μ w • b w := fun w ↦ by
    ext v; simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, M,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply]
    by_cases hw : w = v_last
    · subst hw
      have heig0 : hH.eigenvalues v_last = 0 := by
        rw [heig_eq r_last]; exact eigenvalues₀_weightedLaplacian_last hG hσ
      have hL0 : N.laplacianMatrix *ᵥ ⇑(b v_last) = 0 := by
        rw [← hL_eq, hH.mulVec_eigenvectorBasis v_last, heig0, zero_smul]
      obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn _).mp hL0
      have hLbr : (G.weightedLaplacian σ *ᵥ ⇑(b v_last)) v = 0 := by rw [hL_eq, hL0]; rfl
      have hJbr : (J *ᵥ ⇑(b v_last)) v = n * c := by
        rw [ElectricalNetwork.allOnesMatrix_mulVec]
        simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      simp only [μ, ↓reduceIte, hLbr, hJbr, hc v, zero_add, one_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_ne]
    · have hr_ne : eqv.symm w ≠ r_last := fun h ↦ hw (by rw [← eqv.apply_symm_apply w, h])
      have hr2 := (eqv.symm w).2
      have hlt : (eqv.symm w).1 < Fintype.card V(G) - 1 := by
        have : (eqv.symm w).1 ≠ Fintype.card V(G) - 1 := fun h ↦ hr_ne (Fin.ext h); omega
      have hpos := eigenvalues₀_weightedLaplacian_pos hG hσ ⟨(eqv.symm w).1, hlt⟩
      have hJL : J * G.weightedLaplacian σ = 0 := hL_eq ▸ N.allOnes_mul_laplacianMatrix
      have hJbr : (J *ᵥ ⇑(b w)) v = 0 := by
        have h1 := congrFun (congrArg (J *ᵥ ·) (hH.mulVec_eigenvectorBasis w)) v
        rw [Matrix.mulVec_mulVec, hJL, Matrix.zero_mulVec, Pi.zero_apply, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left hpos.ne'
      have hLbr := congrFun (hH.mulVec_eigenvectorBasis w) v
      simp only [Pi.smul_apply, smul_eq_mul] at hLbr
      simp only [b, μ, hw, ↓reduceIte, hLbr, hJbr, mul_zero, add_zero]
  have hmat_diag : LinearMap.toMatrix b.toBasis b.toBasis M.toEuclideanLin = Matrix.diagonal μ := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hMb j, map_smul,
      ← OrthonormalBasis.coe_toBasis, b.toBasis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : j = i <;> [subst hij; skip] <;> simp [*, Ne.symm]
  have hdet_lin : LinearMap.det M.toEuclideanLin = M.det := by
    let bf := (EuclideanSpace.basisFun V(G) ℝ).toBasis
    rw [← LinearMap.det_toMatrix bf M.toEuclideanLin]; congr 1; ext i j
    simp [bf, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      Matrix.toLpLin_apply]
  rw [laplacianDet_eq_det G σ]; change M.det = _
  rw [← hdet_lin, ← LinearMap.det_toMatrix b.toBasis M.toEuclideanLin, hmat_diag,
    Matrix.det_diagonal, ← eqv.prod_comp μ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ r_last)]
  have hlast : μ (eqv r_last) = 1 := by simp only [μ, v_last, ↓reduceIte]
  rw [hlast, one_mul]
  refine Finset.prod_bij (fun i hi ↦ ⟨i.1, by
      have hi2 := i.2
      have hne : i.1 ≠ Fintype.card V(G) - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      omega⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ by
      have hj2 := j.2; exact ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r_last] at this; omega, Finset.mem_univ _⟩,
        rfl⟩)
    (fun i hi ↦ by
      simp only [μ, show eqv i ≠ v_last from fun h ↦ (Finset.mem_erase.mp hi).1 (eqv.injective h),
        ↓reduceIte, heig_eq])

/-- **Spectral product identity for `det' L_σ` (ascending `eigenvaluesInc` indexing).** -/
theorem laplacianDet_eq_prod_eigenvaluesInc (hG : G.Connected) [DecidableEq α] [Fintype V(G)]
    [Finite E(G)] {σ : β → ℝ} (hσ : ∀ e ∈ E(G), 0 < σ e) :
    laplacianDet G σ = ∏ i : Fin (Fintype.card V(G) - 1),
      (isHermitian_weightedLaplacian G σ).eigenvaluesInc ⟨i.1 + 1, by omega⟩ := by
  rw [laplacianDet_eq_prod_eigenvalues₀ hG hσ, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi := i.2; rw [(isHermitian_weightedLaplacian G σ).eigenvaluesInc_def]
  congr 1; ext; simp only [Fin.revPerm_apply, Fin.rev]; omega

/-- **Unboundedness of the Laplacian determinant on non-trees.** If a finite connected loopless
multigraph `G` is not a tree, then for every `B : ℝ` there exist strictly positive edge weights `σ`
with `∏_{e ∈ E(G)} σ(e) = 1` such that `B < ∑_{γ ∈ Γ} σ[γ]`. -/
theorem unbounded_treeWeightSum_of_not_isTree [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hnotTree : ¬ G.IsTree) (B : ℝ) :
    ∃ σ : β → ℝ, (∀ e ∈ E(G), 0 < σ e) ∧ (∏ᶠ e ∈ E(G), σ e = 1) ∧ B < treeWeightSum G σ := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hnot_eq : V(G).ncard ≠ E(G).ncard + 1 := fun h ↦
    hnotTree (isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hG, h⟩)
  have hst_pos := hG.spanningTreeCount_pos
  rw [spanningTreeCount_def, Set.ncard_pos G.finite_spanningTreeSets] at hst_pos
  obtain ⟨γ_any, hγ_any⟩ := hst_pos
  obtain ⟨hTE_any, -, hcard_any⟩ := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hγ_any
  have hVE_le : V(G).ncard ≤ E(G).ncard := by have := Set.ncard_le_ncard hTE_any hEfin; omega
  have hV_pos : 1 ≤ V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  have hE_ne : E(G).Nonempty := (Set.ncard_pos hEfin).mp (by omega)
  have hV2 : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE_ne
  obtain ⟨e₀, he₀⟩ := hE_ne
  obtain ⟨γ₀, hγ₀, he₀_γ⟩ := exists_mem_spanningTreeSets_of_mem_edgeSet hG he₀
  obtain ⟨hγ₀_sub, -, hγ₀_card⟩ := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hγ₀
  let m : ℕ := E(G).ncard - 1; let k : ℕ := V(G).ncard - 2
  have hkm : k + 1 ≤ m := by dsimp only [k, m]; omega
  let A : ℝ := max 2 (|B| + 1); have hA_pos : 0 < A := by positivity
  have hA_ge_one : 1 ≤ A := by dsimp only [A]; linarith [le_max_left 2 (|B| + 1)]
  let σ : β → ℝ := fun e ↦ if e = e₀ then A ^ m else A⁻¹
  have hσ_pos : ∀ e ∈ E(G), 0 < σ e := fun e _ ↦ by dsimp only [σ]; split_ifs <;> positivity
  refine ⟨σ, hσ_pos, ?_, ?_⟩
  · have hSfin := hEfin.sdiff (t := {e₀})
    rw [finprod_mem_split_singleton hEfin he₀ σ, Finset.prod_congr rfl (fun e he ↦ by
        simp [σ, Set.mem_singleton_iff.not.mp (hSfin.mem_toFinset.mp he).2] :
        ∀ e ∈ hSfin.toFinset, σ e = A⁻¹), Finset.prod_const,
      ← Set.ncard_eq_toFinset_card _ hSfin, Set.ncard_sdiff_singleton_of_mem he₀]
    simp only [σ, ↓reduceIte]; change A ^ m * A⁻¹ ^ m = 1
    rw [← mul_pow, mul_inv_cancel₀ hA_pos.ne', one_pow]
  · have hγ₀_fin : γ₀.Finite := hEfin.subset hγ₀_sub; have hSfin := hγ₀_fin.sdiff (t := {e₀})
    have hsdiff_γ : (γ₀ \ {e₀}).ncard = k := by
      rw [Set.ncard_sdiff_singleton_of_mem he₀_γ]; dsimp only [k]; omega
    have htw : treeWeight G σ γ₀ = A ^ (m - k) := by
      rw [treeWeight_def, finprod_mem_split_singleton hγ₀_fin he₀_γ σ,
        Finset.prod_congr rfl (fun e he ↦ by
          simp [σ, Set.mem_singleton_iff.not.mp (hSfin.mem_toFinset.mp he).2] :
          ∀ e ∈ hSfin.toFinset, σ e = A⁻¹), Finset.prod_const,
        ← Set.ncard_eq_toFinset_card _ hSfin, hsdiff_γ]
      simp only [σ, ↓reduceIte]; conv_lhs => rw [show m = (m - k) + k by omega, pow_add]
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hA_pos.ne', one_pow, mul_one]
    have hA_le_pow : A ≤ A ^ (m - k) := by
      simpa only [pow_one] using pow_le_pow_right₀ hA_ge_one (by omega : 1 ≤ m - k)
    have hB_lt_A : B < A := lt_of_le_of_lt (le_abs_self B)
      (lt_of_lt_of_le (by linarith) (le_max_right 2 (|B| + 1)))
    have hfin := G.finite_spanningTreeSets
    have hle_sum : treeWeight G σ γ₀ ≤ treeWeightSum G σ := by
      rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.single_le_sum (fun γ hγ ↦ (treeWeight_pos (G := G) hσ_pos
        (mem_spanningTreeSets_iff.mp (hfin.mem_toFinset.mp hγ)).1).le) (hfin.mem_toFinset.mpr hγ₀)
    linarith

end MatrixTreeAndSpectrum

/-! ### 3. PMFs, Marginal Edge Usage `η_μ`, `UST_σ`, Weighted Kirchhoff & `β`-Homogeneity -/

section PMFAndHomogeneity
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Strictly positive edge weights `σ ∈ ℝ^{E(G)}_{> 0}`. -/
def IsPosEdgeWeights (G : Graph α β) (σ : β → ℝ) : Prop := ∀ e ∈ E(G), 0 < σ e
@[simp, grind =] theorem isPosEdgeWeights_iff (G : Graph α β) (σ : β → ℝ) :
    IsPosEdgeWeights G σ ↔ ∀ e ∈ E(G), 0 < σ e := Iff.rfl

/-- Nonnegativity on `E(G)` from `IsPosEdgeWeights`. -/
theorem IsPosEdgeWeights.nonneg {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) {e : β} (he : e ∈ E(G)) :
    0 ≤ σ e := (hσ e he).le

/-- Probability mass function `βw ∈ 𝒫(E(G))` on the edge set `E(G)`. -/
def IsEdgePMF (G : Graph α β) (βw : β → ℝ) : Prop :=
  (∀ e ∈ E(G), 0 ≤ βw e) ∧ ∑ᶠ e ∈ E(G), βw e = 1
@[simp, grind =] theorem isEdgePMF_iff (G : Graph α β) (βw : β → ℝ) :
    IsEdgePMF G βw ↔ (∀ e ∈ E(G), 0 ≤ βw e) ∧ ∑ᶠ e ∈ E(G), βw e = 1 := Iff.rfl

/-- Strictly positive probability mass function `βw ∈ 𝒫_+(E(G))` on the edge set `E(G)`. -/
def IsPosEdgePMF (G : Graph α β) (βw : β → ℝ) : Prop :=
  (∀ e ∈ E(G), 0 < βw e) ∧ ∑ᶠ e ∈ E(G), βw e = 1
@[simp, grind =] theorem isPosEdgePMF_iff (G : Graph α β) (βw : β → ℝ) :
    IsPosEdgePMF G βw ↔ (∀ e ∈ E(G), 0 < βw e) ∧ ∑ᶠ e ∈ E(G), βw e = 1 := Iff.rfl

/-- Every positive edge PMF is an edge PMF. -/
theorem IsPosEdgePMF.isEdgePMF {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) : IsEdgePMF G βw :=
  ⟨fun e he ↦ (hβ.1 e he).le, hβ.2⟩

/-- Every positive edge PMF has strictly positive weights on `E(G)`. -/
theorem IsPosEdgePMF.isPosEdgeWeights {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    IsPosEdgeWeights G βw := hβ.1

/-- Existence of an edge PMF implies `E(G)` is nonempty. -/
theorem IsEdgePMF.edgeSet_nonempty {βw : β → ℝ} (hβ : IsEdgePMF G βw) : E(G).Nonempty := by
  by_contra h; have hsum := hβ.2
  rw [not_nonempty_iff_eq_empty.mp h, finsum_mem_empty] at hsum; exact zero_ne_one hsum

/-- On a finite connected loopless multigraph, existence of an edge PMF implies `2 ≤ |V(G)|`. -/
theorem IsEdgePMF.two_le_ncard_vertexSet [Finite V(G)] [G.Loopless] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) : 2 ≤ V(G).ncard :=
  two_le_ncard_vertexSet_of_edgeSet_nonempty hG hβ.edgeSet_nonempty

/-- On a finite connected loopless multigraph admitting an edge PMF, `0 < |V(G)| - 1`. -/
theorem IsEdgePMF.ncard_vertexSet_sub_one_pos [Finite V(G)] [G.Loopless] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr (hβ.two_le_ncard_vertexSet hG)
  linarith

/-- The uniform probability mass function `e ↦ |E(G)|⁻¹` on the edges of `G`. -/
noncomputable def uniformEdgePMF (G : Graph α β) : β → ℝ := fun _ ↦ (E(G).ncard : ℝ)⁻¹
/-- Definitional expansion of `uniformEdgePMF`. -/
theorem uniformEdgePMF_def (G : Graph α β) : uniformEdgePMF G = fun _ ↦ (E(G).ncard : ℝ)⁻¹ := rfl
@[simp, grind =] theorem uniformEdgePMF_apply (G : Graph α β) (e : β) :
    uniformEdgePMF G e = (E(G).ncard : ℝ)⁻¹ := rfl

/-- On a finite nonempty edge set, `G.uniformEdgePMF` is a strictly positive edge PMF. -/
theorem isPosEdgePMF_uniformEdgePMF [Finite E(G)] (hE : E(G).Nonempty) :
    IsPosEdgePMF G (uniformEdgePMF G) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hpos : (0 : ℝ) < (E(G).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hEfin).mpr hE)
  refine ⟨fun _ _ ↦ inv_pos.mpr hpos, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]
  simp [← Set.ncard_eq_toFinset_card E(G) hEfin, mul_inv_cancel₀ hpos.ne']

/-- Probability mass function `μ ∈ 𝒫(Γ)` on the set of spanning trees `G.spanningTreeSets`. -/
def IsTreePMF (G : Graph α β) (μ : Set β → ℝ) : Prop :=
  (∀ γ ∈ G.spanningTreeSets, 0 ≤ μ γ) ∧ ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1
@[simp, grind =] theorem isTreePMF_iff (G : Graph α β) (μ : Set β → ℝ) :
    IsTreePMF G μ ↔ (∀ γ ∈ G.spanningTreeSets, 0 ≤ μ γ) ∧ ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1 :=
  Iff.rfl

/-- Strictly positive probability mass function `μ ∈ 𝒫_+(Γ)` on `G.spanningTreeSets`. -/
def IsPosTreePMF (G : Graph α β) (μ : Set β → ℝ) : Prop :=
  (∀ γ ∈ G.spanningTreeSets, 0 < μ γ) ∧ ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1
@[simp, grind =] theorem isPosTreePMF_iff (G : Graph α β) (μ : Set β → ℝ) :
    IsPosTreePMF G μ ↔ (∀ γ ∈ G.spanningTreeSets, 0 < μ γ) ∧ ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1 :=
  Iff.rfl

/-- Every positive spanning-tree PMF is a spanning-tree PMF. -/
theorem IsPosTreePMF.isTreePMF {μ : Set β → ℝ} (hμ : IsPosTreePMF G μ) : IsTreePMF G μ :=
  ⟨fun γ hγ ↦ (hμ.1 γ hγ).le, hμ.2⟩

/-- Any multigraph admitting a spanning-tree PMF is connected. -/
theorem IsTreePMF.connected {μ : Set β → ℝ} (hμ : IsTreePMF G μ) : G.Connected := by
  by_contra hnc; have hsum := hμ.2
  rw [G.spanningTreeSets_eq_empty_of_not_connected hnc, finsum_mem_empty] at hsum
  exact zero_ne_one hsum

/-- Marginal edge usage probability `η_μ(e) = ∑_{γ ∈ Γ} 𝒩(γ, e) μ(γ)` induced by `μ`. -/
noncomputable def edgeUsage (G : Graph α β) (μ : Set β → ℝ) (e : β) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, edgeUsageMatrix G γ e * μ γ
/-- Definitional expansion of `edgeUsage`. -/
theorem edgeUsage_def (G : Graph α β) (μ : Set β → ℝ) (e : β) :
    edgeUsage G μ e = ∑ᶠ γ ∈ G.spanningTreeSets, edgeUsageMatrix G γ e * μ γ := rfl

/-- Marginal edge usage is nonnegative whenever `μ` is nonnegative on `G.spanningTreeSets`. -/
theorem edgeUsage_nonneg {μ : Set β → ℝ} (hμ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ μ γ) (e : β) :
    0 ≤ edgeUsage G μ e :=
  finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦
    mul_nonneg (edgeUsageMatrix_nonneg G γ e) (hμ γ hγ)

/-- For any edge outside `E(G)`, `G.edgeUsage μ e = 0`. -/
theorem edgeUsage_eq_zero_of_notMem_edgeSet (μ : Set β → ℝ) {e : β} (he : e ∉ E(G)) :
    edgeUsage G μ e = 0 := by
  have h0 : ∀ γ : Set β, (∑ᶠ (_ : γ ∈ G.spanningTreeSets), edgeUsageMatrix G γ e * μ γ) = 0 :=
    fun γ ↦ by by_cases hγ : γ ∈ G.spanningTreeSets
      <;> simp [hγ, show γ ∈ G.spanningTreeSets → e ∉ γ from
        fun h1 h2 ↦ he ((mem_spanningTreeSets_iff.mp h1).1 h2)]
  rw [edgeUsage_def, finsum_congr h0, finsum_zero]

/-- **Total edge usage identity.** `∑_{e ∈ E(G)} η_μ(e) = |V(G)| - 1` for any tree PMF `μ`. -/
theorem sum_edgeUsage_eq_ncard_sub_one [Finite V(G)] [Finite E(G)] {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) : ∑ᶠ e ∈ E(G), edgeUsage G μ e = (V(G).ncard : ℝ) - 1 := by
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.sum_congr rfl fun e _ ↦ by
      rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin], Finset.sum_comm]
  have htree_sum : ∀ γ ∈ hΓfin.toFinset,
      ∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ e * μ γ = ((V(G).ncard : ℝ) - 1) * μ γ :=
    fun γ hγ ↦ by
      rw [← Finset.sum_mul]
      obtain ⟨hTE, -, hcard⟩ :=
        G.mem_spanningTreeSets_iff_connected_and_ncard.mp (hΓfin.mem_toFinset.mp hγ)
      have hγfin : γ.Finite := hEfin.subset hTE
      rw [← Finset.sum_subset (fun e he ↦ hEfin.mem_toFinset.mpr (hTE (hγfin.mem_toFinset.mp he)))
        (fun e _ he ↦ by simp [show e ∉ γ from fun h ↦ he (hγfin.mem_toFinset.mpr h)]),
        Finset.sum_congr rfl (fun e he ↦ by simp [hγfin.mem_toFinset.mp he] :
          ∀ e ∈ hγfin.toFinset, edgeUsageMatrix G γ e = 1),
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card γ hγfin]
      have hcast : (γ.ncard : ℝ) + 1 = (V(G).ncard : ℝ) := by exact_mod_cast hcard
      congr 1; linarith
  rw [Finset.sum_congr rfl htree_sum, ← Finset.mul_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ.2, mul_one]

/-- Normalizing `η_μ` by `|V(G)| - 1` yields a valid edge PMF on connected loopless multigraphs. -/
theorem isEdgePMF_edgeUsage_div [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    (hE : E(G).Nonempty) {μ : Set β → ℝ} (hμ : IsTreePMF G μ) :
    IsEdgePMF G (fun e ↦ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)) := by
  have h2 : (2 : ℝ) ≤ (V(G).ncard : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE)
  have hpos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := by linarith
  have hEfin : E(G).Finite := Set.toFinite E(G)
  refine ⟨fun e _ ↦ div_nonneg (edgeUsage_nonneg (G := G) hμ.1 e) hpos.le, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.sum_div,
    ← finsum_mem_eq_finite_toFinset_sum _ hEfin, sum_edgeUsage_eq_ncard_sub_one (G := G) hμ,
    div_self hpos.ne']

/-- Probability mass function `μ_σ` of `UST_σ`: `σ[γ] / ∑_{γ' ∈ Γ} σ[γ']` on `Γ`, `0` outside. -/
noncomputable def wustPMF (G : Graph α β) (σ : β → ℝ) (γ : Set β) : ℝ :=
  @ite ℝ (γ ∈ G.spanningTreeSets) (Classical.propDecidable _)
    (treeWeight G σ γ / treeWeightSum G σ) 0
/-- Definitional expansion of `wustPMF`. -/
theorem wustPMF_def (G : Graph α β) (σ : β → ℝ) (γ : Set β) :
    wustPMF G σ γ = @ite ℝ (γ ∈ G.spanningTreeSets) (Classical.propDecidable _)
      (treeWeight G σ γ / treeWeightSum G σ) 0 := rfl
@[simp, grind =] theorem wustPMF_of_mem (G : Graph α β) (σ : β → ℝ) {γ : Set β}
    (hγ : γ ∈ G.spanningTreeSets) : wustPMF G σ γ = treeWeight G σ γ / treeWeightSum G σ := by
  simp [wustPMF_def, hγ]
@[simp, grind =] theorem wustPMF_of_notMem (G : Graph α β) (σ : β → ℝ) {γ : Set β}
    (hγ : γ ∉ G.spanningTreeSets) : wustPMF G σ γ = 0 := by simp [wustPMF_def, hγ]

/-- On a finite-edge connected multigraph with `σ > 0`, `G.wustPMF σ` is a positive tree PMF. -/
theorem isPosTreePMF_wustPMF [Finite E(G)] (hG : G.Connected) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) : IsPosTreePMF G (wustPMF G σ) := by
  have hsum_pos := treeWeightSum_pos (G := G) hG hσ; have hfin := G.finite_spanningTreeSets
  refine ⟨fun γ hγ ↦ (wustPMF_of_mem G σ hγ) ▸
      div_pos (treeWeight_pos (G := G) hσ (mem_spanningTreeSets_iff.mp hγ).1) hsum_pos, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_congr rfl fun γ hγ ↦ wustPMF_of_mem G σ (hfin.mem_toFinset.mp hγ),
    ← Finset.sum_div, ← finsum_mem_eq_finite_toFinset_sum _ hfin, ← treeWeightSum_def,
    div_self hsum_pos.ne']

/-- Ratio formula for the marginal edge usage of `G.wustPMF σ`. -/
theorem edgeUsage_wustPMF_eq_div [Finite E(G)] (σ : β → ℝ) (e : β) : edgeUsage G (wustPMF G σ) e =
    (∑ᶠ γ ∈ G.spanningTreeSets, edgeUsageMatrix G γ e * treeWeight G σ γ) / treeWeightSum G σ := by
  have hfin := G.finite_spanningTreeSets
  rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_div]
  exact Finset.sum_congr rfl fun γ hγ ↦ by
    rw [wustPMF_of_mem G σ (hfin.mem_toFinset.mp hγ), mul_div_assoc]

/-- **Weighted Kirchhoff resistance--probability identity.** In a finite connected multigraph `G`
with positive edge weights `σ`, the marginal inclusion probability `η_{μ_σ}(e)` of any non-loop edge
`e` linking `u` and `v` equals `σ(e) * R_eff(G, σ; u, v)`. -/
theorem edgeUsage_wustPMF_eq_mul_effectiveResistance (hG : G.Connected) [Fintype V(G)] [Finite E(G)]
    {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) {e : β} {u v : α}
    (he : G.IsLink e u v) (huv : u ≠ v) :
    edgeUsage G (wustPMF G σ) e = σ e * G.effectiveResistance σ (fun f hf ↦ (hσ f hf).le)
      ⟨u, he.left_mem⟩ ⟨v, he.right_mem⟩ := by
  classical
  have hσ_nn : ∀ f ∈ E(G), 0 ≤ σ f := fun f hf ↦ (hσ f hf).le
  let u' : V(G) := ⟨u, he.left_mem⟩; let v' : V(G) := ⟨v, he.right_mem⟩
  have huv' : u' ≠ v' := fun h ↦ huv (congrArg Subtype.val h)
  let u'' : {x : V(G) // x ≠ v'} := ⟨u', huv'⟩
  have hNconn := (G.resistorNetwork_connected_iff_of_pos σ hσ).mpr hG
  obtain ⟨φ, ⟨hφ, hφv⟩, -⟩ :=
    ElectricalNetwork.ResistorNetwork.existsUnique_isUnitPotential_grounded hNconn u' v'
  let M := G.reducedLaplacian σ v'; let φ' : {x : V(G) // x ≠ v'} → ℝ := fun x ↦ φ x.1
  have hMφ : M *ᵥ φ' = Pi.single u'' (1 : ℝ) := by
    ext x
    have hmul : (M *ᵥ φ') x = (G.weightedLaplacian σ *ᵥ φ) x.1 := by
      simp only [M, φ', Matrix.mulVec, dotProduct, reducedLaplacian_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v'), hφv, mul_zero, zero_add]
      exact Finset.sum_nbij (fun y : {z : V(G) // z ≠ v'} ↦ y.1)
        (fun y _ ↦ Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hmul, ← G.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian σ hσ_nn φ x.1, hφ x.1]
    by_cases hxu : x = u'' <;> [subst hxu; skip]
    · simp [u'', ElectricalNetwork.unitDemand_apply_left huv']
    · rw [ElectricalNetwork.unitDemand_apply_of_ne (fun h ↦ hxu (Subtype.ext h)) x.2]; simp [hxu]
  have hadj := congrArg (M.adjugate *ᵥ ·) hMφ
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have hu_eq := congrFun hadj u''
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, col_apply, φ'] at hu_eq
  let σ₀ : β → ℝ := Function.update σ e 0; let M₀ := G.reducedLaplacian σ₀ v'
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hM_upd : M = M₀.updateRow u'' (M₀ u'' + σ e • Pi.single u'' (1 : ℝ)) := by
    ext x y; have hxv : x.1.1 ≠ v := fun h ↦ x.2 (Subtype.ext h)
    have hyv : y.1.1 ≠ v := fun h ↦ y.2 (Subtype.ext h)
    by_cases hxy : x = y
    · subst hxy; by_cases hxu : x = u''
      · subst hxu
        simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          smul_eq_mul, mul_one]
        change G.weightedLaplacian σ u' u' = G.weightedLaplacian σ₀ u' u' + σ e
        rw [G.weightedLaplacian_apply_self σ u', G.weightedLaplacian_apply_self σ₀ u',
          finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
          ← Finset.add_sum_erase _ _ (hEfin.mem_toFinset.mpr he.edge_mem),
          ← Finset.add_sum_erase _ (fun f ↦ @ite ℝ (G.IsNonloopAt f u)
            (Classical.propDecidable _) (σ₀ f) 0) (hEfin.mem_toFinset.mpr he.edge_mem)]
        have hnl_u : G.IsNonloopAt e u := ⟨v, huv.symm, he⟩
        have hrest : ∑ f ∈ hEfin.toFinset.erase e,
            @ite ℝ (G.IsNonloopAt f u) (Classical.propDecidable _) (σ f) 0 =
            ∑ f ∈ hEfin.toFinset.erase e,
              @ite ℝ (G.IsNonloopAt f u) (Classical.propDecidable _) (σ₀ f) 0 :=
          Finset.sum_congr rfl fun f hf ↦ by simp [σ₀, (Finset.mem_erase.mp hf).1]
        simp only [u', hnl_u, ↓reduceIte, σ₀, Function.update_self, zero_add, hrest]; ring
      · rw [Matrix.updateRow_ne hxu]
        change G.weightedLaplacian σ x.1 x.1 = G.weightedLaplacian σ₀ x.1 x.1
        rw [G.weightedLaplacian_apply_self σ x.1, G.weightedLaplacian_apply_self σ₀ x.1,
          finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfe : f = e; · cases hfe; simp [show ¬ G.IsNonloopAt e x.1.1 from fun ⟨w, _, hlk⟩ ↦
          (he.eq_and_eq_or_eq_and_eq hlk).elim (fun h ↦ hxu (Subtype.ext (Subtype.ext h.1.symm)))
            (fun h ↦ hxv h.2.symm)]
        · simp [σ₀, hfe]
    · have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have hsame : M x y = M₀ x y := by
        change G.weightedLaplacian σ x.1 y.1 = G.weightedLaplacian σ₀ x.1 y.1
        rw [G.weightedLaplacian_apply_of_ne σ hxy1, G.weightedLaplacian_apply_of_ne σ₀ hxy1,
          finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin]
        congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfe : f = e; · cases hfe; simp [show ¬ G.IsLink e x.1.1 y.1.1 from fun hlk ↦
          (he.eq_and_eq_or_eq_and_eq hlk).elim (fun h ↦ hyv h.2.symm) (fun h ↦ hxv h.2.symm)]
        · simp [σ₀, hfe]
      by_cases hxu : x = u'' <;> [subst hxu; skip]
      · simp [Matrix.updateRow_self, Pi.single_eq_of_ne (Ne.symm hxy), hsame]
      · rw [Matrix.updateRow_ne hxu, hsame]
  have hdet_split : M.det = M₀.det + σ e * M.adjugate u'' u'' := by
    calc M.det = (M₀.updateRow u'' (M₀ u'' + σ e • Pi.single u'' (1 : ℝ))).det := by rw [← hM_upd]
      _ = M₀.det + σ e * (M₀.updateRow u'' (Pi.single u'' (1 : ℝ))).det := by
          rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
      _ = M₀.det + σ e * M.adjugate u'' u'' := by
          rw [show M₀.updateRow u'' (Pi.single u'' (1 : ℝ)) =
            M.updateRow u'' (Pi.single u'' (1 : ℝ)) by rw [hM_upd, Matrix.updateRow_idem],
            Matrix.adjugate_apply]
  have hM_det : M.det = treeWeightSum G σ := G.det_reducedLaplacian_eq_finsum_finprod σ v'
  have hΓfin := G.finite_spanningTreeSets
  have hdiff : M.det - M₀.det =
      ∑ᶠ γ ∈ G.spanningTreeSets, edgeUsageMatrix G γ e * treeWeight G σ γ := by
    rw [hM_det, treeWeightSum_def, G.det_reducedLaplacian_eq_finsum_finprod σ₀ v',
      finsum_mem_eq_finite_toFinset_sum _ hΓfin, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
      finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγfin : γ.Finite :=
      hEfin.subset (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1
    by_cases heγ : e ∈ γ
    · rw [finprod_mem_eq_finite_toFinset_prod _ hγfin,
        Finset.prod_eq_zero (hγfin.mem_toFinset.mpr heγ) (by simp [σ₀])]; simp [heγ]
    · have hprodeq : (∏ᶠ f ∈ γ, σ₀ f) = treeWeight G σ γ := by
        rw [treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin,
          finprod_mem_eq_finite_toFinset_prod _ hγfin]
        exact Finset.prod_congr rfl fun f hf ↦ by
          simp [σ₀, show f ≠ e from fun h ↦ heγ (h ▸ hγfin.mem_toFinset.mp hf)]
      simp [heγ, hprodeq]
  have hsum_pos : 0 < treeWeightSum G σ := treeWeightSum_pos (G := G) hG hσ
  rw [edgeUsage_wustPMF_eq_div (G := G) σ e, ← hdiff, effectiveResistance_def,
    ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ, hφv, sub_zero]
  rw [← hu_eq] at hdet_split; rw [hM_det] at hdet_split ⊢
  exact (div_eq_iff hsum_pos.ne').mpr (by linarith)

/-- A multigraph `G` is `β`-homogeneous if `β` is an edge PMF and some spanning-tree PMF `μ`
satisfies `η_μ(e) / (|V(G)| - 1) = β(e)` for all `e ∈ E(G)`. -/
def IsBetaHomogeneous (G : Graph α β) (βw : β → ℝ) : Prop :=
  IsEdgePMF G βw ∧ ∃ μ, IsTreePMF G μ ∧ ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e
@[simp, grind =] theorem isBetaHomogeneous_iff (G : Graph α β) (βw : β → ℝ) :
    IsBetaHomogeneous G βw ↔ IsEdgePMF G βw ∧
      ∃ μ, IsTreePMF G μ ∧ ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e := Iff.rfl

/-- A multigraph `G` is strictly `β`-homogeneous if `β` is an edge PMF and some `UST_σ` PMF
(`σ > 0`) satisfies `η_{μ_σ}(e) / (|V(G)| - 1) = β(e)` for all `e ∈ E(G)`. -/
def IsStrictlyBetaHomogeneous (G : Graph α β) (βw : β → ℝ) : Prop :=
  IsEdgePMF G βw ∧ ∃ σ, IsPosEdgeWeights G σ ∧
    ∀ e ∈ E(G), edgeUsage G (wustPMF G σ) e / ((V(G).ncard : ℝ) - 1) = βw e
@[simp, grind =] theorem isStrictlyBetaHomogeneous_iff (G : Graph α β) (βw : β → ℝ) :
    IsStrictlyBetaHomogeneous G βw ↔ IsEdgePMF G βw ∧ ∃ σ, IsPosEdgeWeights G σ ∧
      ∀ e ∈ E(G), edgeUsage G (wustPMF G σ) e / ((V(G).ncard : ℝ) - 1) = βw e := Iff.rfl

/-- Unweighted homogeneity: `G` is `β`-homogeneous with respect to `G.uniformEdgePMF`. -/
def IsHomogeneous (G : Graph α β) : Prop := IsBetaHomogeneous G (uniformEdgePMF G)
@[simp, grind =] theorem isHomogeneous_iff (G : Graph α β) :
    IsHomogeneous G ↔ IsBetaHomogeneous G (uniformEdgePMF G) := Iff.rfl

/-- Unweighted strict homogeneity: `G` is strictly `β`-homogeneous for `G.uniformEdgePMF`. -/
def IsStrictlyHomogeneous (G : Graph α β) : Prop := IsStrictlyBetaHomogeneous G (uniformEdgePMF G)
@[simp, grind =] theorem isStrictlyHomogeneous_iff (G : Graph α β) :
    IsStrictlyHomogeneous G ↔ IsStrictlyBetaHomogeneous G (uniformEdgePMF G) := Iff.rfl

/-- On a finite-edge connected multigraph, strict `β`-homogeneity implies `β`-homogeneity. -/
theorem IsStrictlyBetaHomogeneous.isBetaHomogeneous [Finite E(G)] (hG : G.Connected)
    {βw : β → ℝ} (h : IsStrictlyBetaHomogeneous G βw) : IsBetaHomogeneous G βw :=
  let ⟨hβ, σ, hσ, heq⟩ := h; ⟨hβ, wustPMF G σ, (isPosTreePMF_wustPMF (G := G) hG hσ).isTreePMF, heq⟩

/-- On a finite-edge connected multigraph, strict homogeneity implies homogeneity. -/
theorem IsStrictlyHomogeneous.isHomogeneous [Finite E(G)] (hG : G.Connected)
    (h : IsStrictlyHomogeneous G) : IsHomogeneous G :=
  IsStrictlyBetaHomogeneous.isBetaHomogeneous hG h

end PMFAndHomogeneity

/-! ### 4. Parameterized Minimum Determinant Problem, `β`-Rescaling, `g(σ)`, and Optimality -/

section MinDetAndMinimizers
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Normalization constraint `∏_{e ∈ E(G)} σ(e)^{β(e)} = 1`. -/
def IsBetaNormalized (G : Graph α β) (βw σ : β → ℝ) : Prop := ∏ᶠ e ∈ E(G), (σ e) ^ (βw e) = 1
@[simp, grind =] theorem isBetaNormalized_iff (G : Graph α β) (βw σ : β → ℝ) :
    IsBetaNormalized G βw σ ↔ ∏ᶠ e ∈ E(G), (σ e) ^ (βw e) = 1 := Iff.rfl

/-- For positive edge weights on a finite-edge multigraph, `∏_{e ∈ E(G)} σ(e)^{β(e)} = 1` holds iff
`∑_{e ∈ E(G)} β(e) log σ(e) = 0`. -/
theorem isBetaNormalized_iff_finsum_mul_log_eq_zero [Finite E(G)] {βw σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) :
    IsBetaNormalized G βw σ ↔ ∑ᶠ e ∈ E(G), βw e * Real.log (σ e) = 0 := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [isBetaNormalized_iff, finprod_mem_eq_finite_toFinset_prod _ hEfin,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.prod_congr rfl fun e he ↦ by
      rw [Real.rpow_def_of_pos (hσ e (hEfin.mem_toFinset.mp he)), mul_comm],
    ← Real.exp_sum, Real.exp_eq_one_iff]

/-- Feasible set `{σ | σ > 0 on E(G) ∧ ∏_{e ∈ E(G)} σ(e)^{β(e)} = 1}` of the minimum determinant
problem. -/
def minDetFeasible (G : Graph α β) (βw : β → ℝ) : Set (β → ℝ) :=
  {σ | IsPosEdgeWeights G σ ∧ IsBetaNormalized G βw σ}
@[simp, grind =] theorem mem_minDetFeasible_iff (G : Graph α β) (βw σ : β → ℝ) :
    σ ∈ minDetFeasible G βw ↔ IsPosEdgeWeights G σ ∧ IsBetaNormalized G βw σ := Iff.rfl

/-- Constant unit edge weights `e ↦ 1` always belong to `G.minDetFeasible βw`. -/
theorem one_mem_minDetFeasible (G : Graph α β) (βw : β → ℝ) :
    (fun _ ↦ (1 : ℝ)) ∈ minDetFeasible G βw := ⟨fun _ _ ↦ one_pos, by simp [IsBetaNormalized]⟩

/-- The feasible set `G.minDetFeasible βw` is always nonempty. -/
theorem minDetFeasible_nonempty (G : Graph α β) (βw : β → ℝ) :
    (minDetFeasible G βw).Nonempty := ⟨fun _ ↦ 1, one_mem_minDetFeasible G βw⟩

/-- `G.treeWeightSum` is bounded from below (by `0`) on `G.minDetFeasible βw`. -/
theorem bddBelow_image_treeWeightSum_minDetFeasible (G : Graph α β) (βw : β → ℝ) :
    BddBelow (treeWeightSum G '' (minDetFeasible G) βw) :=
  ⟨0, by rintro y ⟨σ, hσ, rfl⟩; exact treeWeightSum_nonneg (G := G) fun e he ↦ (hσ.1 e he).le⟩

/-- Optimal value `inf {∑_{γ ∈ Γ} σ[γ] : σ ∈ minDetFeasible βw}`. -/
noncomputable def minDetInf (G : Graph α β) (βw : β → ℝ) : ℝ :=
  sInf (treeWeightSum G '' (minDetFeasible G) βw)
/-- Definitional expansion of `minDetInf`. -/
theorem minDetInf_def (G : Graph α β) (βw : β → ℝ) :
    minDetInf G βw = sInf (treeWeightSum G '' (minDetFeasible G) βw) := rfl

/-- The minimum determinant infimum is always nonnegative. -/
theorem minDetInf_nonneg (G : Graph α β) (βw : β → ℝ) : 0 ≤ minDetInf G βw := by
  refine le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_
  rintro y ⟨σ, hσ, rfl⟩; exact treeWeightSum_nonneg (G := G) fun e he ↦ (hσ.1 e he).le

/-- Every feasible weight vector bounds `G.minDetInf βw` from above. -/
theorem minDetInf_le_of_mem_minDetFeasible {βw σ : β → ℝ} (hσ : σ ∈ minDetFeasible G βw) :
    minDetInf G βw ≤ treeWeightSum G σ :=
  csInf_le (bddBelow_image_treeWeightSum_minDetFeasible G βw) ⟨σ, hσ, rfl⟩

/-- `σ` is a global minimizer of the parameterized minimum determinant problem for `βw`. -/
def IsMinDetMinimizer (G : Graph α β) (βw σ : β → ℝ) : Prop :=
  σ ∈ minDetFeasible G βw ∧ ∀ σ' ∈ minDetFeasible G βw, treeWeightSum G σ ≤ treeWeightSum G σ'
@[simp, grind =] theorem isMinDetMinimizer_iff (G : Graph α β) (βw σ : β → ℝ) :
    IsMinDetMinimizer G βw σ ↔ σ ∈ minDetFeasible G βw ∧
      ∀ σ' ∈ minDetFeasible G βw, treeWeightSum G σ ≤ treeWeightSum G σ' := Iff.rfl

/-- `σ` minimizes the minimum determinant problem iff `σ` is feasible and achieves `minDetInf βw`.
-/
theorem isMinDetMinimizer_iff_eq_minDetInf {βw σ : β → ℝ} :
    IsMinDetMinimizer G βw σ ↔ σ ∈ minDetFeasible G βw ∧ treeWeightSum G σ = minDetInf G βw := by
  refine ⟨fun ⟨hσ, hle⟩ ↦ ⟨hσ, le_antisymm ?_ (minDetInf_le_of_mem_minDetFeasible (G := G) hσ)⟩,
    fun ⟨hσ, heq⟩ ↦ ⟨hσ, fun σ' hσ' ↦ heq ▸ (minDetInf_le_of_mem_minDetFeasible (G := G)) hσ'⟩⟩
  refine le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_
  rintro y ⟨σ', hσ', rfl⟩; exact hle σ' hσ'

/-- A sequence `σseq : ℕ → β → ℝ` is a minimizing sequence for the minimum determinant problem. -/
def IsMinDetMinSeq (G : Graph α β) (βw : β → ℝ) (σseq : ℕ → β → ℝ) : Prop :=
  (∀ k, σseq k ∈ minDetFeasible G βw) ∧
    Tendsto (fun k ↦ treeWeightSum G (σseq k)) atTop (𝓝 (minDetInf G βw))
@[simp, grind =] theorem isMinDetMinSeq_iff (G : Graph α β) (βw : β → ℝ) (σseq : ℕ → β → ℝ) :
    IsMinDetMinSeq G βw σseq ↔ (∀ k, σseq k ∈ minDetFeasible G βw) ∧
      Tendsto (fun k ↦ treeWeightSum G (σseq k)) atTop (𝓝 (minDetInf G βw)) := Iff.rfl

private lemma finsum_pos_of_isPosEdgeWeights [Finite E(G)] (hE : E(G).Nonempty) {b : β → ℝ}
    (hb : IsPosEdgeWeights G b) : 0 < ∑ᶠ f ∈ E(G), b f := by
  have hEfin : E(G).Finite := Set.toFinite E(G); obtain ⟨e₀, he₀⟩ := hE
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]
  exact lt_of_lt_of_le (hb e₀ he₀) (Finset.single_le_sum
    (fun f hf ↦ (hb f (hEfin.mem_toFinset.mp hf)).le) (hEfin.mem_toFinset.mpr he₀))

/-- Normalizing positive weights `b` on a finite nonempty edge set yields a positive edge PMF. -/
theorem isPosEdgePMF_div_finsum [Finite E(G)] (hE : E(G).Nonempty) {b : β → ℝ}
    (hb : IsPosEdgeWeights G b) : IsPosEdgePMF G (fun e ↦ b e / ∑ᶠ f ∈ E(G), b f) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hS_pos := finsum_pos_of_isPosEdgeWeights (G := G) hE hb
  refine ⟨fun e he ↦ div_pos (hb e he) hS_pos, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.sum_div,
    ← finsum_mem_eq_finite_toFinset_sum _ hEfin, div_self hS_pos.ne']

/-- Rescaling positive exponents `b` to `β = b / b(E)` preserves `minDetFeasible`. -/
theorem minDetFeasible_div_finsum [Finite E(G)] (hE : E(G).Nonempty) {b : β → ℝ}
    (hb : IsPosEdgeWeights G b) :
    minDetFeasible G (fun e ↦ b e / ∑ᶠ f ∈ E(G), b f) = minDetFeasible G b := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hS_pos := finsum_pos_of_isPosEdgeWeights (G := G) hE hb
  have hpull : ∀ σ : β → ℝ,
      (∑ e ∈ hEfin.toFinset, b e / (∑ᶠ f ∈ E(G), b f) * Real.log (σ e)) =
        (∑ᶠ f ∈ E(G), b f)⁻¹ * ∑ e ∈ hEfin.toFinset, b e * Real.log (σ e) := fun σ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext σ; refine ⟨fun ⟨hσ, hnorm⟩ ↦ ⟨hσ, ?_⟩, fun ⟨hσ, hnorm⟩ ↦ ⟨hσ, ?_⟩⟩
  · rw [isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ,
      finsum_mem_eq_finite_toFinset_sum _ hEfin] at hnorm ⊢
    rw [hpull σ] at hnorm; exact (mul_eq_zero.mp hnorm).resolve_left (inv_ne_zero hS_pos.ne')
  · rw [isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ,
      finsum_mem_eq_finite_toFinset_sum _ hEfin] at hnorm ⊢
    rw [hpull σ, hnorm, mul_zero]

/-- **General exponent and right-hand-side rescaling for the minimum determinant problem.**
For any positive weights `b > 0` on `E(G)` and `c > 0`, minimizing `G.treeWeightSum σ` subject to
`σ > 0` and `∏_{e ∈ E(G)} σ(e)^{b(e)} = c` reduces via `β(e) = b(e) / b(E)` and
`σ'(e) = c^{-1 / b(E)} σ(e)` to `c^{(|V(G)| - 1) / b(E)} * G.minDetInf β`. -/
theorem sInf_treeWeightSum_rpow_eq [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hE : E(G).Nonempty) {b : β → ℝ} (hb : IsPosEdgeWeights G b) {c : ℝ} (hc : 0 < c) :
    let S : ℝ := ∑ᶠ f ∈ E(G), b f
    let βw : β → ℝ := fun e ↦ b e / S
    (∀ σ : β → ℝ,
      (IsPosEdgeWeights G σ ∧ ∏ᶠ e ∈ E(G), (σ e) ^ (b e) = c) ↔
        (fun e ↦ c ^ (-S⁻¹) * σ e) ∈ minDetFeasible G βw ∧
          treeWeightSum G σ =
            c ^ (((V(G).ncard : ℝ) - 1) / S) * treeWeightSum G (fun e ↦ c ^ (-S⁻¹) * σ e)) ∧
      sInf (treeWeightSum G '' {σ | IsPosEdgeWeights G σ ∧ ∏ᶠ e ∈ E(G), (σ e) ^ (b e) = c}) =
        c ^ (((V(G).ncard : ℝ) - 1) / S) * minDetInf G βw := by
  intro S βw
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hβ : IsEdgePMF G βw := (isPosEdgePMF_div_finsum (G := G) hE hb).isEdgePMF
  have hS_pos : 0 < S := finsum_pos_of_isPosEdgeWeights (G := G) hE hb
  have hscale_tw : ∀ σ : β → ℝ, treeWeightSum G σ =
      c ^ (((V(G).ncard : ℝ) - 1) / S) * treeWeightSum G (fun e ↦ c ^ (-S⁻¹) * σ e) := fun σ ↦ by
    rw [treeWeightSum_mul_rpow (G := G) hG (c ^ (-S⁻¹)) σ, ← Real.rpow_mul hc.le, ← mul_assoc,
      ← Real.rpow_add hc, show ((V(G).ncard : ℝ) - 1) / S + -S⁻¹ * ((V(G).ncard : ℝ) - 1) = 0 by
        rw [div_eq_mul_inv]; ring, Real.rpow_zero, one_mul]
  have hfeas_iff : ∀ σ : β → ℝ,
      (IsPosEdgeWeights G σ ∧ ∏ᶠ e ∈ E(G), (σ e) ^ (b e) = c) ↔
        (fun e ↦ c ^ (-S⁻¹) * σ e) ∈ minDetFeasible G βw := fun σ ↦ by
    have hc_pow : 0 < c ^ (-S⁻¹) := Real.rpow_pos_of_pos hc _
    have hpos_iff : IsPosEdgeWeights G σ ↔ IsPosEdgeWeights G (fun e ↦ c ^ (-S⁻¹) * σ e) :=
      ⟨fun h e he ↦ mul_pos hc_pow (h e he), fun h e he ↦ pos_of_mul_pos_right (h e he) hc_pow.le⟩
    have hsum_step : ∀ hσ : IsPosEdgeWeights G σ,
        ∑ᶠ e ∈ E(G), βw e * Real.log (c ^ (-S⁻¹) * σ e) =
          -S⁻¹ * Real.log c + S⁻¹ * ∑ᶠ e ∈ E(G), b e * Real.log (σ e) := fun hσ ↦ by
      have h1 : ∀ e ∈ hEfin.toFinset, βw e * Real.log (c ^ (-S⁻¹) * σ e) =
          βw e * (-S⁻¹ * Real.log c) + S⁻¹ * (b e * Real.log (σ e)) := fun e he ↦ by
        rw [Real.log_mul hc_pow.ne' (hσ e (hEfin.mem_toFinset.mp he)).ne', Real.log_rpow hc]
        dsimp only [βw]; rw [div_eq_mul_inv]; ring
      rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.sum_congr rfl h1,
        Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
        hβ.2, one_mul]
    refine ⟨fun ⟨hσ, hprod⟩ ↦ ⟨hpos_iff.mp hσ,
        (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) (hpos_iff.mp hσ)).mpr ?_⟩,
      fun ⟨hσ', hnorm⟩ ↦ ?_⟩
    · rw [hsum_step hσ, show ∑ᶠ e ∈ E(G), b e * Real.log (σ e) = Real.log c by
        rw [← hprod, finprod_mem_eq_finite_toFinset_prod _ hEfin,
          finsum_mem_eq_finite_toFinset_sum _ hEfin,
          Real.log_prod (fun e he ↦ (Real.rpow_pos_of_pos (hσ e (hEfin.mem_toFinset.mp he)) _).ne')]
        exact Finset.sum_congr rfl fun e he ↦ by
          rw [Real.log_rpow (hσ e (hEfin.mem_toFinset.mp he)), mul_comm]]; ring
    · have hσ := hpos_iff.mpr hσ'; refine ⟨hσ, ?_⟩
      have h0 := (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ').mp hnorm
      rw [hsum_step hσ] at h0; have hmul := congrArg (S * ·) h0
      simp only [mul_add, ← mul_assoc, mul_neg, mul_inv_cancel₀ hS_pos.ne', mul_zero] at hmul
      rw [finprod_mem_eq_finite_toFinset_prod _ hEfin, Finset.prod_congr rfl fun e he ↦ by
          rw [Real.rpow_def_of_pos (hσ e (hEfin.mem_toFinset.mp he)), mul_comm],
        ← Real.exp_sum, ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
        show ∑ᶠ e ∈ E(G), b e * Real.log (σ e) = Real.log c by linarith, Real.exp_log hc]
  refine ⟨fun σ ↦ ⟨fun h ↦ ⟨(hfeas_iff σ).mp h, hscale_tw σ⟩, fun h ↦ (hfeas_iff σ).mpr h.1⟩, ?_⟩
  let K : ℝ := c ^ (((V(G).ncard : ℝ) - 1) / S); have hK_pos : 0 < K := Real.rpow_pos_of_pos hc _
  have himg : treeWeightSum G '' {σ | IsPosEdgeWeights G σ ∧ ∏ᶠ e ∈ E(G), (σ e) ^ (b e) = c} =
      (K * ·) '' (treeWeightSum G '' (minDetFeasible G) βw) := by
    ext y; simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨σ, hσ, hy⟩ ↦ ⟨_, ⟨fun e ↦ c ^ (-S⁻¹) * σ e, (hfeas_iff σ).mp hσ, rfl⟩,
        by rw [← hy, hscale_tw σ]⟩, fun ⟨_, ⟨σ', hσ', rfl⟩, hy⟩ ↦ ?_⟩
    let σ : β → ℝ := fun e ↦ c ^ (S⁻¹) * σ' e
    have hinv : (fun e ↦ c ^ (-S⁻¹) * σ e) = σ' := funext fun e ↦ by
      dsimp only [σ]; rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
    exact ⟨σ, (hfeas_iff σ).mpr (hinv ▸ hσ'), by rw [hscale_tw σ, hinv, hy]⟩
  rw [himg, minDetInf_def]
  have hbddK : BddBelow ((K * ·) '' (treeWeightSum G '' (minDetFeasible G) βw)) :=
    ⟨0, by rintro y ⟨_, ⟨σ', hσ', rfl⟩, rfl⟩
           exact mul_nonneg hK_pos.le (treeWeightSum_nonneg (G := G) fun e he ↦ (hσ'.1 e he).le)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨z, hz, hz_lt⟩ := Real.lt_sInf_add_pos
      ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) (div_pos hε hK_pos)
    have hle := csInf_le hbddK ⟨z, hz, rfl⟩; have hmul := mul_lt_mul_of_pos_left hz_lt hK_pos
    rw [mul_add, mul_div_cancel₀ ε hK_pos.ne'] at hmul; dsimp only [K] at hle hmul; linarith
  · refine le_csInf (((minDetFeasible_nonempty G βw).image (treeWeightSum G)).image (K * ·)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left
      (csInf_le (bddBelow_image_treeWeightSum_minDetFeasible G βw) hz) hK_pos.le
/-- Scale-invariant log-determinant objective
`g(σ) = log(∑_{γ ∈ Γ} σ[γ]) - (|V(G)| - 1) ∑_{e ∈ E(G)} β(e) log σ(e)`. -/
noncomputable def scaleInvObj (G : Graph α β) (βw σ : β → ℝ) : ℝ :=
  Real.log (treeWeightSum G σ) - ((V(G).ncard : ℝ) - 1) * ∑ᶠ e ∈ E(G), βw e * Real.log (σ e)
/-- Definitional expansion of `scaleInvObj`. -/
theorem scaleInvObj_def (G : Graph α β) (βw σ : β → ℝ) :
    scaleInvObj G βw σ = Real.log (treeWeightSum G σ) -
      ((V(G).ncard : ℝ) - 1) * ∑ᶠ e ∈ E(G), βw e * Real.log (σ e) := rfl

/-- On `G.minDetFeasible βw`, `G.scaleInvObj βw σ` reduces to `log(G.treeWeightSum σ)`. -/
theorem scaleInvObj_of_mem_minDetFeasible [Finite E(G)] {βw σ : β → ℝ}
    (hσ : σ ∈ minDetFeasible G βw) : scaleInvObj G βw σ = Real.log (treeWeightSum G σ) := by
  rw [scaleInvObj_def, (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ.1).mp hσ.2,
    mul_zero, sub_zero]

/-- Positive homogeneity of degree `0`: scaling positive weights `σ` by `c > 0` leaves
`G.scaleInvObj βw` invariant when `βw` is an edge PMF on a finite connected multigraph. -/
theorem scaleInvObj_smul_pos [Finite V(G)] [Finite E(G)] (hG : G.Connected) {βw : β → ℝ}
    (hβ : IsEdgePMF G βw) {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) {c : ℝ} (hc : 0 < c) :
    scaleInvObj G βw (fun e ↦ c * σ e) = scaleInvObj G βw σ := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have htw_pos : 0 < treeWeightSum G σ := treeWeightSum_pos (G := G) hG hσ
  rw [scaleInvObj_def, scaleInvObj_def, treeWeightSum_mul_rpow (G := G) hG c σ,
    Real.log_mul (Real.rpow_pos_of_pos hc _).ne' htw_pos.ne', Real.log_rpow hc,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    Finset.sum_congr rfl fun e he ↦ by
      rw [Real.log_mul hc.ne' (hσ e (hEfin.mem_toFinset.mp he)).ne', mul_add],
    Finset.sum_add_distrib, ← Finset.sum_mul, ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
    hβ.2, one_mul]; ring

/-- Canonical normalization projection `e ↦ (∏_{f ∈ E(G)} σ(f)^{β(f)})⁻¹ * σ(e)` onto
`G.minDetFeasible βw`. -/
noncomputable def normalizeEdgeWeights (G : Graph α β) (βw σ : β → ℝ) : β → ℝ :=
  fun e ↦ (∏ᶠ f ∈ E(G), (σ f) ^ (βw f))⁻¹ * σ e
/-- Definitional expansion of `normalizeEdgeWeights`. -/
theorem normalizeEdgeWeights_def (G : Graph α β) (βw σ : β → ℝ) :
    normalizeEdgeWeights G βw σ = fun e ↦ (∏ᶠ f ∈ E(G), (σ f) ^ (βw f))⁻¹ * σ e := rfl
@[simp, grind =] theorem normalizeEdgeWeights_apply (G : Graph α β) (βw σ : β → ℝ) (e : β) :
    normalizeEdgeWeights G βw σ e = (∏ᶠ f ∈ E(G), (σ f) ^ (βw f))⁻¹ * σ e := rfl

/-- On any feasible weight vector `σ ∈ G.minDetFeasible βw`, `normalizeEdgeWeights` is the id. -/
theorem normalizeEdgeWeights_eq_self_of_mem_minDetFeasible {βw σ : β → ℝ}
    (hσ : σ ∈ minDetFeasible G βw) : normalizeEdgeWeights G βw σ = σ := by
  funext e; rw [normalizeEdgeWeights_apply, hσ.2, inv_one, one_mul]

private lemma finprod_rpow_pos [Finite E(G)] {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ)
    (βw : β → ℝ) : 0 < ∏ᶠ f ∈ E(G), (σ f) ^ (βw f) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [finprod_mem_eq_finite_toFinset_prod _ hEfin]
  exact Finset.prod_pos fun f hf ↦ Real.rpow_pos_of_pos (hσ f (hEfin.mem_toFinset.mp hf)) _

/-- When `βw` is an edge PMF, `normalizeEdgeWeights` maps positive weights to `minDetFeasible`. -/
theorem normalizeEdgeWeights_mem_minDetFeasible [Finite E(G)] {βw : β → ℝ} (hβ : IsEdgePMF G βw)
    {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) :
    normalizeEdgeWeights G βw σ ∈ minDetFeasible G βw := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  set P : ℝ := ∏ᶠ f ∈ E(G), (σ f) ^ (βw f); have hP_pos : 0 < P := finprod_rpow_pos (G := G) hσ βw
  refine ⟨fun e he ↦ mul_pos (inv_pos.mpr hP_pos) (hσ e he), ?_⟩
  rw [isBetaNormalized_iff, finprod_mem_eq_finite_toFinset_prod _ hEfin,
    Finset.prod_congr rfl (fun e he ↦ by
        rw [normalizeEdgeWeights_apply]
        exact Real.mul_rpow (inv_nonneg.mpr hP_pos.le) (hσ e (hEfin.mem_toFinset.mp he)).le :
      ∀ e ∈ hEfin.toFinset,
        (normalizeEdgeWeights G βw σ e) ^ (βw e) = (P⁻¹) ^ (βw e) * (σ e) ^ (βw e)),
    Finset.prod_mul_distrib, Finset.prod_congr rfl fun _ _ ↦
      Real.rpow_def_of_pos (inv_pos.mpr hP_pos) _, ← Real.exp_sum, ← Finset.mul_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβ.2, mul_one, Real.exp_log (inv_pos.mpr hP_pos),
    ← finprod_mem_eq_finite_toFinset_prod _ hEfin]
  exact inv_mul_cancel₀ hP_pos.ne'

/-- `normalizeEdgeWeights` preserves the scale-invariant objective `scaleInvObj`. -/
theorem scaleInvObj_normalizeEdgeWeights [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) :
    scaleInvObj G βw (normalizeEdgeWeights G βw σ) = scaleInvObj G βw σ :=
  scaleInvObj_smul_pos (G := G) hG hβ hσ (inv_pos.mpr (finprod_rpow_pos (G := G) hσ βw))

/-- Exponentiating `G.scaleInvObj βw σ` recovers `G.treeWeightSum (normalizeEdgeWeights βw σ)`. -/
theorem exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) :
    Real.exp (scaleInvObj G βw σ) = treeWeightSum G (normalizeEdgeWeights G βw σ) := by
  have hmem := normalizeEdgeWeights_mem_minDetFeasible (G := G) hβ hσ
  rw [← scaleInvObj_normalizeEdgeWeights (G := G) hG hβ hσ,
    scaleInvObj_of_mem_minDetFeasible (G := G) hmem,
    Real.exp_log (treeWeightSum_pos (G := G) hG hmem.1)]

/-- Equivalence between unconstrained minimizers of `scaleInvObj` over `IsPosEdgeWeights` and
constrained minimizers of `treeWeightSum` over `minDetFeasible`. -/
theorem isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) :
    (∀ σ', IsPosEdgeWeights G σ' → scaleInvObj G βw σ ≤ scaleInvObj G βw σ') ↔
      IsMinDetMinimizer G βw (normalizeEdgeWeights G βw σ) := by
  refine ⟨fun hmin ↦ ⟨normalizeEdgeWeights_mem_minDetFeasible (G := G) hβ hσ, fun σ' hσ' ↦ ?_⟩,
    fun ⟨_, hmin⟩ σ' hσ' ↦ ?_⟩
  · have hle := Real.exp_le_exp.mpr (hmin σ' hσ'.1)
    rwa [exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights (G := G) hG hβ hσ,
      exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights (G := G) hG hβ hσ'.1,
      normalizeEdgeWeights_eq_self_of_mem_minDetFeasible (G := G) hσ'] at hle
  · rw [← Real.exp_le_exp, exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights (G := G) hG hβ hσ,
      exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights (G := G) hG hβ hσ']
    exact hmin _ (normalizeEdgeWeights_mem_minDetFeasible (G := G) hβ hσ')

/-- Equivalence between minimizing sequences of `exp ∘ scaleInvObj` over positive edge weights and
feasible minimizing sequences of the minimum determinant problem. -/
theorem isMinDetMinSeq_normalizeEdgeWeights_iff [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) {σseq : ℕ → β → ℝ}
    (hσ : ∀ k, IsPosEdgeWeights G (σseq k)) :
    IsMinDetMinSeq G βw (fun k ↦ normalizeEdgeWeights G βw (σseq k)) ↔
      Tendsto (fun k ↦ Real.exp (scaleInvObj G βw (σseq k))) atTop (𝓝 (minDetInf G βw)) := by
  simp only [isMinDetMinSeq_iff,
    fun k ↦ exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights (G := G) hG hβ (hσ k)]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨fun k ↦ normalizeEdgeWeights_mem_minDetFeasible (G := G) hβ (hσ k), h⟩⟩

/-- When `0 < G.minDetInf βw`, any minimizing sequence `σseq` satisfies
`G.scaleInvObj βw (σseq k) → log (G.minDetInf βw)`. -/
theorem IsMinDetMinSeq.tendsto_scaleInvObj [Finite E(G)] {βw : β → ℝ} {σseq : ℕ → β → ℝ}
    (hseq : IsMinDetMinSeq G βw σseq) (hpos : 0 < minDetInf G βw) :
    Tendsto (fun k ↦ scaleInvObj G βw (σseq k)) atTop (𝓝 (Real.log (minDetInf G βw))) := by
  have heq : (fun k ↦ scaleInvObj G βw (σseq k)) = fun k ↦ Real.log (treeWeightSum G (σseq k)) :=
    funext fun k ↦ scaleInvObj_of_mem_minDetFeasible (G := G) (hseq.1 k)
  rw [heq]; exact (Real.continuousAt_log hpos.ne').tendsto.comp hseq.2

/-- **Gradient and Jensen characterization of unconstrained minimizers of `g(σ)`.** On a connected
multigraph `G` with finite edge set, a positive weight vector `σ` minimizes `G.scaleInvObj βw` over
all positive edge weights iff `η_{μ_σ}(e) = (|V(G)| - 1) * β(e)` for every `e ∈ E(G)`. -/
theorem isMinOn_scaleInvObj_iff_edgeUsage_wustPMF [Finite E(G)] (hG : G.Connected)
    {βw σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) :
    (∀ σ', IsPosEdgeWeights G σ' → scaleInvObj G βw σ ≤ scaleInvObj G βw σ') ↔
      ∀ e ∈ E(G), edgeUsage G (wustPMF G σ) e = ((V(G).ncard : ℝ) - 1) * βw e := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  have hZ_pos : 0 < treeWeightSum G σ := treeWeightSum_pos (G := G) hG hσ
  refine ⟨fun hmin e₀ he₀ ↦ ?_, fun heq σ' hσ' ↦ ?_⟩
  · let σt : ℝ → β → ℝ := fun t ↦ Function.update σ e₀ (σ e₀ * Real.exp t)
    have hσt_pos : ∀ t : ℝ, IsPosEdgeWeights G (σt t) := fun t e he ↦ by
      dsimp only [σt]; by_cases h : e = e₀
      · subst h; rw [Function.update_self]; exact mul_pos (hσ e he) (Real.exp_pos t)
      · rw [Function.update_of_ne h]; exact hσ e he
    have hσt0 : σt 0 = σ := by
      funext e; dsimp only [σt]; by_cases h : e = e₀ <;> [subst h; skip] <;> simp [*]
    let A : ℝ := ∑ γ ∈ hΓfin.toFinset, edgeUsageMatrix G γ e₀ * treeWeight G σ γ
    let B : ℝ := ∑ γ ∈ hΓfin.toFinset, (1 - edgeUsageMatrix G γ e₀) * treeWeight G σ γ
    have hAB : A + B = treeWeightSum G σ := by
      dsimp only [A, B]; rw [← Finset.sum_add_distrib, treeWeightSum_def,
        finsum_mem_eq_finite_toFinset_sum _ hΓfin]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htw_t : ∀ t : ℝ, treeWeightSum G (σt t) = A * Real.exp t + B := fun t ↦ by
      rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      dsimp only [A, B]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγfin : γ.Finite :=
        hEfin.subset (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1
      by_cases he₀γ : e₀ ∈ γ
      · have hSfin := hγfin.sdiff (t := {e₀})
        rw [edgeUsageMatrix_of_mem G he₀γ, one_mul, sub_self, zero_mul, add_zero,
          treeWeight_def, treeWeight_def, finprod_mem_split_singleton hγfin he₀γ (σt t),
          finprod_mem_split_singleton hγfin he₀γ σ, Finset.prod_congr rfl (fun e he ↦
            Function.update_of_ne (Set.mem_singleton_iff.not.mp (hSfin.mem_toFinset.mp he).2) _ _ :
            ∀ e ∈ hSfin.toFinset, σt t e = σ e)]
        simp only [σt, Function.update_self]; ring
      · have h1 : treeWeight G (σt t) γ = treeWeight G σ γ := by
          rw [treeWeight_def, treeWeight_def, finprod_mem_eq_finite_toFinset_prod _ hγfin,
            finprod_mem_eq_finite_toFinset_prod _ hγfin]
          exact Finset.prod_congr rfl fun e he ↦
            Function.update_of_ne (fun (h : e = e₀) ↦ he₀γ (h ▸ hγfin.mem_toFinset.mp he)) _ _
        simp [he₀γ, h1]
    let C : ℝ := ∑ᶠ e ∈ E(G), βw e * Real.log (σ e)
    have hlog_t : ∀ t : ℝ, ∑ᶠ e ∈ E(G), βw e * Real.log (σt t e) = C + βw e₀ * t := fun t ↦ by
      dsimp only [C]
      rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← Finset.add_sum_erase _ _ (hEfin.mem_toFinset.mpr he₀),
        ← Finset.add_sum_erase _ (fun e ↦ βw e * Real.log (σ e)) (hEfin.mem_toFinset.mpr he₀),
        Finset.sum_congr rfl (fun e he ↦ by simp [σt, (Finset.mem_erase.mp he).1] :
          ∀ e ∈ hEfin.toFinset.erase e₀, βw e * Real.log (σt t e) = βw e * Real.log (σ e))]
      simp only [σt, Function.update_self,
        Real.log_mul (hσ e₀ he₀).ne' (Real.exp_pos t).ne', Real.log_exp]; ring
    let f : ℝ → ℝ := fun t ↦ scaleInvObj G βw (σt t)
    have hlmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun t ↦ by
      dsimp only [f]; rw [hσt0]; exact hmin (σt t) (hσt_pos t)
    have hderiv : HasDerivAt f ((A * Real.exp 0) / (A * Real.exp 0 + B) -
        ((V(G).ncard : ℝ) - 1) * (0 + βw e₀ * 1)) 0 :=
      ((((Real.hasDerivAt_exp 0).const_mul A).add_const B).log
          (by rw [Real.exp_zero, mul_one, hAB]; exact hZ_pos.ne')).sub
        (((hasDerivAt_const 0 C).add ((hasDerivAt_id 0).const_mul (βw e₀))).const_mul
          ((V(G).ncard : ℝ) - 1)) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [f]; rw [scaleInvObj_def, htw_t t, hlog_t t]; rfl)
    have hzero := hlmin.hasDerivAt_eq_zero hderiv
    rw [Real.exp_zero, mul_one, hAB, zero_add, mul_one, sub_eq_zero] at hzero
    rw [edgeUsage_wustPMF_eq_div (G := G) σ e₀, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    exact hzero
  · have hZ'_pos : 0 < treeWeightSum G σ' := treeWeightSum_pos (G := G) hG hσ'
    have hpmf := (isPosTreePMF_wustPMF (G := G) hG hσ).isTreePMF
    let d : Set β → ℝ := fun γ ↦ ∑ e ∈ hEfin.toFinset,
      edgeUsageMatrix G γ e * (Real.log (σ' e) - Real.log (σ e))
    have hratio : treeWeightSum G σ' / treeWeightSum G σ =
        ∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ * Real.exp (d γ) := by
      rw [treeWeightSum_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin, Finset.sum_div]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hγ_mem := hΓfin.mem_toFinset.mp hγ; rw [wustPMF_of_mem G σ hγ_mem]
      have htw_pos := treeWeight_pos (G := G) hσ (mem_spanningTreeSets_iff.mp hγ_mem).1
      have htw'_pos := treeWeight_pos (G := G) hσ' (mem_spanningTreeSets_iff.mp hγ_mem).1
      dsimp only [d]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← log_treeWeight_eq_finsum (G := G) hσ' hγ_mem,
        ← log_treeWeight_eq_finsum (G := G) hσ hγ_mem,
        ← Real.log_div htw'_pos.ne' htw_pos.ne', Real.exp_log (div_pos htw'_pos htw_pos),
        div_mul_div_cancel₀' htw_pos.ne']
    have hjensen : Real.exp (∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ • d γ) ≤
        ∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ • Real.exp (d γ) :=
      convexOn_exp.map_sum_le (fun γ hγ ↦ hpmf.1 γ (hΓfin.mem_toFinset.mp hγ))
        (by rw [← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hpmf.2]) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hjensen; rw [← hratio] at hjensen
    have hswap : ∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ * d γ = ((V(G).ncard : ℝ) - 1) *
        (∑ᶠ e ∈ E(G), βw e * Real.log (σ' e) - ∑ᶠ e ∈ E(G), βw e * Real.log (σ e)) := by
      dsimp only [d]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ e ∈ hEfin.toFinset, ∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ *
          (edgeUsageMatrix G γ e * (Real.log (σ' e) - Real.log (σ e))) =
          ((V(G).ncard : ℝ) - 1) * (βw e * Real.log (σ' e) - βw e * Real.log (σ e)) := fun e he ↦ by
        rw [show (∑ γ ∈ hΓfin.toFinset, wustPMF G σ γ *
              (edgeUsageMatrix G γ e * (Real.log (σ' e) - Real.log (σ e)))) =
            (∑ γ ∈ hΓfin.toFinset, edgeUsageMatrix G γ e * wustPMF G σ γ) *
              (Real.log (σ' e) - Real.log (σ e)) by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← edgeUsage_def,
          heq e (hEfin.mem_toFinset.mp he)]; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, ← finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hlog_le := Real.log_le_log (Real.exp_pos _) hjensen
    rw [Real.log_exp, Real.log_div hZ'_pos.ne' hZ_pos.ne', hswap] at hlog_le
    rw [scaleInvObj_def, scaleInvObj_def]; linarith

/-- **Optimality characterization for the parameterized minimum determinant problem.** Given an edge
PMF `β` on a finite connected multigraph `G`, a vector `σ` minimizes the minimum determinant problem
if and only if `σ ∈ G.minDetFeasible β` and `η_{μ_σ}(e) = (|V(G)| - 1) * β(e)` for all `e ∈ E(G)`.
-/
theorem isMinDetMinimizer_iff_edgeUsage_wustPMF [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) {σ : β → ℝ} :
    IsMinDetMinimizer G βw σ ↔ σ ∈ minDetFeasible G βw ∧
      ∀ e ∈ E(G), edgeUsage G (wustPMF G σ) e = ((V(G).ncard : ℝ) - 1) * βw e := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hfeas, heq⟩ ↦ ?_⟩
  · have hfeas := hmin.1
    have hmin_g : ∀ σ', IsPosEdgeWeights G σ' → scaleInvObj G βw σ ≤ scaleInvObj G βw σ' := by
      rw [isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights (G := G) hG hβ hfeas.1,
        normalizeEdgeWeights_eq_self_of_mem_minDetFeasible (G := G) hfeas]; exact hmin
    exact ⟨hfeas, (isMinOn_scaleInvObj_iff_edgeUsage_wustPMF (G := G) hG hfeas.1).mp hmin_g⟩
  · have hmin_g := (isMinOn_scaleInvObj_iff_edgeUsage_wustPMF (G := G) hG hfeas.1).mpr heq
    rwa [isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights (G := G) hG hβ hfeas.1,
      normalizeEdgeWeights_eq_self_of_mem_minDetFeasible (G := G) hfeas] at hmin_g

/-- **Existence of a minimizer implies strict `β`-homogeneity.** -/
theorem IsMinDetMinimizer.isStrictlyBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw σ : β → ℝ} (hβ : IsEdgePMF G βw)
    (hmin : IsMinDetMinimizer G βw σ) : IsStrictlyBetaHomogeneous G βw := by
  have hpos := hβ.ncard_vertexSet_sub_one_pos hG
  obtain ⟨hfeas, heq⟩ := (isMinDetMinimizer_iff_edgeUsage_wustPMF (G := G) hG hβ).mp hmin
  exact ⟨hβ, σ, hfeas.1, fun e he ↦ by rw [heq e he, mul_div_cancel_left₀ _ hpos.ne']⟩

end MinDetAndMinimizers


end Papers.arxiv_2404_06363

end
