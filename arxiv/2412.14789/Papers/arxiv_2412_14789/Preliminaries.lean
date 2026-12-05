module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Yi-Zheng Fan, Yi Wang, Wenyan
   Wang, "On the Spread of Graph-Related Matrices", arXiv:2412.14789,
   https://arxiv.org/abs/2412.14789. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjPositivity
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Spectral Preliminaries and Extremal Lemmas for Convex Adjacency Matrices

This module formalizes the preliminary spectral identities, Rayleigh characterizations, degree
bounds, and extremal graph lemmas for Nikiforov's convex adjacency matrix
$A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ under standard Lean axioms, covering Section 1
specializations, Section 2, and Section 3.1 preliminary lemmas of Lele Liu,
Yi-Zheng Fan, Yi Wang, and Wenyan Wang, *On the Spread of Graph-Related Matrices*
(`arXiv:2412.14789`):

1. **Extremal $A_\alpha$-eigenvalues and $(\alpha, \beta, \gamma)$-objective**:
   `maxAlphaEig` ($\lambda_1^{(\alpha)}(G)$), `minAlphaEig` ($\lambda_n^{(\alpha)}(G)$),
   `alphaBetaGammaObj` ($\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$),
   `IsConnectedMaximizer`, existence of connected maximizers on finite nonempty vertex types,
   graph-isomorphism invariance, and specializations at $\alpha = 0$ and $\alpha = 1 / 2$.
2. **Eigenvalue–eigenvector equation and quadratic forms**:
   vertexwise eigenvector characterization `convexAdjMatrix_eigenvector_eq`, edge-sum quadratic
   representation `dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset` via `edgeAlphaTerm`, and
   signless-Laplacian quadratic decomposition
   `dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq` via `edgeSumSq`.
3. **Rayleigh principle, positivity, minimum-degree bounds, and Huang–Lin–Xue upper bound**:
   unit-sphere `sSup` / `sInf` characterizations `maxAlphaEig_eq_sSup_unitSphere` and
   `minAlphaEig_eq_sInf_unitSphere`, equality characterizations `maxAlphaEig_eq_dotProduct_iff`
   and `minAlphaEig_eq_dotProduct_iff`, positive semidefiniteness for $\alpha \ge 1 / 2$,
   minimum-degree bounds `minAlphaEig_le_mul_minDegree`, `minAlphaEig_lt_mul_minDegree`, and
   `Connected.minAlphaEig_lt_mul_minDegree` (together with equality witnesses on `Fin 2` and
   `Fin 1`), the joint Rayleigh representation `alphaBetaGammaObj_eq_sSup_unitSphere_prod` via
   `edgeDiffWeight`, and the Huang–Lin–Xue spectral upper bound `maxAlphaEig_le_huangLinXue`.
4. **Extremal preliminary bounds for connected maximizers**:
   objective lower bound `alphaBetaGammaObj_gt_card_sub_two_sub`, eigenvalue enclosure
   `maxAlphaEig_gt_and_minAlphaEig_bounds`, edge-count lower bound `two_mul_card_edgeFinset_gt`,
   and edge-switching adjacency criteria `adj_of_pairSwitchVal_pos` and
   `not_adj_of_pairSwitchVal_lt` via `pairSwitchVal`.

## Main declarations

- **Abbreviations & specializations (`Papers.arxiv_2412_14789`)**:
  `maxAlphaEig`, `maxAlphaEig_def`, `Iso.maxAlphaEig_eq`, `minAlphaEig`, `minAlphaEig_def`,
  `Iso.minAlphaEig_eq`, `alphaBetaGammaObj`, `alphaBetaGammaObj_def`, `Iso.alphaBetaGammaObj_eq`,
  `IsConnectedMaximizer`, `isConnectedMaximizer_def`, `isConnectedMaximizer_iff`,
  `exists_isConnectedMaximizer`, `maxAlphaEig_zero`, `two_mul_maxAlphaEig_half`,
  `two_mul_minAlphaEig_half`.
- **Eigenvalue–eigenvector equation & quadratic forms (`Papers.arxiv_2412_14789`)**:
  `convexAdjMatrix_eigenvector_eq`, `convexAdjMatrix_mulVec_eq_smul_iff`,
  `edgeAlphaTerm`, `edgeAlphaTerm_mk`, `dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset`,
  `edgeSumSq`, `edgeSumSq_mk`, `dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq`.
- **Rayleigh principle, basic properties & Huang–Lin–Xue bound (`Papers.arxiv_2412_14789`)**:
  `maxAlphaEig_eq_sSup_unitSphere`, `minAlphaEig_eq_sInf_unitSphere`,
  `maxAlphaEig_eq_dotProduct_iff`, `minAlphaEig_eq_dotProduct_iff`,
  `posSemidef_convexAdjMatrix_of_half_le`, `minAlphaEig_nonneg_of_half_le`,
  `minAlphaEig_le_mul_minDegree`, `minAlphaEig_lt_mul_minDegree`,
  `Connected.minAlphaEig_lt_mul_minDegree`, `minAlphaEig_eq_mul_minDegree_bot_fin_two`,
  `minAlphaEig_eq_mul_minDegree_top_fin_one`, `edgeDiffWeight`, `edgeDiffWeight_mk`,
  `dotProduct_convexAdjMatrix_sub_mul_eq_sum_edgeFinset`,
  `sum_edgeDiffWeight_le_alphaBetaGammaObj`, `sum_edgeDiffWeight_eq_alphaBetaGammaObj`,
  `alphaBetaGammaObj_eq_sSup_unitSphere_prod`, `maxAlphaEig_le_maxDegree`,
  `maxAlphaEig_sq_sub_le`, `maxAlphaEig_le_huangLinXue`.
- **Preliminary lemmas for connected maximizers (`Papers.arxiv_2412_14789`)**:
  `alphaBetaGammaObj_gt_card_sub_two_sub`, `minAlphaEig_lt_one_add_div`,
  `maxAlphaEig_gt_and_minAlphaEig_bounds`, `two_mul_card_edgeFinset_gt`,
  `pairSwitchVal`, `pairSwitchVal_def`, `pairSwitchVal_comm`, `edgeDiffWeight_mk_eq_pairSwitchVal`,
  `adj_of_pairSwitchVal_pos`, `not_adj_of_pairSwitchVal_lt`.

## Source correspondence

Corresponds to `On_the_spread_of_graph-related_matrices.tex`
(`arXiv:2412.14789`):
- Section 1 specializations (lines 150–156): `maxAlphaEig_zero`, `two_mul_maxAlphaEig_half`,
  `two_mul_minAlphaEig_half`.
- `\label{eq:eigenvalue-vector-equation}`: `convexAdjMatrix_eigenvector_eq`,
  `convexAdjMatrix_mulVec_eq_smul_iff`.
- `\label{eq:quadratic-form-for-Aalpha-matrix}`: `edgeAlphaTerm`,
  `dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset`.
- `\label{eq:quadratic-form-for-Aalpha-matrix-2}`: `edgeSumSq`,
  `dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq`.
- `\label{prop:Rayleigh-principle}`: `maxAlphaEig_eq_sSup_unitSphere`,
  `minAlphaEig_eq_sInf_unitSphere`, `maxAlphaEig_eq_dotProduct_iff`,
  `minAlphaEig_eq_dotProduct_iff`.
- `\label{prop:Aalpha-properties}`: `posSemidef_convexAdjMatrix_of_half_le`,
  `minAlphaEig_nonneg_of_half_le`, `minAlphaEig_le_mul_minDegree`,
  `minAlphaEig_lt_mul_minDegree`, `Connected.minAlphaEig_lt_mul_minDegree`,
  `minAlphaEig_eq_mul_minDegree_bot_fin_two`, `minAlphaEig_eq_mul_minDegree_top_fin_one`.
- `\label{eq:max-min-Aalpha-1-n}`: `edgeDiffWeight`,
  `dotProduct_convexAdjMatrix_sub_mul_eq_sum_edgeFinset`,
  `sum_edgeDiffWeight_le_alphaBetaGammaObj`, `alphaBetaGammaObj_eq_sSup_unitSphere_prod`.
- `\label{lem:upper-bound-for-Aalpha}`: `maxAlphaEig_le_huangLinXue`.
- `\label{lem:Aalpha-lower-bound}`: `alphaBetaGammaObj_gt_card_sub_two_sub`,
  `minAlphaEig_lt_one_add_div`, `maxAlphaEig_gt_and_minAlphaEig_bounds`.
- `\label{lem:size-lower-bound-for-Aalpha}`: `two_mul_card_edgeFinset_gt`.
- `\label{lem:adjacent-iff-for-Aalpha}`: `pairSwitchVal`, `adj_of_pairSwitchVal_pos`,
  `not_adj_of_pairSwitchVal_lt`.

## Formalization Notes

In `arXiv:2412.14789`, Section 2.3 (line 267, citing Nikiforov 2017), the strict inequality
$\lambda_n^{(\alpha)}(G) < \alpha \cdot \delta(G)$ for $0 \le \alpha < 1$ requires positive
minimum degree $\delta(G) \ge 1$ (for instance, when $G$ is connected of order $n \ge 2$). When
$\delta(G) = 0$, equality $\lambda_n^{(\alpha)}(G) = 0 = \alpha \cdot \delta(G)$ holds on the
edgeless 2-vertex graph `⊥ : SimpleGraph (Fin 2)` (`minAlphaEig_eq_mul_minDegree_bot_fin_two`) and
on the connected 1-vertex graph `⊤ : SimpleGraph (Fin 1)`
(`minAlphaEig_eq_mul_minDegree_top_fin_one`). We prove the unconditional non-strict inequality
`minAlphaEig_le_mul_minDegree` alongside the sharp strict inequalities
`minAlphaEig_lt_mul_minDegree` (under `0 < G.minDegree` and `α < 1`) and
`Connected.minAlphaEig_lt_mul_minDegree` (for connected graphs of order at least `2`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2412_14789

/-! ### 1. Extremal Eigenvalue Abbreviations, Specializations, and Isomorphism Invariance -/

section DefsAndSpecializations

private lemma isSymm_neg_eq {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) : (-A).IsSymm :=
  hA.neg

private lemma neg_maxEigenvalue_neg {V : Type*} [Fintype V] [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) :
    -(isSymm_neg_eq hA).maxEigenvalue = hA.minEigenvalue := by
  have hle₁ : hA.minEigenvalue ≤ -(isSymm_neg_eq hA).maxEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := (isSymm_neg_eq hA).exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have heigA : A *ᵥ v = (-(isSymm_neg_eq hA).maxEigenvalue) • v := by
      simpa [Matrix.neg_mulVec, neg_smul] using congrArg Neg.neg heig
    exact (hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heigA).1
  have hle₂ : -(isSymm_neg_eq hA).maxEigenvalue ≤ hA.minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have heigN : (-A) *ᵥ v = (-hA.minEigenvalue) • v := by rw [Matrix.neg_mulVec, heig, neg_smul]
    linarith [((isSymm_neg_eq hA).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heigN).2]
  exact le_antisymm hle₂ hle₁

private lemma mulVec_eq_minEigenvalue_smul_of_dotProduct {V : Type*} [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsSymm) {v : V → ℝ}
    (hv : v ⬝ᵥ (A *ᵥ v) = hA.minEigenvalue * (v ⬝ᵥ v)) :
    A *ᵥ v = hA.minEigenvalue • v := by
  have hneg_dot : v ⬝ᵥ ((-A) *ᵥ v) = (isSymm_neg_eq hA).maxEigenvalue * (v ⬝ᵥ v) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, hv, ← neg_maxEigenvalue_neg hA]
    ring
  have h1 := congrArg Neg.neg
    ((isSymm_neg_eq hA).mulVec_eq_maxEigenvalue_smul_of_dotProduct hneg_dot)
  rwa [Matrix.neg_mulVec, neg_neg, ← neg_smul, neg_maxEigenvalue_neg hA] at h1

private lemma maxEigenvalue_reindex_le {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
    (e : V ≃ W) {A : Matrix V V ℝ} (hA : A.IsSymm) {B : Matrix W W ℝ} (hB : B.IsSymm)
    (heq : A.reindex e e = B) :
    hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
  let w : W → ℝ := fun y ↦ v (e.symm y)
  have hw1 : w ⬝ᵥ w = 1 := by
    simpa only [dotProduct, w] using
      (Fintype.sum_equiv e.symm (fun y ↦ v (e.symm y) * v (e.symm y))
        (fun x ↦ v x * v x) fun _ ↦ rfl).trans hv1
  have hBw : ∀ y : W, (B *ᵥ w) y = (A *ᵥ v) (e.symm y) := fun y ↦ by
    rw [← heq, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Fintype.sum_equiv e.symm _ _ fun z ↦ ?_
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, w]
  have hquad : w ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, hBw, w]
    exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hray := hB.dotProduct_mulVec_le_maxEigenvalue_mul w
  rwa [hquad, heig, dotProduct_smul, smul_eq_mul, hv1, hw1, mul_one, mul_one] at hray

private lemma maxEigenvalue_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {A : Matrix V V ℝ} (hA : A.IsSymm) {B : Matrix W W ℝ} (hB : B.IsSymm)
    (heq : A.reindex e e = B) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    rw [Matrix.IsSymm.maxEigenvalue_def, Matrix.IsSymm.maxEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]
  · have : Nonempty W := hV.map e
    refine le_antisymm (maxEigenvalue_reindex_le e hA hB heq)
      (maxEigenvalue_reindex_le e.symm hB hA ?_)
    ext x y
    rw [← heq]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma minEigenvalue_reindex {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {A : Matrix V V ℝ} (hA : A.IsSymm) {B : Matrix W W ℝ} (hB : B.IsSymm)
    (heq : A.reindex e e = B) :
    hA.minEigenvalue = hB.minEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.symm.isEmpty
    rw [Matrix.IsSymm.minEigenvalue_def, Matrix.IsSymm.minEigenvalue_def,
      Set.range_eq_empty, Set.range_eq_empty]
  · have : Nonempty W := hV.map e
    rw [← neg_maxEigenvalue_neg hA, ← neg_maxEigenvalue_neg hB]
    congr 1
    refine maxEigenvalue_reindex e (isSymm_neg_eq hA) (isSymm_neg_eq hB) ?_
    ext u v
    rw [← heq]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The largest eigenvalue $\lambda_1^{(\alpha)}(G)$ of Nikiforov's convex adjacency matrix
`G.convexAdjMatrix α`. -/
noncomputable def maxAlphaEig (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (G.isSymm_convexAdjMatrix α).maxEigenvalue

/-- Definitional expansion of `maxAlphaEig`. -/
theorem maxAlphaEig_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    maxAlphaEig G α = (G.isSymm_convexAdjMatrix α).maxEigenvalue :=
  rfl

/-- The smallest eigenvalue $\lambda_n^{(\alpha)}(G)$ of Nikiforov's convex adjacency matrix
`G.convexAdjMatrix α`. -/
noncomputable def minAlphaEig (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : ℝ :=
  (G.isSymm_convexAdjMatrix α).minEigenvalue

/-- Definitional expansion of `minAlphaEig`. -/
theorem minAlphaEig_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    minAlphaEig G α = (G.isSymm_convexAdjMatrix α).minEigenvalue :=
  rfl

/-- The generalized $(\alpha, \beta, \gamma)$-spread objective
$\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$ of a finite simple graph `G`. -/
noncomputable def alphaBetaGammaObj (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ : ℝ) : ℝ :=
  maxAlphaEig G α - β * minAlphaEig G γ

/-- Definitional expansion of `alphaBetaGammaObj`. -/
theorem alphaBetaGammaObj_def (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ : ℝ) :
    alphaBetaGammaObj G α β γ = maxAlphaEig G α - β * minAlphaEig G γ :=
  rfl

/-- Predicate asserting that `G` is connected and maximizes `alphaBetaGammaObj H α β γ` over all
connected simple graphs `H` on the vertex type `V`. -/
def IsConnectedMaximizer (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ : ℝ) : Prop :=
  G.Connected ∧
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
      alphaBetaGammaObj H α β γ ≤ alphaBetaGammaObj G α β γ

/-- Definitional expansion of `IsConnectedMaximizer`. -/
theorem isConnectedMaximizer_def (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ : ℝ) :
    IsConnectedMaximizer G α β γ =
      (G.Connected ∧
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
          alphaBetaGammaObj H α β γ ≤ alphaBetaGammaObj G α β γ) :=
  rfl

/-- Unfolding characterization of `IsConnectedMaximizer`. -/
@[simp, grind =]
theorem isConnectedMaximizer_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α β γ : ℝ) :
    IsConnectedMaximizer G α β γ ↔
      G.Connected ∧
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected →
          alphaBetaGammaObj H α β γ ≤ alphaBetaGammaObj G α β γ :=
  Iff.rfl

/-- Every nonempty finite vertex type `V` admits a connected simple graph maximizing
`alphaBetaGammaObj` among all connected graphs on `V`. -/
theorem exists_isConnectedMaximizer [Nonempty V] (α β γ : ℝ) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), IsConnectedMaximizer G α β γ := by
  classical
  let connSet : Finset (SimpleGraph V) := Finset.univ.filter fun H : SimpleGraph V ↦ H.Connected
  have hne : connSet.Nonempty :=
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.connected_top⟩⟩
  obtain ⟨G, hG_mem, hG_max⟩ :=
    Finset.exists_max_image connSet (fun H ↦ alphaBetaGammaObj H α β γ) hne
  refine ⟨G, inferInstance, (Finset.mem_filter.mp hG_mem).2, fun H dH hH ↦ ?_⟩
  have hd : dH = Classical.decRel H.Adj := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  cases hd
  exact hG_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)

/-- Isomorphic finite simple graphs have equal largest $A_\alpha$-eigenvalues `maxAlphaEig`. -/
theorem Iso.maxAlphaEig_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    maxAlphaEig G α = maxAlphaEig H α :=
  maxEigenvalue_reindex e.toEquiv (G.isSymm_convexAdjMatrix α) (H.isSymm_convexAdjMatrix α)
    (e.reindex_convexAdjMatrix α)

/-- Isomorphic finite simple graphs have equal smallest $A_\alpha$-eigenvalues `minAlphaEig`. -/
theorem Iso.minAlphaEig_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α : ℝ) :
    minAlphaEig G α = minAlphaEig H α :=
  minEigenvalue_reindex e.toEquiv (G.isSymm_convexAdjMatrix α) (H.isSymm_convexAdjMatrix α)
    (e.reindex_convexAdjMatrix α)

/-- Isomorphic finite simple graphs have equal $(\alpha, \beta, \gamma)$-spread objectives
`alphaBetaGammaObj`. -/
theorem Iso.alphaBetaGammaObj_eq {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (α β γ : ℝ) :
    alphaBetaGammaObj G α β γ = alphaBetaGammaObj H α β γ := by
  rw [alphaBetaGammaObj_def, alphaBetaGammaObj_def, Iso.maxAlphaEig_eq e α, Iso.minAlphaEig_eq e γ]

/-- At $\alpha = 0$ on a nonempty finite vertex type, $\lambda_1^{(0)}(G)$ equals the adjacency
spectral radius `G.adjSpectralRadius`. -/
theorem maxAlphaEig_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxAlphaEig G 0 = G.adjSpectralRadius := by
  rw [maxAlphaEig_def, ← G.realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue le_rfl zero_le_one,
    G.convexAdjMatrix_zero, G.adjSpectralRadius_def]

/-- At $\alpha = 1 / 2$ on a nonempty finite vertex type, $2 \lambda_1^{(1/2)}(G)$ equals the
signless Laplacian spectral radius `G.signlessLapSpectralRadius`. -/
theorem two_mul_maxAlphaEig_half [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * maxAlphaEig G (1 / 2) = G.signlessLapSpectralRadius := by
  rw [G.signlessLapSpectralRadius_eq_maxEigenvalue]
  have hle : 2 * maxAlphaEig G (1 / 2) ≤ (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue := by
    obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_convexAdjMatrix (1 / 2)).exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hQv : G.signlessLapMatrix ℝ *ᵥ v = (2 * maxAlphaEig G (1 / 2)) • v := by
      rw [← G.two_smul_convexAdjMatrix_half, Matrix.smul_mulVec, heig, smul_smul, maxAlphaEig_def]
    exact ((G.isSymm_signlessLapMatrix ℝ).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hQv).2
  have hge : (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue ≤ 2 * maxAlphaEig G (1 / 2) := by
    obtain ⟨v, hv1, heig⟩ := (G.isSymm_signlessLapMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hAv : G.convexAdjMatrix (1 / 2) *ᵥ v =
        ((1 / 2) * (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue) • v := by
      rw [G.convexAdjMatrix_half, Matrix.smul_mulVec, heig, smul_smul]
    have hmem := (G.isSymm_convexAdjMatrix (1 / 2)).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hAv
    rw [← maxAlphaEig_def] at hmem
    linarith [hmem.2]
  exact le_antisymm hle hge

/-- At $\alpha = 1 / 2$ on a nonempty finite vertex type, $2 \lambda_n^{(1/2)}(G)$ equals the
smallest eigenvalue of the signless Laplacian matrix `G.signlessLapMatrix ℝ`. -/
theorem two_mul_minAlphaEig_half [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * minAlphaEig G (1 / 2) = (G.isSymm_signlessLapMatrix ℝ).minEigenvalue := by
  have hle : 2 * minAlphaEig G (1 / 2) ≤ (G.isSymm_signlessLapMatrix ℝ).minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := (G.isSymm_signlessLapMatrix ℝ).exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hAv : G.convexAdjMatrix (1 / 2) *ᵥ v =
        ((1 / 2) * (G.isSymm_signlessLapMatrix ℝ).minEigenvalue) • v := by
      rw [G.convexAdjMatrix_half, Matrix.smul_mulVec, heig, smul_smul]
    have hmem := (G.isSymm_convexAdjMatrix (1 / 2)).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hAv
    rw [← minAlphaEig_def] at hmem
    linarith [hmem.1]
  have hge : (G.isSymm_signlessLapMatrix ℝ).minEigenvalue ≤ 2 * minAlphaEig G (1 / 2) := by
    obtain ⟨v, hv1, heig⟩ :=
      (G.isSymm_convexAdjMatrix (1 / 2)).exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hQv : G.signlessLapMatrix ℝ *ᵥ v = (2 * minAlphaEig G (1 / 2)) • v := by
      rw [← G.two_smul_convexAdjMatrix_half, Matrix.smul_mulVec, heig, smul_smul, minAlphaEig_def]
    exact ((G.isSymm_signlessLapMatrix ℝ).eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hQv).1
  exact le_antisymm hle hge

end DefsAndSpecializations

/-! ### 2. Eigenvalue–Eigenvector Equation and Quadratic Forms (Section 2.2) -/

section EdgeWeights

variable {V : Type*}

/-- Unordered-pair quadratic summand $\alpha (x_u - x_v)^2 + 2 x_u x_v$ on `Sym2 V` appearing in
the edge-sum expansion of $\langle A_\alpha(G) x, x \rangle$. -/
def edgeAlphaTerm (α : ℝ) (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ α * (x u - x v) ^ 2 + 2 * x u * x v, fun u v ↦ by ring⟩

@[simp, grind =]
theorem edgeAlphaTerm_mk (α : ℝ) (x : V → ℝ) (u v : V) :
    edgeAlphaTerm α x s(u, v) = α * (x u - x v) ^ 2 + 2 * x u * x v :=
  rfl

/-- Unordered-pair squared-sum weight $(x_u + x_v)^2$ on `Sym2 V` appearing in the signless
Laplacian decomposition of $\langle A_\alpha(G) x, x \rangle$. -/
def edgeSumSq (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (x u + x v) ^ 2, fun u v ↦ by ring⟩

@[simp, grind =]
theorem edgeSumSq_mk (x : V → ℝ) (u v : V) :
    edgeSumSq x s(u, v) = (x u + x v) ^ 2 :=
  rfl

end EdgeWeights

section EigenvalueAndQuadraticForm

private lemma sum_edgeFinset_sym2Lift_eq_half_double_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ) (hsym : ∀ u v, f u v = f v u) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsym⟩ e) =
      (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) / 2 := by
  classical
  have hdart : (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0) =
      ∑ d : G.Dart, f d.fst d.snd := by
    calc (∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0)
        = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
            f p.1 p.2 := by rw [Finset.sum_filter, Finset.sum_product]
      _ = ∑ d : G.Dart, f d.fst d.snd := by
            refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
              (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun d _ ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rw [hdart, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := SimpleGraph.Dart.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  have htwo : ∀ e ∈ G.edgeFinset,
      (∑ d ∈ Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = e), f d.fst d.snd) =
        2 * Sym2.lift ⟨f, hsym⟩ e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      let d : G.Dart := ⟨(a, b), G.mem_edgeFinset.mp he⟩
      have hfib : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
        ext d'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact G.dart_edge_eq_iff d' d
      rw [hfib, Finset.sum_pair d.symm_ne.symm]
      simp only [d, SimpleGraph.Dart.symm, Prod.swap_prod_mk, Sym2.lift_mk]
      rw [hsym b a]
      ring
  rw [Finset.sum_congr rfl htwo, ← Finset.mul_sum]
  ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertexwise eigenvalue–eigenvector equation for $A_\alpha(G)$: if
`G.convexAdjMatrix α *ᵥ x = lam • x`, then at every vertex `u : V`,
`lam * x u = α * d(u) * x u + (1 - α) * ∑ v ∈ N(u), x v`. -/
theorem convexAdjMatrix_eigenvector_eq {G : SimpleGraph V} [DecidableRel G.Adj] {α lam : ℝ}
    {x : V → ℝ} (heig : G.convexAdjMatrix α *ᵥ x = lam • x) (u : V) :
    lam * x u = α * (G.degree u : ℝ) * x u + (1 - α) * ∑ v ∈ G.neighborFinset u, x v := by
  have h := congrFun heig u
  rw [G.convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

/-- Equivalence between the matrix eigenvector equation `G.convexAdjMatrix α *ᵥ x = lam • x` and
the vertexwise eigenvalue–eigenvector equations over all `u : V`. -/
theorem convexAdjMatrix_mulVec_eq_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj] (α lam : ℝ)
    (x : V → ℝ) :
    G.convexAdjMatrix α *ᵥ x = lam • x ↔
      ∀ u : V, lam * x u =
        α * (G.degree u : ℝ) * x u + (1 - α) * ∑ v ∈ G.neighborFinset u, x v := by
  refine ⟨fun heig u ↦ convexAdjMatrix_eigenvector_eq heig u, fun h ↦ ?_⟩
  ext u
  rw [G.convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ← h u]

/-- Edge-sum representation of the quadratic form $\langle A_\alpha(G) x, x \rangle$:
`x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) = ∑ e ∈ G.edgeFinset, edgeAlphaTerm α x e`. -/
theorem dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) = ∑ e ∈ G.edgeFinset, edgeAlphaTerm α x e := by
  rw [edgeAlphaTerm, sum_edgeFinset_sym2Lift_eq_half_double_sum]
  simp only [SimpleGraph.convexAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, SimpleGraph.dotProduct_mulVec_degMatrix,
    SimpleGraph.dotProduct_mulVec_adjMatrix]
  have hdeg : (∑ u : V, (G.degree u : ℝ) * x u * x u) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) / 2 := by
    have h1 : (∑ u : V, (G.degree u : ℝ) * x u * x u) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [G.degree_eq_sum_if_adj, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [G.adj_comm]
    have hadd : (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 else 0) +
          ∑ u : V, ∑ v : V, if G.Adj u v then x v ^ 2 else 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
    rw [hadd, h2, h1]
    ring
  rw [hdeg]
  have hsum :
      α * (∑ u : V, ∑ v : V, if G.Adj u v then x u ^ 2 + x v ^ 2 else 0) +
          2 * (1 - α) * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then α * (x u - x v) ^ 2 + 2 * x u * x v else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  linarith

/-- Equivalent signless-Laplacian quadratic form identity for $A_\alpha(G)$:
`x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) = (2 * α - 1) * ∑ u, d(u) * x u ^ 2 + (1 - α) * ∑ e ∈ E(G),
(x_u + x_v)^2`. -/
theorem dotProduct_convexAdjMatrix_mulVec_eq_deg_add_sum_sq (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) =
      (2 * α - 1) * (∑ u : V, (G.degree u : ℝ) * x u ^ 2) +
        (1 - α) * ∑ e ∈ G.edgeFinset, edgeSumSq x e := by
  rw [G.convexAdjMatrix_eq_add_signlessLapMatrix α, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    SimpleGraph.dotProduct_mulVec_degMatrix, G.dotProduct_signlessLapMatrix_mulVec, edgeSumSq,
    sum_edgeFinset_sym2Lift_eq_half_double_sum]
  congr 2
  exact Finset.sum_congr rfl fun u _ ↦ by ring

end EigenvalueAndQuadraticForm

/-! ### 3. Rayleigh Principle, Basic Properties of $A_\alpha(G)$, and Huang–Lin–Xue Bound -/

section EdgeDiffDefs

variable {V : Type*}

/-- Edgewise difference weight
$\alpha (x_u - x_v)^2 - \beta \gamma (z_u - z_v)^2 + 2 (x_u x_v - \beta z_u z_v)$ on `Sym2 V` for
the variational formula of $\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$. -/
def edgeDiffWeight (α β γ : ℝ) (x z : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦
    α * (x u - x v) ^ 2 - β * γ * (z u - z v) ^ 2 + 2 * (x u * x v - β * (z u * z v)),
    fun u v ↦ by ring⟩

@[simp, grind =]
theorem edgeDiffWeight_mk (α β γ : ℝ) (x z : V → ℝ) (u v : V) :
    edgeDiffWeight α β γ x z s(u, v) =
      α * (x u - x v) ^ 2 - β * γ * (z u - z v) ^ 2 + 2 * (x u * x v - β * (z u * z v)) :=
  rfl

/-- Pairwise edge-switching variation
$\alpha (x_u - x_v)^2 - \beta \gamma (z_u - z_v)^2 + 2 (x_u x_v - \beta z_u z_v)$ at vertices
`u, v : V`. -/
def pairSwitchVal (α β γ : ℝ) (x z : V → ℝ) (u v : V) : ℝ :=
  α * (x u - x v) ^ 2 - β * γ * (z u - z v) ^ 2 + 2 * (x u * x v - β * (z u * z v))

/-- Definitional expansion of `pairSwitchVal`. -/
theorem pairSwitchVal_def (α β γ : ℝ) (x z : V → ℝ) (u v : V) :
    pairSwitchVal α β γ x z u v =
      α * (x u - x v) ^ 2 - β * γ * (z u - z v) ^ 2 + 2 * (x u * x v - β * (z u * z v)) :=
  rfl

/-- Symmetry of `pairSwitchVal` in `u` and `v`. -/
theorem pairSwitchVal_comm (α β γ : ℝ) (x z : V → ℝ) (u v : V) :
    pairSwitchVal α β γ x z u v = pairSwitchVal α β γ x z v u := by
  simp only [pairSwitchVal_def]
  ring

/-- Compatibility between `edgeDiffWeight` on `s(u, v)` and `pairSwitchVal`. -/
theorem edgeDiffWeight_mk_eq_pairSwitchVal (α β γ : ℝ) (x z : V → ℝ) (u v : V) :
    edgeDiffWeight α β γ x z s(u, v) = pairSwitchVal α β γ x z u v :=
  rfl

end EdgeDiffDefs

section RayleighAndBasicProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rayleigh supremum principle for $\lambda_1^{(\alpha)}(G)$ on the Euclidean unit sphere. -/
theorem maxAlphaEig_eq_sSup_unitSphere [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    maxAlphaEig G α =
      sSup ((fun x : V → ℝ ↦ x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨x, hx1, heig⟩ := (G.isSymm_convexAdjMatrix α).exists_unit_eigenvector_maxEigenvalue
    refine ⟨x, hx1, ?_⟩
    dsimp only
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one, maxAlphaEig_def]
  · rintro _ ⟨x, hx1, rfl⟩
    have h := (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul x
    rwa [hx1, mul_one, ← maxAlphaEig_def] at h

/-- Rayleigh infimum principle for $\lambda_n^{(\alpha)}(G)$ on the Euclidean unit sphere. -/
theorem minAlphaEig_eq_sInf_unitSphere [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    minAlphaEig G α =
      sInf ((fun x : V → ℝ ↦ x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x)) '' {x : V → ℝ | x ⬝ᵥ x = 1}) := by
  symm
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨x, hx1, heig⟩ := (G.isSymm_convexAdjMatrix α).exists_unit_eigenvector_minEigenvalue
    refine ⟨x, hx1, ?_⟩
    dsimp only
    rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one, minAlphaEig_def]
  · rintro _ ⟨x, hx1, rfl⟩
    have h := (G.isSymm_convexAdjMatrix α).minEigenvalue_mul_dotProduct_le x
    rwa [hx1, mul_one, ← minAlphaEig_def] at h

/-- Equality characterization in Rayleigh's supremum principle: a unit vector `x` satisfies
`maxAlphaEig G α = x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x)` if and only if `x` is an eigenvector of
`G.convexAdjMatrix α` for `maxAlphaEig G α`. -/
theorem maxAlphaEig_eq_dotProduct_iff {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {x : V → ℝ} (hx : x ⬝ᵥ x = 1) :
    maxAlphaEig G α = x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) ↔
      G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x := by
  refine ⟨fun heq ↦ ?_, fun heig ↦ ?_⟩
  · refine (G.isSymm_convexAdjMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct ?_
    rw [← heq, hx, mul_one, maxAlphaEig_def]
  · rw [heig, dotProduct_smul, smul_eq_mul, hx, mul_one]

/-- Equality characterization in Rayleigh's infimum principle: a unit vector `x` satisfies
`minAlphaEig G α = x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x)` if and only if `x` is an eigenvector of
`G.convexAdjMatrix α` for `minAlphaEig G α`. -/
theorem minAlphaEig_eq_dotProduct_iff {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    {x : V → ℝ} (hx : x ⬝ᵥ x = 1) :
    minAlphaEig G α = x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) ↔
      G.convexAdjMatrix α *ᵥ x = minAlphaEig G α • x := by
  have : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp at hx
  refine ⟨fun heq ↦ ?_, fun heig ↦ ?_⟩
  · refine mulVec_eq_minEigenvalue_smul_of_dotProduct (G.isSymm_convexAdjMatrix α) ?_
    rw [← heq, hx, mul_one, minAlphaEig_def]
  · rw [heig, dotProduct_smul, smul_eq_mul, hx, mul_one]

/-- Positive semidefiniteness of $A_\alpha(G)$ for $\alpha \ge 1 / 2$. -/
theorem posSemidef_convexAdjMatrix_of_half_le (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    (G.convexAdjMatrix α).PosSemidef :=
  G.posSemidef_convexAdjMatrix hα

/-- On a nonempty finite vertex type, $\lambda_n^{(\alpha)}(G) \ge 0$ whenever
$\alpha \ge 1 / 2$. -/
theorem minAlphaEig_nonneg_of_half_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα : 1 / 2 ≤ α) :
    0 ≤ minAlphaEig G α := by
  obtain ⟨z, hz1, heig⟩ := (G.isSymm_convexAdjMatrix α).exists_unit_eigenvector_minEigenvalue
  have hpsd := G.posSemidef_convexAdjMatrix hα
  have hnn : 0 ≤ z ⬝ᵥ (G.convexAdjMatrix α *ᵥ z) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z
  rwa [heig, dotProduct_smul, smul_eq_mul, hz1, mul_one, ← minAlphaEig_def] at hnn

/-- Unconditional minimum-degree upper bound $\lambda_n^{(\alpha)}(G) \le \alpha \cdot \delta(G)$
for any nonempty finite simple graph `G` and any real parameter `α`. -/
theorem minAlphaEig_le_mul_minDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    minAlphaEig G α ≤ α * (G.minDegree : ℝ) := by
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  let e : V → ℝ := Pi.single u 1
  have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
  have hquad : e ⬝ᵥ (G.convexAdjMatrix α *ᵥ e) = α * (G.minDegree : ℝ) := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, hu]
  have hle := (G.isSymm_convexAdjMatrix α).minEigenvalue_mul_dotProduct_le e
  rwa [he1, mul_one, hquad, ← minAlphaEig_def] at hle

/-- Strict minimum-degree upper bound $\lambda_n^{(\alpha)}(G) < \alpha \cdot \delta(G)$ whenever
$\alpha < 1$ and $G$ has positive minimum degree $\delta(G) > 0$. -/
theorem minAlphaEig_lt_mul_minDegree {G : SimpleGraph V} [DecidableRel G.Adj] {α : ℝ}
    (hα1 : α < 1) (hδ : 0 < G.minDegree) :
    minAlphaEig G α < α * (G.minDegree : ℝ) := by
  have : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    simp [SimpleGraph.minDegree] at hδ
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hdeg_pos : 0 < G.degree u := hu ▸ hδ
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
  obtain ⟨v, hv_mem⟩ := hdeg_pos
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
  have hne : v ≠ u := (G.ne_of_adj huv).symm
  refine lt_of_le_of_ne (minAlphaEig_le_mul_minDegree G α) fun heq ↦ ?_
  let e : V → ℝ := Pi.single u 1
  have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
  have hquad : e ⬝ᵥ (G.convexAdjMatrix α *ᵥ e) = α * (G.minDegree : ℝ) := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, hu]
  have heig := (minAlphaEig_eq_dotProduct_iff he1).mp (heq.trans hquad.symm)
  have hrow := convexAdjMatrix_eigenvector_eq heig v
  have hsum : ∑ w ∈ G.neighborFinset v, e w = 1 := by
    rw [Finset.sum_eq_single u]
    · simp [e]
    · intro w _ hwu; simp [e, hwu]
    · intro hunot; exact absurd ((G.mem_neighborFinset v u).mpr huv.symm) hunot
  simp only [e, Pi.single_eq_of_ne hne, mul_zero, zero_add, hsum, mul_one] at hrow
  linarith

/-- Connected-graph form of the strict minimum-degree bound: for every connected graph `G` on at
least `2` vertices and $\alpha < 1$, $\lambda_n^{(\alpha)}(G) < \alpha \cdot \delta(G)$. -/
theorem Connected.minAlphaEig_lt_mul_minDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) {α : ℝ} (hα1 : α < 1) :
    minAlphaEig G α < α * (G.minDegree : ℝ) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ w _ hadj _ =>
    have hdeg_pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
    exact Papers.arxiv_2412_14789.minAlphaEig_lt_mul_minDegree hα1 (hu ▸ hdeg_pos)

/-- Boundary equality witness on `Fin 2`: on the edgeless 2-vertex graph `⊥ : SimpleGraph (Fin 2)`
($\delta = 0$), $\lambda_n^{(\alpha)}(\bot) = 0 = \alpha \cdot \delta(\bot)$ for all $\alpha$. -/
theorem minAlphaEig_eq_mul_minDegree_bot_fin_two (α : ℝ) :
    minAlphaEig (⊥ : SimpleGraph (Fin 2)) α =
      α * ((⊥ : SimpleGraph (Fin 2)).minDegree : ℝ) := by
  have hdeg : (⊥ : SimpleGraph (Fin 2)).minDegree = 0 := by decide
  have hle := minAlphaEig_le_mul_minDegree (⊥ : SimpleGraph (Fin 2)) α
  rw [hdeg, Nat.cast_zero, mul_zero] at hle ⊢
  have hge : 0 ≤ minAlphaEig (⊥ : SimpleGraph (Fin 2)) α := by
    rw [minAlphaEig_def]
    refine (SimpleGraph.isSymm_convexAdjMatrix (⊥ : SimpleGraph (Fin 2)) α
      ).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp [SimpleGraph.convexAdjMatrix_bot]
  exact le_antisymm hle hge

/-- Boundary equality witness on `Fin 1`: on the connected 1-vertex graph `⊤ : SimpleGraph (Fin 1)`
($\delta = 0$), $\lambda_n^{(\alpha)}(\top) = 0 = \alpha \cdot \delta(\top)$ for all $\alpha$. -/
theorem minAlphaEig_eq_mul_minDegree_top_fin_one (α : ℝ) :
    minAlphaEig (⊤ : SimpleGraph (Fin 1)) α =
      α * ((⊤ : SimpleGraph (Fin 1)).minDegree : ℝ) := by
  have hdeg : (⊤ : SimpleGraph (Fin 1)).minDegree = 0 := by decide
  have hd0 : (⊤ : SimpleGraph (Fin 1)).degree 0 = 0 := by decide
  have hmat : (⊤ : SimpleGraph (Fin 1)).convexAdjMatrix α = 0 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, SimpleGraph.convexAdjMatrix_apply_self,
      Matrix.zero_apply, hd0, Nat.cast_zero, mul_zero]
  have hle := minAlphaEig_le_mul_minDegree (⊤ : SimpleGraph (Fin 1)) α
  rw [hdeg, Nat.cast_zero, mul_zero] at hle ⊢
  have hge : 0 ≤ minAlphaEig (⊤ : SimpleGraph (Fin 1)) α := by
    rw [minAlphaEig_def]
    refine (SimpleGraph.isSymm_convexAdjMatrix (⊤ : SimpleGraph (Fin 1)) α
      ).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp [hmat]
  exact le_antisymm hle hge

/-- Difference of $A_\alpha$- and $\beta$-weighted $A_\gamma$-quadratic forms expressed as a single
sum over `G.edgeFinset`. -/
theorem dotProduct_convexAdjMatrix_sub_mul_eq_sum_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β γ : ℝ) (x z : V → ℝ) :
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) - β * (z ⬝ᵥ (G.convexAdjMatrix γ *ᵥ z)) =
      ∑ e ∈ G.edgeFinset, edgeDiffWeight α β γ x z e := by
  rw [dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset G α x,
    dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset G γ z, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp only [edgeAlphaTerm_mk, edgeDiffWeight_mk]; ring

/-- For unit vectors `x` and `z` and `0 ≤ β`, the edge-sum of `edgeDiffWeight` is bounded above by
`alphaBetaGammaObj G α β γ`. -/
theorem sum_edgeDiffWeight_le_alphaBetaGammaObj (G : SimpleGraph V) [DecidableRel G.Adj]
    {α β γ : ℝ} (hβ : 0 ≤ β) {x z : V → ℝ} (hx : x ⬝ᵥ x = 1) (hz : z ⬝ᵥ z = 1) :
    ∑ e ∈ G.edgeFinset, edgeDiffWeight α β γ x z e ≤ alphaBetaGammaObj G α β γ := by
  rw [← dotProduct_convexAdjMatrix_sub_mul_eq_sum_edgeFinset, alphaBetaGammaObj_def]
  have h1 := (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul x
  have h2 := (G.isSymm_convexAdjMatrix γ).minEigenvalue_mul_dotProduct_le z
  rw [hx, mul_one, ← maxAlphaEig_def] at h1
  rw [hz, mul_one, ← minAlphaEig_def] at h2
  linarith [mul_le_mul_of_nonneg_left h2 hβ]

/-- Evaluation of `∑ e ∈ G.edgeFinset, edgeDiffWeight α β γ x z e` at unit eigenvectors `x` of
`maxAlphaEig G α` and `z` of `minAlphaEig G γ`. -/
theorem sum_edgeDiffWeight_eq_alphaBetaGammaObj {G : SimpleGraph V} [DecidableRel G.Adj]
    {α γ : ℝ} (β : ℝ) {x z : V → ℝ} (hx1 : x ⬝ᵥ x = 1)
    (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x) (hz1 : z ⬝ᵥ z = 1)
    (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z) :
    ∑ e ∈ G.edgeFinset, edgeDiffWeight α β γ x z e = alphaBetaGammaObj G α β γ := by
  rw [← dotProduct_convexAdjMatrix_sub_mul_eq_sum_edgeFinset, hx_eig, hz_eig,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1, hz1, mul_one, mul_one,
    alphaBetaGammaObj_def]

/-- Joint unit-sphere variational formula for
$\lambda_1^{(\alpha)}(G) - \beta \cdot \lambda_n^{(\gamma)}(G)$ when `0 ≤ β`. -/
theorem alphaBetaGammaObj_eq_sSup_unitSphere_prod [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α β γ : ℝ} (hβ : 0 ≤ β) :
    alphaBetaGammaObj G α β γ =
      sSup ((fun p : (V → ℝ) × (V → ℝ) ↦
        ∑ e ∈ G.edgeFinset, edgeDiffWeight α β γ p.1 p.2 e) ''
          {p : (V → ℝ) × (V → ℝ) | p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1}) := by
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨x, hx1, hx_eig⟩ := (G.isSymm_convexAdjMatrix α).exists_unit_eigenvector_maxEigenvalue
    obtain ⟨z, hz1, hz_eig⟩ := (G.isSymm_convexAdjMatrix γ).exists_unit_eigenvector_minEigenvalue
    exact ⟨(x, z), ⟨hx1, hz1⟩, sum_edgeDiffWeight_eq_alphaBetaGammaObj β hx1 hx_eig hz1 hz_eig⟩
  · rintro _ ⟨⟨x, z⟩, ⟨hx1, hz1⟩, rfl⟩
    exact sum_edgeDiffWeight_le_alphaBetaGammaObj G hβ hx1 hz1

/-- On a nonempty finite vertex type, for $0 \le \alpha \le 1$, the largest $A_\alpha$-eigenvalue is
at most the maximum degree $\Delta(G)$. -/
theorem maxAlphaEig_le_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    maxAlphaEig G α ≤ (G.maxDegree : ℝ) := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hxu_pos : 0 < x u := by
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hx_ne
    exact lt_of_lt_of_le ((hx_nn w).lt_of_ne' hw) (hu_max w (Finset.mem_univ w))
  have hrow := convexAdjMatrix_eigenvector_eq heig u
  rw [← maxAlphaEig_def] at hrow
  have hsum_le : ∑ v ∈ G.neighborFinset u, x v ≤ (G.degree u : ℝ) * x u := by
    calc ∑ v ∈ G.neighborFinset u, x v
        ≤ ∑ _v ∈ G.neighborFinset u, x u :=
            Finset.sum_le_sum fun v _ ↦ hu_max v (Finset.mem_univ v)
      _ = (G.degree u : ℝ) * x u := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hmul_le : maxAlphaEig G α * x u ≤ (G.maxDegree : ℝ) * x u := by
    have hdeg_le : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree u)
    have h1 := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hα1)
    have h2 := mul_le_mul_of_nonneg_right hdeg_le hxu_pos.le
    linarith
  exact le_of_mul_le_mul_right hmul_le hxu_pos

/-- Quadratic form of the Huang–Lin–Xue (2020) upper bound on $\lambda_1^{(\alpha)}(G)$ for
$0 \le \alpha \le 1$:
`maxAlphaEig G α ^ 2 - (1 - α) * (δ - 1) * maxAlphaEig G α ≤ α * Δ ^ 2 + (1 - α) * (2m - (n - 1)δ)`.
-/
theorem maxAlphaEig_sq_sub_le [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    maxAlphaEig G α ^ 2 - (1 - α) * ((G.minDegree : ℝ) - 1) * maxAlphaEig G α ≤
      α * (G.maxDegree : ℝ) ^ 2 +
        (1 - α) * (2 * (G.edgeFinset.card : ℝ) -
          ((Fintype.card V : ℝ) - 1) * (G.minDegree : ℝ)) := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
  rw [← maxAlphaEig_def] at heig
  set ρ : ℝ := maxAlphaEig G α
  set S : ℝ := ∑ i : V, x i
  have hS_pos : 0 < S := by
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
    obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hx_ne
    exact lt_of_lt_of_le ((hx_nn w₀).lt_of_ne' hw₀)
      (Finset.single_le_sum (fun w _ ↦ hx_nn w) (Finset.mem_univ w₀))
  have hA1 : G.convexAdjMatrix α *ᵥ (1 : V → ℝ) = fun i ↦ (G.degree i : ℝ) := by
    ext i
    rw [G.convexAdjMatrix_mulVec_apply]
    simp only [Pi.one_apply, mul_one, Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    ring
  have hdx : ∑ j : V, (G.degree j : ℝ) * x j = ρ * S := by
    have hcomm : x ⬝ᵥ (G.convexAdjMatrix α *ᵥ (1 : V → ℝ)) =
        (G.convexAdjMatrix α *ᵥ x) ⬝ᵥ (1 : V → ℝ) :=
      (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_comm.trans
        (dotProduct_comm (1 : V → ℝ) (G.convexAdjMatrix α *ᵥ x))
    rw [hA1, heig, smul_dotProduct, smul_eq_mul] at hcomm
    calc ∑ j : V, (G.degree j : ℝ) * x j
        = x ⬝ᵥ (fun j ↦ (G.degree j : ℝ)) := by
            simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ρ * (x ⬝ᵥ (1 : V → ℝ)) := hcomm
      _ = ρ * S := by simp [dotProduct, S]
  have hquad_d :
      ∑ i : V, x i * (G.convexAdjMatrix α *ᵥ fun j ↦ (G.degree j : ℝ)) i = ρ ^ 2 * S := by
    change x ⬝ᵥ (G.convexAdjMatrix α *ᵥ fun j ↦ (G.degree j : ℝ)) = ρ ^ 2 * S
    have hcomm : x ⬝ᵥ (G.convexAdjMatrix α *ᵥ fun j ↦ (G.degree j : ℝ)) =
        (G.convexAdjMatrix α *ᵥ x) ⬝ᵥ (fun j ↦ (G.degree j : ℝ)) :=
      (G.isSymm_convexAdjMatrix α).dotProduct_mulVec_comm.trans
        (dotProduct_comm (fun j ↦ (G.degree j : ℝ)) (G.convexAdjMatrix α *ᵥ x))
    rw [hcomm, heig, smul_dotProduct, smul_eq_mul]
    have hxd : x ⬝ᵥ (fun j ↦ (G.degree j : ℝ)) = ρ * S := by
      rw [← hdx, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hxd]; ring
  have h2e : (∑ j : V, (G.degree j : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hnbr_deg : ∀ i : V,
      ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ) ≤
        2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (G.minDegree : ℝ) +
          ((G.minDegree : ℝ) - 1) * (G.degree i : ℝ) := fun i ↦ by
    let closed : Finset V := insert i (G.neighborFinset i)
    let rest : Finset V := Finset.univ \ closed
    have hnotMem : i ∉ G.neighborFinset i := by simp
    have hcard_closed : closed.card = G.degree i + 1 := by
      rw [Finset.card_insert_of_notMem hnotMem, G.card_neighborFinset_eq_degree]
    have hcard_rest : rest.card + closed.card = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ closed), Finset.card_univ]
      exact Nat.sub_add_cancel (Finset.card_le_univ closed)
    have hcard_rest_real :
        (rest.card : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree i : ℝ) := by
      have h1 : (rest.card : ℝ) + ((G.degree i : ℝ) + 1) = (Fintype.card V : ℝ) := by
        exact_mod_cast (hcard_closed ▸ hcard_rest)
      linarith
    have hsum_split :=
      (Finset.sum_sdiff (s₁ := closed) (s₂ := Finset.univ) (Finset.subset_univ _)
        (f := fun j ↦ (G.degree j : ℝ))).symm
    rw [Finset.sum_insert hnotMem] at hsum_split
    have hrest_ge : (rest.card : ℝ) * (G.minDegree : ℝ) ≤ ∑ j ∈ rest, (G.degree j : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := rest) fun j _ ↦ Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree j)
    rw [hcard_rest_real] at hrest_ge
    linarith
  let C : ℝ := α * (G.maxDegree : ℝ) ^ 2 +
    (1 - α) * (2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) * (G.minDegree : ℝ))
  let D : ℝ := (1 - α) * ((G.minDegree : ℝ) - 1)
  have hrow_le : ∀ i : V,
      (G.convexAdjMatrix α *ᵥ fun j ↦ (G.degree j : ℝ)) i ≤ C + D * (G.degree i : ℝ) := fun i ↦ by
    rw [G.convexAdjMatrix_mulVec_apply]
    have hdeg_sq : (G.degree i : ℝ) * (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) ^ 2 := by
      have hd : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) :=
        Nat.cast_le.mpr (G.degree_le_maxDegree i)
      have h0 : (0 : ℝ) ≤ (G.degree i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hdeg_sq hα0
    have h2 := mul_le_mul_of_nonneg_left (hnbr_deg i) (sub_nonneg.mpr hα1)
    dsimp only [C, D]
    linarith
  have hmul : ρ ^ 2 * S ≤ C * S + D * (ρ * S) := by
    calc ρ ^ 2 * S
        = ∑ i : V, x i * (G.convexAdjMatrix α *ᵥ fun j ↦ (G.degree j : ℝ)) i := hquad_d.symm
      _ ≤ ∑ i : V, x i * (C + D * (G.degree i : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow_le i) (hx_nn i)
      _ = C * S + D * ∑ i : V, (G.degree i : ℝ) * x i := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have hC : (∑ i : V, x i * C) = C * S := by rw [← Finset.sum_mul, mul_comm]
            have hD : (∑ i : V, x i * (D * (G.degree i : ℝ))) =
                D * ∑ i : V, (G.degree i : ℝ) * x i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hC, hD]
      _ = C * S + D * (ρ * S) := by rw [hdx]
  exact le_of_mul_le_mul_right (by linarith : (ρ ^ 2 - D * ρ) * S ≤ C * S) hS_pos

/-- **Huang–Lin–Xue (2020) upper bound** on the largest $A_\alpha$-eigenvalue $\lambda_1^{(\alpha)}$
in terms of vertex count, edge count, minimum degree, and maximum degree for $0 \le \alpha < 1$. -/
theorem maxAlphaEig_le_huangLinXue [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    maxAlphaEig G α ≤
      ((1 - α) * ((G.minDegree : ℝ) - 1) +
        Real.sqrt ((1 - α) ^ 2 * ((G.minDegree : ℝ) - 1) ^ 2 +
          4 * (α * (G.maxDegree : ℝ) ^ 2 +
            (1 - α) * (2 * (G.edgeFinset.card : ℝ) -
              ((Fintype.card V : ℝ) - 1) * (G.minDegree : ℝ))))) / 2 := by
  have hq := maxAlphaEig_sq_sub_le G hα0 hα1.le
  have hsq :
      (2 * maxAlphaEig G α - (1 - α) * ((G.minDegree : ℝ) - 1)) ^ 2 ≤
        (1 - α) ^ 2 * ((G.minDegree : ℝ) - 1) ^ 2 +
          4 * (α * (G.maxDegree : ℝ) ^ 2 +
            (1 - α) * (2 * (G.edgeFinset.card : ℝ) -
              ((Fintype.card V : ℝ) - 1) * (G.minDegree : ℝ))) := by
    nlinarith
  linarith [Real.le_sqrt_of_sq_le hsq]

end RayleighAndBasicProperties

/-! ### 4. Preliminary Extremal Lemmas (Section 3.1) -/

section KiteWitnessBase

private def kiteWitness {V : Type*} (w₀ u₀ : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a ≠ w₀ ∧ b ≠ w₀) ∨ (a = u₀ ∧ b = w₀) ∨ (b = u₀ ∧ a = w₀))
  symm := ⟨fun _ _ ⟨hab, h⟩ ↦ ⟨hab.symm, by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma kiteWitness_adj {V : Type*} (w₀ u₀ a b : V) :
    (kiteWitness w₀ u₀).Adj a b ↔
      a ≠ b ∧ ((a ≠ w₀ ∧ b ≠ w₀) ∨ (a = u₀ ∧ b = w₀) ∨ (b = u₀ ∧ a = w₀)) :=
  Iff.rfl

private lemma connected_kiteWitness {V : Type*} {w₀ u₀ : V} (huw : u₀ ≠ w₀) :
    (kiteWitness w₀ u₀).Connected := by
  classical
  have : Nonempty V := ⟨w₀⟩
  have hadj_uw : (kiteWitness w₀ u₀).Adj u₀ w₀ := ⟨huw, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hreach_u₀ : ∀ a : V, (kiteWitness w₀ u₀).Reachable u₀ a := fun a ↦ by
    by_cases hau : a = u₀
    · subst hau; exact SimpleGraph.Reachable.refl a
    · by_cases haw : a = w₀
      · subst haw; exact hadj_uw.reachable
      · exact (show (kiteWitness w₀ u₀).Adj u₀ a from ⟨Ne.symm hau, Or.inl ⟨huw, haw⟩⟩).reachable
  exact ⟨fun a b ↦ (hreach_u₀ a).symm.trans (hreach_u₀ b)⟩

private lemma maxDegree_le_card_sub_one_real {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have hlt : G.maxDegree ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt G.maxDegree_lt_card_verts
  have hc : (G.maxDegree : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hlt
  rwa [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hc

end KiteWitnessBase

section PreliminaryLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

private instance instDecidableRelKiteWitness (w₀ u₀ : V) :
    DecidableRel (kiteWitness w₀ u₀).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ _))

private lemma neighborFinset_kiteWitness_pendant {w₀ u₀ : V} (huw : u₀ ≠ w₀) :
    (kiteWitness w₀ u₀).neighborFinset w₀ = {u₀} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, kiteWitness_adj]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rcases h with ⟨hw, -⟩ | ⟨h1, -⟩ | ⟨hv_eq, -⟩
    · exact absurd rfl hw
    · exact absurd h1.symm huw
    · exact hv_eq
  · subst hv
    exact ⟨huw.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma minDegree_kiteWitness {w₀ u₀ : V} (huw : u₀ ≠ w₀) :
    (kiteWitness w₀ u₀).minDegree = 1 := by
  have : Nonempty V := ⟨w₀⟩
  have : Nontrivial V := ⟨⟨u₀, w₀, huw⟩⟩
  have hdeg_w₀ : (kiteWitness w₀ u₀).degree w₀ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_kiteWitness_pendant huw,
      Finset.card_singleton]
  have hle : (kiteWitness w₀ u₀).minDegree ≤ 1 :=
    hdeg_w₀ ▸ (kiteWitness w₀ u₀).minDegree_le_degree w₀
  obtain ⟨x, hx⟩ := (kiteWitness w₀ u₀).exists_minimal_degree_vertex
  obtain ⟨v, hvx⟩ := exists_ne x
  obtain ⟨p⟩ := connected_kiteWitness huw x v
  cases p with
  | nil => exact absurd rfl hvx
  | @cons _ z _ hadj _ =>
    have hpos : 0 < (kiteWitness w₀ u₀).degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨z, ((kiteWitness w₀ u₀).mem_neighborFinset x z).mpr hadj⟩
    omega

private lemma card_sub_two_lt_maxAlphaEig_kiteWitness {w₀ u₀ : V} (huw : u₀ ≠ w₀) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (Fintype.card V : ℝ) - 2 < maxAlphaEig (kiteWitness w₀ u₀) α := by
  have : Nonempty V := ⟨w₀⟩
  let S : Finset V := Finset.univ.erase w₀
  have hu₀_mem : u₀ ∈ S := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u₀⟩
  have hS_card_nat : S.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
  have hS_pos_nat : 0 < S.card := Finset.card_pos.mpr ⟨u₀, hu₀_mem⟩
  have hcard_ge_two : 2 ≤ Fintype.card V := by omega
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos_nat
  let c : ℝ := 1 / Real.sqrt (S.card : ℝ)
  have hc_pos : 0 < c := div_pos one_pos (Real.sqrt_pos.mpr hS_pos)
  have hc_sq : c ^ 2 * (S.card : ℝ) = 1 := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt hS_pos.le]
    exact div_mul_cancel₀ 1 hS_pos.ne'
  let y : V → ℝ := fun v ↦ if v = w₀ then 0 else c
  have hy1 : y ⬝ᵥ y = 1 := by
    calc y ⬝ᵥ y
        = ∑ v ∈ insert w₀ S, y v * y v := by rw [Finset.insert_erase (Finset.mem_univ w₀)]; rfl
      _ = y w₀ * y w₀ + ∑ v ∈ S, y v * y v :=
            Finset.sum_insert (Finset.notMem_erase w₀ Finset.univ)
      _ = ∑ _v ∈ S, c ^ 2 := by
            have h0 : y w₀ = 0 := by simp [y]
            rw [h0, mul_zero, zero_add]
            exact Finset.sum_congr rfl fun v hv ↦ by simp [y, (Finset.mem_erase.mp hv).1, sq]
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hc_sq]
  let K := kiteWitness w₀ u₀
  have hsum_N : ∀ v ∈ S, ∑ z ∈ K.neighborFinset v, y z = ((Fintype.card V : ℝ) - 2) * c := by
    intro v hv
    have hvw : v ≠ w₀ := (Finset.mem_erase.mp hv).1
    have hsub : S.erase v ⊆ K.neighborFinset v := fun z hz ↦ by
      obtain ⟨hzv, hzS⟩ := Finset.mem_erase.mp hz
      exact (K.mem_neighborFinset v z).mpr ⟨hzv.symm, Or.inl ⟨hvw, (Finset.mem_erase.mp hzS).1⟩⟩
    have hdiff : ∀ z ∈ K.neighborFinset v, z ∉ S.erase v → y z = 0 := fun z hz hnot ↦ by
      have hadj : K.Adj v z := (K.mem_neighborFinset v z).mp hz
      by_cases hzw : z = w₀
      · simp [y, hzw]
      · exact absurd
          (Finset.mem_erase.mpr ⟨hadj.1.symm, Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩⟩) hnot
    rw [← Finset.sum_subset hsub hdiff]
    have hconst : ∑ z ∈ S.erase v, y z = ∑ _z ∈ S.erase v, c :=
      Finset.sum_congr rfl fun z hz ↦ by
        simp [y, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.card_erase_of_mem hv, hS_card_nat,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega, Nat.cast_sub hcard_ge_two]
    norm_num
  have hdeg_u₀ : (K.degree u₀ : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have hNu₀ : K.neighborFinset u₀ = Finset.univ.erase u₀ := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, kiteWitness_adj]
      refine ⟨fun h ↦ ⟨h.1.symm, Finset.mem_univ z⟩, fun ⟨hzu, _⟩ ↦ ⟨hzu.symm, ?_⟩⟩
      by_cases hzw : z = w₀
      · exact Or.inr (Or.inl ⟨rfl, hzw⟩)
      · exact Or.inl ⟨huw, hzw⟩
    rw [← K.card_neighborFinset_eq_degree, hNu₀, Finset.card_erase_of_mem (Finset.mem_univ u₀),
      Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  have hdeg_ge : ∀ v ∈ S, (Fintype.card V : ℝ) - 2 ≤ (K.degree v : ℝ) := fun v hv ↦ by
    have hvw : v ≠ w₀ := (Finset.mem_erase.mp hv).1
    have hsub : S.erase v ⊆ K.neighborFinset v := fun z hz ↦ by
      obtain ⟨hzv, hzS⟩ := Finset.mem_erase.mp hz
      exact (K.mem_neighborFinset v z).mpr ⟨hzv.symm, Or.inl ⟨hvw, (Finset.mem_erase.mp hzS).1⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hS_card_nat, K.card_neighborFinset_eq_degree,
      show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at hcard_le
    have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) ≤ (K.degree v : ℝ) := Nat.cast_le.mpr hcard_le
    rwa [Nat.cast_sub hcard_ge_two, Nat.cast_ofNat] at hcast
  have hquad_ge :
      (Fintype.card V : ℝ) - 2 + α * c ^ 2 ≤ y ⬝ᵥ (K.convexAdjMatrix α *ᵥ y) := by
    have hexp : y ⬝ᵥ (K.convexAdjMatrix α *ᵥ y) =
        ∑ v ∈ S, c * (K.convexAdjMatrix α *ᵥ y) v := by
      calc y ⬝ᵥ (K.convexAdjMatrix α *ᵥ y)
          = ∑ v ∈ insert w₀ S, y v * (K.convexAdjMatrix α *ᵥ y) v := by
              rw [Finset.insert_erase (Finset.mem_univ w₀)]; rfl
        _ = y w₀ * (K.convexAdjMatrix α *ᵥ y) w₀ +
              ∑ v ∈ S, y v * (K.convexAdjMatrix α *ᵥ y) v :=
              Finset.sum_insert (Finset.notMem_erase w₀ Finset.univ)
        _ = ∑ v ∈ S, c * (K.convexAdjMatrix α *ᵥ y) v := by
              have h0 : y w₀ = 0 := by simp [y]
              rw [h0, zero_mul, zero_add]
              exact Finset.sum_congr rfl fun v hv ↦ by simp [y, (Finset.mem_erase.mp hv).1]
    rw [hexp]
    have hterm : ∀ v ∈ S,
        ((Fintype.card V : ℝ) - 2) * c ^ 2 +
            (if v = u₀ then α * c ^ 2 else 0) ≤ c * (K.convexAdjMatrix α *ᵥ y) v := by
      intro v hv
      rw [K.convexAdjMatrix_mulVec_apply, hsum_N v hv]
      have hy_v : y v = c := by simp [y, (Finset.mem_erase.mp hv).1]
      rw [hy_v]
      by_cases hvu : v = u₀
      · subst hvu; simp only [↓reduceIte, hdeg_u₀]; ring_nf; exact le_rfl
      · simp only [hvu, ↓reduceIte, add_zero]
        have hmul :
            α * ((Fintype.card V : ℝ) - 2) * c ^ 2 ≤ α * (K.degree v : ℝ) * c ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdeg_ge v hv) hα0) (sq_nonneg c)
        linarith
    have hsum_le := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
      hu₀_mem, ↓reduceIte] at hsum_le
    have hlhs :
        (S.card : ℝ) * (((Fintype.card V : ℝ) - 2) * c ^ 2) + α * c ^ 2 =
          (Fintype.card V : ℝ) - 2 + α * c ^ 2 := by
      calc (S.card : ℝ) * (((Fintype.card V : ℝ) - 2) * c ^ 2) + α * c ^ 2
          = ((Fintype.card V : ℝ) - 2) * (c ^ 2 * (S.card : ℝ)) + α * c ^ 2 := by ring
        _ = (Fintype.card V : ℝ) - 2 + α * c ^ 2 := by rw [hc_sq, mul_one]
    linarith
  have hray := (K.isSymm_convexAdjMatrix α).dotProduct_mulVec_le_maxEigenvalue_mul y
  rw [hy1, mul_one, ← maxAlphaEig_def] at hray
  by_cases hα_pos : 0 < α
  · linarith [mul_pos hα_pos (sq_pos_of_pos hc_pos)]
  · have hα_eq : α = 0 := le_antisymm (not_lt.mp hα_pos) hα0
    subst hα_eq
    simp only [zero_mul, add_zero] at hquad_ge
    refine lt_of_le_of_ne (hquad_ge.trans hray) fun heq ↦ ?_
    have heig := (maxAlphaEig_eq_dotProduct_iff hy1).mp (le_antisymm (heq ▸ hquad_ge) hray)
    have hrow := convexAdjMatrix_eigenvector_eq heig w₀
    have hyw : y w₀ = 0 := by simp [y]
    have hyu : y u₀ = c := by simp [y, huw]
    rw [hyw, neighborFinset_kiteWitness_pendant huw, Finset.sum_singleton, hyu] at hrow
    linarith

/-- Strict lower bound `(Fintype.card V : ℝ) - 2 - β * γ < alphaBetaGammaObj G α β γ` for any
connected maximizer `G` under the Section 3 parameter regime. -/
theorem alphaBetaGammaObj_gt_card_sub_two_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1)
    (hβγ0 : 0 < β * γ) (hmax : IsConnectedMaximizer G α β γ) :
    (Fintype.card V : ℝ) - 2 - β * γ < alphaBetaGammaObj G α β γ := by
  have hG : G.Connected := hmax.1
  have : Nonempty V := hG.nonempty
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  by_cases hcard : 2 ≤ Fintype.card V
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w₀⟩ := ‹Nonempty V›
    obtain ⟨u₀, huw⟩ := exists_ne w₀
    let K := kiteWitness w₀ u₀
    have hK_conn : K.Connected := connected_kiteWitness huw
    have hK_le : alphaBetaGammaObj K α β γ ≤ alphaBetaGammaObj G α β γ := hmax.2 K hK_conn
    have hK_min : minAlphaEig K γ < γ := by
      have hlt := Connected.minAlphaEig_lt_mul_minDegree hK_conn hcard hγ1
      rwa [minDegree_kiteWitness huw, Nat.cast_one, mul_one] at hlt
    have hK_max : (Fintype.card V : ℝ) - 2 < maxAlphaEig K α :=
      card_sub_two_lt_maxAlphaEig_kiteWitness huw hα0 hα1
    have hβ_min : β * minAlphaEig K γ < β * γ := mul_lt_mul_of_pos_left hK_min hβ_pos
    rw [alphaBetaGammaObj_def] at hK_le
    linarith
  · have hcard1 : Fintype.card V = 1 := by
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hmat0 : ∀ t : ℝ, G.convexAdjMatrix t = 0 := fun t ↦ by
      ext a b
      rw [Subsingleton.elim a b, SimpleGraph.convexAdjMatrix_apply_self]
      have hd0 : G.degree b = 0 := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro c hc
        exact G.loopless.irrefl b (Subsingleton.elim c b ▸ (G.mem_neighborFinset b c).mp hc)
      rw [hd0, Nat.cast_zero, mul_zero]
      rfl
    have hmax0 : maxAlphaEig G α = 0 := by
      obtain ⟨v, hv1, heig⟩ := (G.isSymm_convexAdjMatrix α).exists_unit_eigenvector_maxEigenvalue
      rw [← maxAlphaEig_def, hmat0 α, Matrix.zero_mulVec] at heig
      have h := congrArg (dotProduct v) heig
      rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, hv1, mul_one] at h
      exact h.symm
    have hmin0 : minAlphaEig G γ = 0 := by
      obtain ⟨v, hv1, heig⟩ := (G.isSymm_convexAdjMatrix γ).exists_unit_eigenvector_minEigenvalue
      rw [← minAlphaEig_def, hmat0 γ, Matrix.zero_mulVec] at heig
      have h := congrArg (dotProduct v) heig
      rw [dotProduct_zero, dotProduct_smul, smul_eq_mul, hv1, mul_one] at h
      exact h.symm
    rw [alphaBetaGammaObj_def, hmax0, hmin0, hcard1, Nat.cast_one]
    linarith

/-- Intermediate upper bound $\lambda_n^{(\gamma)}(G) < (1 + \beta \gamma) / \beta$ for a connected
maximizer `G`. -/
theorem minAlphaEig_lt_one_add_div {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ)
    (hmax : IsConnectedMaximizer G α β γ) :
    minAlphaEig G γ < (1 + β * γ) / β := by
  have : Nonempty V := hmax.1.nonempty
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have hobj := alphaBetaGammaObj_gt_card_sub_two_sub hα0 hα1 hγ0 hγ1 hβγ0 hmax
  have hmax_le : maxAlphaEig G α ≤ (Fintype.card V : ℝ) - 1 :=
    (maxAlphaEig_le_maxDegree G hα0 hα1.le).trans (maxDegree_le_card_sub_one_real G)
  rw [alphaBetaGammaObj_def] at hobj
  rw [lt_div_iff₀ hβ_pos]
  linarith

/-- Extremal eigenvalue bounds for a connected maximizer `G`:
$\lambda_1^{(\alpha)}(G) > n - 2 - \beta \gamma$ and $0 \le \lambda_n^{(\gamma)}(G) < 2 / \beta$. -/
theorem maxAlphaEig_gt_and_minAlphaEig_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {α β γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1)
    (hβγ0 : 0 < β * γ) (hβγ1 : β * γ ≤ 1) (hmax : IsConnectedMaximizer G α β γ) :
    (Fintype.card V : ℝ) - 2 - β * γ < maxAlphaEig G α ∧
      0 ≤ minAlphaEig G γ ∧
      minAlphaEig G γ < 2 / β := by
  have : Nonempty V := hmax.1.nonempty
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have hmin_nn : 0 ≤ minAlphaEig G γ := minAlphaEig_nonneg_of_half_le G hγ0
  have hobj := alphaBetaGammaObj_gt_card_sub_two_sub hα0 hα1 hγ0 hγ1 hβγ0 hmax
  rw [alphaBetaGammaObj_def] at hobj
  have hmax_gt : (Fintype.card V : ℝ) - 2 - β * γ < maxAlphaEig G α := by
    linarith [mul_nonneg hβ_pos.le hmin_nn]
  have hmin_lt1 := minAlphaEig_lt_one_add_div hα0 hα1 hγ0 hγ1 hβγ0 hmax
  have hdiv_le : (1 + β * γ) / β ≤ 2 / β :=
    div_le_div_of_nonneg_right (by linarith) hβ_pos.le
  exact ⟨hmax_gt, hmin_nn, hmin_lt1.trans_le hdiv_le⟩

/-- Quadratic edge-count lower bound $2 e(G) > n^2 - \frac{3 - \alpha + 2\beta}{1 - \alpha} n$ for
any connected maximizer `G`. -/
theorem two_mul_card_edgeFinset_gt {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ0 : 1 / 2 ≤ γ) (hγ1 : γ < 1) (hβγ0 : 0 < β * γ)
    (hβγ1 : β * γ ≤ 1) (hmax : IsConnectedMaximizer G α β γ) :
    (Fintype.card V : ℝ) ^ 2 - (3 - α + 2 * β) / (1 - α) * (Fintype.card V : ℝ) <
      2 * (G.edgeFinset.card : ℝ) := by
  have hG : G.Connected := hmax.1
  have : Nonempty V := hG.nonempty
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 1 ≤ n := by
    have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
    exact Nat.one_le_cast.mpr h1
  have hγ_pos : 0 < γ := by linarith
  have hβ_pos : 0 < β := pos_of_mul_pos_left hβγ0 hγ_pos.le
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hn_small : n ≤ β + 2
  · have hcoef : n < (3 - α + 2 * β) / (1 - α) := by
      rw [lt_div_iff₀ h1α_pos]
      nlinarith
    have hrhs_neg : n ^ 2 - (3 - α + 2 * β) / (1 - α) * n < 0 := by
      have hfac : n ^ 2 - (3 - α + 2 * β) / (1 - α) * n =
          n * (n - (3 - α + 2 * β) / (1 - α)) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hcoef)
    have hlhs_nn : 0 ≤ 2 * (G.edgeFinset.card : ℝ) := by positivity
    dsimp only [n] at hrhs_neg
    linarith
  · push Not at hn_small
    have hcard_ge_three : 3 ≤ Fintype.card V := by
      by_contra hlt
      have hle2 : Fintype.card V ≤ 2 := by omega
      have hle2R : n ≤ 2 := by
        dsimp only [n]
        exact_mod_cast hle2
      linarith
    have hδ_ge_one : (1 : ℝ) ≤ (G.minDegree : ℝ) := by
      obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hvu⟩ := exists_ne u
      obtain ⟨p⟩ := hG u v
      cases p with
      | nil => exact absurd rfl hvu
      | @cons _ w _ hadj _ =>
        have hpos : 1 ≤ G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr hadj⟩
        exact Nat.one_le_cast.mpr (hu ▸ hpos)
    have hΔ_le : (G.maxDegree : ℝ) ≤ n - 1 := maxDegree_le_card_sub_one_real G
    let ρ : ℝ := maxAlphaEig G α
    have hρ_le : ρ ≤ n - 1 := (maxAlphaEig_le_maxDegree G hα0 hα1.le).trans hΔ_le
    have hq := maxAlphaEig_sq_sub_le G hα0 hα1.le
    have hΔ_sq : α * (G.maxDegree : ℝ) ^ 2 ≤ α * (n - 1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
      have hsq : (G.maxDegree : ℝ) ^ 2 ≤ (n - 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq hα0
    have hδ_prod : ((G.minDegree : ℝ) - 1) * (ρ - (n - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hδ_mul :
        (1 - α) * (((G.minDegree : ℝ) - 1) * ρ - (n - 1) * (G.minDegree : ℝ)) ≤
          (1 - α) * (-(n - 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ h1α_pos.le
      linarith
    have hρ_sq_le : ρ ^ 2 ≤ α * (n - 1) ^ 2 + (1 - α) * (2 * (G.edgeFinset.card : ℝ) - n + 1) := by
      dsimp only [n, ρ] at hΔ_sq hδ_mul ⊢
      linarith
    have hbounds := (maxAlphaEig_gt_and_minAlphaEig_bounds hα0 hα1 hγ0 hγ1 hβγ0 hβγ1 hmax).1
    have hρ_gt : n - 2 - β < ρ := by
      have hβγ_lt_β : β * γ < β := by nlinarith
      dsimp only [n, ρ]
      linarith
    have hsq_gt : (n - 2 - β) ^ 2 < ρ ^ 2 := by
      have hpos : 0 < n - 2 - β := by linarith
      nlinarith
    have h2e_mul :
        (1 - α) * n ^ 2 - (3 - α + 2 * β) * n < 2 * (G.edgeFinset.card : ℝ) * (1 - α) := by
      have h1 := hsq_gt.trans_le hρ_sq_le
      have h2 : 0 < β ^ 2 + 4 * β + 3 := by positivity
      linarith
    have hdiv :
        ((1 - α) * n ^ 2 - (3 - α + 2 * β) * n) / (1 - α) < 2 * (G.edgeFinset.card : ℝ) :=
      (div_lt_iff₀ h1α_pos).mpr h2e_mul
    have hsimp :
        ((1 - α) * n ^ 2 - (3 - α + 2 * β) * n) / (1 - α) =
          n ^ 2 - (3 - α + 2 * β) / (1 - α) * n := by
      have hne : 1 - α ≠ 0 := h1α_pos.ne'
      field_simp
    rw [hsimp] at hdiv
    exact hdiv

/-- Edge-addition criterion for a connected maximizer `G`: if `u ≠ v` and
`0 < pairSwitchVal α β γ x z u v` for unit eigenvectors `x` of `maxAlphaEig G α` and `z` of
`minAlphaEig G γ` (with `0 ≤ β`), then `u` and `v` are adjacent in `G`. -/
theorem adj_of_pairSwitchVal_pos {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hβ : 0 ≤ β) (hmax : IsConnectedMaximizer G α β γ) {x z : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x)
    (hz1 : z ⬝ᵥ z = 1) (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z)
    {u v : V} (huv : u ≠ v) (hpos : 0 < pairSwitchVal α β γ x z u v) :
    G.Adj u v := by
  by_contra hnot_adj
  let H : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let dH : DecidableRel H.Adj := Classical.decRel H.Adj
  have hH_conn : H.Connected := hmax.1.mono le_sup_left
  have hH_ge := @sum_edgeDiffWeight_le_alphaBetaGammaObj V _ _ H dH α β γ hβ x z hx1 hz1
  set E_H : Finset (Sym2 V) := @SimpleGraph.edgeFinset V H H.fintypeEdgeSet
  have hmem_EH : ∀ e : Sym2 V, e ∈ E_H ↔ e ∈ H.edgeSet :=
    fun e ↦ @SimpleGraph.mem_edgeFinset V H e H.fintypeEdgeSet
  have hnot_mem : s(u, v) ∉ G.edgeFinset := by
    rw [G.mem_edgeFinset, G.mem_edgeSet]
    exact hnot_adj
  have hH_edges : E_H = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [hmem_EH, Finset.mem_insert, G.mem_edgeFinset, H.mem_edgeSet, G.mem_edgeSet]
      change (G.Adj a b ∨ (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b) ↔
        s(a, b) = s(u, v) ∨ G.Adj a b
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl h'.1), fun h ↦ ?_⟩
      rcases h with heq | hG_ab
      · refine Or.inr ⟨heq, fun hab ↦ huv ?_⟩
        subst hab
        exact Sym2.mk_isDiag_iff.mp (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)
      · exact Or.inl hG_ab
  have hG_obj := sum_edgeDiffWeight_eq_alphaBetaGammaObj β hx1 hx_eig hz1 hz_eig
  rw [hH_edges, Finset.sum_insert hnot_mem, hG_obj, edgeDiffWeight_mk_eq_pairSwitchVal] at hH_ge
  have hH_le := @hmax.2 H dH hH_conn
  linarith

/-- Edge-deletion criterion for a connected maximizer `G`: if `pairSwitchVal α β γ x z u v < 0`
for unit eigenvectors `x` of `maxAlphaEig G α` and `z` of `minAlphaEig G γ` (with `0 ≤ β`) and
`G.deleteEdges {s(u, v)}` is connected, then `u` and `v` are non-adjacent in `G`. -/
theorem not_adj_of_pairSwitchVal_lt {G : SimpleGraph V} [DecidableRel G.Adj] {α β γ : ℝ}
    (hβ : 0 ≤ β) (hmax : IsConnectedMaximizer G α β γ) {x z : V → ℝ}
    (hx1 : x ⬝ᵥ x = 1) (hx_eig : G.convexAdjMatrix α *ᵥ x = maxAlphaEig G α • x)
    (hz1 : z ⬝ᵥ z = 1) (hz_eig : G.convexAdjMatrix γ *ᵥ z = minAlphaEig G γ • z)
    {u v : V} (hconn : (G.deleteEdges {s(u, v)}).Connected)
    (hneg : pairSwitchVal α β γ x z u v < 0) :
    ¬ G.Adj u v := by
  intro hadj
  let H : SimpleGraph V := G.deleteEdges {s(u, v)}
  let dH : DecidableRel H.Adj := Classical.decRel H.Adj
  have hH_ge := @sum_edgeDiffWeight_le_alphaBetaGammaObj V _ _ H dH α β γ hβ x z hx1 hz1
  set E_H : Finset (Sym2 V) := @SimpleGraph.edgeFinset V H H.fintypeEdgeSet
  have hmem_EH : ∀ e : Sym2 V, e ∈ E_H ↔ e ∈ H.edgeSet :=
    fun e ↦ @SimpleGraph.mem_edgeFinset V H e H.fintypeEdgeSet
  have hnot_mem : s(u, v) ∉ E_H := by
    rw [hmem_EH, H.mem_edgeSet]
    change ¬ (G.deleteEdges {s(u, v)}).Adj u v
    rw [SimpleGraph.deleteEdges_adj]
    simp
  have hG_edges : G.edgeFinset = insert s(u, v) E_H := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [G.mem_edgeFinset, Finset.mem_insert, hmem_EH, G.mem_edgeSet, H.mem_edgeSet]
      change G.Adj a b ↔ s(a, b) = s(u, v) ∨ (G.deleteEdges {s(u, v)}).Adj a b
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      by_cases heq : s(a, b) = s(u, v)
      · refine ⟨fun _ ↦ Or.inl heq, fun _ ↦ ?_⟩
        rw [← G.mem_edgeSet, heq, G.mem_edgeSet]
        exact hadj
      · simp [heq]
  have hG_obj := sum_edgeDiffWeight_eq_alphaBetaGammaObj β hx1 hx_eig hz1 hz_eig
  rw [hG_edges, Finset.sum_insert hnot_mem, edgeDiffWeight_mk_eq_pairSwitchVal] at hG_obj
  have hH_le := @hmax.2 H dH hconn
  linarith

end PreliminaryLemmas

end Papers.arxiv_2412_14789
