module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Arrigo, Daniele Bertaccini,
   Alessandro Filippo, "Updating Katz Centrality by Counting Walks", arXiv:2411.19560,
   https://arxiv.org/abs/2411.19560, DOI: https://doi.org/10.1137/24m1713995. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Papers.arxiv_2411_19560.WalkCounting

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Katz Centrality Update Formulas via Walk Counting

Formalization of the Katz centrality foundations (Sections 1.1–1.2, eq. (15)) and Section 4
(Theorem 1, distance-shifted walk-loss series, Corollaries 2–5, and Propositions 6–7) of *Updating
Katz Centrality by Counting Walks* by Francesca Arrigo, Daniele Bertaccini, and Alessandro Filippo
(`arXiv:2411.19560`), under standard Lean axioms.

## Main declarations

- **Katz centrality and resolvent convergence**: `katzVec`, `katzTargetVec`,
  `adjSpectralRadius_eq_perronRoot`, `isUnit_one_sub_smul_adjMatrix_of_le`,
  `isUnit_one_sub_smul_adjMatrix`, `hasSum_pow_smul_adjMatrix_of_le`, `hasSum_pow_smul_adjMatrix`,
  `inv_one_sub_smul_adjMatrix_nonneg_of_le`, `inv_one_sub_smul_adjMatrix_nonneg`,
  `hasSum_katzVec`, `katzVec_eq_tsum`, `katzVec_apply_eq_tsum`,
  `one_sub_smul_adjMatrix_mulVec_katzVec`, `katzVec_apply_eq_one_add_mul_sum_neighbors`,
  `one_le_katzVec`, `katzVec_pos`, `one_lt_katzVec_of_adj`, `katzVec_deleteNodes_apply_of_mem`,
  `katzVec_deleteNodes_singleton_eq_deleteEdges`, `katzVec_mono_of_le`.
- **Walk-loss series and distance-shifted expansions**: `hasSum_katzVec_sub_deleteEdges`,
  `katzVec_sub_deleteEdges_eq_tsum`, `hasSum_katzVec_sub_deleteNodes`,
  `katzVec_sub_deleteNodes_eq_tsum`, `katzTargetVec_sub_deleteEdges_eq_tsum`,
  `katzTargetVec_sub_deleteNodes_eq_tsum`, `minNodeDist`, `edgeDist`, `minEdgeDist`,
  `cVecEdges_apply_eq_zero_of_le_minEdgeDist`, `cVecNodes_apply_eq_zero_of_lt_minNodeDist`,
  `katzVec_sub_deleteEdges_apply_eq_tsum_dist`, `katzVec_sub_deleteNodes_apply_eq_tsum_dist`.
- **Edge-removal update formulas and ratio bounds**: `edgeMatrix_mk_mulVec`,
  `katzVec_sub_deleteEdges_eq_resolvent`, `hasSum_katzVec_sub_deleteEdges_series`,
  `katzVec_sub_deleteEdges_eq_sum_tsum`, `katzVec_sub_deleteEdges_singleton_eq_resolvent`,
  `katzVec_sub_deleteEdges_singleton_apply_unshifted`,
  `katzVec_sub_deleteEdges_singleton_apply_dist`, `katzVec_deleteEdges_singleton_div_le`,
  `katzVec_deleteEdges_singleton_div_eq_of_degree_eq_one`.
- **Node-removal update formulas, ratio bounds, and benchmark witness**:
  `summable_pow_mul_avoidingFpwVec`, `summable_pow_mul_fpwVec`, `katzVec_sub_deleteNodes_apply`,
  `katzVec_sub_deleteNodes_apply_dist`, `katzVec_sub_deleteNodes_singleton_apply`,
  `katzVec_sub_deleteNodes_singleton_apply_dist`, `katzVec_deleteNodes_singleton_div_le`,
  `toyGraph_adjSpectralRadius_le_four`, `toyGraph_damping_valid`.

## Source correspondence

Corresponds to `main_arXiv.tex` (Sections 1.1, 1.2, 4, and
eq. (15)):
- Section 1.1 (lines 259–266), Section 1.2 (lines 287–293), and Section 5 (`\label{eq:katz}`,
  eq. (15), line 924): `katzVec`, `katzTargetVec`, `hasSum_katzVec`,
  `one_sub_smul_adjMatrix_mulVec_katzVec`, `katzVec_apply_eq_one_add_mul_sum_neighbors`.
- `\label{thm:old_result_generalized}` (and distance shifts, lines 745–748):
  `hasSum_katzVec_sub_deleteEdges`, `katzVec_sub_deleteEdges_eq_tsum`,
  `hasSum_katzVec_sub_deleteNodes`, `katzVec_sub_deleteNodes_eq_tsum`,
  `katzTargetVec_sub_deleteEdges_eq_tsum`, `katzTargetVec_sub_deleteNodes_eq_tsum`,
  `katzVec_sub_deleteEdges_apply_eq_tsum_dist`, `katzVec_sub_deleteNodes_apply_eq_tsum_dist`.
- `\label{cor:update_katz_generalized_arc}`, `\label{corollary:update_katz_arc}`, and
  `\label{prop:bound_on_ratio_arc}`: `katzVec_sub_deleteEdges_eq_resolvent`,
  `katzVec_sub_deleteEdges_eq_sum_tsum`, `katzVec_sub_deleteEdges_singleton_eq_resolvent`,
  `katzVec_sub_deleteEdges_singleton_apply_dist`, `katzVec_deleteEdges_singleton_div_le`,
  `katzVec_deleteEdges_singleton_div_eq_of_degree_eq_one`.
- `\label{cor:update_katz_generalized}`, `\label{corollary:update_katz}`, and
  `\label{prop:bound_on_ratio}`: `katzVec_sub_deleteNodes_apply_dist`,
  `katzVec_sub_deleteNodes_singleton_apply_dist`, `katzVec_deleteNodes_singleton_div_le`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19560

open Matrix SimpleGraph

/-! ### 1. Katz Centrality Vector and Resolvent Convergence -/

section KatzFoundations

/-- The Katz centrality vector `x = (I - α A)⁻¹ 1` of a finite simple graph `G` at damping
parameter `α`. -/
noncomputable def katzVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) : V → ℝ :=
  ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ onesVec V

/-- Definitional unfolding of `katzVec`. -/
theorem katzVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    katzVec G α = ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ onesVec V := rfl

/-- Entrywise evaluation of `katzVec`. -/
theorem katzVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i : V) :
    katzVec G α i = (((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ onesVec V) i := rfl

/-- Targeted Katz centrality vector `(I - α A)⁻¹ v` for an arbitrary target weight vector `v`. -/
noncomputable def katzTargetVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (v : V → ℝ) : V → ℝ :=
  ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ v

/-- Definitional unfolding of `katzTargetVec`. -/
theorem katzTargetVec_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (v : V → ℝ) :
    katzTargetVec G α v = ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ v := rfl

/-- Entrywise evaluation of `katzTargetVec`. -/
theorem katzTargetVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (v : V → ℝ) (i : V) :
    katzTargetVec G α v i = (((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ *ᵥ v) i := rfl

/-- `katzVec G α` equals `katzTargetVec G α (onesVec V)`. -/
theorem katzVec_eq_katzTargetVec_onesVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    katzVec G α = katzTargetVec G α (onesVec V) := rfl

private lemma adjMatrix_congr_graph {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) :
    H.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, hHG]

private lemma katzVec_congr_graph {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) (α : ℝ) :
    katzVec H α = katzVec G α := by
  rw [katzVec_def, katzVec_def, adjMatrix_congr_graph hHG]

private lemma adjMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

private lemma adjMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (i j : V) :
    0 ≤ (G.adjMatrix ℝ ^ r) i j := by
  rw [adjMatrix_pow_apply_eq_card_walks]
  exact Nat.cast_nonneg _

private lemma adjMatrix_pow_le_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    (r : ℕ) (i j : V) : (H.adjMatrix ℝ ^ r) i j ≤ (G.adjMatrix ℝ ^ r) i j := by
  rw [adjMatrix_pow_apply_eq_card_walks, adjMatrix_pow_apply_eq_card_walks]
  norm_cast
  exact Fintype.card_le_of_injective
    (fun q ↦ ⟨q.1.mapLe hHG, by simp [q.2]⟩)
    fun a b hab ↦ Subtype.ext <|
      Walk.edges_injective (by simpa using congrArg (·.1.edges) hab)

private lemma hasSum_mulVec {V : Type*} [Fintype V] {f : ℕ → Matrix V V ℝ} {S : Matrix V V ℝ}
    (hf : HasSum f S) (v : V → ℝ) : HasSum (fun k ↦ f k *ᵥ v) (S *ᵥ v) := by
  refine Pi.hasSum.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact hasSum_sum fun j _ ↦ (Pi.hasSum.mp (Pi.hasSum.mp hf i) j).mul_right (v j)

private lemma hasSum_smul_vec {V : Type*} {f : ℕ → (V → ℝ)} {s : V → ℝ}
    (c : ℝ) (hf : HasSum f s) : HasSum (fun k ↦ c • f k) (c • s) :=
  Pi.hasSum.mpr fun i ↦ (Pi.hasSum.mp hf i).mul_left c

private lemma tsum_nat_shift_eq {f : ℕ → ℝ} (hf : Summable f) {d : ℕ}
    (hzero : ∀ r < d, f r = 0) : ∑' r : ℕ, f r = ∑' k : ℕ, f (k + d) := by
  have hsplit := hf.sum_add_tsum_nat_add d
  have hhead : ∑ r ∈ Finset.range d, f r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ hzero r (Finset.mem_range.mp hr)
  linarith

/-- For any finite simple graph `G`, `G.adjSpectralRadius` equals
`Matrix.perronRoot (G.adjMatrix ℝ)`. -/
theorem adjSpectralRadius_eq_perronRoot {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = Matrix.perronRoot (G.adjMatrix ℝ) := by
  rw [SimpleGraph.adjSpectralRadius_def, Matrix.realSpectralRadius_def, Matrix.perronRoot_def]
  rfl

private lemma perronRoot_adjMatrix_lt_inv_of_le {V : Type*} [Fintype V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    Matrix.perronRoot (H.adjMatrix ℝ) < α⁻¹ := by
  rw [← adjSpectralRadius_eq_perronRoot H]
  have hle : H.adjSpectralRadius ≤ G.adjSpectralRadius := SimpleGraph.adjSpectralRadius_mono hHG
  have hlt : G.adjSpectralRadius < α⁻¹ := by
    rw [← one_div, lt_div_iff₀ hα, mul_comm]
    exact hρα
  exact hle.trans_lt hlt

private lemma one_sub_smul_eq_smul_inv_sub {V : Type*} [DecidableEq V]
    (A : Matrix V V ℝ) {α : ℝ} (hα : α ≠ 0) :
    (1 : Matrix V V ℝ) - α • A = α • (α⁻¹ • (1 : Matrix V V ℝ) - A) := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hα, one_smul]

private lemma inv_one_sub_smul_eq_inv_smul {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ)⁻¹ =
      α⁻¹ • (α⁻¹ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ)⁻¹ := by
  have hμ := perronRoot_adjMatrix_lt_inv_of_le hHG hα hρα
  have hunit := Matrix.isUnit_smul_one_sub_of_perronRoot_lt hμ
  let M : Matrix V V ℝ := α⁻¹ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit)
  refine Matrix.inv_eq_right_inv ?_
  rw [one_sub_smul_eq_smul_inv_sub _ hα.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hα.ne', one_smul]
  exact hmul

/-- When `H ≤ G`, `0 < α`, and `α * G.adjSpectralRadius < 1`, the resolvent matrix
`1 - α • H.adjMatrix ℝ` is a unit. -/
theorem isUnit_one_sub_smul_adjMatrix_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    IsUnit ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ) := by
  have hμ := perronRoot_adjMatrix_lt_inv_of_le hHG hα hρα
  have hunit := Matrix.isUnit_smul_one_sub_of_perronRoot_lt hμ
  let M : Matrix V V ℝ := α⁻¹ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ
  have hl : ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ) * (α⁻¹ • M⁻¹) = 1 := by
    rw [one_sub_smul_eq_smul_inv_sub _ hα.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hα.ne', one_smul]
    exact Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hunit)
  have hr : (α⁻¹ • M⁻¹) * ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ) = 1 := by
    rw [one_sub_smul_eq_smul_inv_sub _ hα.ne', Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hα.ne', one_smul]
    exact Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hunit)
  exact ⟨⟨(1 : Matrix V V ℝ) - α • H.adjMatrix ℝ, α⁻¹ • M⁻¹, hl, hr⟩, rfl⟩

/-- When `0 < α` and `α * G.adjSpectralRadius < 1`, `1 - α • G.adjMatrix ℝ` is a unit. -/
theorem isUnit_one_sub_smul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    IsUnit ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ) :=
  isUnit_one_sub_smul_adjMatrix_of_le le_rfl hα hρα

/-- Neumann series expansion for any subgraph `H ≤ G` when `0 < α` and
`α * G.adjSpectralRadius < 1`. -/
theorem hasSum_pow_smul_adjMatrix_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • (H.adjMatrix ℝ) ^ r)
      ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ)⁻¹ := by
  have hμ := perronRoot_adjMatrix_lt_inv_of_le hHG hα hρα
  have hsum := Matrix.hasSum_inv_pow_smul_pow_of_perronRoot_lt hμ
  have hscaled : HasSum (fun r : ℕ ↦ α⁻¹ • (((α⁻¹)⁻¹ ^ (r + 1)) • (H.adjMatrix ℝ) ^ r))
      (α⁻¹ • (α⁻¹ • (1 : Matrix V V ℝ) - H.adjMatrix ℝ)⁻¹) := by
    refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      (Pi.hasSum.mp (Pi.hasSum.mp hsum i) j).mul_left α⁻¹
  rw [← inv_one_sub_smul_eq_inv_smul hHG hα hρα] at hscaled
  refine hscaled.congr_fun fun r ↦ ?_
  rw [inv_inv, smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- Neumann series expansion for `(1 - α • G.adjMatrix ℝ)⁻¹`. -/
theorem hasSum_pow_smul_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • (G.adjMatrix ℝ) ^ r)
      ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ :=
  hasSum_pow_smul_adjMatrix_of_le le_rfl hα hρα

/-- Entrywise nonnegativity of the resolvent inverse `(1 - α • H.adjMatrix ℝ)⁻¹` for `H ≤ G`. -/
theorem inv_one_sub_smul_adjMatrix_nonneg_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i j : V) :
    0 ≤ ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ)⁻¹ i j := by
  rw [inv_one_sub_smul_eq_inv_smul hHG hα hρα, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hα.le)
    (Matrix.inv_smul_one_sub_nonneg_of_perronRoot_lt (adjMatrix_nonneg H)
      (perronRoot_adjMatrix_lt_inv_of_le hHG hα hρα) i j)

/-- Entrywise nonnegativity of the resolvent inverse `(1 - α • G.adjMatrix ℝ)⁻¹`. -/
theorem inv_one_sub_smul_adjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i j : V) :
    0 ≤ ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ)⁻¹ i j :=
  inv_one_sub_smul_adjMatrix_nonneg_of_le le_rfl hα hρα i j

/-- Power-series convergence for `katzTargetVec H α v` when `H ≤ G`. -/
theorem hasSum_katzTargetVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (v : V → ℝ) :
    HasSum (fun r : ℕ ↦ α ^ r • ((H.adjMatrix ℝ ^ r) *ᵥ v)) (katzTargetVec H α v) := by
  rw [katzTargetVec_def]
  simpa only [Matrix.smul_mulVec] using
    hasSum_mulVec (hasSum_pow_smul_adjMatrix_of_le hHG hα hρα) v

/-- Power-series convergence for `katzVec H α` when `H ≤ G`. -/
theorem hasSum_katzVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • ((H.adjMatrix ℝ ^ r) *ᵥ onesVec V)) (katzVec H α) :=
  hasSum_katzTargetVec_of_le hHG hα hρα (onesVec V)

/-- Power-series convergence for `katzVec G α`. -/
theorem hasSum_katzVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V)) (katzVec G α) :=
  hasSum_katzVec_of_le le_rfl hα hρα

/-- Infinite-sum representation of `katzVec G α`. -/
theorem katzVec_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α = ∑' r : ℕ, α ^ r • ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) :=
  (hasSum_katzVec G hα hρα).tsum_eq.symm

/-- Entrywise infinite-sum representation of `katzVec G α`. -/
theorem katzVec_apply_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i = ∑' r : ℕ, α ^ r * ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) i := by
  simpa only [Pi.smul_apply, smul_eq_mul] using
    (Pi.hasSum.mp (hasSum_katzVec G hα hρα) i).tsum_eq.symm

/-- `katzTargetVec H α v` solves the linear system `(1 - α • H.adjMatrix ℝ) *ᵥ x = v`. -/
theorem one_sub_smul_adjMatrix_mulVec_katzTargetVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (v : V → ℝ) :
    ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ) *ᵥ katzTargetVec H α v = v := by
  have hunit := isUnit_one_sub_smul_adjMatrix_of_le hHG hα hρα
  rw [katzTargetVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ).isUnit_iff_isUnit_det.mp
      hunit), Matrix.one_mulVec]

/-- `katzVec H α` solves the linear system `(1 - α • H.adjMatrix ℝ) *ᵥ x = onesVec V`
for `H ≤ G`. -/
theorem one_sub_smul_adjMatrix_mulVec_katzVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    ((1 : Matrix V V ℝ) - α • H.adjMatrix ℝ) *ᵥ katzVec H α = onesVec V :=
  one_sub_smul_adjMatrix_mulVec_katzTargetVec_of_le hHG hα hρα (onesVec V)

/-- `katzVec G α` solves the linear system `(1 - α • G.adjMatrix ℝ) *ᵥ x = onesVec V`. -/
theorem one_sub_smul_adjMatrix_mulVec_katzVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) :
    ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ) *ᵥ katzVec G α = onesVec V :=
  one_sub_smul_adjMatrix_mulVec_katzVec_of_le le_rfl hα hρα

/-- Neighbor-sum fixed-point identity `x_w = 1 + α ∑_{v ~ w} x_v` for `katzVec`. -/
theorem katzVec_apply_eq_one_add_mul_sum_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (w : V) :
    katzVec G α w = 1 + α * ∑ v ∈ G.neighborFinset w, katzVec G α v := by
  have hsys := congrFun (one_sub_smul_adjMatrix_mulVec_katzVec G hα hρα) w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, onesVec_apply] at hsys
  have hmv : (G.adjMatrix ℝ *ᵥ katzVec G α) w = ∑ v ∈ G.neighborFinset w, katzVec G α v := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hmv] at hsys
  linarith

/-- For any `H ≤ G`, every entry of `katzVec H α` is at least `1`. -/
theorem one_le_katzVec_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    1 ≤ katzVec H α i := by
  have hsum := Pi.hasSum.mp (hasSum_katzVec_of_le hHG hα hρα) i
  simp only [Pi.smul_apply, smul_eq_mul] at hsum
  have hnn : ∀ r : ℕ, 0 ≤ α ^ r * ((H.adjMatrix ℝ ^ r) *ᵥ onesVec V) i := fun r ↦ by
    refine mul_nonneg (pow_nonneg hα.le r) ?_
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ adjMatrix_pow_nonneg H r i j
  have h0 := hsum.summable.le_tsum 0 fun r _ ↦ hnn r
  rw [hsum.tsum_eq] at h0
  simpa using h0

/-- Every entry of `katzVec G α` is at least `1`. -/
theorem one_le_katzVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    1 ≤ katzVec G α i :=
  one_le_katzVec_of_le le_rfl hα hρα i

/-- Every entry of `katzVec G α` is strictly positive. -/
theorem katzVec_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    0 < katzVec G α i :=
  lt_of_lt_of_le zero_lt_one (one_le_katzVec G hα hρα i)

/-- Any vertex `i` with at least one neighbor `w` has `1 < katzVec G α i`. -/
theorem one_lt_katzVec_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα : 0 < α)
    (hρα : α * G.adjSpectralRadius < 1) {i w : V} (hiw : G.Adj i w) :
    1 < katzVec G α i := by
  rw [katzVec_apply_eq_one_add_mul_sum_neighbors G hα hρα i]
  have hmem : w ∈ G.neighborFinset i := (G.mem_neighborFinset i w).mpr hiw
  have hpos_sum : 0 < ∑ v ∈ G.neighborFinset i, katzVec G α v :=
    Finset.sum_pos' (fun v _ ↦ (katzVec_pos G hα hρα v).le)
      ⟨w, hmem, katzVec_pos G hα hρα w⟩
  linarith [mul_pos hα hpos_sum]

/-- Deleting vertices `N` isolates every `w ∈ N`, so its updated Katz centrality is `1`. -/
theorem katzVec_deleteNodes_apply_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) {w : V} (hw : w ∈ N) :
    katzVec (deleteNodes G N) α w = 1 := by
  have hρN : α * (deleteNodes G N).adjSpectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (adjSpectralRadius_deleteNodes_le G N) hα.le).trans_lt hρα
  rw [katzVec_apply_eq_one_add_mul_sum_neighbors (deleteNodes G N) hα hρN w]
  have hempty : (deleteNodes G N).neighborFinset w = ∅ := by
    ext v
    simp [SimpleGraph.mem_neighborFinset, deleteNodes_adj, hw]
  rw [hempty, Finset.sum_empty, mul_zero, add_zero]

/-- Deleting a singleton node `{w}` yields the same Katz centrality vector as deleting the
incidence set of `w`. -/
theorem katzVec_deleteNodes_singleton_eq_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (α : ℝ) :
    katzVec (deleteNodes G {w}) α = katzVec (G.deleteIncidenceSet w) α :=
  katzVec_congr_graph (deleteNodes_singleton G w) α

/-- Subgraph monotonicity of Katz centrality: if `H ≤ G`, then `katzVec H α i ≤ katzVec G α i`. -/
theorem katzVec_mono_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec H α i ≤ katzVec G α i := by
  have hH := Pi.hasSum.mp (hasSum_katzVec_of_le hHG hα hρα) i
  have hG := Pi.hasSum.mp (hasSum_katzVec G hα hρα) i
  simp only [Pi.smul_apply, smul_eq_mul] at hH hG
  rw [← hH.tsum_eq, ← hG.tsum_eq]
  refine hH.summable.tsum_le_tsum (fun r ↦ ?_) hG.summable
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα.le r)
  simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
  exact Finset.sum_le_sum fun j _ ↦ adjMatrix_pow_le_of_le hHG r i j

end KatzFoundations

/-! ### 2. Walk-Loss Series and Distance-Shifted Expansions -/

section WalkLossTheorem

/-- Series identity for the change in Katz centrality under edge removal. -/
theorem hasSum_katzVec_sub_deleteEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • cVecEdges G E r)
      (katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α) := by
  have hsub := (hasSum_katzVec G hα hρα).sub
    (hasSum_katzVec_of_le (G.deleteEdges_le (E : Set (Sym2 V))) hα hρα)
  refine hsub.congr_fun fun r ↦ ?_
  rw [cVecEdges_eq_sub_pow_ones G E r, Matrix.sub_mulVec, smul_sub]

/-- Infinite-sum identity for the change in Katz centrality under edge removal. -/
theorem katzVec_sub_deleteEdges_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α =
      ∑' r : ℕ, α ^ r • cVecEdges G E r :=
  (hasSum_katzVec_sub_deleteEdges G E hα hρα).tsum_eq.symm

/-- Series identity for the change in Katz centrality under node removal. -/
theorem hasSum_katzVec_sub_deleteNodes {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun r : ℕ ↦ α ^ r • cVecNodes G N r)
      (katzVec G α - katzVec (deleteNodes G N) α) := by
  have hsub := (hasSum_katzVec G hα hρα).sub
    (hasSum_katzVec_of_le (deleteNodes_le G N) hα hρα)
  refine hsub.congr_fun fun r ↦ ?_
  rw [cVecNodes_eq_sub_pow_ones G N r, Matrix.sub_mulVec, smul_sub]

/-- Infinite-sum identity for the change in Katz centrality under node removal. -/
theorem katzVec_sub_deleteNodes_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α - katzVec (deleteNodes G N) α =
      ∑' r : ℕ, α ^ r • cVecNodes G N r :=
  (hasSum_katzVec_sub_deleteNodes G N hα hρα).tsum_eq.symm

/-- Infinite-sum identity for the change in targeted Katz centrality for any subgraph `H ≤ G`. -/
theorem katzTargetVec_sub_eq_tsum_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (v : V → ℝ) :
    katzTargetVec G α v - katzTargetVec H α v =
      ∑' r : ℕ, α ^ r • ((G.adjMatrix ℝ ^ r - H.adjMatrix ℝ ^ r) *ᵥ v) := by
  have hsub := (hasSum_katzTargetVec_of_le le_rfl hα hρα v).sub
    (hasSum_katzTargetVec_of_le hHG hα hρα v)
  refine hsub.tsum_eq.symm.trans (tsum_congr fun r ↦ ?_)
  rw [Matrix.sub_mulVec, smul_sub]

/-- Target-vector generalization of the edge-removal walk-loss series. -/
theorem katzTargetVec_sub_deleteEdges_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (v : V → ℝ) :
    katzTargetVec G α v - katzTargetVec (G.deleteEdges (E : Set (Sym2 V))) α v =
      ∑' r : ℕ, α ^ r • fun i ↦ if r = 0 then (0 : ℝ) else
        ∑ j : V, (Fintype.card {p : G.Walk i j //
          p.length = r ∧ ∃ e ∈ E, VisitsEdge p e} : ℝ) * v j := by
  rw [katzTargetVec_sub_eq_tsum_of_le (G.deleteEdges_le (E : Set (Sym2 V))) hα hρα v]
  refine tsum_congr fun r ↦ congrArg (α ^ r • ·) ?_
  ext i
  exact (cVecEdges_mulVec_eq_sub_pow G E r v i).symm

/-- Target-vector generalization of the node-removal walk-loss series. -/
theorem katzTargetVec_sub_deleteNodes_eq_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (v : V → ℝ) :
    katzTargetVec G α v - katzTargetVec (deleteNodes G N) α v =
      ∑' r : ℕ, α ^ r • fun i ↦ if r = 0 then (0 : ℝ) else
        ∑ j : V, (Fintype.card {p : G.Walk i j //
          p.length = r ∧ ∃ w ∈ N, VisitsNode p w} : ℝ) * v j := by
  rw [katzTargetVec_sub_eq_tsum_of_le (deleteNodes_le G N) hα hρα v]
  refine tsum_congr fun r ↦ congrArg (α ^ r • ·) ?_
  ext i
  exact (cVecNodes_mulVec_eq_sub_pow G N r v i).symm

/-- Minimum geodesic distance from `i` to a finite vertex set `N` (defaulting to `0` on `∅`). -/
noncomputable def minNodeDist {V : Type*} (G : SimpleGraph V) (i : V) (N : Finset V) : ℕ :=
  if h : N.Nonempty then N.inf' h (fun w ↦ G.dist i w) else 0

/-- Definitional unfolding of `minNodeDist`. -/
theorem minNodeDist_def {V : Type*} (G : SimpleGraph V) (i : V) (N : Finset V) :
    minNodeDist G i N = if h : N.Nonempty then N.inf' h (fun w ↦ G.dist i w) else 0 := rfl

/-- `minNodeDist G i N` is at most `G.dist i w` for every `w ∈ N`. -/
theorem minNodeDist_le {V : Type*} (G : SimpleGraph V) (i : V) {N : Finset V} {w : V}
    (hw : w ∈ N) : minNodeDist G i N ≤ G.dist i w := by
  have hne : N.Nonempty := ⟨w, hw⟩
  simp only [minNodeDist_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hw

/-- Geodesic distance from `i` to an unordered vertex pair `e = s(u, v)`. -/
noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (i : V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ min (G.dist i u) (G.dist i v), fun _ _ ↦ min_comm _ _⟩ e

/-- Definitional unfolding of `edgeDist`. -/
theorem edgeDist_def {V : Type*} (G : SimpleGraph V) (i : V) (e : Sym2 V) :
    edgeDist G i e =
      Sym2.lift ⟨fun u v ↦ min (G.dist i u) (G.dist i v), fun _ _ ↦ min_comm _ _⟩ e := rfl

/-- Evaluation of `edgeDist` on `s(u, v)`. -/
@[simp, grind =] theorem edgeDist_mk {V : Type*} (G : SimpleGraph V) (i u v : V) :
    edgeDist G i s(u, v) = min (G.dist i u) (G.dist i v) := rfl

/-- Minimum geodesic distance from `i` to a finite set of edges `E` (defaulting to `0` on `∅`). -/
noncomputable def minEdgeDist {V : Type*} (G : SimpleGraph V) (i : V) (E : Finset (Sym2 V)) : ℕ :=
  if h : E.Nonempty then E.inf' h (fun e ↦ edgeDist G i e) else 0

/-- Definitional unfolding of `minEdgeDist`. -/
theorem minEdgeDist_def {V : Type*} (G : SimpleGraph V) (i : V) (E : Finset (Sym2 V)) :
    minEdgeDist G i E = if h : E.Nonempty then E.inf' h (fun e ↦ edgeDist G i e) else 0 := rfl

/-- `minEdgeDist G i E` is at most `edgeDist G i e` for every `e ∈ E`. -/
theorem minEdgeDist_le {V : Type*} (G : SimpleGraph V) (i : V) {E : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ E) : minEdgeDist G i E ≤ edgeDist G i e := by
  have hne : E.Nonempty := ⟨e, he⟩
  simp only [minEdgeDist_def, hne, ↓reduceDIte]
  exact Finset.inf'_le _ he

/-- No length-`r` walk from `i` visits an edge of `E` when `r ≤ minEdgeDist G i E`. -/
theorem cVecEdges_apply_eq_zero_of_le_minEdgeDist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {E : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) (hE_ne : E.Nonempty)
    {i : V} {r : ℕ} (hr : r ≤ minEdgeDist G i E) :
    cVecEdges G E r i = 0 := by
  rw [minEdgeDist_def] at hr
  simp only [hE_ne, ↓reduceDIte] at hr
  have hle : cVecEdges G E r i ≤ ∑ e ∈ E, cVecEdges G {e} r i :=
    cVecEdges_le_sum_singleton G E r i
  have hzero : ∑ e ∈ E, cVecEdges G {e} r i = 0 := Finset.sum_eq_zero fun e he ↦ by
    have hre : r ≤ edgeDist G i e := hr.trans (Finset.inf'_le _ he)
    have hadj : e ∈ G.edgeSet := hE he
    induction e using Sym2.ind with
    | _ u v =>
      exact cVecEdges_singleton_apply_eq_zero_of_le_min_dist G hG hadj (by simpa using hre)
  exact le_antisymm (hle.trans_eq hzero) (cVecEdges_nonneg G E r i)

/-- No length-`r` walk from `i` visits a vertex of `N` when `r < minNodeDist G i N`. -/
theorem cVecNodes_apply_eq_zero_of_lt_minNodeDist {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {N : Finset V} (hN_ne : N.Nonempty) {i : V} {r : ℕ} (hr : r < minNodeDist G i N) :
    cVecNodes G N r i = 0 := by
  rw [minNodeDist_def] at hr
  simp only [hN_ne, ↓reduceDIte] at hr
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hiN : i ∉ N := fun hi ↦ by
      have hle : N.inf' hN_ne (fun w ↦ G.dist i w) ≤ G.dist i i := Finset.inf'_le _ hi
      simp only [SimpleGraph.dist_self] at hle
      omega
    rw [cVecNodes_apply_eq_sum_avoidingFpwVec G N (Nat.pos_of_ne_zero hr0) i]
    simp only [hiN]
    refine Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
    have hlt : k < G.dist i w :=
      lt_of_le_of_lt hk_le (lt_of_lt_of_le hr (Finset.inf'_le _ hw))
    have hiw : i ≠ w := fun h ↦ hiN (h ▸ hw)
    rw [avoidingFpwVec_apply_of_ne G hG (Finset.notMem_erase w N) hiw k]
    simp only [hlt, ↓reduceIte, zero_mul]

/-- Distance-shifted entrywise edge-removal walk-loss series. -/
theorem katzVec_sub_deleteEdges_apply_eq_tsum_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) (hE_ne : E.Nonempty)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (G.deleteEdges (E : Set (Sym2 V))) α i =
      ∑' k : ℕ, α ^ (k + (minEdgeDist G i E + 1)) *
        cVecEdges G E (k + (minEdgeDist G i E + 1)) i := by
  have hsum := Pi.hasSum.mp (hasSum_katzVec_sub_deleteEdges G E hα hρα) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_nat_shift_eq hsum.summable fun r hr ↦ ?_
  rw [cVecEdges_apply_eq_zero_of_le_minEdgeDist hG hE hE_ne (by omega), mul_zero]

/-- Distance-shifted entrywise node-removal walk-loss series. -/
theorem katzVec_sub_deleteNodes_apply_eq_tsum_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (N : Finset V) (hN_ne : N.Nonempty)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (deleteNodes G N) α i =
      ∑' k : ℕ, α ^ (k + minNodeDist G i N) * cVecNodes G N (k + minNodeDist G i N) i := by
  have hsum := Pi.hasSum.mp (hasSum_katzVec_sub_deleteNodes G N hα hρα) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsum
  rw [← hsum.tsum_eq]
  refine tsum_nat_shift_eq hsum.summable fun r hr ↦ ?_
  rw [cVecNodes_apply_eq_zero_of_lt_minNodeDist hG hN_ne hr, mul_zero]

end WalkLossTheorem

/-! ### 3. Edge-Removal Update Formulas and Ratio Bound -/

section EdgeUpdate

/-- Action of the rank-2 edge matrix `edgeMatrix s(u, v)` on a vector `x`. -/
theorem edgeMatrix_mk_mulVec {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (x : V → ℝ) :
    edgeMatrix s(u, v) *ᵥ x = x u • stdBasisVec v + x v • stdBasisVec u := by
  ext i
  rw [edgeMatrix_mk, Matrix.add_mulVec, Pi.add_apply, Matrix.vecMulVec_mulVec,
    stdBasisVec_dotProduct, Matrix.vecMulVec_mulVec, stdBasisVec_dotProduct, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, op_smul_eq_smul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul,
    add_comm]
  rfl

/-- Resolvent update formula for Katz centrality under multi-edge removal `E ⊆ G.edgeSet`. -/
theorem katzVec_sub_deleteEdges_eq_resolvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α =
      α • (((1 : Matrix V V ℝ) - α • (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ)⁻¹ *ᵥ
        ∑ e ∈ E, edgeMatrix e *ᵥ katzVec G α) := by
  let Ge := G.deleteEdges (E : Set (Sym2 V))
  let M : Matrix V V ℝ := (1 : Matrix V V ℝ) - α • Ge.adjMatrix ℝ
  have hGe_sys : M *ᵥ katzVec Ge α = onesVec V :=
    one_sub_smul_adjMatrix_mulVec_katzVec_of_le (G.deleteEdges_le _) hα hρα
  have hG_sys : ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ) *ᵥ katzVec G α = onesVec V :=
    one_sub_smul_adjMatrix_mulVec_katzVec G hα hρα
  have hAe : Ge.adjMatrix ℝ = G.adjMatrix ℝ - ∑ e ∈ E, edgeMatrix e :=
    adjMatrix_deleteEdges_eq_sub_sum_edgeMatrix G E hE
  have hM_split : M = ((1 : Matrix V V ℝ) - α • G.adjMatrix ℝ) +
      α • ∑ e ∈ E, edgeMatrix e := by
    dsimp only [M]
    rw [hAe, smul_sub]
    abel
  have hdiff : M *ᵥ (katzVec G α - katzVec Ge α) =
      α • ∑ e ∈ E, edgeMatrix e *ᵥ katzVec G α := by
    rw [Matrix.mulVec_sub, hGe_sys, hM_split, Matrix.add_mulVec, hG_sys, Matrix.smul_mulVec,
      Matrix.sum_mulVec]
    abel
  have hunit : IsUnit M := isUnit_one_sub_smul_adjMatrix_of_le (G.deleteEdges_le _) hα hρα
  calc katzVec G α - katzVec Ge α
      = (M⁻¹ * M) *ᵥ (katzVec G α - katzVec Ge α) := by
        rw [Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hunit), Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ (katzVec G α - katzVec Ge α)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = M⁻¹ *ᵥ (α • ∑ e ∈ E, edgeMatrix e *ᵥ katzVec G α) := by rw [hdiff]
    _ = α • (M⁻¹ *ᵥ ∑ e ∈ E, edgeMatrix e *ᵥ katzVec G α) := Matrix.mulVec_smul _ _ _

private lemma hasSum_pow_smul_edgeMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset (Sym2 V))
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (e : Sym2 V) :
    HasSum (fun k : ℕ ↦ α ^ (k + 1) •
      (((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ k) *ᵥ (edgeMatrix e *ᵥ katzVec G α)))
      (α • (((1 : Matrix V V ℝ) -
        α • (G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ)⁻¹ *ᵥ
          (edgeMatrix e *ᵥ katzVec G α))) := by
  have hpow := hasSum_pow_smul_adjMatrix_of_le (G.deleteEdges_le (E : Set (Sym2 V))) hα hρα
  have h1 := hasSum_smul_vec α (hasSum_mulVec hpow (edgeMatrix e *ᵥ katzVec G α))
  refine h1.congr_fun fun k ↦ ?_
  rw [Matrix.smul_mulVec, smul_smul, ← pow_succ']

/-- Series convergence of the multi-edge Katz centrality update formula. -/
theorem hasSum_katzVec_sub_deleteEdges_series {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    HasSum (fun k : ℕ ↦ ∑ e ∈ E, α ^ (k + 1) •
        (((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ k) *ᵥ (edgeMatrix e *ᵥ katzVec G α)))
      (katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α) := by
  have hsum := hasSum_sum (s := E) fun e _ ↦ hasSum_pow_smul_edgeMatrix_mulVec G E hα hρα e
  rw [← Finset.smul_sum, ← Matrix.mulVec_sum, ← katzVec_sub_deleteEdges_eq_resolvent G E hE hα hρα]
    at hsum
  exact hsum

/-- Infinite-sum multi-edge Katz centrality update formula summed over `e ∈ E`. -/
theorem katzVec_sub_deleteEdges_eq_sum_tsum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet)
    [DecidableRel (G.deleteEdges (E : Set (Sym2 V))).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α - katzVec (G.deleteEdges (E : Set (Sym2 V))) α =
      ∑ e ∈ E, ∑' k : ℕ, α ^ (k + 1) •
        (((G.deleteEdges (E : Set (Sym2 V))).adjMatrix ℝ ^ k) *ᵥ
          (edgeMatrix e *ᵥ katzVec G α)) := by
  rw [katzVec_sub_deleteEdges_eq_resolvent G E hE hα hρα, Matrix.mulVec_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun e _ ↦
    (hasSum_pow_smul_edgeMatrix_mulVec G E hα hρα e).tsum_eq.symm

/-- Resolvent update formula for Katz centrality under removal of a single edge `s(u, v)`. -/
theorem katzVec_sub_deleteEdges_singleton_eq_resolvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec G α - katzVec (G.deleteEdges {s(u, v)}) α =
      α • (((1 : Matrix V V ℝ) - α • (G.deleteEdges {s(u, v)}).adjMatrix ℝ)⁻¹ *ᵥ
        (katzVec G α u • stdBasisVec v + katzVec G α v • stdBasisVec u)) := by
  let E : Finset (Sym2 V) := {s(u, v)}
  have hE : (E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    simp only [E, Finset.coe_singleton, Set.mem_singleton_iff] at he
    subst he
    exact huv
  have hres := katzVec_sub_deleteEdges_eq_resolvent G E hE hα hρα
  have heq : G.deleteEdges (E : Set (Sym2 V)) = G.deleteEdges {s(u, v)} := by
    simp [E]
  have hk := katzVec_congr_graph heq α
  have hm := adjMatrix_congr_graph heq
  rw [hk, hm, Finset.sum_singleton, edgeMatrix_mk_mulVec] at hres
  exact hres

/-- Unshifted entrywise single-edge Katz centrality update formula. -/
theorem katzVec_sub_deleteEdges_singleton_apply_unshifted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (G.deleteEdges {s(u, v)}) α i =
      katzVec G α u * ∑' k : ℕ, α ^ (k + 1) *
        (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ k) i v) +
      katzVec G α v * ∑' k : ℕ, α ^ (k + 1) *
        (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ k) i u) := by
  have hpow := hasSum_pow_smul_adjMatrix_of_le (G.deleteEdges_le {s(u, v)}) hα hρα
  have hentry : ∀ w : V, HasSum
      (fun k : ℕ ↦ α ^ (k + 1) * (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ k) i w))
      (α * ((1 : Matrix V V ℝ) - α • (G.deleteEdges {s(u, v)}).adjMatrix ℝ)⁻¹ i w) := fun w ↦ by
    have h1 := (Pi.hasSum.mp (Pi.hasSum.mp hpow i) w).mul_left α
    refine h1.congr_fun fun k ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ']
  have hres := congrFun (katzVec_sub_deleteEdges_singleton_eq_resolvent G huv hα hρα) i
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add, Pi.add_apply,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mulVec_stdBasisVec, mulVec_stdBasisVec] at hres
  rw [hres, (hentry v).tsum_eq, (hentry u).tsum_eq]
  ring

/-- Distance-shifted entrywise single-edge Katz centrality update formula on a connected graph. -/
theorem katzVec_sub_deleteEdges_singleton_apply_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (G.deleteEdges {s(u, v)}) α i =
      katzVec G α u * ∑' k : ℕ, α ^ (k + G.dist i v + 1) *
        (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ (k + G.dist i v)) i v) +
      katzVec G α v * ∑' k : ℕ, α ^ (k + G.dist i u + 1) *
        (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ (k + G.dist i u)) i u) := by
  have hpow := hasSum_pow_smul_adjMatrix_of_le (G.deleteEdges_le {s(u, v)}) hα hρα
  have hshift : ∀ w : V,
      (∑' k : ℕ, α ^ (k + 1) * (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ k) i w)) =
        ∑' k : ℕ, α ^ (k + G.dist i w + 1) *
          (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ (k + G.dist i w)) i w) := by
    intro w
    have hsum : Summable
        (fun k : ℕ ↦ α ^ (k + 1) * (((G.deleteEdges {s(u, v)}).adjMatrix ℝ ^ k) i w)) := by
      have h1 := (Pi.hasSum.mp (Pi.hasSum.mp hpow i) w).mul_left α
      exact (h1.congr_fun fun k ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ']).summable
    refine tsum_nat_shift_eq hsum fun k hk ↦ ?_
    have hle := adjMatrix_pow_le_of_le (G.deleteEdges_le {s(u, v)}) k i w
    have hnn := adjMatrix_pow_nonneg (G.deleteEdges {s(u, v)}) k i w
    have hz := adjMatrix_pow_eq_zero_of_lt_dist hG hk
    rw [le_antisymm (hle.trans_eq hz) hnn, mul_zero]
  rw [katzVec_sub_deleteEdges_singleton_apply_unshifted G huv hα hρα i, hshift v, hshift u]

/-- Lower bound on the Katz centrality loss / upper bound on the ratio after removing an edge
`s(u, v)`. -/
theorem katzVec_deleteEdges_singleton_div_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec (G.deleteEdges {s(u, v)}) α u / katzVec G α u ≤
        1 - α * katzVec G α v / katzVec G α u ∧
      katzVec (G.deleteEdges {s(u, v)}) α v / katzVec G α v ≤
        1 - α * katzVec G α u / katzVec G α v := by
  let Ge := G.deleteEdges ({s(u, v)} : Set (Sym2 V))
  have hone : ∀ {a b : V}, G.Adj a b →
      ∀ [DecidableRel (G.deleteEdges {s(a, b)}).Adj],
      katzVec (G.deleteEdges {s(a, b)}) α a / katzVec G α a ≤
        1 - α * katzVec G α b / katzVec G α a := by
    intro a b hab _
    have hdiff := katzVec_sub_deleteEdges_singleton_apply_unshifted G hab hα hρα a
    have hpow := hasSum_pow_smul_adjMatrix_of_le (G.deleteEdges_le {s(a, b)}) hα hρα
    have hsumm : ∀ w : V, Summable (fun k : ℕ ↦ α ^ (k + 1) *
        (((G.deleteEdges {s(a, b)}).adjMatrix ℝ ^ k) a w)) := fun w ↦ by
      have h1 := (Pi.hasSum.mp (Pi.hasSum.mp hpow a) w).mul_left α
      exact (h1.congr_fun fun k ↦ by
        simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ']).summable
    have ht1_nn : 0 ≤ ∑' k : ℕ, α ^ (k + 1) *
        (((G.deleteEdges {s(a, b)}).adjMatrix ℝ ^ k) a b) :=
      tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hα.le _) (adjMatrix_pow_nonneg _ k a b)
    have ht2_ge : α ≤ ∑' k : ℕ, α ^ (k + 1) *
        (((G.deleteEdges {s(a, b)}).adjMatrix ℝ ^ k) a a) := by
      have h0 := (hsumm a).le_tsum 0 fun k _ ↦
        mul_nonneg (pow_nonneg hα.le _) (adjMatrix_pow_nonneg _ k a a)
      simpa using h0
    have ha_pos := katzVec_pos G hα hρα a
    have hb_pos := katzVec_pos G hα hρα b
    have hsub_ge : α * katzVec G α b ≤
        katzVec G α a - katzVec (G.deleteEdges {s(a, b)}) α a := by
      rw [hdiff]
      nlinarith
    have hdiv : α * katzVec G α b / katzVec G α a ≤
        (katzVec G α a - katzVec (G.deleteEdges {s(a, b)}) α a) / katzVec G α a :=
      div_le_div_of_nonneg_right hsub_ge ha_pos.le
    rw [sub_div, div_self ha_pos.ne'] at hdiv
    linarith
  have h1 := hone huv
  have hswap : ({s(v, u)} : Set (Sym2 V)) = {s(u, v)} := by rw [Sym2.eq_swap]
  have hcong : katzVec (G.deleteEdges {s(v, u)}) α v = katzVec Ge α v := by
    rw [katzVec_def, katzVec_def, adjMatrix_congr_graph (congrArg G.deleteEdges hswap)]
  have h2 := hone huv.symm
  rw [hcong] at h2
  exact ⟨h1, h2⟩

/-- Exact ratio equality when `u` is a leaf (`G.degree u = 1`) incident to `s(u, v)`. -/
theorem katzVec_deleteEdges_singleton_div_eq_of_degree_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdeg : G.degree u = 1) [DecidableRel (G.deleteEdges {s(u, v)}).Adj]
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec (G.deleteEdges {s(u, v)}) α u / katzVec G α u =
      1 - α * katzVec G α v / katzVec G α u := by
  have hnf : G.neighborFinset u = {v} := by
    rw [← G.card_neighborFinset_eq_degree] at hdeg
    exact Finset.card_eq_one.mp hdeg |>.elim fun w hw ↦ by
      have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      rw [hw, Finset.mem_singleton] at hv_mem
      rw [hw, hv_mem]
  have hxu : katzVec G α u = 1 + α * katzVec G α v := by
    rw [katzVec_apply_eq_one_add_mul_sum_neighbors G hα hρα u, hnf, Finset.sum_singleton]
  have hGe_nf : (G.deleteEdges {s(u, v)}).neighborFinset u = ∅ := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Finset.notMem_empty, iff_false, not_and, not_not]
    intro hw
    have hw_mem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hw
    rw [hnf, Finset.mem_singleton] at hw_mem
    subst hw_mem
    rfl
  have hρe : α * (G.deleteEdges {s(u, v)}).adjSpectralRadius < 1 :=
    (mul_le_mul_of_nonneg_left (adjSpectralRadius_deleteEdges_le G _) hα.le).trans_lt hρα
  have hxeu : katzVec (G.deleteEdges {s(u, v)}) α u = 1 := by
    rw [katzVec_apply_eq_one_add_mul_sum_neighbors _ hα hρe u, hGe_nf, Finset.sum_empty,
      mul_zero, add_zero]
  have hxpos : katzVec G α u ≠ 0 := (katzVec_pos G hα hρα u).ne'
  rw [hxeu]
  field_simp [hxpos]
  linarith

end EdgeUpdate

/-! ### 4. Node-Removal Update Formulas, Ratio Bound, and Benchmark Witness -/

section NodeUpdate

private lemma avoidingFpwVec_le_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (w : V) (r : ℕ) (i : V) :
    avoidingFpwVec G F w r i ≤ (G.adjMatrix ℝ ^ r) i w := by
  rw [avoidingFpwVec_def, adjMatrix_pow_apply_eq_card_walks]
  dsimp only
  norm_cast
  exact Fintype.card_le_of_injective
    (fun p : {p : G.Walk i w // p.length = r ∧ IsAvoidingFPW F p} ↦
      (⟨p.1, p.2.1⟩ : {p : G.Walk i w // p.length = r}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun (q : {p : G.Walk i w // p.length = r}) ↦ q.1) h)

/-- Summability of `α ^ r * avoidingFpwVec G F w r i` under `0 < α` and
`α * G.adjSpectralRadius < 1`. -/
theorem summable_pow_mul_avoidingFpwVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (w : V) (i : V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    Summable (fun r : ℕ ↦ α ^ r * avoidingFpwVec G F w r i) := by
  have hpow := (Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_smul_adjMatrix G hα hρα) i) w).summable
  simp only [Matrix.smul_apply, smul_eq_mul] at hpow
  exact hpow.of_nonneg_of_le
    (fun r ↦ mul_nonneg (pow_nonneg hα.le r) (avoidingFpwVec_nonneg G F w r i))
    (fun r ↦ mul_le_mul_of_nonneg_left (avoidingFpwVec_le_adjMatrix_pow G F w r i)
      (pow_nonneg hα.le r))

/-- Summability of `α ^ r * fpwVec G w r i` under `0 < α` and `α * G.adjSpectralRadius < 1`. -/
theorem summable_pow_mul_fpwVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (i : V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    Summable (fun r : ℕ ↦ α ^ r * fpwVec G w r i) := by
  simpa only [← avoidingFpwVec_empty] using
    summable_pow_mul_avoidingFpwVec G ∅ w i hα hρα

/-- Unshifted entrywise node-removal Katz centrality update formula via `avoidingFpwVec`. -/
theorem katzVec_sub_deleteNodes_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (deleteNodes G N) α i =
      if i ∉ N then ∑ w ∈ N, katzVec G α w *
        ∑' r : ℕ, α ^ r * avoidingFpwVec G (N.erase w) w r i
      else katzVec G α i - 1 := by
  by_cases hiN : i ∈ N
  · simp only [hiN, not_true_eq_false, ↓reduceIte,
      katzVec_deleteNodes_apply_of_mem G N hα hρα hiN]
  · simp only [hiN, not_false_eq_true, ↓reduceIte]
    have hloss := Pi.hasSum.mp (hasSum_katzVec_sub_deleteNodes G N hα hρα) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hloss
    have hkatz_w : ∀ w : V, Summable (fun r : ℕ ↦
        α ^ r * ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) w) ∧
        katzVec G α w = ∑' r : ℕ, α ^ r * ((G.adjMatrix ℝ ^ r) *ᵥ onesVec V) w := fun w ↦ by
      have hw := Pi.hasSum.mp (hasSum_katzVec G hα hρα) w
      simp only [Pi.smul_apply, smul_eq_mul] at hw
      exact ⟨hw.summable, hw.tsum_eq.symm⟩
    have hprod : ∀ w ∈ N, Summable (fun r : ℕ ↦ α ^ r * ∑ k ∈ Finset.range (r + 1),
        avoidingFpwVec G (N.erase w) w k i *
          (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w)) ∧
        (∑' r : ℕ, α ^ r * avoidingFpwVec G (N.erase w) w r i) * katzVec G α w =
          ∑' r : ℕ, α ^ r * ∑ k ∈ Finset.range (r + 1),
            avoidingFpwVec G (N.erase w) w k i *
              (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) := by
      intro w _
      let f : ℕ → ℝ := fun k ↦ α ^ k * avoidingFpwVec G (N.erase w) w k i
      let g : ℕ → ℝ := fun m ↦ α ^ m * ((G.adjMatrix ℝ ^ m) *ᵥ onesVec V) w
      have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
        mul_nonneg (pow_nonneg hα.le k) (avoidingFpwVec_nonneg G _ w k i)
      have hg_nn : ∀ m : ℕ, 0 ≤ g m := fun m ↦ mul_nonneg (pow_nonneg hα.le m) <| by
        simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one]
        exact Finset.sum_nonneg fun j _ ↦ adjMatrix_pow_nonneg G m w j
      have hf_norm : Summable (fun k ↦ ‖f k‖) := by
        simpa only [Real.norm_of_nonneg (hf_nn _)] using
          summable_pow_mul_avoidingFpwVec G (N.erase w) w i hα hρα
      have hg_norm : Summable (fun m ↦ ‖g m‖) := by
        simpa only [Real.norm_of_nonneg (hg_nn _)] using (hkatz_w w).1
      have hterm : ∀ r : ℕ, (∑ k ∈ Finset.range (r + 1), f k * g (r - k)) =
          α ^ r * ∑ k ∈ Finset.range (r + 1), avoidingFpwVec G (N.erase w) w k i *
            (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) := fun r ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k + (r - k) = r :=
          Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        calc f k * g (r - k) = (α ^ k * α ^ (r - k)) * (avoidingFpwVec G (N.erase w) w k i *
              ((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) := by dsimp only [f, g]; ring
          _ = α ^ r * (avoidingFpwVec G (N.erase w) w k i *
              ((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) := by rw [← pow_add, hkr]
      refine ⟨(hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm).summable.congr hterm, ?_⟩
      rw [(hkatz_w w).2, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
      exact tsum_congr hterm
    calc katzVec G α i - katzVec (deleteNodes G N) α i
        = ∑' r : ℕ, α ^ r * cVecNodes G N r i := hloss.tsum_eq.symm
      _ = ∑' r : ℕ, ∑ w ∈ N, α ^ r * ∑ k ∈ Finset.range (r + 1),
            avoidingFpwVec G (N.erase w) w k i *
              (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) := by
          refine tsum_congr fun r ↦ ?_
          cases r with
          | zero =>
            simp only [cVecNodes_zero, Pi.zero_apply, mul_zero, pow_zero, zero_add,
              Finset.range_one, Finset.sum_singleton, tsub_zero, Matrix.one_mulVec,
              onesVec_apply, mul_one]
            refine (Finset.sum_eq_zero fun w hw ↦ ?_).symm
            have hiw : i ≠ w := fun h ↦ hiN (h ▸ hw)
            simp [hiw]
          | succ m =>
            rw [cVecNodes_apply_eq_sum_avoidingFpwVec G N (Nat.succ_pos m) i]
            simp only [hiN, not_false_eq_true, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw ↦ congrArg (α ^ (m + 1) * ·) ?_
            have hiw : i ≠ w := fun h ↦ hiN (h ▸ hw)
            rw [show Nat.succ m = m + 1 from rfl]
            refine Finset.sum_subset
              (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
              fun k hk hnot ↦ ?_
            have hk0 : k = 0 := by
              simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hk hnot
              omega
            subst hk0
            simp [hiw]
      _ = ∑ w ∈ N, ∑' r : ℕ, α ^ r * ∑ k ∈ Finset.range (r + 1),
            avoidingFpwVec G (N.erase w) w k i *
              (((G.adjMatrix ℝ ^ (r - k)) *ᵥ onesVec V) w) :=
          Summable.tsum_finsetSum fun w hw ↦ (hprod w hw).1
      _ = ∑ w ∈ N, katzVec G α w *
            ∑' r : ℕ, α ^ r * avoidingFpwVec G (N.erase w) w r i :=
          Finset.sum_congr rfl fun w hw ↦ by rw [← (hprod w hw).2, mul_comm]

/-- Distance-shifted entrywise node-removal Katz centrality update formula on a connected graph. -/
theorem katzVec_sub_deleteNodes_apply_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (N : Finset V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (deleteNodes G N) α i =
      if i ∉ N then ∑ w ∈ N, katzVec G α w *
        ∑' r : ℕ, α ^ (r + G.dist i w) *
          avoidingFpwVec G (N.erase w) w (r + G.dist i w) i
      else katzVec G α i - 1 := by
  rw [katzVec_sub_deleteNodes_apply G N hα hρα i]
  by_cases hiN : i ∈ N
  · simp only [hiN, not_true_eq_false, ↓reduceIte]
  · simp only [hiN, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun w hw ↦ congrArg (katzVec G α w * ·) ?_
    have hiw : i ≠ w := fun h ↦ hiN (h ▸ hw)
    refine tsum_nat_shift_eq (summable_pow_mul_avoidingFpwVec G (N.erase w) w i hα hρα)
      fun r hr ↦ ?_
    rw [avoidingFpwVec_apply_of_ne G hG (Finset.notMem_erase w N) hiw r]
    simp only [hr, ↓reduceIte, mul_zero]

/-- Unshifted entrywise singleton-node Katz centrality update formula via `fpwVec`. -/
theorem katzVec_sub_deleteNodes_singleton_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (deleteNodes G {w}) α i =
      if i ≠ w then katzVec G α w * ∑' r : ℕ, α ^ r * fpwVec G w r i
      else katzVec G α i - 1 := by
  simpa only [Finset.mem_singleton, Finset.sum_singleton, Finset.erase_singleton,
    avoidingFpwVec_empty] using katzVec_sub_deleteNodes_apply G {w} hα hρα i

/-- Distance-shifted entrywise singleton-node Katz centrality update formula on a connected
graph. -/
theorem katzVec_sub_deleteNodes_singleton_apply_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (w : V)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) (i : V) :
    katzVec G α i - katzVec (deleteNodes G {w}) α i =
      if i ≠ w then katzVec G α w *
        ∑' r : ℕ, α ^ (r + G.dist i w) * fpwVec G w (r + G.dist i w) i
      else katzVec G α i - 1 := by
  simpa only [Finset.mem_singleton, Finset.sum_singleton, Finset.erase_singleton,
    avoidingFpwVec_empty] using katzVec_sub_deleteNodes_apply_dist G hG {w} hα hρα i

/-- Ratio bound on the Katz centrality of a neighbor `i` of a deleted vertex `w`. -/
theorem katzVec_deleteNodes_singleton_div_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i w : V} (hiw : G.Adj i w)
    {α : ℝ} (hα : 0 < α) (hρα : α * G.adjSpectralRadius < 1) :
    katzVec (deleteNodes G {w}) α i / katzVec G α i ≤
      1 - α * katzVec G α w / katzVec G α i := by
  have hne : i ≠ w := hiw.ne
  have hdiff := katzVec_sub_deleteNodes_singleton_apply G w hα hρα i
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdiff
  have h1 : fpwVec G w 1 i = 1 := by
    rw [fpwVec_succ_eq_pow_deleteNodes_mul_adjMatrix G w 0, pow_zero, Matrix.one_mul,
      ← adjCol_def, adjCol_apply]
    simp only [hiw, ↓reduceIte]
  have hsumm := summable_pow_mul_fpwVec G w i hα hρα
  have hge : α ≤ ∑' r : ℕ, α ^ r * fpwVec G w r i := by
    have hle := hsumm.le_tsum 1 fun r _ ↦ mul_nonneg (pow_nonneg hα.le r) (fpwVec_nonneg G w r i)
    simpa [h1] using hle
  have hi_pos := katzVec_pos G hα hρα i
  have hw_pos := katzVec_pos G hα hρα w
  have hsub_ge : α * katzVec G α w ≤ katzVec G α i - katzVec (deleteNodes G {w}) α i := by
    rw [hdiff, mul_comm α]
    exact mul_le_mul_of_nonneg_left hge hw_pos.le
  have hdiv : α * katzVec G α w / katzVec G α i ≤
      (katzVec G α i - katzVec (deleteNodes G {w}) α i) / katzVec G α i :=
    div_le_div_of_nonneg_right hsub_ge hi_pos.le
  rw [sub_div, div_self hi_pos.ne'] at hdiv
  linarith

/-- Spectral radius upper bound `toyGraph.adjSpectralRadius ≤ 4` on the 5-vertex wheel graph. -/
theorem toyGraph_adjSpectralRadius_le_four : toyGraph.adjSpectralRadius ≤ 4 := by
  calc toyGraph.adjSpectralRadius ≤ (⊤ : SimpleGraph (Fin 5)).adjSpectralRadius :=
        SimpleGraph.adjSpectralRadius_mono le_top
    _ = 4 := by rw [SimpleGraph.adjSpectralRadius_top, Fintype.card_fin]; norm_num

/-- Admissible damping parameter witness `α = 0.1` for `toyGraph`. -/
theorem toyGraph_damping_valid :
    0 < (0.1 : ℝ) ∧ (0.1 : ℝ) * toyGraph.adjSpectralRadius < 1 :=
  ⟨by norm_num, by linarith [toyGraph_adjSpectralRadius_le_four]⟩

end NodeUpdate

end Papers.arxiv_2411_19560
