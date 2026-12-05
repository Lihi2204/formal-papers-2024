/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Hsin Wang, Justin Baker, Cory Hauck,
   Bao Wang, "Learning to Control the Smoothness of Graph Convolutional Network Features",
   arXiv:2410.14604 (v1), https://arxiv.org/abs/2410.14604v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14604.SpectralEquivalence
public import Papers.arxiv_2410_14604.ActivationGeometry
public import Papers.arxiv_2410_14604.SmoothnessLinearAndLeaky
public import Papers.arxiv_2410_14604.SmoothnessReLU

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Smoothness Control Term (SCT) and Layer-Wise Smoothness Guarantees

Formalizes Section 5 of `arXiv:2410.14604v1` under standard Lean axioms:

1. **SCT eigenspace membership and shift invariance**: `sctTerm G α ∈ featureEigenspace D G`
   (including the pooling designs `sctWeightPool1` and `sctWeightPool2`), invariance of
   `projMPerp` and `orthDist` under `Z ↦ Z + sctTerm G α`, and preservation of the ReLU and
   Leaky ReLU contraction bounds under adding `sctTerm G α`.
2. **Layer-wise unnormalized smoothness guarantees**: contraction bounds on `orthDist` for
   `gcnLayer`, `gcnSctLayer`, `gcniiSctLayer`, and `egnnSctLayer` with ReLU and Leaky ReLU.
3. **Connected-graph row reductions**: identification of each row of `sctTerm`, `gcnSctLayer`,
   `gcniiSctLayer`, and `egnnSctLayer` with `actVec σ (shiftedVec G z c)`.
4. **Row-wise normalized smoothness control for GCN-SCT**: full `[reluMinSmoothness G z, 1]`
   controllability (and sharp lower bound across all `α`) under ReLU, and full `[0, 1)`
   controllability under Leaky ReLU (`0 < a < 1`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.14604v1`):
- Section 2.2: `orthDist_gcnLayer_relu_le`,
  `orthDist_gcnLayer_leakyRelu_bounds`.
- Section 3.3 and Section 5:
  `sctTerm_mem_featureEigenspace`, `projMPerp_add_sctTerm`, `orthDist_add_sctTerm`,
  `orthDist_relu_add_sctTerm_le`, `orthDist_leakyRelu_add_sctTerm_bounds`,
  `orthDist_gcnSctLayer_relu_le`, `orthDist_gcnSctLayer_leakyRelu_bounds`,
  `sctTerm_row_of_connected`, `gcnSctLayer_row_eq_actVec_shiftedVec`,
  `gcniiSctLayer_row_eq_actVec_shiftedVec`, `egnnSctLayer_row_eq_actVec_shiftedVec`,
  `gcnSctLayer_row_smoothness_control_relu`, and `gcnSctLayer_row_smoothness_control_leakyRelu`.
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. SCT Membership, Pooling Coordinates, and Eigenspace-Shift Invariance -/

section SCTMembershipAndInvariance

variable {D V : Type*} [Fintype V]

/-- Every smoothness control term `\mathbf{B}_{\bm{\alpha}} = \sum_{C} \bm{\alpha}_C
\mathbf{e}_C^\top` lies in `featureEigenspace D G`. -/
theorem sctTerm_mem_featureEigenspace [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : G.ConnectedComponent → D → ℝ) :
    sctTerm G α ∈ featureEigenspace D G :=
  (mem_featureEigenspace_iff_exists_sum G (sctTerm G α)).mpr ⟨α, by convert sctTerm_def G α⟩

/-- SCT formed from `sctWeightPool1` lies in `featureEigenspace D G`. -/
theorem sctTerm_sctWeightPool1_mem_featureEigenspace [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W : Matrix D G.ConnectedComponent ℝ) (H : Matrix D V ℝ) :
    sctTerm G (fun C i ↦ sctWeightPool1 G W H i C) ∈ featureEigenspace D G :=
  sctTerm_mem_featureEigenspace G _

/-- SCT formed from `sctWeightPool2` lies in `featureEigenspace D G`. -/
theorem sctTerm_sctWeightPool2_mem_featureEigenspace [Fintype D] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Matrix D G.ConnectedComponent ℝ → Matrix D G.ConnectedComponent ℝ)
    (β : ℝ) (W₀ W₁ : Matrix D D ℝ) (H0 H : Matrix D V ℝ) :
    sctTerm G (fun C i ↦ sctWeightPool2 G φ β W₀ W₁ H0 H i C) ∈ featureEigenspace D G :=
  sctTerm_mem_featureEigenspace G _

/-- Pooling against `componentBasisMatrix G` computes the component-eigenvector inner products
of each feature row. -/
theorem mul_componentBasisMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Matrix D V ℝ) (i : D) (C : G.ConnectedComponent) :
    (H * componentBasisMatrix G) i C = ⟪G.augComponentVec C, WithLp.toLp 2 (H i)⟫_ℝ := by
  rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, componentBasisMatrix_apply]

/-- Adding `sctTerm G α` leaves the orthogonal complement `projMPerp G Z` invariant. -/
theorem projMPerp_add_sctTerm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) :
    projMPerp G (Z + sctTerm G α) = projMPerp G Z :=
  projMPerp_add_of_mem G (sctTerm_mem_featureEigenspace G α)

/-- Adding `sctTerm G α` leaves `orthDist G Z` invariant. -/
theorem orthDist_add_sctTerm [Fintype D] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) :
    orthDist G (Z + sctTerm G α) = orthDist G Z :=
  orthDist_add_of_mem G (sctTerm_mem_featureEigenspace G α)

/-- ReLU preserves the unnormalized contraction bound under adding `sctTerm G α`. -/
theorem orthDist_relu_add_sctTerm_le [Fintype D] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Z : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) :
    orthDist G (reluMat (Z + sctTerm G α)) ≤ orthDist G Z :=
  orthDist_reluMat_le_of_projMPerp_eq G (projMPerp_add_sctTerm G Z α).symm

/-- Leaky ReLU (`0 ≤ a ≤ 1`) preserves the two-sided unnormalized smoothness bounds under adding
`sctTerm G α`. -/
theorem orthDist_leakyRelu_add_sctTerm_bounds [Fintype D] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (Z : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    a * orthDist G Z ≤ orthDist G (leakyReluMat a (Z + sctTerm G α)) ∧
      orthDist G (leakyReluMat a (Z + sctTerm G α)) ≤ orthDist G Z :=
  orthDist_leakyReluMat_bounds_of_projMPerp_eq G ha0 ha1 (projMPerp_add_sctTerm G Z α).symm

end SCTMembershipAndInvariance

/-! ### 2. Unnormalized Smoothness Bounds for GCN, GCN-SCT, GCNII-SCT, and EGNN-SCT Layers -/

section LayerContractionBounds

variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem gcnLayer_relu_eq (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    gcnLayer G Real.relu W H = reluMat (W * H * G.augNormAdjMatrix) := by
  ext i v
  rw [gcnLayer_apply, reluMat_apply]

private theorem gcnLayer_leakyRelu_eq (a : ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    gcnLayer G (Real.leakyRelu a) W H = leakyReluMat a (W * H * G.augNormAdjMatrix) := by
  ext i v
  rw [gcnLayer_apply, leakyReluMat_apply]

private theorem gcnSctLayer_relu_eq (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    gcnSctLayer G Real.relu W H α = reluMat (W * H * G.augNormAdjMatrix + sctTerm G α) := by
  ext i v
  rw [gcnSctLayer_apply, reluMat_apply]

private theorem gcnSctLayer_leakyRelu_eq (a : ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    gcnSctLayer G (Real.leakyRelu a) W H α =
      leakyReluMat a (W * H * G.augNormAdjMatrix + sctTerm G α) := by
  ext i v
  rw [gcnSctLayer_apply, leakyReluMat_apply]

omit [Fintype D] in
private theorem gcniiSctLayer_relu_eq (α β : ℝ) (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ)
    (γ : G.ConnectedComponent → D → ℝ) :
    gcniiSctLayer G Real.relu α β W H0 H γ =
      reluMat
        ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
          ((1 - β) • (1 : Matrix V V ℝ) + β • W)) + sctTerm G γ) := by
  ext i v
  rw [gcniiSctLayer_apply, reluMat_apply]

omit [Fintype D] in
private theorem gcniiSctLayer_leakyRelu_eq (a α β : ℝ) (W : Matrix V V ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    gcniiSctLayer G (Real.leakyRelu a) α β W H0 H γ =
      leakyReluMat a
        ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
          ((1 - β) • (1 : Matrix V V ℝ) + β • W)) + sctTerm G γ) := by
  ext i v
  rw [gcniiSctLayer_apply, leakyReluMat_apply]

private theorem egnnSctLayer_relu_eq (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    egnnSctLayer G Real.relu c₁ c₂ cmin W H0 H γ =
      reluMat
        (W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) + sctTerm G γ) := by
  ext i v
  rw [egnnSctLayer_apply, reluMat_apply]

private theorem egnnSctLayer_leakyRelu_eq (a c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    egnnSctLayer G (Real.leakyRelu a) c₁ c₂ cmin W H0 H γ =
      leakyReluMat a
        (W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) + sctTerm G γ) := by
  ext i v
  rw [egnnSctLayer_apply, leakyReluMat_apply]

/-- Unnormalized smoothness contraction for a standard ReLU GCN layer. -/
theorem orthDist_gcnLayer_relu_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    orthDist G (gcnLayer G Real.relu W H) ≤
      maxSingularValue W * spectralGapRadius G * orthDist G H := by
  rw [gcnLayer_relu_eq]
  exact (orthDist_reluMat_le G _).trans (orthDist_linear_gcn_le G W H)

/-- Unnormalized smoothness bounds for a Leaky ReLU (`0 ≤ a ≤ 1`) GCN layer. -/
theorem orthDist_gcnLayer_leakyRelu_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    a * orthDist G (W * H * G.augNormAdjMatrix) ≤ orthDist G (gcnLayer G (Real.leakyRelu a) W H) ∧
      orthDist G (gcnLayer G (Real.leakyRelu a) W H) ≤
        maxSingularValue W * spectralGapRadius G * orthDist G H := by
  rw [gcnLayer_leakyRelu_eq]
  have hbounds := orthDist_leakyReluMat_bounds G ha0 ha1 (W * H * G.augNormAdjMatrix)
  exact ⟨hbounds.1, hbounds.2.trans (orthDist_linear_gcn_le G W H)⟩

/-- Unnormalized smoothness contraction for a ReLU GCN-SCT layer: adding `sctTerm G α` preserves
the Oono–Suzuki eigenspace contraction bound. -/
theorem orthDist_gcnSctLayer_relu_le (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    orthDist G (gcnSctLayer G Real.relu W H α) ≤
      maxSingularValue W * spectralGapRadius G * orthDist G H := by
  rw [gcnSctLayer_relu_eq]
  exact (orthDist_relu_add_sctTerm_le G (W * H * G.augNormAdjMatrix) α).trans
    (orthDist_linear_gcn_le G W H)

/-- Unnormalized smoothness bounds for a Leaky ReLU (`0 ≤ a ≤ 1`) GCN-SCT layer. -/
theorem orthDist_gcnSctLayer_leakyRelu_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) :
    a * orthDist G (W * H * G.augNormAdjMatrix) ≤
        orthDist G (gcnSctLayer G (Real.leakyRelu a) W H α) ∧
      orthDist G (gcnSctLayer G (Real.leakyRelu a) W H α) ≤
        maxSingularValue W * spectralGapRadius G * orthDist G H := by
  rw [gcnSctLayer_leakyRelu_eq]
  have hbounds :=
    orthDist_leakyRelu_add_sctTerm_bounds G ha0 ha1 (W * H * G.augNormAdjMatrix) α
  exact ⟨hbounds.1, hbounds.2.trans (orthDist_linear_gcn_le G W H)⟩

/-- Under the contraction condition `s_max(W) * λ ≤ 1`, every ReLU GCN-SCT layer brings features
at least as close to `featureEigenspace D G` as the input `H`. -/
theorem orthDist_gcnSctLayer_relu_le_of_contraction {W : Matrix D D ℝ}
    (hW : maxSingularValue W * spectralGapRadius G ≤ 1) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    orthDist G (gcnSctLayer G Real.relu W H α) ≤ orthDist G H :=
  (orthDist_gcnSctLayer_relu_le G W H α).trans
    (mul_le_of_le_one_left (orthDist_nonneg G H) hW)

/-- Under `s_max(W) * λ ≤ 1` and `0 ≤ a ≤ 1`, every Leaky ReLU GCN-SCT layer brings features at
least as close to `featureEigenspace D G` as `H`. -/
theorem orthDist_gcnSctLayer_leakyRelu_le_of_contraction {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {W : Matrix D D ℝ} (hW : maxSingularValue W * spectralGapRadius G ≤ 1) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    orthDist G (gcnSctLayer G (Real.leakyRelu a) W H α) ≤ orthDist G H :=
  (orthDist_gcnSctLayer_leakyRelu_bounds G ha0 ha1 W H α).2.trans
    (mul_le_of_le_one_left (orthDist_nonneg G H) hW)

/-- Unnormalized smoothness contraction for a ReLU GCNII-SCT layer relative to its linear
pre-activation features. -/
theorem orthDist_gcniiSctLayer_relu_le (α β : ℝ) (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ)
    (γ : G.ConnectedComponent → D → ℝ) :
    orthDist G (gcniiSctLayer G Real.relu α β W H0 H γ) ≤
      orthDist G
        (((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
          ((1 - β) • (1 : Matrix V V ℝ) + β • W)) := by
  rw [gcniiSctLayer_relu_eq]
  exact orthDist_relu_add_sctTerm_le G _ γ

/-- Two-sided unnormalized smoothness bounds for a Leaky ReLU (`0 ≤ a ≤ 1`) GCNII-SCT layer
relative to its linear pre-activation features. -/
theorem orthDist_gcniiSctLayer_leakyRelu_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (α β : ℝ) (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    let Z :=
      ((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
        ((1 - β) • (1 : Matrix V V ℝ) + β • W)
    a * orthDist G Z ≤ orthDist G (gcniiSctLayer G (Real.leakyRelu a) α β W H0 H γ) ∧
      orthDist G (gcniiSctLayer G (Real.leakyRelu a) α β W H0 H γ) ≤ orthDist G Z := by
  intro Z
  rw [gcniiSctLayer_leakyRelu_eq]
  exact orthDist_leakyRelu_add_sctTerm_bounds G ha0 ha1 Z γ

/-- Unnormalized smoothness contraction for a ReLU EGNN-SCT layer. -/
theorem orthDist_egnnSctLayer_relu_le (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    orthDist G (egnnSctLayer G Real.relu c₁ c₂ cmin W H0 H γ) ≤
      maxSingularValue W *
        orthDist G (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) := by
  rw [egnnSctLayer_relu_eq]
  exact (orthDist_relu_add_sctTerm_le G _ γ).trans (orthDist_mul_left_le G W _)

/-- Two-sided unnormalized smoothness bounds for a Leaky ReLU (`0 ≤ a ≤ 1`) EGNN-SCT layer. -/
theorem orthDist_egnnSctLayer_leakyRelu_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ) (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    let Z := c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)
    a * orthDist G (W * Z) ≤
        orthDist G (egnnSctLayer G (Real.leakyRelu a) c₁ c₂ cmin W H0 H γ) ∧
      orthDist G (egnnSctLayer G (Real.leakyRelu a) c₁ c₂ cmin W H0 H γ) ≤
        maxSingularValue W * orthDist G Z := by
  intro Z
  rw [egnnSctLayer_leakyRelu_eq]
  have hbounds := orthDist_leakyRelu_add_sctTerm_bounds G ha0 ha1 (W * Z) γ
  exact ⟨hbounds.1, hbounds.2.trans (orthDist_mul_left_le G W Z)⟩

end LayerContractionBounds

/-! ### 3. Connected-Graph Row Reductions to `shiftedVec` -/

section ConnectedRowReductions

/-- On a connected graph, each row `i` of `sctTerm G α` is a scalar multiple of the unique
eigenvector `G.augConstEigenvector`. -/
theorem sctTerm_row_of_connected {D V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (α : G.ConnectedComponent → D → ℝ) (i : D) :
    WithLp.toLp 2 (sctTerm G α i) =
      (∑ C : G.ConnectedComponent, α C i) • G.augConstEigenvector := by
  ext v
  change sctTerm G α i v = ((∑ C : G.ConnectedComponent, α C i) • G.augConstEigenvector) v
  rw [sctTerm_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [hconn.augComponentVec_eq C]

/-- On a connected graph, `Fintype.card G.ConnectedComponent = 1`, so a component-independent SCT
parameter `fun _ _ ↦ c` yields row `c • G.augConstEigenvector`. -/
theorem sctTerm_const_row_of_connected {D V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (c : ℝ) (i : D) :
    WithLp.toLp 2 (sctTerm G (fun _ _ ↦ c) i) = c • G.augConstEigenvector := by
  have hcard : Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hconn]
  rw [sctTerm_row_of_connected hconn, Finset.sum_const, Finset.card_univ, hcard, one_nsmul]

private theorem toLp_row_eq_actVec_shiftedVec {D V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (σ : ℝ → ℝ)
    (Z : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) (i : D) (row : V → ℝ)
    (hrow : ∀ v, row v = σ ((Z + sctTerm G α) i v)) :
    WithLp.toLp 2 row =
      actVec σ
        (shiftedVec G (WithLp.toLp 2 (Z i)) (-(∑ C : G.ConnectedComponent, α C i))) := by
  ext v
  have hsct : sctTerm G α i v =
      (∑ C : G.ConnectedComponent, α C i) * G.augConstEigenvector v := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) (sctTerm_row_of_connected hconn α i)
    rw [PiLp.smul_apply, smul_eq_mul] at h0
    convert h0
  change row v = _
  rw [hrow v, actVec_apply, shiftedVec_apply, Matrix.add_apply, hsct, neg_mul, sub_neg_eq_add]

/-- On a connected graph, row `i` of `gcnSctLayer G σ W H α` reduces to `actVec σ` applied to
`shiftedVec` of row `i` of `W * H * G.augNormAdjMatrix`. -/
theorem gcnSctLayer_row_eq_actVec_shiftedVec {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (σ : ℝ → ℝ)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) (α : G.ConnectedComponent → D → ℝ) (i : D) :
    WithLp.toLp 2 (gcnSctLayer G σ W H α i) =
      actVec σ
        (shiftedVec G (WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i))
          (-(∑ C : G.ConnectedComponent, α C i))) :=
  toLp_row_eq_actVec_shiftedVec hconn σ (W * H * G.augNormAdjMatrix) α i _
    (gcnSctLayer_apply G σ W H α i)

/-- Constant-parameter specialization of `gcnSctLayer_row_eq_actVec_shiftedVec`: using
`α := fun _ _ ↦ -c` produces the exact shift `shiftedVec G z c`. -/
theorem gcnSctLayer_row_eq_actVec_shiftedVec_const {D V : Type*} [Fintype D] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (σ : ℝ → ℝ)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) (c : ℝ) (i : D) :
    WithLp.toLp 2 (gcnSctLayer G σ W H (fun _ _ ↦ -c) i) =
      actVec σ (shiftedVec G (WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i)) c) := by
  have hcard : Fintype.card G.ConnectedComponent = 1 := by
    rw [← Nat.card_eq_fintype_card, G.card_connectedComponent_eq_one_iff.mpr hconn]
  rw [gcnSctLayer_row_eq_actVec_shiftedVec hconn, Finset.sum_const, Finset.card_univ, hcard,
    one_nsmul, neg_neg]

/-- On a connected graph, row `i` of `gcniiSctLayer G σ α β W H0 H γ` reduces to `actVec σ`
applied to `shiftedVec` of the pre-activation GCNII row. -/
theorem gcniiSctLayer_row_eq_actVec_shiftedVec {D V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (σ : ℝ → ℝ) (α β : ℝ)
    (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) (i : D) :
    WithLp.toLp 2 (gcniiSctLayer G σ α β W H0 H γ i) =
      actVec σ
        (shiftedVec G
          (WithLp.toLp 2
            ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
              ((1 - β) • (1 : Matrix V V ℝ) + β • W)) i))
          (-(∑ C : G.ConnectedComponent, γ C i))) :=
  toLp_row_eq_actVec_shiftedVec hconn σ _ γ i _ (gcniiSctLayer_apply G σ α β W H0 H γ i)

/-- On a connected graph, row `i` of `egnnSctLayer G σ c₁ c₂ cmin W H0 H γ` reduces to
`actVec σ` applied to `shiftedVec` of the pre-activation EGNN row. -/
theorem egnnSctLayer_row_eq_actVec_shiftedVec {D V : Type*} [Fintype D] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (σ : ℝ → ℝ)
    (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ) (H0 H : Matrix D V ℝ)
    (γ : G.ConnectedComponent → D → ℝ) (i : D) :
    WithLp.toLp 2 (egnnSctLayer G σ c₁ c₂ cmin W H0 H γ i) =
      actVec σ
        (shiftedVec G
          (WithLp.toLp 2
            ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix))) i))
          (-(∑ C : G.ConnectedComponent, γ C i))) :=
  toLp_row_eq_actVec_shiftedVec hconn σ _ γ i _ (egnnSctLayer_apply G σ c₁ c₂ cmin W H0 H γ i)

end ConnectedRowReductions

/-! ### 4. Row-Wise Normalized Smoothness Control for GCN-SCT -/

section RowSmoothnessControl

/-- On a connected graph, if row `i` of `W * H * G.augNormAdjMatrix` has nonvanishing orthogonal
component `projVecMPerp G z ≠ 0`, then ReLU `gcnSctLayer` rows satisfy the sharp lower bound
`reluMinSmoothness G z ≤ s(·)` for all `α` and achieve every value in `[reluMinSmoothness G z, 1]`
by varying the constant SCT scalar `C ↦ -c` (matching `prop_smoothness_control_relu`). -/
theorem gcnSctLayer_row_smoothness_control_relu {D V : Type*} [Fintype D] [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (W : Matrix D D ℝ) (H : Matrix D V ℝ) (i : D)
    (hz : projVecMPerp G (WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i)) ≠ 0) :
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i)
    (∀ α : G.ConnectedComponent → D → ℝ,
      reluMinSmoothness G z ≤
        normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i))) ∧
    (∀ t ∈ Set.Icc (reluMinSmoothness G z) 1, ∃ α : G.ConnectedComponent → D → ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i)) = t) ∧
    Set.range (fun α : G.ConnectedComponent → D → ℝ ↦
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i))) =
      Set.Icc (reluMinSmoothness G z) 1 ∧
    Set.range (fun c : ℝ ↦
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H (fun _ _ ↦ -c) i))) =
      Set.Icc (reluMinSmoothness G z) 1 ∧
    (∀ c : ℝ, Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z ≤ c →
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H (fun _ _ ↦ -c) i)) =
        1) ∧
    AntitoneOn
      (fun c : ℝ ↦
        normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H (fun _ _ ↦ -c) i)))
      (Set.Iio (Real.sqrt (∑ v : V, (G.augDeg v : ℝ)) * maxWeightedSignal G z)) := by
  intro z
  have hprop := prop_smoothness_control_relu hconn hz
  have hfun : ∀ c : ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H (fun _ _ ↦ -c) i)) =
        normalizedSmoothness G (actVec Real.relu (shiftedVec G z c)) := fun c ↦ by
    rw [gcnSctLayer_row_eq_actVec_shiftedVec_const hconn Real.relu W H c i]
  have hlower : ∀ α : G.ConnectedComponent → D → ℝ,
      reluMinSmoothness G z ≤
        normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i)) := fun α ↦ by
    rw [gcnSctLayer_row_eq_actVec_shiftedVec hconn Real.relu W H α i]
    exact reluMinSmoothness_le_normalizedSmoothness_actVec_relu hconn z _
  have hattain : ∀ t ∈ Set.Icc (reluMinSmoothness G z) 1,
      ∃ α : G.ConnectedComponent → D → ℝ,
        normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i)) = t := by
    intro t ht
    have hmem : t ∈ Set.range fun c : ℝ ↦
        normalizedSmoothness G (actVec Real.relu (shiftedVec G z c)) := hprop.2.2.2.2 ▸ ht
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun _ _ ↦ -c, ?_⟩
    rw [hfun c]
    exact hc
  have hrange : Set.range (fun α : G.ConnectedComponent → D → ℝ ↦
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G Real.relu W H α i))) =
      Set.Icc (reluMinSmoothness G z) 1 := by
    ext t
    exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ ⟨hlower α, normalizedSmoothness_le_one G _⟩, hattain t⟩
  refine ⟨hlower, hattain, hrange, ?_, ?_, ?_⟩
  · simp_rw [hfun]
    exact hprop.2.2.2.2
  · simp_rw [hfun]
    exact hprop.2.2.1
  · simp_rw [hfun]
    exact hprop.2.2.2.1

/-- On a connected graph, if row `i` of `W * H * G.augNormAdjMatrix` has `projVecMPerp G z ≠ 0`,
then Leaky ReLU (`0 < a < 1`) `gcnSctLayer` rows stay strictly below `1` for all `α` and achieve
every smoothness value in `[0, 1)` by varying the constant SCT scalar `C ↦ -c`. -/
theorem gcnSctLayer_row_smoothness_control_leakyRelu {D V : Type*} [Fintype D] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) (i : D)
    (hz : projVecMPerp G (WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i)) ≠ 0)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ α : G.ConnectedComponent → D → ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i)) < 1) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ α : G.ConnectedComponent → D → ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i)) = t) ∧
    Set.range (fun α : G.ConnectedComponent → D → ℝ ↦
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i))) =
      Set.Ico 0 1 ∧
    Set.range (fun c : ℝ ↦
      normalizedSmoothness G
        (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H (fun _ _ ↦ -c) i))) =
      Set.Ico 0 1 ∧
    IsLeast
      (Set.range fun c : ℝ ↦
        normalizedSmoothness G
          (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H (fun _ _ ↦ -c) i))) 0 ∧
    sSup
      (Set.range fun c : ℝ ↦
        normalizedSmoothness G
          (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H (fun _ _ ↦ -c) i))) = 1 := by
  let z : EuclideanSpace ℝ V := WithLp.toLp 2 ((W * H * G.augNormAdjMatrix) i)
  have hprop := prop_smoothness_control_leaky_relu G hconn hz ha0 ha1
  have hfun : ∀ c : ℝ,
      normalizedSmoothness G
        (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H (fun _ _ ↦ -c) i)) =
        normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z c)) := fun c ↦ by
    rw [gcnSctLayer_row_eq_actVec_shiftedVec_const hconn (Real.leakyRelu a) W H c i]
  have hlt : ∀ α : G.ConnectedComponent → D → ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i)) < 1 :=
    fun α ↦ by
      rw [gcnSctLayer_row_eq_actVec_shiftedVec hconn (Real.leakyRelu a) W H α i]
      exact normalizedSmoothness_actVec_leakyRelu_lt_one G hconn hz ha0 ha1 _
  have hattain : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ α : G.ConnectedComponent → D → ℝ,
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i)) = t := by
    intro t ht
    have hmem : t ∈ Set.range fun c : ℝ ↦
        normalizedSmoothness G (actVec (Real.leakyRelu a) (shiftedVec G z c)) :=
      hprop.2.2.2 ▸ ht
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun _ _ ↦ -c, ?_⟩
    rw [hfun c]
    exact hc
  have hrange : Set.range (fun α : G.ConnectedComponent → D → ℝ ↦
      normalizedSmoothness G (WithLp.toLp 2 (gcnSctLayer G (Real.leakyRelu a) W H α i))) =
      Set.Ico 0 1 := by
    ext t
    exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ ⟨normalizedSmoothness_nonneg G _, hlt α⟩, hattain t⟩
  refine ⟨hlt, hattain, hrange, ?_, ?_, ?_⟩
  · simp_rw [hfun]
    exact hprop.2.2.2
  · simp_rw [hfun]
    exact hprop.2.1
  · simp_rw [hfun]
    exact hprop.2.2.1

end RowSmoothnessControl

end Papers.arxiv_2410_14604
