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

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Combinatorics.SpectralGraph.AugmentedAdjacency
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real

/-!
# Core Definitions and Orthogonal Projections for Smoothness Control in GCNs

Defines the canonical spaces, orthogonal decompositions, smoothness measures, activation operators,
and smoothness-control layer architectures from `arXiv:2410.14604v1` on shared `Mathlib`, `TauCeti`,
and `PaperLib` carriers:

1. **Eigenspace tensor subspace `\mathbb{R}^d \otimes \mathcal{M}` and orthogonal projections**:
   `featureEigenspace`, `projVecM`, `projVecMPerp`, `projM`, `projMPerp`, together with their
   Kronecker-sum formulas, rowwise correspondence, and Pythagorean decompositions under the
   Frobenius inner product (`TauCeti.Analysis.Matrix.Frobenius`).
2. **Smoothness notions**: `orthDist`, `dirichletEnergySq`, `dirichletEnergy`,
   `normalizedDirichletEnergy`, and `normalizedSmoothness`.
3. **Elementwise decompositions, activations, and GCN-SCT architectures**: `posPart`, `negPart`,
   `reluMat`, `leakyReluMat`, `actVec`, `shiftedVec`, `componentBasisMatrix`, `sctTerm`,
   `gcnLayer`, `gcnSctLayer`, `gcniiLayer`, `gcniiSctLayer`, `egnnLayer`, `egnnSctLayer`,
   `sctWeightPool1`, and `sctWeightPool2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.14604v1`):
- Sections 1–2: Frobenius inner product, `featureEigenspace`, `projM`,
  `projMPerp`, `orthDist`, `dirichletEnergy`, `normalizedDirichletEnergy`.
- Sections 3–4:
  `posPart`, `negPart`, `reluMat`, `leakyReluMat`, `actVec`, `normalizedSmoothness`, `shiftedVec`.
- Section 5:
  `componentBasisMatrix`, `sctTerm`, `gcnLayer`, `gcnSctLayer`, `gcniiLayer`, `gcniiSctLayer`,
  `egnnLayer`, `egnnSctLayer`, `sctWeightPool1`, `sctWeightPool2`.

## Formalization Notes

None in definitions; statement discrepancies in later sections are formalized in
`SmoothnessErrata.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Matrix-Vector Subspace `\mathbb{R}^d \otimes \mathcal{M}` and Projections -/

section VectorProjections

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orthogonal projection `\mathbf{z}_{\mathcal{M}}` of a node signal
`z : EuclideanSpace ℝ V` onto `G.augNormAdjEigenspace`. -/
noncomputable def projVecM (z : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  G.augNormAdjEigenspace.starProjection z

/-- Definitional expansion of `projVecM`. -/
theorem projVecM_def (z : EuclideanSpace ℝ V) :
    projVecM G z = G.augNormAdjEigenspace.starProjection z := by rfl

/-- Orthogonal complement `\mathbf{z}_{\mathcal{M}^\perp} = \mathbf{z} - \mathbf{z}_{\mathcal{M}}`
for a node signal `z : EuclideanSpace ℝ V`. -/
noncomputable def projVecMPerp (z : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  z - projVecM G z

/-- Definitional expansion of `projVecMPerp`. -/
theorem projVecMPerp_def (z : EuclideanSpace ℝ V) :
    projVecMPerp G z = z - projVecM G z := by rfl

/-- `projVecM G z` belongs to `G.augNormAdjEigenspace`. -/
theorem projVecM_mem (z : EuclideanSpace ℝ V) : projVecM G z ∈ G.augNormAdjEigenspace :=
  G.augNormAdjEigenspace.starProjection_apply_mem z

/-- Decomposition `\mathbf{z} = \mathbf{z}_{\mathcal{M}} + \mathbf{z}_{\mathcal{M}^\perp}`. -/
theorem projVecM_add_projVecMPerp (z : EuclideanSpace ℝ V) :
    projVecM G z + projVecMPerp G z = z := by
  rw [projVecMPerp_def, add_sub_cancel]

/-- Orthogonality of `projVecMPerp G z` to every eigenvector in `G.augNormAdjEigenspace`. -/
theorem inner_projVecMPerp_eq_zero_of_mem {z y : EuclideanSpace ℝ V}
    (hy : y ∈ G.augNormAdjEigenspace) :
    ⟪projVecMPerp G z, y⟫_ℝ = 0 := by
  rw [projVecMPerp_def, projVecM_def]
  exact G.augNormAdjEigenspace.starProjection_inner_eq_zero z y hy

/-- Orthogonality `\langle \mathbf{z}_{\mathcal{M}}, \mathbf{z}_{\mathcal{M}^\perp} \rangle = 0`. -/
theorem inner_projVecM_projVecMPerp (z : EuclideanSpace ℝ V) :
    ⟪projVecM G z, projVecMPerp G z⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_projVecMPerp_eq_zero_of_mem G (projVecM_mem G z)

/-- Pythagorean identity `\|\mathbf{z}\|^2 = \|\mathbf{z}_{\mathcal{M}}\|^2 +
\|\mathbf{z}_{\mathcal{M}^\perp}\|^2`. -/
theorem norm_sq_eq_projVecM_add_projVecMPerp (z : EuclideanSpace ℝ V) :
    ‖z‖ ^ 2 = ‖projVecM G z‖ ^ 2 + ‖projVecMPerp G z‖ ^ 2 := by
  have hsum : z = projVecM G z + projVecMPerp G z := (projVecM_add_projVecMPerp G z).symm
  conv_lhs => rw [hsum]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_projVecM_projVecMPerp G z)

/-- Expansion of `projVecM G z` in the canonical nonnegative component basis
`G.augComponentVec`. -/
theorem projVecM_eq_sum (z : EuclideanSpace ℝ V) :
    projVecM G z =
      ∑ C : G.ConnectedComponent, ⟪G.augComponentVec C, z⟫_ℝ • G.augComponentVec C := by
  have hsum : (∑ C : G.ConnectedComponent, ⟪G.augComponentVec C, z⟫_ℝ • G.augComponentVec C) ∈
      G.augNormAdjEigenspace :=
    Submodule.sum_mem _ fun C _ ↦
      Submodule.smul_mem _ _ (G.augComponentVec_mem_augNormAdjEigenspace C)
  have horth : ∀ y ∈ G.augNormAdjEigenspace,
      ⟪z - ∑ C : G.ConnectedComponent, ⟪G.augComponentVec C, z⟫_ℝ • G.augComponentVec C, y⟫_ℝ =
        0 := by
    intro y hy
    rw [G.eq_sum_inner_augComponentVec_of_mem hy, inner_sum]
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    rw [inner_smul_right, inner_sub_left, sum_inner]
    have hproj : ∑ C' : G.ConnectedComponent,
        ⟪⟪G.augComponentVec C', z⟫_ℝ • G.augComponentVec C', G.augComponentVec C⟫_ℝ =
        ⟪G.augComponentVec C, z⟫_ℝ := by
      simp_rw [inner_smul_left, starRingEnd_apply, star_trivial]
      rw [Finset.sum_eq_single C]
      · rw [real_inner_self_eq_norm_sq, G.orthonormal_augComponentVec.1 C, one_pow, mul_one]
      · intro C' _ hC'
        rw [G.orthonormal_augComponentVec.2 hC', mul_zero]
      · intro hC
        exact absurd (Finset.mem_univ C) hC
    rw [hproj, real_inner_comm z _, sub_self, mul_zero]
  rw [projVecM_def]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hsum horth

end VectorProjections

section ConnectedVectorProjections

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Connected-graph formula `\mathbf{z}_{\mathcal{M}} = \langle \mathbf{e}, \mathbf{z} \rangle
\mathbf{e}` for `projVecM`. -/
theorem projVecM_eq_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (z : EuclideanSpace ℝ V) :
    projVecM G z = ⟪G.augConstEigenvector, z⟫_ℝ • G.augConstEigenvector := by
  have hne : Nonempty V := hconn.nonempty
  let C₀ : G.ConnectedComponent := G.connectedComponentMk (Classical.arbitrary V)
  have hunique : ∀ C : G.ConnectedComponent, C = C₀ := by
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hconn v (Classical.arbitrary V))
  rw [projVecM_eq_sum, Finset.sum_eq_single C₀]
  · rw [hconn.augComponentVec_eq C₀]
  · intro C _ hneC
    exact absurd (hunique C) hneC
  · intro hC
    exact absurd (Finset.mem_univ C₀) hC

/-- Connected-graph norm formula `\|\mathbf{z}_{\mathcal{M}}\| = |\langle \mathbf{e}, \mathbf{z}
\rangle|`. -/
theorem norm_projVecM_eq_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (z : EuclideanSpace ℝ V) :
    ‖projVecM G z‖ = |⟪G.augConstEigenvector, z⟫_ℝ| := by
  have hne : Nonempty V := hconn.nonempty
  rw [projVecM_eq_of_connected hconn z, norm_smul, Real.norm_eq_abs, G.norm_augConstEigenvector,
    mul_one]

end ConnectedVectorProjections

section FeatureEigenspace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The tensor-product subspace `\mathbb{R}^D \otimes \mathcal{M}` of `Matrix D V ℝ`,
consisting of feature matrices whose rows lie in `G.augNormAdjEigenspace`. -/
noncomputable def featureEigenspace (D : Type*)
    (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule ℝ (Matrix D V ℝ) where
  carrier := { Y : Matrix D V ℝ | ∀ i : D, WithLp.toLp 2 (Y i) ∈ G.augNormAdjEigenspace }
  zero_mem' i := by
    have h0 : WithLp.toLp 2 ((0 : Matrix D V ℝ) i) = (0 : EuclideanSpace ℝ V) := by ext; rfl
    rw [h0]
    exact G.augNormAdjEigenspace.zero_mem
  add_mem' {X Y} hX hY i := by
    have hadd : WithLp.toLp 2 ((X + Y) i) = WithLp.toLp 2 (X i) + WithLp.toLp 2 (Y i) := by
      ext; rfl
    rw [hadd]
    exact G.augNormAdjEigenspace.add_mem (hX i) (hY i)
  smul_mem' c {X} hX i := by
    have hsmul : WithLp.toLp 2 ((c • X) i) = c • WithLp.toLp 2 (X i) := by ext; rfl
    rw [hsmul]
    exact G.augNormAdjEigenspace.smul_mem c (hX i)

/-- Membership criterion for `featureEigenspace`. -/
@[simp, grind =]
theorem mem_featureEigenspace_iff {D : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Matrix D V ℝ) :
    Y ∈ featureEigenspace D G ↔ ∀ i : D, WithLp.toLp 2 (Y i) ∈ G.augNormAdjEigenspace :=
  Iff.rfl

end FeatureEigenspace

section MatrixProjections

variable {D V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orthogonal projection `\mathbf{H}_{\mathcal{M}}` of `H : Matrix D V ℝ` onto
`featureEigenspace D G` under the Frobenius inner product, defined rowwise by `projVecM G`. -/
noncomputable def projM (H : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦ projVecM G (WithLp.toLp 2 (H i)) v

/-- Definitional expansion of `projM`. -/
theorem projM_def (H : Matrix D V ℝ) :
    projM G H = Matrix.of fun i v ↦ projVecM G (WithLp.toLp 2 (H i)) v := by rfl

/-- Entrywise evaluation of `projM`. -/
@[simp, grind =]
theorem projM_apply (H : Matrix D V ℝ) (i : D) (v : V) :
    projM G H i v = projVecM G (WithLp.toLp 2 (H i)) v := by rfl

/-- Orthogonal complement component `\mathbf{H}_{\mathcal{M}^\perp} = \mathbf{H} -
\mathbf{H}_{\mathcal{M}}`. -/
noncomputable def projMPerp (H : Matrix D V ℝ) : Matrix D V ℝ :=
  H - projM G H

/-- Definitional expansion of `projMPerp`. -/
theorem projMPerp_def (H : Matrix D V ℝ) :
    projMPerp G H = H - projM G H := by rfl

/-- Entrywise evaluation of `projMPerp`. -/
@[simp, grind =]
theorem projMPerp_apply (H : Matrix D V ℝ) (i : D) (v : V) :
    projMPerp G H i v = H i v - projM G H i v := by rfl

/-- Rowwise characterization of `projM`: row `i` of `projM G H` is `projVecM G` applied to
row `i` of `H`. -/
theorem projM_apply_row (H : Matrix D V ℝ) (i : D) :
    WithLp.toLp 2 (projM G H i) = projVecM G (WithLp.toLp 2 (H i)) := by
  ext v; rfl

/-- Rowwise characterization of `projMPerp`. -/
theorem projMPerp_apply_row (H : Matrix D V ℝ) (i : D) :
    WithLp.toLp 2 (projMPerp G H i) = projVecMPerp G (WithLp.toLp 2 (H i)) := by
  ext v
  simp [projVecMPerp_def]

/-- `projM G H` lies in `featureEigenspace D G`. -/
theorem projM_mem (H : Matrix D V ℝ) : projM G H ∈ featureEigenspace D G := by
  intro i
  rw [projM_apply_row]
  exact projVecM_mem G _

/-- Decomposition `\mathbf{H} = \mathbf{H}_{\mathcal{M}} + \mathbf{H}_{\mathcal{M}^\perp}`. -/
theorem projM_add_projMPerp (H : Matrix D V ℝ) :
    projM G H + projMPerp G H = H := by
  rw [projMPerp_def, add_sub_cancel]

/-- Orthogonality of `projMPerp G H` to every element of `featureEigenspace D G`. -/
theorem inner_projMPerp_eq_zero_of_mem [Fintype D] {H Y : Matrix D V ℝ}
    (hY : Y ∈ featureEigenspace D G) :
    ⟪projMPerp G H, Y⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hr := inner_projVecMPerp_eq_zero_of_mem G (hY i) (z := WithLp.toLp 2 (H i))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hr
  have hrow : ∀ x : V, projMPerp G H i x = projVecMPerp G (WithLp.toLp 2 (H i)) x := by
    intro x
    exact congrArg (fun u : EuclideanSpace ℝ V ↦ u x) (projMPerp_apply_row G H i)
  simp_rw [hrow]
  simpa only [star_trivial, dotProduct, mul_comm] using hr

/-- Orthogonality `\langle \mathbf{H}_{\mathcal{M}}, \mathbf{H}_{\mathcal{M}^\perp} \rangle_F = 0`.
-/
theorem inner_projM_projMPerp [Fintype D] (H : Matrix D V ℝ) :
    ⟪projM G H, projMPerp G H⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact inner_projMPerp_eq_zero_of_mem G (projM_mem G H)

/-- Pythagorean identity `\|\mathbf{H}\|_F^2 = \|\mathbf{H}_{\mathcal{M}}\|_F^2 +
\|\mathbf{H}_{\mathcal{M}^\perp}\|_F^2`. -/
theorem norm_sq_eq_projM_add_projMPerp [Fintype D] (H : Matrix D V ℝ) :
    ‖H‖ ^ 2 = ‖projM G H‖ ^ 2 + ‖projMPerp G H‖ ^ 2 := by
  have hsum : H = projM G H + projMPerp G H := (projM_add_projMPerp G H).symm
  conv_lhs => rw [hsum]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_projM_projMPerp G H)

private theorem euclideanSpace_sum_apply {V ι : Type*}
    (s : Finset ι) (f : ι → EuclideanSpace ℝ V) (v : V) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Expansion of `projM G H` as `\sum_C (\mathbf{H} \mathbf{e}_C) \mathbf{e}_C^\top`. -/
theorem projM_eq_sum (H : Matrix D V ℝ) :
    projM G H = ∑ C : G.ConnectedComponent,
      Matrix.vecMulVec (H *ᵥ ⇑(G.augComponentVec C)) ⇑(G.augComponentVec C) := by
  classical
  ext i v
  have hrow := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) (projM_apply_row G H i)
  rw [projVecM_eq_sum] at hrow
  change (WithLp.toLp 2 (projM G H i)) v = _
  rw [hrow, euclideanSpace_sum_apply]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial, dotProduct, mul_comm]

/-- A matrix lies in `featureEigenspace D G` iff it is a finite sum
`\sum_{C \in \pi_0(G)} \mathbf{w}_C \otimes \mathbf{e}_C` (`def:distance-to-eigenspace`). -/
theorem mem_featureEigenspace_iff_exists_sum (Y : Matrix D V ℝ) :
    Y ∈ featureEigenspace D G ↔
      ∃ w : G.ConnectedComponent → (D → ℝ),
        Y = ∑ C : G.ConnectedComponent, Matrix.vecMulVec (w C) ⇑(G.augComponentVec C) := by
  classical
  constructor
  · intro hY
    refine ⟨fun C i ↦ (Y *ᵥ ⇑(G.augComponentVec C)) i, ?_⟩
    have hproj : projM G Y = Y := by
      ext i v
      have hi : projVecM G (WithLp.toLp 2 (Y i)) = WithLp.toLp 2 (Y i) := by
        rw [projVecM_def]
        exact Submodule.starProjection_eq_self_iff.mpr (hY i)
      simpa using congrArg (fun x : EuclideanSpace ℝ V ↦ x v) hi
    conv_lhs => rw [← hproj, projM_eq_sum]
  · rintro ⟨w, rfl⟩ i
    have hsum : WithLp.toLp 2 ((∑ C : G.ConnectedComponent,
        Matrix.vecMulVec (w C) ⇑(G.augComponentVec C)) i) =
        ∑ C : G.ConnectedComponent, w C i • G.augComponentVec C := by
      ext v
      change (∑ C : G.ConnectedComponent, Matrix.vecMulVec (w C) ⇑(G.augComponentVec C)) i v =
        (∑ C : G.ConnectedComponent, w C i • G.augComponentVec C) v
      rw [euclideanSpace_sum_apply]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun C _ ↦
      Submodule.smul_mem _ _ (G.augComponentVec_mem_augNormAdjEigenspace C)

end MatrixProjections

section FrobeniusTrace

variable {D V : Type*} [Fintype D] [Fintype V]

/-- Frobenius inner product equals `\mathrm{Trace}(\mathbf{A} \mathbf{B}^\top)`. -/
theorem frobenius_inner_eq_trace_mul_transpose (A B : Matrix D V ℝ) :
    ⟪A, B⟫_ℝ = (A * Bᵀ).trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

end FrobeniusTrace

/-! ### 2. Smoothness Measures: Distance to `\mathcal{M}`, Dirichlet Energy, and Normalized
Smoothness -/

section SmoothnessMeasures

variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Distance `\|\mathbf{H}\|_{\mathcal{M}^\perp} := \inf_{\mathbf{Y} \in \mathbb{R}^D \otimes
\mathcal{M}} \|\mathbf{H} - \mathbf{Y}\|_F` of node features `H` to `featureEigenspace D G`. -/
noncomputable def orthDist (H : Matrix D V ℝ) : ℝ :=
  Metric.infDist H (featureEigenspace D G : Set (Matrix D V ℝ))

/-- Definitional expansion of `orthDist`. -/
theorem orthDist_def (H : Matrix D V ℝ) :
    orthDist G H = Metric.infDist H (featureEigenspace D G : Set (Matrix D V ℝ)) := by rfl

/-- Distance-projection equality (`eq:distance-in-F-norm`):
`\|\mathbf{H}\|_{\mathcal{M}^\perp} = \|\mathbf{H}_{\mathcal{M}^\perp}\|_F`. -/
theorem orthDist_eq_norm_projMPerp (H : Matrix D V ℝ) :
    orthDist G H = ‖projMPerp G H‖ := by
  rw [orthDist_def]
  refine le_antisymm ?_ ?_
  · simpa [dist_eq_norm, projMPerp_def] using
      Metric.infDist_le_dist_of_mem (x := H) (projM_mem G H)
  · refine (Metric.le_infDist ⟨0, (featureEigenspace D G).zero_mem⟩).mpr fun Y hY ↦ ?_
    have hmem : projM G H - Y ∈ featureEigenspace D G :=
      (featureEigenspace D G).sub_mem (projM_mem G H) hY
    have horth : ⟪projMPerp G H, projM G H - Y⟫_ℝ = 0 :=
      inner_projMPerp_eq_zero_of_mem G hmem
    have hsum : H - Y = projMPerp G H + (projM G H - Y) := by rw [projMPerp_def]; abel
    have hsq : ‖H - Y‖ ^ 2 = ‖projMPerp G H‖ ^ 2 + ‖projM G H - Y‖ ^ 2 := by
      conv_lhs => rw [hsum]
      simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    have hle : ‖projMPerp G H‖ ^ 2 ≤ ‖H - Y‖ ^ 2 := by
      linarith [sq_nonneg ‖projM G H - Y‖]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (projMPerp G H), norm_nonneg (H - Y)]

/-- Squared Dirichlet energy `\|\mathbf{H}\|_E^2 := \mathrm{Trace}(\mathbf{H} \tilde{\Delta}
\mathbf{H}^\top)` of node features `H`. -/
noncomputable def dirichletEnergySq (H : Matrix D V ℝ) : ℝ :=
  (H * G.augNormLapMatrix * Hᵀ).trace

/-- Definitional expansion of `dirichletEnergySq`. -/
theorem dirichletEnergySq_def (H : Matrix D V ℝ) :
    dirichletEnergySq G H = (H * G.augNormLapMatrix * Hᵀ).trace := by rfl

/-- Dirichlet energy `\|\mathbf{H}\|_E := \sqrt{\mathrm{Trace}(\mathbf{H} \tilde{\Delta}
\mathbf{H}^\top)}` of node features `H`. -/
noncomputable def dirichletEnergy (H : Matrix D V ℝ) : ℝ :=
  Real.sqrt (dirichletEnergySq G H)

/-- Definitional expansion of `dirichletEnergy`. -/
theorem dirichletEnergy_def (H : Matrix D V ℝ) :
    dirichletEnergy G H = Real.sqrt (dirichletEnergySq G H) := by rfl

/-- Normalized Dirichlet energy `\mathrm{Trace}(\mathbf{H} \tilde{\Delta} \mathbf{H}^\top) /
\|\mathbf{H}\|_F^2`. Callers should guard `H ≠ 0` when invoking ratio bounds. -/
noncomputable def normalizedDirichletEnergy (H : Matrix D V ℝ) : ℝ :=
  dirichletEnergySq G H / ‖H‖ ^ 2

/-- Definitional expansion of `normalizedDirichletEnergy`. -/
theorem normalizedDirichletEnergy_def (H : Matrix D V ℝ) :
    normalizedDirichletEnergy G H = dirichletEnergySq G H / ‖H‖ ^ 2 := by rfl

/-- Squared Dirichlet energy equals the Frobenius inner product
`\langle \mathbf{H} \tilde{\Delta}, \mathbf{H} \rangle_F`. -/
theorem dirichletEnergySq_eq_inner (H : Matrix D V ℝ) :
    dirichletEnergySq G H = ⟪H * G.augNormLapMatrix, H⟫_ℝ := by
  rw [dirichletEnergySq_def, frobenius_inner_eq_trace_mul_transpose]

/-- Row-wise quadratic form identity for `dirichletEnergySq G H`. -/
theorem dirichletEnergySq_eq_sum_rows (H : Matrix D V ℝ) :
    dirichletEnergySq G H = ∑ i : D, dotProduct (H i) (G.augNormLapMatrix *ᵥ H i) := by
  rw [dirichletEnergySq_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dotProduct, Matrix.mulVec]
  have hsym : ∀ a b : V, G.augNormLapMatrix a b = G.augNormLapMatrix b a := by
    intro a b
    have := congrFun (congrFun G.isSymm_augNormLapMatrix.eq b) a
    simpa [Matrix.transpose_apply] using this
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ j : V, (∑ k : V, H i k * G.augNormLapMatrix k j) * H i j
      = ∑ j : V, ∑ k : V, H i j * (G.augNormLapMatrix j k * H i k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hsym k j]; ring
    _ = ∑ k : V, H i k * ∑ j : V, G.augNormLapMatrix k j * H i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hsym k j]; ring

/-- Nonnegativity of `dirichletEnergySq G H`. -/
theorem dirichletEnergySq_nonneg (H : Matrix D V ℝ) : 0 ≤ dirichletEnergySq G H := by
  rw [dirichletEnergySq_eq_sum_rows]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h := G.posSemidef_augNormLapMatrix.dotProduct_mulVec_nonneg (H i)
  simpa [star_trivial] using h

/-- Squaring `dirichletEnergy G H` recovers `dirichletEnergySq G H`. -/
theorem dirichletEnergy_sq (H : Matrix D V ℝ) :
    dirichletEnergy G H ^ 2 = dirichletEnergySq G H := by
  rw [dirichletEnergy_def, Real.sq_sqrt (dirichletEnergySq_nonneg G H)]

end SmoothnessMeasures

section NormalizedSmoothness

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Dimension-wise normalized smoothness `s(\mathbf{z}) := \|\mathbf{z}_{\mathcal{M}}\| /
\|\mathbf{z}\|$ with convention `s(\mathbf{0}) = 1`. -/
noncomputable def normalizedSmoothness (z : EuclideanSpace ℝ V) : ℝ :=
  let _ := Classical.decEq (EuclideanSpace ℝ V)
  if z = 0 then 1 else ‖projVecM G z‖ / ‖z‖

/-- Definitional expansion of `normalizedSmoothness`. -/
theorem normalizedSmoothness_def (z : EuclideanSpace ℝ V) :
    normalizedSmoothness G z =
      let _ := Classical.decEq (EuclideanSpace ℝ V)
      if z = 0 then 1 else ‖projVecM G z‖ / ‖z‖ := by rfl

/-- Convention `s(\mathbf{0}) = 1`. -/
@[simp]
theorem normalizedSmoothness_zero : normalizedSmoothness G (0 : EuclideanSpace ℝ V) = 1 := by
  classical simp [normalizedSmoothness_def]

/-- Formula for `normalizedSmoothness` on nonzero node feature vectors. -/
theorem normalizedSmoothness_of_ne_zero {z : EuclideanSpace ℝ V} (hz : z ≠ 0) :
    normalizedSmoothness G z = ‖projVecM G z‖ / ‖z‖ := by
  classical simp [normalizedSmoothness_def, hz]

/-- Every normalized smoothness value satisfies `0 ≤ normalizedSmoothness G z`. -/
theorem normalizedSmoothness_nonneg (z : EuclideanSpace ℝ V) :
    0 ≤ normalizedSmoothness G z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [normalizedSmoothness_of_ne_zero G hz]
    positivity

/-- Upper bound `normalizedSmoothness G z ≤ 1`. -/
theorem normalizedSmoothness_le_one (z : EuclideanSpace ℝ V) :
    normalizedSmoothness G z ≤ 1 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [normalizedSmoothness_of_ne_zero G hz]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [div_le_one hz_pos]
    have hsq : ‖projVecM G z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [norm_sq_eq_projVecM_add_projVecMPerp G z]
      nlinarith [sq_nonneg ‖projVecMPerp G z‖]
    nlinarith [norm_nonneg (projVecM G z), norm_nonneg z]

end NormalizedSmoothness

/-! ### 3. Matrix Part Decompositions, Coordinatewise Activations, and SCT Layers -/

section ElementwiseParts

variable {D V : Type*}

/-- Entrywise positive part `\mathbf{Z}^+ = \max(\mathbf{Z}, 0)` of a matrix. -/
def posPart (Z : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i j ↦ max (Z i j) 0

/-- Definitional expansion of `posPart`. -/
theorem posPart_def (Z : Matrix D V ℝ) :
    posPart Z = Matrix.of fun i j ↦ max (Z i j) 0 := by rfl

@[simp, grind =]
theorem posPart_apply (Z : Matrix D V ℝ) (i : D) (j : V) :
    posPart Z i j = max (Z i j) 0 := by rfl

/-- Entrywise negative part `\mathbf{Z}^- = \max(-\mathbf{Z}, 0)` of a matrix. -/
def negPart (Z : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i j ↦ max (-Z i j) 0

/-- Definitional expansion of `negPart`. -/
theorem negPart_def (Z : Matrix D V ℝ) :
    negPart Z = Matrix.of fun i j ↦ max (-Z i j) 0 := by rfl

@[simp, grind =]
theorem negPart_apply (Z : Matrix D V ℝ) (i : D) (j : V) :
    negPart Z i j = max (-Z i j) 0 := by rfl

/-- Entrywise ReLU activation `\sigma(\mathbf{Z})` on matrices. -/
def reluMat (Z : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i j ↦ Real.relu (Z i j)

/-- Definitional expansion of `reluMat`. -/
theorem reluMat_def (Z : Matrix D V ℝ) :
    reluMat Z = Matrix.of fun i j ↦ Real.relu (Z i j) := by rfl

@[simp, grind =]
theorem reluMat_apply (Z : Matrix D V ℝ) (i : D) (j : V) :
    reluMat Z i j = Real.relu (Z i j) := by rfl

/-- `reluMat Z` coincides entrywise with `posPart Z`. -/
theorem reluMat_eq_posPart (Z : Matrix D V ℝ) : reluMat Z = posPart Z := by
  ext i j
  simp [Real.relu_def, max_comm]

/-- Entrywise Leaky ReLU activation `\sigma_a(\mathbf{Z})` on matrices. -/
def leakyReluMat (a : ℝ) (Z : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i j ↦ Real.leakyRelu a (Z i j)

/-- Definitional expansion of `leakyReluMat`. -/
theorem leakyReluMat_def (a : ℝ) (Z : Matrix D V ℝ) :
    leakyReluMat a Z = Matrix.of fun i j ↦ Real.leakyRelu a (Z i j) := by rfl

@[simp, grind =]
theorem leakyReluMat_apply (a : ℝ) (Z : Matrix D V ℝ) (i : D) (j : V) :
    leakyReluMat a Z i j = Real.leakyRelu a (Z i j) := by rfl

/-- Coordinatewise scalar activation on `EuclideanSpace ℝ V`. -/
def actVec (f : ℝ → ℝ) (z : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v ↦ f (z v)

/-- Definitional expansion of `actVec`. -/
theorem actVec_def (f : ℝ → ℝ) (z : EuclideanSpace ℝ V) :
    actVec f z = WithLp.toLp 2 fun v ↦ f (z v) := by rfl

@[simp, grind =]
theorem actVec_apply (f : ℝ → ℝ) (z : EuclideanSpace ℝ V) (v : V) :
    actVec f z v = f (z v) := by rfl

end ElementwiseParts

section ShiftedAndBasis

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Shifted vector `\mathbf{z}(\alpha) = \mathbf{z} - \alpha \mathbf{e}` along the Perron-like
eigenvector `G.augConstEigenvector`. -/
noncomputable def shiftedVec (z : EuclideanSpace ℝ V) (α : ℝ) : EuclideanSpace ℝ V :=
  z - α • G.augConstEigenvector

/-- Definitional expansion of `shiftedVec`. -/
theorem shiftedVec_def (z : EuclideanSpace ℝ V) (α : ℝ) :
    shiftedVec G z α = z - α • G.augConstEigenvector := by rfl

@[simp, grind =]
theorem shiftedVec_apply (z : EuclideanSpace ℝ V) (α : ℝ) (v : V) :
    shiftedVec G z α v = z v - α * G.augConstEigenvector v := by rfl

/-- Orthonormal eigenspace basis matrix `\mathbf{Q} = [\mathbf{e}_1, \dots, \mathbf{e}_m] \in
\mathbb{R}^{V \times \pi_0(G)}`. -/
noncomputable def componentBasisMatrix : Matrix V G.ConnectedComponent ℝ :=
  Matrix.of fun v C ↦ G.augComponentVec C v

/-- Definitional expansion of `componentBasisMatrix`. -/
theorem componentBasisMatrix_def :
    componentBasisMatrix G = Matrix.of fun v C ↦ G.augComponentVec C v := by rfl

@[simp, grind =]
theorem componentBasisMatrix_apply (v : V) (C : G.ConnectedComponent) :
    componentBasisMatrix G v C = G.augComponentVec C v := by rfl

end ShiftedAndBasis

section SCTAndLayers

variable {D V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Learnable smoothness control term `\mathbf{B}_{\bm{\alpha}} = \sum_{C \in \pi_0(G)}
\bm{\alpha}_C \mathbf{e}_C^\top`. -/
noncomputable def sctTerm (α : G.ConnectedComponent → D → ℝ) : Matrix D V ℝ :=
  ∑ C : G.ConnectedComponent, Matrix.vecMulVec (α C) ⇑(G.augComponentVec C)

/-- Definitional expansion of `sctTerm`. -/
theorem sctTerm_def (α : G.ConnectedComponent → D → ℝ) :
    sctTerm G α =
      ∑ C : G.ConnectedComponent, Matrix.vecMulVec (α C) ⇑(G.augComponentVec C) := by rfl

@[simp, grind =]
theorem sctTerm_apply (α : G.ConnectedComponent → D → ℝ) (i : D) (v : V) :
    sctTerm G α i v = ∑ C : G.ConnectedComponent, α C i * G.augComponentVec C v := by
  simp [sctTerm_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

end SCTAndLayers

section Layers

variable {D V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Standard graph convolutional layer (GCL): `\sigma(\mathbf{W} \mathbf{H} \tilde{\mathbf{G}})`.
-/
noncomputable def gcnLayer [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    Matrix D V ℝ :=
  Matrix.of fun i v ↦ σ ((W * H * G.augNormAdjMatrix) i v)

/-- Definitional expansion of `gcnLayer`. -/
theorem gcnLayer_def [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    gcnLayer G σ W H = Matrix.of fun i v ↦ σ ((W * H * G.augNormAdjMatrix) i v) := by rfl

@[simp, grind =]
theorem gcnLayer_apply [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (i : D) (v : V) :
    gcnLayer G σ W H i v = σ ((W * H * G.augNormAdjMatrix) i v) := by rfl

/-- GCN layer augmented with the smoothness control term (GCN-SCT):
`\sigma(\mathbf{W} \mathbf{H} \tilde{\mathbf{G}} + \mathbf{B}_{\bm{\alpha}})`. -/
noncomputable def gcnSctLayer [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦ σ ((W * H * G.augNormAdjMatrix + sctTerm G α) i v)

/-- Definitional expansion of `gcnSctLayer`. -/
theorem gcnSctLayer_def [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) :
    gcnSctLayer G σ W H α =
      Matrix.of fun i v ↦ σ ((W * H * G.augNormAdjMatrix + sctTerm G α) i v) := by rfl

@[simp, grind =]
theorem gcnSctLayer_apply [Fintype D] (σ : ℝ → ℝ) (W : Matrix D D ℝ) (H : Matrix D V ℝ)
    (α : G.ConnectedComponent → D → ℝ) (i : D) (v : V) :
    gcnSctLayer G σ W H α i v = σ ((W * H * G.augNormAdjMatrix + sctTerm G α) i v) := by rfl

/-- Standard GCNII layer `\sigma(((1 - \alpha_l)\mathbf{H}\tilde{\mathbf{G}} + \alpha_l
\mathbf{H}^0)((1 - \beta_l)\mathbf{I} + \beta_l\mathbf{W}))`. -/
noncomputable def gcniiLayer (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ)
    (H0 H : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦
    σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
      ((1 - β) • (1 : Matrix V V ℝ) + β • W)) i v)

/-- Definitional expansion of `gcniiLayer`. -/
theorem gcniiLayer_def (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ) :
    gcniiLayer G σ α β W H0 H = Matrix.of fun i v ↦
      σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
        ((1 - β) • (1 : Matrix V V ℝ) + β • W)) i v) := by rfl

@[simp, grind =]
theorem gcniiLayer_apply (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ) (H0 H : Matrix D V ℝ)
    (i : D) (v : V) :
    gcniiLayer G σ α β W H0 H i v =
      σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
        ((1 - β) • (1 : Matrix V V ℝ) + β • W)) i v) := by rfl

/-- GCNII-SCT layer adding `\mathbf{B}_{\bm{\gamma}}` prior to activation `\sigma`. -/
noncomputable def gcniiSctLayer (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦
    σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
      ((1 - β) • (1 : Matrix V V ℝ) + β • W) + sctTerm G γ) i v)

/-- Definitional expansion of `gcniiSctLayer`. -/
theorem gcniiSctLayer_def (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    gcniiSctLayer G σ α β W H0 H γ = Matrix.of fun i v ↦
      σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
        ((1 - β) • (1 : Matrix V V ℝ) + β • W) + sctTerm G γ) i v) := by rfl

@[simp, grind =]
theorem gcniiSctLayer_apply (σ : ℝ → ℝ) (α β : ℝ) (W : Matrix V V ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) (i : D) (v : V) :
    gcniiSctLayer G σ α β W H0 H γ i v =
      σ ((((1 - α) • (H * G.augNormAdjMatrix) + α • H0) *
        ((1 - β) • (1 : Matrix V V ℝ) + β • W) + sctTerm G γ) i v) := by rfl

/-- Standard EGNN layer `\sigma(\mathbf{W}(c_1 \mathbf{H}^0 + c_2 \mathbf{H} +
(1 - c_{\min})\mathbf{H}\tilde{\mathbf{G}}))`. -/
noncomputable def egnnLayer [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦
    σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix))) i v)

/-- Definitional expansion of `egnnLayer`. -/
theorem egnnLayer_def [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) :
    egnnLayer G σ c₁ c₂ cmin W H0 H = Matrix.of fun i v ↦
      σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix))) i v) := by rfl

@[simp, grind =]
theorem egnnLayer_apply [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (i : D) (v : V) :
    egnnLayer G σ c₁ c₂ cmin W H0 H i v =
      σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix))) i v) := by rfl

/-- EGNN-SCT layer adding `\mathbf{B}_{\bm{\gamma}}` prior to activation `\sigma`. -/
noncomputable def egnnSctLayer [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) : Matrix D V ℝ :=
  Matrix.of fun i v ↦
    σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) + sctTerm G γ) i v)

/-- Definitional expansion of `egnnSctLayer`. -/
theorem egnnSctLayer_def [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) :
    egnnSctLayer G σ c₁ c₂ cmin W H0 H γ = Matrix.of fun i v ↦
      σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) +
        sctTerm G γ) i v) := by rfl

@[simp, grind =]
theorem egnnSctLayer_apply [Fintype D] (σ : ℝ → ℝ) (c₁ c₂ cmin : ℝ) (W : Matrix D D ℝ)
    (H0 H : Matrix D V ℝ) (γ : G.ConnectedComponent → D → ℝ) (i : D) (v : V) :
    egnnSctLayer G σ c₁ c₂ cmin W H0 H γ i v =
      σ ((W * (c₁ • H0 + c₂ • H + (1 - cmin) • (H * G.augNormAdjMatrix)) +
        sctTerm G γ) i v) := by rfl

end Layers

section PoolDesigns

variable {D V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- First SCT pooling design `\mathbf{A}^l = \mathbf{W} \odot (\mathbf{H}^l \mathbf{Q})`. -/
noncomputable def sctWeightPool1 (W : Matrix D G.ConnectedComponent ℝ)
    (H : Matrix D V ℝ) : Matrix D G.ConnectedComponent ℝ :=
  Matrix.of fun i C ↦ W i C * (H * componentBasisMatrix G) i C

/-- Definitional expansion of `sctWeightPool1`. -/
theorem sctWeightPool1_def (W : Matrix D G.ConnectedComponent ℝ) (H : Matrix D V ℝ) :
    sctWeightPool1 G W H = Matrix.of fun i C ↦ W i C * (H * componentBasisMatrix G) i C := by rfl

/-- Second residual SCT pooling design
`\mathbf{A}^l = \phi(\mathbf{H}^l\mathbf{Q}) \odot (\beta_l \mathbf{W}_0 \mathbf{H}^0\mathbf{Q}
+ (1-\beta_l)\mathbf{W}_1 \mathbf{H}^l\mathbf{Q})` parametrized by softmax/channel map `φ`. -/
noncomputable def sctWeightPool2 [Fintype D]
    (φ : Matrix D G.ConnectedComponent ℝ → Matrix D G.ConnectedComponent ℝ)
    (β : ℝ) (W₀ W₁ : Matrix D D ℝ) (H0 H : Matrix D V ℝ) :
    Matrix D G.ConnectedComponent ℝ :=
  let Q := componentBasisMatrix G
  let HQ := H * Q
  let H0Q := H0 * Q
  Matrix.of fun i C ↦
    φ HQ i C * (β • (W₀ * H0Q) + (1 - β) • (W₁ * HQ)) i C

/-- Definitional expansion of `sctWeightPool2`. -/
theorem sctWeightPool2_def [Fintype D]
    (φ : Matrix D G.ConnectedComponent ℝ → Matrix D G.ConnectedComponent ℝ)
    (β : ℝ) (W₀ W₁ : Matrix D D ℝ) (H0 H : Matrix D V ℝ) :
    sctWeightPool2 G φ β W₀ W₁ H0 H =
      Matrix.of fun i C ↦
        φ (H * componentBasisMatrix G) i C *
          (β • (W₀ * (H0 * componentBasisMatrix G)) +
            (1 - β) • (W₁ * (H * componentBasisMatrix G))) i C := by rfl

end PoolDesigns

end Papers.arxiv_2410_14604
