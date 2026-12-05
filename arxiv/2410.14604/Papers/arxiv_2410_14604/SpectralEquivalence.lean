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

public import Papers.arxiv_2410_14604.Defs
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Equivalence of Eigenspace Distance and Dirichlet Energy

Formalizes the spectral smoothness results of `arXiv:2410.14604v1` under standard Lean axioms:
`prop_eigenvector` (`prop:eigenvector`), spectral expansions of `projM`, `projMPerp`, `orthDist`,
and `dirichletEnergy`, seminorm equivalence (`prop:equivalent-norms`), and Section 2.2 GCL
contraction bounds (`orthDist_linear_gcn_le`, `dirichletEnergy_linear_gcn_le`,
`dirichletEnergy_reluMat_le`, `dirichletEnergy_leakyReluMat_le`,
`dirichletEnergy_gcnLayer_relu_le`, `dirichletEnergy_gcnLayer_leakyRelu_le`).
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Proposition `prop:eigenvector` -/

/-- Proposition `prop:eigenvector`: eigenvalues of `G.augNormAdjMatrix` lie in `(-1, 1]`, and
`G.augComponentVec` forms a nonnegative orthonormal basis of `G.augNormAdjEigenspace`. -/
theorem prop_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ i, -1 < G.augNormAdjEigenvalue i ∧ G.augNormAdjEigenvalue i ≤ 1) ∧
    (∀ C v, 0 ≤ G.augComponentVec C v) ∧
    Orthonormal ℝ G.augComponentVec ∧
    Submodule.span ℝ (Set.range G.augComponentVec) = G.augNormAdjEigenspace ∧
    Module.finrank ℝ G.augNormAdjEigenspace = Fintype.card G.ConnectedComponent :=
  ⟨fun i ↦ ⟨G.neg_one_lt_augNormAdjEigenvalue i, G.augNormAdjEigenvalue_le_one i⟩,
    G.augComponentVec_nonneg, G.orthonormal_augComponentVec,
    G.span_range_augComponentVec_eq_augNormAdjEigenspace,
    G.finrank_augNormAdjEigenspace_eq_card_connectedComponent⟩

/-! ### 2. Orthonormal Eigenbasis Expansion of `G.augNormAdjMatrix` -/

private theorem inner_vecMulVec {D V : Type*} [Fintype D] [Fintype V]
    (u₁ u₂ : D → ℝ) (v₁ v₂ : EuclideanSpace ℝ V) :
    ⟪Matrix.vecMulVec u₁ ⇑v₁, Matrix.vecMulVec u₂ ⇑v₂⟫_ℝ =
      ⟪WithLp.toLp 2 u₁, WithLp.toLp 2 u₂⟫_ℝ * ⟪v₁, v₂⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.vecMulVec_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private theorem frobenius_inner_smul_right {D V : Type*} [Fintype D] [Fintype V]
    (r : ℝ) (A B : Matrix D V ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_comm]

section SpectralExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `i`-th unit eigenvector `\mathbf{e}_i` of `G.augNormAdjMatrix`, ordered consistently
with `G.augNormAdjEigenvalue i`. -/
noncomputable def spectralEigenvec (i : Fin (Fintype.card V)) : EuclideanSpace ℝ V :=
  G.isHermitian_augNormAdjMatrix.eigenvectorBasis
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i)

/-- Definitional expansion of `spectralEigenvec`. -/
theorem spectralEigenvec_def (i : Fin (Fintype.card V)) :
    spectralEigenvec G i =
      G.isHermitian_augNormAdjMatrix.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i) := by rfl

/-- The family `spectralEigenvec G` is orthonormal in `EuclideanSpace ℝ V`. -/
theorem orthonormal_spectralEigenvec : Orthonormal ℝ (spectralEigenvec G) :=
  G.isHermitian_augNormAdjMatrix.eigenvectorBasis.orthonormal.comp _
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).injective

/-- Eigenvector equation `\tilde{G} \mathbf{e}_i = \lambda_i \mathbf{e}_i`. -/
theorem augNormAdjMatrix_mulVec_spectralEigenvec (i : Fin (Fintype.card V)) :
    G.augNormAdjMatrix *ᵥ ⇑(spectralEigenvec G i) =
      G.augNormAdjEigenvalue i • ⇑(spectralEigenvec G i) := by
  rw [spectralEigenvec_def, G.augNormAdjEigenvalue_def,
    ← G.isHermitian_augNormAdjMatrix.eigenvalues_apply_equivOfCardEq i]
  exact G.isHermitian_augNormAdjMatrix.mulVec_eigenvectorBasis _

/-- `spectralEigenvec G i` belongs to `G.augNormAdjEigenspace` iff `\lambda_i = 1`. -/
theorem spectralEigenvec_mem_augNormAdjEigenspace_iff (i : Fin (Fintype.card V)) :
    spectralEigenvec G i ∈ G.augNormAdjEigenspace ↔ G.augNormAdjEigenvalue i = 1 := by
  rw [G.mem_augNormAdjEigenspace_iff, augNormAdjMatrix_mulVec_spectralEigenvec]
  refine ⟨fun h ↦ ?_, fun hi ↦ by rw [hi, one_smul]⟩
  have hvec : G.augNormAdjEigenvalue i • spectralEigenvec G i = (1 : ℝ) • spectralEigenvec G i :=
    by rw [one_smul]; exact WithLp.ofLp_injective 2 h
  have hne : spectralEigenvec G i ≠ 0 := fun h0 ↦ by
    have hnorm := (orthonormal_spectralEigenvec G).1 i
    rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  exact smul_left_injective ℝ hne hvec

private theorem vec_eq_sum_spectralEigenvec (z : EuclideanSpace ℝ V) :
    z = ∑ i : Fin (Fintype.card V), ⟪spectralEigenvec G i, z⟫_ℝ • spectralEigenvec G i := by
  let b := G.isHermitian_augNormAdjMatrix.eigenvectorBasis
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [show ∑ i : Fin (Fintype.card V), ⟪spectralEigenvec G i, z⟫_ℝ • spectralEigenvec G i =
      ∑ j : V, ⟪b j, z⟫_ℝ • b j from Fintype.sum_equiv e _ _ fun _ ↦ rfl]
  simp_rw [← b.repr_apply_apply]
  exact (b.sum_repr z).symm

private theorem matrix_eq_sum_spectralEigenvec_of {D : Type*} (A H : Matrix D V ℝ)
    (s : Finset (Fin (Fintype.card V)))
    (hrow : ∀ r, WithLp.toLp 2 (A r) =
      ∑ i ∈ s, ⟪spectralEigenvec G i, WithLp.toLp 2 (H r)⟫_ℝ • spectralEigenvec G i) :
    A = ∑ i ∈ s, Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) := by
  ext r v
  have hv := congrArg (fun x : EuclideanSpace ℝ V ↦ x v) (hrow r)
  change (WithLp.toLp 2 (A r)) v = _
  rw [hv]
  simp [WithLp.ofLp_sum, Matrix.sum_apply, Matrix.vecMulVec_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.mulVec, dotProduct]

/-- Spectral resolution `\mathbf{H} = \sum_{i=1}^n (\mathbf{H} \mathbf{e}_i) \mathbf{e}_i^\top`. -/
theorem eq_sum_spectralEigenvec {D : Type*} (H : Matrix D V ℝ) :
    H = ∑ i : Fin (Fintype.card V),
      Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) :=
  matrix_eq_sum_spectralEigenvec_of G H H Finset.univ fun r ↦
    vec_eq_sum_spectralEigenvec G (WithLp.toLp 2 (H r))

private theorem projVecM_eq_sum_spectralEigenvec (z : EuclideanSpace ℝ V) :
    projVecM G z = ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i = 1),
      ⟪spectralEigenvec G i, z⟫_ℝ • spectralEigenvec G i := by
  let p := ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i = 1),
    ⟪spectralEigenvec G i, z⟫_ℝ • spectralEigenvec G i
  have hmem : p ∈ G.augNormAdjEigenspace := Submodule.sum_mem _ fun i hi ↦
    Submodule.smul_mem _ _ ((spectralEigenvec_mem_augNormAdjEigenspace_iff G i).mpr
      (Finset.mem_filter.mp hi).2)
  have horth : ∀ y ∈ G.augNormAdjEigenspace, ⟪z - p, y⟫_ℝ = 0 := by
    intro y hy
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i = 1)
      (fun i ↦ ⟪spectralEigenvec G i, z⟫_ℝ • spectralEigenvec G i)
    rw [← vec_eq_sum_spectralEigenvec G z] at hsplit
    rw [sub_eq_of_eq_add' hsplit.symm, sum_inner]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have hsy : ⇑(spectralEigenvec G i) ⬝ᵥ (G.augNormAdjMatrix *ᵥ ⇑y) =
        (G.augNormAdjMatrix *ᵥ ⇑(spectralEigenvec G i)) ⬝ᵥ ⇑y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, G.isSymm_augNormAdjMatrix.eq]
    rw [(G.mem_augNormAdjEigenspace_iff y).mp hy, augNormAdjMatrix_mulVec_spectralEigenvec,
      smul_dotProduct, smul_eq_mul, dotProduct_comm] at hsy
    have hzero : (1 - G.augNormAdjEigenvalue i) * ⟪spectralEigenvec G i, y⟫_ℝ = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm (Finset.mem_filter.mp hi).2
    · rw [h2, mul_zero]
  rw [projVecM_def]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem horth

/-- Spectral expansion of `projM G H` over the eigenvalue-`1` eigenvectors. -/
theorem projM_eq_sum_spectralEigenvec {D : Type*} (H : Matrix D V ℝ) :
    projM G H = ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i = 1),
      Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) :=
  matrix_eq_sum_spectralEigenvec_of G (projM G H) H _ fun r ↦ by
    rw [projM_apply_row, projVecM_eq_sum_spectralEigenvec]

/-- Spectral expansion of `projMPerp G H` over the eigenvalues strictly less than `1`. -/
theorem projMPerp_eq_sum_spectralEigenvec {D : Type*} (H : Matrix D V ℝ) :
    projMPerp G H = ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
      Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) := by
  rw [projMPerp_def, projM_eq_sum_spectralEigenvec]
  conv_lhs => lhs; rw [eq_sum_spectralEigenvec G H]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i = 1)
    (fun i ↦ Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i))
  rw [← hsplit, add_sub_cancel_left]
  exact Finset.sum_congr (Finset.filter_congr fun i _ ↦
    ⟨fun hne ↦ (G.augNormAdjEigenvalue_le_one i).lt_of_ne hne, ne_of_lt⟩) fun _ _ ↦ rfl

private theorem inner_sum_smul_vecMulVec_spectralEigenvec {D : Type*} [Fintype D]
    {s₁ s₂ : Finset (Fin (Fintype.card V))} (hs : s₁ ⊆ s₂)
    (c₁ c₂ : Fin (Fintype.card V) → ℝ) (w₁ w₂ : Fin (Fintype.card V) → D → ℝ) :
    ⟪∑ i ∈ s₁, c₁ i • Matrix.vecMulVec (w₁ i) ⇑(spectralEigenvec G i),
        ∑ j ∈ s₂, c₂ j • Matrix.vecMulVec (w₂ j) ⇑(spectralEigenvec G j)⟫_ℝ =
      ∑ i ∈ s₁, c₁ i * c₂ i * ⟪WithLp.toLp 2 (w₁ i), WithLp.toLp 2 (w₂ i)⟫_ℝ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  simp_rw [Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
    frobenius_inner_smul_right, inner_vecMulVec]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, (orthonormal_spectralEigenvec G).1 i, one_pow, mul_one]; ring
  · intro j _ hj; rw [(orthonormal_spectralEigenvec G).2 hj.symm, mul_zero, mul_zero, mul_zero]
  · intro hni; exact absurd (hs hi) hni

private theorem norm_sq_sum_smul_vecMulVec_spectralEigenvec {D : Type*} [Fintype D]
    (s : Finset (Fin (Fintype.card V))) (c : Fin (Fintype.card V) → ℝ)
    (w : Fin (Fintype.card V) → D → ℝ) :
    ‖∑ i ∈ s, c i • Matrix.vecMulVec (w i) ⇑(spectralEigenvec G i)‖ ^ 2 =
      ∑ i ∈ s, c i ^ 2 * ‖WithLp.toLp 2 (w i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_smul_vecMulVec_spectralEigenvec G Finset.Subset.rfl]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]; ring

/-- Spectral formula for the squared orthogonal distance `\|\mathbf{H}\|_{\mathcal{M}^\perp}^2`. -/
theorem orthDist_sq_eq_sum_spectralEigenvec {D : Type*} [Fintype D] (H : Matrix D V ℝ) :
    orthDist G H ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
        ‖WithLp.toLp 2 (H *ᵥ ⇑(spectralEigenvec G i))‖ ^ 2 := by
  rw [orthDist_eq_norm_projMPerp, projMPerp_eq_sum_spectralEigenvec]
  simpa using norm_sq_sum_smul_vecMulVec_spectralEigenvec G
    (Finset.univ.filter fun i ↦ G.augNormAdjEigenvalue i < 1) (fun _ ↦ 1)
    (fun i ↦ H *ᵥ ⇑(spectralEigenvec G i))

/-- Spectral expansion of `\mathbf{H} \tilde{\Delta}`. -/
theorem mul_augNormLapMatrix_eq_sum_spectralEigenvec {D : Type*} (H : Matrix D V ℝ) :
    H * G.augNormLapMatrix =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
        (1 - G.augNormAdjEigenvalue i) •
          Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) := by
  conv_lhs => lhs; rw [eq_sum_spectralEigenvec G H]
  rw [Matrix.sum_mul _ _ G.augNormLapMatrix]
  have hterm : ∀ i : Fin (Fintype.card V),
      Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) *
          G.augNormLapMatrix = (1 - G.augNormAdjEigenvalue i) •
          Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) := fun i ↦ by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, G.isSymm_augNormLapMatrix.eq,
      G.augNormLapMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      augNormAdjMatrix_mulVec_spectralEigenvec]
    ext r v; simp [Matrix.vecMulVec_apply]; ring
  simp_rw [hterm]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i < 1)
    (fun i ↦ (1 - G.augNormAdjEigenvalue i) •
      Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i))
  have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ G.augNormAdjEigenvalue i < 1),
      (1 - G.augNormAdjEigenvalue i) •
        Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [le_antisymm (G.augNormAdjEigenvalue_le_one i) (not_lt.mp (Finset.mem_filter.mp hi).2)]
  rw [← hsplit, hzero, add_zero]

/-- Spectral formula for the squared Dirichlet energy `\|\mathbf{H}\|_E^2`. -/
theorem dirichletEnergySq_eq_sum_spectralEigenvec {D : Type*} [Fintype D] (H : Matrix D V ℝ) :
    dirichletEnergySq G H =
      ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
        (1 - G.augNormAdjEigenvalue i) *
          ‖WithLp.toLp 2 (H *ᵥ ⇑(spectralEigenvec G i))‖ ^ 2 := by
  rw [dirichletEnergySq_eq_inner, mul_augNormLapMatrix_eq_sum_spectralEigenvec]
  conv_lhs => rhs; rw [eq_sum_spectralEigenvec G H]
  simpa using inner_sum_smul_vecMulVec_spectralEigenvec G (Finset.subset_univ _)
    (fun i ↦ 1 - G.augNormAdjEigenvalue i) (fun _ ↦ 1)
    (fun i ↦ H *ᵥ ⇑(spectralEigenvec G i)) (fun i ↦ H *ᵥ ⇑(spectralEigenvec G i))

/-- Spectral Frobenius norm representation of `dirichletEnergy G H`. -/
theorem dirichletEnergy_eq_norm_sum_spectralEigenvec {D : Type*} [Fintype D] (H : Matrix D V ℝ) :
    dirichletEnergy G H =
      ‖∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
        Real.sqrt (1 - G.augNormAdjEigenvalue i) •
          Matrix.vecMulVec (H *ᵥ ⇑(spectralEigenvec G i)) ⇑(spectralEigenvec G i)‖ := by
  rw [dirichletEnergy_def, dirichletEnergySq_eq_sum_spectralEigenvec,
    ← Real.sqrt_sq (norm_nonneg _), norm_sq_sum_smul_vecMulVec_spectralEigenvec]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i hi ↦ by
    rw [Real.sq_sqrt (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)]).symm

private theorem toLp_mul_augNormAdjMatrix_mulVec {D : Type*} (H : Matrix D V ℝ)
    (i : Fin (Fintype.card V)) :
    WithLp.toLp 2 ((H * G.augNormAdjMatrix) *ᵥ ⇑(spectralEigenvec G i)) =
      G.augNormAdjEigenvalue i • WithLp.toLp 2 (H *ᵥ ⇑(spectralEigenvec G i)) := by
  ext r
  rw [← Matrix.mulVec_mulVec, augNormAdjMatrix_mulVec_spectralEigenvec, Matrix.mulVec_smul]; rfl

end SpectralExpansion

/-! ### 3. Seminorm Axioms and Proposition `prop:equivalent-norms` -/

section SeminormsAndEquivalence

variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Nonnegativity of `orthDist G H`. -/
theorem orthDist_nonneg (H : Matrix D V ℝ) : 0 ≤ orthDist G H := by
  rw [orthDist_eq_norm_projMPerp]; exact norm_nonneg _

/-- Absolute homogeneity of `orthDist G`. -/
theorem orthDist_smul (c : ℝ) (H : Matrix D V ℝ) :
    orthDist G (c • H) = |c| * orthDist G H := by
  have hproj : projMPerp G (c • H) = c • projMPerp G H := by
    rw [projMPerp_def, projM_eq_sum, projMPerp_def, projM_eq_sum, smul_sub, Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun C _ ↦ by rw [Matrix.smul_mulVec, Matrix.smul_vecMulVec]
  rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, hproj, norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `orthDist G`. -/
theorem orthDist_add_le (H₁ H₂ : Matrix D V ℝ) :
    orthDist G (H₁ + H₂) ≤ orthDist G H₁ + orthDist G H₂ := by
  have hproj : projMPerp G (H₁ + H₂) = projMPerp G H₁ + projMPerp G H₂ := by
    rw [projMPerp_def, projM_eq_sum, projMPerp_def, projM_eq_sum, projMPerp_def, projM_eq_sum]
    simp_rw [Matrix.add_mulVec, Matrix.add_vecMulVec, Finset.sum_add_distrib]; abel
  rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, hproj]
  exact norm_add_le _ _

/-- Nonnegativity of `dirichletEnergy G H`. -/
theorem dirichletEnergy_nonneg (H : Matrix D V ℝ) : 0 ≤ dirichletEnergy G H := by
  rw [dirichletEnergy_def]; exact Real.sqrt_nonneg _

/-- Absolute homogeneity of `dirichletEnergy G`. -/
theorem dirichletEnergy_smul (c : ℝ) (H : Matrix D V ℝ) :
    dirichletEnergy G (c • H) = |c| * dirichletEnergy G H := by
  rw [dirichletEnergy_eq_norm_sum_spectralEigenvec, dirichletEnergy_eq_norm_sum_spectralEigenvec,
    ← Real.norm_eq_abs, ← norm_smul, Finset.smul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.smul_mulVec, Matrix.smul_vecMulVec, smul_comm]

/-- Triangle inequality for `dirichletEnergy G`. -/
theorem dirichletEnergy_add_le (H₁ H₂ : Matrix D V ℝ) :
    dirichletEnergy G (H₁ + H₂) ≤ dirichletEnergy G H₁ + dirichletEnergy G H₂ := by
  rw [dirichletEnergy_eq_norm_sum_spectralEigenvec, dirichletEnergy_eq_norm_sum_spectralEigenvec,
    dirichletEnergy_eq_norm_sum_spectralEigenvec]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le _ _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.add_mulVec, Matrix.add_vecMulVec, smul_add]

private theorem augNormAdjEigenvalue_eq_one_iff (i : Fin (Fintype.card V)) :
    G.augNormAdjEigenvalue i = 1 ↔ i.val < Fintype.card G.ConnectedComponent := by
  let S := Finset.univ.filter fun j : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue j = 1
  let T := Finset.univ.filter fun j : Fin (Fintype.card V) ↦
    j.val < Fintype.card G.ConnectedComponent
  have hScard : S.card = Fintype.card G.ConnectedComponent :=
    G.card_filter_augNormAdjEigenvalue_eq_one
  have hTcard : T.card = Fintype.card G.ConnectedComponent := by
    have hm : Fintype.card G.ConnectedComponent ≤ Fintype.card V := by
      simpa [← hScard] using Finset.card_le_univ S
    rw [show T.card = min (Fintype.card V) (Fintype.card G.ConnectedComponent) from
      Fin.card_filter_val_lt, min_eq_right hm]
  have hST : S ⊆ T := by
    intro k hk; by_contra hkT
    have hk_ge : Fintype.card G.ConnectedComponent ≤ k.val := by simpa [T] using hkT
    have hTS : T ⊆ S := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j,
      le_antisymm (G.augNormAdjEigenvalue_le_one j) ((Finset.mem_filter.mp hk).2 ▸
        G.augNormAdjEigenvalue_antitone (Fin.le_def.mpr
          (le_trans (Finset.mem_filter.mp hj).2.le hk_ge)))⟩
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hk, hTS⟩)
    rw [Finset.card_insert_of_notMem hkT] at hle; omega
  simpa [S, T] using show i ∈ S ↔ i ∈ T by rw [Finset.eq_of_subset_of_card_le hST (by omega)]

/-- Explicit seminorm equivalence constants `\alpha = \sqrt{1 - \lambda_m}` and `\beta = \sqrt{2}`
when `m = |π₀(G)| < |V|`. -/
theorem prop_equivalent_norms_explicit
    (h : Fintype.card G.ConnectedComponent < Fintype.card V) :
    let α : ℝ := Real.sqrt (1 - G.augNormAdjEigenvalue ⟨Fintype.card G.ConnectedComponent, h⟩)
    let β : ℝ := Real.sqrt 2
    0 < α ∧ 0 < β ∧ ∀ H : Matrix D V ℝ,
      α * orthDist G H ≤ dirichletEnergy G H ∧ dirichletEnergy G H ≤ β * orthDist G H := by
  intro α β
  have hlt_m : G.augNormAdjEigenvalue ⟨Fintype.card G.ConnectedComponent, h⟩ < 1 :=
    (G.augNormAdjEigenvalue_le_one _).lt_of_ne fun heq ↦
      Nat.lt_irrefl _ ((augNormAdjEigenvalue_eq_one_iff G _).mp heq)
  have hα : 0 < α := Real.sqrt_pos.mpr (sub_pos.mpr hlt_m)
  have hβ : 0 < β := Real.sqrt_pos.mpr two_pos
  refine ⟨hα, hβ, fun H ↦ ?_⟩
  have hα_sq : α ^ 2 = 1 - G.augNormAdjEigenvalue ⟨Fintype.card G.ConnectedComponent, h⟩ :=
    Real.sq_sqrt (sub_nonneg.mpr hlt_m.le)
  have hβ_sq : β ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hlower_sq : (α * orthDist G H) ^ 2 ≤ dirichletEnergy G H ^ 2 := by
    rw [mul_pow, dirichletEnergy_sq, dirichletEnergySq_eq_sum_spectralEigenvec,
      orthDist_sq_eq_sum_spectralEigenvec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_ge : Fintype.card G.ConnectedComponent ≤ i.val := by
      by_contra hlt
      linarith [(augNormAdjEigenvalue_eq_one_iff G i).mpr (Nat.lt_of_not_le hlt),
        (Finset.mem_filter.mp hi).2]
    have hlam := G.augNormAdjEigenvalue_antitone
      (Fin.le_def.mpr hi_ge : ⟨Fintype.card G.ConnectedComponent, h⟩ ≤ i)
    exact mul_le_mul_of_nonneg_right (by linarith [hα_sq]) (sq_nonneg _)
  have hupper_sq : dirichletEnergy G H ^ 2 ≤ (β * orthDist G H) ^ 2 := by
    rw [mul_pow, dirichletEnergy_sq, dirichletEnergySq_eq_sum_spectralEigenvec,
      orthDist_sq_eq_sum_spectralEigenvec, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by linarith [G.neg_one_lt_augNormAdjEigenvalue i, hβ_sq]) (sq_nonneg _)
  exact ⟨(pow_le_pow_iff_left₀ (mul_nonneg hα.le (orthDist_nonneg G H))
      (dirichletEnergy_nonneg G H) two_ne_zero).mp hlower_sq,
    (pow_le_pow_iff_left₀ (dirichletEnergy_nonneg G H)
      (mul_nonneg hβ.le (orthDist_nonneg G H)) two_ne_zero).mp hupper_sq⟩

/-- Proposition `prop:equivalent-norms`: `orthDist G` and `dirichletEnergy G` are unconditionally
equivalent seminorms on `Matrix D V ℝ`. -/
theorem prop_equivalent_norms :
    ∃ α > 0, ∃ β > 0, ∀ H : Matrix D V ℝ,
      α * orthDist G H ≤ dirichletEnergy G H ∧ dirichletEnergy G H ≤ β * orthDist G H := by
  by_cases h : Fintype.card G.ConnectedComponent < Fintype.card V
  · obtain ⟨hα, hβ, hbound⟩ := prop_equivalent_norms_explicit (D := D) G h
    exact ⟨_, hα, _, hβ, hbound⟩
  · have hempty : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.augNormAdjEigenvalue i < 1) = ∅ := Finset.filter_eq_empty_iff.mpr fun i _ hlt ↦ by
      linarith [(augNormAdjEigenvalue_eq_one_iff G i).mpr (lt_of_lt_of_le i.isLt (not_lt.mp h))]
    refine ⟨1, one_pos, 1, one_pos, fun H ↦ ?_⟩
    have hod : orthDist G H = 0 := sq_eq_zero_iff.mp
      (by rw [orthDist_sq_eq_sum_spectralEigenvec, hempty, Finset.sum_empty])
    have hde : dirichletEnergy G H = 0 := by
      rw [dirichletEnergy_def, dirichletEnergySq_eq_sum_spectralEigenvec, hempty, Finset.sum_empty,
        Real.sqrt_zero]
    simp [hod, hde]

end SeminormsAndEquivalence

/-! ### 4. Section 2.2: Oono–Suzuki and Cai–Wang Linear Contraction Bounds -/

section SpectralGapRadius

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Second largest eigenvalue magnitude `\lambda = \max \{ |\lambda_i| : \lambda_i < 1 \}` of
`G.augNormAdjMatrix` (with `0` when all eigenvalues equal `1`). -/
noncomputable def spectralGapRadius : ℝ :=
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i < 1
  if h : S.Nonempty then S.sup' h fun i ↦ |G.augNormAdjEigenvalue i| else 0

/-- Definitional expansion of `spectralGapRadius`. -/
theorem spectralGapRadius_def :
    spectralGapRadius G =
      let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.augNormAdjEigenvalue i < 1
      if h : S.Nonempty then S.sup' h fun i ↦ |G.augNormAdjEigenvalue i| else 0 := by rfl

/-- `spectralGapRadius G` is nonnegative. -/
theorem spectralGapRadius_nonneg : 0 ≤ spectralGapRadius G := by
  rw [spectralGapRadius_def]; dsimp only
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j ↦ |G.augNormAdjEigenvalue j|) hi)
  · exact le_rfl

/-- Strict contraction radius `spectralGapRadius G < 1`. -/
theorem spectralGapRadius_lt_one : spectralGapRadius G < 1 := by
  rw [spectralGapRadius_def]; dsimp only
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    exact fun i hi ↦ abs_lt.mpr
      ⟨G.neg_one_lt_augNormAdjEigenvalue i, (Finset.mem_filter.mp hi).2⟩
  · exact one_pos

/-- Every eigenvalue strictly less than `1` has absolute value at most `spectralGapRadius G`. -/
theorem abs_augNormAdjEigenvalue_le_spectralGapRadius {i : Fin (Fintype.card V)}
    (hi : G.augNormAdjEigenvalue i < 1) :
    |G.augNormAdjEigenvalue i| ≤ spectralGapRadius G := by
  have hmem : i ∈ Finset.univ.filter fun j : Fin (Fintype.card V) ↦
      G.augNormAdjEigenvalue j < 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [spectralGapRadius_def]; dsimp only
  split_ifs with hne
  · exact Finset.le_sup' (fun j ↦ |G.augNormAdjEigenvalue j|) hmem
  · exact absurd ⟨i, hmem⟩ hne

end SpectralGapRadius

section MaxSingularValue

variable {D : Type*} [Fintype D]

/-- Largest singular value `s_{\max}(\mathbf{W}) = \sigma_0(\mathbf{W})` of `\mathbf{W}`. -/
noncomputable def maxSingularValue (W : Matrix D D ℝ) : ℝ :=
  (let _ := Classical.decEq D; Matrix.toEuclideanLin W).singularValues 0

/-- Definitional expansion of `maxSingularValue`. -/
theorem maxSingularValue_def (W : Matrix D D ℝ) :
    maxSingularValue W =
      (let _ := Classical.decEq D; Matrix.toEuclideanLin W).singularValues 0 := by rfl

/-- `maxSingularValue W` is nonnegative. -/
theorem maxSingularValue_nonneg (W : Matrix D D ℝ) : 0 ≤ maxSingularValue W := by
  rw [maxSingularValue_def]; exact LinearMap.singularValues_nonneg _ 0

/-- Euclidean operator norm bound `\|\mathbf{W} \mathbf{x}\| \le s_{\max}(\mathbf{W})
\|\mathbf{x}\|`. -/
theorem norm_toEuclideanLin_le_maxSingularValue [DecidableEq D] (W : Matrix D D ℝ)
    (x : EuclideanSpace ℝ D) :
    ‖Matrix.toEuclideanLin W x‖ ≤ maxSingularValue W * ‖x‖ := by
  have hlin : (let _ := Classical.decEq D; Matrix.toEuclideanLin W) =
      Matrix.toEuclideanLin W := by ext y r; simp [Matrix.toLpLin_apply]
  have hx : x ∈ (Matrix.toEuclideanLin W).rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} :=
    (OrthonormalBasis.mem_spanIndices_iff _).mpr fun i hi ↦ absurd (Nat.zero_le _) hi
  rw [maxSingularValue_def, hlin]
  exact (Matrix.toEuclideanLin W).norm_apply_le_singularValues_mul_norm hx

/-- Frobenius norm submultiplicativity `\|\mathbf{W} \mathbf{X}\|_F \le s_{\max}(\mathbf{W})
\|\mathbf{X}\|_F`. -/
theorem norm_mul_le_maxSingularValue_mul_norm {V : Type*} [Fintype V] (W : Matrix D D ℝ)
    (X : Matrix D V ℝ) :
    ‖W * X‖ ≤ maxSingularValue W * ‖X‖ := by
  classical
  have hnorm_sq : ∀ A : Matrix D V ℝ,
      ‖A‖ ^ 2 = ∑ v : V, ‖WithLp.toLp 2 (fun r ↦ A r v)‖ ^ 2 := fun A ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [star_trivial, dotProduct]
  have hsq : ‖W * X‖ ^ 2 ≤ (maxSingularValue W * ‖X‖) ^ 2 := by
    rw [hnorm_sq (W * X), mul_pow, hnorm_sq X, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hcol : Matrix.toEuclideanLin W (WithLp.toLp 2 (fun r ↦ X r v)) =
        WithLp.toLp 2 (fun r ↦ (W * X) r v) := by
      ext r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [← hcol, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_maxSingularValue W _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (maxSingularValue_nonneg W) (norm_nonneg _)) two_ne_zero).mp hsq

end MaxSingularValue

section LinearPropagation

variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Linear left multiplication commutes with `projM G`. -/
theorem projM_mul_left (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    projM G (W * H) = W * projM G H := by
  rw [projM_eq_sum, projM_eq_sum, Matrix.mul_sum _ _ W]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec]

/-- Linear left multiplication commutes with `projMPerp G`. -/
theorem projMPerp_mul_left (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    projMPerp G (W * H) = W * projMPerp G H := by
  rw [projMPerp_def, projM_mul_left, ← Matrix.mul_sub, ← projMPerp_def]

/-- Left weight bound for `orthDist`:
`\|\mathbf{W} \mathbf{H}\|_{\mathcal{M}^\perp} \le s_{\max}(\mathbf{W})
\|\mathbf{H}\|_{\mathcal{M}^\perp}`. -/
theorem orthDist_mul_left_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    orthDist G (W * H) ≤ maxSingularValue W * orthDist G H := by
  rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, projMPerp_mul_left]
  exact norm_mul_le_maxSingularValue_mul_norm W (projMPerp G H)

private theorem weighted_sum_mul_augNormAdjMatrix_le (H : Matrix D V ℝ)
    (w : Fin (Fintype.card V) → ℝ)
    (hw : ∀ i, G.augNormAdjEigenvalue i < 1 → 0 ≤ w i) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
        w i * ‖WithLp.toLp 2 ((H * G.augNormAdjMatrix) *ᵥ ⇑(spectralEigenvec G i))‖ ^ 2 ≤
      spectralGapRadius G ^ 2 *
        ∑ i ∈ Finset.univ.filter (fun i ↦ G.augNormAdjEigenvalue i < 1),
          w i * ‖WithLp.toLp 2 (H *ᵥ ⇑(spectralEigenvec G i))‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [toLp_mul_augNormAdjMatrix_mulVec, norm_smul, Real.norm_eq_abs, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (abs_augNormAdjEigenvalue_le_spectralGapRadius G (Finset.mem_filter.mp hi).2) 2)
    (mul_nonneg (hw i (Finset.mem_filter.mp hi).2) (sq_nonneg _))

/-- Graph propagation contraction for `orthDist`:
`\|\mathbf{H} \tilde{\mathbf{G}}\|_{\mathcal{M}^\perp} \le \lambda
\|\mathbf{H}\|_{\mathcal{M}^\perp}`. -/
theorem orthDist_mul_augNormAdjMatrix_le (H : Matrix D V ℝ) :
    orthDist G (H * G.augNormAdjMatrix) ≤ spectralGapRadius G * orthDist G H := by
  refine (pow_le_pow_iff_left₀ (orthDist_nonneg G _)
    (mul_nonneg (spectralGapRadius_nonneg G) (orthDist_nonneg G H)) two_ne_zero).mp ?_
  simpa [mul_pow, orthDist_sq_eq_sum_spectralEigenvec] using
    weighted_sum_mul_augNormAdjMatrix_le G H (fun _ ↦ 1) fun _ _ ↦ zero_le_one

/-- Oono–Suzuki linear GCL contraction bound:
`\|\mathbf{W} \mathbf{H} \tilde{\mathbf{G}}\|_{\mathcal{M}^\perp} \le s_{\max}(\mathbf{W}) \lambda
\|\mathbf{H}\|_{\mathcal{M}^\perp}`. -/
theorem orthDist_linear_gcn_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    orthDist G (W * H * G.augNormAdjMatrix) ≤
      maxSingularValue W * spectralGapRadius G * orthDist G H :=
  calc orthDist G (W * H * G.augNormAdjMatrix)
      ≤ spectralGapRadius G * orthDist G (W * H) := orthDist_mul_augNormAdjMatrix_le G (W * H)
    _ ≤ spectralGapRadius G * (maxSingularValue W * orthDist G H) :=
        mul_le_mul_of_nonneg_left (orthDist_mul_left_le G W H) (spectralGapRadius_nonneg G)
    _ = maxSingularValue W * spectralGapRadius G * orthDist G H := by ring

/-- Left weight bound for Dirichlet energy:
`\|\mathbf{W} \mathbf{H}\|_E \le s_{\max}(\mathbf{W}) \|\mathbf{H}\|_E`. -/
theorem dirichletEnergy_mul_left_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    dirichletEnergy G (W * H) ≤ maxSingularValue W * dirichletEnergy G H := by
  rw [dirichletEnergy_eq_norm_sum_spectralEigenvec, dirichletEnergy_eq_norm_sum_spectralEigenvec]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_mul_le_maxSingularValue_mul_norm W _)
  rw [Matrix.mul_sum _ _ W]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec]

/-- Graph propagation contraction for Dirichlet energy:
`\|\mathbf{H} \tilde{\mathbf{G}}\|_E \le \lambda \|\mathbf{H}\|_E`. -/
theorem dirichletEnergy_mul_augNormAdjMatrix_le (H : Matrix D V ℝ) :
    dirichletEnergy G (H * G.augNormAdjMatrix) ≤ spectralGapRadius G * dirichletEnergy G H := by
  refine (pow_le_pow_iff_left₀ (dirichletEnergy_nonneg G _)
    (mul_nonneg (spectralGapRadius_nonneg G) (dirichletEnergy_nonneg G H)) two_ne_zero).mp ?_
  simpa [mul_pow, dirichletEnergy_sq, dirichletEnergySq_eq_sum_spectralEigenvec] using
    weighted_sum_mul_augNormAdjMatrix_le G H (fun i ↦ 1 - G.augNormAdjEigenvalue i)
      fun _ hi ↦ sub_nonneg.mpr hi.le

/-- Cai–Wang linear GCL contraction bound:
`\|\mathbf{W} \mathbf{H} \tilde{\mathbf{G}}\|_E \le s_{\max}(\mathbf{W}) \lambda
\|\mathbf{H}\|_E`. -/
theorem dirichletEnergy_linear_gcn_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    dirichletEnergy G (W * H * G.augNormAdjMatrix) ≤
      maxSingularValue W * spectralGapRadius G * dirichletEnergy G H :=
  calc dirichletEnergy G (W * H * G.augNormAdjMatrix)
      ≤ spectralGapRadius G * dirichletEnergy G (W * H) :=
        dirichletEnergy_mul_augNormAdjMatrix_le G (W * H)
    _ ≤ spectralGapRadius G * (maxSingularValue W * dirichletEnergy G H) :=
        mul_le_mul_of_nonneg_left (dirichletEnergy_mul_left_le G W H)
          (spectralGapRadius_nonneg G)
    _ = maxSingularValue W * spectralGapRadius G * dirichletEnergy G H := by ring

private theorem dirichletEnergy_map_le (σ : ℝ → ℝ)
    (hpos : ∀ {c : ℝ}, 0 ≤ c → ∀ x : ℝ, σ (c * x) = c * σ x)
    (hlip : ∀ x y : ℝ, |σ x - σ y| ≤ |x - y|) (Z : Matrix D V ℝ) :
    dirichletEnergy G (Matrix.of fun i v ↦ σ (Z i v)) ≤ dirichletEnergy G Z := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  refine Real.sqrt_le_sqrt ?_
  rw [dirichletEnergySq_eq_sum_rows, dirichletEnergySq_eq_sum_rows]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [G.dotProduct_augNormLapMatrix_mulVec_eq_half_sum,
    G.dotProduct_augNormLapMatrix_mulVec_eq_half_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_)
    (by norm_num)
  split_ifs
  · have hscale : ∀ w : V, σ (Z i w) / Real.sqrt (G.augDeg w) =
        σ (Z i w / Real.sqrt (G.augDeg w)) := fun w ↦ by
      rw [div_eq_inv_mul, div_eq_inv_mul, hpos (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [Matrix.of_apply, Matrix.of_apply, hscale u, hscale v, ← sq_abs (σ _ - σ _),
      ← sq_abs (_ - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hlip _ _) 2
  · exact le_rfl

/-- Cai–Wang ReLU Dirichlet energy contraction: `\|\sigma(\mathbf{Z})\|_E \le \|\mathbf{Z}\|_E`.
-/
theorem dirichletEnergy_reluMat_le (Z : Matrix D V ℝ) :
    dirichletEnergy G (reluMat Z) ≤ dirichletEnergy G Z := by
  rw [reluMat_def]
  exact dirichletEnergy_map_le G Real.relu (fun hc x ↦ Real.relu_smul_of_nonneg hc x)
    (fun x y ↦ by simpa [Real.norm_eq_abs] using Real.lipschitzWith_relu.norm_sub_le x y) Z

/-- Cai–Wang Leaky ReLU Dirichlet energy contraction (`0 \le a \le 1`):
`\|\sigma_a(\mathbf{Z})\|_E \le \|\mathbf{Z}\|_E`. -/
theorem dirichletEnergy_leakyReluMat_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (Z : Matrix D V ℝ) :
    dirichletEnergy G (leakyReluMat a Z) ≤ dirichletEnergy G Z := by
  rw [leakyReluMat_def]
  exact dirichletEnergy_map_le G (Real.leakyRelu a)
    (fun {c} hc x ↦ by
      rw [Real.leakyRelu_def, Real.leakyRelu_def, ← mul_assoc, mul_comm a c, mul_assoc,
        mul_max_of_nonneg _ _ hc])
    (fun x y ↦ by
      simpa [Real.norm_eq_abs] using (Real.lipschitzWith_one_leakyRelu ha0 ha1).norm_sub_le x y)
    Z

/-- Cai–Wang Dirichlet energy contraction for a ReLU GCN layer:
`\|\sigma(\mathbf{W} \mathbf{H} \tilde{\mathbf{G}})\|_E \le s_{\max}(\mathbf{W}) \lambda
\|\mathbf{H}\|_E`. -/
theorem dirichletEnergy_gcnLayer_relu_le (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    dirichletEnergy G (gcnLayer G Real.relu W H) ≤
      maxSingularValue W * spectralGapRadius G * dirichletEnergy G H := by
  have heq : gcnLayer G Real.relu W H = reluMat (W * H * G.augNormAdjMatrix) := by
    ext i v; rw [gcnLayer_apply, reluMat_apply]
  rw [heq]
  exact (dirichletEnergy_reluMat_le G _).trans (dirichletEnergy_linear_gcn_le G W H)

/-- Cai–Wang Dirichlet energy contraction for a Leaky ReLU (`0 \le a \le 1`) GCN layer:
`\|\sigma_a(\mathbf{W} \mathbf{H} \tilde{\mathbf{G}})\|_E \le s_{\max}(\mathbf{W}) \lambda
\|\mathbf{H}\|_E`. -/
theorem dirichletEnergy_gcnLayer_leakyRelu_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (W : Matrix D D ℝ) (H : Matrix D V ℝ) :
    dirichletEnergy G (gcnLayer G (Real.leakyRelu a) W H) ≤
      maxSingularValue W * spectralGapRadius G * dirichletEnergy G H := by
  have heq : gcnLayer G (Real.leakyRelu a) W H = leakyReluMat a (W * H * G.augNormAdjMatrix) := by
    ext i v; rw [gcnLayer_apply, leakyReluMat_apply]
  rw [heq]
  exact (dirichletEnergy_leakyReluMat_le G ha0 ha1 _).trans (dirichletEnergy_linear_gcn_le G W H)

end LinearPropagation

end Papers.arxiv_2410_14604
