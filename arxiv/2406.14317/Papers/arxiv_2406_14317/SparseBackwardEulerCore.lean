module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Renac, "Maximum principle
   preserving time implicit DGSEM for nonlinear scalar conservation laws", arXiv:2406.14317,
   https://arxiv.org/abs/2406.14317. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14317.SparseDefs
public import Papers.arxiv_2406_14317.BackwardEulerCore

import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
import PaperLib.Topology.FixedPoint.TychonoffBox
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sparse Low-Order Backward Euler Implicit DGSEM: Core Algebra and Engine

Foundational algebraic identities, exponentially weighted `L¹` helpers, fixed-point existence
(`exists_sparseBackwardEuler_gen`), and convex-combination entropy stability
(`sparseBackwardEuler_entropy_gen`) for the sparse low-order backward Euler DGSEM scheme
(`arXiv:2406.14317`, Remark `rk:sparse_low_order`, L1006–1009). All declarations rely only on
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_14317

open MeasureTheory Set Filter
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal Matrix
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.FiniteVolume

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)
private abbrev DGField (K : Type*) (p : ℕ) := K → Fin (p + 1) → Fin (p + 1) → ℝ

/-! ### 1. Sparse Mesh Algebraic, SBP, and Weighted `L¹` Helpers -/

section SparseAlgebra

theorem sparseCellJac_pos {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (κ : K) (i j : Fin (p + 1)) : 0 < mesh.jac κ i j :=
  lt_of_lt_of_le (by positivity [mesh.β_pos, mesh.h_pos]) (mesh.jac_lower κ i j)

theorem sparseCellMeasure_ge {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) (κ : K) :
    mesh.β * mesh.h ^ 2 ≤ sparseCellMeasure mesh κ := by
  have hsum : ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * (mesh.β / 4 * mesh.h ^ 2) =
      mesh.β * mesh.h ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_gllRefWeights mesh.hp]; ring
  rw [← hsum, sparseCellMeasure_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (mesh.jac_lower κ i j)
    (mul_nonneg (gllRefWeights_pos mesh.hp i).le (gllRefWeights_pos mesh.hp j).le)

theorem sparseCellAverage_affine {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (κ : K) (c Kval : ℝ) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    sparseCellAverage mesh κ (fun κ' i j ↦ c * (U κ' i j - Kval)) =
      c * (sparseCellAverage mesh κ U - Kval) := by
  have h1 : ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
      (mesh.jac κ i j / sparseCellMeasure mesh κ) = 1 := by
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    rw [← sparseCellMeasure_def, div_self (sparseCellMeasure_pos mesh κ).ne']
  rw [sparseCellAverage_def, sparseCellAverage_def]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hL : (∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
      (mesh.jac κ i j / sparseCellMeasure mesh κ) * (c * U κ i j)) =
      c * ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
      (mesh.jac κ i j / sparseCellMeasure mesh κ) * U κ i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
      (mesh.jac κ i j / sparseCellMeasure mesh κ) * (c * Kval)) = c * Kval := by
    calc (∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
          (mesh.jac κ i j / sparseCellMeasure mesh κ) * (c * Kval))
        = (∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j *
            (mesh.jac κ i j / sparseCellMeasure mesh κ)) * (c * Kval) := by
          simp_rw [Finset.sum_mul]
      _ = c * Kval := by rw [h1, one_mul]
  rw [hL, hR]

theorem sum_weights_jac_sub_div_dt_sparse {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (κ : K) (dt : ℝ) (A B : K → Fin (p + 1) → Fin (p + 1) → ℝ) :
    ∑ i, ∑ j, gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
        ((A κ i j - B κ i j) / dt) =
      (sparseCellMeasure mesh κ / dt) *
        (sparseCellAverage mesh κ A - sparseCellAverage mesh κ B) := by
  have hvol := (sparseCellMeasure_pos mesh κ).ne'
  rw [sparseCellAverage_def, sparseCellAverage_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hvol]

theorem sparseOuterTrace_mem_Icc {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {m M : ℝ} {U : K → Fin (p + 1) → Fin (p + 1) → ℝ} (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M)
    (κ : K) (e : EdgeSide) (k : Fin (p + 1)) : sparseOuterTrace mesh U κ e k ∈ Set.Icc m M :=
  sparseOuterTrace_def (mesh := mesh) (U := U) (κ := κ) (e := e) (k := k) ▸ hU _ _ _

theorem div_sparseMaxOffDiagDiffRatio_mul {p : ℕ} (hp : 1 ≤ p) (k l : Fin (p + 1))
    (hkl : k ≠ l) : |sparseDiffMatrix p k l| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p l :=
  (div_le_iff₀ (gllRefWeights_pos hp l)).mp (div_sparseDiffMatrix_le hp hkl)

theorem sparseStiffness_eq_weight_mul_diff {p : ℕ} (hp : 1 ≤ p) (i k : Fin (p + 1)) :
    sparseStiffness p i k = gllRefWeights p i * sparseDiffMatrix p i k := by
  simpa [stiffnessMatrix_apply] using
    (congrArg (fun M : Matrix _ _ ℝ ↦ M i k) (stiffnessMatrix_sparseDiffMatrix hp)).symm

private lemma sparseStiffness_two_mul {p : ℕ} (hp : 1 ≤ p) (i k : Fin (p + 1)) :
    2 * sparseStiffness p i k =
      (sparseStiffness p i k - sparseStiffness p k i) + sbpBoundaryOp (p + 1) i k := by
  have h := congrArg (fun M : Matrix _ _ ℝ ↦ M i k) (sparseStiffness_sbp hp)
  simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith

private lemma sbpBoundaryOp_row_mul' {p : ℕ} (hp : 1 ≤ p) (i : Fin (p + 1))
    (G : Fin (p + 1) → ℝ) :
    ∑ k, sbpBoundaryOp (p + 1) i k * G k =
      (if i = Fin.last p then G (Fin.last p) else 0) - (if i = 0 then G 0 else 0) := by
  have h2 : 2 ≤ p + 1 := by omega
  have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
  · by_cases hi0 : i = 0
    · subst hi0
      rw [show sbpBoundaryOp (p + 1) 0 0 = -1 by simpa using sbpBoundaryOp_apply_zero_zero h2]
      simp [h0_ne]
    · by_cases hil : i = Fin.last p
      · subst hil
        have hpp : sbpBoundaryOp (p + 1) (Fin.last p) (Fin.last p) = 1 := by
          convert sbpBoundaryOp_apply_last_last h2 using 2 <;> ext <;> simp
        rw [hpp]; simp [hi0]
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        have hil' : i.1 < p + 1 - 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
          fun h ↦ hil (Fin.ext (by rw [Fin.val_last]; omega))
        rw [sbpBoundaryOp_apply_interior h2 hi0' hil']; simp [hi0, hil]
  · intro k _ hki; rw [sbpBoundaryOp_apply_of_ne h2 hki.symm, zero_mul]

theorem sum_sparseDgsemGraphViscosity_eq_zero {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) (d : K → ℝ) (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) :
    ∑ i, ∑ j, sparseDgsemGraphViscosity mesh d U κ i j = 0 := by
  simp only [sparseDgsemGraphViscosity_def, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun j _ ↦ sum_skew_eq_zero _ fun i k ↦ by
      rw [mesh.nXi_symm κ i k j]; ring,
    Finset.sum_eq_zero fun i _ ↦ sum_skew_eq_zero _ fun j k ↦ by
      rw [mesh.nEta_symm κ i j k]; ring, add_zero]

private lemma sum_sparseGraphViscosity_skew_diff_eq_zero {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) (d : K → ℝ) (η : Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) :
    ∑ i, ∑ j, d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, gllRefWeights p k *
        (‖mesh.nXi κ i k j‖ * (η k j - η i j) + ‖mesh.nEta κ i j k‖ * (η i k - η i j)) = 0 := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun j _ ↦ sum_skew_eq_zero _ fun i k ↦ by
      rw [mesh.nXi_symm κ i k j]; ring,
    Finset.sum_eq_zero fun i _ ↦ sum_skew_eq_zero _ fun j k ↦ by
      rw [mesh.nEta_symm κ i j k]; ring, add_zero]

/-- Skew-symmetric ξ-directional split flux for the sparse low-order DGSEM operator. -/
@[expose] noncomputable def sparseSkewFluxX {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (d : K → ℝ) (κ : K) (i k j : Fin (p + 1))
    (a b : ℝ) : ℝ :=
  (sparseStiffness p i k - sparseStiffness p k i) * hEc a b (mesh.nXi κ i k j) +
    (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k * ‖mesh.nXi κ i k j‖ * (a - b)

theorem sparseSkewFluxX_def {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (d : K → ℝ) (κ : K) (i k j : Fin (p + 1))
    (a b : ℝ) :
    sparseSkewFluxX mesh hEc d κ i k j a b =
      (sparseStiffness p i k - sparseStiffness p k i) * hEc a b (mesh.nXi κ i k j) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k * ‖mesh.nXi κ i k j‖ *
          (a - b) := by
  rfl

/-- Skew-symmetric η-directional split flux for the sparse low-order DGSEM operator. -/
@[expose] noncomputable def sparseSkewFluxY {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (d : K → ℝ) (κ : K) (i j k : Fin (p + 1))
    (a b : ℝ) : ℝ :=
  (sparseStiffness p j k - sparseStiffness p k j) * hEc a b (mesh.nEta κ i j k) +
    (1 / 2 : ℝ) * d κ * gllRefWeights p j * gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (a - b)

theorem sparseSkewFluxY_def {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (d : K → ℝ) (κ : K) (i j k : Fin (p + 1))
    (a b : ℝ) :
    sparseSkewFluxY mesh hEc d κ i j k a b =
      (sparseStiffness p j k - sparseStiffness p k j) * hEc a b (mesh.nEta κ i j k) +
        (1 / 2 : ℝ) * d κ * gllRefWeights p j * gllRefWeights p k * ‖mesh.nEta κ i j k‖ *
          (a - b) := by
  rfl

theorem sparseSkewFluxX_skew {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (d : K → ℝ) (κ : K) (i k j : Fin (p + 1))
    (a b : ℝ) (hSymm : hEc a b (mesh.nXi κ i k j) = hEc b a (mesh.nXi κ i k j)) :
    sparseSkewFluxX mesh hEc d κ k i j b a = -sparseSkewFluxX mesh hEc d κ i k j a b := by
  dsimp only [sparseSkewFluxX]; rw [mesh.nXi_symm κ k i j, ← hSymm]; ring

theorem sparseSkewFluxY_skew {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {hEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (d : K → ℝ) (κ : K) (i j k : Fin (p + 1))
    (a b : ℝ) (hSymm : hEc a b (mesh.nEta κ i j k) = hEc b a (mesh.nEta κ i j k)) :
    sparseSkewFluxY mesh hEc d κ i k j b a = -sparseSkewFluxY mesh hEc d κ i j k a b := by
  dsimp only [sparseSkewFluxY]; rw [mesh.nEta_symm κ i k j, ← hSymm]; ring

private lemma sparseRow_sbp_flux_split {p : ℕ} (hp : 1 ≤ p) (f : ℝ → Vec2)
    (hEc : ℝ → ℝ → Vec2 → ℝ) (u : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2)
    (i : Fin (p + 1)) (j0 jLast : ℝ) (n0 nLast : Vec2)
    (hCons : hEc (u i) (u i) (n i) = ⟪f (u i), n i⟫_ℝ) (hLink0 : i = 0 → n 0 = -(j0 • n0))
    (hLinkLast : i = Fin.last p → n (Fin.last p) = jLast • nLast) :
    2 * ∑ k, sparseStiffness p i k * hEc (u i) (u k) (n k) =
      (∑ k, (sparseStiffness p i k - sparseStiffness p k i) * hEc (u i) (u k) (n k)) +
        ((if i = 0 then j0 * ⟪f (u i), n0⟫_ℝ else 0) +
          (if i = Fin.last p then jLast * ⟪f (u i), nLast⟫_ℝ else 0)) := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, sparseStiffness_two_mul hp, add_mul, Finset.sum_add_distrib]
  congr 1; rw [sbpBoundaryOp_row_mul' hp i fun k ↦ hEc (u i) (u k) (n k)]
  by_cases hi0 : i = 0
  · have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    subst hi0; simp only [h0_ne, ↓reduceIte, zero_sub, add_zero]
    rw [hCons, hLink0 rfl, inner_neg_right, inner_smul_right, neg_neg]
  · by_cases hil : i = Fin.last p
    · subst hil; simp only [hi0, ↓reduceIte, sub_zero, zero_add]
      rw [hCons, hLinkLast rfl, inner_smul_right]
    · simp only [hi0, hil, ↓reduceIte, sub_zero, add_zero]

theorem sparseDgsemResidual_add_graphViscosity_eq_skew {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) (f : ℝ → EuclideanSpace ℝ (Fin 2))
    (hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (d : K → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K) (i j : Fin (p + 1))
    (hEc_cons : ∀ a b : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ a b) (U κ a b) n = ⟪f (U κ a b), n⟫_ℝ) :
    sparseDgsemResidual mesh f hEc hIf U κ i j + sparseDgsemGraphViscosity mesh d U κ i j =
      gllRefWeights p j * ∑ k, sparseSkewFluxX mesh hEc d κ i k j (U κ i j) (U κ k j) +
        gllRefWeights p i * ∑ k, sparseSkewFluxY mesh hEc d κ i j k (U κ i j) (U κ i k) +
        ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) else 0 := by
  have hX := congrArg (gllRefWeights p j * ·) (sparseRow_sbp_flux_split mesh.hp f hEc (U κ · j)
    (mesh.nXi κ i · j) i (mesh.faceJac κ .left j) (mesh.faceJac κ .right j)
    (mesh.faceNormal κ .left j) (mesh.faceNormal κ .right j) (hEc_cons i j _)
    (fun h ↦ by subst h; exact mesh.link_left κ j) (fun h ↦ by subst h; exact mesh.link_right κ j))
  have hY := congrArg (gllRefWeights p i * ·) (sparseRow_sbp_flux_split mesh.hp f hEc (U κ i)
    (mesh.nEta κ i j) j (mesh.faceJac κ .bottom i) (mesh.faceJac κ .top i)
    (mesh.faceNormal κ .bottom i) (mesh.faceNormal κ .top i) (hEc_cons i j _)
    (fun h ↦ by subst h; exact mesh.link_bottom κ i) (fun h ↦ by subst h; exact mesh.link_top κ i))
  have hEdgeF :
      gllRefWeights p j * ((if i = 0 then mesh.faceJac κ .left j *
          ⟪f (U κ i j), mesh.faceNormal κ .left j⟫_ℝ else 0) +
        (if i = Fin.last p then mesh.faceJac κ .right j *
          ⟪f (U κ i j), mesh.faceNormal κ .right j⟫_ℝ else 0)) +
      gllRefWeights p i * ((if j = 0 then mesh.faceJac κ .bottom i *
          ⟪f (U κ i j), mesh.faceNormal κ .bottom i⟫_ℝ else 0) +
        (if j = Fin.last p then mesh.faceJac κ .top i *
          ⟪f (U κ i j), mesh.faceNormal κ .top i⟫_ℝ else 0)) =
      ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ else 0 := by
    rw [sum_edgeSide_ite_eq_four_corners p (fun e k ↦ gllRefWeights p k * mesh.faceJac κ e k *
      ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ)]
    simp only [mul_add, mul_ite, mul_zero, mul_assoc, add_assoc]
  have hVisc : sparseDgsemGraphViscosity mesh d U κ i j =
      gllRefWeights p j * ∑ k, (1 / 2 : ℝ) * d κ * gllRefWeights p i * gllRefWeights p k *
        ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) + gllRefWeights p i * ∑ k, (1 / 2 : ℝ) * d κ *
        gllRefWeights p j * gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k) := by
    rw [sparseDgsemGraphViscosity_def]; simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSX : gllRefWeights p j * ∑ k, sparseSkewFluxX mesh hEc d κ i k j (U κ i j) (U κ k j) =
      (gllRefWeights p j * ∑ k, (sparseStiffness p i k - sparseStiffness p k i) *
        hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j)) + (gllRefWeights p j * ∑ k, (1 / 2 : ℝ) *
        d κ * gllRefWeights p i * gllRefWeights p k * ‖mesh.nXi κ i k j‖ * (U κ i j -
          U κ k j)) := by simp_rw [sparseSkewFluxX, Finset.sum_add_distrib, mul_add]
  have hSY : gllRefWeights p i * ∑ k, sparseSkewFluxY mesh hEc d κ i j k (U κ i j) (U κ i k) =
      (gllRefWeights p i * ∑ k, (sparseStiffness p j k - sparseStiffness p k j) *
        hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k)) + (gllRefWeights p i * ∑ k, (1 / 2 : ℝ) *
        d κ * gllRefWeights p j * gllRefWeights p k * ‖mesh.nEta κ i j k‖ * (U κ i j -
          U κ i k)) := by simp_rw [sparseSkewFluxY, Finset.sum_add_distrib, mul_add]
  have hSurf : (∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        (hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
          ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) else 0) +
      (∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ else 0) =
      ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [sparseDgsemResidual_def, hVisc, hSX, hSY, mul_add (2 : ℝ),
    mul_left_comm 2 (gllRefWeights p j),
    mul_left_comm 2 (gllRefWeights p i)]; linarith [hX, hY, hEdgeF, hSurf]

theorem sum_sparseDgsemResidual_eq {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (U : K → Fin (p + 1) → Fin (p + 1) → ℝ) (κ : K)
    (hEc_symmX : ∀ i k j, hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) =
      hEc (U κ k j) (U κ i j) (mesh.nXi κ k i j))
    (hEc_symmY : ∀ i j k, hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) =
      hEc (U κ i k) (U κ i j) (mesh.nEta κ i k j))
    (hEc_cons : ∀ i j : Fin (p + 1), ∀ n : EuclideanSpace ℝ (Fin 2),
      hEc (U κ i j) (U κ i j) n = ⟪f (U κ i j), n⟫_ℝ) :
    ∑ i, ∑ j, sparseDgsemResidual mesh f hEc hIf U κ i j =
      ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2)
          (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) := by
  have hsum : ∑ i, ∑ j, (sparseDgsemResidual mesh f hEc hIf U κ i j +
      sparseDgsemGraphViscosity mesh (fun _ ↦ 0) U κ i j) = _ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sparseDgsemResidual_add_graphViscosity_eq_skew mesh f hEc hIf (fun _ ↦ 0) U κ i j
        (fun a b n ↦ hEc_cons a b n)
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [sum_sparseDgsemGraphViscosity_eq_zero, add_zero] at hsum
  have hX : ∑ i, ∑ j, gllRefWeights p j * ∑ k,
      sparseSkewFluxX mesh hEc (fun _ ↦ 0) κ i k j (U κ i j) (U κ k j) = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← Finset.mul_sum, sum_skew_eq_zero _ fun i k ↦ by
        rw [sparseSkewFluxX_skew mesh _ κ i k j _ _
          ((hEc_symmX i k j).trans (by rw [mesh.nXi_symm κ k i j])), neg_neg], mul_zero]
  have hY : ∑ i, ∑ j, gllRefWeights p i * ∑ k,
      sparseSkewFluxY mesh hEc (fun _ ↦ 0) κ i j k (U κ i j) (U κ i k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, sum_skew_eq_zero _ fun j k ↦ by
        rw [sparseSkewFluxY_skew mesh _ κ i j k _ _
          ((hEc_symmY i j k).trans (by rw [mesh.nEta_symm κ i k j])), neg_neg], mul_zero]
  have hrw : ∀ i j e k, (if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
      hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) else 0) =
      if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        hIf (U κ (edgeNode p e k).1 (edgeNode p e k).2) (sparseOuterTrace mesh U κ e k)
          (mesh.faceNormal κ e k) else 0 := fun i j e k ↦ by
    split_ifs with h; · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
    · rfl
  simp_rw [hX, hY, zero_add, hrw, sum_ij_edgeSide_ite_eq] at hsum; exact hsum

theorem sparseEdge_faceJac_sum_le {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (κ : K) (i j : Fin (p + 1)) :
    ∑ e, ∑ k, (if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k else 0) ≤
      mesh.h / mesh.β := by
  rw [sum_edgeSide_ite_eq_four_corners]
  have h0_ne : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; have := mesh.hp; omega
  have ht : ∀ e k, gllRefWeights p k * mesh.faceJac κ e k ≤ mesh.h / (4 * mesh.β) := fun e k ↦
    (mul_le_mul (gllRefWeights_le_two mesh.hp k) (mesh.faceJac_upper κ e k)
      (mesh.faceJac_pos κ e k).le (by norm_num)).trans_eq (by ring)
  have h1 : ∀ a : Fin (p + 1), ∀ e1 e2 k, (if a = 0 then gllRefWeights p k * mesh.faceJac κ e1 k
      else 0) + (if a = Fin.last p then gllRefWeights p k * mesh.faceJac κ e2 k else 0) ≤
      mesh.h / (4 * mesh.β) := fun a e1 e2 k ↦ by
    by_cases ha0 : a = 0
    · subst ha0; simp only [h0_ne, ↓reduceIte, add_zero]; exact ht e1 k
    · by_cases hal : a = Fin.last p
      · subst hal; simp only [ha0, ↓reduceIte, zero_add]; exact ht e2 k
      · simp only [ha0, hal, ↓reduceIte, add_zero]; positivity [mesh.h_pos, mesh.β_pos]
  have hpos : 0 ≤ mesh.h / mesh.β := div_nonneg mesh.h_pos.le mesh.β_pos.le
  linarith [h1 i .left .right j, h1 j .bottom .top i,
    show mesh.h / (4 * mesh.β) + mesh.h / (4 * mesh.β) = (1 / 2 : ℝ) * (mesh.h / mesh.β) by ring]

/-- Exponentially weighted cell average `φ_κ = |κ|⁻¹ ∫_κ exp(-γ ‖x‖) dx` for `L¹` uniqueness. -/
noncomputable def sparseCellExpWeight {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (γ : ℝ) (κ : K) : ℝ :=
  (∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖)) / sparseCellMeasure mesh κ

theorem sparseCellExpWeight_def {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (γ : ℝ) (κ : K) :
    sparseCellExpWeight mesh γ κ =
      (∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖)) / sparseCellMeasure mesh κ := by
  rfl

theorem sparseCellExpWeight_pos {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {γ : ℝ} (hγ : 0 < γ) (κ : K) : 0 < sparseCellExpWeight mesh γ κ := by
  have hint := (integrable_exp_neg_mul_norm hγ).integrableOn (s := mesh.cell κ)
  have hv0 : volume (mesh.cell κ) ≠ 0 := by
    rw [mesh.cell_volume_eq κ, ← sparseCellMeasure_def]
    exact (ENNReal.ofReal_pos.mpr (sparseCellMeasure_pos mesh κ)).ne'
  refine div_pos ((setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint).mpr ?_)
    (sparseCellMeasure_pos mesh κ)
  rw [show Function.support (fun x : Vec2 ↦ Real.exp (-γ * ‖x‖)) = Set.univ from by
    ext x; simp [(Real.exp_pos _).ne'], Set.univ_inter]
  exact pos_iff_ne_zero.mpr hv0

theorem summable_sparseCellMeasure_mul_cellExpWeight {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun κ : K ↦ sparseCellMeasure mesh κ * sparseCellExpWeight mesh γ κ) := by
  have heq : ∀ κ, sparseCellMeasure mesh κ * sparseCellExpWeight mesh γ κ =
      ∫ x in mesh.cell κ, Real.exp (-γ * ‖x‖) := fun κ ↦ by
    rw [sparseCellExpWeight, mul_div_cancel₀ _ (sparseCellMeasure_pos mesh κ).ne']
  simp_rw [heq]; have hint := integrable_exp_neg_mul_norm hγ
  refine summable_of_sum_le (c := ∫ x : Vec2, Real.exp (-γ * ‖x‖))
    (fun κ ↦ setIntegral_nonneg (mesh.cell_measurable κ) fun _ _ ↦ (Real.exp_pos _).le) fun s ↦ ?_
  rw [(integral_biUnion_finset s (fun κ _ ↦ mesh.cell_measurable κ)
    (fun _ _ _ _ hne ↦ mesh.cell_disjoint hne) (fun _ _ ↦ hint.integrableOn)).symm]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)

private lemma sparseCellExpWeight_bounds {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {γ : ℝ} (hγ : 0 < γ) (κ : K) {b : Vec2} {r : ℝ} (hsub : mesh.cell κ ⊆ Metric.ball b r) :
    Real.exp (-γ * (‖b‖ + r)) ≤ sparseCellExpWeight mesh γ κ ∧
      sparseCellExpWeight mesh γ κ ≤ Real.exp (-γ * (‖b‖ - r)) := by
  have hint_f := (integrable_exp_neg_mul_norm hγ).integrableOn (s := mesh.cell κ)
  have hint_c (c : ℝ) : IntegrableOn (fun _ : Vec2 ↦ c) (mesh.cell κ) :=
    integrableOn_const (hs := by rw [mesh.cell_volume_eq κ]; exact ENNReal.ofReal_ne_top)
  have hvol : volume.real (mesh.cell κ) = sparseCellMeasure mesh κ := by
    rw [measureReal_def, mesh.cell_volume_eq κ, ← sparseCellMeasure_def]
    exact ENNReal.toReal_ofReal (sparseCellMeasure_pos mesh κ).le
  refine ⟨?_, ?_⟩
  · have hmono := setIntegral_mono_on (hint_c (Real.exp (-γ * (‖b‖ + r)))) hint_f
      (mesh.cell_measurable κ) fun x hx ↦ Real.exp_le_exp.mpr <| by
        have hd : ‖x - b‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub hx
        have hn : ‖x‖ ≤ ‖b‖ + r := (by rw [add_sub_cancel] : ‖b + (x - b)‖ = ‖x‖) ▸
          (norm_add_le b (x - b)).trans (by linarith)
        exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr hγ.le)
    rw [setIntegral_const, smul_eq_mul, hvol] at hmono
    rw [sparseCellExpWeight, le_div_iff₀ (sparseCellMeasure_pos mesh κ)]; linarith
  · have hmono := setIntegral_mono_on hint_f (hint_c (Real.exp (-γ * (‖b‖ - r))))
      (mesh.cell_measurable κ) fun x hx ↦ Real.exp_le_exp.mpr <| by
        have hd : ‖x - b‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hsub hx
        have htri : ‖b‖ ≤ ‖x‖ + ‖x - b‖ := (by rw [sub_sub_cancel] : ‖x - (x - b)‖ = ‖b‖) ▸
          norm_sub_le x (x - b)
        exact mul_le_mul_of_nonpos_left (by linarith : ‖b‖ - r ≤ ‖x‖) (neg_nonpos.mpr hγ.le)
    rw [setIntegral_const, smul_eq_mul, hvol] at hmono
    rw [sparseCellExpWeight, div_le_iff₀ (sparseCellMeasure_pos mesh κ)]; linarith

theorem abs_sparseCellExpWeight_sub_opp_le {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) {γ : ℝ} (hγ : 0 < γ) (κ : K) (e : EdgeSide) (k : Fin (p + 1)) :
    |sparseCellExpWeight mesh γ κ - sparseCellExpWeight mesh γ (mesh.opp (κ, e, k)).1| ≤
      (Real.exp (3 * γ * mesh.h) - Real.exp (-γ * mesh.h)) * sparseCellExpWeight mesh γ κ := by
  set κ' := (mesh.opp (κ, e, k)).1; set b := mesh.barycenter κ; set h := mesh.h
  have hsub2 : mesh.cell κ ⊆ Metric.ball b (2 * h) :=
    (mesh.cell_subset_ball κ).trans
      (Metric.ball_subset_ball (by dsimp only [h]; linarith [mesh.h_pos]))
  have hopp : mesh.cell κ' ⊆ Metric.ball b (2 * h) := mesh.opp_cell_subset_ball κ e k
  have hlow := (sparseCellExpWeight_bounds mesh hγ κ (mesh.cell_subset_ball κ)).1
  have h2_κ := sparseCellExpWeight_bounds mesh hγ κ hsub2
  have h2_κ' := sparseCellExpWeight_bounds mesh hγ κ' hopp
  have hdiff : |sparseCellExpWeight mesh γ κ - sparseCellExpWeight mesh γ κ'| ≤
      Real.exp (-γ * (‖b‖ - 2 * h)) - Real.exp (-γ * (‖b‖ + 2 * h)) :=
    abs_sub_le_iff.mpr ⟨by linarith [h2_κ.2, h2_κ'.1], by linarith [h2_κ.1, h2_κ'.2]⟩
  have hfac : Real.exp (-γ * (‖b‖ - 2 * h)) - Real.exp (-γ * (‖b‖ + 2 * h)) =
      (Real.exp (3 * γ * h) - Real.exp (-γ * h)) * Real.exp (-γ * (‖b‖ + h)) := by
    rw [show -γ * (‖b‖ - 2 * h) = 3 * γ * h + -γ * (‖b‖ + h) by ring,
      show -γ * (‖b‖ + 2 * h) = -γ * h + -γ * (‖b‖ + h) by ring, Real.exp_add, Real.exp_add]; ring
  have hnn : 0 ≤ Real.exp (3 * γ * h) - Real.exp (-γ * h) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [mesh.h_pos]))
  exact hdiff.trans (hfac ▸ mul_le_mul_of_nonneg_left hlow hnn)

theorem sparse_tsum_opp_face_swap_of_abs {K : Type*} {p : ℕ}
    (mesh : SparseDGSEMMesh K p) (g : K → EdgeSide → Fin (p + 1) → ℝ)
    (hg_sum : Summable (fun κ : K ↦ ∑ e : EdgeSide, ∑ k : Fin (p + 1), |g κ e k|)) :
    ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1), g κ e k =
      ∑' κ : K, ∑ e : EdgeSide, ∑ k : Fin (p + 1),
        g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2 := by
  let gFlat : K × EdgeSide × Fin (p + 1) → ℝ := fun t ↦ g t.1 t.2.1 t.2.2
  have hgAbs : Summable (fun t ↦ |gFlat t|) :=
    summable_of_sum_le (c := ∑' κ, ∑ e, ∑ k, |g κ e k|) (fun _ ↦ abs_nonneg _) fun s ↦ by
      classical
      let sK : Finset K := s.image Prod.fst
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Prod.fst ht, Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_univ _⟩⟩) fun _ _ _ ↦ abs_nonneg _).trans (by
            simp only [gFlat, Finset.sum_product]; exact hg_sum.sum_le_tsum sK fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hgFlat := hgAbs.of_abs; let σ := Function.Involutive.toPerm mesh.opp mesh.opp_involutive
  have tpe : ∀ {f : K × EdgeSide × Fin (p + 1) → ℝ}, Summable f →
      ∑' t, f t = ∑' κ, ∑ e, ∑ k, f (κ, e, k) := fun {f} hf ↦ by
    rw [hf.tsum_prod' (fun _ ↦ Summable.of_finite)]
    exact tsum_congr fun κ ↦ by rw [tsum_fintype, Fintype.sum_prod_type]
  calc ∑' κ, ∑ e, ∑ k, g κ e k = ∑' t, gFlat t := (tpe hgFlat).symm
    _ = ∑' t, (gFlat ∘ σ) t := (Equiv.tsum_eq σ gFlat).symm
    _ = ∑' κ, ∑ e, ∑ k, g (mesh.opp (κ, e, k)).1 (mesh.opp (κ, e, k)).2.1
          (mesh.opp (κ, e, k)).2.2 := tpe ((Equiv.summable_iff σ).mpr hgFlat)

end SparseAlgebra

/-! ### 2. Sparse Fixed-Point Existence and Entropy Engine -/

section SparseCoreEngine

private lemma sparse_continuousOn_sum' {ι α : Type*} [Fintype ι] [TopologicalSpace α]
    {s : Set α} (g : ι → α → ℝ) (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun x ↦ ∑ i, g i x) s := by
  classical
  have h := Finset.sum_induction (s := Finset.univ) g (fun f ↦ ContinuousOn f s)
    (fun _ _ a b ↦ a.add b) continuousOn_const fun i _ ↦ hg i
  rwa [show (∑ i, g i) = fun x ↦ ∑ i, g i x from funext fun x ↦ Finset.sum_apply x _ g] at h

private lemma sparse_continuousOn_hIf_of_mono {f : ℝ → Vec2} {m M L₁ L₂ : ℝ}
    {hIf : ℝ → ℝ → Vec2 → ℝ} (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf)
    {n : Vec2} (hn : ‖n‖ = 1) :
    ContinuousOn (fun x : ℝ × ℝ ↦ hIf x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M) := by
  have hS := hMono.toScalar hn; rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hL : 0 < L₁ + L₂ + 1 := by linarith [hS.nonneg_left, hS.nonneg_right]
  refine ⟨ε / (L₁ + L₂ + 1), div_pos hε hL, fun {y} hy hdist ↦ ?_⟩
  have hd1 : |y.1 - x.1| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |y.2 - x.2| ≤ dist y x := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have htri := (abs_sub_le (hIf y.1 y.2 n) (hIf x.1 y.2 n) (hIf x.1 x.2 n)).trans
    (add_le_add (hS.lip_left hy.1 hx.1 hy.2) (hS.lip_right hx.1 hy.2 hx.2))
  have hlt := (mul_lt_mul_of_pos_right (lt_add_one (L₁ + L₂)) (div_pos hε hL)).trans_eq
    (mul_div_cancel₀ ε hL.ne')
  rw [Real.dist_eq]; nlinarith [dist_nonneg (x := y) (y := x), hS.nonneg_left, hS.nonneg_right]

private lemma sparse_sum_mul_Icc_bounds {ι : Type*} [Fintype ι] (a b : ι → ℝ) {m M : ℝ}
    (h : ∀ t, a t * m ≤ b t ∧ b t ≤ a t * M) :
    (∑ t, a t) * m ≤ ∑ t, b t ∧ ∑ t, b t ≤ (∑ t, a t) * M := by
  simp_rw [Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun t _ ↦ (h t).1, Finset.sum_le_sum fun t _ ↦ (h t).2⟩

private noncomputable def sbeCoeffB {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (dt αIf : ℝ) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  if (i, j) = edgeNode p e k then 2 * dt * αIf * gllRefWeights p k * mesh.faceJac κ e k /
    (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j) else 0

private noncomputable def sbeTermB {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → Vec2) (hIf : ℝ → ℝ → Vec2 → ℝ) (dt αIf : ℝ) (U : DGField K p)
    (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1)) : ℝ :=
  if (i, j) = edgeNode p e k then sbeCoeffB mesh dt αIf κ i j e k * U κ i j -
    (dt * gllRefWeights p k * mesh.faceJac κ e k /
      (gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j)) *
    (hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
      ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) else 0

private noncomputable def sbeDenom {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  1 + (∑ k, if k = i then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nXi κ i k j‖) +
    (∑ k, if k = j then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nEta κ i j k‖) +
    ∑ e, ∑ k, sbeCoeffB mesh dt αIf κ i j e k

private noncomputable def sbeNumer {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ)
    (UPrev U : DGField K p) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  UPrev κ i j +
    (∑ k, if k = i then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
      (gllRefWeights p k) βMin (sparseDiffMatrix p i k) (mesh.nXi κ i k j) (U κ i j) (U κ k j)) +
    (∑ k, if k = j then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
      (gllRefWeights p k) βMin (sparseDiffMatrix p j k) (mesh.nEta κ i j k) (U κ i j) (U κ i k)) +
    ∑ e, ∑ k, sbeTermB mesh f hIf dt αIf U κ i j e k

private noncomputable def sbeStepOp {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (dt : ℝ) (d : K → ℝ) (αIf βMin : ℝ)
    (UPrev U : DGField K p) (κ : K) (i j : Fin (p + 1)) : ℝ :=
  sbeNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / sbeDenom mesh dt d αIf βMin κ i j

private lemma sbeCoeffB_nonneg {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) {dt αIf : ℝ}
    (hdt : 0 < dt) (hα : 0 < αIf) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide)
    (k : Fin (p + 1)) : 0 ≤ sbeCoeffB mesh dt αIf κ i j e k := by
  dsimp only [sbeCoeffB]; split_ifs
  · have := gllRefWeights_pos mesh.hp i; have := gllRefWeights_pos mesh.hp j
    have := gllRefWeights_pos mesh.hp k; have := mesh.faceJac_pos κ e k
    have := sparseCellJac_pos mesh κ i j; positivity
  · exact le_rfl

private lemma sbeDenom_ge_one {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p) {dt : ℝ}
    {d : K → ℝ} {αIf βMin : ℝ} (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf)
    (hβ : 0 < βMin) (κ : K) (i j : Fin (p + 1)) : 1 ≤ sbeDenom mesh dt d αIf βMin κ i j := by
  have hnn : ∀ (idx₀ k : Fin (p + 1)) (n : Vec2), 0 ≤ if k = idx₀ then 0 else
      beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖n‖ := fun _ k _ ↦ by
    split_ifs
    · exact le_rfl
    · rw [beCoeffDir_def]; have := sparseCellJac_pos mesh κ i j
      have := gllRefWeights_pos mesh.hp k; have := hd κ; positivity
  dsimp only [sbeDenom]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn i k (mesh.nXi κ i k j),
    Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ hnn j k (mesh.nEta κ i j k),
    Finset.sum_nonneg (s := Finset.univ) fun e _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ sbeCoeffB_nonneg mesh hdt hα κ i j e k]

private lemma sparseDgsemResidual_sub_metric_id {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) (U : DGField K p) (κ : K) (i j : Fin (p + 1)) :
    sparseDgsemResidual mesh f hEc hIf U κ i j =
      (2 * gllRefWeights p j * ∑ k, sparseStiffness p i k *
          (hEc (U κ i j) (U κ k j) (mesh.nXi κ i k j) - ⟪f (U κ i j), mesh.nXi κ i k j⟫_ℝ) +
        2 * gllRefWeights p i * ∑ k, sparseStiffness p j k *
          (hEc (U κ i j) (U κ i k) (mesh.nEta κ i j k) - ⟪f (U κ i j), mesh.nEta κ i j k⟫_ℝ)) +
      ∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
        (hIf (U κ i j) (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
          ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) else 0 := by
  have hm := congrArg (fun v ↦ 2 * gllRefWeights p i * gllRefWeights p j * ⟪f (U κ i j), v⟫_ℝ)
    (mesh.metric_id κ i j)
  simp only [inner_add_right, inner_zero_right, mul_zero, inner_sum, inner_smul_right,
    mul_add, Finset.mul_sum] at hm
  rw [sparseDgsemResidual_def, mul_add]; congr 1
  have hz : (2 * gllRefWeights p j * ∑ k, sparseStiffness p i k *
        ⟪f (U κ i j), mesh.nXi κ i k j⟫_ℝ) + (2 * gllRefWeights p i * ∑ k, sparseStiffness p j k *
        ⟪f (U κ i j), mesh.nEta κ i j k⟫_ℝ) = 0 := by
    rw [← hm]; simp_rw [Finset.mul_sum, sparseStiffness_eq_weight_mul_diff mesh.hp]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith

private lemma sbeStepOp_fixedPt_iff {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    (f : ℝ → Vec2) (hEc hIf : ℝ → ℝ → Vec2 → ℝ) {m M dt : ℝ} {d : K → ℝ} {αIf βMin : ℝ}
    (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : Vec2, hEc u u n = ⟪f u, n⟫_ℝ)
    (UPrev U : DGField K p) (hU : ∀ κ i j, U κ i j ∈ Set.Icc m M) :
    sbeStepOp mesh f hEc hIf dt d αIf βMin UPrev U = U ↔
      IsSparseBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev U := by
  rw [isSparseBackwardEulerDGSEMSolution_iff, show sbeStepOp mesh f hEc hIf dt d αIf βMin UPrev
      U = U ↔ ∀ κ i j, sbeStepOp mesh f hEc hIf dt d αIf βMin UPrev U κ i j = U κ i j from
    ⟨fun h κ i j ↦ congrFun (congrFun (congrFun h κ) i) j, fun h ↦ funext₃ h⟩]
  refine forall₃_congr fun κ i j ↦ ?_; set J := mesh.jac κ i j; set u := U κ i j
  have hden := lt_of_lt_of_le one_pos (sbeDenom_ge_one mesh hdt hd hα hβ κ i j)
  have hwi := (gllRefWeights_pos mesh.hp i).ne'; have hwj := (gllRefWeights_pos mesh.hp j).ne'
  have hJ_ne : J ≠ 0 := (sparseCellJac_pos mesh κ i j).ne'
  have hDir (wi wj : ℝ) (hwi' : wi ≠ 0) (hwj' : wj ≠ 0) (idx₀ : Fin (p + 1))
      (D : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2) (uS : Fin (p + 1) → ℝ)
      (hwi_e : wi = gllRefWeights p idx₀)
      (hC : hEc (uS idx₀) (uS idx₀) (n idx₀) = ⟪f (uS idx₀), n idx₀⟫_ℝ) :
      (∑ k, if k = idx₀ then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
        ‖n k‖) * uS idx₀ - ∑ k, (if k = idx₀ then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (D k) (n k) (uS idx₀) (uS k)) =
      (dt / (wi * wj * J)) * (2 * wj * ∑ k, (gllRefWeights p idx₀ * D k) *
          (hEc (uS idx₀) (uS k) (n k) - ⟪f (uS idx₀), n k⟫_ℝ) +
        d κ * wi * wj * ∑ k, gllRefWeights p k / 2 * ‖n k‖ * (uS idx₀ - uS k)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    have h1 : ∑ k, ((if k = idx₀ then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
        ‖n k‖) * uS idx₀ - if k = idx₀ then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (D k) (n k) (uS idx₀) (uS k)) =
        (dt / J) * ∑ k, (2 * D k * (hEc (uS idx₀) (uS k) (n k) - ⟪f (uS idx₀), n k⟫_ℝ) +
          (gllRefWeights p k * d κ * ‖n k‖ / 2) * (uS idx₀ - uS k)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [beTermDir_apply]; split_ifs with hk <;> [simp [hk, hC]; ring]
    rw [h1, show (dt / J) = (dt / (wi * wj * J)) * (wi * wj) by field_simp [hwi', hwj', hJ_ne],
      mul_assoc, Finset.mul_sum]; congr 1; simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by (try rw [← hwi_e]); ring
  have hX := hDir (gllRefWeights p i) (gllRefWeights p j) hwi hwj i (sparseDiffMatrix p i)
    (mesh.nXi κ i · j) (U κ · j) rfl (hEc_cons u (hU κ i j) _)
  have hY := hDir (gllRefWeights p j) (gllRefWeights p i) hwj hwi j (sparseDiffMatrix p j)
    (mesh.nEta κ i j) (U κ i) rfl (hEc_cons u (hU κ i j) _)
  rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hY
  have hB : (∑ e, ∑ k, sbeCoeffB mesh dt αIf κ i j e k) * u -
      ∑ e, ∑ k, sbeTermB mesh f hIf dt αIf U κ i j e k =
      (dt / (gllRefWeights p i * gllRefWeights p j * J)) * ∑ e, ∑ k,
        if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          (hIf u (sparseOuterTrace mesh U κ e k) (mesh.faceNormal κ e k) -
            ⟪f u, mesh.faceNormal κ e k⟫_ℝ) else 0 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [sbeTermB, sbeCoeffB]; split_ifs <;> [ring; simp]
  have hDiff : sbeDenom mesh dt d αIf βMin κ i j * u -
      sbeNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j =
      (dt / (gllRefWeights p i * gllRefWeights p j * J)) *
        (gllRefWeights p i * gllRefWeights p j * J * ((u - UPrev κ i j) / dt) +
          sparseDgsemResidual mesh f hEc hIf U κ i j +
          sparseDgsemGraphViscosity mesh d U κ i j) := by
    rw [show sbeDenom mesh dt d αIf βMin κ i j * u -
        sbeNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j = (u - UPrev κ i j) +
        ((∑ k, if k = i then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
          ‖mesh.nXi κ i k j‖) * u - ∑ k, if k = i then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (sparseDiffMatrix p i k) (mesh.nXi κ i k j) u (U κ k j)) +
        ((∑ k, if k = j then 0 else beCoeffDir dt J (d κ) (gllRefWeights p k) βMin
          ‖mesh.nEta κ i j k‖) * u - ∑ k, if k = j then 0 else beTermDir f hEc dt J (d κ)
          (gllRefWeights p k) βMin (sparseDiffMatrix p j k) (mesh.nEta κ i j k) u (U κ i k)) +
        ((∑ e, ∑ k, sbeCoeffB mesh dt αIf κ i j e k) * u -
          ∑ e, ∑ k, sbeTermB mesh f hIf dt αIf U κ i j e k) by
        dsimp only [sbeDenom, sbeNumer, u, J]; ring, hX, hY, hB]
    conv_lhs => rw [show u - UPrev κ i j = (dt / (gllRefWeights p i * gllRefWeights p j * J)) *
      (gllRefWeights p i * gllRefWeights p j * J * ((u - UPrev κ i j) / dt)) by
      field_simp [hdt.ne', hwi, hwj, hJ_ne]]
    rw [← mul_add, ← mul_add, ← mul_add]; congr 1
    rw [sparseDgsemResidual_sub_metric_id, sparseDgsemGraphViscosity_def]
    simp_rw [← sparseStiffness_eq_weight_mul_diff mesh.hp]
    have hG : (d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, gllRefWeights p k / 2 *
          ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j)) + (d κ * gllRefWeights p j * gllRefWeights p i *
          ∑ k, gllRefWeights p k / 2 * ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) =
        d κ * gllRefWeights p i * gllRefWeights p j * ∑ k, (gllRefWeights p k / 2 *
          ‖mesh.nXi κ i k j‖ * (U κ i j - U κ k j) + gllRefWeights p k / 2 *
          ‖mesh.nEta κ i j k‖ * (U κ i j - U κ i k)) := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [u, J] at *; linarith [hG]
  rw [sbeStepOp, div_eq_iff hden.ne', eq_comm, ← sub_eq_zero, mul_comm u, hDiff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (div_ne_zero hdt.ne' (mul_ne_zero (mul_ne_zero hwi hwj) hJ_ne)),
    fun h ↦ Or.inr h⟩

private lemma sbeStepOp_continuousOn {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → Vec2} {hEc hIf : ℝ → ℝ → Vec2 → ℝ} {m M L₁ L₂ dt : ℝ} {d : K → ℝ} {αIf βMin : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc m M))
    (hEc_cont : ∀ n : Vec2,
      ContinuousOn (fun x : ℝ × ℝ ↦ hEc x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M))
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (UPrev : DGField K p) :
    ContinuousOn (fun (x : (K × Fin (p + 1) × Fin (p + 1)) → ℝ)
        (t : K × Fin (p + 1) × Fin (p + 1)) ↦
      sbeStepOp mesh f hEc hIf dt d αIf βMin UPrev (fun κ i j ↦ x (κ, i, j)) t.1 t.2.1 t.2.2)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M) := by
  let ι := K × Fin (p + 1) × Fin (p + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  refine continuousOn_pi.mpr fun ⟨κ, i, j⟩ ↦ ContinuousOn.div_const ?_ _
  have hc : ∀ a, ContinuousOn (fun x : ι → ℝ ↦ x a) box := fun a ↦ (continuous_apply a).continuousOn
  have hm : ∀ a x, x ∈ box → x a ∈ Set.Icc m M := fun a x hx ↦ hx a (Set.mem_univ a)
  have hcf : ∀ a n, ContinuousOn (fun x : ι → ℝ ↦ ⟪f (x a), n⟫_ℝ) box := fun a n ↦
    (hf_cont.comp (hc a) fun x hx ↦ hm a x hx).inner (𝕜 := ℝ) continuousOn_const
  have hc_dir : ∀ {idx₀ k : Fin (p + 1)} (D : ℝ) (n : Vec2) (a b : ι),
      ContinuousOn (fun x ↦ if k = idx₀ then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
        (gllRefWeights p k) βMin D n (x a) (x b)) box := fun {idx₀ k} D n a b ↦ by
    by_cases hk : k = idx₀; · simpa [hk] using continuousOn_const
    simp only [hk, ↓reduceIte, beTermDir_apply]
    exact (continuousOn_const.mul (hc a)).sub (continuousOn_const.mul ((continuousOn_const.mul
      (((hEc_cont n).comp ((hc a).prodMk (hc b)) fun x hx ↦ ⟨hm a x hx, hm b x hx⟩).sub
        (hcf a n))).add (continuousOn_const.mul ((hc a).sub (hc b)))))
  refine ((continuousOn_const.add (sparse_continuousOn_sum' _ fun k ↦
    hc_dir (sparseDiffMatrix p i k) (mesh.nXi κ i k j) (κ, i, j) (κ, k, j))).add
    (sparse_continuousOn_sum' _ fun k ↦ hc_dir (sparseDiffMatrix p j k) (mesh.nEta κ i j k)
      (κ, i, j) (κ, i, k))).add (sparse_continuousOn_sum' _ fun e ↦
        sparse_continuousOn_sum' _ fun k ↦ ?_)
  by_cases hbp : (i, j) = edgeNode p e k; swap; · simpa [sbeTermB, hbp] using continuousOn_const
  simp only [sbeTermB, ite_eq_left_iff.mpr fun h ↦ absurd hbp h, sparseOuterTrace_def]
  let opp : ι := ((mesh.opp (κ, e, k)).1,
    edgeNode p (mesh.opp (κ, e, k)).2.1 (mesh.opp (κ, e, k)).2.2)
  exact (continuousOn_const.mul (hc (κ, i, j))).sub (continuousOn_const.mul
    (((sparse_continuousOn_hIf_of_mono hMono (mesh.faceNormal_norm κ e k)).comp
      ((hc (κ, i, j)).prodMk (hc opp)) fun x hx ↦ ⟨hm (κ, i, j) x hx, hm opp x hx⟩).sub
        (hcf (κ, i, j) _)))

private lemma sbeTermB_eq_threePointStep {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → Vec2} {hIf : ℝ → ℝ → Vec2 → ℝ} {dt αIf : ℝ} (hdt : 0 < dt) (hα : 0 < αIf)
    (U : DGField K p) (κ : K) (i j : Fin (p + 1)) (e : EdgeSide) (k : Fin (p + 1))
    (hIf_cons : hIf (U κ i j) (U κ i j) (mesh.faceNormal κ e k) =
      ⟪f (U κ i j), mesh.faceNormal κ e k⟫_ℝ) :
    sbeTermB mesh f hIf dt αIf U κ i j e k = sbeCoeffB mesh dt αIf κ i j e k *
      threePointStep hIf (U κ i j) (U κ i j) (sparseOuterTrace mesh U κ e k)
        (mesh.faceNormal κ e k) αIf := by
  dsimp only [sbeTermB, sbeCoeffB]; split_ifs
  · rw [threePointStep_apply, hIf_cons]
    field_simp [hdt.ne', hα.ne', (gllRefWeights_pos mesh.hp i).ne',
      (gllRefWeights_pos mesh.hp j).ne', (gllRefWeights_pos mesh.hp k).ne',
      (sparseCellJac_pos mesh κ i j).ne', (mesh.faceJac_pos κ e k).ne']
  · rw [zero_mul]

theorem exists_sparseBackwardEuler_gen {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} {hEc hIf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {m M L₁ L₂ dt αIf βMin : ℝ} {d : K → ℝ}
    (hmM : m ≤ M) (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hf_cont : ContinuousOn f (Set.Icc m M))
    (hEc_cont : ∀ n : EuclideanSpace ℝ (Fin 2),
      ContinuousOn (fun x : ℝ × ℝ ↦ hEc x.1 x.2 n) (Set.Icc m M ×ˢ Set.Icc m M))
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hCFL_if : L₁ + L₂ ≤ 2 * αIf)
    (hTwoPt : ∀ (κ : K) (J ωk D : ℝ) (n : EuclideanSpace ℝ (Fin 2)),
      0 < J → 0 < ωk → n ≠ 0 → |D| ≤ sparseMaxOffDiagDiffRatio p * ωk →
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J (d κ) ωk βMin ‖n‖ ∧
          uStar ∈ Set.Icc m M ∧
          a * uL + b * uStar = beTermDir f hEc dt J (d κ) ωk βMin D n uL uR)
    {UPrev : K → Fin (p + 1) → Fin (p + 1) → ℝ} (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M) :
    ∃ UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ,
      (∀ κ i j, UNext κ i j ∈ Set.Icc m M) ∧
        IsSparseBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext := by
  let ι := K × Fin (p + 1) × Fin (p + 1)
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m M
  let F : (ι → ℝ) → (ι → ℝ) := fun x t ↦
    sbeStepOp mesh f hEc hIf dt d αIf βMin UPrev (fun κ i j ↦ x (κ, i, j)) t.1 t.2.1 t.2.2
  have hMaps : Set.MapsTo F box box := fun x hx ⟨κ, i, j⟩ _ ↦ by
    have hxm : ∀ κ' i' j', x (κ', i', j') ∈ Set.Icc m M := fun κ' i' j' ↦ hx _ (Set.mem_univ _)
    let U : DGField K p := fun κ' i' j' ↦ x (κ', i', j')
    have hDir : ∀ (idx₀ : Fin (p + 1)) (D uR : Fin (p + 1) → ℝ) (n : Fin (p + 1) → Vec2),
        (∀ k ≠ idx₀, |D k| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p k) → (∀ k, n k ≠ 0) →
        (∀ k, uR k ∈ Set.Icc m M) → (∑ k, if k = idx₀ then 0 else beCoeffDir dt (mesh.jac κ i j)
          (d κ) (gllRefWeights p k) βMin ‖n k‖) * m ≤ (∑ k, if k = idx₀ then 0 else beTermDir f hEc
          dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin (D k) (n k) (U κ i j) (uR k)) ∧
        (∑ k, if k = idx₀ then 0 else beTermDir f hEc dt (mesh.jac κ i j) (d κ)
          (gllRefWeights p k) βMin (D k) (n k) (U κ i j) (uR k)) ≤ (∑ k, if k = idx₀ then 0 else
          beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖n k‖) * M :=
      fun idx₀ D uR n hD hn huR ↦ sparse_sum_mul_Icc_bounds _ _ fun k ↦ by
        by_cases hk : k = idx₀; · simp [hk]
        simp only [hk, ↓reduceIte]
        obtain ⟨a, b, uStar, ha, hb, hab, huS, hEq⟩ := hTwoPt κ (mesh.jac κ i j)
          (gllRefWeights p k) (D k) (n k) (sparseCellJac_pos mesh κ i j)
          (gllRefWeights_pos mesh.hp k) (hn k) (hD k hk) (U κ i j) (hxm κ i j) (uR k) (huR k)
        rw [← hab, ← hEq]
        exact ⟨by nlinarith [(hxm κ i j).1, huS.1], by nlinarith [(hxm κ i j).2, huS.2]⟩
    have sX := hDir i (sparseDiffMatrix p i) (U κ · j) (mesh.nXi κ i · j)
      (fun _ hk ↦ div_sparseMaxOffDiagDiffRatio_mul mesh.hp i _ hk.symm)
      (fun k ↦ norm_pos_iff.mp (mesh.nXi_pos κ i k j)) (fun k ↦ hxm κ k j)
    have sY := hDir j (sparseDiffMatrix p j) (U κ i) (mesh.nEta κ i j)
      (fun _ hk ↦ div_sparseMaxOffDiagDiffRatio_mul mesh.hp j _ hk.symm)
      (fun k ↦ norm_pos_iff.mp (mesh.nEta_pos κ i j k)) (fun k ↦ hxm κ i k)
    have sB := sparse_sum_mul_Icc_bounds
      (fun ek : EdgeSide × Fin (p + 1) ↦ sbeCoeffB mesh dt αIf κ i j ek.1 ek.2)
      (fun ek ↦ sbeTermB mesh f hIf dt αIf U κ i j ek.1 ek.2) fun ⟨e, k⟩ ↦ by
        rw [sbeTermB_eq_threePointStep mesh hdt hα U κ i j e k
          (((isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono).2.2.1 _ (hxm κ i j) _
            (mesh.faceNormal_norm κ e k))]
        by_cases hbp : (i, j) = edgeNode p e k
        · have hs := threePointStep_mem_Icc (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα
            hCFL_if (hxm κ i j) (hxm κ i j) (sparseOuterTrace_mem_Icc mesh hxm κ e k)
          have hcb := sbeCoeffB_nonneg mesh hdt hα κ i j e k
          exact ⟨mul_le_mul_of_nonneg_left hs.1 hcb, mul_le_mul_of_nonneg_left hs.2 hcb⟩
        · simp [sbeCoeffB, hbp]
    simp only [Fintype.sum_prod_type] at sB
    have hden := lt_of_lt_of_le one_pos (sbeDenom_ge_one mesh hdt hd hα hβ κ i j)
    change m ≤ sbeNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / _ ∧
      sbeNumer mesh f hEc hIf dt d αIf βMin UPrev U κ i j / _ ≤ M
    dsimp only [sbeDenom, sbeNumer] at *
    exact ⟨(le_div_iff₀ hden).mpr (by linarith [(hUPrev κ i j).1]),
      (div_le_iff₀ hden).mpr (by linarith [(hUPrev κ i j).2])⟩
  obtain ⟨x, hx_box, hx_fix⟩ := FixedPoint.exists_fixedPt_pi_Icc hmM
    (sbeStepOp_continuousOn mesh hf_cont hEc_cont hMono UPrev) hMaps
  exact ⟨fun κ i j ↦ x (κ, i, j), fun κ i j ↦ hx_box (κ, i, j) (Set.mem_univ _),
    (sbeStepOp_fixedPt_iff mesh f hEc hIf hdt hd hα hβ hEc_cons UPrev
      (fun κ i j ↦ x (κ, i, j)) (fun κ i j ↦ hx_box (κ, i, j) (Set.mem_univ _))).mp
      (funext₃ fun κ i j ↦ congrFun hx_fix (κ, i, j))⟩

private lemma sparse_convexOn_be_combine {ιX ιY ιB : Type*} [Fintype ιX] [Fintype ιY] [Fintype ιB]
    {m M : ℝ} {η : ℝ → ℝ} (hη : ConvexOn ℝ (Set.Icc m M) η) {u0 u denom : ℝ}
    (hu0 : u0 ∈ Set.Icc m M) (hu : u ∈ Set.Icc m M) (hden : 0 < denom)
    {aX bX uX : ιX → ℝ} {aY bY uY : ιY → ℝ} {cB uB : ιB → ℝ}
    (haX : ∀ i, 0 ≤ aX i) (hbX : ∀ i, 0 ≤ bX i) (huX : ∀ i, uX i ∈ Set.Icc m M)
    (haY : ∀ i, 0 ≤ aY i) (hbY : ∀ i, 0 ≤ bY i) (huY : ∀ i, uY i ∈ Set.Icc m M)
    (hcB : ∀ i, 0 ≤ cB i) (huB : ∀ i, uB i ∈ Set.Icc m M)
    (hDen : denom = 1 + (∑ i, (aX i + bX i)) + (∑ i, (aY i + bY i)) + ∑ i, cB i)
    (hNum : denom * u = u0 + (∑ i, (aX i * u + bX i * uX i)) +
      (∑ i, (aY i * u + bY i * uY i)) + ∑ i, cB i * uB i) :
    η u - η u0 ≤ (∑ i, (aX i * η u + bX i * η (uX i) - (aX i + bX i) * η u)) +
      (∑ i, (aY i * η u + bY i * η (uY i) - (aY i + bY i) * η u)) +
      ∑ i, cB i * (η (uB i) - η u) := by
  let w : Bool ⊕ ιX ⊕ ιY ⊕ ιB → ℝ
    | .inl false => 1 | .inl true => (∑ i, aX i) + ∑ i, aY i
    | .inr (.inl i) => bX i | .inr (.inr (.inl i)) => bY i | .inr (.inr (.inr i)) => cB i
  let z : Bool ⊕ ιX ⊕ ιY ⊕ ιB → ℝ
    | .inl false => u0 | .inl true => u
    | .inr (.inl i) => uX i | .inr (.inr (.inl i)) => uY i | .inr (.inr (.inr i)) => uB i
  have hw_sum : ∑ t, w t = denom := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, hDen, Finset.sum_add_distrib]; ring
  have hwz_sum : ∑ t, w t * z t = denom * u := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, z, hNum, Finset.sum_add_distrib,
      ← Finset.sum_mul]; ring
  have hJen : denom * η ((∑ t, w t * z t) / denom) ≤ ∑ t, w t * η (z t) := by
    let hw_nn : ∀ t : Bool ⊕ ιX ⊕ ιY ⊕ ιB, 0 ≤ w t := fun
      | .inl false => zero_le_one
      | .inl true => add_nonneg (Finset.sum_nonneg fun i _ ↦ haX i)
          (Finset.sum_nonneg fun i _ ↦ haY i)
      | .inr (.inl x) => hbX x | .inr (.inr (.inl y)) => hbY y | .inr (.inr (.inr b')) => hcB b'
    let hz_mem : ∀ t : Bool ⊕ ιX ⊕ ιY ⊕ ιB, z t ∈ Set.Icc m M := fun
      | .inl false => hu0 | .inl true => hu
      | .inr (.inl x) => huX x | .inr (.inr (.inl y)) => huY y | .inr (.inr (.inr b')) => huB b'
    have hmap := hη.map_sum_le (t := Finset.univ)
      (fun t _ ↦ div_nonneg (hw_nn t) hden.le)
      (by rw [← Finset.sum_div, hw_sum, div_self hden.ne'])
      (fun t _ ↦ hz_mem t)
    simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div] at hmap
    exact (mul_le_mul_of_nonneg_left hmap hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
  rw [hwz_sum, mul_div_cancel_left₀ _ hden.ne'] at hJen
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, z, hDen, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_mul, mul_sub] at hJen ⊢
  linarith [hJen]

theorem sparseBackwardEuler_entropy_gen {K : Type*} {p : ℕ} (mesh : SparseDGSEMMesh K p)
    {f q : ℝ → EuclideanSpace ℝ (Fin 2)}
    {hEc hIf Q qEc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {η : ℝ → ℝ}
    {m M L₁ L₂ dt αIf βMin : ℝ} {d : K → ℝ}
    (hdt : 0 < dt) (hd : ∀ κ, 0 ≤ d κ) (hα : 0 < αIf) (hβ : 0 < βMin)
    (hEc_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), hEc u u n = ⟪f u, n⟫_ℝ)
    (hMono : IsMonotoneInterfaceFlux f m M L₁ L₂ hIf) (hCFL_if : L₁ + L₂ ≤ 2 * αIf)
    (hη_conv : ConvexOn ℝ (Set.Icc m M) η)
    (hq_symm : ∀ a b : ℝ, ∀ n : EuclideanSpace ℝ (Fin 2), qEc a b n = qEc b a n)
    (hq_cons : ∀ u ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2), qEc u u n = ⟪q u, n⟫_ℝ)
    (hTwoPt_ent : ∀ (κ : K) (J ωk D : ℝ) (n : EuclideanSpace ℝ (Fin 2)),
      0 < J → 0 < ωk → n ≠ 0 → |D| ≤ sparseMaxOffDiagDiffRatio p * ωk →
      ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M,
        ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = beCoeffDir dt J (d κ) ωk βMin ‖n‖ ∧
          uStar ∈ Set.Icc m M ∧
          a * uL + b * uStar = beTermDir f hEc dt J (d κ) ωk βMin D n uL uR ∧
          a * η uL + b * η uStar - beCoeffDir dt J (d κ) ωk βMin ‖n‖ * η uL ≤
            (dt / J) * ((ωk * d κ * ‖n‖ / 2) * (η uR - η uL) -
              2 * D * (qEc uL uR n - ⟪q uL, n⟫_ℝ)))
    (hBdry_ent : ∀ uL ∈ Set.Icc m M, ∀ uR ∈ Set.Icc m M, ∀ n : EuclideanSpace ℝ (Fin 2),
      ‖n‖ = 1 →
      η (threePointStep hIf uL uL uR n αIf) ≤ η uL - (Q uL uR n - ⟪q uL, n⟫_ℝ) / (2 * αIf))
    {UPrev UNext : K → Fin (p + 1) → Fin (p + 1) → ℝ}
    (hUPrev : ∀ κ i j, UPrev κ i j ∈ Set.Icc m M)
    (hUNext : ∀ κ i j, UNext κ i j ∈ Set.Icc m M)
    (hSol : IsSparseBackwardEulerDGSEMSolution mesh f hEc hIf dt d UPrev UNext) (κ : K) :
    sparseCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) ≤
      sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j)) - (dt / sparseCellMeasure mesh κ) *
        ∑ e : EdgeSide, ∑ k : Fin (p + 1), gllRefWeights p k * mesh.faceJac κ e k *
          Q (UNext κ (edgeNode p e k).1 (edgeNode p e k).2)
            (sparseOuterTrace mesh UNext κ e k) (mesh.faceNormal κ e k) := by
  have hFix := (sbeStepOp_fixedPt_iff mesh f hEc hIf hdt hd hα hβ hEc_cons UPrev UNext hUNext).mpr
    hSol
  have hIf_cons := ((isMonotoneInterfaceFlux_iff f m M L₁ L₂ hIf).mp hMono).2.2.1
  let uO := sparseOuterTrace mesh UNext κ; let nB := mesh.faceNormal κ
  have huO : ∀ e k, uO e k ∈ Set.Icc m M := fun e k ↦ sparseOuterTrace_mem_Icc mesh hUNext κ e k
  have hNode (i j : Fin (p + 1)) : gllRefWeights p i * gllRefWeights p j * mesh.jac κ i j *
      ((η (UNext κ i j) - η (UPrev κ i j)) / dt) ≤ (gllRefWeights p j * ∑ k,
        (d κ * gllRefWeights p i * gllRefWeights p k / 2) * ‖mesh.nXi κ i k j‖ *
          (η (UNext κ k j) - η (UNext κ i j)) + gllRefWeights p i * ∑ k,
        (d κ * gllRefWeights p j * gllRefWeights p k / 2) * ‖mesh.nEta κ i j k‖ *
          (η (UNext κ i k) - η (UNext κ i j))) -
        sparseDgsemResidual mesh q qEc Q UNext κ i j := by
    let u := UNext κ i j; let J := mesh.jac κ i j
    have hJpos := sparseCellJac_pos mesh κ i j; have hJ_ne : J ≠ 0 := hJpos.ne'
    have hwi := gllRefWeights_pos mesh.hp i; have hwj := gllRefWeights_pos mesh.hp j
    have hDiag : ∀ (idx₀ k : Fin (p + 1)) (D uR : ℝ) (n : Vec2),
        (k ≠ idx₀ → |D| ≤ sparseMaxOffDiagDiffRatio p * gllRefWeights p k) → n ≠ 0 →
        uR ∈ Set.Icc m M → (k = idx₀ → uR = u) →
        ∃ a b uStar : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = (if k = idx₀ then 0 else
            beCoeffDir dt J (d κ) (gllRefWeights p k) βMin ‖n‖) ∧ uStar ∈ Set.Icc m M ∧
          a * u + b * uStar = (if k = idx₀ then 0 else
            beTermDir f hEc dt J (d κ) (gllRefWeights p k) βMin D n u uR) ∧
          a * η u + b * η uStar - (if k = idx₀ then 0 else
            beCoeffDir dt J (d κ) (gllRefWeights p k) βMin ‖n‖) * η u ≤ (dt / J) *
              ((gllRefWeights p k * d κ * ‖n‖ / 2) * (η uR - η u) -
                2 * D * (qEc u uR n - ⟪q u, n⟫_ℝ)) := fun idx₀ k D uR n hD hn huR hdiag ↦ by
      by_cases hk : k = idx₀
      · subst hk; exact ⟨0, 0, u, le_rfl, le_rfl, by simp, hUNext κ i j, by simp,
          by rw [hdiag rfl, hq_cons u (hUNext κ i j) n]; simp⟩
      · simpa [hk] using hTwoPt_ent κ J (gllRefWeights p k) D n hJpos
          (gllRefWeights_pos mesh.hp k) hn (hD hk) u (hUNext κ i j) uR huR
    choose aX bX uX haX hbX habX huX hEqX hEntX using fun k ↦ hDiag i k (sparseDiffMatrix p i k)
      (UNext κ k j) (mesh.nXi κ i k j) (fun hk ↦ div_sparseMaxOffDiagDiffRatio_mul mesh.hp i k
        hk.symm) (norm_pos_iff.mp (mesh.nXi_pos κ i k j)) (hUNext κ k j) (fun hk ↦ by subst hk; rfl)
    choose aY bY uY haY hbY habY huY hEqY hEntY using fun k ↦ hDiag j k (sparseDiffMatrix p j k)
      (UNext κ i k) (mesh.nEta κ i j k) (fun hk ↦ div_sparseMaxOffDiagDiffRatio_mul mesh.hp j k
        hk.symm) (norm_pos_iff.mp (mesh.nEta_pos κ i j k)) (hUNext κ i k)
          (fun hk ↦ by subst hk; rfl)
    let uB (ek : EdgeSide × Fin (p + 1)) := if (i, j) = edgeNode p ek.1 ek.2 then
      threePointStep hIf u u (uO ek.1 ek.2) (nB ek.1 ek.2) αIf else u
    have huB : ∀ ek, uB ek ∈ Set.Icc m M := fun ⟨e, k⟩ ↦ by
      dsimp only [uB]; split_ifs
      exacts [threePointStep_mem_Icc (hMono.toScalar (mesh.faceNormal_norm κ e k)) hα hCFL_if
        (hUNext κ i j) (hUNext κ i j) (huO e k), hUNext κ i j]
    have hden := lt_of_lt_of_le one_pos (sbeDenom_ge_one mesh hdt hd hα hβ κ i j)
    have hComb := sparse_convexOn_be_combine hη_conv (hUPrev κ i j) (hUNext κ i j) hden
      haX hbX huX haY hbY huY (fun ek ↦ sbeCoeffB_nonneg mesh hdt hα κ i j ek.1 ek.2) huB
      (by simp only [Fintype.sum_prod_type]; dsimp only [sbeDenom]
          rw [show (∑ x : Fin (p + 1), (aX x + bX x)) = ∑ k, if k = i then 0 else
              beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nXi κ i k j‖
            from Finset.sum_congr rfl fun k _ ↦ habX k]
          rw [show (∑ x : Fin (p + 1), (aY x + bY x)) = ∑ k, if k = j then 0 else
              beCoeffDir dt (mesh.jac κ i j) (d κ) (gllRefWeights p k) βMin ‖mesh.nEta κ i j k‖
            from Finset.sum_congr rfl fun k _ ↦ habY k])
      (by simp only [Fintype.sum_prod_type]
          have hfx := congrFun (congrFun (congrFun hFix κ) i) j
          rw [sbeStepOp, div_eq_iff hden.ne', mul_comm] at hfx
          rw [← hfx]; dsimp only [sbeNumer]
          congr 1
          · congr 1
            · congr 1
              exact Finset.sum_congr rfl fun k _ ↦ (hEqX k).symm
            · exact Finset.sum_congr rfl fun k _ ↦ (hEqY k).symm
          · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sbeTermB_eq_threePointStep mesh hdt hα UNext κ i j e k
              (hIf_cons _ (hUNext κ i j) _ (mesh.faceNormal_norm κ e k))]
            dsimp only [uB]; split_ifs with hbp <;> [rfl; simp [sbeCoeffB, hbp]])
    have hB_ent : (gllRefWeights p i * gllRefWeights p j * J / dt) *
          ∑ ek : EdgeSide × Fin (p + 1), sbeCoeffB mesh dt αIf κ i j ek.1 ek.2 *
            (η (uB ek) - η u) ≤
        -(∑ e, ∑ k, if (i, j) = edgeNode p e k then gllRefWeights p k * mesh.faceJac κ e k *
          (Q u (uO e k) (nB e k) - ⟪q u, nB e k⟫_ℝ) else 0) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [uB, sbeCoeffB]; split_ifs with hbp; swap; · simp
      rw [← mul_assoc]; have hwk := gllRefWeights_pos mesh.hp k; have hfJ := mesh.faceJac_pos κ e k
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hBdry_ent u (hUNext κ i j) (uO e k)
        (huO e k) (nB e k) (mesh.faceNormal_norm κ e k)) (η u)) (by positivity)).trans_eq
        (by field_simp [hdt.ne', hα.ne', hwi.ne', hwj.ne', hJ_ne, hwk.ne', hfJ.ne']; ring)
    have hScale := mul_le_mul_of_nonneg_left (hComb.trans (add_le_add (add_le_add
      (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ habX k ▸ hEntX k)
      (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ habY k ▸ hEntY k)) le_rfl))
      (by positivity : 0 < gllRefWeights p i * gllRefWeights p j * J / dt).le
    rw [mul_add, mul_add] at hScale
    have hSc (idx₀ : Fin (p + 1)) (wj : ℝ) (n : Fin (p + 1) → Vec2) (v : Fin (p + 1) → ℝ) :
        (gllRefWeights p idx₀ * wj * J / dt) * ∑ k, (dt / J) *
            ((gllRefWeights p k * d κ * ‖n k‖ / 2) * (η (v k) - η u) -
              2 * sparseDiffMatrix p idx₀ k * (qEc u (v k) (n k) - ⟪q u, n k⟫_ℝ)) =
          wj * ∑ k, (d κ * gllRefWeights p idx₀ * gllRefWeights p k / 2) * ‖n k‖ *
            (η (v k) - η u) - 2 * wj * ∑ k, sparseStiffness p idx₀ k *
              (qEc u (v k) (n k) - ⟪q u, n k⟫_ℝ) := by
      simp_rw [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sparseStiffness_eq_weight_mul_diff mesh.hp]; field_simp [hdt.ne', hJ_ne]
    have hSX := hSc i (gllRefWeights p j) (mesh.nXi κ i · j) (UNext κ · j)
    have hSY := hSc j (gllRefWeights p i) (mesh.nEta κ i j) (UNext κ i)
    rw [mul_comm (gllRefWeights p j) (gllRefWeights p i)] at hSY
    have hRes_ij := sparseDgsemResidual_sub_metric_id mesh q qEc Q UNext κ i j
    rw [show (gllRefWeights p i * gllRefWeights p j * J / dt) * (η u - η (UPrev κ i j)) =
      gllRefWeights p i * gllRefWeights p j * J * ((η u - η (UPrev κ i j)) / dt) by
      field_simp [hdt.ne'], hSX, hSY] at hScale
    dsimp only [u, uO, nB, J] at *; linarith [hScale, hB_ent, hRes_ij]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hNode i j
  rw [sum_weights_jac_sub_div_dt_sparse mesh κ dt (fun κ' i j ↦ η (UNext κ' i j))
    (fun κ' i j ↦ η (UPrev κ' i j))] at hSum
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hSum
  have hGV0 : (∑ i, ∑ j, gllRefWeights p j * ∑ k, (d κ * gllRefWeights p i * gllRefWeights p k /
        2) * ‖mesh.nXi κ i k j‖ * (η (UNext κ k j) - η (UNext κ i j))) +
      (∑ i, ∑ j, gllRefWeights p i * ∑ k, (d κ * gllRefWeights p j * gllRefWeights p k / 2) *
        ‖mesh.nEta κ i j k‖ * (η (UNext κ i k) - η (UNext κ i j))) = 0 := by
    have hgv := congrArg ((1 / 2 : ℝ) * ·)
      (sum_sparseGraphViscosity_skew_diff_eq_zero mesh d (fun i j ↦ η (UNext κ i j)) κ)
    rw [mul_zero] at hgv; rw [← hgv]; simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hRes_q := sum_sparseDgsemResidual_eq mesh q qEc Q UNext κ
    (fun i k j ↦ by rw [mesh.nXi_symm κ i k j, hq_symm])
    (fun i j k ↦ by rw [mesh.nEta_symm κ i j k, hq_symm]) (fun _ _ n ↦ hq_cons _ (hUNext κ _ _) n)
  have hK := sparseCellMeasure_pos mesh κ
  have hmul := mul_le_mul_of_nonneg_left (show (sparseCellMeasure mesh κ / dt) *
      (sparseCellAverage mesh κ (fun κ' i j ↦ η (UNext κ' i j)) -
        sparseCellAverage mesh κ (fun κ' i j ↦ η (UPrev κ' i j))) ≤
      -(∑ e, ∑ k, gllRefWeights p k * mesh.faceJac κ e k * Q (UNext κ (edgeNode p e k).1
        (edgeNode p e k).2) (uO e k) (nB e k)) by linarith) (div_nonneg hdt.le hK.le)
  rw [← mul_assoc, show (dt / sparseCellMeasure mesh κ) * (sparseCellMeasure mesh κ / dt) = 1 by
    field_simp [hdt.ne', hK.ne'], one_mul, mul_neg] at hmul; linarith

end SparseCoreEngine

end Papers.arxiv_2406_14317
