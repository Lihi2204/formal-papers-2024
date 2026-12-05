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

/-!
# Geometric Characterization of ReLU and Leaky ReLU Activations

Formalizes the orthogonal projection linearity properties, positive/negative part decomposition,
high-dimensional sphere characterizations of ReLU and Leaky ReLU outputs in the orthogonal
complement of `featureEigenspace D G`, and their invariance implications under shifts in
`featureEigenspace D G`:

1. **Projection linearity & nonnegativity**: linearity of `projVecM`, `projVecMPerp`, `projM`,
   and `projMPerp`; eigenspace invariance of `projMPerp` and `orthDist`; entrywise nonnegativity
   of `projM G Z` when `Z` is entrywise nonnegative.
2. **Positive/negative matrix decomposition**: entrywise splitting `Z = posPart Z - negPart Z`,
   Frobenius orthogonality `⟪posPart Z, negPart Z⟫_ℝ = 0`, and nonnegativity of the projected
   inner product `⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ`.
3. **ReLU geometry**: sphere equation `‖reluMat Z - (1 / 2) • Z‖ ^ 2 = ‖(1 / 2) • Z‖ ^ 2`,
   radius identity for `projMPerp G (reluMat Z)`, contraction `orthDist G (reluMat Z) ≤
   orthDist G Z`, and the corresponding vector inequality for `actVec Real.relu`.
4. **Leaky ReLU geometry**: decomposition `leakyReluMat a Z = posPart Z - a • negPart Z` for
   `a ≤ 1`, sphere equation, radius identity, two-sided contraction `a * orthDist G Z ≤
   orthDist G (leakyReluMat a Z) ≤ orthDist G Z` for `0 ≤ a ≤ 1`, and the vector form.
5. **Eigenspace-shift implications**: invariance of the contraction and two-sided bounds under
   changing the `featureEigenspace D G` component while fixing `projMPerp G Z`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.14604v1`):
- Section 3: ,
  , and .
- Appendix B.1–B.2: ,
  , ,
  , , and
  .
-/

public section

namespace Papers.arxiv_2410_14604

open Finset Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Projection Linearity, Eigenspace Invariance, and Nonnegativity -/

section VectorProjectionLinearity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Additivity of `projVecM G`. -/
theorem projVecM_add (x y : EuclideanSpace ℝ V) :
    projVecM G (x + y) = projVecM G x + projVecM G y := by
  rw [projVecM_def, projVecM_def, projVecM_def, map_add]

/-- Homogeneity under subtraction of `projVecM G`. -/
theorem projVecM_sub (x y : EuclideanSpace ℝ V) :
    projVecM G (x - y) = projVecM G x - projVecM G y := by
  rw [projVecM_def, projVecM_def, projVecM_def, map_sub]

/-- Scalar homogeneity of `projVecM G`. -/
theorem projVecM_smul (c : ℝ) (x : EuclideanSpace ℝ V) :
    projVecM G (c • x) = c • projVecM G x := by
  rw [projVecM_def, projVecM_def, map_smul]

/-- Additivity of `projVecMPerp G`. -/
theorem projVecMPerp_add (x y : EuclideanSpace ℝ V) :
    projVecMPerp G (x + y) = projVecMPerp G x + projVecMPerp G y := by
  rw [projVecMPerp_def, projVecM_add, projVecMPerp_def, projVecMPerp_def]
  abel

/-- Homogeneity under subtraction of `projVecMPerp G`. -/
theorem projVecMPerp_sub (x y : EuclideanSpace ℝ V) :
    projVecMPerp G (x - y) = projVecMPerp G x - projVecMPerp G y := by
  rw [projVecMPerp_def, projVecM_sub, projVecMPerp_def, projVecMPerp_def]
  abel

/-- Scalar homogeneity of `projVecMPerp G`. -/
theorem projVecMPerp_smul (c : ℝ) (x : EuclideanSpace ℝ V) :
    projVecMPerp G (c • x) = c • projVecMPerp G x := by
  rw [projVecMPerp_def, projVecM_smul, projVecMPerp_def, smul_sub]

end VectorProjectionLinearity

section MatrixProjectionLinearity

variable {D V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Additivity of `projM G`. -/
theorem projM_add (X Y : Matrix D V ℝ) :
    projM G (X + Y) = projM G X + projM G Y := by
  ext i v
  have hrow : WithLp.toLp 2 ((X + Y) i) = WithLp.toLp 2 (X i) + WithLp.toLp 2 (Y i) := by
    ext; rfl
  simp only [projM_apply, Matrix.add_apply, hrow, projVecM_add, PiLp.add_apply]

/-- Homogeneity under subtraction of `projM G`. -/
theorem projM_sub (X Y : Matrix D V ℝ) :
    projM G (X - Y) = projM G X - projM G Y := by
  ext i v
  have hrow : WithLp.toLp 2 ((X - Y) i) = WithLp.toLp 2 (X i) - WithLp.toLp 2 (Y i) := by
    ext; rfl
  simp only [projM_apply, Matrix.sub_apply, hrow, projVecM_sub, PiLp.sub_apply]

/-- Scalar homogeneity of `projM G`. -/
theorem projM_smul (c : ℝ) (X : Matrix D V ℝ) :
    projM G (c • X) = c • projM G X := by
  ext i v
  have hrow : WithLp.toLp 2 ((c • X) i) = c • WithLp.toLp 2 (X i) := by
    ext; rfl
  simp only [projM_apply, Matrix.smul_apply, smul_eq_mul, hrow, projVecM_smul, PiLp.smul_apply]

/-- Additivity of `projMPerp G`. -/
theorem projMPerp_add (X Y : Matrix D V ℝ) :
    projMPerp G (X + Y) = projMPerp G X + projMPerp G Y := by
  rw [projMPerp_def, projM_add, projMPerp_def, projMPerp_def]
  abel

/-- Homogeneity under subtraction of `projMPerp G`. -/
theorem projMPerp_sub (X Y : Matrix D V ℝ) :
    projMPerp G (X - Y) = projMPerp G X - projMPerp G Y := by
  rw [projMPerp_def, projM_sub, projMPerp_def, projMPerp_def]
  abel

/-- Scalar homogeneity of `projMPerp G`. -/
theorem projMPerp_smul (c : ℝ) (X : Matrix D V ℝ) :
    projMPerp G (c • X) = c • projMPerp G X := by
  rw [projMPerp_def, projM_smul, projMPerp_def, smul_sub]

/-- `projM G` acts as the identity on `featureEigenspace D G`. -/
theorem projM_eq_self_of_mem {Y : Matrix D V ℝ} (hY : Y ∈ featureEigenspace D G) :
    projM G Y = Y := by
  ext i v
  have hi : projVecM G (WithLp.toLp 2 (Y i)) = WithLp.toLp 2 (Y i) := by
    rw [projVecM_def]
    exact Submodule.starProjection_eq_self_iff.mpr ((mem_featureEigenspace_iff G Y).mp hY i)
  simpa [projM_apply] using congrArg (fun u : EuclideanSpace ℝ V ↦ u v) hi

/-- `projMPerp G` vanishes on `featureEigenspace D G`. -/
theorem projMPerp_eq_zero_of_mem {Y : Matrix D V ℝ} (hY : Y ∈ featureEigenspace D G) :
    projMPerp G Y = 0 := by
  rw [projMPerp_def, projM_eq_self_of_mem G hY, sub_self]

/-- Adding an element of `featureEigenspace D G` leaves `projMPerp G` unchanged. -/
theorem projMPerp_add_of_mem {Z Y : Matrix D V ℝ} (hY : Y ∈ featureEigenspace D G) :
    projMPerp G (Z + Y) = projMPerp G Z := by
  rw [projMPerp_add, projMPerp_eq_zero_of_mem G hY, add_zero]

/-- Adding an element of `featureEigenspace D G` leaves `orthDist G` unchanged. -/
theorem orthDist_add_of_mem [Fintype D] {Z Y : Matrix D V ℝ} (hY : Y ∈ featureEigenspace D G) :
    orthDist G (Z + Y) = orthDist G Z := by
  rw [orthDist_eq_norm_projMPerp, projMPerp_add_of_mem G hY, ← orthDist_eq_norm_projMPerp]

/-- `projM G` preserves entrywise nonnegativity because every `G.augComponentVec C` is
nonnegative. -/
theorem projM_nonneg_of_nonneg {Z : Matrix D V ℝ} (hZ : ∀ i v, 0 ≤ Z i v) (i : D) (v : V) :
    0 ≤ projM G Z i v := by
  rw [projM_eq_sum]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun C _ ↦ mul_nonneg ?_ (G.augComponentVec_nonneg C v)
  exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (hZ i w) (G.augComponentVec_nonneg C w)

end MatrixProjectionLinearity

/-! ### 2. Positive and Negative Part Matrix Decomposition -/

section PositiveNegativePart

/-- Entrywise nonnegativity of `posPart Z`. -/
theorem posPart_nonneg {D V : Type*} (Z : Matrix D V ℝ) (i : D) (j : V) :
    0 ≤ posPart Z i j := by
  simp [posPart_apply]

/-- Entrywise nonnegativity of `negPart Z`. -/
theorem negPart_nonneg {D V : Type*} (Z : Matrix D V ℝ) (i : D) (j : V) :
    0 ≤ negPart Z i j := by
  simp [negPart_apply]

/-- Decomposition `Z = posPart Z - negPart Z`. -/
theorem posPart_sub_negPart {D V : Type*} (Z : Matrix D V ℝ) :
    Z = posPart Z - negPart Z := by
  ext i j
  simp only [Matrix.sub_apply, posPart_apply, negPart_apply]
  rcases le_total 0 (Z i j) with h | h
  · have hneg : -Z i j ≤ 0 := neg_nonpos.mpr h
    rw [max_eq_left h, max_eq_right hneg, sub_zero]
  · have hneg : 0 ≤ -Z i j := neg_nonneg.mpr h
    rw [max_eq_right h, max_eq_left hneg, zero_sub, neg_neg]

/-- Orthogonality `⟪posPart Z, negPart Z⟫_ℝ = 0` under the Frobenius inner product. -/
theorem inner_posPart_negPart {D V : Type*} [Fintype D] [Fintype V] (Z : Matrix D V ℝ) :
    ⟪posPart Z, negPart Z⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [posPart_apply, negPart_apply]
  rcases le_total (Z i j) 0 with h | h
  · simp [h]
  · have hneg : -Z i j ≤ 0 := neg_nonpos.mpr h
    simp [hneg]

/-- Bundled positive/negative part decomposition (`lemma:positive-negative-part`). -/
theorem lemma_positive_negative_part {D V : Type*} [Fintype D] [Fintype V]
    (Z : Matrix D V ℝ) :
    (∀ i j, 0 ≤ posPart Z i j) ∧ (∀ i j, 0 ≤ negPart Z i j) ∧
      Z = posPart Z - negPart Z ∧ ⟪posPart Z, negPart Z⟫_ℝ = 0 :=
  ⟨posPart_nonneg Z, negPart_nonneg Z, posPart_sub_negPart Z, inner_posPart_negPart Z⟩

/-- Nonnegativity of `⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ`. -/
theorem inner_projM_posPart_negPart_nonneg {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix D V ℝ) :
    0 ≤ ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  exact mul_nonneg (projM_nonneg_of_nonneg G (posPart_nonneg Z) i v)
    (projM_nonneg_of_nonneg G (negPart_nonneg Z) i v)

end PositiveNegativePart

/-! ### 3. Shared Inner-Product / Row-Matrix Helpers & ReLU Geometry -/

private lemma matrix_inner_smul_left {D V : Type*} [Fintype D] [Fintype V]
    (r : ℝ) (A B : Matrix D V ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private lemma matrix_inner_smul_right {D V : Type*} [Fintype D] [Fintype V]
    (r : ℝ) (A B : Matrix D V ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, matrix_inner_smul_left, real_inner_comm]

private lemma matrix_norm_sub_half_add_sq_sub_norm_half_sub_sq {D V : Type*}
    [Fintype D] [Fintype V] (a : ℝ) (U W : Matrix D V ℝ) :
    ‖U - ((1 + a) / 2) • W‖ ^ 2 - ‖((1 - a) / 2) • W‖ ^ 2 = ⟪U - W, U - a • W⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq (U - ((1 + a) / 2) • W),
    ← real_inner_self_eq_norm_sq (((1 - a) / 2) • W),
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private def rowMatrix {V : Type*} (x : EuclideanSpace ℝ V) : Matrix Unit V ℝ :=
  Matrix.of fun _ v ↦ x v

private lemma norm_rowMatrix {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖rowMatrix x‖ = ‖x‖ := by
  have hsq : ‖rowMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [rowMatrix, star_trivial, dotProduct]
  nlinarith [norm_nonneg (rowMatrix x), norm_nonneg x]

private lemma projMPerp_rowMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ V) :
    projMPerp G (rowMatrix x) = rowMatrix (projVecMPerp G x) := by
  ext i v
  cases i
  have hx : WithLp.toLp 2 (rowMatrix x ()) = x := by ext w; rfl
  rw [projMPerp_apply, projM_apply, hx, projVecMPerp_def]
  rfl

section ReLUGeometry

/-- High-dimensional sphere condition for ReLU (`prop:relu-circle-condition`, `eq:sphere`). -/
theorem lemma_relu_circle_condition {D V : Type*} [Fintype D] [Fintype V]
    (Z : Matrix D V ℝ) :
    ‖reluMat Z - (1 / 2 : ℝ) • Z‖ ^ 2 = ‖(1 / 2 : ℝ) • Z‖ ^ 2 := by
  have hid := matrix_norm_sub_half_add_sq_sub_norm_half_sub_sq 0 (reluMat Z) Z
  have hhalf : ((1 + (0 : ℝ)) / 2) = 1 / 2 := by norm_num
  have hhalf' : ((1 - (0 : ℝ)) / 2) = 1 / 2 := by norm_num
  have hzero : (0 : ℝ) • Z = 0 := by ext i j; simp
  rw [hhalf, hhalf', hzero, sub_zero] at hid
  have hinner : ⟪reluMat Z - Z, reluMat Z⟫_ℝ = 0 := by
    have hsub : reluMat Z - Z = negPart Z := by
      calc reluMat Z - Z = posPart Z - (posPart Z - negPart Z) := by
            rw [reluMat_eq_posPart, ← posPart_sub_negPart]
        _ = negPart Z := by abel
    rw [hsub, reluMat_eq_posPart, real_inner_comm]
    exact inner_posPart_negPart Z
  linarith

/-- Norm form of the ReLU sphere condition. -/
theorem norm_reluMat_sub_half {D V : Type*} [Fintype D] [Fintype V] (Z : Matrix D V ℝ) :
    ‖reluMat Z - (1 / 2 : ℝ) • Z‖ = ‖(1 / 2 : ℝ) • Z‖ := by
  have hsq := lemma_relu_circle_condition Z
  nlinarith [norm_nonneg (reluMat Z - (1 / 2 : ℝ) • Z), norm_nonneg ((1 / 2 : ℝ) • Z)]

/-- Identity relating `⟪projM G (reluMat Z), projM G (reluMat Z) - projM G Z⟫_ℝ` to the
projected positive/negative part inner product. -/
theorem inner_projM_reluMat_sub {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix D V ℝ) :
    ⟪projM G (reluMat Z), projM G (reluMat Z) - projM G Z⟫_ℝ =
      ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ := by
  have hsub : projM G (reluMat Z) - projM G Z = projM G (negPart Z) := by
    rw [← projM_sub]
    have hZ : reluMat Z - Z = negPart Z := by
      calc reluMat Z - Z = posPart Z - (posPart Z - negPart Z) := by
            rw [reluMat_eq_posPart, ← posPart_sub_negPart]
        _ = negPart Z := by abel
    rw [hZ]
  rw [hsub, reluMat_eq_posPart]

/-- Smoothness quantity identity for ReLU (`prop:relu-smoothness-quantity`). -/
theorem lemma_relu_smoothness_quantity {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix D V ℝ) :
    ‖(1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 -
        ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 =
      ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ := by
  have hZ := norm_sq_eq_projM_add_projMPerp G ((1 / 2 : ℝ) • Z)
  have hH := norm_sq_eq_projM_add_projMPerp G (reluMat Z - (1 / 2 : ℝ) • Z)
  rw [projM_smul, projMPerp_smul] at hZ
  rw [projM_sub, projM_smul, projMPerp_sub, projMPerp_smul] at hH
  have hsphere := lemma_relu_circle_condition Z
  have hsplit : ‖(1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 -
        ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 =
      ‖projM G (reluMat Z) - (1 / 2 : ℝ) • projM G Z‖ ^ 2 -
        ‖(1 / 2 : ℝ) • projM G Z‖ ^ 2 := by
    linarith
  have hid := matrix_norm_sub_half_add_sq_sub_norm_half_sub_sq 0
    (projM G (reluMat Z)) (projM G Z)
  have hhalf : ((1 + (0 : ℝ)) / 2) = 1 / 2 := by norm_num
  have hhalf' : ((1 - (0 : ℝ)) / 2) = 1 / 2 := by norm_num
  have hzero : (0 : ℝ) • projM G Z = 0 := by ext i j; simp
  rw [hhalf, hhalf', hzero, sub_zero, real_inner_comm] at hid
  rw [hsplit, hid, inner_projM_reluMat_sub]

/-- Geometric sphere and contraction characterization for ReLU (`prop:relu-smoothness-geometric`).
-/
theorem prop_relu_smoothness_geometric {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix D V ℝ) :
    (‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ =
        Real.sqrt (‖(1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 -
          ⟪projM G (reluMat Z), projM G (reluMat Z) - projM G Z⟫_ℝ)) ∧
      ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ≤
        ‖(1 / 2 : ℝ) • projMPerp G Z‖ ∧
      orthDist G (reluMat Z) ≤ orthDist G Z := by
  have hq := lemma_relu_smoothness_quantity G Z
  have hinner := inner_projM_reluMat_sub G Z
  have hnonneg := inner_projM_posPart_negPart_nonneg G Z
  have hsq : ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 =
      ‖(1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 -
        ⟪projM G (reluMat Z), projM G (reluMat Z) - projM G Z⟫_ℝ := by
    linarith
  have hball : ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ≤
      ‖(1 / 2 : ℝ) • projMPerp G Z‖ := by
    have hsq_le : ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 ≤
        ‖(1 / 2 : ℝ) • projMPerp G Z‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z),
      norm_nonneg ((1 / 2 : ℝ) • projMPerp G Z)]
  refine ⟨?_, hball, ?_⟩
  · rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp]
    have htri : ‖projMPerp G (reluMat Z)‖ ≤
        ‖projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z‖ +
          ‖(1 / 2 : ℝ) • projMPerp G Z‖ := by
      simpa using norm_add_le (projMPerp G (reluMat Z) - (1 / 2 : ℝ) • projMPerp G Z)
        ((1 / 2 : ℝ) • projMPerp G Z)
    have hhalf_norm : ‖(1 / 2 : ℝ) • projMPerp G Z‖ = (1 / 2 : ℝ) * ‖projMPerp G Z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith

/-- ReLU does not increase the orthogonal distance to `featureEigenspace D G`. -/
theorem orthDist_reluMat_le {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Matrix D V ℝ) :
    orthDist G (reluMat Z) ≤ orthDist G Z :=
  (prop_relu_smoothness_geometric G Z).2.2

/-- Vector form of the ReLU smoothness contraction for `actVec Real.relu`. -/
theorem norm_projVecMPerp_actVec_relu_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : EuclideanSpace ℝ V) :
    ‖projVecMPerp G (actVec Real.relu z)‖ ≤ ‖projVecMPerp G z‖ := by
  have hact : reluMat (rowMatrix z) = rowMatrix (actVec Real.relu z) := by
    ext i v
    cases i
    simp [rowMatrix]
  have hle := orthDist_reluMat_le G (rowMatrix z)
  rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, hact, projMPerp_rowMatrix,
    projMPerp_rowMatrix, norm_rowMatrix, norm_rowMatrix] at hle
  exact hle

end ReLUGeometry

/-! ### 4. Leaky ReLU Geometry -/

section LeakyReLUGeometry

/-- Positive/negative part formula `leakyReluMat a Z = posPart Z - a • negPart Z` for `a ≤ 1`. -/
theorem leakyReluMat_eq_posPart_sub_smul_negPart {D V : Type*} {a : ℝ} (ha : a ≤ 1)
    (Z : Matrix D V ℝ) :
    leakyReluMat a Z = posPart Z - a • negPart Z := by
  ext i j
  simp only [leakyReluMat_apply, Real.leakyRelu_def, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, posPart_apply, negPart_apply]
  rcases le_total 0 (Z i j) with h | h
  · have hax : a * Z i j ≤ Z i j := by nlinarith
    have hneg : -Z i j ≤ 0 := neg_nonpos.mpr h
    rw [max_eq_left hax, max_eq_left h, max_eq_right hneg, mul_zero, sub_zero]
  · have hax : Z i j ≤ a * Z i j := by nlinarith
    have hneg : 0 ≤ -Z i j := neg_nonneg.mpr h
    rw [max_eq_right hax, max_eq_right h, max_eq_left hneg, zero_sub]
    ring

/-- High-dimensional sphere condition for Leaky ReLU (`prop:leaky-circle-condition`). -/
theorem lemma_leaky_circle_condition {D V : Type*} [Fintype D] [Fintype V] {a : ℝ}
    (ha : a ≤ 1) (Z : Matrix D V ℝ) :
    ‖leakyReluMat a Z - ((1 + a) / 2) • Z‖ ^ 2 = ‖((1 - a) / 2) • Z‖ ^ 2 := by
  have hid := matrix_norm_sub_half_add_sq_sub_norm_half_sub_sq a (leakyReluMat a Z) Z
  have h1 : leakyReluMat a Z - Z = (1 - a) • negPart Z := by
    calc leakyReluMat a Z - Z
        = (posPart Z - a • negPart Z) - (posPart Z - negPart Z) := by
            rw [leakyReluMat_eq_posPart_sub_smul_negPart ha, ← posPart_sub_negPart]
      _ = (1 - a) • negPart Z := by rw [sub_smul, one_smul]; abel
  have h2 : leakyReluMat a Z - a • Z = (1 - a) • posPart Z := by
    calc leakyReluMat a Z - a • Z
        = (posPart Z - a • negPart Z) - a • (posPart Z - negPart Z) := by
            rw [leakyReluMat_eq_posPart_sub_smul_negPart ha, ← posPart_sub_negPart]
      _ = (1 - a) • posPart Z := by rw [smul_sub, sub_smul, one_smul]; abel
  have hinner : ⟪leakyReluMat a Z - Z, leakyReluMat a Z - a • Z⟫_ℝ = 0 := by
    rw [h1, h2, matrix_inner_smul_left, matrix_inner_smul_right, real_inner_comm,
      inner_posPart_negPart, mul_zero, mul_zero]
  linarith

/-- Identity relating `⟪projM G (leakyReluMat a Z) - projM G Z, projM G (leakyReluMat a Z) -
a • projM G Z⟫_ℝ` to `(1 - a) ^ 2 * ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ`. -/
theorem inner_projM_leakyReluMat_sub {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℝ} (ha : a ≤ 1) (Z : Matrix D V ℝ) :
    ⟪projM G (leakyReluMat a Z) - projM G Z, projM G (leakyReluMat a Z) - a • projM G Z⟫_ℝ =
      (1 - a) ^ 2 * ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ := by
  have h1 : projM G (leakyReluMat a Z) - projM G Z = (1 - a) • projM G (negPart Z) := by
    rw [← projM_sub, ← projM_smul]
    congr 1
    calc leakyReluMat a Z - Z
        = (posPart Z - a • negPart Z) - (posPart Z - negPart Z) := by
            rw [leakyReluMat_eq_posPart_sub_smul_negPart ha, ← posPart_sub_negPart]
      _ = (1 - a) • negPart Z := by rw [sub_smul, one_smul]; abel
  have h2 : projM G (leakyReluMat a Z) - a • projM G Z = (1 - a) • projM G (posPart Z) := by
    rw [← projM_smul, ← projM_sub, ← projM_smul]
    congr 1
    calc leakyReluMat a Z - a • Z
        = (posPart Z - a • negPart Z) - a • (posPart Z - negPart Z) := by
            rw [leakyReluMat_eq_posPart_sub_smul_negPart ha, ← posPart_sub_negPart]
      _ = (1 - a) • posPart Z := by rw [smul_sub, sub_smul, one_smul]; abel
  rw [h1, h2, matrix_inner_smul_left, matrix_inner_smul_right,
    real_inner_comm (projM G (negPart Z))]
  ring

/-- Smoothness quantity identity for Leaky ReLU (`prop:leaky-relu-smoothness-quantity`). -/
theorem lemma_leaky_relu_smoothness_quantity {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℝ} (ha : a ≤ 1) (Z : Matrix D V ℝ) :
    ‖((1 - a) / 2) • projMPerp G Z‖ ^ 2 -
        ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ^ 2 =
      (1 - a) ^ 2 * ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ := by
  have hZ := norm_sq_eq_projM_add_projMPerp G (((1 - a) / 2) • Z)
  have hH := norm_sq_eq_projM_add_projMPerp G (leakyReluMat a Z - ((1 + a) / 2) • Z)
  rw [projM_smul, projMPerp_smul] at hZ
  rw [projM_sub, projM_smul, projMPerp_sub, projMPerp_smul] at hH
  have hsphere := lemma_leaky_circle_condition ha Z
  have hsplit : ‖((1 - a) / 2) • projMPerp G Z‖ ^ 2 -
        ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ^ 2 =
      ‖projM G (leakyReluMat a Z) - ((1 + a) / 2) • projM G Z‖ ^ 2 -
        ‖((1 - a) / 2) • projM G Z‖ ^ 2 := by
    linarith
  have hid := matrix_norm_sub_half_add_sq_sub_norm_half_sub_sq a
    (projM G (leakyReluMat a Z)) (projM G Z)
  rw [hsplit, hid, inner_projM_leakyReluMat_sub G ha]

/-- Geometric sphere and two-sided contraction characterization for Leaky ReLU
(`prop:leaky-relu-smoothness-geometric`). -/
theorem prop_leaky_relu_smoothness_geometric {D V : Type*} [Fintype D] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (Z : Matrix D V ℝ) :
    (‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ =
        Real.sqrt (‖((1 - a) / 2) • projMPerp G Z‖ ^ 2 -
          ⟪projM G (leakyReluMat a Z) - projM G Z,
            projM G (leakyReluMat a Z) - a • projM G Z⟫_ℝ)) ∧
      ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ≤
        ‖((1 - a) / 2) • projMPerp G Z‖ ∧
      a * orthDist G Z ≤ orthDist G (leakyReluMat a Z) ∧
      orthDist G (leakyReluMat a Z) ≤ orthDist G Z := by
  have hq := lemma_leaky_relu_smoothness_quantity G ha1 Z
  have hinner := inner_projM_leakyReluMat_sub G ha1 Z
  have hnonneg : 0 ≤ (1 - a) ^ 2 * ⟪projM G (posPart Z), projM G (negPart Z)⟫_ℝ :=
    mul_nonneg (sq_nonneg _) (inner_projM_posPart_negPart_nonneg G Z)
  have hsq : ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ^ 2 =
      ‖((1 - a) / 2) • projMPerp G Z‖ ^ 2 -
        ⟪projM G (leakyReluMat a Z) - projM G Z,
          projM G (leakyReluMat a Z) - a • projM G Z⟫_ℝ := by
    linarith
  have hball : ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ≤
      ‖((1 - a) / 2) • projMPerp G Z‖ := by
    have hsq_le : ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ ^ 2 ≤
        ‖((1 - a) / 2) • projMPerp G Z‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z),
      norm_nonneg (((1 - a) / 2) • projMPerp G Z)]
  have hplus : ‖((1 + a) / 2) • projMPerp G Z‖ = ((1 + a) / 2) * ‖projMPerp G Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hminus : ‖((1 - a) / 2) • projMPerp G Z‖ = ((1 - a) / 2) * ‖projMPerp G Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have htri_hi : ‖projMPerp G (leakyReluMat a Z)‖ ≤
      ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ +
        ‖((1 + a) / 2) • projMPerp G Z‖ := by
    simpa using norm_add_le (projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z)
      (((1 + a) / 2) • projMPerp G Z)
  have htri_lo : ‖((1 + a) / 2) • projMPerp G Z‖ ≤
      ‖projMPerp G (leakyReluMat a Z)‖ +
        ‖projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z‖ := by
    simpa [sub_sub_cancel] using norm_sub_le (projMPerp G (leakyReluMat a Z))
      (projMPerp G (leakyReluMat a Z) - ((1 + a) / 2) • projMPerp G Z)
  refine ⟨?_, hball, ?_, ?_⟩
  · rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  · rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp]
    linarith
  · rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp]
    linarith

/-- Two-sided orthogonal distance bounds `a * orthDist G Z ≤ orthDist G (leakyReluMat a Z) ≤
orthDist G Z` for `0 ≤ a ≤ 1`. -/
theorem orthDist_leakyReluMat_bounds {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (Z : Matrix D V ℝ) :
    a * orthDist G Z ≤ orthDist G (leakyReluMat a Z) ∧
      orthDist G (leakyReluMat a Z) ≤ orthDist G Z :=
  (prop_leaky_relu_smoothness_geometric G ha0 ha1 Z).2.2

/-- Vector form of the two-sided Leaky ReLU bounds for `actVec (Real.leakyRelu a)`. -/
theorem norm_projVecMPerp_actVec_leakyRelu_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (z : EuclideanSpace ℝ V) :
    a * ‖projVecMPerp G z‖ ≤ ‖projVecMPerp G (actVec (Real.leakyRelu a) z)‖ ∧
      ‖projVecMPerp G (actVec (Real.leakyRelu a) z)‖ ≤ ‖projVecMPerp G z‖ := by
  have hact : leakyReluMat a (rowMatrix z) = rowMatrix (actVec (Real.leakyRelu a) z) := by
    ext i v
    cases i
    simp [rowMatrix]
  have hbounds := orthDist_leakyReluMat_bounds G ha0 ha1 (rowMatrix z)
  rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, hact, projMPerp_rowMatrix,
    projMPerp_rowMatrix, norm_rowMatrix, norm_rowMatrix] at hbounds
  exact hbounds

end LeakyReLUGeometry

/-! ### 5. Implications of the Geometric Characterizations (`subsec:implication`) -/

section Implications

variable {D V : Type*} [Fintype D] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Modifying only the `featureEigenspace D G` component of `Z` preserves the ReLU contraction
bound `orthDist G (reluMat Z') ≤ orthDist G Z`. -/
theorem orthDist_reluMat_le_of_projMPerp_eq {Z Z' : Matrix D V ℝ}
    (h : projMPerp G Z = projMPerp G Z') :
    orthDist G (reluMat Z') ≤ orthDist G Z := by
  calc orthDist G (reluMat Z')
      ≤ orthDist G Z' := orthDist_reluMat_le G Z'
    _ = ‖projMPerp G Z'‖ := orthDist_eq_norm_projMPerp G Z'
    _ = ‖projMPerp G Z‖ := by rw [h]
    _ = orthDist G Z := (orthDist_eq_norm_projMPerp G Z).symm

/-- Modifying only the `featureEigenspace D G` component of `Z` preserves the two-sided Leaky
ReLU bounds `a * orthDist G Z ≤ orthDist G (leakyReluMat a Z') ≤ orthDist G Z`. -/
theorem orthDist_leakyReluMat_bounds_of_projMPerp_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {Z Z' : Matrix D V ℝ} (h : projMPerp G Z = projMPerp G Z') :
    a * orthDist G Z ≤ orthDist G (leakyReluMat a Z') ∧
      orthDist G (leakyReluMat a Z') ≤ orthDist G Z := by
  have hZ : orthDist G Z = orthDist G Z' := by
    rw [orthDist_eq_norm_projMPerp, orthDist_eq_norm_projMPerp, h]
  rw [hZ]
  exact orthDist_leakyReluMat_bounds G ha0 ha1 Z'

end Implications

end Papers.arxiv_2410_14604
