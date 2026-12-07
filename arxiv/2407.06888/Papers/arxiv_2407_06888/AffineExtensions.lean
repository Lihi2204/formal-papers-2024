module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahel Vahedi Noori, Bin Hu, Geir Dullerud, Peter Seiler, "A Complete Set of Quadratic Constraints
for Repeated ReLU and Generalizations", arXiv:2407.06888 (v2), https://arxiv.org/abs/2407.06888.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_06888.Defs
import Papers.arxiv_2407_06888.CompleteQCs

/-!
# Affine Extensions, Piecewise-Linear Slope, and Householder QCs (`arXiv:2407.06888v2`)

Formalizes affine transformations of quadratic constraints, piecewise-linear slope activations, and
Householder activations for Sahel Vahedi Noori, Bin Hu, Geir Dullerud, and Peter Seiler,
*"A Complete Set of Quadratic Constraints for Repeated ReLU and Generalizations"*
(`arXiv:2407.06888v2`), inside `Papers.arxiv_2407_06888` under standard Lean axioms.

## Main declarations

- **Affine transformations of QCs**: `affineTransformMap`, `affineTransformLift`,
  `affineTransformLiftInv`, mutual inverse identities (`affineTransformLift_mul_inv`,
  `affineTransformLiftInv_mul`), symmetry preservation, forward transport
  (`affineTransform_satisfiesQC_of_isUnit`), and invertible equivalence
  (`affineTransform_satisfiesQC_iff_of_isUnit`).
- **Piecewise-linear slope activations**: representation via `affineTransformMap`
  (`pwlSlopeActivation_eq_affineTransformMap`), complete QC characterization
  (`pwlSlopeActivation_satisfiesQC_iff`), Leaky ReLU specialization
  (`pwlSlopeActivation_leakyRelu_satisfiesQC_iff`, `pwlSlopeActivation_leakyRelu_spec`), and a
  nontrivial `Fin 2` witness (`exists_nontrivial_mem_pwlSlopeQCSet_half_one_fin_two`).
- **Householder and MaxMin activations**: complete QC characterization
  `householderActivation_satisfiesQC_iff` for unit vectors `‖h‖ = 1` via `Matrix.householder`,
  affine ReLU representation for positive dimension
  (`householderActivation_eq_affineTransformMap_of_one_le`),
  `Fin 2` MaxMin specialization (`maxMinActivation`, `hMaxMin`,
  `maxMinActivation_satisfiesQC_iff`), and a nontrivial witness
  (`exists_nontrivial_mem_householderQCSet_hMaxMin`).

## Source correspondence

- Section 4.1, Lemma 5: `affineTransformMap`, `affineTransformLift`,
  `affineTransformLiftInv`, `affineTransformLift_mul_inv`, `affineTransformLiftInv_mul`,
  `affineTransform_satisfiesQC_of_isUnit`, `affineTransform_satisfiesQC_iff_of_isUnit`.
- Section 4.1, Corollary 2: `pwlSlopeActivation_eq_affineTransformMap`,
  `pwlSlopeActivation_satisfiesQC_iff`, `pwlSlopeActivation_leakyRelu_satisfiesQC_iff`,
  `pwlSlopeActivation_leakyRelu_spec`.
- Section 4.2, Theorem 5:
  `householderActivation_eq_affineTransformMap_of_one_le`, `householderActivation_satisfiesQC_iff`,
  `maxMinActivation`, `hMaxMin`, `householderActivation_hMaxMin`,
  `maxMinActivation_satisfiesQC_iff`.
-/

namespace Papers.arxiv_2407_06888

open Matrix

public section

/-! ### Private Linear-Algebra Helpers -/

private lemma sumElim_dotProduct_sumElim {α β R : Type*} [Fintype α] [Fintype β]
    [NonUnitalNonAssocSemiring R] (u₁ u₂ : α → R) (v₁ v₂ : β → R) :
    Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by simp [dotProduct]

private lemma dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * B * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma smul_one_isUnit {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  ⟨⟨c • 1, c⁻¹ • 1,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_one],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_one]⟩,
    rfl⟩

private lemma matrix_mul_nonsing_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma matrix_nonsing_inv_mul_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isSymm_congruence {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) {M : Matrix m m ℝ} (hM : M.IsSymm) :
    (Aᵀ * M * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM, Matrix.mul_assoc]

/-! ### Affine Transformations of Quadratic Constraints (Lemma 5) -/

/-- Affine transformation of a function $F : \mathbb{R}^{n_v} \to \mathbb{R}^{n_w}$, defined by
$G(v) = A_0 v + A_1 F(A_2 v)$. -/
def affineTransformMap {nu nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nu) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nu) ℝ)
    (F : (Fin nv → ℝ) → (Fin nw → ℝ)) (v : Fin nu → ℝ) : Fin nw → ℝ :=
  A₀ *ᵥ v + A₁ *ᵥ F (A₂ *ᵥ v)

/-- Definitional equation for `affineTransformMap`. -/
theorem affineTransformMap_def {nu nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nu) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nu) ℝ)
    (F : (Fin nv → ℝ) → (Fin nw → ℝ)) :
    affineTransformMap A₀ A₁ A₂ F = fun v ↦ A₀ *ᵥ v + A₁ *ᵥ F (A₂ *ᵥ v) := by
  rfl

/-- Evaluation of `affineTransformMap` at an input vector `v`. -/
@[simp, grind =]
theorem affineTransformMap_apply {nu nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nu) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nu) ℝ)
    (F : (Fin nv → ℝ) → (Fin nw → ℝ)) (v : Fin nu → ℝ) :
    affineTransformMap A₀ A₁ A₂ F v = A₀ *ᵥ v + A₁ *ᵥ F (A₂ *ᵥ v) := by
  rfl

/-- Lifting matrix $R_A := \begin{bmatrix} A_2 & 0 \\ -A_1^{-1} A_0 & A_1^{-1} \end{bmatrix}$
mapping $(v, G(v))$ to $(A_2 v, F(A_2 v))$ when $A_1$ is nonsingular. -/
noncomputable def affineTransformLift {nu nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nu) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nu) ℝ) :
    Matrix (Fin nv ⊕ Fin nw) (Fin nu ⊕ Fin nw) ℝ :=
  Matrix.fromBlocks A₂ 0 (-(A₁⁻¹ * A₀)) A₁⁻¹

/-- Definitional equation for `affineTransformLift`. -/
theorem affineTransformLift_def {nu nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nu) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nu) ℝ) :
    affineTransformLift A₀ A₁ A₂ = Matrix.fromBlocks A₂ 0 (-(A₁⁻¹ * A₀)) A₁⁻¹ := by
  rfl

/-- Explicit inverse lifting matrix
$R_A^{-1} = \begin{bmatrix} A_2^{-1} & 0 \\ A_0 A_2^{-1} & A_1 \end{bmatrix}$ when $A_1$ and
square $A_2$ are nonsingular. -/
noncomputable def affineTransformLiftInv {nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nv) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nv) ℝ) :
    Matrix (Fin nv ⊕ Fin nw) (Fin nv ⊕ Fin nw) ℝ :=
  Matrix.fromBlocks A₂⁻¹ 0 (A₀ * A₂⁻¹) A₁

/-- Definitional equation for `affineTransformLiftInv`. -/
theorem affineTransformLiftInv_def {nv nw : ℕ} (A₀ : Matrix (Fin nw) (Fin nv) ℝ)
    (A₁ : Matrix (Fin nw) (Fin nw) ℝ) (A₂ : Matrix (Fin nv) (Fin nv) ℝ) :
    affineTransformLiftInv A₀ A₁ A₂ = Matrix.fromBlocks A₂⁻¹ 0 (A₀ * A₂⁻¹) A₁ := by
  rfl

/-- Right-inverse identity $R_A R_A^{-1} = I$ when $A_1$ and $A_2$ are nonsingular. -/
theorem affineTransformLift_mul_inv {nv nw : ℕ} {A₀ : Matrix (Fin nw) (Fin nv) ℝ}
    {A₁ : Matrix (Fin nw) (Fin nw) ℝ} {A₂ : Matrix (Fin nv) (Fin nv) ℝ}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂) :
    affineTransformLift A₀ A₁ A₂ * affineTransformLiftInv A₀ A₁ A₂ = 1 := by
  rw [affineTransformLift_def, affineTransformLiftInv_def, Matrix.fromBlocks_multiply,
    matrix_mul_nonsing_inv_of_isUnit hA₂, matrix_nonsing_inv_mul_of_isUnit hA₁]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.one_apply]
  · simp
  · simp [Matrix.mul_assoc]
  · simp [Matrix.one_apply]

/-- Left-inverse identity $R_A^{-1} R_A = I$ when $A_1$ and $A_2$ are nonsingular. -/
theorem affineTransformLiftInv_mul {nv nw : ℕ} {A₀ : Matrix (Fin nw) (Fin nv) ℝ}
    {A₁ : Matrix (Fin nw) (Fin nw) ℝ} {A₂ : Matrix (Fin nv) (Fin nv) ℝ}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂) :
    affineTransformLiftInv A₀ A₁ A₂ * affineTransformLift A₀ A₁ A₂ = 1 := by
  have h21 : A₀ * A₂⁻¹ * A₂ + A₁ * -(A₁⁻¹ * A₀) = 0 := by
    rw [Matrix.mul_assoc A₀ A₂⁻¹ A₂, matrix_nonsing_inv_mul_of_isUnit hA₂, Matrix.mul_one,
      Matrix.mul_neg, ← Matrix.mul_assoc A₁ A₁⁻¹ A₀, matrix_mul_nonsing_inv_of_isUnit hA₁,
      Matrix.one_mul, add_neg_cancel]
  rw [affineTransformLiftInv_def, affineTransformLift_def, Matrix.fromBlocks_multiply,
    matrix_nonsing_inv_mul_of_isUnit hA₂, matrix_mul_nonsing_inv_of_isUnit hA₁, h21]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [Matrix.one_apply]
  · simp
  · simp
  · simp [Matrix.one_apply]

/-- Symmetry preservation under congruence by `affineTransformLift`. -/
theorem isSymm_affineTransformLift_conj {nu nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nu) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nu) ℝ}
    {M : Matrix (Fin nv ⊕ Fin nw) (Fin nv ⊕ Fin nw) ℝ} (hM : M.IsSymm) :
    ((affineTransformLift A₀ A₁ A₂)ᵀ * M * affineTransformLift A₀ A₁ A₂).IsSymm :=
  isSymm_congruence (affineTransformLift A₀ A₁ A₂) hM

/-- Symmetry preservation under congruence by `affineTransformLiftInv`. -/
theorem isSymm_affineTransformLiftInv_conj {nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nv) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nv) ℝ}
    {Mhat : Matrix (Fin nv ⊕ Fin nw) (Fin nv ⊕ Fin nw) ℝ} (hMhat : Mhat.IsSymm) :
    ((affineTransformLiftInv A₀ A₁ A₂)ᵀ * Mhat * affineTransformLiftInv A₀ A₁ A₂).IsSymm :=
  isSymm_congruence (affineTransformLiftInv A₀ A₁ A₂) hMhat

private lemma affineTransformLift_mulVec_sumElim {nu nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nu) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nu) ℝ} (hA₁ : IsUnit A₁)
    (F : (Fin nv → ℝ) → (Fin nw → ℝ)) (v : Fin nu → ℝ) :
    affineTransformLift A₀ A₁ A₂ *ᵥ Sum.elim v (affineTransformMap A₀ A₁ A₂ F v) =
      Sum.elim (A₂ *ᵥ v) (F (A₂ *ᵥ v)) := by
  rw [affineTransformLift_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    affineTransformMap_apply]
  congr 1
  · rw [Matrix.zero_mulVec, add_zero]
  · rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, matrix_nonsing_inv_mul_of_isUnit hA₁, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, neg_add_cancel_left]

private lemma affineTransformLiftInv_mulVec_sumElim {nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nv) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nv) ℝ} (hA₂ : IsUnit A₂)
    (F : (Fin nv → ℝ) → (Fin nw → ℝ)) (v : Fin nv → ℝ) :
    affineTransformLiftInv A₀ A₁ A₂ *ᵥ Sum.elim v (F v) =
      Sum.elim (A₂⁻¹ *ᵥ v) (affineTransformMap A₀ A₁ A₂ F (A₂⁻¹ *ᵥ v)) := by
  rw [affineTransformLiftInv_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    affineTransformMap_apply]
  have h1 : (A₀ * A₂⁻¹) *ᵥ v = A₀ *ᵥ (A₂⁻¹ *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
  have h2 : A₂ *ᵥ (A₂⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, matrix_mul_nonsing_inv_of_isUnit hA₂, Matrix.one_mulVec]
  congr 1
  · rw [Matrix.zero_mulVec, add_zero]
  · rw [h1, h2]

/-- If $A_1$ is nonsingular and $F$ satisfies the QC defined by $M$, then
$G(v) = A_0 v + A_1 F(A_2 v)$ satisfies the QC defined by $R_A^\top M R_A$. -/
theorem affineTransform_satisfiesQC_of_isUnit {nu nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nu) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nu) ℝ} {F : (Fin nv → ℝ) → (Fin nw → ℝ)}
    {M : Matrix (Fin nv ⊕ Fin nw) (Fin nv ⊕ Fin nw) ℝ}
    (hA₁ : IsUnit A₁) (hF : SatisfiesQC M F) :
    SatisfiesQC ((affineTransformLift A₀ A₁ A₂)ᵀ * M * affineTransformLift A₀ A₁ A₂)
      (affineTransformMap A₀ A₁ A₂ F) := by
  intro v
  rw [dotProduct_transpose_mul_mul_mulVec, affineTransformLift_mulVec_sumElim hA₁]
  exact hF (A₂ *ᵥ v)

/-- If both $A_1$ and $A_2$ are nonsingular, then $G(v) = A_0 v + A_1 F(A_2 v)$ satisfies the
QC defined by $\hat{M}$ if and only if $F$ satisfies the QC defined by
$R_A^{-\top} \hat{M} R_A^{-1}$. -/
theorem affineTransform_satisfiesQC_iff_of_isUnit {nv nw : ℕ}
    {A₀ : Matrix (Fin nw) (Fin nv) ℝ} {A₁ : Matrix (Fin nw) (Fin nw) ℝ}
    {A₂ : Matrix (Fin nv) (Fin nv) ℝ} {F : (Fin nv → ℝ) → (Fin nw → ℝ)}
    {Mhat : Matrix (Fin nv ⊕ Fin nw) (Fin nv ⊕ Fin nw) ℝ}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂) :
    SatisfiesQC Mhat (affineTransformMap A₀ A₁ A₂ F) ↔
      SatisfiesQC
        ((affineTransformLiftInv A₀ A₁ A₂)ᵀ * Mhat * affineTransformLiftInv A₀ A₁ A₂) F := by
  refine ⟨fun hG v ↦ ?_, fun hF ↦ ?_⟩
  · rw [dotProduct_transpose_mul_mul_mulVec, affineTransformLiftInv_mulVec_sumElim hA₂]
    exact hG (A₂⁻¹ *ᵥ v)
  · have hG := affineTransform_satisfiesQC_of_isUnit (A₀ := A₀) (A₂ := A₂) hA₁ hF
    have hconj :
        (affineTransformLift A₀ A₁ A₂)ᵀ *
            ((affineTransformLiftInv A₀ A₁ A₂)ᵀ * Mhat * affineTransformLiftInv A₀ A₁ A₂) *
            affineTransformLift A₀ A₁ A₂ = Mhat := by
      calc
        (affineTransformLift A₀ A₁ A₂)ᵀ *
              ((affineTransformLiftInv A₀ A₁ A₂)ᵀ * Mhat * affineTransformLiftInv A₀ A₁ A₂) *
              affineTransformLift A₀ A₁ A₂
            = ((affineTransformLiftInv A₀ A₁ A₂ * affineTransformLift A₀ A₁ A₂)ᵀ * Mhat) *
                (affineTransformLiftInv A₀ A₁ A₂ * affineTransformLift A₀ A₁ A₂) := by
          simp only [Matrix.mul_assoc, Matrix.transpose_mul]
        _ = Mhat := by
          rw [affineTransformLiftInv_mul hA₁ hA₂, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mul_one]
    simpa [hconj] using hG

/-! ### Piecewise-Linear Slope and Leaky ReLU QCs (Corollary 2) -/

/-- Expresses `pwlSlopeActivation α β n` as an affine transformation of `repeatedRelu n` with
$A_0 = \alpha I$, $A_1 = (\beta - \alpha) I$, and $A_2 = I$. -/
theorem pwlSlopeActivation_eq_affineTransformMap (α β : ℝ) (n : ℕ) :
    pwlSlopeActivation α β n =
      affineTransformMap (α • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((β - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 (repeatedRelu n) := by
  ext v i
  rw [pwlSlopeActivation_apply, pwlSlopeScalar_eq_affine_relu, affineTransformMap_apply]
  simp [Matrix.smul_mulVec, Matrix.one_mulVec, repeatedRelu_apply]

private lemma affineTransformLiftInv_pwlSlope_mul_completeQCLift {α β : ℝ} {n : ℕ}
    (D : Matrix (Fin n) (Fin n) ℝ) :
    affineTransformLiftInv (α • (1 : Matrix (Fin n) (Fin n) ℝ))
        ((β - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 * completeQCLift D =
      pwlSlopeLift α β D := by
  have h1inv : (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [affineTransformLiftInv_def, completeQCLift_def, pwlSlopeLift_def, h1inv,
    Matrix.mul_one, Matrix.fromBlocks_mul_fromRows]
  congr 1
  · rw [Matrix.one_mul, Matrix.zero_mul, add_zero]
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 2
    ring

/-- For $\alpha \ne \beta$ and symmetric $\hat{M}$, `pwlSlopeActivation α β n` satisfies the QC
defined by $\hat{M}$ if and only if $\hat{M} \in \mathcal{M}_{\alpha\beta}$. -/
theorem pwlSlopeActivation_satisfiesQC_iff {α β : ℝ} (hαβ : α ≠ β) {n : ℕ}
    {Mhat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hMhat : Mhat.IsSymm) :
    SatisfiesQC Mhat (pwlSlopeActivation α β n) ↔ Mhat ∈ pwlSlopeQCSet α β n := by
  have hA₁ : IsUnit ((β - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    smul_one_isUnit (sub_ne_zero.mpr hαβ.symm)
  have hA₂ : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ) := isUnit_one
  let Rinv := affineTransformLiftInv (α • (1 : Matrix (Fin n) (Fin n) ℝ))
    ((β - α) • (1 : Matrix (Fin n) (Fin n) ℝ)) 1
  rw [pwlSlopeActivation_eq_affineTransformMap,
    affineTransform_satisfiesQC_iff_of_isUnit (F := repeatedRelu n) hA₁ hA₂,
    relu_satisfiesQC_iff_mem_completeQCSet (isSymm_affineTransformLiftInv_conj hMhat),
    mem_completeQCSet_iff, mem_pwlSlopeQCSet_iff]
  simp only [isSymm_affineTransformLiftInv_conj hMhat, true_and, hMhat]
  refine forall₂_congr fun D _ ↦ ?_
  have hblock :
      completeQCBlock (Rinvᵀ * Mhat * Rinv) D =
        (pwlSlopeLift α β D)ᵀ * Mhat * pwlSlopeLift α β D := by
    rw [completeQCBlock_def]
    calc
      (completeQCLift D)ᵀ * (Rinvᵀ * Mhat * Rinv) * completeQCLift D
          = (Rinv * completeQCLift D)ᵀ * Mhat * (Rinv * completeQCLift D) := by
        simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = (pwlSlopeLift α β D)ᵀ * Mhat * pwlSlopeLift α β D := by
        rw [affineTransformLiftInv_pwlSlope_mul_completeQCLift]
  rw [hblock]

/-- Leaky ReLU QC characterization ($\alpha < 1$, $\beta = 1$). -/
theorem pwlSlopeActivation_leakyRelu_satisfiesQC_iff {α : ℝ} (hα : α < 1) {n : ℕ}
    {Mhat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hMhat : Mhat.IsSymm) :
    SatisfiesQC Mhat (pwlSlopeActivation α 1 n) ↔ Mhat ∈ pwlSlopeQCSet α 1 n :=
  pwlSlopeActivation_satisfiesQC_iff hα.ne hMhat

/-- Leaky ReLU specialization ($0 < \alpha < 1$, $\beta = 1$): `pwlSlopeScalar α 1` is strictly
monotone, `pwlSlopeActivation α 1 n` equals `fun v i ↦ max (α * v i) (v i)`, and its QCs are
completely characterized by `pwlSlopeQCSet α 1 n`. -/
theorem pwlSlopeActivation_leakyRelu_spec {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {n : ℕ}
    {Mhat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hMhat : Mhat.IsSymm) :
    StrictMono (pwlSlopeScalar α 1) ∧
      (∀ v i, pwlSlopeActivation α 1 n v i = max (α * v i) (v i)) ∧
      (SatisfiesQC Mhat (pwlSlopeActivation α 1 n) ↔ Mhat ∈ pwlSlopeQCSet α 1 n) := by
  refine ⟨fun x y hxy ↦ ?_, fun v i ↦ ?_, pwlSlopeActivation_leakyRelu_satisfiesQC_iff hα₁ hMhat⟩
  · rw [pwlSlopeScalar_def, pwlSlopeScalar_def]
    split_ifs with hx hy hy
    · exact mul_lt_mul_of_pos_left hxy hα₀
    · have hxneg : α * x < 0 := mul_neg_of_pos_of_neg hα₀ hx
      have hypos : 0 ≤ 1 * y := by linarith [not_lt.mp hy]
      linarith
    · linarith [not_lt.mp hx]
    · linarith
  · rw [pwlSlopeActivation_apply, pwlSlopeScalar_def]
    split_ifs with hv
    · have hle : v i ≤ α * v i := by nlinarith [hα₁.le]
      rw [max_eq_left hle]
    · have hge : α * v i ≤ v i := by nlinarith [not_lt.mp hv, hα₁.le]
      rw [one_mul, max_eq_right hge]

/-- Nontrivial intended-domain witness in $\mathcal{M}_{\alpha\beta}$ for $(\alpha, \beta) =
(\frac{1}{2}, 1)$ at dimension $n = 2$, constructed from the Zames–Falb QC for
`repeatedRelu 2`. -/
theorem exists_nontrivial_mem_pwlSlopeQCSet_half_one_fin_two :
    ∃ Mhat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      Mhat ∈ pwlSlopeQCSet (1 / 2) 1 2 ∧ Mhat ≠ 0 ∧ ¬ Mhat.PosSemidef ∧
        SatisfiesQC Mhat (pwlSlopeActivation (1 / 2) 1 2) := by
  let Q₃ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![-1, 1]]
  have hQ₃_dh : IsDoublyHyperdominant Q₃ := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Q₃] at hij ⊢
    · fin_cases i <;> simp [Q₃, Fin.sum_univ_two]
    · fin_cases j <;> simp [Q₃, Fin.sum_univ_two]
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 0 Q₃ᵀ Q₃ (-(Q₃ + Q₃ᵀ))
  have hM_qc3 : M ∈ qcSet3 2 := mem_qcSet3_iff.mpr ⟨Q₃, hQ₃_dh, rfl⟩
  have hRelu : SatisfiesQC M (repeatedRelu 2) :=
    (satisfiesQCSet_iff.mp (relu_satisfiesQCSet_qcSet3 2)) M hM_qc3
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := ((1 : ℝ) - 1 / 2) • 1
  have hA₁ : IsUnit A₁ := smul_one_isUnit (by norm_num)
  let Mhat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    (affineTransformLift A₀ A₁ 1)ᵀ * M * affineTransformLift A₀ A₁ 1
  have hMhat_symm : Mhat.IsSymm :=
    isSymm_affineTransformLift_conj (isSymm_of_mem_qcSet3 hM_qc3)
  have hMhat_qc : SatisfiesQC Mhat (pwlSlopeActivation (1 / 2) 1 2) := by
    rw [pwlSlopeActivation_eq_affineTransformMap]
    exact affineTransform_satisfiesQC_of_isUnit hA₁ hRelu
  have hMhat_mem : Mhat ∈ pwlSlopeQCSet (1 / 2) 1 2 :=
    (pwlSlopeActivation_satisfiesQC_iff (by norm_num) hMhat_symm).mp hMhat_qc
  let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  have hAx : affineTransformLift A₀ A₁ 1 *ᵥ x = Sum.elim (0 : Fin 2 → ℝ) ![2, 0] := by
    have hInv : A₁⁻¹ = (2 : ℝ) • 1 := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      change (((1 : ℝ) - 1 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ) • 1
      rw [h12]
      exact Matrix.inv_eq_right_inv
        (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num)
    rw [affineTransformLift_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      hInv]
    ext z
    rcases z with i | i <;> fin_cases i <;>
      simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hneg : x ⬝ᵥ (Mhat *ᵥ x) < 0 := by
    dsimp only [Mhat]
    rw [dotProduct_transpose_mul_mul_mulVec, hAx]
    dsimp only [M]
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [zero_add, Matrix.mulVec_zero, sumElim_dotProduct_sumElim,
      zero_dotProduct, Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add]
    have hQ₃_symm : Q₃.IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hval : (![(2 : ℝ), 0] : Fin 2 → ℝ) ⬝ᵥ (Q₃ *ᵥ ![2, 0]) = 4 := by
      simp [dotProduct, Matrix.mulVec, Q₃, Fin.sum_univ_two]
      norm_num
    rw [hQ₃_symm.eq]
    linarith
  have hMhat_not_psd : ¬ Mhat.PosSemidef := fun hpsd ↦ by
    have hnonneg : 0 ≤ x ⬝ᵥ (Mhat *ᵥ x) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    linarith
  have hMhat_ne : Mhat ≠ 0 := fun h0 ↦ by
    simp [h0] at hneg
  exact ⟨Mhat, hMhat_mem, hMhat_ne, hMhat_not_psd, hMhat_qc⟩

/-! ### Householder and MaxMin Activations (Theorem 5) -/

private lemma householder_eq_one_sub_two_smul_vecMulVec {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ = 1) :
    Matrix.householder h = 1 - (2 : ℝ) • Matrix.vecMulVec h.ofLp h.ofLp := by
  have hne : h ≠ 0 := fun h0 ↦ by simp [h0] at hh
  rw [Matrix.householder_of_ne_zero hne, hh, one_pow, div_one, star_trivial]

private lemma sumElim_householderActivation_eq_householderLift_mulVec {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ = 1) (v : Fin n → ℝ) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
      Sum.elim v (householderActivation h v) = householderLift h d *ᵥ v := by
  by_cases hv : 0 ≤ h.ofLp ⬝ᵥ v
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [householderLift_def, Matrix.fromRows_mulVec, householderActivation_apply,
      ite_eq_left_iff.mpr (fun hlt ↦ absurd hv hlt)]
    congr 1
    · simp [Matrix.one_mulVec]
    · simp [Matrix.one_mulVec]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hlt : h.ofLp ⬝ᵥ v < 0 := not_le.mp hv
    rw [householderLift_def, Matrix.fromRows_mulVec,
      householderActivation_eq_householder_mulVec_of_lt hh hlt,
      householder_eq_one_sub_two_smul_vecMulVec hh]
    congr 1
    · simp [Matrix.one_mulVec]
    · congr 1
      ext i j
      simp [sub_eq_add_neg]
      ring

private lemma vecMulVec_self_mulVec {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.vecMulVec u u *ᵥ v = (u ⬝ᵥ v) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma exists_sign_mulVec_householderLift_eq_sumElim {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n)} (hh : ‖h‖ = 1) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (v : Fin n → ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      householderLift h d *ᵥ (s • v) = Sum.elim (s • v) (householderActivation h (s • v)) := by
  rcases lt_trichotomy (h.ofLp ⬝ᵥ v) 0 with hlt | heq | hgt
  · rcases hd with rfl | rfl
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hpos : 0 ≤ h.ofLp ⬝ᵥ ((-1 : ℝ) • v) := by
        rw [dotProduct_smul, smul_eq_mul]
        linarith
      rw [householderLift_def, Matrix.fromRows_mulVec, householderActivation_apply,
        ite_eq_left_iff.mpr (fun hbad ↦ absurd hpos hbad)]
      congr 1 <;> simp [Matrix.one_mulVec]
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_smul, householderLift_def, Matrix.fromRows_mulVec,
        householderActivation_eq_householder_mulVec_of_lt hh hlt,
        householder_eq_one_sub_two_smul_vecMulVec hh]
      congr 1
      · simp [Matrix.one_mulVec]
      · congr 1
        ext i j
        simp [sub_eq_add_neg]
        ring
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, householderLift_def, Matrix.fromRows_mulVec, householderActivation_apply,
      ite_eq_left_iff.mpr (fun hbad ↦ absurd heq.ge hbad)]
    congr 1
    · simp [Matrix.one_mulVec]
    · rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_self_mulVec,
        heq, zero_smul, smul_zero, add_zero]
  · rcases hd with rfl | rfl
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_smul, householderLift_def, Matrix.fromRows_mulVec, householderActivation_apply,
        ite_eq_left_iff.mpr (fun hbad ↦ absurd hgt.le hbad)]
      congr 1 <;> simp [Matrix.one_mulVec]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hneg : h.ofLp ⬝ᵥ ((-1 : ℝ) • v) < 0 := by
        rw [dotProduct_smul, smul_eq_mul]
        linarith
      rw [householderLift_def, Matrix.fromRows_mulVec,
        householderActivation_eq_householder_mulVec_of_lt hh hneg,
        householder_eq_one_sub_two_smul_vecMulVec hh]
      congr 1
      · simp [Matrix.one_mulVec]
      · congr 1
        ext i j
        simp [sub_eq_add_neg]
        ring

/-- Expresses `householderActivation h` as an affine transformation of `repeatedRelu n` for
positive dimension $n \ge 1$ and any matrix $N$ satisfying $N \mathbf{1} = 0$. -/
theorem householderActivation_eq_affineTransformMap_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (h : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin n) ℝ)
    (hN : N *ᵥ (fun _ ↦ 1) = 0) :
    householderActivation h =
      affineTransformMap 1 ((2 / (n : ℝ)) • Matrix.vecMulVec h.ofLp (fun _ ↦ 1) + N)
        (-Matrix.vecMulVec (fun _ ↦ 1) h.ofLp) (repeatedRelu n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext v i
  rw [householderActivation_apply, affineTransformMap_apply, Matrix.one_mulVec]
  have hA₂ : (-Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) h.ofLp) *ᵥ v =
      (-(h.ofLp ⬝ᵥ v)) • (fun _ ↦ 1) := by
    ext j
    simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
  have hPhi : repeatedRelu n ((-(h.ofLp ⬝ᵥ v)) • (fun _ ↦ 1)) =
      Real.relu (-(h.ofLp ⬝ᵥ v)) • (fun _ ↦ 1) := by
    ext j
    simp [repeatedRelu_apply]
  have hA₁ : ((2 / (n : ℝ)) • Matrix.vecMulVec h.ofLp (fun _ ↦ 1) + N) *ᵥ
      (Real.relu (-(h.ofLp ⬝ᵥ v)) • (fun _ ↦ 1)) =
      (2 * Real.relu (-(h.ofLp ⬝ᵥ v))) • h.ofLp := by
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, hN, add_zero, Matrix.smul_mulVec]
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, mul_one]
    have hsum : (fun _ : Fin n ↦ h.ofLp j) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = (n : ℝ) * h.ofLp j := by
      simp [dotProduct, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]
    field_simp [hn0]
  rw [hA₂, hPhi, hA₁]
  split_ifs with hv
  · rw [Real.relu_of_nonpos (neg_nonpos.mpr hv)]
    simp
  · have hlt : h.ofLp ⬝ᵥ v < 0 := not_le.mp hv
    rw [Real.relu_of_nonneg (neg_nonneg.mpr hlt.le), Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, vecMulVec_self_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- For any unit vector $h \in \mathbb{R}^n$ ($\|h\|_2 = 1$) and symmetric
$\hat{M} \in \mathbb{S}^{2n}$, `householderActivation h` satisfies the QC defined by $\hat{M}$
if and only if $\hat{M} \in \mathcal{M}_h$. -/
theorem householderActivation_satisfiesQC_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n)}
    (hh : ‖h‖ = 1) {Mhat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hMhat : Mhat.IsSymm) :
    SatisfiesQC Mhat (householderActivation h) ↔ Mhat ∈ householderQCSet h := by
  rw [mem_householderQCSet_iff]
  refine ⟨fun hQC ↦ ⟨hMhat, fun d hd ↦ ?_⟩, fun ⟨_, hMh⟩ v ↦ ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isSymm_congruence (householderLift h d) hMhat) fun v ↦ ?_
    rcases exists_sign_mulVec_householderLift_eq_sumElim hh hd v with ⟨s, hs, hLift⟩
    have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hscale :
        v ⬝ᵥ (((householderLift h d)ᵀ * Mhat * householderLift h d) *ᵥ v) =
          (s • v) ⬝ᵥ (((householderLift h d)ᵀ * Mhat * householderLift h d) *ᵥ (s • v)) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hsq, one_mul]
    rw [star_trivial, hscale, dotProduct_transpose_mul_mul_mulVec, hLift]
    exact hQC (s • v)
  · rcases sumElim_householderActivation_eq_householderLift_mulVec hh v with ⟨d, hd, hEq⟩
    rw [hEq, ← dotProduct_transpose_mul_mul_mulVec]
    simpa only [star_trivial] using (hMh d hd).dotProduct_mulVec_nonneg v

/-! ### MaxMin Activation Specialization on `Fin 2` -/

/-- Two-input MaxMin activation $v \mapsto (\max(v_0, v_1), \min(v_0, v_1))$. -/
def maxMinActivation (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![max (v 0) (v 1), min (v 0) (v 1)]

/-- Definitional equation for `maxMinActivation`. -/
theorem maxMinActivation_def :
    maxMinActivation = fun v : Fin 2 → ℝ ↦ ![max (v 0) (v 1), min (v 0) (v 1)] := by
  rfl

/-- Evaluation of `maxMinActivation` on a vector `v : Fin 2 → ℝ`. -/
@[simp, grind =]
theorem maxMinActivation_apply (v : Fin 2 → ℝ) :
    maxMinActivation v = ![max (v 0) (v 1), min (v 0) (v 1)] := by
  rfl

/-- Unit vector $h_{\mathrm{MaxMin}} = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 \\ -1 \end{bmatrix}$
generating `maxMinActivation` as a Householder activation. -/
noncomputable def hMaxMin : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- Definitional equation for `hMaxMin`. -/
theorem hMaxMin_def :
    hMaxMin = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
  rfl

/-- The generating vector `hMaxMin` has unit Euclidean norm. -/
theorem norm_hMaxMin : ‖hMaxMin‖ = 1 := by
  have hsq : ‖hMaxMin‖ ^ 2 = 1 := by
    rw [hMaxMin_def, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg hMaxMin]

/-- `householderActivation hMaxMin` equals `maxMinActivation`. -/
theorem householderActivation_hMaxMin :
    householderActivation hMaxMin = maxMinActivation := by
  ext v i
  have hdot : hMaxMin.ofLp ⬝ᵥ v = (v 0 - v 1) / Real.sqrt 2 := by
    rw [hMaxMin_def]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [householderActivation_apply, maxMinActivation_apply, hdot]
  split_ifs with hle
  · have hv : v 1 ≤ v 0 := by
      have hsub : 0 ≤ v 0 - v 1 := (div_nonneg_iff.mp hle).elim And.left fun h ↦ by linarith
      linarith
    fin_cases i <;> simp [max_eq_left hv, min_eq_right hv]
  · have hv : v 0 < v 1 := by
      have hlt : (v 0 - v 1) / Real.sqrt 2 < 0 := not_le.mp hle
      have hsub : v 0 - v 1 < 0 := (div_neg_iff.mp hlt).elim
        (fun h ↦ absurd h.2 (not_lt.mpr hsqrt.le)) And.left
      linarith
    have hrefl : ((1 - (2 : ℝ) • Matrix.vecMulVec hMaxMin.ofLp hMaxMin.ofLp) *ᵥ v) =
        ![v 1, v 0] := by
      rw [hMaxMin_def]
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ext j
      fin_cases j
      · simp [Matrix.mulVec]
        field_simp
        nlinarith [hs]
      · simp [Matrix.mulVec]
        field_simp
        nlinarith [hs]
    rw [hrefl]
    fin_cases i <;> simp [max_eq_right hv.le, min_eq_left hv.le]

/-- Complete QC characterization for `maxMinActivation` on $\mathbb{R}^2$. -/
theorem maxMinActivation_satisfiesQC_iff
    {Mhat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ} (hMhat : Mhat.IsSymm) :
    SatisfiesQC Mhat maxMinActivation ↔ Mhat ∈ householderQCSet hMaxMin := by
  rw [← householderActivation_hMaxMin]
  exact householderActivation_satisfiesQC_iff norm_hMaxMin hMhat

/-- Nontrivial intended-domain witness in $\mathcal{M}_{h_{\mathrm{MaxMin}}}$: the matrix is
symmetric, non-zero, not positive semidefinite, lies in `householderQCSet hMaxMin`, fails
`householderQCSet` for the first coordinate vector $e_0$, and certifies `maxMinActivation`. -/
theorem exists_nontrivial_mem_householderQCSet_hMaxMin :
    ∃ Mhat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      Mhat ∈ householderQCSet hMaxMin ∧ Mhat ≠ 0 ∧ ¬ Mhat.PosSemidef ∧
        Mhat ∉ householderQCSet ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) ∧
        SatisfiesQC Mhat maxMinActivation := by
  let u : Fin 2 → ℝ := ![1, 1]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u u
  let Mhat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • 1 - P) P P (-1 - P)
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_vecMulVec]
  have hMhat_symm : Mhat.IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_one, hP_symm.eq]
  have hudot : u ⬝ᵥ hMaxMin.ofLp = 0 := by
    rw [hMaxMin_def]
    simp [u, dotProduct, Fin.sum_univ_two]
  have hPH : P * Matrix.vecMulVec hMaxMin.ofLp hMaxMin.ofLp = 0 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hfac : ∑ k : Fin 2, u i * u k * (hMaxMin.ofLp k * hMaxMin.ofLp j) =
        u i * (u ⬝ᵥ hMaxMin.ofLp) * hMaxMin.ofLp j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hudot, mul_zero, zero_mul]
  have hHP : Matrix.vecMulVec hMaxMin.ofLp hMaxMin.ofLp * P = 0 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hfac : ∑ k : Fin 2, hMaxMin.ofLp i * hMaxMin.ofLp k * (u k * u j) =
        hMaxMin.ofLp i * (u ⬝ᵥ hMaxMin.ofLp) * u j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hudot, mul_zero, zero_mul]
  have hMhat_mem : Mhat ∈ householderQCSet hMaxMin := by
    rw [mem_householderQCSet_iff]
    refine ⟨hMhat_symm, fun d hd ↦ ?_⟩
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      1 + (d - 1) • Matrix.vecMulVec hMaxMin.ofLp hMaxMin.ofLp
    have hL_symm : L.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec]
    have hPL : P * L = P := by
      dsimp only [L]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hPH, smul_zero, add_zero]
    have hLP : L * P = P := by
      dsimp only [L]
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hHP, smul_zero, add_zero]
    have hLL : L * L = 1 := by
      rcases hd with rfl | rfl
      · simp [L]
      · have hL_neg : L = ![![0, 1], ![1, 0]] := by
          have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
            norm_num
          ext i j
          fin_cases i <;> fin_cases j <;> simp [L, hMaxMin_def, hinv] <;> norm_num
        ext i j
        rw [Matrix.mul_apply, hL_neg]
        fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
    have hblock : (householderLift hMaxMin d)ᵀ * Mhat * householderLift hMaxMin d = 1 := by
      rw [householderLift_def]
      change (Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) L)ᵀ *
          Matrix.fromBlocks ((2 : ℝ) • 1 - P) P P (-1 - P) *
          Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) L = 1
      have hT : (Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) L)ᵀ =
          Matrix.fromCols 1 L := by
        ext i j
        rcases j with j | j
        · simp [Matrix.one_apply, eq_comm]
        · simp [hL_symm.apply]
      rw [hT, Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.neg_mul, Matrix.mul_neg]
      rw [hPL, hLP, hLL]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hblock]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun w ↦ ?_
    simpa only [Matrix.one_mulVec, star_trivial, dotProduct] using
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
  have hMhat_qc : SatisfiesQC Mhat maxMinActivation :=
    (maxMinActivation_satisfiesQC_iff hMhat_symm).mpr hMhat_mem
  let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim 0 ![1, 0]
  have hneg : x ⬝ᵥ (Mhat *ᵥ x) < 0 := by
    have hval : x ⬝ᵥ (Mhat *ᵥ x) = -2 := by
      dsimp only [Mhat, P, u, x]
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  have hMhat_not_psd : ¬ Mhat.PosSemidef := fun hpsd ↦ by
    have hnonneg : 0 ≤ x ⬝ᵥ (Mhat *ᵥ x) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    linarith
  have hMhat_ne : Mhat ≠ 0 := fun h0 ↦ by
    simp [h0] at hneg
  have hMhat_not_e0 :
      Mhat ∉ householderQCSet ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]) := by
    intro he0
    have hpsd := (mem_householderQCSet_iff.mp he0).2 (-1) (Or.inr rfl)
    let e0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let y : Fin 2 → ℝ := ![1, 0]
    have hbad : y ⬝ᵥ (((householderLift e0 (-1))ᵀ * Mhat * householderLift e0 (-1)) *ᵥ y) =
        -3 := by
      rw [dotProduct_transpose_mul_mul_mulVec, householderLift_def, Matrix.fromRows_mulVec]
      have hbot : (1 + (-1 - 1 : ℝ) • Matrix.vecMulVec e0.ofLp e0.ofLp) *ᵥ y = ![-1, 0] := by
        ext j
        fin_cases j <;> simp [e0, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [Matrix.one_mulVec, hbot]
      dsimp only [Mhat, P, u, y]
      rw [Matrix.fromBlocks_mulVec]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    have hnonneg : 0 ≤
        y ⬝ᵥ (((householderLift e0 (-1))ᵀ * Mhat * householderLift e0 (-1)) *ᵥ y) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    linarith
  exact ⟨Mhat, hMhat_mem, hMhat_ne, hMhat_not_psd, hMhat_not_e0, hMhat_qc⟩

end

end Papers.arxiv_2407_06888
