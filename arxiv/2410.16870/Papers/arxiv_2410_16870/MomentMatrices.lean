module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Khellaf, Aurélien Bellet, Julie Josse,
   "Federated Causal Inference: Multi-Study ATE Estimation beyond Meta-Analysis",
   arXiv:2410.16870 (v1), https://arxiv.org/abs/2410.16870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmented Covariate Vectors, Moment Matrices, and Exact Block Inverses

This module provides the finite-dimensional vector and positive-definite moment matrix calculus
underlying linear outcome regression and federated ATE estimation in `arXiv:2410.16870v1`:

1. **Augmented covariate and parameter vectors**: `augmentVec`, `paramVec`, `paramIntercept`,
   `paramSlope`, `vecMean`, `scalarMean`, `outerProd`, and basic dot-product identities.
2. **Augmented second-moment matrix**: $A(\mu, S)$ with block entries $(1, \mu^{\mathsf{T}})$ and
   $(\mu, S + \mu \mu^{\mathsf{T}})$, positive definiteness from `S.PosDef`, explicit
   Schur-complement inverse `augmentedSecondMomentMatrixInv`, general covariate-shift quadratic
   form $1 + (\mu' - \mu)^{\mathsf{T}} S^{-1} (\mu' - \mu)$, and the non-centered invariance
   identity $(1, \mu) A(\mu, S)^{-1} (1, \mu)^{\mathsf{T}} = 1$.
3. **Mixture moments and law of total covariance**: `mixtureMean`, `withinStudyCov`,
   `betweenStudyCov`, `mixtureCov`, and the exact mixture identity
   $\sum_k w_k A(\mu_k, S_k) = A(\bar\mu, S_{\mathrm{total}})$.
4. **Study-effect one-hot moment matrix**: `studyOneHotSecondMoment`, positive definiteness, and
   the exact quadratic-form evaluation
   $(\rho, \mu) \tilde A(q, \mu, S)^{-1} (\rho, \mu)^{\mathsf{T}} = \sum_k \rho_k^2 / q_k$.

## Main declarations

- `Papers.arxiv_2410_16870.augmentVec`, `Papers.arxiv_2410_16870.paramVec`,
  `Papers.arxiv_2410_16870.vecMean`, `Papers.arxiv_2410_16870.scalarMean`,
  `Papers.arxiv_2410_16870.outerProd`.
- `Papers.arxiv_2410_16870.augmentedSecondMomentMatrix`,
  `Papers.arxiv_2410_16870.augmentedSecondMomentMatrix_posDef`,
  `Papers.arxiv_2410_16870.inv_augmentedSecondMomentMatrix`,
  `Papers.arxiv_2410_16870.dotProduct_augmentedSecondMomentMatrix_inv`,
  `Papers.arxiv_2410_16870.dotProduct_augmentedSecondMomentMatrix_inv_self`.
- `Papers.arxiv_2410_16870.mixtureMean`, `Papers.arxiv_2410_16870.withinStudyCov`,
  `Papers.arxiv_2410_16870.betweenStudyCov`, `Papers.arxiv_2410_16870.mixtureCov`,
  `Papers.arxiv_2410_16870.sum_augmentedSecondMomentMatrix_eq`.
- `Papers.arxiv_2410_16870.studyOneHotSecondMoment`,
  `Papers.arxiv_2410_16870.studyOneHotSecondMoment_posDef`,
  `Papers.arxiv_2410_16870.dotProduct_studyOneHotSecondMoment_inv`.

## Source correspondence

Source: `main_aistats.tex` (`arXiv:2410.16870v1`) and
`appendix.tex`:

- Section 3 (`main_aistats.tex:466-474`) and Appendix B.2.3 (`appendix.tex:253-271`):
  `augmentVec`, `paramVec`, `augmentedSecondMomentMatrix`, `inv_augmentedSecondMomentMatrix`,
  `dotProduct_augmentedSecondMomentMatrix_inv_self`.
- Section 4.1 (`main_aistats.tex:1147-1150`) and Appendix B.3.1 (`appendix.tex:748-767`):
  `mixtureMean`, `withinStudyCov`, `betweenStudyCov`, `mixtureCov`,
  `sum_augmentedSecondMomentMatrix_eq`, `dotProduct_augmentedSecondMomentMatrix_inv`.
- Section 4.2 (`main_aistats.tex:1272-1291`) and Appendix B.4.2 (`appendix.tex:880-926`):
  `studyOneHotSecondMoment`, `studyOneHotSecondMoment_posDef`,
  `dotProduct_studyOneHotSecondMoment_inv`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide statement notes.
-/

@[expose] public section

open Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16870

/-! ### 1. Positive Semidefinite Sum Helper and Augmented Vectors -/

section PosSemidefHelpers

/-- A finite sum of positive semidefinite real matrices is positive semidefinite. -/
theorem posSemidef_finset_sum {ι α : Type*} {s : Finset ι}
    {f : ι → Matrix α α ℝ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Positive definite real matrices over finite index types have invertible determinant. -/
lemma isUnit_det_of_posDef {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : M.PosDef) : IsUnit M.det :=
  (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

end PosSemidefHelpers

section AugmentedVectors

variable {γ : Type*}

/-- Augmented covariate vector $x' = (1, x) \in \mathbb{R}^{1 + |\gamma|}$ indexed by `Option γ`,
with `none` carrying the constant intercept coordinate `1` and `some j` carrying `x j`. -/
def augmentVec (x : γ → ℝ) : Option γ → ℝ := Option.elim' 1 x

lemma augmentVec_def (x : γ → ℝ) : augmentVec x = Option.elim' 1 x := rfl

@[simp, grind =] lemma augmentVec_none (x : γ → ℝ) : augmentVec x none = 1 := rfl
@[simp, grind =] lemma augmentVec_some (x : γ → ℝ) (j : γ) : augmentVec x (some j) = x j := rfl

/-- Augmented linear model parameter vector $\theta = (c, \beta) \in \mathbb{R}^{1 + |\gamma|}$
indexed by `Option γ`, with `none` carrying the intercept `c` and `some j` carrying `β j`. -/
def paramVec (c : ℝ) (β : γ → ℝ) : Option γ → ℝ := Option.elim' c β

lemma paramVec_def (c : ℝ) (β : γ → ℝ) : paramVec c β = Option.elim' c β := rfl

@[simp, grind =] lemma paramVec_none (c : ℝ) (β : γ → ℝ) : paramVec c β none = c := rfl
@[simp, grind =] lemma paramVec_some (c : ℝ) (β : γ → ℝ) (j : γ) :
    paramVec c β (some j) = β j := rfl

/-- Extract the intercept coordinate `θ none` of an augmented parameter vector. -/
def paramIntercept (θ : Option γ → ℝ) : ℝ := θ none

lemma paramIntercept_def (θ : Option γ → ℝ) : paramIntercept θ = θ none := rfl
@[simp, grind =] lemma paramIntercept_paramVec (c : ℝ) (β : γ → ℝ) :
    paramIntercept (paramVec c β) = c := rfl

/-- Extract the slope subvector `j ↦ θ (some j)` of an augmented parameter vector. -/
def paramSlope (θ : Option γ → ℝ) : γ → ℝ := fun j ↦ θ (some j)

lemma paramSlope_def (θ : Option γ → ℝ) : paramSlope θ = fun j ↦ θ (some j) := rfl
@[simp, grind =] lemma paramSlope_paramVec (c : ℝ) (β : γ → ℝ) :
    paramSlope (paramVec c β) = β := rfl

@[simp, grind =]
lemma paramVec_intercept_slope (θ : Option γ → ℝ) :
    paramVec (paramIntercept θ) (paramSlope θ) = θ := by
  ext x; cases x <;> rfl

lemma paramVec_sub (c₁ c₀ : ℝ) (β₁ β₀ : γ → ℝ) :
    paramVec c₁ β₁ - paramVec c₀ β₀ = paramVec (c₁ - c₀) (β₁ - β₀) := by
  ext x; cases x <;> rfl

lemma paramVec_add (c₁ c₀ : ℝ) (β₁ β₀ : γ → ℝ) :
    paramVec c₁ β₁ + paramVec c₀ β₀ = paramVec (c₁ + c₀) (β₁ + β₀) := by
  ext x; cases x <;> rfl

lemma dotProduct_augmentVec_paramVec [Fintype γ] (x : γ → ℝ) (c : ℝ) (β : γ → ℝ) :
    augmentVec x ⬝ᵥ paramVec c β = c + x ⬝ᵥ β := by
  simp [dotProduct, Fintype.sum_option]

lemma dotProduct_augmentVec [Fintype γ] (x : γ → ℝ) (θ : Option γ → ℝ) :
    augmentVec x ⬝ᵥ θ = paramIntercept θ + x ⬝ᵥ paramSlope θ := by
  simp [dotProduct, Fintype.sum_option, paramIntercept, paramSlope]

/-- Sample average of a vector-valued family over a finite index type `ι`. -/
noncomputable def vecMean {ι : Type*} [Fintype ι] (x : ι → γ → ℝ) : γ → ℝ :=
  fun j ↦ ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, x i j

lemma vecMean_def {ι : Type*} [Fintype ι] (x : ι → γ → ℝ) :
    vecMean x = fun j ↦ ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, x i j := rfl

@[simp, grind =]
lemma vecMean_apply {ι : Type*} [Fintype ι] (x : ι → γ → ℝ) (j : γ) :
    vecMean x j = ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, x i j := rfl

/-- Sample average of a real-valued family over a finite index type `ι`. -/
noncomputable def scalarMean {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, y i

lemma scalarMean_def {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    scalarMean y = ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, y i := rfl

lemma vecMean_augmentVec {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → γ → ℝ) :
    vecMean (fun i ↦ augmentVec (x i)) = augmentVec (vecMean x) := by
  ext o
  cases o with
  | none =>
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [vecMean, hcard]
  | some j => simp [vecMean]

/-- Outer product matrix $u v^{\mathsf{T}}$ of two real vectors. -/
def outerProd (u v : γ → ℝ) : Matrix γ γ ℝ := Matrix.of fun i j ↦ u i * v j

lemma outerProd_def (u v : γ → ℝ) : outerProd u v = Matrix.of fun i j ↦ u i * v j := rfl
@[simp, grind =] lemma outerProd_apply (u v : γ → ℝ) (i j : γ) :
    outerProd u v i j = u i * v j := rfl

lemma outerProd_posSemidef [Finite γ] (u : γ → ℝ) : (outerProd u u).PosSemidef := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [outerProd, mul_comm], fun x ↦ ?_⟩
  have h : star x ⬝ᵥ (outerProd u u *ᵥ x) = (∑ i : γ, u i * x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, outerProd_apply, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]; exact sq_nonneg _

lemma dotProduct_outerProd_mulVec [Fintype γ] (u v x : γ → ℝ) :
    x ⬝ᵥ (outerProd u v *ᵥ x) = (x ⬝ᵥ u) * (v ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, outerProd_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end AugmentedVectors

/-! ### 2. Augmented Second-Moment Matrix and Exact Schur Block Inverse -/

section AugmentedSecondMoment

variable {γ : Type*}

/-- Augmented second-moment matrix
$$A(\mu, S) = \mathbb{E}[X' X'^{\mathsf{T}}] =
\begin{pmatrix} 1 & \mu^{\mathsf{T}} \\ \mu & S + \mu \mu^{\mathsf{T}} \end{pmatrix}$$
indexed by `Option γ`, where `μ` is the covariate mean and `S` is the covariate covariance. -/
def augmentedSecondMomentMatrix (μ : γ → ℝ) (S : Matrix γ γ ℝ) :
    Matrix (Option γ) (Option γ) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 1
    | none, some j => μ j
    | some i, none => μ i
    | some i, some j => S i j + μ i * μ j

lemma augmentedSecondMomentMatrix_def (μ : γ → ℝ) (S : Matrix γ γ ℝ) :
    augmentedSecondMomentMatrix μ S =
      Matrix.of fun a b ↦
        match a, b with
        | none, none => 1
        | none, some j => μ j
        | some i, none => μ i
        | some i, some j => S i j + μ i * μ j := rfl

@[simp, grind =] lemma augmentedSecondMomentMatrix_none_none (μ : γ → ℝ) (S : Matrix γ γ ℝ) :
    augmentedSecondMomentMatrix μ S none none = 1 := rfl
@[simp, grind =] lemma augmentedSecondMomentMatrix_none_some (μ : γ → ℝ) (S : Matrix γ γ ℝ)
    (j : γ) : augmentedSecondMomentMatrix μ S none (some j) = μ j := rfl
@[simp, grind =] lemma augmentedSecondMomentMatrix_some_none (μ : γ → ℝ) (S : Matrix γ γ ℝ)
    (i : γ) : augmentedSecondMomentMatrix μ S (some i) none = μ i := rfl
@[simp, grind =] lemma augmentedSecondMomentMatrix_some_some (μ : γ → ℝ) (S : Matrix γ γ ℝ)
    (i j : γ) : augmentedSecondMomentMatrix μ S (some i) (some j) = S i j + μ i * μ j := rfl

lemma augmentedSecondMomentMatrix_isHermitian {μ : γ → ℝ} {S : Matrix γ γ ℝ}
    (hS : S.IsHermitian) : (augmentedSecondMomentMatrix μ S).IsHermitian := by
  ext a b
  cases a with
  | none => cases b <;> simp
  | some i =>
    cases b with
    | none => simp
    | some j =>
      have hij : S j i = S i j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS i) j
      simp [hij, mul_comm]

/-- Quadratic form identity for `augmentedSecondMomentMatrix μ S`:
$(t, v)^{\mathsf{T}} A(\mu, S) (t, v) = (t + \mu^{\mathsf{T}} v)^2 + v^{\mathsf{T}} S v$. -/
theorem dotProduct_augmentedSecondMomentMatrix_mulVec [Fintype γ] (μ : γ → ℝ) (S : Matrix γ γ ℝ)
    (w : Option γ → ℝ) :
    w ⬝ᵥ (augmentedSecondMomentMatrix μ S *ᵥ w) =
      (w none + μ ⬝ᵥ paramSlope w) ^ 2 + paramSlope w ⬝ᵥ (S *ᵥ paramSlope w) := by
  simp only [dotProduct, mulVec, Fintype.sum_option, augmentedSecondMomentMatrix_none_none,
    augmentedSecondMomentMatrix_none_some, augmentedSecondMomentMatrix_some_none,
    augmentedSecondMomentMatrix_some_some, paramSlope_def]
  have h1 : ∑ i : γ, w (some i) * (μ i * w none + ∑ j : γ, (S i j + μ i * μ j) * w (some j)) =
      w none * (∑ i : γ, μ i * w (some i)) +
      (∑ i : γ, w (some i) * ∑ j : γ, S i j * w (some j)) +
      (∑ i : γ, μ i * w (some i)) ^ 2 := by
    have hsplit : ∀ i : γ,
        w (some i) * (μ i * w none + ∑ j : γ, (S i j + μ i * μ j) * w (some j)) =
          w none * (μ i * w (some i)) + w (some i) * (∑ j : γ, S i j * w (some j)) +
            (μ i * w (some i)) * (∑ j : γ, μ j * w (some j)) := by
      intro i
      have hinner : ∑ j : γ, (S i j + μ i * μ j) * w (some j) =
          (∑ j : γ, S i j * w (some j)) + μ i * ∑ j : γ, μ j * w (some j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [h1]; ring

/-- `augmentedSecondMomentMatrix μ S` is positive definite whenever `S` is positive definite. -/
theorem augmentedSecondMomentMatrix_posDef [Finite γ] (μ : γ → ℝ) {S : Matrix γ γ ℝ}
    (hS : S.PosDef) : (augmentedSecondMomentMatrix μ S).PosDef := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨augmentedSecondMomentMatrix_isHermitian hS.isHermitian, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_augmentedSecondMomentMatrix_mulVec]
  by_cases hv : paramSlope w = 0
  · have hnone : w none ≠ 0 := by
      intro h0
      apply hw; ext o
      cases o with
      | none => exact h0
      | some j => exact congr_fun hv j
    have hdot : μ ⬝ᵥ paramSlope w = 0 := by simp [hv]
    have hquad : paramSlope w ⬝ᵥ (S *ᵥ paramSlope w) = 0 := by simp [hv]
    rw [hdot, hquad, add_zero, add_zero]
    exact sq_pos_of_ne_zero hnone
  · have hpos : 0 < paramSlope w ⬝ᵥ (S *ᵥ paramSlope w) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hv
    linarith [sq_nonneg (w none + μ ⬝ᵥ paramSlope w)]

/-- Explicit Schur-complement inverse of `augmentedSecondMomentMatrix μ S`:
$$A(\mu, S)^{-1} =
\begin{pmatrix}
  1 + \mu^{\mathsf{T}} S^{-1} \mu & -\mu^{\mathsf{T}} S^{-1} \\
  -S^{-1} \mu & S^{-1}
\end{pmatrix}.$$ -/
noncomputable def augmentedSecondMomentMatrixInv [Fintype γ] [DecidableEq γ] (μ : γ → ℝ)
    (S : Matrix γ γ ℝ) : Matrix (Option γ) (Option γ) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 1 + μ ⬝ᵥ (S⁻¹ *ᵥ μ)
    | none, some j => -(S⁻¹ *ᵥ μ) j
    | some i, none => -(S⁻¹ *ᵥ μ) i
    | some i, some j => S⁻¹ i j

lemma augmentedSecondMomentMatrixInv_def [Fintype γ] [DecidableEq γ] (μ : γ → ℝ)
    (S : Matrix γ γ ℝ) :
    augmentedSecondMomentMatrixInv μ S =
      Matrix.of fun a b ↦
        match a, b with
        | none, none => 1 + μ ⬝ᵥ (S⁻¹ *ᵥ μ)
        | none, some j => -(S⁻¹ *ᵥ μ) j
        | some i, none => -(S⁻¹ *ᵥ μ) i
        | some i, some j => S⁻¹ i j := rfl

lemma augmentedSecondMomentMatrix_mul_inv [Fintype γ] [DecidableEq γ] (μ : γ → ℝ)
    {S : Matrix γ γ ℝ} (hS : S.PosDef) :
    augmentedSecondMomentMatrix μ S * augmentedSecondMomentMatrixInv μ S = 1 := by
  have hunit : IsUnit S.det := isUnit_det_of_posDef hS
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hunit
  have hsymm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hinv_symm : ∀ i j, S⁻¹ i j = S⁻¹ j i := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hsymm j) i
  have hS_mul_inv_μ : S *ᵥ (S⁻¹ *ᵥ μ) = μ := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  ext a b
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [Matrix.mul_apply, Fintype.sum_option, augmentedSecondMomentMatrix_none_none,
        augmentedSecondMomentMatrix_none_some, augmentedSecondMomentMatrixInv, Matrix.of_apply,
        Matrix.one_apply_eq, one_mul, mul_neg, Finset.sum_neg_distrib]
      have hdot : ∑ x : γ, μ x * (S⁻¹ *ᵥ μ) x = μ ⬝ᵥ (S⁻¹ *ᵥ μ) := rfl
      rw [hdot]; ring
    | some j =>
      simp only [Matrix.mul_apply, Fintype.sum_option, augmentedSecondMomentMatrix_none_none,
        augmentedSecondMomentMatrix_none_some, augmentedSecondMomentMatrixInv, Matrix.of_apply,
        Matrix.one_apply_ne (by simp : (none : Option γ) ≠ some j), one_mul]
      have hvec : ∑ x : γ, μ x * S⁻¹ x j = (S⁻¹ *ᵥ μ) j := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hinv_symm x j, mul_comm]
      rw [hvec]; ring
  | some i =>
    cases b with
    | none =>
      simp only [Matrix.mul_apply, Fintype.sum_option, augmentedSecondMomentMatrix_some_none,
        augmentedSecondMomentMatrix_some_some, augmentedSecondMomentMatrixInv, Matrix.of_apply,
        Matrix.one_apply_ne (by simp : some i ≠ (none : Option γ)), mul_neg,
        Finset.sum_neg_distrib]
      have hsum : ∑ x : γ, (S i x + μ i * μ x) * (S⁻¹ *ᵥ μ) x =
          (S *ᵥ (S⁻¹ *ᵥ μ)) i + μ i * (μ ⬝ᵥ (S⁻¹ *ᵥ μ)) := by
        set v : γ → ℝ := S⁻¹ *ᵥ μ
        simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, hS_mul_inv_μ]; ring
    | some j =>
      simp only [Matrix.mul_apply, Fintype.sum_option, augmentedSecondMomentMatrix_some_none,
        augmentedSecondMomentMatrix_some_some, augmentedSecondMomentMatrixInv, Matrix.of_apply,
        Matrix.one_apply, Option.some.injEq]
      have hsum : ∑ x : γ, (S i x + μ i * μ x) * S⁻¹ x j =
          (S * S⁻¹) i j + μ i * (S⁻¹ *ᵥ μ) j := by
        have hvec : ∑ x : γ, μ x * S⁻¹ x j = (S⁻¹ *ᵥ μ) j := by
          simp only [mulVec, dotProduct]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [hinv_symm x j, mul_comm]
        rw [← hvec, Finset.mul_sum, Matrix.mul_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, hmul, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]

/-- The nonsingular inverse of `augmentedSecondMomentMatrix μ S` equals its explicit Schur block
inverse `augmentedSecondMomentMatrixInv μ S` whenever `S.PosDef`. -/
theorem inv_augmentedSecondMomentMatrix [Fintype γ] [DecidableEq γ] (μ : γ → ℝ)
    {S : Matrix γ γ ℝ} (hS : S.PosDef) :
    (augmentedSecondMomentMatrix μ S)⁻¹ = augmentedSecondMomentMatrixInv μ S := by
  have hunit : IsUnit (augmentedSecondMomentMatrix μ S).det :=
    isUnit_det_of_posDef (augmentedSecondMomentMatrix_posDef μ hS)
  have hleft : (augmentedSecondMomentMatrix μ S)⁻¹ * augmentedSecondMomentMatrix μ S = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  calc
    (augmentedSecondMomentMatrix μ S)⁻¹
        = (augmentedSecondMomentMatrix μ S)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (augmentedSecondMomentMatrix μ S)⁻¹ *
          (augmentedSecondMomentMatrix μ S * augmentedSecondMomentMatrixInv μ S) := by
        rw [augmentedSecondMomentMatrix_mul_inv μ hS]
    _ = ((augmentedSecondMomentMatrix μ S)⁻¹ * augmentedSecondMomentMatrix μ S) *
          augmentedSecondMomentMatrixInv μ S := (Matrix.mul_assoc _ _ _).symm
    _ = augmentedSecondMomentMatrixInv μ S := by rw [hleft, Matrix.one_mul]

/-- General quadratic-form identity for `augmentedSecondMomentMatrix μ S`:
$$(1, \mu'^{\mathsf{T}}) A(\mu, S)^{-1} \begin{pmatrix} 1 \\ \mu' \end{pmatrix}
  = 1 + (\mu' - \mu)^{\mathsf{T}} S^{-1} (\mu' - \mu).$$ -/
theorem dotProduct_augmentedSecondMomentMatrix_inv [Fintype γ] [DecidableEq γ] (μ μ' : γ → ℝ)
    {S : Matrix γ γ ℝ} (hS : S.PosDef) :
    augmentVec μ' ⬝ᵥ ((augmentedSecondMomentMatrix μ S)⁻¹ *ᵥ augmentVec μ') =
      1 + (μ' - μ) ⬝ᵥ (S⁻¹ *ᵥ (μ' - μ)) := by
  rw [inv_augmentedSecondMomentMatrix μ hS]
  have hsymm : S⁻¹.IsHermitian := hS.inv.isHermitian
  have hdot_comm : μ' ⬝ᵥ (S⁻¹ *ᵥ μ) = μ ⬝ᵥ (S⁻¹ *ᵥ μ') := by
    calc
      μ' ⬝ᵥ (S⁻¹ *ᵥ μ) = (S⁻¹ᵀ *ᵥ μ') ⬝ᵥ μ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (S⁻¹ *ᵥ μ') ⬝ᵥ μ := by
        have ht : S⁻¹ᵀ = S⁻¹ := by simpa [Matrix.IsHermitian] using hsymm
        rw [ht]
      _ = μ ⬝ᵥ (S⁻¹ *ᵥ μ') := dotProduct_comm _ _
  have hquad_sub : (μ' - μ) ⬝ᵥ (S⁻¹ *ᵥ (μ' - μ)) =
      μ' ⬝ᵥ (S⁻¹ *ᵥ μ') - 2 * (μ' ⬝ᵥ (S⁻¹ *ᵥ μ)) + μ ⬝ᵥ (S⁻¹ *ᵥ μ) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_comm]
    ring
  rw [hquad_sub]
  have hLHS : augmentVec μ' ⬝ᵥ (augmentedSecondMomentMatrixInv μ S *ᵥ augmentVec μ') =
      (1 + μ ⬝ᵥ (S⁻¹ *ᵥ μ) - (S⁻¹ *ᵥ μ) ⬝ᵥ μ') +
        (-(μ' ⬝ᵥ (S⁻¹ *ᵥ μ)) + μ' ⬝ᵥ (S⁻¹ *ᵥ μ')) := by
    have hnone : (augmentedSecondMomentMatrixInv μ S *ᵥ augmentVec μ') none =
        1 + μ ⬝ᵥ (S⁻¹ *ᵥ μ) - (S⁻¹ *ᵥ μ) ⬝ᵥ μ' := by
      simp only [mulVec, dotProduct, Fintype.sum_option, augmentedSecondMomentMatrixInv,
        Matrix.of_apply, augmentVec_none, augmentVec_some, mul_one, neg_mul,
        Finset.sum_neg_distrib]
      ring
    have hsome : ∀ i : γ, (augmentedSecondMomentMatrixInv μ S *ᵥ augmentVec μ') (some i) =
        -(S⁻¹ *ᵥ μ) i + (S⁻¹ *ᵥ μ') i := fun i ↦ by
      simp only [mulVec, dotProduct, Fintype.sum_option, augmentedSecondMomentMatrixInv,
        Matrix.of_apply, augmentVec_none, augmentVec_some, mul_one]
    rw [dotProduct, Fintype.sum_option, augmentVec_none, one_mul, hnone]
    congr 1
    simp_rw [augmentVec_some, hsome, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    rfl
  rw [hLHS, dotProduct_comm (S⁻¹ *ᵥ μ) μ']
  ring

/-- Key non-centered covariate invariance identity:
$$(1, \mu^{\mathsf{T}}) A(\mu, S)^{-1} \begin{pmatrix} 1 \\ \mu \end{pmatrix} = 1$$
for every covariate mean $\mu \in \mathbb{R}^\gamma$ and positive definite $S$. -/
theorem dotProduct_augmentedSecondMomentMatrix_inv_self [Fintype γ] [DecidableEq γ] (μ : γ → ℝ)
    {S : Matrix γ γ ℝ} (hS : S.PosDef) :
    augmentVec μ ⬝ᵥ ((augmentedSecondMomentMatrix μ S)⁻¹ *ᵥ augmentVec μ) = 1 := by
  rw [dotProduct_augmentedSecondMomentMatrix_inv μ μ hS, sub_self, Matrix.mulVec_zero,
    dotProduct_zero, add_zero]

end AugmentedSecondMoment

/-! ### 3. Mixture Mean, Total Covariance, and Study-Effect One-Hot Moment Matrix -/

section MixtureMoments

variable {κ γ : Type*}

/-- Weighted mixture mean $\mu = \sum_{k \in \kappa} w_k \mu_k$. -/
def mixtureMean [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) : γ → ℝ :=
  fun j ↦ ∑ k : κ, w k * μ k j

lemma mixtureMean_def [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) :
    mixtureMean w μ = fun j ↦ ∑ k : κ, w k * μ k j := rfl

@[simp, grind =]
lemma mixtureMean_apply [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) (j : γ) :
    mixtureMean w μ j = ∑ k : κ, w k * μ k j := rfl

/-- Within-study average covariance $\sum_{k \in \kappa} w_k S_k$. -/
def withinStudyCov [Fintype κ] (w : κ → ℝ) (S : κ → Matrix γ γ ℝ) : Matrix γ γ ℝ :=
  ∑ k : κ, w k • S k

lemma withinStudyCov_def [Fintype κ] (w : κ → ℝ) (S : κ → Matrix γ γ ℝ) :
    withinStudyCov w S = ∑ k : κ, w k • S k := rfl

/-- Between-study covariance
$\sum_{k \in \kappa} w_k (\mu_k - \bar\mu)(\mu_k - \bar\mu)^{\mathsf{T}}$
where $\bar\mu = \mathrm{mixtureMean}\;w\;\mu$. -/
def betweenStudyCov [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) : Matrix γ γ ℝ :=
  ∑ k : κ, w k • outerProd (μ k - mixtureMean w μ) (μ k - mixtureMean w μ)

lemma betweenStudyCov_def [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) :
    betweenStudyCov w μ =
      ∑ k : κ, w k • outerProd (μ k - mixtureMean w μ) (μ k - mixtureMean w μ) := rfl

/-- Total mixture covariance via the law of total covariance:
$$S_{\mathrm{total}} = \sum_{k \in \kappa} w_k S_k +
\sum_{k \in \kappa} w_k (\mu_k - \bar\mu)(\mu_k - \bar\mu)^{\mathsf{T}}.$$ -/
def mixtureCov [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) : Matrix γ γ ℝ :=
  withinStudyCov w S + betweenStudyCov w μ

lemma mixtureCov_def [Fintype κ] (w : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) :
    mixtureCov w μ S = withinStudyCov w S + betweenStudyCov w μ := rfl

lemma betweenStudyCov_posSemidef [Fintype κ] [Finite γ] {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    (μ : κ → γ → ℝ) : (betweenStudyCov w μ).PosSemidef := by
  rw [betweenStudyCov_def]
  exact posSemidef_finset_sum fun k _ ↦ (outerProd_posSemidef _).smul (hw k)

lemma mixtureCov_posDef [Fintype κ] [Finite γ] [Nonempty κ] {w : κ → ℝ} (hw : ∀ k, 0 < w k)
    (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) :
    (mixtureCov w μ S).PosDef := by
  rw [mixtureCov_def, withinStudyCov_def]
  have hwithin : (∑ k : κ, w k • S k).PosDef := by
    classical
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    exact ((hS k₀).smul (hw k₀)).add_posSemidef <|
      posSemidef_finset_sum fun k _ ↦ (hS k).posSemidef.smul (hw k).le
  exact hwithin.add_posSemidef (betweenStudyCov_posSemidef (fun k ↦ (hw k).le) μ)

/-- Mixture identity for augmented second-moment matrices:
$$\sum_{k \in \kappa} w_k A(\mu_k, S_k) = A(\bar\mu, S_{\mathrm{total}})$$
whenever $\sum_{k \in \kappa} w_k = 1$. -/
theorem sum_augmentedSecondMomentMatrix_eq [Fintype κ] {w : κ → ℝ} (hw : ∑ k : κ, w k = 1)
    (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) :
    ∑ k : κ, w k • augmentedSecondMomentMatrix (μ k) (S k) =
      augmentedSecondMomentMatrix (mixtureMean w μ) (mixtureCov w μ S) := by
  ext a b
  cases a with
  | none =>
    cases b with
    | none => simp [Matrix.sum_apply, hw]
    | some j => simp [Matrix.sum_apply, mixtureMean]
  | some i =>
    cases b with
    | none => simp [Matrix.sum_apply, mixtureMean]
    | some j =>
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        augmentedSecondMomentMatrix_some_some, mixtureCov_def, withinStudyCov_def,
        betweenStudyCov_def, Matrix.add_apply, outerProd_apply, Pi.sub_apply]
      have hcross : ∑ k : κ, w k * ((μ k i - mixtureMean w μ i) * (μ k j - mixtureMean w μ j)) =
          (∑ k : κ, w k * (μ k i * μ k j)) - mixtureMean w μ i * mixtureMean w μ j := by
        have hexp : ∀ k : κ,
            w k * ((μ k i - mixtureMean w μ i) * (μ k j - mixtureMean w μ j)) =
              w k * (μ k i * μ k j) - (w k * μ k i) * mixtureMean w μ j -
                mixtureMean w μ i * (w k * μ k j) +
                w k * (mixtureMean w μ i * mixtureMean w μ j) := fun k ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hw, one_mul]
        have hi : ∑ k : κ, w k * μ k i = mixtureMean w μ i := rfl
        have hj : ∑ k : κ, w k * μ k j = mixtureMean w μ j := rfl
        rw [hi, hj]; ring
      rw [hcross]
      have hsplit : ∑ k : κ, w k * (S k i j + μ k i * μ k j) =
          (∑ k : κ, w k * S k i j) + ∑ k : κ, w k * (μ k i * μ k j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]; ring

/-- One-hot study + covariate second-moment matrix in arm $w$ under study-effects Model (2)
with $X \perp\!\!\!\perp H$:
$$\tilde A = \begin{pmatrix} \mathrm{diag}(q) & q \mu^{\mathsf{T}} \\
  \mu q^{\mathsf{T}} & S + \mu \mu^{\mathsf{T}} \end{pmatrix}$$
indexed by `κ ⊕ γ`, where $q_k = \mathbb{P}(H = k \mid W = w)$ satisfies $\sum_k q_k = 1$. -/
def studyOneHotSecondMoment [DecidableEq κ] (q : κ → ℝ) (μ : γ → ℝ) (S : Matrix γ γ ℝ) :
    Matrix (κ ⊕ γ) (κ ⊕ γ) ℝ :=
  Matrix.of fun a b ↦
    match a, b with
    | Sum.inl k, Sum.inl l => if k = l then q k else 0
    | Sum.inl k, Sum.inr j => q k * μ j
    | Sum.inr i, Sum.inl k => q k * μ i
    | Sum.inr i, Sum.inr j => S i j + μ i * μ j

lemma studyOneHotSecondMoment_def [DecidableEq κ] (q : κ → ℝ) (μ : γ → ℝ) (S : Matrix γ γ ℝ) :
    studyOneHotSecondMoment q μ S =
      Matrix.of fun a b ↦
        match a, b with
        | Sum.inl k, Sum.inl l => if k = l then q k else 0
        | Sum.inl k, Sum.inr j => q k * μ j
        | Sum.inr i, Sum.inl k => q k * μ i
        | Sum.inr i, Sum.inr j => S i j + μ i * μ j := rfl

lemma studyOneHotSecondMoment_isHermitian [DecidableEq κ] (q : κ → ℝ) (μ : γ → ℝ)
    {S : Matrix γ γ ℝ} (hS : S.IsHermitian) : (studyOneHotSecondMoment q μ S).IsHermitian := by
  ext a b
  cases a with
  | inl k =>
    cases b with
    | inl l =>
      by_cases hkl : k = l
      · subst hkl; simp [studyOneHotSecondMoment]
      · simp [studyOneHotSecondMoment, hkl, Ne.symm hkl]
    | inr j => simp [studyOneHotSecondMoment]
  | inr i =>
    cases b with
    | inl k => simp [studyOneHotSecondMoment]
    | inr j =>
      have hij : S j i = S i j := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hS i) j
      simp [studyOneHotSecondMoment, hij, mul_comm]

/-- Quadratic form of `studyOneHotSecondMoment q μ S`:
$$(u, v)^{\mathsf{T}} \tilde A (u, v) =
\sum_k q_k (u_k + \mu^{\mathsf{T}} v)^2 + v^{\mathsf{T}} S v$$
when $\sum_k q_k = 1$. -/
theorem dotProduct_studyOneHotSecondMoment_mulVec [Fintype κ] [DecidableEq κ] [Fintype γ]
    {q : κ → ℝ} (hqsum : ∑ k : κ, q k = 1) (μ : γ → ℝ) (S : Matrix γ γ ℝ) (w : κ ⊕ γ → ℝ) :
    w ⬝ᵥ (studyOneHotSecondMoment q μ S *ᵥ w) =
      (∑ k : κ, q k * (w (Sum.inl k) + μ ⬝ᵥ fun j ↦ w (Sum.inr j)) ^ 2) +
        (fun j ↦ w (Sum.inr j)) ⬝ᵥ (S *ᵥ fun j ↦ w (Sum.inr j)) := by
  set v : γ → ℝ := fun j ↦ w (Sum.inr j)
  set m : ℝ := μ ⬝ᵥ v
  set sw : ℝ := ∑ k : κ, q k * w (Sum.inl k)
  have h1 : ∑ k : κ, w (Sum.inl k) * ((∑ l : κ, (if k = l then q k else 0) * w (Sum.inl l)) +
      ∑ j : γ, q k * μ j * v j) =
      (∑ k : κ, q k * w (Sum.inl k) ^ 2) + sw * m := by
    have hterm : ∀ k : κ, w (Sum.inl k) * ((∑ l : κ, (if k = l then q k else 0) * w (Sum.inl l)) +
        ∑ j : γ, q k * μ j * v j) =
        q k * w (Sum.inl k) ^ 2 + (q k * w (Sum.inl k)) * m := fun k ↦ by
      have hdiag : ∑ l : κ, (if k = l then q k else 0) * w (Sum.inl l) = q k * w (Sum.inl k) := by
        simp
      have hμv : ∑ j : γ, q k * μ j * v j = q k * m := by
        simp only [m, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiag, hμv]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
  have h2 : ∑ i : γ, v i * ((∑ k : κ, q k * μ i * w (Sum.inl k)) +
      ∑ j : γ, (S i j + μ i * μ j) * v j) =
      sw * m + v ⬝ᵥ (S *ᵥ v) + m ^ 2 := by
    have hrow : ∀ i : γ,
        v i * ((∑ k : κ, q k * μ i * w (Sum.inl k)) + ∑ j : γ, (S i j + μ i * μ j) * v j) =
          (μ i * v i) * sw + v i * (∑ j : γ, S i j * v j) + (μ i * v i) * m := by
      intro i
      have ha : ∑ k : κ, q k * μ i * w (Sum.inl k) = μ i * sw := by
        simp only [sw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hb : ∑ j : γ, (S i j + μ i * μ j) * v j = (∑ j : γ, S i j * v j) + μ i * m := by
        simp only [m, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [ha, hb]; ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hμ : ∑ i : γ, μ i * v i = m := rfl
    have hquad : ∑ i : γ, v i * ∑ j : γ, S i j * v j = v ⬝ᵥ (S *ᵥ v) := rfl
    rw [hμ, hquad]; ring
  have hL : w ⬝ᵥ (studyOneHotSecondMoment q μ S *ᵥ w) =
      (∑ k : κ, q k * w (Sum.inl k) ^ 2) + 2 * (sw * m) + v ⬝ᵥ (S *ᵥ v) + m ^ 2 := by
    have hexpand : w ⬝ᵥ (studyOneHotSecondMoment q μ S *ᵥ w) =
        (∑ k : κ, w (Sum.inl k) * ((∑ l : κ, (if k = l then q k else 0) * w (Sum.inl l)) +
          ∑ j : γ, q k * μ j * v j)) +
        (∑ i : γ, v i * ((∑ k : κ, q k * μ i * w (Sum.inl k)) +
          ∑ j : γ, (S i j + μ i * μ j) * v j)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, studyOneHotSecondMoment, Matrix.of_apply,
        v]
    rw [hexpand, h1, h2]; ring
  have hR : ∑ k : κ, q k * (w (Sum.inl k) + m) ^ 2 =
      (∑ k : κ, q k * w (Sum.inl k) ^ 2) + 2 * (sw * m) + m ^ 2 := by
    have hexp : ∀ k : κ, q k * (w (Sum.inl k) + m) ^ 2 =
        q k * w (Sum.inl k) ^ 2 + 2 * ((q k * w (Sum.inl k)) * m) + q k * m ^ 2 := fun k ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hqsum, one_mul]
    rfl
  rw [hL, hR]; ring

/-- `studyOneHotSecondMoment q μ S` is positive definite whenever `q k > 0`, `∑ q_k = 1`, and
`S.PosDef`. -/
theorem studyOneHotSecondMoment_posDef [Fintype κ] [DecidableEq κ] [Finite γ] {q : κ → ℝ}
    (hq : ∀ k, 0 < q k) (hqsum : ∑ k : κ, q k = 1) (μ : γ → ℝ) {S : Matrix γ γ ℝ}
    (hS : S.PosDef) : (studyOneHotSecondMoment q μ S).PosDef := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨studyOneHotSecondMoment_isHermitian q μ hS.isHermitian, fun w hw ↦ ?_⟩
  rw [star_trivial, dotProduct_studyOneHotSecondMoment_mulVec hqsum μ S w]
  set v : γ → ℝ := fun j ↦ w (Sum.inr j)
  by_cases hv : v = 0
  · have hne : ∃ k : κ, w (Sum.inl k) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw; ext x
      cases x with
      | inl k => exact hall k
      | inr j => exact congr_fun hv j
    obtain ⟨k₀, hk₀⟩ := hne
    have hv0 : v ⬝ᵥ (S *ᵥ v) = 0 := by simp [hv]
    have hμ0 : μ ⬝ᵥ v = 0 := by simp [hv]
    rw [hv0, add_zero]
    have hterm : 0 < q k₀ * (w (Sum.inl k₀) + μ ⬝ᵥ v) ^ 2 := by
      rw [hμ0, add_zero]
      exact mul_pos (hq k₀) (sq_pos_of_ne_zero hk₀)
    have hle : q k₀ * (w (Sum.inl k₀) + μ ⬝ᵥ v) ^ 2 ≤
        ∑ k : κ, q k * (w (Sum.inl k) + μ ⬝ᵥ v) ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ q k * (w (Sum.inl k) + μ ⬝ᵥ v) ^ 2)
        (fun k _ ↦ mul_nonneg (hq k).le (sq_nonneg _)) (Finset.mem_univ k₀)
    linarith
  · have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hv
    have hnn : 0 ≤ ∑ k : κ, q k * (w (Sum.inl k) + μ ⬝ᵥ v) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq k).le (sq_nonneg _)
    linarith

/-- Exact quadratic-form identity for the study-effect adjusted OLS moment matrix:
if `ρ : κ → ℝ` sums to `1`, `q : κ → ℝ` is positive with `∑ q_k = 1`, and `S.PosDef`, then
$$(\rho, \mu)^{\mathsf{T}} \tilde A(q, \mu, S)^{-1} \begin{pmatrix} \rho \\ \mu \end{pmatrix}
  = \sum_{k \in \kappa} \frac{\rho_k^2}{q_k}.$$ -/
theorem dotProduct_studyOneHotSecondMoment_inv [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] {ρ q : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1) (hq : ∀ k, 0 < q k)
    (hqsum : ∑ k : κ, q k = 1) (μ : γ → ℝ) {S : Matrix γ γ ℝ} (hS : S.PosDef) :
    Sum.elim ρ μ ⬝ᵥ ((studyOneHotSecondMoment q μ S)⁻¹ *ᵥ Sum.elim ρ μ) =
      ∑ k : κ, (ρ k) ^ 2 / q k := by
  set A := studyOneHotSecondMoment q μ S
  have hA : A.PosDef := studyOneHotSecondMoment_posDef hq hqsum μ hS
  let u : κ ⊕ γ → ℝ := Sum.elim (fun k ↦ ρ k / q k) 0
  have hAu : A *ᵥ u = Sum.elim ρ μ := by
    ext x
    cases x with
    | inl k =>
      simp only [A, u, mulVec, dotProduct, Fintype.sum_sum_type, studyOneHotSecondMoment,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero]
      have hqk : q k ≠ 0 := (hq k).ne'
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact mul_div_cancel₀ (ρ k) hqk
    | inr i =>
      simp only [A, u, mulVec, dotProduct, Fintype.sum_sum_type, studyOneHotSecondMoment,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero]
      have hterm : ∀ k : κ, q k * μ i * (ρ k / q k) = ρ k * μ i := fun k ↦ by
        have hqk : q k ≠ 0 := (hq k).ne'
        field_simp [hqk]
      simp_rw [hterm, ← Finset.sum_mul, hρsum, one_mul]
  have hinv_eq : A⁻¹ *ᵥ Sum.elim ρ μ = u := by
    rw [← hAu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hA),
      Matrix.one_mulVec]
  rw [hinv_eq]
  simp only [u, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end MixtureMoments

end Papers.arxiv_2410_16870
