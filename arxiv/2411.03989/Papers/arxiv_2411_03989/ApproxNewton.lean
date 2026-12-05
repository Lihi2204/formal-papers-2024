module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03989.DiscreteKKT

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Approximate Block-Diagonal Hessian and Approximate Newton's Method

Formalization of the diagonal approximate penalty Hessian, Loewner dominance, per-sample KKT
decoupling, and the approximate Newton / IRLS iteration in Sections 2.4 and 4.1 of Harbir Antil,
Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization problems with
shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged revision), proved under standard
Lean axioms.

## Main declarations

- **Approximate penalty Hessian & Loewner dominance**: `approxPenaltyDiag`,
  `approxPenaltyDiag_nonneg`, `lqApproxPenaltyHess`, `posSemidef_lqApproxPenaltyHess`,
  `posSemidef_lqApproxPenaltyHess_sub_exact`, `quadForm_lqApproxPenaltyHess_sub_exact_le`,
  `lqApproxPenaltyHess_sub_exact_diag_le`.
- **3×3 KKT decoupling & IRLS iteration**: `lqUnweightedApproxHess`, `lqApproxHess`,
  `lqApproxHess_mulVec_sub_lqGrad`, `decoupledKKTMatrix`, `isUnit_decoupledKKTMatrix`,
  `isUnit_lqApproxHess`, `approxNewtonConverged`, `approxNewtonStep`, `approxNewtonIter`,
  `approxNewtonStep_eq_self_iff_lqGrad_eq_zero`, `approxNewtonStep_beta_zero_exact`,
  `lqDiscreteReducedObjective_approxNewtonStep_le`,
  `lqDiscreteReducedObjective_approxNewtonStep_lt_of_ne`, `exists_approxNewton_fin2_witness`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 501–554 (`\eqref{eq:HessApprox}`, Algorithm 1) and 827: `lqApproxPenaltyHess`,
  `posSemidef_lqApproxPenaltyHess_sub_exact`, `lqApproxHess`, `lqApproxHess_mulVec_sub_lqGrad`,
  `decoupledKKTMatrix`, `approxNewtonStep`, `approxNewtonStep_eq_self_iff_lqGrad_eq_zero`,
  `approxNewtonStep_beta_zero_exact`, `lqDiscreteReducedObjective_approxNewtonStep_le`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2411_03989

open Matrix
open scoped Kronecker
variable {κ ι : Type*}

/-! ### 1. Approximate Diagonal Penalty Hessian and Loewner Sandwich -/

/-- Diagonal entries `β * w_x i / √(∑_j w_ξ j u_{j,i}^2 + ε^2)` of approximate penalty Hessian. -/
def approxPenaltyDiag [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    κ × ι → ℝ := fun ⟨_, i⟩ ↦ β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2)
theorem approxPenaltyDiag_def [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    approxPenaltyDiag w_x w_ξ β ε u =
      fun ⟨_, i⟩ ↦ β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) := by rfl
@[simp, grind =] theorem approxPenaltyDiag_apply [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (β ε : ℝ) (u : κ × ι → ℝ) (j : κ) (i : ι) : approxPenaltyDiag w_x w_ξ β ε u (j, i) =
      β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) := by rfl
theorem approxPenaltyDiag_nonneg [Fintype κ] {w_x : ι → ℝ} {w_ξ : κ → ℝ} {β ε : ℝ}
    (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (u : κ × ι → ℝ) (ji : κ × ι) :
    0 ≤ approxPenaltyDiag w_x w_ξ β ε u ji := by
  rcases ji with ⟨j, i⟩
  exact div_nonneg (mul_nonneg hβ (hw_x i)) (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u i) (sq_pos_of_ne_zero hε))).le

/-- Unweighted diagonal approximate penalty Hessian `diag(approxPenaltyDiag w_x w_ξ β ε u)`. -/
def unweightedApproxPenaltyHess [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  Matrix.diagonal (approxPenaltyDiag w_x w_ξ β ε u)
theorem unweightedApproxPenaltyHess_def [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    unweightedApproxPenaltyHess w_x w_ξ β ε u =
      Matrix.diagonal (approxPenaltyDiag w_x w_ξ β ε u) := by rfl
@[simp, grind =] theorem unweightedApproxPenaltyHess_apply [Fintype κ]
    [DecidableEq κ] [DecidableEq ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ)
    (j j' : κ) (i i' : ι) : unweightedApproxPenaltyHess w_x w_ξ β ε u (j, i) (j', i') =
      if j = j' ∧ i = i' then β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) else 0 := by
  rw [unweightedApproxPenaltyHess_def, Matrix.diagonal_apply]
  by_cases h : j = j' ∧ i = i' <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> simp [*]
theorem unweightedApproxPenaltyHess_eq_blockDiagMatrix [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    unweightedApproxPenaltyHess w_x w_ξ β ε u =
      blockDiagMatrix fun j ↦ Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i) := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp [Matrix.diagonal_apply, ite_and]

section WeightedPenaltyHess
variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Quadrature-weighted approximate diagonal penalty Hessian. -/
def lqApproxPenaltyHess (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    Matrix (κ × ι) (κ × ι) ℝ := weightKronecker w_ξ * unweightedApproxPenaltyHess w_x w_ξ β ε u
theorem lqApproxPenaltyHess_def (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    lqApproxPenaltyHess w_x w_ξ β ε u =
      weightKronecker w_ξ * unweightedApproxPenaltyHess w_x w_ξ β ε u := by rfl
theorem lqApproxPenaltyHess_eq_blockDiagMatrix (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : lqApproxPenaltyHess w_x w_ξ β ε u = blockDiagMatrix fun j ↦
      w_ξ j • Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i) := by
  rw [lqApproxPenaltyHess_def, unweightedApproxPenaltyHess_eq_blockDiagMatrix,
    weightKronecker_mul_blockDiagMatrix]
@[simp, grind =] theorem lqApproxPenaltyHess_apply (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) (j j' : κ) (i i' : ι) :
    lqApproxPenaltyHess w_x w_ξ β ε u (j, i) (j', i') = if j = j' ∧ i = i' then
      w_ξ j * (β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2)) else 0 := by
  rw [lqApproxPenaltyHess_eq_blockDiagMatrix]; simp [Matrix.diagonal_apply, ite_and]
@[simp] theorem lqApproxPenaltyHess_transpose (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : (lqApproxPenaltyHess w_x w_ξ β ε u)ᵀ = lqApproxPenaltyHess w_x w_ξ β ε u := by
  rw [lqApproxPenaltyHess_eq_blockDiagMatrix, blockDiagMatrix_transpose]
  congr 1; ext j; rw [Matrix.transpose_smul, Matrix.diagonal_transpose]
theorem isSymm_lqApproxPenaltyHess (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    (lqApproxPenaltyHess w_x w_ξ β ε u).IsSymm := lqApproxPenaltyHess_transpose w_x w_ξ β ε u
@[simp] theorem unweightedApproxPenaltyHess_mulVec_self (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) :
    unweightedApproxPenaltyHess w_x w_ξ β ε u *ᵥ u = lqUnweightedPenaltyGrad w_x w_ξ β ε u := by
  ext ⟨j, i⟩; rw [unweightedApproxPenaltyHess_def, Matrix.mulVec_diagonal, approxPenaltyDiag_apply,
    lqSpatialNormSq_apply, lqUnweightedPenaltyGrad_apply]; ring
@[simp] theorem lqApproxPenaltyHess_mulVec_self (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : lqApproxPenaltyHess w_x w_ξ β ε u *ᵥ u = lqPenaltyGrad w_x w_ξ β ε u := by
  rw [lqApproxPenaltyHess_def, ← Matrix.mulVec_mulVec, unweightedApproxPenaltyHess_mulVec_self,
    ← lqPenaltyGrad_eq_weightKronecker_mulVec]
theorem posSemidef_lqApproxPenaltyHess {w_x : ι → ℝ} {w_ξ : κ → ℝ} {β ε : ℝ}
    (u : κ × ι → ℝ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) : (lqApproxPenaltyHess w_x w_ξ β ε u).PosSemidef := by
  rw [lqApproxPenaltyHess_eq_blockDiagMatrix, posSemidef_blockDiagMatrix_iff]
  exact fun j ↦ (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    approxPenaltyDiag_nonneg hβ hw_x hw_ξ hε u (j, i)).smul (hw_ξ j)
private lemma quadForm_lqApproxPenaltyHess (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u v : κ × ι → ℝ) : v ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε u *ᵥ v) =
      ∑ i : ι, (β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2)) *
        lqSpatialNormSq w_ξ v i := by
  rw [lqApproxPenaltyHess_eq_blockDiagMatrix, dotProduct_blockDiagMatrix_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_diagonal, dotProduct, smul_eq_mul, Pi.smul_apply,
    approxPenaltyDiag_apply, lqSpatialNormSq_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
theorem lqApproxPenaltyHess_sub_exact_apply (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) (j j' : κ) (i i' : ι) :
    (lqApproxPenaltyHess w_x w_ξ β ε u - lqExactPenaltyHess w_x w_ξ β ε u) (j, i) (j', i') =
      if i = i' then β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) /
        Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ^ 3 else 0 := by
  simp only [Matrix.sub_apply, lqApproxPenaltyHess_apply, lqExactPenaltyHess_apply,
    lqSpatialNormSq_apply]
  by_cases hi : i = i' <;> [subst hi; simp [hi]]
  by_cases hj : j = j' <;> [subst hj; skip] <;> simp [*]; ring
theorem quadForm_lqApproxPenaltyHess_sub_exact (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u v : κ × ι → ℝ) :
    v ⬝ᵥ ((lqApproxPenaltyHess w_x w_ξ β ε u - lqExactPenaltyHess w_x w_ξ β ε u) *ᵥ v) =
      ∑ i : ι, (β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ^ 3) *
        (∑ j : κ, w_ξ j * u (j, i) * v (j, i)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  simp only [lqApproxPenaltyHess_sub_exact_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow (j : κ) : (∑ j' : κ, ∑ i' : ι,
      (if i = i' then β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) /
        Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ^ 3 else 0) * v (j', i')) =
      (β * w_x i * w_ξ j * u (j, i) / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ^ 3) *
        ∑ j' : κ, w_ξ j' * u (j', i) * v (j', i) := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by simp only [↓reduceIte]; ring
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [Ne.symm hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc _ = ∑ j : κ, (β * w_x i / Real.sqrt (lqSpatialNormSq w_ξ u i + ε ^ 2) ^ 3) *
          (w_ξ j * u (j, i) * v (j, i)) * ∑ j' : κ, w_ξ j' * u (j', i) * v (j', i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]; ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Loewner dominance: `(lqApproxPenaltyHess - lqExactPenaltyHess).PosSemidef`. -/
theorem posSemidef_lqApproxPenaltyHess_sub_exact {w_x : ι → ℝ} {w_ξ : κ → ℝ} {β ε : ℝ}
    (u : κ × ι → ℝ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) :
    (lqApproxPenaltyHess w_x w_ξ β ε u - lqExactPenaltyHess w_x w_ξ β ε u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      lqApproxPenaltyHess_transpose, lqExactPenaltyHess_transpose]
  · simp only [star_trivial, quadForm_lqApproxPenaltyHess_sub_exact]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (mul_nonneg hβ (hw_x i)) ?_)
      (sq_nonneg _)
    exact (pow_pos (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u i) (sq_pos_of_ne_zero hε))) 3).le
private lemma div_sqrt_cubed_le {c s a b : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hab : a ≤ s * b) :
    c / Real.sqrt s ^ 3 * a ≤ c / Real.sqrt s * b := by
  have hr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  calc c / Real.sqrt s ^ 3 * a ≤ c / Real.sqrt s ^ 3 * (Real.sqrt s ^ 2 * b) :=
        mul_le_mul_of_nonneg_left (by rwa [Real.sq_sqrt hs.le]) (by positivity)
    _ = c / Real.sqrt s * b := by field_simp [hr]
theorem quadForm_lqApproxPenaltyHess_sub_exact_le {w_x : ι → ℝ} {w_ξ : κ → ℝ} {β ε : ℝ}
    (u v : κ × ι → ℝ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) :
    v ⬝ᵥ ((lqApproxPenaltyHess w_x w_ξ β ε u - lqExactPenaltyHess w_x w_ξ β ε u) *ᵥ v) ≤
      v ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε u *ᵥ v) := by
  rw [quadForm_lqApproxPenaltyHess_sub_exact, quadForm_lqApproxPenaltyHess]
  refine Finset.sum_le_sum fun i _ ↦ div_sqrt_cubed_le (mul_nonneg hβ (hw_x i))
    (add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u i) (sq_pos_of_ne_zero hε)) ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun j ↦ Real.sqrt (w_ξ j) * u (j, i)) (fun j ↦ Real.sqrt (w_ξ j) * v (j, i))
  have hfg : (∑ j : κ, (Real.sqrt (w_ξ j) * u (j, i)) * (Real.sqrt (w_ξ j) * v (j, i))) =
      ∑ j : κ, w_ξ j * u (j, i) * v (j, i) := Finset.sum_congr rfl fun j _ ↦ by
    calc _ = Real.sqrt (w_ξ j) ^ 2 * u (j, i) * v (j, i) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw_ξ j)]
  have hsq (z : κ × ι → ℝ) : (∑ j : κ, (Real.sqrt (w_ξ j) * z (j, i)) ^ 2) =
      lqSpatialNormSq w_ξ z i := by
    rw [lqSpatialNormSq_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_ξ j)]
  rw [hfg, hsq u, hsq v] at h; linarith [mul_nonneg (sq_nonneg ε) (lqSpatialNormSq_nonneg hw_ξ v i)]
theorem lqApproxPenaltyHess_sub_exact_diag_le {w_x : ι → ℝ} {w_ξ : κ → ℝ} {β ε : ℝ}
    (u : κ × ι → ℝ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) (j : κ) (i : ι) :
    (lqApproxPenaltyHess w_x w_ξ β ε u - lqExactPenaltyHess w_x w_ξ β ε u) (j, i) (j, i) ≤
      w_ξ j * unweightedApproxPenaltyHess w_x w_ξ β ε u (j, i) (j, i) := by
  simp only [lqApproxPenaltyHess_sub_exact_apply, unweightedApproxPenaltyHess_apply, and_self,
    ↓reduceIte]
  have hsingle : w_ξ j * (u (j, i)) ^ 2 ≤ lqSpatialNormSq w_ξ u i + ε ^ 2 := by
    rw [lqSpatialNormSq_apply]
    linarith [sq_nonneg ε, Finset.single_le_sum (f := fun j' ↦ w_ξ j' * (u (j', i)) ^ 2)
      (fun j' _ ↦ mul_nonneg (hw_ξ j') (sq_nonneg _)) (Finset.mem_univ j)]
  convert div_sqrt_cubed_le (c := β * w_x i * w_ξ j) (a := w_ξ j * (u (j, i)) ^ 2) (b := 1)
    (mul_nonneg (mul_nonneg hβ (hw_x i)) (hw_ξ j))
    (add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u i) (sq_pos_of_ne_zero hε))
    (by linarith) using 1 <;> ring
end WeightedPenaltyHess

/-! ### 2. 3×3 Approximate KKT Hessian, Weight Cancellation, and IRLS RHS (`sparsity2.tex`, 510) -/

/-- Three-block Kronecker quadrature-weight matrix `I_3 ⊗ W` on `((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)`. -/
def blockWeight3 [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    Matrix (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) ℝ :=
  fromBlocks3 (weightKronecker w_ξ) 0 0 0 (weightKronecker w_ξ) 0 0 0 (weightKronecker w_ξ)
theorem blockWeight3_def [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    (blockWeight3 w_ξ : Matrix (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) ℝ) =
      fromBlocks3 (weightKronecker w_ξ) 0 0 0 (weightKronecker w_ξ) 0 0 0
        (weightKronecker w_ξ) := by rfl
/-- Unweighted 3×3 block approximate KKT Hessian obtained after factoring out `blockWeight3 w_ξ`. -/
def lqUnweightedApproxHess [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (u : κ × ι → ℝ) :
    Matrix (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) ℝ :=
  fromBlocks3 ((1 : Matrix κ κ ℝ) ⊗ₖ M_y) 0 (-(blockDiagMatrix A)ᵀ) 0
    (α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u) + unweightedApproxPenaltyHess w_x w_ξ β ε u)
    (blockDiagMatrix B)ᵀ (-blockDiagMatrix A) (blockDiagMatrix B) 0
theorem lqUnweightedApproxHess_def [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (u : κ × ι → ℝ) : lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u =
      fromBlocks3 ((1 : Matrix κ κ ℝ) ⊗ₖ M_y) 0 (-(blockDiagMatrix A)ᵀ) 0
        (α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u) + unweightedApproxPenaltyHess w_x w_ξ β ε u)
        (blockDiagMatrix B)ᵀ (-blockDiagMatrix A) (blockDiagMatrix B) 0 := by rfl

section ApproxKKTHess
variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
@[simp, grind =] theorem blockWeight3_mulVec_vec3 (w_ξ : κ → ℝ) (y u lam : κ × ι → ℝ) :
    blockWeight3 w_ξ *ᵥ vec3 y u lam =
      vec3 (weightKronecker w_ξ *ᵥ y) (weightKronecker w_ξ *ᵥ u) (weightKronecker w_ξ *ᵥ lam) := by
  rw [blockWeight3_def, Matrix.fromBlocks3_mulVec_vec3]; simp
theorem isUnit_blockWeight3_of_ne_zero {w_ξ : κ → ℝ} (hw : ∀ j : κ, w_ξ j ≠ 0) :
    IsUnit (blockWeight3 (ι := ι) w_ξ) := by
  rw [blockWeight3_def, Matrix.isUnit_fromBlocks3_diagonal_iff]
  have hW := isUnit_weightKronecker_of_ne_zero (ι := ι) hw; exact ⟨hW, hW, hW⟩
@[simp, grind =] theorem lqUnweightedApproxHess_mulVec_vec3 (M_y M_u : Matrix ι ι ℝ)
    (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u0 y u lam : κ × ι → ℝ) :
    lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u0 *ᵥ vec3 y u lam =
      vec3 (((1 : Matrix κ κ ℝ) ⊗ₖ M_y) *ᵥ y - (blockDiagMatrix A)ᵀ *ᵥ lam)
        ((α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u) + unweightedApproxPenaltyHess w_x w_ξ β ε u0) *ᵥ u +
          (blockDiagMatrix B)ᵀ *ᵥ lam)
        (-blockDiagMatrix A *ᵥ y + blockDiagMatrix B *ᵥ u) := by
  rw [lqUnweightedApproxHess_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec, sub_eq_add_neg]

/-- Approximate 3×3 block KKT Hessian `(I_3 ⊗ W) * lqUnweightedApproxHess`. -/
def lqApproxHess (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (α β ε : ℝ) (u : κ × ι → ℝ) :
    Matrix (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) ℝ :=
  blockWeight3 w_ξ * lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u
theorem lqApproxHess_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ)
    (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) : lqApproxHess M_y M_u A B w_x w_ξ α β ε u =
      blockWeight3 w_ξ * lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u := by rfl
theorem lqApproxHess_eq_fromBlocks3 (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) :
    lqApproxHess M_y M_u A B w_x w_ξ α β ε u =
      fromBlocks3 (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) 0
        (-weightKronecker w_ξ * (blockDiagMatrix A)ᵀ) 0
        (α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
          lqApproxPenaltyHess w_x w_ξ β ε u)
        (weightKronecker w_ξ * (blockDiagMatrix B)ᵀ) (-weightKronecker w_ξ * blockDiagMatrix A)
        (weightKronecker w_ξ * blockDiagMatrix B) 0 := by
  rw [lqApproxHess_def, blockWeight3_def, lqUnweightedApproxHess_def, Matrix.fromBlocks3_mul]
  simp [Matrix.mul_add, lqApproxPenaltyHess_def]
theorem lqGrad_eq_blockWeight3_mulVec (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s = blockWeight3 w_ξ *ᵥ vec3
      (((1 : Matrix κ κ ℝ) ⊗ₖ M_y) *ᵥ blockY s - (blockDiagMatrix A)ᵀ *ᵥ blockLam s - y_d)
      ((α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ blockU s + (blockDiagMatrix B)ᵀ *ᵥ blockLam s +
        lqUnweightedPenaltyGrad w_x w_ξ β ε (blockU s))
      (-blockDiagMatrix A *ᵥ blockY s + blockDiagMatrix B *ᵥ blockU s + f) := by
  rw [lqGrad_def, lqGradY_def, lqGradU_def, lqGradLam_def, blockWeight3_mulVec_vec3]
/-- IRLS right-hand-side cancellation
`lqApproxHess *ᵥ s - lqGrad = blockWeight3 *ᵥ vec3 y_d 0 (-f)`. -/
theorem lqApproxHess_mulVec_sub_lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    lqApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s) *ᵥ s -
        lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s = blockWeight3 w_ξ *ᵥ vec3 y_d 0 (-f) := by
  conv_lhs => arg 1; rw [lqApproxHess_def, ← mulVec_mulVec, ← vec3_block_eq s,
    lqUnweightedApproxHess_mulVec_vec3]
  rw [blockU_vec3, Matrix.add_mulVec, unweightedApproxPenaltyHess_mulVec_self,
    lqGrad_eq_blockWeight3_mulVec, ← Matrix.mulVec_sub, Matrix.vec3_sub]
  congr 1; ext x; rcases x with (ji | ji) | ji <;>
    simp [Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr]; ring
/-- Quadrature-weight cancellation of `blockWeight3 w_ξ` when `∀ j, w_ξ j ≠ 0`. -/
theorem lqApproxHess_system_iff_unweighted (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) {w_ξ : κ → ℝ} (hw : ∀ j : κ, w_ξ j ≠ 0) (α β ε : ℝ)
    (s s_next : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    lqApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s) *ᵥ s_next =
        lqApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s) *ᵥ s -
          lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s ↔
      lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s) *ᵥ s_next = vec3 y_d 0 (-f) := by
  rw [lqApproxHess_mulVec_sub_lqGrad, lqApproxHess_def, ← Matrix.mulVec_mulVec]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_blockWeight3_of_ne_zero hw)).eq_iff
end ApproxKKTHess

/-! ### 3. Per-Sample Stochastic Decoupling and Solvability (`sparsity2.tex`, line 546) -/

/-- Single-sample 3×3 KKT matrix on `((ι ⊕ ι) ⊕ ι)` for stochastic realization `j : κ`. -/
def decoupledKKTMatrix [Fintype κ] [DecidableEq ι] (M_y M_u : Matrix ι ι ℝ)
    (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) (j : κ) :
    Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℝ :=
  fromBlocks3 M_y 0 (-(A j)ᵀ) 0
    (α • M_u + Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i))
    (B j)ᵀ (-A j) (B j) 0
theorem decoupledKKTMatrix_def [Fintype κ] [DecidableEq ι] (M_y M_u : Matrix ι ι ℝ)
    (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) (j : κ) :
    decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j = fromBlocks3 M_y 0 (-(A j)ᵀ) 0
      (α • M_u + Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i))
      (B j)ᵀ (-A j) (B j) 0 := by rfl
@[simp, grind =] theorem decoupledKKTMatrix_mulVec_vec3 [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (α β ε : ℝ) (u : κ × ι → ℝ) (j : κ) (dy du dlam : ι → ℝ) :
    decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j *ᵥ vec3 dy du dlam =
      vec3 (M_y *ᵥ dy - (A j)ᵀ *ᵥ dlam)
        ((α • M_u + Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i)) *ᵥ du +
          (B j)ᵀ *ᵥ dlam) (-A j *ᵥ dy + B j *ᵥ du) := by
  rw [decoupledKKTMatrix_def, fromBlocks3_mulVec_vec3]; simp [neg_mulVec, sub_eq_add_neg]

/-- Nonsingularity of `decoupledKKTMatrix ... j` under standard LQ coercivity. -/
theorem isUnit_decoupledKKTMatrix [Fintype κ] [Fintype ι] [DecidableEq ι]
    {M_y M_u : Matrix ι ι ℝ} {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (u : κ × ι → ℝ) (j : κ)
    (hA : IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i)
    (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0) :
    IsUnit (decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun s₁ s₂ hs ↦ sub_eq_zero.mp ?_
  have hzero : decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j *ᵥ (s₁ - s₂) = 0 := by
    rw [Matrix.mulVec_sub, hs, sub_self]
  let dy : ι → ℝ := fun i ↦ (s₁ - s₂) (Sum.inl (Sum.inl i))
  let du : ι → ℝ := fun i ↦ (s₁ - s₂) (Sum.inl (Sum.inr i))
  let dlam : ι → ℝ := fun i ↦ (s₁ - s₂) (Sum.inr i)
  have hs_eq : vec3 dy du dlam = s₁ - s₂ := Matrix.vec3_surjective (s₁ - s₂)
  rw [← hs_eq, decoupledKKTMatrix_mulVec_vec3, Matrix.vec3_eq_zero_iff] at hzero
  obtain ⟨eq1, eq2, eq3⟩ := hzero
  let Q_u := α • M_u + Matrix.diagonal fun i ↦ approxPenaltyDiag w_x w_ξ β ε u (j, i)
  have hQu_pd : Q_u.PosDef := (hMu.smul hα).add_posSemidef
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ approxPenaltyDiag_nonneg hβ hw_x hw_ξ hε u (j, i))
  have h1 : M_y *ᵥ dy = (A j)ᵀ *ᵥ dlam := sub_eq_zero.mp eq1
  have h2 : Q_u *ᵥ du = -((B j)ᵀ *ᵥ dlam) := eq_neg_of_add_eq_zero_left eq2
  have h3 : A j *ᵥ dy = B j *ᵥ du := sub_eq_zero.mp <| funext fun i ↦ by
    have hi := congrFun eq3 i
    simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.zero_apply] at *; linarith
  have hadj (M : Matrix ι ι ℝ) (v : ι → ℝ) : v ⬝ᵥ (Mᵀ *ᵥ dlam) = (M *ᵥ v) ⬝ᵥ dlam := by
    rw [dotProduct_mulVec, Matrix.vecMul_transpose]
  have hsum0 : dy ⬝ᵥ (M_y *ᵥ dy) + du ⬝ᵥ (Q_u *ᵥ du) = 0 := by
    rw [h1, h2, hadj (A j) dy, dotProduct_neg, hadj (B j) du, h3, add_neg_cancel]
  have hdu0 : du = 0 := by
    by_contra hne
    linarith [show 0 ≤ dy ⬝ᵥ (M_y *ᵥ dy) by
        simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hMy).2 dy,
      show 0 < du ⬝ᵥ (Q_u *ᵥ du) by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQu_pd).2 hne]
  have hdy0 : dy = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hA
    (by rw [h3, hdu0, Matrix.mulVec_zero, Matrix.mulVec_zero])
  have hAT_unit : IsUnit (A j)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hdlam0 : dlam = 0 := Matrix.mulVec_injective_iff_isUnit.mpr hAT_unit
    (by rw [← h1, hdy0, Matrix.mulVec_zero, Matrix.mulVec_zero])
  rw [← hs_eq, hdy0, hdu0, hdlam0, Matrix.vec3_zero]

section FullDecoupling
variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
theorem lqUnweightedApproxHess_mulVec_vec3_eq_iff_forall_j (M_y M_u : Matrix ι ι ℝ)
    (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (u y' u' lam' r_y r_u r_lam : κ × ι → ℝ) :
    lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u *ᵥ vec3 y' u' lam' = vec3 r_y r_u r_lam ↔
      ∀ j : κ, decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j *ᵥ
          vec3 (fun i ↦ y' (j, i)) (fun i ↦ u' (j, i)) (fun i ↦ lam' (j, i)) =
        vec3 (fun i ↦ r_y (j, i)) (fun i ↦ r_u (j, i)) (fun i ↦ r_lam (j, i)) := by
  simp only [lqUnweightedApproxHess_mulVec_vec3, decoupledKKTMatrix_mulVec_vec3,
    Matrix.vec3_ext_iff]
  simp only [funext_iff, Prod.forall, Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply,
    Matrix.smul_mulVec, Pi.smul_apply, Matrix.neg_mulVec, Pi.neg_apply,
    one_kronecker_eq_blockDiagMatrix, unweightedApproxPenaltyHess_eq_blockDiagMatrix,
    blockDiagMatrix_transpose, blockDiagMatrix_mulVec, forall_and]
theorem approxNewtonUnweighted_iff_forall_j (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u y' u' lam' : κ × ι → ℝ) :
    lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u *ᵥ vec3 y' u' lam' = vec3 y_d 0 (-f) ↔
      ∀ j : κ, decoupledKKTMatrix M_y M_u A B w_x w_ξ α β ε u j *ᵥ
          vec3 (fun i ↦ y' (j, i)) (fun i ↦ u' (j, i)) (fun i ↦ lam' (j, i)) =
        vec3 (fun i ↦ y_d (j, i)) 0 (fun i ↦ -f (j, i)) :=
  lqUnweightedApproxHess_mulVec_vec3_eq_iff_forall_j M_y M_u A B w_x w_ξ α β ε u y' u' lam'
    y_d 0 (-f)
theorem isUnit_lqUnweightedApproxHess {M_y M_u : Matrix ι ι ℝ} {A : κ → Matrix ι ι ℝ}
    (B : κ → Matrix ι ι ℝ) {w_x : ι → ℝ} {w_ξ : κ → ℝ} {α β ε : ℝ} (u : κ × ι → ℝ)
    (hA : ∀ j : κ, IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i)
    (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0) :
    IsUnit (lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun s₁ s₂ hs ↦ sub_eq_zero.mp ?_
  have hzero : lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε u *ᵥ (s₁ - s₂) = 0 := by
    rw [Matrix.mulVec_sub, hs, sub_self]
  rw [← vec3_block_eq (s₁ - s₂), ← vec3_zero, lqUnweightedApproxHess_mulVec_vec3_eq_iff_forall_j]
    at hzero
  rw [← vec3_block_eq (s₁ - s₂), Matrix.vec3_eq_zero_iff]
  have hslice (j : κ) : vec3 (fun i ↦ blockY (s₁ - s₂) (j, i)) (fun i ↦ blockU (s₁ - s₂) (j, i))
      (fun i ↦ blockLam (s₁ - s₂) (j, i)) = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (isUnit_decoupledKKTMatrix B u j (hA j) hMy hMu hα hβ hw_x hw_ξ hε)
      (by rw [Matrix.mulVec_zero, ← Matrix.vec3_zero]; exact hzero j)
  exact ⟨funext fun ⟨j, i⟩ ↦ congrFun (Matrix.vec3_eq_zero_iff.mp (hslice j)).1 i,
    funext fun ⟨j, i⟩ ↦ congrFun (Matrix.vec3_eq_zero_iff.mp (hslice j)).2.1 i,
    funext fun ⟨j, i⟩ ↦ congrFun (Matrix.vec3_eq_zero_iff.mp (hslice j)).2.2 i⟩
theorem isUnit_lqApproxHess {M_y M_u : Matrix ι ι ℝ} {A : κ → Matrix ι ι ℝ}
    (B : κ → Matrix ι ι ℝ) {w_x : ι → ℝ} {w_ξ : κ → ℝ} {α β ε : ℝ} (u : κ × ι → ℝ)
    (hA : ∀ j : κ, IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i)
    (hw_ξ : ∀ j : κ, 0 < w_ξ j) (hε : ε ≠ 0) :
    IsUnit (lqApproxHess M_y M_u A B w_x w_ξ α β ε u) :=
  (isUnit_blockWeight3_of_ne_zero fun j ↦ (hw_ξ j).ne').mul
    (isUnit_lqUnweightedApproxHess B u hA hMy hMu hα hβ hw_x (fun j ↦ (hw_ξ j).le) hε)
end FullDecoupling

/-! ### 4. Approximate Newton Iterates, Fixed-Point ↔ KKT, `β = 0` Exactness, and IRLS Descent -/

/-- Relative iterate stopping criterion `‖s_next - s_prev‖ ≤ tol * ‖s_next‖`. -/
def approxNewtonConverged {γ : Type*} [SeminormedAddCommGroup γ] (tol : ℝ) (s_prev s_next : γ) :
    Prop := ‖s_next - s_prev‖ ≤ tol * ‖s_next‖
theorem approxNewtonConverged_def {γ : Type*} [SeminormedAddCommGroup γ] (tol : ℝ) (s₀ s₁ : γ) :
    approxNewtonConverged tol s₀ s₁ = (‖s₁ - s₀‖ ≤ tol * ‖s₁‖) := by rfl
@[simp, grind =] theorem approxNewtonConverged_iff {γ : Type*} [SeminormedAddCommGroup γ]
    (tol : ℝ) (s₀ s₁ : γ) : approxNewtonConverged tol s₀ s₁ ↔ ‖s₁ - s₀‖ ≤ tol * ‖s₁‖ := by rfl
/-- Discrete control-to-state map `u ↦ y(u)` solving `A j *ᵥ y_j = B j *ᵥ u_j + f_j` per sample. -/
def lqDiscreteState [Fintype ι] [DecidableEq ι] (A B : κ → Matrix ι ι ℝ) (f u : κ × ι → ℝ) :
    κ × ι → ℝ := fun ⟨j, i⟩ ↦ ((A j)⁻¹ *ᵥ (B j *ᵥ (fun i' ↦ u (j, i')) + fun i' ↦ f (j, i'))) i
theorem lqDiscreteState_def [Fintype ι] [DecidableEq ι] (A B : κ → Matrix ι ι ℝ) (f u : κ × ι → ℝ) :
    lqDiscreteState A B f u =
      fun ⟨j, i⟩ ↦ ((A j)⁻¹ *ᵥ (B j *ᵥ (fun i' ↦ u (j, i')) + fun i' ↦ f (j, i'))) i := by rfl
@[simp, grind =] theorem lqDiscreteState_apply [Fintype ι] [DecidableEq ι]
    (A B : κ → Matrix ι ι ℝ) (f u : κ × ι → ℝ) (j : κ) (i : ι) : lqDiscreteState A B f u (j, i) =
      ((A j)⁻¹ *ᵥ (B j *ᵥ (fun i' ↦ u (j, i')) + fun i' ↦ f (j, i'))) i := by rfl
/-- Discrete reduced objective `J_h(u) = lqDiscreteObjective ... (lqDiscreteState A B f u) u`. -/
def lqDiscreteReducedObjective [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) : ℝ :=
  lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε (lqDiscreteState A B f u) u
theorem lqDiscreteReducedObjective_def [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) :
    lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε u =
      lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε (lqDiscreteState A B f u) u := by rfl
private lemma lqDiscreteState_constraint [Fintype ι] [DecidableEq ι]
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (f u : κ × ι → ℝ) (j : κ) (hAj : IsUnit (A j)) :
    A j *ᵥ (fun i ↦ lqDiscreteState A B f u (j, i)) =
      B j *ᵥ (fun i ↦ u (j, i)) + fun i ↦ f (j, i) := by
  change A j *ᵥ ((A j)⁻¹ *ᵥ _) = _
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hAj), one_mulVec]
theorem lqDiscreteReducedObjective_eq_lagrangian [Fintype κ] [Fintype ι] [DecidableEq ι]
    (M_y M_u : Matrix ι ι ℝ) {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u lam : κ × ι → ℝ) (hA : ∀ j : κ, IsUnit (A j)) :
    lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε u =
      lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε (lqDiscreteState A B f u) u lam := by
  rw [lqDiscreteReducedObjective_def, lqDiscreteObjective_def, lqDiscreteLagrangian_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lqDiscreteState_constraint B f u j (hA j), add_sub_cancel_left, sub_self, dotProduct_zero,
    sub_zero]

section Iterates
variable [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
/-- Single approximate Newton / IRLS step with unit step size. -/
def approxNewtonStep (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ :=
  (lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s))⁻¹ *ᵥ vec3 y_d 0 (-f)
theorem approxNewtonStep_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) : approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s =
      (lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s))⁻¹ *ᵥ vec3 y_d 0 (-f) := by rfl
/-- `k`-fold iterate `s^{[k]}` of `approxNewtonStep` starting from `s₀`. -/
def approxNewtonIter (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (k : ℕ) : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ :=
  (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε)^[k] s₀
theorem approxNewtonIter_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (k : ℕ) :
    approxNewtonIter M_y M_u A B y_d f w_x w_ξ α β ε s₀ k =
      (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε)^[k] s₀ := by rfl
@[simp] theorem approxNewtonIter_zero (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    approxNewtonIter M_y M_u A B y_d f w_x w_ξ α β ε s₀ 0 = s₀ := Function.iterate_zero_apply _ _
theorem approxNewtonIter_succ (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (k : ℕ) :
    approxNewtonIter M_y M_u A B y_d f w_x w_ξ α β ε s₀ (k + 1) =
      approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε
        (approxNewtonIter M_y M_u A B y_d f w_x w_ξ α β ε s₀ k) :=
  Function.iterate_succ_apply' _ _ _
theorem lqUnweightedApproxHess_mulVec_approxNewtonStep {M_y M_u : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)
    (hA : ∀ j : κ, IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i)
    (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0) :
    lqUnweightedApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s) *ᵥ
        approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s = vec3 y_d 0 (-f) := by
  have hU := isUnit_lqUnweightedApproxHess B (blockU s) hA hMy hMu hα hβ hw_x hw_ξ hε
  rw [approxNewtonStep_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.one_mulVec]

/-- Fixed points of `approxNewtonStep` coincide with KKT stationary points `lqGrad ... s = 0`. -/
theorem approxNewtonStep_eq_self_iff_lqGrad_eq_zero {M_y M_u : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)
    (hA : ∀ j : κ, IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i)
    (hw_ξ : ∀ j : κ, 0 < w_ξ j) (hε : ε ≠ 0) :
    approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s = s ↔
      lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s = 0 := by
  have hw_nn : ∀ j : κ, 0 ≤ w_ξ j := fun j ↦ (hw_ξ j).le
  have hU := isUnit_lqUnweightedApproxHess B (blockU s) hA hMy hMu hα hβ hw_x hw_nn hε
  have hstep :=
    lqUnweightedApproxHess_mulVec_approxNewtonStep B y_d f s hA hMy hMu hα hβ hw_x hw_nn hε
  rw [← (Matrix.mulVec_injective_iff_isUnit.mpr hU).eq_iff, hstep, eq_comm,
    ← lqApproxHess_system_iff_unweighted M_y M_u A B y_d f w_x (fun j ↦ (hw_ξ j).ne') α β ε s s,
    eq_comm, sub_eq_self]
/-- One-step linear exactness at `β = 0` for any initial guess `s₀`. -/
theorem approxNewtonStep_beta_zero_exact {M_y M_u : Matrix ι ι ℝ} {A : κ → Matrix ι ι ℝ}
    (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ} {w_ξ : κ → ℝ} {α ε : ℝ}
    (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)
    (hA : ∀ j : κ, IsUnit (A j)) (hMy : M_y.PosSemidef) (hMu : M_u.PosDef)
    (hα : 0 < α) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 < w_ξ j) (hε : ε ≠ 0) :
    let s₁ := approxNewtonStep M_y M_u A B y_d f w_x w_ξ α 0 ε s₀
    lqGrad M_y M_u A B y_d f w_x w_ξ α 0 ε s₁ = 0 ∧
      approxNewtonStep M_y M_u A B y_d f w_x w_ξ α 0 ε s₁ = s₁ ∧
      ∀ tol : ℝ, 0 ≤ tol →
        approxNewtonConverged tol s₁ (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α 0 ε s₁) := by
  intro s₁
  have h0 (u : κ × ι → ℝ) : unweightedApproxPenaltyHess w_x w_ξ 0 ε u = 0 := by
    ext ⟨j, i⟩ ⟨j', i'⟩; simp
  have hs₁_fp : approxNewtonStep M_y M_u A B y_d f w_x w_ξ α 0 ε s₁ = s₁ := by
    dsimp only [s₁]; simp only [approxNewtonStep_def, lqUnweightedApproxHess_def, h0]
  refine ⟨(approxNewtonStep_eq_self_iff_lqGrad_eq_zero B y_d f s₁ hA hMy hMu hα le_rfl hw_x
      hw_ξ hε).mp hs₁_fp, hs₁_fp, fun tol htol ↦ ?_⟩
  rw [approxNewtonConverged_iff, hs₁_fp, sub_self, norm_zero]; exact mul_nonneg htol (norm_nonneg _)
private lemma lqPenalty_sub_le_half_quadForm_approxPenaltyHess (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (β ε : ℝ) (hβ : 0 ≤ β) (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (hε : ε ≠ 0) (u₀ u₁ : κ × ι → ℝ) :
    lqPenalty w_x w_ξ β ε u₁ - lqPenalty w_x w_ξ β ε u₀ ≤
      (1 / 2 : ℝ) * (u₁ ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε u₀ *ᵥ u₁)) -
        (1 / 2 : ℝ) * (u₀ ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε u₀ *ᵥ u₀)) := by
  have hquad (u : κ × ι → ℝ) : (1 / 2 : ℝ) * (u ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε u₀ *ᵥ u)) =
      β * ∑ i : ι, w_x i * (lqSpatialNormSq w_ξ u i /
        (2 * Real.sqrt (lqSpatialNormSq w_ξ u₀ i + ε ^ 2))) := by
    rw [quadForm_lqApproxPenaltyHess, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (2 : ℝ), ← div_div]; ring
  rw [lqPenalty_def, lqPenalty_def, hquad u₁, hquad u₀, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ
  simp only [← lqSpatialNormSq_apply]; rw [← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw_x i)
  let a := lqSpatialNormSq w_ξ u₁ i + ε ^ 2; let b := lqSpatialNormSq w_ξ u₀ i + ε ^ 2
  have ha : 0 ≤ a := add_nonneg (lqSpatialNormSq_nonneg hw_ξ u₁ i) (sq_nonneg ε)
  have hb : 0 < b := add_pos_of_nonneg_of_pos (lqSpatialNormSq_nonneg hw_ξ u₀ i)
    (sq_pos_of_ne_zero hε)
  have hrb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rw [← sub_div]; refine (le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt b)).mpr ?_
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb.le,
    show a - b = lqSpatialNormSq w_ξ u₁ i - lqSpatialNormSq w_ξ u₀ i by dsimp only [a, b]; ring]
private lemma quadForm_decomp_symm {γ : Type*} [Fintype γ] {Q : Matrix γ γ ℝ}
    (hQ : Q.IsSymm) (x₁ x₀ : γ → ℝ) : (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Q *ᵥ x₀)) -
      (1 / 2 : ℝ) * (x₁ ⬝ᵥ (Q *ᵥ x₁)) =
      (Q *ᵥ x₁) ⬝ᵥ (x₀ - x₁) + (1 / 2 : ℝ) * ((x₀ - x₁) ⬝ᵥ (Q *ᵥ (x₀ - x₁))) := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
  have h2 : x₁ ⬝ᵥ (Q *ᵥ x₀) = (Q *ᵥ x₁) ⬝ᵥ x₀ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq]
  linarith [dotProduct_comm x₀ (Q *ᵥ x₁), h2, dotProduct_comm (Q *ᵥ x₁) x₁]
private lemma lqDiscreteReducedObjective_approxNewtonStep_add_quad_le {M_y M_u : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (s₀) {s₁}
    (hs₁ : s₁ = approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀)
    (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) (hα : 0 < α) (hβ : 0 ≤ β)
    (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (hA : ∀ j : κ, IsUnit (A j)) :
    lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε (blockU s₁) +
      (1 / 2 : ℝ) * ((lqDiscreteState A B f (blockU s₀) - blockY s₁) ⬝ᵥ
        ((weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) *ᵥ
          (lqDiscreteState A B f (blockU s₀) - blockY s₁))) +
      (1 / 2 : ℝ) * ((blockU s₀ - blockU s₁) ⬝ᵥ
        ((α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
          lqApproxPenaltyHess w_x w_ξ β ε (blockU s₀)) *ᵥ (blockU s₀ - blockU s₁))) ≤
      lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε (blockU s₀) := by
  have hfeas (u : κ × ι → ℝ) :
      blockDiagMatrix A *ᵥ lqDiscreteState A B f u - blockDiagMatrix B *ᵥ u = f :=
    funext fun ⟨j, i⟩ ↦ by
      have hj := congrFun (lqDiscreteState_constraint B f u j (hA j)) i
      simp only [Pi.sub_apply, Pi.add_apply, blockDiagMatrix_mulVec] at hj ⊢; linarith
  have hstep := hs₁ ▸ lqUnweightedApproxHess_mulVec_approxNewtonStep B y_d f s₀ hA hMy hMu
    hα hβ hw_x hw_ξ hε
  rw [← vec3_block_eq s₁, lqUnweightedApproxHess_mulVec_vec3, vec3_ext_iff] at hstep
  obtain ⟨eq1, eq2, eq3⟩ := hstep
  have hy₁_eq : blockY s₁ = lqDiscreteState A B f (blockU s₁) := by
    have hfeas₁ : blockDiagMatrix A *ᵥ blockY s₁ - blockDiagMatrix B *ᵥ blockU s₁ = f :=
      funext fun ji ↦ by
        have hji := congrFun eq3 ji
        simp only [Pi.add_apply, Pi.sub_apply, neg_mulVec, Pi.neg_apply] at hji ⊢; linarith
    exact mulVec_injective_iff_isUnit.mpr ((isUnit_blockDiagMatrix_iff A).mpr hA)
      (sub_left_injective.eq_iff.mp (hfeas₁.trans (hfeas (blockU s₁)).symm))
  set dy := lqDiscreteState A B f (blockU s₀) - blockY s₁; set du := blockU s₀ - blockU s₁
  have hdy_du : blockDiagMatrix A *ᵥ dy = blockDiagMatrix B *ᵥ du := by
    have h0 := hfeas (blockU s₀); have h1 := hy₁_eq ▸ hfeas (blockU s₁)
    rw [mulVec_sub, mulVec_sub]; ext ji
    have h0i := congrFun h0 ji; have h1i := congrFun h1 ji; simp only [Pi.sub_apply] at *; linarith
  set Qy := weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)
  set Qu := α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u))
  set D₀ := lqApproxPenaltyHess w_x w_ξ β ε (blockU s₀)
  have hQy_symm : Qy.IsSymm := (posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMy).isHermitian
  have hQuD_symm : (Qu + D₀).IsSymm :=
    ((posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMu.posSemidef).smul hα.le).isHermitian.add
      (isSymm_lqApproxPenaltyHess w_x w_ξ β ε (blockU s₀))
  have horth : (Qy *ᵥ blockY s₁ - weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ dy +
      ((Qu + D₀) *ᵥ blockU s₁) ⬝ᵥ du = 0 := by
    have h1w : Qy *ᵥ blockY s₁ - weightKronecker w_ξ *ᵥ y_d =
        weightKronecker w_ξ *ᵥ ((blockDiagMatrix A)ᵀ *ᵥ blockLam s₁) := by
      have h := congrArg (weightKronecker w_ξ *ᵥ ·) eq1; rw [mulVec_sub, mulVec_mulVec] at h
      ext ji; have hji := congrFun h ji; simp only [Qy, Pi.sub_apply] at hji ⊢; linarith
    have h2w : (Qu + D₀) *ᵥ blockU s₁ =
        -(weightKronecker w_ξ *ᵥ ((blockDiagMatrix B)ᵀ *ᵥ blockLam s₁)) := by
      have h := congrArg (weightKronecker w_ξ *ᵥ ·) eq2
      rw [mulVec_add, mulVec_zero, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
        mulVec_mulVec (blockU s₁), mulVec_mulVec (blockU s₁)] at h
      ext ji; have hji := congrFun h ji
      simp only [Qu, D₀, lqApproxPenaltyHess_def, add_mulVec, smul_mulVec, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, Pi.smul_apply] at hji ⊢; linarith
    have hadj (M : κ → Matrix ι ι ℝ) (v : κ × ι → ℝ) :
        (weightKronecker w_ξ *ᵥ ((blockDiagMatrix M)ᵀ *ᵥ blockLam s₁)) ⬝ᵥ v =
          blockLam s₁ ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix M *ᵥ v)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, weightKronecker_transpose, dotProduct_mulVec,
        ← mulVec_transpose, mulVec_mulVec, blockDiagMatrix_transpose,
        weightKronecker_mul_blockDiagMatrix_comm, ← blockDiagMatrix_transpose, ← mulVec_mulVec]
    rw [h1w, h2w, neg_dotProduct, hadj A dy, hadj B du, hdy_du, add_neg_cancel]
  have hobj (u : κ × ι → ℝ) : lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε u =
      (1 / 2 : ℝ) * (lqDiscreteState A B f u ⬝ᵥ (Qy *ᵥ lqDiscreteState A B f u)) -
        (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ lqDiscreteState A B f u +
        (1 / 2 : ℝ) * (u ⬝ᵥ (Qu *ᵥ u)) + lqPenalty w_x w_ξ β ε u := by
    rw [lqDiscreteReducedObjective_eq_lagrangian M_y M_u B y_d f w_x w_ξ α β ε u 0 hA,
      lqDiscreteLagrangian_eq_matrix]
    simp [Qy, Qu, smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_assoc,
      mul_left_comm]
  have hw_sub : (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ dy =
      (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ lqDiscreteState A B f (blockU s₀) -
        (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ blockY s₁ := dotProduct_sub _ _ _
  rw [sub_dotProduct, hw_sub] at horth
  have hqd_u : (1 / 2 : ℝ) * (blockU s₀ ⬝ᵥ (Qu *ᵥ blockU s₀) + blockU s₀ ⬝ᵥ (D₀ *ᵥ blockU s₀)) -
      (1 / 2 : ℝ) * (blockU s₁ ⬝ᵥ (Qu *ᵥ blockU s₁) + blockU s₁ ⬝ᵥ (D₀ *ᵥ blockU s₁)) =
      ((Qu + D₀) *ᵥ blockU s₁) ⬝ᵥ du + (1 / 2 : ℝ) * (du ⬝ᵥ ((Qu + D₀) *ᵥ du)) := by
    rw [← dotProduct_add, ← add_mulVec, ← dotProduct_add, ← add_mulVec]
    exact quadForm_decomp_symm hQuD_symm (blockU s₁) (blockU s₀)
  rw [hobj (blockU s₁), hobj (blockU s₀), ← hy₁_eq]
  linarith [lqPenalty_sub_le_half_quadForm_approxPenaltyHess w_x w_ξ β ε hβ hw_x hw_ξ hε
      (blockU s₀) (blockU s₁),
    quadForm_decomp_symm hQy_symm (blockY s₁) (lqDiscreteState A B f (blockU s₀)), hqd_u, horth]

/-- Global IRLS majorization-minimization descent of `lqDiscreteReducedObjective`. -/
theorem lqDiscreteReducedObjective_approxNewtonStep_le {M_y M_u : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)
    (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) (hα : 0 < α) (hβ : 0 ≤ β)
    (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (hA : ∀ j : κ, IsUnit (A j)) :
    lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε
        (blockU (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀)) ≤
      lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε (blockU s₀) := by
  set s₁ := approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀ with hs₁
  set dy := lqDiscreteState A B f (blockU s₀) - blockY s₁; set du := blockU s₀ - blockU s₁
  have hquant := lqDiscreteReducedObjective_approxNewtonStep_add_quad_le B y_d f s₀ hs₁
    hMy hMu hα hβ hw_x hw_ξ hε hA
  have hQy_nn : 0 ≤ dy ⬝ᵥ ((weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) *ᵥ dy) := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMy)).2 dy
  have hQuD_nn : 0 ≤ du ⬝ᵥ ((α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
      lqApproxPenaltyHess w_x w_ξ β ε (blockU s₀)) *ᵥ du) := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp
      (((posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMu.posSemidef).smul hα.le).add
        (posSemidef_lqApproxPenaltyHess (blockU s₀) hβ hw_x hw_ξ hε))).2 du
  linarith
/-- Strict IRLS descent whenever `∀ j, 0 < w_ξ j` and `blockU s₁ ≠ blockU s₀`. -/
theorem lqDiscreteReducedObjective_approxNewtonStep_lt_of_ne {M_y M_u : Matrix ι ι ℝ}
    {A : κ → Matrix ι ι ℝ} (B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) {w_x : ι → ℝ}
    {w_ξ : κ → ℝ} {α β ε : ℝ} (s₀ : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)
    (hMy : M_y.PosSemidef) (hMu : M_u.PosDef) (hα : 0 < α) (hβ : 0 ≤ β)
    (hw_x : ∀ i : ι, 0 ≤ w_x i) (hw_ξ : ∀ j : κ, 0 < w_ξ j) (hε : ε ≠ 0)
    (hA : ∀ j : κ, IsUnit (A j))
    (hne : blockU (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀) ≠ blockU s₀) :
    lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε
        (blockU (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀)) <
      lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε (blockU s₀) := by
  have hw_nn : ∀ j : κ, 0 ≤ w_ξ j := fun j ↦ (hw_ξ j).le
  set s₁ := approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀ with hs₁
  set dy := lqDiscreteState A B f (blockU s₀) - blockY s₁; set du := blockU s₀ - blockU s₁
  obtain ⟨⟨j₀, i₀⟩, hji₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne.symm : du ≠ 0)
  have hQu_pos : 0 < du ⬝ᵥ ((α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u))) *ᵥ du) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, weightKronecker_mul_one_kronecker,
      dotProduct_blockDiagMatrix_mulVec]
    refine mul_pos hα (Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩)
    · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (hw_nn j) (by simpa only [star_trivial] using
        (posSemidef_iff_dotProduct_mulVec.mp hMu.posSemidef).2 _)
    · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (hw_ξ j₀) (by simpa only [star_trivial] using
        (posDef_iff_dotProduct_mulVec.mp hMu).2 fun h0 ↦ hji₀ (congrFun h0 i₀))
  have hquant := lqDiscreteReducedObjective_approxNewtonStep_add_quad_le B y_d f s₀ hs₁
    hMy hMu hα hβ hw_x hw_nn hε hA
  rw [add_mulVec, dotProduct_add] at hquant
  have hD_nn : 0 ≤ du ⬝ᵥ (lqApproxPenaltyHess w_x w_ξ β ε (blockU s₀) *ᵥ du) := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_lqApproxPenaltyHess (blockU s₀) hβ hw_x hw_nn hε)).2 du
  have hQy_nn : 0 ≤ dy ⬝ᵥ ((weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) *ᵥ dy) := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_weightKronecker_mul_one_kronecker hw_nn hMy)).2 dy
  linarith
end Iterates

/-- Concrete `Fin 2 × Fin 2` witness with `0 < β`, `0 < ε`, and strict IRLS descent. -/
theorem exists_approxNewton_fin2_witness :
    ∃ (M_y M_u : Matrix (Fin 2) (Fin 2) ℝ) (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (y_d f : Fin 2 × Fin 2 → ℝ) (w_x w_ξ : Fin 2 → ℝ) (α β ε : ℝ)
      (s₀ : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕ (Fin 2 × Fin 2) → ℝ),
      0 < α ∧ 0 < β ∧ 0 < ε ∧ M_y.PosSemidef ∧ M_u.PosDef ∧
      (∀ i, 0 < w_x i) ∧ (∀ j, 0 < w_ξ j) ∧ ∑ j, w_ξ j = 1 ∧ (∀ j, IsUnit (A j)) ∧
      IsUnit (lqApproxHess M_y M_u A B w_x w_ξ α β ε (blockU s₀)) ∧
      lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε
          (blockU (approxNewtonStep M_y M_u A B y_d f w_x w_ξ α β ε s₀)) <
        lqDiscreteReducedObjective M_y M_u A B y_d f w_x w_ξ α β ε (blockU s₀) := by
  refine ⟨1, 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, 0, fun _ ↦ 1, fun _ ↦ 1 / 2, 1, 1, 1, 0,
    zero_lt_one, zero_lt_one, zero_lt_one, PosDef.one.posSemidef, PosDef.one,
    fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, by norm_num, fun _ ↦ isUnit_one, ?_, ?_⟩
  · exact isUnit_lqApproxHess (fun _ ↦ 1) (ε := 1) (blockU 0) (fun _ ↦ isUnit_one)
      PosDef.one.posSemidef PosDef.one zero_lt_one zero_le_one (fun _ ↦ zero_le_one)
      (fun _ ↦ by norm_num) one_ne_zero
  · refine lqDiscreteReducedObjective_approxNewtonStep_lt_of_ne (fun _ ↦ 1) (fun _ ↦ 1) 0 0
      PosDef.one.posSemidef PosDef.one zero_lt_one zero_le_one (fun _ ↦ zero_le_one)
      (fun _ ↦ by norm_num) one_ne_zero (fun _ ↦ isUnit_one) fun hu1 ↦ ?_
    have hstep := lqUnweightedApproxHess_mulVec_approxNewtonStep
      (M_y := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (M_u := 1) (A := fun _ : Fin 2 ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) 0 (w_x := fun _ ↦ 1) (w_ξ := fun _ ↦ 1 / 2) (α := 1) (β := 1) (ε := 1) 0
      (fun _ ↦ isUnit_one) PosDef.one.posSemidef PosDef.one zero_lt_one zero_le_one
      (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) one_ne_zero
    rw [← vec3_block_eq (approxNewtonStep _ _ _ _ _ _ _ _ _ _ _ _),
      lqUnweightedApproxHess_mulVec_vec3, vec3_ext_iff] at hstep
    obtain ⟨eq1, eq2, eq3⟩ := hstep
    have hbu0 : blockU (0 : ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ⊕ (Fin 2 × Fin 2) → ℝ) = 0 := by
      ext ji; simp [blockU_apply]
    rw [hbu0] at hu1; rw [hu1] at eq2 eq3
    simp only [zero_mul, implies_true, mul_zero, mul_one, kroneckerMap_one_one, one_div,
      one_mulVec, blockDiagMatrix_one, transpose_one, one_smul, mulVec_zero, zero_add, neg_mulVec,
      add_zero, neg_zero, neg_eq_zero] at eq1 eq2 eq3
    rw [eq3, eq2, sub_self] at eq1; have h01 := congrFun eq1 (0, 0); norm_num at h01

end Papers.arxiv_2411_03989
