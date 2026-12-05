module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushun Zhang, Dmitry Rybin, Zhi-Quan Luo,
   "Finite Horizon Optimization: Framework and Applications", arXiv:2412.21068,
   https://arxiv.org/abs/2412.21068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Optimization.LinearProgramming.StandardForm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Finite Horizon Primal–Dual LP Formulation, Block Diagonalization, and 4x4 LMI Equivalence

This module formalizes Section 2 (plus the toy LP parameters from Section 5.1) of
Yushun Zhang, Dmitry Rybin, and Zhi-Quan Luo,
"Finite Horizon Optimization: Framework and Applications" (`arXiv:2412.21068`):

1. Euclidean norm, set distance, and componentwise positive/negative parts.
2. Standard-form LP augmented Lagrangian, KKT conditions (connected to
   `LinearProgramming.IsPrimalOptimal` / `IsDualOptimal`), primal–dual matrix `M` and 2x2 SVD
   blocks `B(σ)`, and exact error-recursion identities.
3. Independent Bernoulli random-projection expectation and `p_proj` powerset expansion.
4. Orthogonal SVD 2x2 block-diagonalization `M = Q Λ Qᵀ` for `m ≤ n`, operator-norm reduction on
   the orthogonal complement of the `(n - m)` kernel block, and blockwise norm attainability.
5. Exact equivalence between 2x2 polynomial operator-norm bounds and 4x4 LMIs.
6. Explicit verification of the Section 5.1 toy LP parameters (`m = n = 1, A = 1, c = 1, b = 200,
   β = 4`), noting `(x^*, y^*) = (200, -1)` under the paper's Lagrangian sign.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{eq_lp}`): `augmentedLagrangian`, `IsEqKKTSol`, `IsKKTSol`,
    `IsKKTSol.to_isPrimalOptimal`, `IsKKTSol.neg_to_isDualOptimal`, `isKKTSol_of_optimal`.
  - Section 2.1–2.2 (`\label{eq_M}`, `\label{eq_primal_update}`, `\label{eq_expected_product}`,
    `\label{eq_expected_product_3}`): `updateM`, `blockB`, `primalDualStep`,
    `primalDualStepNoProj`, `primalDualStepNoProj_sub_kkt`, `primalDualIterNoProj_sub_kkt`,
    `primalDualStep_sub_kkt_diag`, `expected_randProj_prod`, `projExpected_prod_expansion`,
    `projExpected_prod_powersetCard_expansion`.
  - Section 2.2 (`\label{eq_block_diagonalize_M}`,
    `\label{eq_minmax_no_projection_block_diagonal}`): `svdBlockQ`, `blockDiag2x2`, `blockLambda`,
    `svdBlockQ_transpose_mul_self`, `svdBlockQ_mul_transpose`, `updateM_eq_svdBlockQ_mul`,
    `orderedMatProd_sub_smul_updateM`, `orderedMatProd_sub_smul_updateM_mulVec_norm_le`,
    `exists_orderedMatProd_sub_smul_updateM_mulVec_norm_eq`.
  - Section 2.2 (`\label{eq_minmax_polynomial}`, `\label{eq_sdp_inf_constraint}`): `lmi4x4Block`,
    `posSemidef_lmi4x4Block_iff_schur`, `posSemidef_lmi4x4Block_iff_opNorm_le`, `polyBlockMatrix`,
    `lmi4x4Poly`, `lmi4x4Poly_eq_lmi4x4Block`, `posSemidef_lmi4x4Poly_iff_opNorm_le`,
    `exists_orderedMatProd_sub_smul_eq_polyBlockMatrix`.
  - Section 5.1 toy LP parameters: `toyA`, `toyC`, `toyB`, `toyBeta`, `toyXStar`, `toyYStar`,
    `toy_isEqKKTSol`, `toy_isKKTSol`, `toy_isPrimalOptimal`, `toy_isDualOptimal`, `toy_blockB_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2412_21068

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Euclidean Norms, Set Distance, and Componentwise Positive/Negative Parts -/

section NormsAndDistance

/-- Euclidean 2-norm on `ι → ℝ`, induced by `EuclideanSpace ℝ ι`. -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖(EuclideanSpace.equiv ι ℝ).symm x‖
theorem euclidNorm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x = ‖(EuclideanSpace.equiv ι ℝ).symm x‖ := rfl
theorem euclidNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ euclidNorm x := norm_nonneg _
@[simp, grind =]
theorem euclidNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) : euclidNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclidNorm_def, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
theorem euclidNorm_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x = Real.sqrt (x ⬝ᵥ x) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg x)]
@[simp] theorem euclidNorm_zero {ι : Type*} [Fintype ι] : euclidNorm (0 : ι → ℝ) = 0 := by
  simp [euclidNorm_def]
@[simp] theorem euclidNorm_eq_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    euclidNorm x = 0 ↔ x = 0 := by simp [euclidNorm_def]
theorem euclidNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    euclidNorm (c • x) = |c| * euclidNorm x := by
  rw [euclidNorm_def, map_smul, norm_smul, Real.norm_eq_abs, euclidNorm_def]
/-- Matrix–vector multiplication bound in terms of the `L2Operator` norm. -/
theorem euclidNorm_mulVec_le_l2_opNorm {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : ι → ℝ) : euclidNorm (A *ᵥ x) ≤ ‖A‖ * euclidNorm x := by
  have hx : ((EuclideanSpace.equiv ι ℝ).symm x).ofLp = x := rfl
  have h := A.l2_opNorm_mulVec ((EuclideanSpace.equiv ι ℝ).symm x); rwa [hx] at h
theorem euclidNorm_sum_elim_sq {α β : Type*} [Fintype α] [Fintype β] (x : α → ℝ) (y : β → ℝ) :
    euclidNorm (Sum.elim x y) ^ 2 = euclidNorm x ^ 2 + euclidNorm y ^ 2 := by
  simp only [euclidNorm_sq, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem euclidNorm_mulVec_of_transpose_mul_self {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {Q : Matrix κ ι ℝ} (hQ : Qᵀ * Q = 1) (x : ι → ℝ) :
    euclidNorm (Q *ᵥ x) = euclidNorm x := by
  have hsq : euclidNorm (Q *ᵥ x) ^ 2 = euclidNorm x ^ 2 := by
    rw [euclidNorm_sq, euclidNorm_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp hsq
/-- Euclidean distance from `z` to a set `Z`. -/
noncomputable def euclidDist {ι : Type*} [Fintype ι] (z : ι → ℝ) (Z : Set (ι → ℝ)) : ℝ :=
  sInf ((fun w ↦ euclidNorm (z - w)) '' Z)
theorem euclidDist_def {ι : Type*} [Fintype ι] (z : ι → ℝ) (Z : Set (ι → ℝ)) :
    euclidDist z Z = sInf ((fun w ↦ euclidNorm (z - w)) '' Z) := rfl
theorem euclidDist_nonneg {ι : Type*} [Fintype ι] (z : ι → ℝ) (Z : Set (ι → ℝ)) :
    0 ≤ euclidDist z Z := by
  by_cases hZ : Z.Nonempty
  · exact le_csInf (hZ.image _) fun _ ⟨_, _, hw⟩ ↦ hw ▸ euclidNorm_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty] at hZ; simp [euclidDist_def, hZ]
theorem euclidDist_le_of_mem {ι : Type*} [Fintype ι] {z w : ι → ℝ} {Z : Set (ι → ℝ)}
    (hw : w ∈ Z) : euclidDist z Z ≤ euclidNorm (z - w) :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ euclidNorm_nonneg _⟩ ⟨w, hw, rfl⟩
/-- Componentwise positive part `x⁺`. -/
def posPartVec {ι : Type*} (x : ι → ℝ) : ι → ℝ := fun i ↦ max (x i) 0
theorem posPartVec_def {ι : Type*} (x : ι → ℝ) : posPartVec x = fun i ↦ max (x i) 0 := rfl
@[simp, grind =] theorem posPartVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    posPartVec x i = max (x i) 0 := rfl
theorem posPartVec_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ posPartVec x i := le_max_right _ _
theorem posPartVec_eq_self_iff {ι : Type*} (x : ι → ℝ) :
    posPartVec x = x ↔ ∀ i, 0 ≤ x i := by simp [funext_iff]
/-- Componentwise negative part `x⁻`. -/
def negPartVec {ι : Type*} (x : ι → ℝ) : ι → ℝ := fun i ↦ max (-x i) 0
theorem negPartVec_def {ι : Type*} (x : ι → ℝ) : negPartVec x = fun i ↦ max (-x i) 0 := rfl
@[simp, grind =] theorem negPartVec_apply {ι : Type*} (x : ι → ℝ) (i : ι) :
    negPartVec x i = max (-x i) 0 := rfl
theorem negPartVec_nonneg {ι : Type*} (x : ι → ℝ) (i : ι) : 0 ≤ negPartVec x i := le_max_right _ _
theorem posPartVec_sub_negPartVec {ι : Type*} (x : ι → ℝ) : posPartVec x - negPartVec x = x := by
  ext i; simp only [Pi.sub_apply, posPartVec_apply, negPartVec_apply]
  rcases le_total 0 (x i) with hi | hi
  · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]
  · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]

end NormsAndDistance

/-! ### 2. Standard-Form LP, Augmented Lagrangian, KKT, and Primal–Dual Updates -/

section LPAndPrimalDual

/-- Augmented Lagrangian `L_β(x, y) = cᵀ x + yᵀ (Ax - b) + (β / 2) ‖Ax - b‖₂²`. -/
noncomputable def augmentedLagrangian {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) + (β / 2) * (euclidNorm (A *ᵥ x - b)) ^ 2

theorem augmentedLagrangian_def {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    augmentedLagrangian c A b β x y =
      c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) + (β / 2) * (euclidNorm (A *ᵥ x - b)) ^ 2 := rfl

theorem augmentedLagrangian_eq_dotProduct {m n : ℕ} (c : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    augmentedLagrangian c A b β x y =
      c ⬝ᵥ x + y ⬝ᵥ (A *ᵥ x - b) + (β / 2) * ((A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)) := by
  rw [augmentedLagrangian_def, euclidNorm_sq]

/-- Equality-constrained LP KKT predicate: `A *ᵥ x = b` and `c + Aᵀ *ᵥ y = 0`. -/
def IsEqKKTSol {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  A *ᵥ x = b ∧ c + Aᵀ *ᵥ y = 0

theorem isEqKKTSol_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    IsEqKKTSol c A b x y = (A *ᵥ x = b ∧ c + Aᵀ *ᵥ y = 0) := rfl

@[simp, grind =] theorem isEqKKTSol_iff {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} :
    IsEqKKTSol c A b x y ↔ A *ᵥ x = b ∧ c + Aᵀ *ᵥ y = 0 := .rfl

/-- Standard-form LP KKT predicate under the augmented Lagrangian sign convention
`c + Aᵀ *ᵥ y ≥ 0`. -/
def IsKKTSol {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  A *ᵥ x = b ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ c j + (Aᵀ *ᵥ y) j) ∧
    (∀ j, x j * (c j + (Aᵀ *ᵥ y) j) = 0)

theorem isKKTSol_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    IsKKTSol c A b x y =
      (A *ᵥ x = b ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ c j + (Aᵀ *ᵥ y) j) ∧
        (∀ j, x j * (c j + (Aᵀ *ᵥ y) j) = 0)) := rfl

@[simp, grind =] theorem isKKTSol_iff {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ} :
    IsKKTSol c A b x y ↔
      A *ᵥ x = b ∧ (∀ j, 0 ≤ x j) ∧ (∀ j, 0 ≤ c j + (Aᵀ *ᵥ y) j) ∧
        (∀ j, x j * (c j + (Aᵀ *ᵥ y) j) = 0) := .rfl

theorem IsEqKKTSol.to_isKKTSol {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsEqKKTSol c A b x y) (hx : ∀ j, 0 ≤ x j) : IsKKTSol c A b x y := by
  have h0 : ∀ j, c j + (Aᵀ *ᵥ y) j = 0 := fun j ↦ congrFun h.2 j
  exact ⟨h.1, hx, fun j ↦ (h0 j).ge, fun j ↦ by rw [h0 j, mul_zero]⟩

theorem IsKKTSol.to_isPrimalFeasible {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsKKTSol c A b x y) : LinearProgramming.IsPrimalFeasible A b x := ⟨h.1, h.2.1⟩

theorem IsKKTSol.neg_to_isDualFeasible {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsKKTSol c A b x y) : LinearProgramming.IsDualFeasible A c (-y) := fun j ↦ by
  rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith [h.2.2.1 j]

theorem IsKKTSol.to_isPrimalOptimal {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsKKTSol c A b x y) : LinearProgramming.IsPrimalOptimal A b c x :=
  LinearProgramming.isPrimalOptimal_of_complementary_slackness
    h.to_isPrimalFeasible h.neg_to_isDualFeasible fun j ↦ by
      rw [LinearProgramming.dualSlack_apply, Matrix.mulVec_neg, Pi.neg_apply, sub_neg_eq_add,
        mul_comm]
      exact h.2.2.2 j

theorem IsKKTSol.neg_to_isDualOptimal {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsKKTSol c A b x y) : LinearProgramming.IsDualOptimal A b c (-y) :=
  LinearProgramming.isDualOptimal_of_complementary_slackness
    h.to_isPrimalFeasible h.neg_to_isDualFeasible fun j ↦ by
      rw [LinearProgramming.dualSlack_apply, Matrix.mulVec_neg, Pi.neg_apply, sub_neg_eq_add,
        mul_comm]
      exact h.2.2.2 j

theorem isKKTSol_of_optimal {m n : ℕ} {c : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} {u : Fin m → ℝ}
    (hx : LinearProgramming.IsPrimalOptimal A b c x)
    (hu : LinearProgramming.IsDualOptimal A b c u) (hgap : c ⬝ᵥ x = b ⬝ᵥ u) :
    IsKKTSol c A b x (-u) := by
  have hcs := (LinearProgramming.complementary_slackness_iff
    hx.isPrimalFeasible hu.isDualFeasible).mp hgap
  refine ⟨hx.isPrimalFeasible.mulVec_eq, hx.isPrimalFeasible.nonneg, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [Matrix.mulVec_neg, sub_eq_add_neg] using hu.isDualFeasible.dualSlack_nonneg j
  · simpa [LinearProgramming.dualSlack_apply, Matrix.mulVec_neg, sub_eq_add_neg, mul_comm] using
      hcs j

/-- Primal–dual update matrix `M = [[β Aᵀ A, Aᵀ], [-A, 0]]`. -/
def updateM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (β • (Aᵀ * A)) Aᵀ (-A) 0

theorem updateM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    updateM A β = Matrix.fromBlocks (β • (Aᵀ * A)) Aᵀ (-A) 0 := rfl

/-- `2 × 2` singular-value block `B(σ) = [[β σ², σ], [-σ, 0]]`. -/
def blockB (β σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![β * σ ^ 2, σ; -σ, 0]
theorem blockB_def (β σ : ℝ) : blockB β σ = !![β * σ ^ 2, σ; -σ, 0] := rfl

/-- Projected primal–dual GDA step. -/
def primalDualStep {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β η : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  (posPartVec (z.1 - η • (c + Aᵀ *ᵥ z.2 + β • (Aᵀ *ᵥ (A *ᵥ z.1 - b)))),
    z.2 + η • (A *ᵥ z.1 - b))

theorem primalDualStep_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β η : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    primalDualStep c A b β η z =
      (posPartVec (z.1 - η • (c + Aᵀ *ᵥ z.2 + β • (Aᵀ *ᵥ (A *ᵥ z.1 - b)))),
        z.2 + η • (A *ᵥ z.1 - b)) := rfl

/-- Unprojected primal–dual GDA step. -/
def primalDualStepNoProj {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β η : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) :=
  (z.1 - η • (c + Aᵀ *ᵥ z.2 + β • (Aᵀ *ᵥ (A *ᵥ z.1 - b))),
    z.2 + η • (A *ᵥ z.1 - b))

theorem primalDualStepNoProj_def {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β η : ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    primalDualStepNoProj c A b β η z =
      (z.1 - η • (c + Aᵀ *ᵥ z.2 + β • (Aᵀ *ᵥ (A *ᵥ z.1 - b))),
        z.2 + η • (A *ᵥ z.1 - b)) := rfl

/-- Projected primal–dual GDA trajectory. -/
def primalDualIter {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β : ℝ) (η : ℕ → ℝ) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) :
    ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => z₀
  | t + 1 => primalDualStep c A b β (η t) (primalDualIter c A b β η z₀ t)

theorem primalDualIter_succ {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β : ℝ) (η : ℕ → ℝ) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) (t : ℕ) :
    primalDualIter c A b β η z₀ (t + 1) =
      primalDualStep c A b β (η t) (primalDualIter c A b β η z₀ t) := rfl

/-- Unprojected primal–dual GDA trajectory. -/
def primalDualIterNoProj {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β : ℝ) (η : ℕ → ℝ) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) :
    ℕ → (Fin n → ℝ) × (Fin m → ℝ)
  | 0 => z₀
  | t + 1 => primalDualStepNoProj c A b β (η t) (primalDualIterNoProj c A b β η z₀ t)

theorem primalDualIterNoProj_succ {m n : ℕ} (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (β : ℝ) (η : ℕ → ℝ) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) (t : ℕ) :
    primalDualIterNoProj c A b β η z₀ (t + 1) =
      primalDualStepNoProj c A b β (η t) (primalDualIterNoProj c A b β η z₀ t) := rfl

/-- Ordered matrix product `F_{T-1} * ... * F_0` (identity when `T = 0`). -/
def orderedMatProd {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {T : ℕ} → (Fin T → Matrix ι ι ℝ) → Matrix ι ι ℝ
  | 0, _ => 1
  | T + 1, F => F ⟨T, Nat.lt_succ_self T⟩ * orderedMatProd (fun t : Fin T ↦ F t.castSucc)

@[simp] theorem orderedMatProd_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Fin 0 → Matrix ι ι ℝ) : orderedMatProd F = 1 := rfl
theorem orderedMatProd_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    (F : Fin (T + 1) → Matrix ι ι ℝ) :
    orderedMatProd F =
      F ⟨T, Nat.lt_succ_self T⟩ * orderedMatProd (fun t : Fin T ↦ F t.castSucc) := rfl

private lemma one_sub_smul_updateM_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β η : ℝ) :
    (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) - η • updateM A β =
      Matrix.fromBlocks (1 - (η * β) • (Aᵀ * A)) (-(η • Aᵀ)) (η • A) 1 := by
  rw [updateM_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  congr 1 <;> simp [sub_eq_add_neg, smul_smul]

/-- Exact one-step error recursion for the unprojected primal–dual update around an equality KKT
solution `(xStar, yStar)`. -/
theorem primalDualStepNoProj_sub_kkt {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {β η : ℝ}
    {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hkkt : IsEqKKTSol c A b xStar yStar) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    let zNext := primalDualStepNoProj c A b β η (x, y)
    Sum.elim zNext.1 zNext.2 - Sum.elim xStar yStar =
      (1 - η • updateM A β) *ᵥ (Sum.elim x y - Sum.elim xStar yStar) := by
  have hAx : A *ᵥ x - b = A *ᵥ (x - xStar) := by rw [Matrix.mulVec_sub, hkkt.1]
  have hgrad : c + Aᵀ *ᵥ y + β • (Aᵀ *ᵥ (A *ᵥ x - b)) =
      Aᵀ *ᵥ (y - yStar) + β • ((Aᵀ * A) *ᵥ (x - xStar)) := by
    have hc0 : c = -(Aᵀ *ᵥ yStar) := eq_neg_of_add_eq_zero_left hkkt.2
    rw [show c + Aᵀ *ᵥ y = Aᵀ *ᵥ (y - yStar) by rw [hc0, Matrix.mulVec_sub]; abel,
      hAx, Matrix.mulVec_mulVec]
  rw [one_sub_smul_updateM_eq, Matrix.fromBlocks_mulVec,
    show Sum.elim x y - Sum.elim xStar yStar = Sum.elim (x - xStar) (y - yStar) by
      ext (i | i) <;> simp]
  ext (i | j)
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      primalDualStepNoProj_def, hgrad, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]
    change x i - η * ((Aᵀ *ᵥ (y - yStar)) i + β * ((Aᵀ * A) *ᵥ (x - xStar)) i) - xStar i =
      (x i - xStar i - η * β * ((Aᵀ * A) *ᵥ (x - xStar)) i) - η * (Aᵀ *ᵥ (y - yStar)) i
    ring
  · simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      primalDualStepNoProj_def, hAx, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    change y j + η * (A *ᵥ (x - xStar)) j - yStar j =
      η * (A *ᵥ (x - xStar)) j + (y j - yStar j)
    ring

/-- `T`-step error recursion for `primalDualIterNoProj` via `orderedMatProd`. -/
theorem primalDualIterNoProj_sub_kkt {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {β : ℝ} (η : ℕ → ℝ)
    {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hkkt : IsEqKKTSol c A b xStar yStar) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) (T : ℕ) :
    let zT := primalDualIterNoProj c A b β η z₀ T
    Sum.elim zT.1 zT.2 - Sum.elim xStar yStar =
      orderedMatProd (fun t : Fin T ↦ 1 - η t.1 • updateM A β) *ᵥ
        (Sum.elim z₀.1 z₀.2 - Sum.elim xStar yStar) := by
  induction T with
  | zero => simp [primalDualIterNoProj]
  | succ T ih =>
    rw [primalDualIterNoProj_succ, orderedMatProd_succ, ← Matrix.mulVec_mulVec]
    simpa only [Fin.val_castSucc] using
      (primalDualStepNoProj_sub_kkt (β := β) (η := η T) hkkt
        (primalDualIterNoProj c A b β η z₀ T).1
        (primalDualIterNoProj c A b β η z₀ T).2).trans (by rw [ih])

/-- `Fin T`-indexed version of `primalDualIterNoProj_sub_kkt`. -/
theorem primalDualIterNoProj_sub_kkt_fin {m n T : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {β : ℝ} (η : Fin T → ℝ)
    {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hkkt : IsEqKKTSol c A b xStar yStar) (z₀ : (Fin n → ℝ) × (Fin m → ℝ)) :
    let ηNat : ℕ → ℝ := fun k ↦ if hk : k < T then η ⟨k, hk⟩ else 0
    let zT := primalDualIterNoProj c A b β ηNat z₀ T
    Sum.elim zT.1 zT.2 - Sum.elim xStar yStar =
      orderedMatProd (fun t : Fin T ↦ 1 - η t • updateM A β) *ᵥ
        (Sum.elim z₀.1 z₀.2 - Sum.elim xStar yStar) := by
  dsimp only
  rw [primalDualIterNoProj_sub_kkt _ hkkt z₀ T]
  congr 1; exact congrArg orderedMatProd (funext fun t ↦ by simp [t.2])

/-- Diagonal projection matrix `diag(mask, 1_m)` on `Fin n ⊕ Fin m`. -/
def projMatrix {m n : ℕ} (mask : Fin n → Bool) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ if mask i then 1 else 0) 0 0 1

theorem projMatrix_def {m n : ℕ} (mask : Fin n → Bool) :
    projMatrix (m := m) mask =
      Matrix.fromBlocks (Matrix.diagonal fun i ↦ if mask i then 1 else 0) 0 0 1 := rfl

/-- Exact coordinatewise identity `(u_i)^+ - x^*_i = ((u - x^*)_i)^+` when `x^* ≥ 0` and
`x^*_i = 0 ∨ x^*_i ≤ u_i` (zero-target or non-clipped coordinates). -/
theorem posPartVec_sub_eq_posPartVec_of_zero_or_le {ι : Type*} {u xStar : ι → ℝ}
    (hx : ∀ i, 0 ≤ xStar i) (h : ∀ i, xStar i = 0 ∨ xStar i ≤ u i) :
    posPartVec u - xStar = posPartVec (u - xStar) := by
  ext i; simp only [Pi.sub_apply, posPartVec_apply]
  rcases h i with hx0 | hle
  · simp [hx0]
  · rw [max_eq_left ((hx i).trans hle), max_eq_left (sub_nonneg.mpr hle)]

/-- Exact diagonal-projection identity for `primalDualStep` around `IsEqKKTSol`:
when `xStar` vanishes on every clipped coordinate `u_i < 0` (in particular when `xStar = 0` or
no coordinate is clipped), the projected step error is `P_t (I - η M) (z - z^*)`. -/
theorem primalDualStep_sub_kkt_diag {m n : ℕ} {c : Fin n → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {β η : ℝ}
    {xStar : Fin n → ℝ} {yStar : Fin m → ℝ}
    (hkkt : IsEqKKTSol c A b xStar yStar) (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hclip : ∀ i, (primalDualStepNoProj c A b β η (x, y)).1 i < 0 → xStar i = 0) :
    let u := (primalDualStepNoProj c A b β η (x, y)).1
    let mask : Fin n → Bool := fun i ↦ decide (0 ≤ u i)
    let zNext := primalDualStep c A b β η (x, y)
    Sum.elim zNext.1 zNext.2 - Sum.elim xStar yStar =
      projMatrix mask *ᵥ
        ((1 - η • updateM A β) *ᵥ (Sum.elim x y - Sum.elim xStar yStar)) := by
  dsimp only
  rw [← primalDualStepNoProj_sub_kkt hkkt x y, projMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | j)
  · change max ((primalDualStepNoProj c A b β η (x, y)).1 i) 0 - xStar i =
      ((Matrix.diagonal fun i ↦
        if decide (0 ≤ (primalDualStepNoProj c A b β η (x, y)).1 i) then (1 : ℝ) else 0) *ᵥ
        fun k ↦ (primalDualStepNoProj c A b β η (x, y)).1 k - xStar k) i + (0 *ᵥ _) i
    rw [Matrix.zero_mulVec, Pi.zero_apply, add_zero, Matrix.mulVec_diagonal]
    by_cases hi : 0 ≤ (primalDualStepNoProj c A b β η (x, y)).1 i
    · rw [decide_eq_true hi]; simp [max_eq_left hi]
    · have hlt : (primalDualStepNoProj c A b β η (x, y)).1 i < 0 := not_le.mp hi
      rw [decide_eq_false hi]; simp [max_eq_right hlt.le, hclip i hlt]
  · simp only [Pi.sub_apply, Sum.elim_inr, Function.comp_def, Matrix.zero_mulVec, zero_add,
      Matrix.one_mulVec, primalDualStep_def, primalDualStepNoProj_def]

end LPAndPrimalDual

/-! ### 3. Random Projection Expectation and `p_proj` Expansion -/

section RandomProjection

/-- Expected diagonal projection matrix `P = diag((1 - p) I_n, I_m)`. -/
def projExpectedMatrix {m n : ℕ} (p : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks ((1 - p) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 1

theorem projExpectedMatrix_def {m n : ℕ} (p : ℝ) :
    projExpectedMatrix (m := m) (n := n) p =
      Matrix.fromBlocks ((1 - p) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 1 := rfl

/-- Primal-block selector `tildeI = diag(I_n, 0_m)`. -/
def tildeI {m n : ℕ} : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 0

theorem tildeI_def {m n : ℕ} :
    tildeI (m := m) (n := n) = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 0 := rfl

/-- Projected update matrix `tildeM = tildeI * updateM A β`. -/
def tildeM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := tildeI * updateM A β

theorem tildeM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) :
    tildeM A β = tildeI * updateM A β := rfl

/-- Single-step i.i.d. `Bernoulli(1 - p)` probability weight on `Fin n → Bool`. -/
def bernoulliLayerWeight {n : ℕ} (p : ℝ) (mask : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if mask i then 1 - p else p

/-- `T`-step i.i.d. `Bernoulli(1 - p)` probability weight on `Fin T → Fin n → Bool`. -/
def bernoulliProjWeight {T n : ℕ} (p : ℝ) (ω : Fin T → Fin n → Bool) : ℝ :=
  ∏ t : Fin T, bernoulliLayerWeight p (ω t)

/-- Random projection matrix realization `P_t(ω) = projMatrix (ω t)`. -/
def randProjMatrix {T m n : ℕ} (ω : Fin T → Fin n → Bool) (t : Fin T) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := projMatrix (ω t)

theorem randProjMatrix_def {T m n : ℕ} (ω : Fin T → Fin n → Bool) (t : Fin T) :
    randProjMatrix (m := m) ω t = projMatrix (ω t) := rfl

private lemma sum_bernoulliLayerWeight {n : ℕ} (p : ℝ) :
    ∑ mask : Fin n → Bool, bernoulliLayerWeight p mask = 1 := by
  classical
  simp only [bernoulliLayerWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then 1 - p else p)]; simp

private lemma sum_bernoulliLayerWeight_mul_indicator {n : ℕ} (p : ℝ) (i₀ : Fin n) :
    ∑ mask : Fin n → Bool,
        bernoulliLayerWeight p mask * (if mask i₀ then (1 : ℝ) else 0) = 1 - p := by
  classical
  have hterm : ∀ mask : Fin n → Bool,
      bernoulliLayerWeight p mask * (if mask i₀ then (1 : ℝ) else 0) =
        ∏ i : Fin n,
          (if i = i₀ then (if mask i then 1 - p else 0) else (if mask i then 1 - p else p)) := by
    intro mask
    rw [bernoulliLayerWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_assoc,
      mul_comm (∏ j ∈ Finset.univ.erase i₀, _)]
    simp only [↓reduceIte]; rw [← mul_assoc]
    congr 1
    · by_cases hm : mask i₀ <;> simp [hm]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦
    if i = i₀ then (if b then 1 - p else 0) else (if b then 1 - p else p)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h1 : (∑ b : Bool, if b then 1 - p else (0 : ℝ)) = 1 - p := by simp
  have h2 : ∏ j ∈ Finset.univ.erase i₀,
      (∑ b : Bool, if j = i₀ then (if b then 1 - p else 0) else (if b then 1 - p else p)) =
      1 := Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  simp only [↓reduceIte, h1, h2, mul_one]

/-- Single-step expectation of `randProjMatrix` equals `projExpectedMatrix p`. -/
theorem expected_randProj_single {m n : ℕ} (p : ℝ) :
    ∑ mask : Fin n → Bool,
        bernoulliLayerWeight p mask • projMatrix (m := m) mask =
      projExpectedMatrix (m := m) p := by
  ext (i | i) (j | j)
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projMatrix_def,
      Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, projExpectedMatrix_def, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa [mul_ite] using sum_bernoulliLayerWeight_mul_indicator p i
    · simp [hij]
  · simp [projMatrix_def, projExpectedMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
  · simp [projMatrix_def, projExpectedMatrix_def, Matrix.sum_apply, Matrix.smul_apply]
  · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, projMatrix_def,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, projExpectedMatrix_def]
    by_cases hij : i = j
    · subst hij; simpa using sum_bernoulliLayerWeight p
    · simp [hij]

/-- General product expectation of independent random projections over `Fin T → Fin n → Bool`. -/
theorem expected_randProj_prod_general {T m n : ℕ} (p : ℝ)
    (F : Fin T → Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    ∑ ω : Fin T → Fin n → Bool,
        bernoulliProjWeight p ω • orderedMatProd (fun t ↦ randProjMatrix ω t * F t) =
      orderedMatProd (fun t ↦ projExpectedMatrix p * F t) := by
  induction T with
  | zero => simp [bernoulliProjWeight]
  | succ T ih =>
    let e : (Fin (T + 1) → Fin n → Bool) ≃ (Fin n → Bool) × (Fin T → Fin n → Bool) :=
      { toFun := fun ω ↦ (ω (Fin.last T), fun t ↦ ω t.castSucc)
        invFun := fun p ↦ Fin.snoc p.2 p.1
        left_inv := fun ω ↦ Fin.snoc_init_self ω
        right_inv := fun ⟨mask, ω'⟩ ↦ by simp }
    rw [Fintype.sum_equiv e _ (fun ⟨mask, ω'⟩ ↦
      (bernoulliLayerWeight p mask * bernoulliProjWeight p ω') •
        ((projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩) *
          orderedMatProd (fun t : Fin T ↦ randProjMatrix ω' t * F t.castSucc))) ?_]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ mask : Fin n → Bool,
          ∑ ω' : Fin T → Fin n → Bool,
            (bernoulliLayerWeight p mask * bernoulliProjWeight p ω') •
              ((projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩) *
                orderedMatProd (fun t : Fin T ↦ randProjMatrix ω' t * F t.castSucc)) =
            (bernoulliLayerWeight p mask • (projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩)) *
              orderedMatProd (fun t : Fin T ↦ projExpectedMatrix p * F t.castSucc) := fun mask ↦ by
        calc
          ∑ ω' : Fin T → Fin n → Bool,
              (bernoulliLayerWeight p mask * bernoulliProjWeight p ω') •
                ((projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩) *
                  orderedMatProd (fun t : Fin T ↦ randProjMatrix ω' t * F t.castSucc))
              = ∑ ω' : Fin T → Fin n → Bool,
                  (bernoulliLayerWeight p mask • (projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩)) *
                    (bernoulliProjWeight p ω' •
                      orderedMatProd (fun t : Fin T ↦ randProjMatrix ω' t * F t.castSucc)) :=
                Finset.sum_congr rfl fun ω' _ ↦ by rw [smul_mul_smul_comm]
          _ = (bernoulliLayerWeight p mask • (projMatrix mask * F ⟨T, Nat.lt_succ_self T⟩)) *
                orderedMatProd (fun t : Fin T ↦ projExpectedMatrix p * F t.castSucc) := by
              rw [← Finset.mul_sum, ih (fun t ↦ F t.castSucc)]
      simp_rw [hinner, ← Finset.sum_mul, ← smul_mul_assoc, ← Finset.sum_mul,
        expected_randProj_single, orderedMatProd_succ]
    · intro ω
      have hw : bernoulliProjWeight p ω =
          bernoulliLayerWeight p (ω (Fin.last T)) *
            bernoulliProjWeight p (fun t : Fin T ↦ ω t.castSucc) := by
        rw [bernoulliProjWeight, Fin.prod_univ_castSucc, mul_comm]; rfl
      rw [hw, orderedMatProd_succ]; rfl

/-- Expected value of the `T`-step random-projection primal–dual product `(eq_expected_product)`. -/
theorem expected_randProj_prod {T m n : ℕ} (p : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (η : Fin T → ℝ) :
    ∑ ω : Fin T → Fin n → Bool,
        bernoulliProjWeight p ω •
          orderedMatProd (fun t ↦ randProjMatrix ω t * (1 - η t • updateM A β)) =
      orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • updateM A β)) :=
  expected_randProj_prod_general p (fun t ↦ 1 - η t • updateM A β)

/-- `projExpectedMatrix p = 1 - p • tildeI`. -/
theorem projExpectedMatrix_eq_one_sub_smul_tildeI {m n : ℕ} (p : ℝ) :
    projExpectedMatrix (m := m) (n := n) p = 1 - p • tildeI := by
  ext (i | i) (j | j) <;> simp [projExpectedMatrix_def, tildeI_def, sub_smul, Matrix.one_apply]

/-- One-step decomposition `P (I - η M) = (I - η M) - p (tildeI - η tildeM)`. -/
theorem projExpectedMatrix_mul_one_sub_smul_updateM {m n : ℕ} (p : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (β η : ℝ) :
    projExpectedMatrix p * (1 - η • updateM A β) =
      (1 - η • updateM A β) - p • (tildeI - η • tildeM A β) := by
  rw [projExpectedMatrix_eq_one_sub_smul_tildeI, sub_mul, one_mul, smul_mul_assoc, mul_sub,
    mul_one, mul_smul_comm, tildeM_def]

private lemma orderedMatProd_sub_smul_powerset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ℕ} (p : ℝ) (G₀ G₁ : Fin T → Matrix ι ι ℝ) :
    orderedMatProd (fun t ↦ G₀ t - p • G₁ t) =
      ∑ S ∈ (Finset.univ : Finset (Fin T)).powerset,
        (-p) ^ S.card • orderedMatProd (fun t ↦ if t ∈ S then G₁ t else G₀ t) := by
  induction T with
  | zero => simp [Finset.powerset_empty]
  | succ T ih =>
    let last : Fin (T + 1) := ⟨T, Nat.lt_succ_self T⟩
    let lift (S : Finset (Fin T)) : Finset (Fin (T + 1)) := S.map Fin.castSuccEmb
    have hnot : ∀ S : Finset (Fin T), last ∉ lift S := by
      simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro S s _; exact (Fin.castSucc_lt_last s).ne
    have hlift_inj : Function.Injective lift := Finset.map_injective Fin.castSuccEmb
    have hins_inj : Function.Injective (fun S ↦ insert last (lift S)) := fun S₁ S₂ hEq ↦
      hlift_inj <| by
        have := congrArg (fun X ↦ X.erase last) hEq
        simpa [Finset.erase_insert (hnot S₁), Finset.erase_insert (hnot S₂)] using this
    have hsplit : (Finset.univ : Finset (Fin (T + 1))).powerset =
        (Finset.univ : Finset (Fin T)).powerset.image lift ∪
          (Finset.univ : Finset (Fin T)).powerset.image (fun S ↦ insert last (lift S)) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_union,
        Finset.mem_image]
      have hinj : Set.InjOn Fin.castSucc (Fin.castSucc ⁻¹' (S : Set (Fin (T + 1)))) :=
        fun _ _ _ _ h ↦ Fin.castSucc_injective T h
      by_cases hlast : last ∈ S
      · refine Or.inr ⟨S.preimage Fin.castSucc hinj, trivial, ?_⟩
        ext x
        simp only [Finset.mem_insert, lift, Finset.mem_map, Finset.mem_preimage,
          Fin.castSuccEmb_apply]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩) <;> assumption
        · intro hx
          rcases eq_or_ne x last with rfl | hne
          · exact Or.inl rfl
          · have hlt : x.1 < T :=
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) (fun h ↦ hne (Fin.ext h))
            exact Or.inr ⟨⟨x.1, hlt⟩, hx, Fin.ext rfl⟩
      · refine Or.inl ⟨S.preimage Fin.castSucc hinj, trivial, ?_⟩
        ext x
        simp only [lift, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hx
          have hne : x ≠ last := fun h ↦ hlast (h ▸ hx)
          have hlt : x.1 < T :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.2) (fun h ↦ hne (Fin.ext h))
          exact ⟨⟨x.1, hlt⟩, hx, Fin.ext rfl⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin T)).powerset.image lift)
        ((Finset.univ : Finset (Fin T)).powerset.image (fun S ↦ insert last (lift S))) := by
      rw [Finset.disjoint_left]; rintro S h1 h2
      rcases Finset.mem_image.mp h1 with ⟨S₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S₂, _, hEq⟩
      exact hnot S₁ (hEq ▸ Finset.mem_insert_self _ _)
    rw [orderedMatProd_succ, ih (fun t ↦ G₀ t.castSucc) (fun t ↦ G₁ t.castSucc),
      sub_mul, Finset.mul_sum, Finset.mul_sum]
    simp_rw [smul_mul_assoc]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hins_inj h), sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_map, orderedMatProd_succ, ite_eq_right (hnot S), mul_smul_comm]
      congr 2; exact congrArg orderedMatProd (funext fun t ↦ by simp [lift])
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.card_insert_of_notMem (hnot S), Finset.card_map, pow_succ, orderedMatProd_succ,
        ite_eq_left (Finset.mem_insert_self _ _), Matrix.mul_smul, smul_smul, ← neg_smul,
        show -(p * (-p) ^ S.card) = (-p) ^ S.card * (-p) by ring]
      congr 2
      exact congrArg orderedMatProd (funext fun t ↦ by
        have hne : t.castSucc ≠ last := (Fin.castSucc_lt_last t).ne
        simp [lift, hne])

/-- Residue of the `p_proj` expansion after factoring out one `p` from all nonempty subsets. -/
def projResidue {T m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (η : Fin T → ℝ)
    (p : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin T)).powerset.erase ∅,
    ((-1 : ℝ) ^ S.card * p ^ (S.card - 1)) •
      orderedMatProd (fun t ↦ if t ∈ S then tildeI - η t • tildeM A β else 1 - η t • updateM A β)

/-- Exact `p_proj` expansion `(eq_expected_product_3)` as leading unprojected term plus
`p • projResidue A β η p`. -/
theorem projExpected_prod_expansion {T m n : ℕ} (p : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (η : Fin T → ℝ) :
    orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • updateM A β)) =
      orderedMatProd (fun t ↦ 1 - η t • updateM A β) + p • projResidue A β η p := by
  simp_rw [projExpectedMatrix_mul_one_sub_smul_updateM]
  rw [orderedMatProd_sub_smul_powerset]
  have hempty : (∅ : Finset (Fin T)) ∈ (Finset.univ : Finset (Fin T)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hempty]
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.notMem_empty, ↓reduceIte]
  congr 1; rw [projResidue, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hpos : 0 < S.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
  rw [smul_smul]; congr 1
  calc (-p) ^ S.card = ((-1 : ℝ) * p) ^ S.card := by rw [neg_one_mul]
    _ = (-1 : ℝ) ^ S.card * p ^ S.card := mul_pow _ _ _
    _ = (-1 : ℝ) ^ S.card * (p * p ^ (S.card - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    _ = p * ((-1 : ℝ) ^ S.card * p ^ (S.card - 1)) := by ring

/-- Exact `(-p)^k`-grouped expansion of the expected projected product. -/
theorem projExpected_prod_powersetCard_expansion {T m n : ℕ} (p : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (η : Fin T → ℝ) :
    orderedMatProd (fun t ↦ projExpectedMatrix p * (1 - η t • updateM A β)) =
      ∑ k ∈ Finset.range (T + 1), (-p) ^ k •
        ∑ S ∈ (Finset.univ : Finset (Fin T)).powersetCard k,
          orderedMatProd (fun t ↦
            if t ∈ S then tildeI - η t • tildeM A β else 1 - η t • updateM A β) := by
  simp_rw [projExpectedMatrix_mul_one_sub_smul_updateM]
  rw [orderedMatProd_sub_smul_powerset]
  have hpw : (Finset.univ : Finset (Fin T)).powerset =
      (Finset.range (T + 1)).biUnion (Finset.univ : Finset (Fin T)).powersetCard := by
    ext S; simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
  rw [hpw, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro S hi hj
    exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

end RandomProjection

/-! ### 4. SVD 2×2 Block-Diagonalization of `M` -/

section SVDBlockDiagonalization

/-- Orthogonal matrix `Q` built from the columns of `D.U` and `D.V` for `m ≤ n`. -/
def svdBlockQ {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n) :
    Matrix (Fin n ⊕ Fin m) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl (i, ⟨0, _⟩) => Sum.elim (fun a ↦ D.V a (Fin.castLE hm i)) (fun _ ↦ 0) r
    | Sum.inl (i, ⟨1, _⟩) => Sum.elim (fun _ ↦ 0) (fun b ↦ D.U b i) r
    | Sum.inr j => Sum.elim (fun a ↦ D.V a ⟨m + j.1, by omega⟩) (fun _ ↦ 0) r

theorem svdBlockQ_def {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n) :
    svdBlockQ hm D =
      Matrix.of fun r c ↦ match c with
        | Sum.inl (i, ⟨0, _⟩) => Sum.elim (fun a ↦ D.V a (Fin.castLE hm i)) (fun _ ↦ 0) r
        | Sum.inl (i, ⟨1, _⟩) => Sum.elim (fun _ ↦ 0) (fun b ↦ D.U b i) r
        | Sum.inr j => Sum.elim (fun a ↦ D.V a ⟨m + j.1, by omega⟩) (fun _ ↦ 0) r := rfl

@[simp] lemma svdBlockQ_inl_inl_zero {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (a : Fin n) (i : Fin m) :
    svdBlockQ hm D (Sum.inl a) (Sum.inl (i, 0)) = D.V a (Fin.castLE hm i) := rfl
@[simp] lemma svdBlockQ_inr_inl_zero {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (b i : Fin m) : svdBlockQ hm D (Sum.inr b) (Sum.inl (i, 0)) = 0 := rfl
@[simp] lemma svdBlockQ_inl_inl_one {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (a : Fin n) (i : Fin m) : svdBlockQ hm D (Sum.inl a) (Sum.inl (i, 1)) = 0 := rfl
@[simp] lemma svdBlockQ_inr_inl_one {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (b i : Fin m) : svdBlockQ hm D (Sum.inr b) (Sum.inl (i, 1)) = D.U b i := rfl
@[simp] lemma svdBlockQ_inl_inr {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (a : Fin n) (j : Fin (n - m)) :
    svdBlockQ hm D (Sum.inl a) (Sum.inr j) = D.V a ⟨m + j.1, by omega⟩ := rfl
@[simp] lemma svdBlockQ_inr_inr {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (b : Fin m) (j : Fin (n - m)) : svdBlockQ hm D (Sum.inr b) (Sum.inr j) = 0 := rfl

/-- Block-diagonal matrix on `Fin m × Fin 2` placing `B i` in the `i`-th `2 × 2` block. -/
def blockDiag2x2 {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem blockDiag2x2_def {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2x2 B = Matrix.of fun p q ↦ if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

@[simp, grind =] theorem blockDiag2x2_apply {m : ℕ} (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (p q : Fin m × Fin 2) : blockDiag2x2 B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := rfl

@[simp] theorem blockDiag2x2_one {m : ℕ} :
    blockDiag2x2 (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; by_cases hi : i₁ = i₂ <;> simp [hi, Matrix.one_apply, Prod.ext_iff]

@[simp] theorem blockDiag2x2_sub {m : ℕ} (B C : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2x2 (fun i ↦ B i - C i) = blockDiag2x2 B - blockDiag2x2 C := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; by_cases hi : i₁ = i₂ <;> simp [hi]

@[simp] theorem blockDiag2x2_smul {m : ℕ} (r : ℝ) (B : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2x2 (fun i ↦ r • B i) = r • blockDiag2x2 B := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; by_cases hi : i₁ = i₂ <;> simp [hi]

@[simp] theorem blockDiag2x2_mul {m : ℕ} (B C : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2x2 (fun i ↦ B i * C i) = blockDiag2x2 B * blockDiag2x2 C := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  simp only [blockDiag2x2_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : i₁ = k
    · by_cases h2 : k = i₂
      · exact absurd (h1.trans h2) hi
      · simp [h2]
    · simp [h1]

/-- Block-diagonal matrix `Λ = diag(B(σ₁), …, B(σ_m), 0_{(n-m)×(n-m)})`. -/
def blockLambda (β : ℝ) (m n : ℕ) (hm : m ≤ n) (s : Fin (min m n) → ℝ) :
    Matrix ((Fin m × Fin 2) ⊕ Fin (n - m)) ((Fin m × Fin 2) ⊕ Fin (n - m)) ℝ :=
  Matrix.fromBlocks
    (blockDiag2x2 (fun i : Fin m ↦ blockB β (s (Fin.castLE (le_min le_rfl hm) i)))) 0 0 0

theorem blockLambda_def (β : ℝ) (m n : ℕ) (hm : m ≤ n) (s : Fin (min m n) → ℝ) :
    blockLambda β m n hm s =
      Matrix.fromBlocks
        (blockDiag2x2 (fun i : Fin m ↦ blockB β (s (Fin.castLE (le_min le_rfl hm) i))))
        0 0 0 := rfl

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

/-- Columns of `svdBlockQ hm D` are orthonormal: `Qᵀ * Q = 1`. -/
theorem svdBlockQ_transpose_mul_self {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    (svdBlockQ hm D)ᵀ * svdBlockQ hm D = 1 := by
  have hU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hD.1
  have hV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.2.1
  have hUentry : ∀ i₁ i₂ : Fin m, ∑ b : Fin m, D.U b i₁ * D.U b i₂ = if i₁ = i₂ then 1 else 0 :=
    fun i₁ i₂ ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU i₁) i₂
  have hVentry : ∀ k₁ k₂ : Fin n, ∑ a : Fin n, D.V a k₁ * D.V a k₂ = if k₁ = k₂ then 1 else 0 :=
    fun k₁ k₂ ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV k₁) k₂
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rcases c₁ with ⟨i₁, a₁⟩ | j₁ <;> rcases c₂ with ⟨i₂, a₂⟩ | j₂
  · rcases fin_two_cases a₁ with rfl | rfl <;> rcases fin_two_cases a₂ with rfl | rfl
    · simp [hVentry, (Fin.castLE_injective hm).eq_iff]
    · simp
    · simp
    · simp [hUentry]
  · rcases fin_two_cases a₁ with rfl | rfl
    · have hne : (Fin.castLE hm i₁ : Fin n) ≠ ⟨m + j₂.1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hVentry, hne]
    · simp
  · rcases fin_two_cases a₂ with rfl | rfl
    · have hne : (⟨m + j₁.1, by omega⟩ : Fin n) ≠ Fin.castLE hm i₂ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hVentry, hne]
    · simp
  · have heq : (⟨m + j₁.1, by omega⟩ : Fin n) = ⟨m + j₂.1, by omega⟩ ↔ j₁ = j₂ := by
      simp [Fin.ext_iff]
    simp [hVentry, heq]

/-- Rows of `svdBlockQ hm D` are orthonormal: `Q * Qᵀ = 1`. -/
theorem svdBlockQ_mul_transpose {m n : ℕ} (hm : m ≤ n) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    svdBlockQ hm D * (svdBlockQ hm D)ᵀ = 1 := by
  have hU : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hD.1
  have hV : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.2.1
  have hUentry : ∀ b₁ b₂ : Fin m, ∑ i : Fin m, D.U b₁ i * D.U b₂ i = if b₁ = b₂ then 1 else 0 :=
    fun b₁ b₂ ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU b₁) b₂
  have hVentry : ∀ a₁ a₂ : Fin n, ∑ k : Fin n, D.V a₁ k * D.V a₂ k = if a₁ = a₂ then 1 else 0 :=
    fun a₁ a₂ ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV a₁) a₂
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Matrix.one_apply]
  rcases r₁ with a₁ | b₁ <;> rcases r₂ with a₂ | b₂
  · have hsplit :
        (∑ i : Fin m, D.V a₁ (Fin.castLE hm i) * D.V a₂ (Fin.castLE hm i)) +
          ∑ j : Fin (n - m), D.V a₁ ⟨m + j.1, by omega⟩ * D.V a₂ ⟨m + j.1, by omega⟩ =
          ∑ k : Fin n, D.V a₁ k * D.V a₂ k := by
      let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
      let g : Fin m ⊕ Fin (n - m) → ℝ := Sum.elim
        (fun i ↦ D.V a₁ (Fin.castLE hm i) * D.V a₂ (Fin.castLE hm i))
        (fun j ↦ D.V a₁ ⟨m + j.1, by omega⟩ * D.V a₂ ⟨m + j.1, by omega⟩)
      calc (∑ i : Fin m, D.V a₁ (Fin.castLE hm i) * D.V a₂ (Fin.castLE hm i)) +
            ∑ j : Fin (n - m), D.V a₁ ⟨m + j.1, by omega⟩ * D.V a₂ ⟨m + j.1, by omega⟩
          = ∑ x : Fin m ⊕ Fin (n - m), g x := (Fintype.sum_sum_type g).symm
        _ = ∑ k : Fin n, D.V a₁ k * D.V a₂ k :=
            Fintype.sum_equiv e g (fun k ↦ D.V a₁ k * D.V a₂ k) fun x ↦ by
              rcases x with i | j <;> rfl
    simp only [svdBlockQ_inl_inl_zero, svdBlockQ_inl_inl_one, mul_zero, add_zero,
      svdBlockQ_inl_inr, hsplit, hVentry, Sum.inl.injEq]
  · simp
  · simp
  · simp [hUentry]

/-- SVD `2 × 2` block-diagonalization `(eq_block_diagonalize_M)`: `M = Q * Λ * Qᵀ`. -/
theorem updateM_eq_svdBlockQ_mul {m n : ℕ} (hm : m ≤ n) (β : ℝ) {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) :
    updateM A β = svdBlockQ hm D * blockLambda β m n hm D.s * (svdBlockQ hm D)ᵀ := by
  have hThin := hD.toOrderedThinSVD.1
  have hAeq := hThin.eq_sum_smul_vecMulVec
  have hAtA : Aᵀ * A = D.toThin.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.toThin.Vᵀ := by
    have hU : D.toThin.Uᵀ * D.toThin.U = 1 := Matrix.isOrthonormalCols_iff.mp hThin.1
    rw [hThin.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose]
    calc D.toThin.V * (Matrix.diagonal D.s * D.toThin.Uᵀ) *
          (D.toThin.U * Matrix.diagonal D.s * D.toThin.Vᵀ)
        = D.toThin.V * Matrix.diagonal D.s * (D.toThin.Uᵀ * D.toThin.U) *
            Matrix.diagonal D.s * D.toThin.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.toThin.V * (Matrix.diagonal D.s * Matrix.diagonal D.s) * D.toThin.Vᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.toThin.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.toThin.Vᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext k; exact (sq (D.s k)).symm
  let e : Fin m ≃ Fin (min m n) := finCongr (min_eq_left hm).symm
  have hs : ∀ i : Fin m, e i = Fin.castLE (le_min le_rfl hm) i := fun _ ↦ Fin.ext rfl
  have hV : ∀ i : Fin m, Fin.castLE (min_le_right m n) (e i) = Fin.castLE hm i :=
    fun _ ↦ Fin.ext rfl
  have hAentry : ∀ k₁ : Fin m, ∀ j₂ : Fin n,
      A k₁ j₂ = ∑ i : Fin m, D.s (Fin.castLE (le_min le_rfl hm) i) * D.U k₁ i *
        D.V j₂ (Fin.castLE hm i) := fun k₁ j₂ ↦ by
    rw [hAeq]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact (Fintype.sum_equiv e (fun i ↦ D.s (Fin.castLE (le_min le_rfl hm) i) *
      D.U k₁ i * D.V j₂ (Fin.castLE hm i)) _ fun i ↦ by simp [hs i, mul_assoc]).symm
  have hAtAentry : ∀ j₁ j₂ : Fin n,
      (Aᵀ * A) j₁ j₂ = ∑ i : Fin m, D.s (Fin.castLE (le_min le_rfl hm) i) ^ 2 *
        D.V j₁ (Fin.castLE hm i) * D.V j₂ (Fin.castLE hm i) := fun j₁ j₂ ↦ by
    rw [hAtA, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.FullSVD.toThin_V,
      Matrix.submatrix_apply, id_eq]
    exact (Fintype.sum_equiv e (fun i ↦ D.s (Fin.castLE (le_min le_rfl hm) i) ^ 2 *
      D.V j₁ (Fin.castLE hm i) * D.V j₂ (Fin.castLE hm i)) _ fun i ↦ by
        rw [hV i, hs i]; ring).symm
  ext r₁ r₂; rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, blockLambda_def, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, blockDiag2x2_apply]
  have hinner : ∀ (i : Fin m) (a : Fin 2) (r : Fin n ⊕ Fin m),
      (∑ i' : Fin m, ∑ b : Fin 2,
          (if i = i' then blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)) a b else 0) *
            svdBlockQ hm D r (Sum.inl (i', b))) =
        ∑ b : Fin 2, blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)) a b *
          svdBlockQ hm D r (Sum.inl (i, b)) := fun i a r ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rcases r₁ with j₁ | k₁ <;> rcases r₂ with j₂ | k₂
  · simp only [updateM_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul,
      hAtAentry, Finset.mul_sum, Fin.sum_univ_two, Fin.isValue, svdBlockQ_inl_inl_zero,
      svdBlockQ_inl_inl_one, mul_zero, add_zero, blockB_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [updateM_def, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, hAentry,
      Fin.sum_univ_two, Fin.isValue, svdBlockQ_inl_inl_zero, svdBlockQ_inl_inl_one,
      svdBlockQ_inr_inl_zero, svdBlockQ_inr_inl_one, mul_zero, zero_mul, add_zero,
      zero_add, blockB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [updateM_def, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, hAentry,
      Fin.sum_univ_two, Fin.isValue, svdBlockQ_inr_inl_zero, svdBlockQ_inr_inl_one,
      svdBlockQ_inl_inl_zero, svdBlockQ_inl_inl_one, mul_zero, zero_mul, add_zero,
      zero_add, blockB_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp [updateM_def, Fin.sum_univ_two, blockB_def]

/-- Product factorization `(I - η_T M) ⋯ (I - η_1 M) = Q * (∏ (I - η_t Λ)) * Qᵀ`. -/
theorem orderedMatProd_sub_smul_updateM {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (η : Fin T → ℝ) :
    orderedMatProd (fun t ↦ 1 - η t • updateM A β) =
      svdBlockQ hm D *
        orderedMatProd (fun t ↦ 1 - η t • blockLambda β m n hm D.s) *
        (svdBlockQ hm D)ᵀ := by
  have hQQt : svdBlockQ hm D * (svdBlockQ hm D)ᵀ = 1 := svdBlockQ_mul_transpose hm hD
  have hQtQ : (svdBlockQ hm D)ᵀ * svdBlockQ hm D = 1 := svdBlockQ_transpose_mul_self hm hD
  induction T with
  | zero => simpa [orderedMatProd_zero, Matrix.mul_one] using hQQt.symm
  | succ T ih =>
    rw [orderedMatProd_succ, orderedMatProd_succ, ih (fun t ↦ η t.castSucc)]
    have hstep : 1 - η ⟨T, Nat.lt_succ_self T⟩ • updateM A β =
        svdBlockQ hm D * (1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm D.s) *
          (svdBlockQ hm D)ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]
      conv_lhs => rw [updateM_eq_svdBlockQ_mul hm β hD, Matrix.mul_assoc, ← Matrix.mul_smul,
        ← Matrix.smul_mul, ← Matrix.mul_assoc]
    rw [hstep]
    calc
      svdBlockQ hm D * (1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm D.s) *
          (svdBlockQ hm D)ᵀ *
          (svdBlockQ hm D *
            orderedMatProd (fun t : Fin T ↦ 1 - η t.castSucc • blockLambda β m n hm D.s) *
            (svdBlockQ hm D)ᵀ)
          = svdBlockQ hm D * (1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm D.s) *
              ((svdBlockQ hm D)ᵀ * svdBlockQ hm D) *
              orderedMatProd (fun t : Fin T ↦ 1 - η t.castSucc • blockLambda β m n hm D.s) *
              (svdBlockQ hm D)ᵀ := by simp only [Matrix.mul_assoc]
      _ = svdBlockQ hm D *
            ((1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm D.s) *
              orderedMatProd (fun t : Fin T ↦ 1 - η t.castSucc • blockLambda β m n hm D.s)) *
            (svdBlockQ hm D)ᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The `Fin (n - m)` projection of `(svdBlockQ hm D)ᵀ *ᵥ v` vanishes iff `v` is orthogonal
to every `Fin (n - m)` column of `svdBlockQ hm D`. -/
theorem mem_ker_inr_svdBlockQ_iff {m n : ℕ} (hm : m ≤ n) (D : Matrix.FullSVD m n)
    (v : Fin n ⊕ Fin m → ℝ) :
    (∀ j : Fin (n - m), ((svdBlockQ hm D)ᵀ *ᵥ v) (Sum.inr j) = 0) ↔
      ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 :=
  forall_congr' fun j ↦ by simp [Matrix.mulVec, dotProduct, Matrix.col_apply]

private lemma orderedMatProd_sub_smul_blockLambda {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    (s : Fin (min m n) → ℝ) (η : Fin T → ℝ) :
    orderedMatProd (fun t ↦ 1 - η t • blockLambda β m n hm s) =
      Matrix.fromBlocks
        (blockDiag2x2 (fun i : Fin m ↦
          orderedMatProd (fun t : Fin T ↦
            1 - η t • blockB β (s (Fin.castLE (le_min le_rfl hm) i)))))
        0 0 1 := by
  induction T with
  | zero => simp [orderedMatProd_zero, Matrix.fromBlocks_one]
  | succ T ih =>
    rw [orderedMatProd_succ, ih (fun t ↦ η t.castSucc)]
    have hstep : 1 - η ⟨T, Nat.lt_succ_self T⟩ • blockLambda β m n hm s =
        Matrix.fromBlocks
          (blockDiag2x2 (fun i : Fin m ↦
            1 - η ⟨T, Nat.lt_succ_self T⟩ • blockB β (s (Fin.castLE (le_min le_rfl hm) i))))
          0 0 1 := by
      rw [blockLambda_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg,
        Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      congr 1
      · rw [← blockDiag2x2_one, ← blockDiag2x2_smul, ← sub_eq_add_neg, ← blockDiag2x2_sub]
      · simp
      · simp
      · simp
    rw [hstep, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add, Matrix.mul_one,
      ← blockDiag2x2_mul]
    congr 1

/-- Operator-norm upper bound `(eq_minmax_no_projection_block_diagonal)` for vectors orthogonal
to the `Fin (n - m)` kernel block of `svdBlockQ hm D` (valid for all `m ≤ n`). -/
theorem orderedMatProd_sub_smul_updateM_mulVec_norm_le_sup {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (η : Fin T → ℝ) (v : Fin n ⊕ Fin m → ℝ)
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    let P := fun i : Fin m ↦
      orderedMatProd (fun t ↦ 1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)))
    euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) ≤
      ((Finset.univ.sup (fun i : Fin m ↦ ‖P i‖₊) : NNReal) : ℝ) * euclidNorm v := by
  intro P
  set w := (svdBlockQ hm D)ᵀ *ᵥ v
  have hQQt : svdBlockQ hm D * (svdBlockQ hm D)ᵀ = 1 := svdBlockQ_mul_transpose hm hD
  have hQtQ : (svdBlockQ hm D)ᵀ * svdBlockQ hm D = 1 := svdBlockQ_transpose_mul_self hm hD
  have hw_inr : ∀ j : Fin (n - m), w (Sum.inr j) = 0 :=
    (mem_ker_inr_svdBlockQ_iff hm D v).mpr hv
  have hv_eq : v = svdBlockQ hm D *ᵥ w := by
    rw [show w = (svdBlockQ hm D)ᵀ *ᵥ v from rfl, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
  have hnorm_w : euclidNorm w = euclidNorm v := by
    rw [hv_eq, euclidNorm_mulVec_of_transpose_mul_self hQtQ]
  let Λprod := orderedMatProd (fun t : Fin T ↦ 1 - η t • blockLambda β m n hm D.s)
  have hact : orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v =
      svdBlockQ hm D *ᵥ (Λprod *ᵥ w) := by
    rw [orderedMatProd_sub_smul_updateM hm β hD η, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec v, ← Matrix.mulVec_mulVec v]
  rw [hact, euclidNorm_mulVec_of_transpose_mul_self hQtQ, ← hnorm_w]
  let Cnn : NNReal := Finset.univ.sup (fun i : Fin m ↦ ‖P i‖₊)
  let C : ℝ := (Cnn : ℝ)
  have hC : 0 ≤ C := Cnn.2
  refine (sq_le_sq₀ (euclidNorm_nonneg _) (mul_nonneg hC (euclidNorm_nonneg _))).mp ?_
  rw [mul_pow, euclidNorm_sq, euclidNorm_sq]
  have hΛ : Λprod *ᵥ w =
      Sum.elim
        (fun p : Fin m × Fin 2 ↦ (P p.1 *ᵥ fun a ↦ w (Sum.inl (p.1, a))) p.2)
        (fun j : Fin (n - m) ↦ w (Sum.inr j)) := by
    dsimp only [Λprod]
    rw [orderedMatProd_sub_smul_blockLambda, Matrix.fromBlocks_mulVec]
    ext (⟨i, a⟩ | j)
    · simp only [Sum.elim_inl, Function.comp_def, Matrix.zero_mulVec, add_zero, Matrix.mulVec,
        dotProduct, blockDiag2x2_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [P]
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  have hdot_prod : (Λprod *ᵥ w) ⬝ᵥ (Λprod *ᵥ w) =
      ∑ i : Fin m, euclidNorm (P i *ᵥ fun a ↦ w (Sum.inl (i, a))) ^ 2 := by
    rw [hΛ]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_prod_type, hw_inr, mul_zero, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidNorm_sq, dotProduct]
  have hdot_w : w ⬝ᵥ w = ∑ i : Fin m, euclidNorm (fun a ↦ w (Sum.inl (i, a))) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, hw_inr, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidNorm_sq, dotProduct]
  rw [hdot_prod, hdot_w, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hPi : ‖P i‖ ≤ C := by
    change (‖P i‖₊ : ℝ) ≤ (Cnn : ℝ)
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin m ↦ ‖P j‖₊) (Finset.mem_univ i))
  have hmul : euclidNorm (P i *ᵥ fun a ↦ w (Sum.inl (i, a))) ≤
      C * euclidNorm (fun a ↦ w (Sum.inl (i, a))) :=
    (euclidNorm_mulVec_le_l2_opNorm (P i) _).trans
      (mul_le_mul_of_nonneg_right hPi (euclidNorm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (euclidNorm_nonneg _) hmul 2

/-- Operator-norm upper bound `(eq_minmax_no_projection_block_diagonal)` for `0 < m` using
`Finset.sup'` of the `2 × 2` block operator norms. -/
theorem orderedMatProd_sub_smul_updateM_mulVec_norm_le {T m n : ℕ} [NeZero m] (hm : m ≤ n)
    (β : ℝ) {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (η : Fin T → ℝ) (v : Fin n ⊕ Fin m → ℝ)
    (hv : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) :
    let P := fun i : Fin m ↦
      orderedMatProd (fun t ↦ 1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)))
    euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) ≤
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖P i‖)) * euclidNorm v := by
  intro P
  have hle := orderedMatProd_sub_smul_updateM_mulVec_norm_le_sup hm β hD η v hv
  have hsup : ((Finset.univ.sup (fun i : Fin m ↦ ‖P i‖₊) : NNReal) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖P i‖) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, _, hj⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : Fin m ↦ ‖P i‖₊)
      rw [hj]; exact Finset.le_sup' (fun i : Fin m ↦ ‖P i‖) (Finset.mem_univ j)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin m ↦ ‖P j‖₊) (Finset.mem_univ i))
  simpa only [← hsup] using hle

private lemma exists_unit_mulVec_norm_eq_l2_opNorm (P : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ y : Fin 2 → ℝ, euclidNorm y = 1 ∧ euclidNorm (P *ᵥ y) = ‖P‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) P
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    (isCompact_sphere 0 1).exists_isMaxOn hS_ne (continuous_norm.comp T.continuous).continuousOn
  have hy₀_norm : ‖y₀‖ = 1 := by simpa using hy₀_mem
  have hbound : ‖P‖ ≤ ‖T y₀‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
      have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp [u, norm_smul, hxn.ne']
      have hmax : ‖T u‖ ≤ ‖T y₀‖ := hy₀_max hu
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hxn, mul_comm] at hmax
      exact hmax
  have heq : ‖T y₀‖ = ‖P‖ := le_antisymm
    ((T.le_opNorm y₀).trans_eq (by rw [hy₀_norm, mul_one]; exact Matrix.l2_opNorm_toEuclideanCLM P))
    hbound
  refine ⟨y₀.ofLp, ?_, ?_⟩
  · simpa [euclidNorm_def] using hy₀_norm
  · have hTy : T y₀ = (EuclideanSpace.equiv (Fin 2) ℝ).symm (P *ᵥ y₀.ofLp) := by
      ext i; simp [T]
    rw [euclidNorm_def, ← hTy]; exact heq

/-- Blockwise attainability for `orderedMatProd_sub_smul_updateM_mulVec_norm_le`: for each
`i : Fin m`, there is a nonzero vector `v` orthogonal to every `Fin (n - m)` column of
`svdBlockQ hm D` achieving `euclidNorm (orderedMatProd ... *ᵥ v) = ‖P i‖ * euclidNorm v`. -/
theorem exists_orderedMatProd_sub_smul_updateM_mulVec_norm_eq {T m n : ℕ} (hm : m ≤ n) (β : ℝ)
    {D : Matrix.FullSVD m n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A)
    (η : Fin T → ℝ) (i : Fin m) :
    let P_i := orderedMatProd (fun t ↦ 1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i)))
    ∃ v : Fin n ⊕ Fin m → ℝ,
      v ≠ 0 ∧
      (∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0) ∧
      euclidNorm (orderedMatProd (fun t ↦ 1 - η t • updateM A β) *ᵥ v) =
        ‖P_i‖ * euclidNorm v := by
  intro P_i
  obtain ⟨y, hy_norm, hy_op⟩ := exists_unit_mulVec_norm_eq_l2_opNorm P_i
  let w : (Fin m × Fin 2) ⊕ Fin (n - m) → ℝ :=
    Sum.elim (fun p ↦ if p.1 = i then y p.2 else 0) (fun _ ↦ 0)
  let v : Fin n ⊕ Fin m → ℝ := svdBlockQ hm D *ᵥ w
  have hQtQ : (svdBlockQ hm D)ᵀ * svdBlockQ hm D = 1 := svdBlockQ_transpose_mul_self hm hD
  have hv_norm : euclidNorm v = 1 := by
    rw [show v = svdBlockQ hm D *ᵥ w from rfl, euclidNorm_mulVec_of_transpose_mul_self hQtQ]
    have hsq : euclidNorm w ^ 2 = euclidNorm y ^ 2 := by
      rw [euclidNorm_sq, euclidNorm_sq]
      simp only [w, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hy_norm, one_pow] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [euclidNorm_nonneg w])
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, euclidNorm_zero] at hv_norm; exact zero_ne_one hv_norm
  have hv_orth : ∀ j : Fin (n - m), (svdBlockQ hm D).col (Sum.inr j) ⬝ᵥ v = 0 := by
    rw [← mem_ker_inr_svdBlockQ_iff]; intro j
    rw [show v = svdBlockQ hm D *ᵥ w from rfl, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]; rfl
  refine ⟨v, hv_ne, hv_orth, ?_⟩
  let Λprod := orderedMatProd (fun t ↦ 1 - η t • blockLambda β m n hm D.s)
  rw [hv_norm, mul_one, orderedMatProd_sub_smul_updateM hm β hD η,
    show v = svdBlockQ hm D *ᵥ w from rfl, Matrix.mulVec_mulVec w, Matrix.mul_assoc, hQtQ,
    Matrix.mul_one, ← Matrix.mulVec_mulVec w, euclidNorm_mulVec_of_transpose_mul_self hQtQ]
  have hsq : euclidNorm (Λprod *ᵥ w) ^ 2 = euclidNorm (P_i *ᵥ y) ^ 2 := by
    dsimp only [Λprod]
    rw [orderedMatProd_sub_smul_blockLambda, Matrix.fromBlocks_mulVec, euclidNorm_sq, euclidNorm_sq]
    simp only [Function.comp_def, Matrix.zero_mulVec, add_zero, zero_add, Matrix.one_mulVec, w,
      Sum.elim_inl, Sum.elim_inr, dotProduct, Fintype.sum_sum_type, mul_zero,
      Finset.sum_const_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmul : (blockDiag2x2 (fun i' : Fin m ↦
          orderedMatProd (fun t : Fin T ↦
            1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) i')))) *ᵥ
          fun p : Fin m × Fin 2 ↦ if p.1 = i then y p.2 else 0) (i, a) = (P_i *ᵥ y) a := by
        simp only [Matrix.mulVec, dotProduct, blockDiag2x2_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp [P_i]
        · intro i' _ hi'; simp [Ne.symm hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [hmul]
    · intro i' _ hi'
      have hzero : ∀ a : Fin 2, (blockDiag2x2 (fun j : Fin m ↦
          orderedMatProd (fun t : Fin T ↦
            1 - η t • blockB β (D.s (Fin.castLE (le_min le_rfl hm) j)))) *ᵥ
          fun p : Fin m × Fin 2 ↦ if p.1 = i then y p.2 else 0) (i', a) = 0 := fun a ↦ by
        simp only [Matrix.mulVec, dotProduct, blockDiag2x2_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases h1 : i' = k
        · by_cases h2 : k = i
          · exact absurd (h1.trans h2) hi'
          · simp [h2]
        · simp [h1]
      simp [hzero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hy_op]
  exact (sq_eq_sq₀ (euclidNorm_nonneg _) (euclidNorm_nonneg _)).mp hsq

end SVDBlockDiagonalization

/-! ### 5. Exact 4×4 LMI Equivalence -/

section LMIEquivalence

/-- The `4 × 4` block symmetric matrix `[[s I₂, Pᵀ], [P, s I₂]]`. -/
def lmi4x4Block (P : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Pᵀ P
    (s • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem lmi4x4Block_def (P : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    lmi4x4Block P s =
      Matrix.fromBlocks (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) Pᵀ P
        (s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

private lemma posSemidef_sq_smul_sub_transpose_mul_self_iff (P : Matrix (Fin 2) (Fin 2) ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).PosSemidef ↔ ‖P‖ ≤ s := by
  have hHerm : (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, star_trivial]
  have hquad_eq : ∀ x : Fin 2 → ℝ,
      star x ⬝ᵥ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P) *ᵥ x =
        (s * euclidNorm x) ^ 2 - euclidNorm (P *ᵥ x) ^ 2 := fun x ↦ by
    have hptp : x ⬝ᵥ (Pᵀ * P) *ᵥ x = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hptp, ← euclidNorm_sq, ← euclidNorm_sq, mul_pow]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hquad⟩
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hs fun x ↦ ?_
    have hq := hquad x.ofLp
    rw [hquad_eq, sub_nonneg] at hq
    have hle := (sq_le_sq₀ (euclidNorm_nonneg _)
      (mul_nonneg hs (euclidNorm_nonneg _))).mp hq
    have h1 : (EuclideanSpace.equiv (Fin 2) ℝ).symm (P *ᵥ x.ofLp) =
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) P) x := rfl
    have h2 : (EuclideanSpace.equiv (Fin 2) ℝ).symm x.ofLp = x := rfl
    simpa only [euclidNorm_def, h1, h2] using hle
  · intro hle
    refine ⟨hHerm, fun x ↦ ?_⟩
    rw [hquad_eq, sub_nonneg]
    have hmul : euclidNorm (P *ᵥ x) ≤ s * euclidNorm x :=
      (euclidNorm_mulVec_le_l2_opNorm P x).trans
        (mul_le_mul_of_nonneg_right hle (euclidNorm_nonneg x))
    exact pow_le_pow_left₀ (euclidNorm_nonneg _) hmul 2

/-- Equivalence between `PosSemidef (lmi4x4Block P s)` and the Schur-complement inequality
`0 ≤ s ∧ (s ^ 2 • 1 - Pᵀ * P).PosSemidef` `(eq_minmax_polynomial)`. -/
theorem posSemidef_lmi4x4Block_iff_schur (P : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    (lmi4x4Block P s).PosSemidef ↔
      0 ≤ s ∧ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).PosSemidef := by
  by_cases hs_neg : s < 0
  · constructor
    · intro h
      have hdiag : 0 ≤ lmi4x4Block P s (Sum.inl 0) (Sum.inl 0) := h.diag_nonneg
      have hdiag' : 0 ≤ s := by
        simpa only [lmi4x4Block_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one] using hdiag
      exact absurd hdiag' (not_le.mpr hs_neg)
    · intro ⟨hs, _⟩; exact absurd hs (not_le.mpr hs_neg)
  have hs_nonneg : 0 ≤ s := not_lt.mp hs_neg
  rcases eq_or_lt_of_le hs_nonneg with rfl | hs_pos
  · constructor
    · intro h
      have hP0 : P = 0 := by
        ext i j; by_contra hij
        let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single j 1) (Pi.single i (-P i j))
        have hq : 0 ≤ star x ⬝ᵥ (lmi4x4Block P 0 *ᵥ x) := h.dotProduct_mulVec_nonneg x
        simp only [lmi4x4Block_def, zero_smul, star_trivial, Matrix.fromBlocks_mulVec,
          Matrix.zero_mulVec, zero_add, add_zero, Matrix.dotProduct_block, Function.comp_def,
          x, Sum.elim_inl, Sum.elim_inr] at hq
        have h1 : (Pi.single j (1 : ℝ)) ⬝ᵥ (Pᵀ *ᵥ Pi.single i (-P i j)) = -(P i j ^ 2) := by
          simp [Matrix.mulVec_single, mul_comm, sq]
        have h2 : (Pi.single i (-P i j)) ⬝ᵥ (P *ᵥ Pi.single j (1 : ℝ)) = -(P i j ^ 2) := by
          simp [Matrix.mulVec_single, sq]
        rw [h1, h2] at hq
        exact hij (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
      subst hP0; simp [Matrix.PosSemidef.zero]
    · rintro ⟨_, h⟩
      have htr : 0 ≤ ((0 : ℝ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P).trace :=
        h.trace_nonneg
      have hPtP : (Pᵀ * P).trace ≤ 0 := by simpa using htr
      have hPtP_nonneg : 0 ≤ (Pᵀ * P).trace :=
        (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg
      have hP0 : P = 0 :=
        Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (le_antisymm hPtP hPtP_nonneg)
      subst hP0; simp [lmi4x4Block_def, Matrix.PosSemidef.zero]
  · let D : Matrix (Fin 2) (Fin 2) ℝ := s • 1
    have hD_posDef : D.PosDef := Matrix.PosDef.one.smul hs_pos
    let _ : Invertible D :=
      ⟨s⁻¹ • 1, by simp [D, smul_smul, hs_pos.ne'], by simp [D, smul_smul, hs_pos.ne']⟩
    have hD_inv : D⁻¹ = s⁻¹ • 1 := Matrix.inv_eq_left_inv (by simp [D, smul_smul, hs_pos.ne'])
    have hfrom := Matrix.PosDef.fromBlocks₂₂ D Pᵀ (hD := hD_posDef)
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hfrom
    have hblock : Matrix.fromBlocks D Pᵀ P D = lmi4x4Block P s := by simp [lmi4x4Block_def, D]
    rw [hblock] at hfrom
    rw [hfrom]
    have hschur : D - Pᵀ * D⁻¹ * P = s⁻¹ • (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pᵀ * P) := by
      rw [hD_inv]
      simp only [D, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub, smul_smul]
      congr 1; ext i j
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [field]
    rw [hschur]
    refine ⟨fun h ↦ ⟨hs_pos.le, ?_⟩, fun ⟨_, h⟩ ↦ h.smul (inv_nonneg.mpr hs_pos.le)⟩
    have hsmul := h.smul hs_pos.le
    simpa only [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul] using hsmul

/-- Exact `4 × 4` LMI equivalence: `PosSemidef (lmi4x4Block P s) ↔ 0 ≤ s ∧ ‖P‖ ≤ s`. -/
theorem posSemidef_lmi4x4Block_iff_opNorm_le (P : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    (lmi4x4Block P s).PosSemidef ↔ 0 ≤ s ∧ ‖P‖ ≤ s := by
  rw [posSemidef_lmi4x4Block_iff_schur]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, (posSemidef_sq_smul_sub_transpose_mul_self_iff P hs).mp h⟩,
    fun ⟨hs, h⟩ ↦ ⟨hs, (posSemidef_sq_smul_sub_transpose_mul_self_iff P hs).mpr h⟩⟩

/-- Matrix polynomial `I₂ + ∑_{k=0}^{T-1} a_k B^{k+1}`. -/
def polyBlockMatrix {T : ℕ} (a : Fin T → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := 1 + ∑ k : Fin T, a k • B ^ (k.1 + 1)

theorem polyBlockMatrix_def {T : ℕ} (a : Fin T → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    polyBlockMatrix a B = 1 + ∑ k : Fin T, a k • B ^ (k.1 + 1) := rfl

/-- Expanded `4 × 4` SDP linear matrix inequality `s I₄ + J₀ + ∑ k, a_k J_k`. -/
def lmi4x4Poly {T : ℕ} (a : Fin T → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  s • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) +
    Matrix.fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
    ∑ k : Fin T, a k • Matrix.fromBlocks 0 (B ^ (k.1 + 1))ᵀ (B ^ (k.1 + 1)) 0

theorem lmi4x4Poly_def {T : ℕ} (a : Fin T → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    lmi4x4Poly a B s =
      s • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) +
        Matrix.fromBlocks 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
        ∑ k : Fin T, a k • Matrix.fromBlocks 0 (B ^ (k.1 + 1))ᵀ (B ^ (k.1 + 1)) 0 := rfl

/-- Exact equality `lmi4x4Poly a B s = lmi4x4Block (polyBlockMatrix a B) s`. -/
theorem lmi4x4Poly_eq_lmi4x4Block {T : ℕ} (a : Fin T → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (s : ℝ) : lmi4x4Poly a B s = lmi4x4Block (polyBlockMatrix a B) s := by
  have hsum : (∑ k : Fin T, a k • Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (B ^ (k.1 + 1))ᵀ (B ^ (k.1 + 1)) 0) =
      Matrix.fromBlocks 0 (∑ k : Fin T, a k • (B ^ (k.1 + 1))ᵀ)
        (∑ k : Fin T, a k • B ^ (k.1 + 1)) 0 := by
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Matrix.smul_apply]
  rw [lmi4x4Poly_def, hsum, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add, lmi4x4Block_def, polyBlockMatrix_def]
  simp only [smul_zero, add_zero, zero_add, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_sum, Matrix.transpose_smul]

theorem posSemidef_lmi4x4Poly_iff_opNorm_le {T : ℕ} (a : Fin T → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    (lmi4x4Poly a B s).PosSemidef ↔ 0 ≤ s ∧ ‖polyBlockMatrix a B‖ ≤ s := by
  rw [lmi4x4Poly_eq_lmi4x4Block, posSemidef_lmi4x4Block_iff_opNorm_le]

theorem posSemidef_lmi4x4Poly_iff_schur {T : ℕ} (a : Fin T → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) :
    (lmi4x4Poly a B s).PosSemidef ↔
      0 ≤ s ∧ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (polyBlockMatrix a B)ᵀ * polyBlockMatrix a B).PosSemidef := by
  rw [lmi4x4Poly_eq_lmi4x4Block, posSemidef_lmi4x4Block_iff_schur]

/-- Any stepsize product `orderedMatProd (fun t ↦ 1 - η t • B)` expands as a degree-`T` matrix
polynomial `polyBlockMatrix a B`. -/
theorem exists_orderedMatProd_sub_smul_eq_polyBlockMatrix {T : ℕ} (η : Fin T → ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ a : Fin T → ℝ, orderedMatProd (fun t ↦ 1 - η t • B) = polyBlockMatrix a B := by
  induction T with
  | zero => exact ⟨Fin.elim0, by simp [orderedMatProd_zero, polyBlockMatrix_def]⟩
  | succ T ih =>
    obtain ⟨a, ha⟩ := ih (fun t ↦ η t.castSucc)
    let ηT := η ⟨T, Nat.lt_succ_self T⟩
    let a' : Fin (T + 1) → ℝ := fun k ↦
      (if hk : k.1 < T then a ⟨k.1, hk⟩ else 0) -
        ηT * (if hk : k.1 = 0 then 1 else a ⟨k.1 - 1, by omega⟩)
    refine ⟨a', ?_⟩
    rw [orderedMatProd_succ, ha, polyBlockMatrix_def, polyBlockMatrix_def]
    have hmul : (1 - ηT • B) * (1 + ∑ k : Fin T, a k • B ^ (k.1 + 1)) =
        1 + (∑ k : Fin T, a k • B ^ (k.1 + 1)) - ηT • B -
          ∑ k : Fin T, (ηT * a k) • B ^ (k.1 + 2) := by
      rw [sub_mul, one_mul, smul_mul_assoc, mul_add, mul_one, smul_add, Finset.mul_sum,
        Finset.smul_sum]
      simp_rw [Matrix.mul_smul, smul_smul, ← pow_succ']; abel
    have h1 : (∑ k : Fin (T + 1), (if hk : k.1 < T then a ⟨k.1, hk⟩ else 0) • B ^ (k.1 + 1)) =
        ∑ k : Fin T, a k • B ^ (k.1 + 1) := by rw [Fin.sum_univ_castSucc]; simp
    have h2 : (∑ k : Fin (T + 1),
          (ηT * (if hk : k.1 = 0 then 1 else a ⟨k.1 - 1, by omega⟩)) • B ^ (k.1 + 1)) =
        ηT • B + ∑ k : Fin T, (ηT * a k) • B ^ (k.1 + 2) := by
      rw [Fin.sum_univ_succ]; simp [Fin.val_succ, add_assoc, mul_smul]
    have h3 : (∑ k : Fin (T + 1), a' k • B ^ (k.1 + 1)) =
        (∑ k : Fin (T + 1), (if hk : k.1 < T then a ⟨k.1, hk⟩ else 0) • B ^ (k.1 + 1)) -
          ∑ k : Fin (T + 1),
            (ηT * (if hk : k.1 = 0 then 1 else a ⟨k.1 - 1, by omega⟩)) • B ^ (k.1 + 1) := by
      simp_rw [a', sub_smul, Finset.sum_sub_distrib]
    rw [hmul, h3, h1, h2]; abel

end LMIEquivalence

/-! ### 6. Section 5.1 Toy LP Witness -/

section ToyLPWitness

/-- Toy LP constraint matrix `A = !![1]` (`1 × 1`). -/
def toyA : Matrix (Fin 1) (Fin 1) ℝ := !![1]
/-- Definitional unfolding of `toyA`. -/
theorem toyA_def : toyA = !![1] := rfl
/-- Toy LP primal cost vector `c = ![1]`. -/
def toyC : Fin 1 → ℝ := ![1]
/-- Definitional unfolding of `toyC`. -/
theorem toyC_def : toyC = ![1] := rfl
/-- Toy LP right-hand-side vector `b = ![200]`. -/
def toyB : Fin 1 → ℝ := ![200]
/-- Definitional unfolding of `toyB`. -/
theorem toyB_def : toyB = ![200] := rfl
/-- Toy LP penalty parameter `β = 4`. -/
def toyBeta : ℝ := 4
/-- Definitional unfolding of `toyBeta`. -/
theorem toyBeta_def : toyBeta = 4 := rfl
/-- Toy LP primal KKT solution `x^* = ![200]`. -/
def toyXStar : Fin 1 → ℝ := ![200]
/-- Toy LP dual KKT solution `y^* = ![-1]`. -/
def toyYStar : Fin 1 → ℝ := ![-1]
theorem toy_isEqKKTSol : IsEqKKTSol toyC toyA toyB toyXStar toyYStar := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [toyC, toyA, toyB, toyXStar, toyYStar, Matrix.mulVec, dotProduct]
theorem toy_isKKTSol : IsKKTSol toyC toyA toyB toyXStar toyYStar :=
  toy_isEqKKTSol.to_isKKTSol fun j ↦ by fin_cases j; norm_num [toyXStar]
theorem toy_isPrimalOptimal : LinearProgramming.IsPrimalOptimal toyA toyB toyC toyXStar :=
  toy_isKKTSol.to_isPrimalOptimal
theorem toy_isDualOptimal : LinearProgramming.IsDualOptimal toyA toyB toyC (-toyYStar) :=
  toy_isKKTSol.neg_to_isDualOptimal
theorem toy_updateM_eq_fromBlocks :
    updateM toyA toyBeta = Matrix.fromBlocks !![(4 : ℝ)] !![1] !![-1] !![0] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [updateM_def, toyA, toyBeta, Matrix.mul_apply]
theorem toy_updateM_submatrix_eq :
    (updateM toyA toyBeta).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      !![(4 : ℝ), 1; -1, 0] := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [h0, h1, updateM_def, toyA, toyBeta, Matrix.mul_apply]
theorem toy_blockB_eq : blockB 4 1 = !![(4 : ℝ), 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [blockB_def]
end ToyLPWitness
end Papers.arxiv_2412_21068
