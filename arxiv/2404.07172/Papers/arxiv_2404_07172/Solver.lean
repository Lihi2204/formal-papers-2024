module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neel Mishra, Bamdev Mishra, Pratik
   Jawanpuria, Pawan Kumar, "A Gauss-Newton Approach for Min-Max Optimization in Generative
   Adversarial Networks", arXiv:2404.07172 (v1), https://arxiv.org/abs/2404.07172. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Gauss-Newton Min-Max Solver, Sherman-Morrison Preconditioner, and Adaptive Iterations

Formalization under standard Lean axioms of the Gauss-Newton preconditioned first-order
min-max solver, Sherman-Morrison rank-one inversion, minimax vector field Jacobian, fixed-point
reformulation, adaptive momentum variant, and per-iteration operation count from arXiv:2404.07172v1
("A Gauss-Newton Approach for Min-Max Optimization in Generative Adversarial Networks").

## Main declarations

- **Product-sum Euclidean equivalence**: `prodSumEquiv`, `prodSumEquiv_apply`,
  `prodSumEquiv_symm_apply`, `norm_sq_prodSumEquiv`, `norm_prodSumEquiv`, `inner_prodSumEquiv`.
- **Local Nash equilibria**: `IsLocalNashEq`, `IsStrictLocalNashEq`, `IsMaxMinLocalNashEq`,
  `IsStrictMaxMinLocalNashEq`, `IsStrictLocalNashEq.isLocalNashEq`,
  `IsStrictMaxMinLocalNashEq.isMaxMinLocalNashEq`,
  `isMaxMinLocalNashEq_iff_isLocalNashEq_neg`,
  `isStrictMaxMinLocalNashEq_iff_isStrictLocalNashEq_neg`.
- **Minimax gradient vector field and Jacobian**: `gradX`, `gradY`, `minimaxVec`, `minimaxField`,
  `minimaxVec_eq_zero_iff`, `minimaxField_eq_zero_iff`, `minimaxVec_eq_zero_of_isLocalNashEq`,
  `hessXX`, `hessXY`, `hessYX`, `hessYY`, `minimaxJacobianMatrix`, `hessXX_isSymm`,
  `hessYY_isSymm`, `transpose_hessXY_eq_hessYX`, `fderiv_fderiv_uncurry_eq`,
  `hasFDerivAt_minimaxField`.
- **Gauss-Newton preconditioner and Sherman-Morrison inverse**: `gaussNewtonMatrix`,
  `isSymm_gaussNewtonMatrix`, `posDef_gaussNewtonMatrix`, `isUnit_gaussNewtonMatrix`,
  `isUnit_gaussNewtonMatrix_of_pos`, `shermanMorrisonInv`,
  `gaussNewtonMatrix_mul_shermanMorrisonInv`, `shermanMorrisonInv_mul_gaussNewtonMatrix`,
  `inv_gaussNewtonMatrix_eq_shermanMorrison`, `inv_gaussNewtonMatrix_eq_shermanMorrison_of_pos`,
  `precondMatrix`, `precondMatrix_mulVec_eq`, `precondMatrix_zero`, `tableOnePlayerUpdate_eq`,
  `tableOnePlayerUpdate_apply`.
- **Fixed-point operator, algorithms, and per-step complexity**: `fixedPointMap`,
  `fixedPointMap_of_stationary`, `hasFDerivAt_fixedPointMap_of_stationary`, `algOneStep`,
  `algOneIter`, `algOneStep_eq_fixedPointMap`, `algOneIter_eq_fixedPointMap_iterate`,
  `algOneIter_of_stationary`, `AdaptiveState`, `algTwoInit`, `algTwoStep`, `algTwoIter`,
  `algTwoStep_stationary`, `algTwoStep_eq_self_of_stationary`, `algTwoIter_stationary`,
  `algTwoStep_theta_nonneg`, `algOneFlopCount`, `algOneFlopCount_eq`,
  `bilinear_saddle_solver_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.07172v1`):

- Section 1.1 (Eq. (1), Eq. (2)): `IsLocalNashEq`,
  `IsStrictLocalNashEq`, `IsMaxMinLocalNashEq`, `IsStrictMaxMinLocalNashEq`.
- Section 1.2 (Table 1): `tableOnePlayerUpdate_eq`,
  `tableOnePlayerUpdate_apply`.
- Section 2 (Eq. (3)–Eq. (6)):
  `gaussNewtonMatrix`, `shermanMorrisonInv`, `inv_gaussNewtonMatrix_eq_shermanMorrison`,
  `precondMatrix`, `precondMatrix_mulVec_eq`, `fixedPointMap`.
- Section 2 (Algorithm 1, Algorithm 2): `algOneStep`, `algOneIter`,
  `algOneStep_eq_fixedPointMap`, `AdaptiveState`, `algTwoInit`, `algTwoStep`, `algTwoIter`,
  `algTwoStep_stationary`.
- Section 3 (Eq. (7), Jacobian display, Eq. (8), Eq. (9)):
  `gradX`, `gradY`, `minimaxVec`, `minimaxField`, `hessXX`, `hessXY`, `hessYX`, `hessYY`,
  `minimaxJacobianMatrix`, `hessXX_isSymm`, `hessYY_isSymm`, `transpose_hessXY_eq_hessYX`,
  `hasFDerivAt_minimaxField`, `precondMatrix_zero`, `hasFDerivAt_fixedPointMap_of_stationary`.
- Section 4.4 (per-step arithmetic cost): `algOneFlopCount`, `algOneFlopCount_eq`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2404_07172

/-! ### 1. Product-Sum Euclidean Equivalence -/

section ProductSum

/-- Isometric continuous linear equivalence identifying
`EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` with `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
@[expose] noncomputable def prodSumEquiv (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  let le : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    { toFun := fun p ↦ WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp)
      invFun := fun q ↦ (WithLp.toLp 2 (q.ofLp ∘ Sum.inl), WithLp.toLp 2 (q.ofLp ∘ Sum.inr))
      left_inv := fun p ↦ by ext i <;> rfl
      right_inv := fun q ↦ by ext (i | j) <;> rfl
      map_add' := fun p₁ p₂ ↦ by ext (i | j) <;> rfl
      map_smul' := fun c p ↦ by ext (i | j) <;> rfl }
  { toLinearEquiv := le
    continuous_toFun := le.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := le.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp, grind =]
theorem prodSumEquiv_apply (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    prodSumEquiv m n p = WithLp.toLp 2 (Sum.elim p.1.ofLp p.2.ofLp) := rfl

@[simp, grind =]
theorem prodSumEquiv_symm_apply (m n : ℕ) (q : EuclideanSpace ℝ (Fin m ⊕ Fin n)) :
    (prodSumEquiv m n).symm q =
      (WithLp.toLp 2 (q.ofLp ∘ Sum.inl), WithLp.toLp 2 (q.ofLp ∘ Sum.inr)) := rfl

/-- Squared Euclidean norm preservation under `prodSumEquiv`. -/
theorem norm_sq_prodSumEquiv (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖prodSumEquiv m n p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, prodSumEquiv_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

/-- Euclidean norm preservation under `prodSumEquiv`. -/
theorem norm_prodSumEquiv (m n : ℕ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ‖prodSumEquiv m n p‖ = Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [← norm_sq_prodSumEquiv, Real.sqrt_sq (norm_nonneg _)]

/-- Inner product decomposition under `prodSumEquiv`. -/
theorem inner_prodSumEquiv (m n : ℕ)
    (p q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    ⟪prodSumEquiv m n p, prodSumEquiv m n q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  simp only [PiLp.inner_apply, prodSumEquiv_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]

end ProductSum

/-! ### 2. Local Nash Equilibria for Two-Player Zero-Sum Games -/

section LocalNash

variable {m n : ℕ}

/-- Local Nash equilibrium for the min-max game `min_x max_y f(x, y)` at `p₀ = (x₀, y₀)`:
there exists `ε > 0` such that `f(x₀, y) ≤ f(x₀, y₀) ≤ f(x, y₀)` on the open `ε`-ball. -/
@[expose] def IsLocalNashEq (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p₀.1 p.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p.1 p₀.2

theorem isLocalNashEq_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsLocalNashEq f p₀ =
      (∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p₀.1 p.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p.1 p₀.2) :=
  rfl

@[simp, grind =]
theorem isLocalNashEq_iff (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsLocalNashEq f p₀ ↔
      ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p₀.1 p.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p.1 p₀.2 :=
  Iff.rfl

/-- Strict local Nash equilibrium for `min_x max_y f(x, y)` at `p₀ = (x₀, y₀)`:
unilateral deviations within an `ε`-ball strictly worsen the deviating player's objective. -/
@[expose] def IsStrictLocalNashEq (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
    (p.2 ≠ p₀.2 → f p₀.1 p.2 < f p₀.1 p₀.2) ∧ (p.1 ≠ p₀.1 → f p₀.1 p₀.2 < f p.1 p₀.2)

theorem isStrictLocalNashEq_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStrictLocalNashEq f p₀ =
      (∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
        (p.2 ≠ p₀.2 → f p₀.1 p.2 < f p₀.1 p₀.2) ∧ (p.1 ≠ p₀.1 → f p₀.1 p₀.2 < f p.1 p₀.2)) :=
  rfl

@[simp, grind =]
theorem isStrictLocalNashEq_iff (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStrictLocalNashEq f p₀ ↔
      ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
        (p.2 ≠ p₀.2 → f p₀.1 p.2 < f p₀.1 p₀.2) ∧ (p.1 ≠ p₀.1 → f p₀.1 p₀.2 < f p.1 p₀.2) :=
  Iff.rfl

/-- Local Nash equilibrium for the max-min game `max_x min_y f(x, y)` at `p₀ = (x₀, y₀)`:
`f(x, y₀) ≤ f(x₀, y₀) ≤ f(x₀, y)` on an open `ε`-ball around `p₀`. -/
@[expose] def IsMaxMinLocalNashEq (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p.1 p₀.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p₀.1 p.2

theorem isMaxMinLocalNashEq_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsMaxMinLocalNashEq f p₀ =
      (∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p.1 p₀.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p₀.1 p.2) :=
  rfl

@[simp, grind =]
theorem isMaxMinLocalNashEq_iff (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsMaxMinLocalNashEq f p₀ ↔
      ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε, f p.1 p₀.2 ≤ f p₀.1 p₀.2 ∧ f p₀.1 p₀.2 ≤ f p₀.1 p.2 :=
  Iff.rfl

/-- Strict local Nash equilibrium for `max_x min_y f(x, y)` at `p₀ = (x₀, y₀)`. -/
@[expose]
def IsStrictMaxMinLocalNashEq (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
    (p.1 ≠ p₀.1 → f p.1 p₀.2 < f p₀.1 p₀.2) ∧ (p.2 ≠ p₀.2 → f p₀.1 p₀.2 < f p₀.1 p.2)

theorem isStrictMaxMinLocalNashEq_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStrictMaxMinLocalNashEq f p₀ =
      (∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
        (p.1 ≠ p₀.1 → f p.1 p₀.2 < f p₀.1 p₀.2) ∧ (p.2 ≠ p₀.2 → f p₀.1 p₀.2 < f p₀.1 p.2)) :=
  rfl

@[simp, grind =]
theorem isStrictMaxMinLocalNashEq_iff
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStrictMaxMinLocalNashEq f p₀ ↔
      ∃ ε > 0, ∀ p ∈ Metric.ball p₀ ε,
        (p.1 ≠ p₀.1 → f p.1 p₀.2 < f p₀.1 p₀.2) ∧ (p.2 ≠ p₀.2 → f p₀.1 p₀.2 < f p₀.1 p.2) :=
  Iff.rfl

/-- Every strict local Nash equilibrium is a local Nash equilibrium. -/
theorem IsStrictLocalNashEq.isLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (h : IsStrictLocalNashEq f p₀) : IsLocalNashEq f p₀ := by
  obtain ⟨ε, hε, hb⟩ := h
  refine ⟨ε, hε, fun p hp ↦ ⟨?_, ?_⟩⟩
  · by_cases h2 : p.2 = p₀.2
    · rw [h2]
    · exact (hb p hp).1 h2 |>.le
  · by_cases h1 : p.1 = p₀.1
    · rw [h1]
    · exact (hb p hp).2 h1 |>.le

/-- Every strict max-min local Nash equilibrium is a max-min local Nash equilibrium. -/
theorem IsStrictMaxMinLocalNashEq.isMaxMinLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (h : IsStrictMaxMinLocalNashEq f p₀) : IsMaxMinLocalNashEq f p₀ := by
  obtain ⟨ε, hε, hb⟩ := h
  refine ⟨ε, hε, fun p hp ↦ ⟨?_, ?_⟩⟩
  · by_cases h1 : p.1 = p₀.1
    · rw [h1]
    · exact (hb p hp).1 h1 |>.le
  · by_cases h2 : p.2 = p₀.2
    · rw [h2]
    · exact (hb p hp).2 h2 |>.le

/-- Max-min local Nash equilibria of `f` coincide with min-max local Nash equilibria of `-f`. -/
theorem isMaxMinLocalNashEq_iff_isLocalNashEq_neg
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsMaxMinLocalNashEq f p₀ ↔ IsLocalNashEq (fun x y ↦ -f x y) p₀ := by
  simp only [isMaxMinLocalNashEq_iff, isLocalNashEq_iff, neg_le_neg_iff, and_comm]

/-- Strict max-min local Nash equilibria of `f` coincide with strict local Nash equilibria of
`-f`. -/
theorem isStrictMaxMinLocalNashEq_iff_isStrictLocalNashEq_neg
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    IsStrictMaxMinLocalNashEq f p₀ ↔ IsStrictLocalNashEq (fun x y ↦ -f x y) p₀ := by
  simp only [isStrictMaxMinLocalNashEq_iff, isStrictLocalNashEq_iff, neg_lt_neg_iff, and_comm]

end LocalNash

/-! ### 3. Minimax Gradient Vector Field and Block Jacobian -/

section VectorFieldAndJacobian

variable {m n : ℕ}

/-- Partial gradient of `f` with respect to the min-player parameter `x` at `(x, y)`. -/
@[expose] noncomputable def gradX (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun u ↦ f u y) x

theorem gradX_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradX f x y = gradient (fun u ↦ f u y) x := rfl

@[simp, grind =]
theorem gradX_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (gradX f x y).ofLp i = fderiv ℝ (fun u ↦ f u y) x (EuclideanSpace.single i 1) := by
  have h : (gradX f x y).ofLp i = ⟪gradX f x y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h]
  simp [gradX, gradient]

/-- Partial gradient of `f` with respect to the max-player parameter `y` at `(x, y)`. -/
@[expose] noncomputable def gradY (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun w ↦ f x w) y

theorem gradY_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    gradY f x y = gradient (fun w ↦ f x w) y := rfl

@[simp, grind =]
theorem gradY_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (gradY f x y).ofLp j = fderiv ℝ (fun w ↦ f x w) y (EuclideanSpace.single j 1) := by
  have h : (gradY f x y).ofLp j = ⟪gradY f x y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [h]
  simp [gradY, gradient]

/-- Combined minimax gradient coordinate vector `[∇_x f(x, y), -∇_y f(x, y)]^T`. -/
@[expose] noncomputable def minimaxVec (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : Fin m ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ (gradX f p.1 p.2).ofLp i) (fun j ↦ -(gradY f p.1 p.2).ofLp j)

theorem minimaxVec_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxVec f p =
      Sum.elim (fun i ↦ (gradX f p.1 p.2).ofLp i) (fun j ↦ -(gradY f p.1 p.2).ofLp j) :=
  rfl

@[simp, grind =]
theorem minimaxVec_inl (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    minimaxVec f p (Sum.inl i) = (gradX f p.1 p.2).ofLp i := rfl

@[simp, grind =]
theorem minimaxVec_inr (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    minimaxVec f p (Sum.inr j) = -(gradY f p.1 p.2).ofLp j := rfl

/-- Minimax gradient vector field in `EuclideanSpace ℝ (Fin m ⊕ Fin n)`. -/
@[expose]
noncomputable def minimaxField (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
  WithLp.toLp 2 (minimaxVec f p)

theorem minimaxField_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxField f p = WithLp.toLp 2 (minimaxVec f p) := rfl

@[simp, grind =]
theorem minimaxField_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : Fin m ⊕ Fin n) :
    (minimaxField f p).ofLp k = minimaxVec f p k := rfl

/-- Stationary points of `minimaxVec` are precisely points where both partial gradients vanish. -/
theorem minimaxVec_eq_zero_iff (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxVec f p = 0 ↔ gradX f p.1 p.2 = 0 ∧ gradY f p.1 p.2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      exact congr_fun h (Sum.inl i)
    · ext j
      have hj := congr_fun h (Sum.inr j)
      simp only [minimaxVec_inr, Pi.zero_apply, neg_eq_zero] at hj
      exact hj
  · rintro ⟨hx, hy⟩
    ext (i | j)
    · simp [hx]
    · simp [hy]

/-- Stationary points of `minimaxField` are points where both partial gradients vanish. -/
theorem minimaxField_eq_zero_iff (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxField f p = 0 ↔ gradX f p.1 p.2 = 0 ∧ gradY f p.1 p.2 = 0 := by
  rw [← minimaxVec_eq_zero_iff]
  constructor
  · intro h
    ext k
    exact congr_arg (fun q : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ q.ofLp k) h
  · intro h
    ext k
    simp [h]

/-- First-order necessary condition: any differentiable local Nash equilibrium is stationary for
`minimaxVec`. -/
theorem minimaxVec_eq_zero_of_isLocalNashEq
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hnash : IsLocalNashEq f p₀)
    (hdx : DifferentiableAt ℝ (fun u ↦ f u p₀.2) p₀.1)
    (hdy : DifferentiableAt ℝ (fun w ↦ f p₀.1 w) p₀.2) :
    minimaxVec f p₀ = 0 := by
  obtain ⟨ε, hε, hb⟩ := hnash
  have hmin : IsLocalMin (fun u ↦ f u p₀.2) p₀.1 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun u hu ↦ (hb (u, p₀.2) ?_).2⟩
    simpa [Prod.dist_eq, max_lt_iff, dist_self, hε] using hu
  have hmax : IsLocalMax (fun w ↦ f p₀.1 w) p₀.2 := by
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun w hw ↦ (hb (p₀.1, w) ?_).1⟩
    simpa [Prod.dist_eq, max_lt_iff, dist_self, hε] using hw
  rw [minimaxVec_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · simp [gradX, gradient, hmin.hasFDerivAt_eq_zero hdx.hasFDerivAt]
  · simp [gradY, gradient, hmax.hasFDerivAt_eq_zero hdy.hasFDerivAt]

/-- Second-order partial Hessian block `∇²_{xx} f(x, y)`. -/
@[expose] noncomputable def hessXX (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  Optimization.hessianMatrix (fun u ↦ f u y) x

theorem hessXX_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessXX f x y = Optimization.hessianMatrix (fun u ↦ f u y) x := rfl

@[simp, grind =]
theorem hessXX_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i i' : Fin m) :
    hessXX f x y i i' =
      fderiv ℝ (fderiv ℝ (fun u ↦ f u y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) :=
  rfl

/-- Mixed second-order partial derivative block `∇²_{xy} f(x, y)`. -/
@[expose] noncomputable def hessXY (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
      (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1)

theorem hessXY_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessXY f x y = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
        (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1) :=
  rfl

@[simp, grind =]
theorem hessXY_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    hessXY f x y i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
        (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1) :=
  rfl

/-- Mixed second-order partial derivative block `∇²_{yx} f(x, y)`. -/
@[expose] noncomputable def hessYX (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
      (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0)

theorem hessYX_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessYX f x y = Matrix.of fun j i ↦
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
        (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0) :=
  rfl

@[simp, grind =]
theorem hessYX_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) (i : Fin m) :
    hessYX f x y j i =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y)
        (0, EuclideanSpace.single j 1) (EuclideanSpace.single i 1, 0) :=
  rfl

/-- Second-order partial Hessian block `∇²_{yy} f(x, y)`. -/
@[expose] noncomputable def hessYY (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix (fun w ↦ f x w) y

theorem hessYY_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    hessYY f x y = Optimization.hessianMatrix (fun w ↦ f x w) y := rfl

@[simp, grind =]
theorem hessYY_apply (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (j j' : Fin n) :
    hessYY f x y j j' =
      fderiv ℝ (fderiv ℝ (fun w ↦ f x w)) y
        (EuclideanSpace.single j 1) (EuclideanSpace.single j' 1) :=
  rfl

/-- Block Jacobian matrix of the minimax gradient vector field `minimaxField`:
`[[∇²_{xx} f, ∇²_{xy} f], [-∇²_{yx} f, -∇²_{yy} f]]`. -/
@[expose] noncomputable def minimaxJacobianMatrix
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (hessXX f p.1 p.2) (hessXY f p.1 p.2) (-hessYX f p.1 p.2) (-hessYY f p.1 p.2)

theorem minimaxJacobianMatrix_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxJacobianMatrix f p =
      Matrix.fromBlocks
        (hessXX f p.1 p.2) (hessXY f p.1 p.2) (-hessYX f p.1 p.2) (-hessYY f p.1 p.2) :=
  rfl

private lemma contDiffAt_slice_fst
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    ContDiffAt ℝ 2 (fun u ↦ f u p₀.2) p₀.1 := by
  have hmap : ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin m) ↦ (u, p₀.2)) p₀.1 :=
    contDiffAt_id.prodMk contDiffAt_const
  change ContDiffAt ℝ 2 (Function.uncurry f ∘ fun u : EuclideanSpace ℝ (Fin m) ↦ (u, p₀.2)) p₀.1
  exact hf.comp p₀.1 hmap

private lemma contDiffAt_slice_snd
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    ContDiffAt ℝ 2 (fun w ↦ f p₀.1 w) p₀.2 := by
  have hmap : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦ (p₀.1, w)) p₀.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  change ContDiffAt ℝ 2 (Function.uncurry f ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ (p₀.1, w)) p₀.2
  exact hf.comp p₀.2 hmap

/-- Symmetry of the min-player Hessian block `∇²_{xx} f` under `C^2` regularity. -/
theorem hessXX_isSymm (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    (hessXX f p₀.1 p₀.2).IsSymm :=
  Optimization.hessianMatrix_isSymm (contDiffAt_slice_fst hf)

/-- Symmetry of the max-player Hessian block `∇²_{yy} f` under `C^2` regularity. -/
theorem hessYY_isSymm (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    (hessYY f p₀.1 p₀.2).IsSymm :=
  Optimization.hessianMatrix_isSymm (contDiffAt_slice_snd hf)

/-- Schwarz's mixed-derivative symmetry `(∇²_{xy} f)^T = ∇²_{yx} f` under `C^2` regularity. -/
theorem transpose_hessXY_eq_hessYX
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    (hessXY f p₀.1 p₀.2)ᵀ = hessYX f p₀.1 p₀.2 := by
  rcases p₀ with ⟨x₀, y₀⟩
  ext j i
  simp only [transpose_apply, hessXY_apply, hessYX_apply]
  exact hf.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1)

private lemma fderiv_fderiv_slice_fst
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (fun u ↦ f u p₀.2)) p₀.1 u₁ u₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (u₁, 0) (u₂, 0) := by
  let E := EuclideanSpace ℝ (Fin m)
  let G := EuclideanSpace ℝ (Fin n)
  let inlL := ContinuousLinearMap.inl ℝ E G
  have hmap : ∀ u, HasFDerivAt (fun z : E ↦ (z, p₀.2)) inlL u :=
    fun u ↦ (hasFDerivAt_id u).prodMk (hasFDerivAt_const p₀.2 u)
  have hdiff : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry f) z :=
    (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun u ↦ f u p₀.2) =ᶠ[𝓝 p₀.1]
      fun u ↦ (fderiv ℝ (Function.uncurry f) (u, p₀.2)).comp inlL := by
    filter_upwards [(hmap p₀.1).continuousAt.eventually hdiff] with u hu
    exact (hu.hasFDerivAt.comp u (hmap u)).fderiv
  rw [heq.fderiv_eq]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) p₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let preInl : StrongDual ℝ (E × G) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E (E × G) ℝ).flip inlL
  have hcomp : HasFDerivAt (fun u ↦ preInl (fderiv ℝ (Function.uncurry f) (u, p₀.2)))
      (preInl.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀).comp inlL)) p₀.1 :=
    preInl.hasFDerivAt.comp p₀.1 (hd2.hasFDerivAt.comp p₀.1 (hmap p₀.1))
  have hfd : fderiv ℝ (fun u ↦ (fderiv ℝ (Function.uncurry f) (u, p₀.2)).comp inlL) p₀.1 =
      preInl.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀).comp inlL) := hcomp.fderiv
  rw [hfd]
  rfl

private lemma fderiv_fderiv_slice_snd
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) (w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun w ↦ f p₀.1 w)) p₀.2 w₁ w₂ =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (0, w₁) (0, w₂) := by
  let E := EuclideanSpace ℝ (Fin m)
  let G := EuclideanSpace ℝ (Fin n)
  let inrL := ContinuousLinearMap.inr ℝ E G
  have hmap : ∀ w, HasFDerivAt (fun z : G ↦ (p₀.1, z)) inrL w :=
    fun w ↦ (hasFDerivAt_const p₀.1 w).prodMk (hasFDerivAt_id w)
  have hdiff : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry f) z :=
    (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun w ↦ f p₀.1 w) =ᶠ[𝓝 p₀.2]
      fun w ↦ (fderiv ℝ (Function.uncurry f) (p₀.1, w)).comp inrL := by
    filter_upwards [(hmap p₀.2).continuousAt.eventually hdiff] with w hw
    exact (hw.hasFDerivAt.comp w (hmap w)).fderiv
  rw [heq.fderiv_eq]
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) p₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let preInr : StrongDual ℝ (E × G) →L[ℝ] StrongDual ℝ G :=
    (ContinuousLinearMap.compL ℝ G (E × G) ℝ).flip inrL
  have hcomp : HasFDerivAt (fun w ↦ preInr (fderiv ℝ (Function.uncurry f) (p₀.1, w)))
      (preInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀).comp inrL)) p₀.2 :=
    preInr.hasFDerivAt.comp p₀.2 (hd2.hasFDerivAt.comp p₀.2 (hmap p₀.2))
  have hfd : fderiv ℝ (fun w ↦ (fderiv ℝ (Function.uncurry f) (p₀.1, w)).comp inrL) p₀.2 =
      preInr.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀).comp inrL) := hcomp.fderiv
  rw [hfd]
  rfl

private lemma sum_ofLp_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) = v := by
  ext j
  simp [Pi.single_apply]

/-- Block quadratic-form expansion of the second Fréchet derivative of `Function.uncurry f` in
terms of `hessXX`, `hessXY`, `hessYX`, and `hessYY`. -/
theorem fderiv_fderiv_uncurry_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀)
    (dx₁ dx₂ : EuclideanSpace ℝ (Fin m)) (dy₁ dy₂ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx₁, dy₁) (dx₂, dy₂) =
      dx₁.ofLp ⬝ᵥ (hessXX f p₀.1 p₀.2 *ᵥ dx₂.ofLp) +
      dx₁.ofLp ⬝ᵥ (hessXY f p₀.1 p₀.2 *ᵥ dy₂.ofLp) +
      dy₁.ofLp ⬝ᵥ (hessYX f p₀.1 p₀.2 *ᵥ dx₂.ofLp) +
      dy₁.ofLp ⬝ᵥ (hessYY f p₀.1 p₀.2 *ᵥ dy₂.ofLp) := by
  rcases p₀ with ⟨x₀, y₀⟩
  set D2 := fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x₀, y₀)
  have hxx : D2 (dx₁, 0) (dx₂, 0) = dx₁.ofLp ⬝ᵥ (hessXX f x₀ y₀ *ᵥ dx₂.ofLp) := by
    rw [← fderiv_fderiv_slice_fst hf dx₁ dx₂]
    exact Optimization.fderiv_fderiv_eq_dotProduct_mulVec (fun u ↦ f u y₀) x₀ dx₁ dx₂
  have hyy : D2 (0, dy₁) (0, dy₂) = dy₁.ofLp ⬝ᵥ (hessYY f x₀ y₀ *ᵥ dy₂.ofLp) := by
    rw [← fderiv_fderiv_slice_snd hf dy₁ dy₂]
    exact Optimization.fderiv_fderiv_eq_dotProduct_mulVec (fun w ↦ f x₀ w) y₀ dy₁ dy₂
  have hsum_x1 : (dx₁, (0 : EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin m, dx₁.ofLp i •
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
    ext i
    · simp [Prod.fst_sum, sum_ofLp_smul_single]
    · simp [Prod.snd_sum]
  have hsum_y1 : ((0 : EuclideanSpace ℝ (Fin m)), dy₁) =
      ∑ j : Fin n, dy₁.ofLp j •
        ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ)) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, sum_ofLp_smul_single]
  have hsum_x2 : (dx₂, (0 : EuclideanSpace ℝ (Fin n))) =
      ∑ i : Fin m, dx₂.ofLp i •
        (EuclideanSpace.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) := by
    ext i
    · simp [Prod.fst_sum, sum_ofLp_smul_single]
    · simp [Prod.snd_sum]
  have hsum_y2 : ((0 : EuclideanSpace ℝ (Fin m)), dy₂) =
      ∑ j : Fin n, dy₂.ofLp j •
        ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j (1 : ℝ)) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, sum_ofLp_smul_single]
  have hxy : D2 (dx₁, 0) (0, dy₂) = dx₁.ofLp ⬝ᵥ (hessXY f x₀ y₀ *ᵥ dy₂.ofLp) := by
    rw [hsum_x1, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hsum_y2, map_sum]
    simp only [map_smul, smul_eq_mul, hessXY_apply, mul_comm]
    rfl
  have hyx : D2 (0, dy₁) (dx₂, 0) = dy₁.ofLp ⬝ᵥ (hessYX f x₀ y₀ *ᵥ dx₂.ofLp) := by
    rw [hsum_y1, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [hsum_x2, map_sum]
    simp only [map_smul, smul_eq_mul, hessYX_apply, mul_comm]
    rfl
  have hsplit : (dx₁, dy₁) = (dx₁, (0 : EuclideanSpace ℝ (Fin n))) + (0, dy₁) := by ext <;> simp
  have hsplit2 : (dx₂, dy₂) = (dx₂, (0 : EuclideanSpace ℝ (Fin n))) + (0, dy₂) := by ext <;> simp
  rw [hsplit, map_add, add_apply, hsplit2, map_add, map_add, hxx, hxy, hyx, hyy]
  ring

private lemma ofLp_eq_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) (i : ι) :
    v.ofLp i = ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  simp [EuclideanSpace.inner_single_right]

/-- Fréchet differentiability of the minimax gradient field `minimaxField` (pulled back along
`prodSumEquiv`) at `prodSumEquiv m n p₀` with derivative given by `minimaxJacobianMatrix f p₀`. -/
theorem hasFDerivAt_minimaxField
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦ minimaxField f ((prodSumEquiv m n).symm q))
      (minimaxJacobianMatrix f p₀).toEuclideanLin.toContinuousLinearMap
      (prodSumEquiv m n p₀) := by
  let E := EuclideanSpace ℝ (Fin m)
  let G := EuclideanSpace ℝ (Fin n)
  let inlL := ContinuousLinearMap.inl ℝ E G
  let inrL := ContinuousLinearMap.inr ℝ E G
  let preInl : StrongDual ℝ (E × G) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E (E × G) ℝ).flip inlL
  let preInr : StrongDual ℝ (E × G) →L[ℝ] StrongDual ℝ G :=
    (ContinuousLinearMap.compL ℝ G (E × G) ℝ).flip inrL
  let dualInvX : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toContinuousLinearMap
  let dualInvY : StrongDual ℝ G →L[ℝ] G :=
    (InnerProductSpace.toDual ℝ G).symm.toLinearEquiv.toContinuousLinearMap
  let outLin : (E × G) →ₗ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    { toFun := fun xy ↦ WithLp.toLp 2 (Sum.elim xy.1.ofLp (-xy.2.ofLp))
      map_add' := fun a b ↦ by
        ext (i | j)
        · rfl
        · exact neg_add (a.2.ofLp j) (b.2.ofLp j)
      map_smul' := fun c a ↦ by
        ext (i | j)
        · rfl
        · exact (mul_neg c (a.2.ofLp j)).symm }
  let outL : (E × G) →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    outLin.toContinuousLinearMap
  let pairDual : StrongDual ℝ (E × G) →L[ℝ] E × G :=
    (dualInvX.comp preInl).prod (dualInvY.comp preInr)
  have hdualX : ∀ (L : StrongDual ℝ E) (i : Fin m),
      (dualInvX L).ofLp i = L (EuclideanSpace.single i (1 : ℝ)) := by
    intro L i
    rw [ofLp_eq_inner_single]
    exact InnerProductSpace.toDual_symm_apply
  have hdualY : ∀ (L : StrongDual ℝ G) (j : Fin n),
      (dualInvY L).ofLp j = L (EuclideanSpace.single j (1 : ℝ)) := by
    intro L j
    rw [ofLp_eq_inner_single]
    exact InnerProductSpace.toDual_symm_apply
  have hpreInl : ∀ (L : StrongDual ℝ (E × G)) (u : E), preInl L u = L (u, 0) := fun _ _ ↦ rfl
  have hpreInr : ∀ (L : StrongDual ℝ (E × G)) (w : G), preInr L w = L (0, w) := fun _ _ ↦ rfl
  have hdiff : ∀ᶠ z in 𝓝 p₀, DifferentiableAt ℝ (Function.uncurry f) z :=
    (hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have heq : (fun p : E × G ↦ minimaxField f p) =ᶠ[𝓝 p₀]
      fun p ↦ outL (pairDual (fderiv ℝ (Function.uncurry f) p)) := by
    filter_upwards [hdiff] with p hp
    have hp' : DifferentiableAt ℝ (Function.uncurry f) (p.1, p.2) := hp
    ext (i | j)
    · have h1 : (outL (pairDual (fderiv ℝ (Function.uncurry f) p))).ofLp (Sum.inl i) =
          (dualInvX (preInl (fderiv ℝ (Function.uncurry f) p))).ofLp i := rfl
      have hmap : HasFDerivAt (fun z : E ↦ (z, p.2)) inlL p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have hfx := hp'.hasFDerivAt.comp p.1 hmap
      have hfx' : fderiv ℝ (fun u ↦ f u p.2) p.1 =
          (fderiv ℝ (Function.uncurry f) p).comp inlL := hfx.fderiv
      rw [minimaxField_apply, minimaxVec_inl, h1, hdualX, hpreInl, gradX_apply, hfx']
      rfl
    · have h1 : (outL (pairDual (fderiv ℝ (Function.uncurry f) p))).ofLp (Sum.inr j) =
          -(dualInvY (preInr (fderiv ℝ (Function.uncurry f) p))).ofLp j := rfl
      have hmap : HasFDerivAt (fun z : G ↦ (p.1, z)) inrL p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hfy := hp'.hasFDerivAt.comp p.2 hmap
      have hfy' : fderiv ℝ (fun w ↦ f p.1 w) p.2 =
          (fderiv ℝ (Function.uncurry f) p).comp inrL := hfy.fderiv
      rw [minimaxField_apply, minimaxVec_inr, h1, neg_inj, hdualY, hpreInr, gradY_apply, hfy']
      rfl
  have hd2 : HasFDerivAt (fderiv ℝ (Function.uncurry f))
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀) p₀ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hprod : HasFDerivAt (fun p : E × G ↦ minimaxField f p)
      ((outL.comp pairDual).comp (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀)) p₀ :=
    ((outL.comp pairDual).hasFDerivAt.comp p₀ hd2).congr_of_eventuallyEq heq
  have hcomp := hprod.comp (prodSumEquiv m n p₀)
    (by simpa using (prodSumEquiv m n).symm.hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  ext q k
  obtain ⟨⟨dx, dy⟩, rfl⟩ := (prodSumEquiv m n).surjective q
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply]
  change (outL (pairDual ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀) (dx, dy)))).ofLp k =
    (minimaxJacobianMatrix f p₀ *ᵥ ((prodSumEquiv m n) (dx, dy)).ofLp) k
  rcases k with i | j
  · have h1 : (outL (pairDual (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy)))).ofLp
        (Sum.inl i) =
        (dualInvX (preInl (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy)))).ofLp i := rfl
    rw [h1, hdualX, hpreInl]
    simp only [prodSumEquiv_apply, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, minimaxJacobianMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]
    have h1' := fderiv_fderiv_uncurry_eq f hf (EuclideanSpace.single i 1) dx 0 dy
    simp only [WithLp.ofLp_zero, zero_dotProduct, add_zero] at h1'
    have h2 : fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy) (EuclideanSpace.single i 1, 0) =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (EuclideanSpace.single i 1, 0) (dx, dy) :=
      hf.isSymmSndFDerivAt (by norm_num) (dx, dy) (EuclideanSpace.single i 1, 0)
    rw [h2, h1']
    have hxi : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (hessXX f p₀.1 p₀.2 *ᵥ dx.ofLp) =
        ∑ i' : Fin m, hessXX f p₀.1 p₀.2 i i' * dx.ofLp i' := by
      simp [dotProduct, mulVec]
    have hyi : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (hessXY f p₀.1 p₀.2 *ᵥ dy.ofLp) =
        ∑ j' : Fin n, hessXY f p₀.1 p₀.2 i j' * dy.ofLp j' := by
      simp [dotProduct, mulVec]
    rw [hxi, hyi]
  · have h1 : (outL (pairDual (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy)))).ofLp
        (Sum.inr j) =
        -(dualInvY (preInr (fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy)))).ofLp j := rfl
    rw [h1, hdualY, hpreInr]
    simp only [prodSumEquiv_apply, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, minimaxJacobianMatrix, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
    have h1' := fderiv_fderiv_uncurry_eq f hf 0 dx (EuclideanSpace.single j 1) dy
    simp only [WithLp.ofLp_zero, zero_dotProduct, zero_add] at h1'
    have h2 : fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (dx, dy) (0, EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) p₀ (0, EuclideanSpace.single j 1) (dx, dy) :=
      hf.isSymmSndFDerivAt (by norm_num) (dx, dy) (0, EuclideanSpace.single j 1)
    rw [h2, h1']
    have hxj : (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ (hessYX f p₀.1 p₀.2 *ᵥ dx.ofLp) =
        ∑ i' : Fin m, hessYX f p₀.1 p₀.2 j i' * dx.ofLp i' := by
      simp [dotProduct, mulVec]
    have hyj : (EuclideanSpace.single j (1 : ℝ)).ofLp ⬝ᵥ (hessYY f p₀.1 p₀.2 *ᵥ dy.ofLp) =
        ∑ j' : Fin n, hessYY f p₀.1 p₀.2 j j' * dy.ofLp j' := by
      simp [dotProduct, mulVec]
    rw [hxj, hyj]
    simp only [neg_add, Finset.sum_neg_distrib, neg_mul]

end VectorFieldAndJacobian

/-! ### 4. Gauss-Newton Preconditioner and Sherman-Morrison Inversion -/

section GaussNewtonPreconditioner

section BasicMatrix

variable {ι : Type*} [DecidableEq ι]

/-- Regularized Gauss-Newton curvature matrix `B(v) = λ I + v v^T`. -/
@[expose] def gaussNewtonMatrix (lam : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  lam • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec v v

theorem gaussNewtonMatrix_def (lam : ℝ) (v : ι → ℝ) :
    gaussNewtonMatrix lam v = lam • (1 : Matrix ι ι ℝ) + Matrix.vecMulVec v v := rfl

@[simp, grind =]
theorem gaussNewtonMatrix_apply (lam : ℝ) (v : ι → ℝ) (i j : ι) :
    gaussNewtonMatrix lam v i j = lam * (if i = j then 1 else 0) + v i * v j := by
  simp [gaussNewtonMatrix, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Symmetry of the Gauss-Newton matrix `λ I + v v^T`. -/
theorem isSymm_gaussNewtonMatrix (lam : ℝ) (v : ι → ℝ) :
    (gaussNewtonMatrix lam v).IsSymm := by
  ext i j
  simp [mul_comm, eq_comm]

/-- Positive definiteness of `gaussNewtonMatrix lam v = λ I + v v^T` whenever `0 < λ`. -/
theorem posDef_gaussNewtonMatrix {lam : ℝ} (hlam : 0 < lam) (v : ι → ℝ) :
    (gaussNewtonMatrix lam v).PosDef := by
  have h1 : (lam • (1 : Matrix ι ι ℝ)).PosDef :=
    (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hlam
  have h2 : (Matrix.vecMulVec v v).PosSemidef := by
    refine ⟨by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun x ↦ ?_⟩
    have hsq : 0 ≤ (x.sum fun i xi ↦ xi * v i) * (x.sum fun j xj ↦ xj * v j) :=
      mul_self_nonneg _
    simpa [Matrix.vecMulVec_apply, Finsupp.sum_mul, Finsupp.mul_sum, mul_assoc,
      mul_left_comm, mul_comm] using hsq
  exact h1.add_posSemidef h2

end BasicMatrix

section InvertibilityAndShermanMorrison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_smul_one {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (lam • (1 : Matrix ι ι ℝ)) := by
  refine ⟨⟨lam • 1, (1 / lam) • 1, ?_, ?_⟩, rfl⟩
  · ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hlam]
  · ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hlam]

private lemma inv_smul_one {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix ι ι ℝ))⁻¹ = (1 / lam) • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, hlam]

/-- Invertibility of `gaussNewtonMatrix lam v` whenever `λ ≠ 0` and `λ + v^T v ≠ 0`. -/
theorem isUnit_gaussNewtonMatrix {lam : ℝ} (hlam : lam ≠ 0) {v : ι → ℝ}
    (hden : lam + v ⬝ᵥ v ≠ 0) :
    IsUnit (gaussNewtonMatrix lam v) := by
  rw [gaussNewtonMatrix_def, Matrix.isUnit_add_vecMulVec_iff _ (isUnit_smul_one hlam)]
  rw [inv_smul_one hlam, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hscalar : 1 + (1 / lam) * (v ⬝ᵥ v) = (lam + v ⬝ᵥ v) / lam := by
    field_simp [hlam]
  rw [hscalar]
  exact Ne.isUnit (div_ne_zero hden hlam)

/-- Invertibility of `gaussNewtonMatrix lam v` whenever `0 < λ`. -/
theorem isUnit_gaussNewtonMatrix_of_pos {lam : ℝ} (hlam : 0 < lam) (v : ι → ℝ) :
    IsUnit (gaussNewtonMatrix lam v) :=
  (posDef_gaussNewtonMatrix hlam v).isUnit

/-- Explicit Sherman-Morrison inverse formula for `λ I + v v^T`:
`(1 / λ) (I - ((1 / λ) / (1 + (1 / λ) (v^T v))) v v^T)`. -/
@[expose] noncomputable def shermanMorrisonInv (lam : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  (1 / lam) • (1 - ((1 / lam) / (1 + (1 / lam) * (v ⬝ᵥ v))) • Matrix.vecMulVec v v)

theorem shermanMorrisonInv_def (lam : ℝ) (v : ι → ℝ) :
    shermanMorrisonInv lam v =
      (1 / lam) • (1 - ((1 / lam) / (1 + (1 / lam) * (v ⬝ᵥ v))) • Matrix.vecMulVec v v) :=
  rfl

/-- Inverse of `gaussNewtonMatrix lam v` equals `shermanMorrisonInv lam v` via
`Matrix.inv_add_vecMulVec` whenever `λ ≠ 0` and `λ + v^T v ≠ 0`. -/
theorem inv_gaussNewtonMatrix_eq_shermanMorrison {lam : ℝ} (hlam : lam ≠ 0) {v : ι → ℝ}
    (hden : lam + v ⬝ᵥ v ≠ 0) :
    (gaussNewtonMatrix lam v)⁻¹ = shermanMorrisonInv lam v := by
  have hden' : 1 + (1 / lam) * (v ⬝ᵥ v) ≠ 0 := by
    have hscalar : 1 + (1 / lam) * (v ⬝ᵥ v) = (lam + v ⬝ᵥ v) / lam := by
      field_simp [hlam]
    rw [hscalar]
    exact div_ne_zero hden hlam
  have hd_unit : IsUnit (1 + v ⬝ᵥ ((lam • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ v)) := by
    rw [inv_smul_one hlam, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact Ne.isUnit hden'
  rw [gaussNewtonMatrix_def, Matrix.inv_add_vecMulVec _ (isUnit_smul_one hlam) v v hd_unit,
    inv_smul_one hlam, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMul_smul,
    Matrix.vecMul_one, dotProduct_smul, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, shermanMorrisonInv_def,
    smul_sub, smul_smul, smul_smul]
  refine congrArg ((1 / lam) • (1 : Matrix ι ι ℝ) - ·)
    (congrArg (· • Matrix.vecMulVec v v) ?_)
  ring

/-- Inverse of `gaussNewtonMatrix lam v` equals `shermanMorrisonInv lam v` whenever `0 < λ`. -/
theorem inv_gaussNewtonMatrix_eq_shermanMorrison_of_pos {lam : ℝ} (hlam : 0 < lam) (v : ι → ℝ) :
    (gaussNewtonMatrix lam v)⁻¹ = shermanMorrisonInv lam v := by
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact inv_gaussNewtonMatrix_eq_shermanMorrison hlam.ne' (by linarith)

/-- Right inverse verification `gaussNewtonMatrix lam v * shermanMorrisonInv lam v = 1`. -/
theorem gaussNewtonMatrix_mul_shermanMorrisonInv {lam : ℝ} (hlam : lam ≠ 0) {v : ι → ℝ}
    (hden : lam + v ⬝ᵥ v ≠ 0) :
    gaussNewtonMatrix lam v * shermanMorrisonInv lam v = 1 := by
  rw [← inv_gaussNewtonMatrix_eq_shermanMorrison hlam hden]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gaussNewtonMatrix hlam hden))

/-- Left inverse verification `shermanMorrisonInv lam v * gaussNewtonMatrix lam v = 1`. -/
theorem shermanMorrisonInv_mul_gaussNewtonMatrix {lam : ℝ} (hlam : lam ≠ 0) {v : ι → ℝ}
    (hden : lam + v ⬝ᵥ v ≠ 0) :
    shermanMorrisonInv lam v * gaussNewtonMatrix lam v = 1 := by
  rw [← inv_gaussNewtonMatrix_eq_shermanMorrison hlam hden]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gaussNewtonMatrix hlam hden))

/-- Gauss-Newton preconditioning matrix `A(v) = B(v)^{-1} - I`. -/
@[expose] noncomputable def precondMatrix (lam : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  shermanMorrisonInv lam v - 1

theorem precondMatrix_def (lam : ℝ) (v : ι → ℝ) :
    precondMatrix lam v = shermanMorrisonInv lam v - 1 := rfl

/-- Action of `precondMatrix lam v` on `v`: `A(v) v = (1 / (λ + v^T v) - 1) v`. -/
theorem precondMatrix_mulVec_eq {lam : ℝ} (hlam : lam ≠ 0) {v : ι → ℝ}
    (hden : lam + v ⬝ᵥ v ≠ 0) :
    precondMatrix lam v *ᵥ v = (1 / (lam + v ⬝ᵥ v) - 1) • v := by
  have hden' : 1 + (1 / lam) * (v ⬝ᵥ v) ≠ 0 := by
    have hscalar : 1 + (1 / lam) * (v ⬝ᵥ v) = (lam + v ⬝ᵥ v) / lam := by
      field_simp [hlam]
    rw [hscalar]
    exact div_ne_zero hden hlam
  ext i
  simp only [precondMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, shermanMorrisonInv_def,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    op_smul_eq_smul]
  field_simp [hlam, hden, hden']
  ring

/-- At a stationary point `v = 0`, `precondMatrix lam 0` reduces to `(1 / λ - 1) I`. -/
theorem precondMatrix_zero {lam : ℝ} (hlam : lam ≠ 0) :
    precondMatrix lam (0 : ι → ℝ) = (1 / lam - 1) • (1 : Matrix ι ι ℝ) := by
  by_cases h0 : lam = 0
  · exact absurd h0 hlam
  · simp only [precondMatrix_def, shermanMorrisonInv_def, Matrix.vecMulVec_zero, smul_zero,
      sub_zero, sub_smul, one_smul]

end InvertibilityAndShermanMorrison

section TableOneUpdate

variable {m n : ℕ}

private lemma dotProduct_minimaxVec_self
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    minimaxVec f p ⬝ᵥ minimaxVec f p =
      ⟪gradX f p.1 p.2, gradX f p.1 p.2⟫_ℝ + ⟪gradY f p.1 p.2, gradY f p.1 p.2⟫_ℝ := by
  simp only [dotProduct, minimaxVec_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mul_neg, neg_mul, neg_neg, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- Coordinate form of the Gauss-Newton preconditioned min-player update block. -/
theorem tableOnePlayerUpdate_apply
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (i : Fin m) :
    (precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p) (Sum.inl i) =
      -(gradX f p.1 p.2).ofLp i + (1 / lam) * ((gradX f p.1 p.2).ofLp i -
        ((gradX f p.1 p.2).ofLp i * ((gradX f p.1 p.2).ofLp ⬝ᵥ (gradX f p.1 p.2).ofLp) +
          (gradX f p.1 p.2).ofLp i * ((gradY f p.1 p.2).ofLp ⬝ᵥ (gradY f p.1 p.2).ofLp)) /
        (lam + (gradX f p.1 p.2).ofLp ⬝ᵥ (gradX f p.1 p.2).ofLp +
          (gradY f p.1 p.2).ofLp ⬝ᵥ (gradY f p.1 p.2).ofLp)) := by
  set v := minimaxVec f p
  have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
  have hden : lam + v ⬝ᵥ v ≠ 0 := by linarith
  rw [precondMatrix_mulVec_eq hlam.ne' hden]
  have hvv : v ⬝ᵥ v =
      (gradX f p.1 p.2).ofLp ⬝ᵥ (gradX f p.1 p.2).ofLp +
        (gradY f p.1 p.2).ofLp ⬝ᵥ (gradY f p.1 p.2).ofLp := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using
      dotProduct_minimaxVec_self f p
  have hden' : lam + (gradX f p.1 p.2).ofLp ⬝ᵥ (gradX f p.1 p.2).ofLp +
      (gradY f p.1 p.2).ofLp ⬝ᵥ (gradY f p.1 p.2).ofLp ≠ 0 := by
    linarith [hvv ▸ hden]
  simp only [Pi.smul_apply, smul_eq_mul, v, minimaxVec_inl, hvv, ← add_assoc]
  have hden'' : lam + (gradX f p.1 p.2).ofLp ⬝ᵥ (gradX f p.1 p.2).ofLp +
      (gradY f p.1 p.2).ofLp ⬝ᵥ (gradY f p.1 p.2).ofLp ≠ 0 := hden'
  field_simp [hlam.ne', hden'']
  ring

/-- Vector form of the Gauss-Newton preconditioned min-player update block in
`EuclideanSpace ℝ (Fin m)`. -/
theorem tableOnePlayerUpdate_eq
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    WithLp.toLp 2 ((precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p) ∘ Sum.inl) =
      -gradX f p.1 p.2 + (1 / lam) • (gradX f p.1 p.2 -
        (1 / (lam + ⟪gradX f p.1 p.2, gradX f p.1 p.2⟫_ℝ +
          ⟪gradY f p.1 p.2, gradY f p.1 p.2⟫_ℝ)) •
        (⟪gradX f p.1 p.2, gradX f p.1 p.2⟫_ℝ • gradX f p.1 p.2 +
          ⟪gradY f p.1 p.2, gradY f p.1 p.2⟫_ℝ • gradX f p.1 p.2)) := by
  ext i
  rw [WithLp.ofLp_toLp, Function.comp_apply, tableOnePlayerUpdate_apply f p hlam i]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  ring

end TableOneUpdate

end GaussNewtonPreconditioner

/-! ### 5. Fixed-Point Operator, Algorithms 1 & 2, and Per-Step Complexity -/

section AlgorithmsAndComplexity

variable {m n : ℕ}

/-- Fixed-point operator `F(p) = p + h A(p) v(p)` associated with the Gauss-Newton preconditioned
min-max update. -/
@[expose] noncomputable def fixedPointMap
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  p + h • (prodSumEquiv m n).symm
    (WithLp.toLp 2 (precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p))

theorem fixedPointMap_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    fixedPointMap f h lam p =
      p + h • (prodSumEquiv m n).symm
        (WithLp.toLp 2 (precondMatrix lam (minimaxVec f p) *ᵥ minimaxVec f p)) :=
  rfl

/-- Every stationary point of `minimaxVec f` is a fixed point of `fixedPointMap f h lam`. -/
theorem fixedPointMap_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f p = 0) :
    fixedPointMap f h lam p = p := by
  simp [fixedPointMap_def, hv]

/-- Jacobian of `fixedPointMap f h lam` at a stationary point `p₀` under `C^2` regularity and
`0 < λ`: `F'(p₀) = I + h (1 / λ - 1) v'(p₀)`. -/
theorem hasFDerivAt_fixedPointMap_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) p₀)
    (hv : minimaxVec f p₀ = 0) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ fixedPointMap f h lam q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) +
        (h * (1 / lam - 1)) •
          ((prodSumEquiv m n).symm.toContinuousLinearMap.comp
            ((minimaxJacobianMatrix f p₀).toEuclideanLin.toContinuousLinearMap.comp
              (prodSumEquiv m n).toContinuousLinearMap)))
      p₀ := by
  let Q := EuclideanSpace ℝ (Fin m ⊕ Fin n)
  let V : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → Q :=
    fun p ↦ minimaxField f p
  have hV : HasFDerivAt V
      ((minimaxJacobianMatrix f p₀).toEuclideanLin.toContinuousLinearMap.comp
        (prodSumEquiv m n).toContinuousLinearMap) p₀ := by
    have h1 := (hasFDerivAt_minimaxField f hf).comp p₀ (prodSumEquiv m n).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using h1
  have hVp₀ : V p₀ = 0 := (minimaxField_eq_zero_iff f p₀).2 ((minimaxVec_eq_zero_iff f p₀).1 hv)
  let c : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ 1 / (lam + ‖V p‖ ^ 2) - 1
  have hc_diff : DifferentiableAt ℝ c p₀ := by
    have hnorm : DifferentiableAt ℝ (fun p ↦ ‖V p‖ ^ 2) p₀ :=
      ((contDiff_norm_sq ℝ (n := 2)).contDiffAt.differentiableAt (by norm_num)).comp p₀
        hV.differentiableAt
    have hadd : DifferentiableAt ℝ (fun p ↦ lam + ‖V p‖ ^ 2) p₀ :=
      (differentiableAt_const lam).add hnorm
    have hne : lam + ‖V p₀‖ ^ 2 ≠ 0 := by positivity
    have hc_eq : c = fun p ↦ (lam + ‖V p‖ ^ 2)⁻¹ - 1 := by
      ext p
      simp [c, one_div]
    rw [hc_eq]
    exact (hadd.inv hne).sub_const 1
  have hsmul : HasFDerivAt (fun p ↦ c p • V p)
      (c p₀ • ((minimaxJacobianMatrix f p₀).toEuclideanLin.toContinuousLinearMap.comp
        (prodSumEquiv m n).toContinuousLinearMap)) p₀ := by
    have hs := hc_diff.hasFDerivAt.smul hV
    rw [hVp₀, ContinuousLinearMap.smulRight_zero, add_zero] at hs
    exact hs
  have hcp₀ : c p₀ = 1 / lam - 1 := by simp [c, hVp₀]
  rw [hcp₀] at hsmul
  have heq : (fun p ↦ fixedPointMap f h lam p) =
      fun p ↦ p + h • (prodSumEquiv m n).symm (c p • V p) := by
    refine funext fun p ↦ ?_
    have hvv_nn : 0 ≤ minimaxVec f p ⬝ᵥ minimaxVec f p :=
      Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hden : lam + minimaxVec f p ⬝ᵥ minimaxVec f p ≠ 0 := by linarith
    have hnorm : ‖V p‖ ^ 2 = minimaxVec f p ⬝ᵥ minimaxVec f p := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [V, dotProduct, sq]
    simp only [fixedPointMap_def, precondMatrix_mulVec_eq hlam.ne' hden]
    rw [← hnorm]
    rfl
  rw [heq]
  have hfull := (hasFDerivAt_id p₀).add
    (((prodSumEquiv m n).symm.hasFDerivAt.comp p₀ hsmul).const_smul h)
  refine hfull.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_smul, smul_smul]

/-- Single step of the Gauss-Newton preconditioned first-order solver:
computes `u = (1 / √λ) v`, `z = (1 / λ) (v - ((u^T v) / (1 + u^T u)) u)`, `Δ = -(v - z)`,
and returns `p + h Δ`. -/
@[expose] noncomputable def algOneStep
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  let v : Fin m ⊕ Fin n → ℝ := minimaxVec f p
  let u : Fin m ⊕ Fin n → ℝ := (1 / Real.sqrt lam) • v
  let z : Fin m ⊕ Fin n → ℝ := (1 / lam) • (v - ((u ⬝ᵥ v) / (1 + u ⬝ᵥ u)) • u)
  let delta : Fin m ⊕ Fin n → ℝ := -(v - z)
  p + h • (prodSumEquiv m n).symm (WithLp.toLp 2 delta)

theorem algOneStep_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    algOneStep f h lam p =
      let v : Fin m ⊕ Fin n → ℝ := minimaxVec f p
      let u : Fin m ⊕ Fin n → ℝ := (1 / Real.sqrt lam) • v
      let z : Fin m ⊕ Fin n → ℝ := (1 / lam) • (v - ((u ⬝ᵥ v) / (1 + u ⬝ᵥ u)) • u)
      let delta : Fin m ⊕ Fin n → ℝ := -(v - z)
      p + h • (prodSumEquiv m n).symm (WithLp.toLp 2 delta) :=
  rfl

/-- `k`-step trajectory of `algOneStep` starting from `p₀`. -/
@[expose] noncomputable def algOneIter
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (algOneStep f h lam)^[k] p₀

theorem algOneIter_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algOneIter f h lam p₀ k = (algOneStep f h lam)^[k] p₀ := rfl

@[simp, grind =]
theorem algOneIter_zero
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    algOneIter f h lam p₀ 0 = p₀ := rfl

@[simp, grind =]
theorem algOneIter_succ
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h lam : ℝ) (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algOneIter f h lam p₀ (k + 1) = algOneStep f h lam (algOneIter f h lam p₀ k) :=
  Function.iterate_succ_apply' (algOneStep f h lam) k p₀

/-- Equivalence between `algOneStep` and `fixedPointMap` whenever `0 < λ`. -/
theorem algOneStep_eq_fixedPointMap
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    algOneStep f h lam p = fixedPointMap f h lam p := by
  dsimp only [algOneStep, fixedPointMap]
  congr 2
  congr 1
  set v := minimaxVec f p
  have hsq : (1 / Real.sqrt lam) * (1 / Real.sqrt lam) = 1 / lam := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hlam.le]
  have huv : ((1 / Real.sqrt lam) • v) ⬝ᵥ v = (1 / Real.sqrt lam) * (v ⬝ᵥ v) := by
    simp
  have huu : ((1 / Real.sqrt lam) • v) ⬝ᵥ ((1 / Real.sqrt lam) • v) = (1 / lam) * (v ⬝ᵥ v) := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq]
  rw [huv, huu, smul_smul]
  have hcoef : (((1 / Real.sqrt lam) * (v ⬝ᵥ v)) / (1 + (1 / lam) * (v ⬝ᵥ v))) *
      (1 / Real.sqrt lam) =
      ((1 / lam) / (1 + (1 / lam) * (v ⬝ᵥ v))) * (v ⬝ᵥ v) := by
    calc (((1 / Real.sqrt lam) * (v ⬝ᵥ v)) / (1 + (1 / lam) * (v ⬝ᵥ v))) * (1 / Real.sqrt lam)
        = (((1 / Real.sqrt lam) * (1 / Real.sqrt lam)) / (1 + (1 / lam) * (v ⬝ᵥ v))) *
            (v ⬝ᵥ v) := by ring
      _ = ((1 / lam) / (1 + (1 / lam) * (v ⬝ᵥ v))) * (v ⬝ᵥ v) := by rw [hsq]
  rw [hcoef]
  rw [precondMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, shermanMorrisonInv_def,
    Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, neg_sub]

/-- Equivalence between `k`-step iterates of `algOneStep` and `fixedPointMap` whenever
`0 < λ`. -/
theorem algOneIter_eq_fixedPointMap_iterate
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algOneIter f h lam p₀ k = (fixedPointMap f h lam)^[k] p₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [algOneIter_succ, ih, algOneStep_eq_fixedPointMap f h hlam, Function.iterate_succ_apply']

/-- Stationarity invariance for `algOneIter` whenever `0 < λ`. -/
theorem algOneIter_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f p₀ = 0) (k : ℕ) :
    algOneIter f h lam p₀ k = p₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [algOneIter_succ, ih, algOneStep_eq_fixedPointMap f h hlam,
      fixedPointMap_of_stationary f h lam p₀ hv]

/-- State `(p, θ)` for the adaptive second-moment Gauss-Newton solver. -/
@[ext]
structure AdaptiveState (m n : ℕ) where
  /-- Current parameter vector pair `(x, y)` for the min and max players. -/
  p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)
  /-- Exponentially decaying second-moment accumulator `θ`. -/
  theta : Fin m ⊕ Fin n → ℝ

/-- Initial adaptive state `(p₀, v₀^2)` for the adaptive second-moment Gauss-Newton solver. -/
@[expose] noncomputable def algTwoInit
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : AdaptiveState m n where
  p := p₀
  theta := fun k ↦ (minimaxVec f p₀ k) ^ 2

theorem algTwoInit_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    algTwoInit f p₀ = ⟨p₀, fun k ↦ (minimaxVec f p₀ k) ^ 2⟩ := rfl

/-- Single step of the adaptive second-moment Gauss-Newton solver. -/
@[expose] noncomputable def algTwoStep
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s : AdaptiveState m n) : AdaptiveState m n :=
  let v : Fin m ⊕ Fin n → ℝ := minimaxVec f s.p
  let theta' : Fin m ⊕ Fin n → ℝ := fun k ↦ beta2 * s.theta k + (1 - beta2) * (v k) ^ 2
  let g : Fin m ⊕ Fin n → ℝ := fun k ↦ v k / (Real.sqrt (theta' k) + eps)
  let u : Fin m ⊕ Fin n → ℝ := Real.sqrt (h / lam) • g
  let z : Fin m ⊕ Fin n → ℝ := (1 / lam) • (v - ((u ⬝ᵥ v) / (1 + u ⬝ᵥ u)) • u)
  let delta : Fin m ⊕ Fin n → ℝ := -(g - z)
  { p := s.p + h • (prodSumEquiv m n).symm (WithLp.toLp 2 delta)
    theta := theta' }

theorem algTwoStep_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s : AdaptiveState m n) :
    algTwoStep f h beta2 lam eps s =
      let v : Fin m ⊕ Fin n → ℝ := minimaxVec f s.p
      let theta' : Fin m ⊕ Fin n → ℝ := fun k ↦ beta2 * s.theta k + (1 - beta2) * (v k) ^ 2
      let g : Fin m ⊕ Fin n → ℝ := fun k ↦ v k / (Real.sqrt (theta' k) + eps)
      let u : Fin m ⊕ Fin n → ℝ := Real.sqrt (h / lam) • g
      let z : Fin m ⊕ Fin n → ℝ := (1 / lam) • (v - ((u ⬝ᵥ v) / (1 + u ⬝ᵥ u)) • u)
      let delta : Fin m ⊕ Fin n → ℝ := -(g - z)
      { p := s.p + h • (prodSumEquiv m n).symm (WithLp.toLp 2 delta)
        theta := theta' } :=
  rfl

/-- `k`-step trajectory of `algTwoStep` starting from `s₀`. -/
@[expose] noncomputable def algTwoIter
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s₀ : AdaptiveState m n) (k : ℕ) : AdaptiveState m n :=
  (algTwoStep f h beta2 lam eps)^[k] s₀

theorem algTwoIter_def
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s₀ : AdaptiveState m n) (k : ℕ) :
    algTwoIter f h beta2 lam eps s₀ k = (algTwoStep f h beta2 lam eps)^[k] s₀ := rfl

@[simp, grind =]
theorem algTwoIter_zero
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s₀ : AdaptiveState m n) :
    algTwoIter f h beta2 lam eps s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem algTwoIter_succ
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s₀ : AdaptiveState m n) (k : ℕ) :
    algTwoIter f h beta2 lam eps s₀ (k + 1) =
      algTwoStep f h beta2 lam eps (algTwoIter f h beta2 lam eps s₀ k) :=
  Function.iterate_succ_apply' (algTwoStep f h beta2 lam eps) k s₀

/-- At a stationary point `minimaxVec f s.p = 0`, one step of `algTwoStep` leaves `s.p` fixed
and scales `s.theta` by `β₂`. -/
theorem algTwoStep_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s : AdaptiveState m n)
    (hv : minimaxVec f s.p = 0) :
    (algTwoStep f h beta2 lam eps s).p = s.p ∧
      (algTwoStep f h beta2 lam eps s).theta = beta2 • s.theta := by
  constructor
  · dsimp only [algTwoStep]
    have hdelta : (-( (fun k ↦ minimaxVec f s.p k /
        (Real.sqrt (beta2 * s.theta k + (1 - beta2) * (minimaxVec f s.p k) ^ 2) + eps)) -
        (1 / lam) • (minimaxVec f s.p -
          (((Real.sqrt (h / lam) • fun k ↦ minimaxVec f s.p k /
            (Real.sqrt (beta2 * s.theta k + (1 - beta2) * (minimaxVec f s.p k) ^ 2) + eps)) ⬝ᵥ
            minimaxVec f s.p) /
            (1 + (Real.sqrt (h / lam) • fun k ↦ minimaxVec f s.p k /
              (Real.sqrt (beta2 * s.theta k + (1 - beta2) * (minimaxVec f s.p k) ^ 2) + eps)) ⬝ᵥ
              (Real.sqrt (h / lam) • fun k ↦ minimaxVec f s.p k /
                (Real.sqrt (beta2 * s.theta k + (1 - beta2) * (minimaxVec f s.p k) ^ 2) + eps)))) •
            (Real.sqrt (h / lam) • fun k ↦ minimaxVec f s.p k /
              (Real.sqrt (beta2 * s.theta k + (1 - beta2) * (minimaxVec f s.p k) ^ 2) + eps))))) =
        0 := by
      ext k
      simp [hv]
    rw [hdelta]
    have hz : WithLp.toLp 2 (0 : Fin m ⊕ Fin n → ℝ) = 0 := rfl
    rw [hz, map_zero, smul_zero, add_zero]
  · ext k
    simp [algTwoStep_def, hv]

/-- At a stationary point with zero second-moment accumulator, `⟨p, 0⟩` is a fixed point of
`algTwoStep`. -/
theorem algTwoStep_eq_self_of_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hv : minimaxVec f p = 0) :
    algTwoStep f h beta2 lam eps ⟨p, 0⟩ = ⟨p, 0⟩ := by
  have hst := algTwoStep_stationary f h beta2 lam eps ⟨p, 0⟩ hv
  refine AdaptiveState.ext hst.1 (funext fun k ↦ ?_)
  simp [hst.2]

/-- Along `algTwoIter`, the parameter component `p` remains constant whenever `s₀.p` is
stationary for `minimaxVec f`. -/
theorem algTwoIter_stationary
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h beta2 lam eps : ℝ) (s₀ : AdaptiveState m n)
    (hv : minimaxVec f s₀.p = 0) (k : ℕ) :
    (algTwoIter f h beta2 lam eps s₀ k).p = s₀.p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [algTwoIter_succ]
    exact (algTwoStep_stationary f h beta2 lam eps _ (ih.symm ▸ hv)).1.trans ih

/-- Nonnegativity preservation of the second-moment accumulator `θ` in `algTwoStep` for
`β₂ ∈ [0, 1]`. -/
theorem algTwoStep_theta_nonneg
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ) {beta2 : ℝ} (lam eps : ℝ) (hb0 : 0 ≤ beta2) (hb1 : beta2 ≤ 1)
    (s : AdaptiveState m n) (hs : ∀ k, 0 ≤ s.theta k) (k : Fin m ⊕ Fin n) :
    0 ≤ (algTwoStep f h beta2 lam eps s).theta k := by
  simp only [algTwoStep_def]
  exact add_nonneg (mul_nonneg hb0 (hs k)) (mul_nonneg (sub_nonneg.2 hb1) (sq_nonneg _))

/-- Per-step arithmetic operation count of `algOneStep`: `m + n` for scaling, `2 * (m + n)` for
the rank-one projection `u (u^T v)`, `m + n` for `u^T u`, and `m + n` for vector subtraction,
totaling `5 * (m + n)` operations. -/
def algOneFlopCount (m n : ℕ) : ℕ := 5 * (m + n)

theorem algOneFlopCount_eq (m n : ℕ) :
    (m + n) + 2 * (m + n) + (m + n) + (m + n) = algOneFlopCount m n := by
  simp only [algOneFlopCount]
  ring

/-- Concrete non-degenerate saddle-point benchmark on `ℝ¹ × ℝ¹`: `f(x, y) = x₀^2 - y₀^2` at
`(0, 0)` is a strict local Nash equilibrium, stationary for `minimaxVec`, fixed by `algOneStep`
and `algTwoStep`, with positive definite Gauss-Newton curvature matrix. -/
theorem bilinear_saddle_solver_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (p₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsStrictLocalNashEq f p₀ ∧ IsLocalNashEq f p₀ ∧
      minimaxVec f p₀ = 0 ∧
      (∀ h lam, 0 < lam → algOneStep f h lam p₀ = p₀) ∧
      (∀ h beta2 lam eps, algTwoStep f h beta2 lam eps (algTwoInit f p₀) = algTwoInit f p₀) ∧
      (∀ lam : ℝ, 0 < lam → (gaussNewtonMatrix lam (minimaxVec f p₀)).PosDef) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x y ↦ (x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2
  let p₀ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (0, 0)
  have hnash : IsStrictLocalNashEq f p₀ := by
    refine ⟨1, zero_lt_one, fun p _ ↦ ⟨?_, ?_⟩⟩
    · intro h2
      have hy0 : p.2.ofLp 0 ≠ 0 := fun h0 ↦ h2 (by ext i; fin_cases i; exact h0)
      simp [f, p₀, sq_pos_of_ne_zero hy0]
    · intro h1
      have hx0 : p.1.ofLp 0 ≠ 0 := fun h0 ↦ h1 (by ext i; fin_cases i; exact h0)
      simp [f, p₀, sq_pos_of_ne_zero hx0]
  have hdx : DifferentiableAt ℝ (fun u ↦ f u p₀.2) p₀.1 := by
    have hp0 : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) p₀.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
    exact (hp0.pow 2).sub_const _
  have hdy : DifferentiableAt ℝ (fun w ↦ f p₀.1 w) p₀.2 := by
    have hp0 : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) p₀.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt
    exact (differentiableAt_const _).sub (hp0.pow 2)
  have hv0 : minimaxVec f p₀ = 0 :=
    minimaxVec_eq_zero_of_isLocalNashEq hnash.isLocalNashEq hdx hdy
  refine ⟨f, p₀, hnash, hnash.isLocalNashEq, hv0, fun h lam hlam ↦ ?_,
    fun h beta2 lam eps ↦ ?_, fun lam hlam ↦ posDef_gaussNewtonMatrix hlam _⟩
  · rw [algOneStep_eq_fixedPointMap f h hlam, fixedPointMap_of_stationary f h lam p₀ hv0]
  · have hinit : algTwoInit f p₀ = ⟨p₀, 0⟩ :=
      AdaptiveState.ext rfl (funext fun k ↦ by simp [algTwoInit_def, hv0])
    rw [hinit]
    exact algTwoStep_eq_self_of_stationary f h beta2 lam eps p₀ hv0

end AlgorithmsAndComplexity

end Papers.arxiv_2404_07172
