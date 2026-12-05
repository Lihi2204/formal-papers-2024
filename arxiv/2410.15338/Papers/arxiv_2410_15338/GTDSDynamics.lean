module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v1), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_15338.DiracComplex

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nonlinear GTDS Dynamics, Gauge Equivariance, and Topological Kernel Conditions

This module formalizes the gamma-coupled topological Dirac operator, the nonlinear Global
Topological Dirac Synchronization (GTDS) dynamical system, isolated simplex reduction,
orientation-gauge equivariance, and the topological kernel conditions for GTDS existence from
Sections 6.1 and 6.2 of Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac
Synchronization* (`arXiv:2410.15338v1`), under standard Lean axioms.

## Main declarations

- Gamma-coupled Dirac operator and nonlinear GTDS ODE: `gtdsTensorVec`, `gtdsSpinorPack`,
  `gammaMatrixOne`, `gammaMatrixTwo`, `coupledDiracOp`, `gtdsLiftMap`, `gtdsRHS`,
  `IsGTDSTrajectory`, `isGTDSTrajectory_componentwise_iff`, `isGTDSTrajectory_K1_iff`,
  `isGTDSTrajectory_K2_signals_iff`, `isGTDSTrajectory_zero_gamma_iff`, `gtdsGaugeMatrix`,
  `coupledDiracOp_gauge_conj`, `gtdsRHS_gauge_equivariant`, `isGTDSTrajectory_gauge_iff`.
- Topological conditions for GTDS existence: `IsGTDSSignVec`,
  `gtdsDiracOp_spinorVec_eq_zero_iff_laplacian`,
  `gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions`, `isGTDSTrajectory_tensorVec_iff`,
  `coupledDiracOp_mulVec_tensorVec_eq_zero_of_diracOp_eq_zero`,
  `isGTDSTrajectory_tensorVec_of_diracOp_eq_zero`,
  `coupledDiracOp_mulVec_tensorVec_eq_zero_iff_diracOp_eq_zero`.

## Source correspondence

- Section 6.1 (`arXiv:2410.15338v1`): gamma matrices (`gammaMatrixOne`, `gammaMatrixTwo`),
  gamma-coupled Dirac operator (`coupledDiracOp`), nonlinear GTDS dynamical system
  (`gtdsRHS`, `IsGTDSTrajectory`, `isGTDSTrajectory_componentwise_iff`,
  `isGTDSTrajectory_K1_iff`, `isGTDSTrajectory_K2_signals_iff`), isolated simplex reduction
  (`isGTDSTrajectory_zero_gamma_iff`), and orientation-gauge equivariance (`gtdsGaugeMatrix`,
  `isGTDSTrajectory_gauge_iff`).
- Section 6.2 (`arXiv:2410.15338v1`): GTDS ansatz `\hat{U} ⊗ s(t)` (`IsGTDSSignVec`,
  `isGTDSTrajectory_tensorVec_iff`) and topological kernel equivalence
  (`gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions`,
  `coupledDiracOp_mulVec_tensorVec_eq_zero_of_diracOp_eq_zero`,
  `coupledDiracOp_mulVec_tensorVec_eq_zero_iff_diracOp_eq_zero`).
-/

public section

noncomputable section

open Matrix

open scoped Kronecker

namespace Papers.arxiv_2410_15338

private theorem hasDerivAt_mulVec {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) {Y : ℝ → n → ℝ} {Z : n → ℝ} {t : ℝ} (hY : HasDerivAt Y Z t) :
    HasDerivAt (fun s ↦ M *ᵥ Y s) (M *ᵥ Z) t := by
  rw [hasDerivAt_pi]
  intro i
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply] using
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.const_mul (M i j) ((hasDerivAt_pi.mp hY) j)

/-! ### 1. Gamma-coupled Dirac operator and nonlinear GTDS ODE -/

section CoupledDiracAndODE

variable {V₀ V₁ V₂ D : Type*}

/-- Kronecker tensor product `u ⊗ s` of `u : ι → ℝ` and `s : D → ℝ` on `ι × D`. -/
def gtdsTensorVec {ι D : Type*} (u : ι → ℝ) (s : D → ℝ) : ι × D → ℝ :=
  fun p ↦ u p.1 * s p.2
/-- Definitional equation for `gtdsTensorVec`. -/
theorem gtdsTensorVec_def {ι D : Type*} (u : ι → ℝ) (s : D → ℝ) :
    gtdsTensorVec u s = fun p ↦ u p.1 * s p.2 := by rfl
/-- Coordinate evaluation of `gtdsTensorVec`. -/
@[simp, grind =] theorem gtdsTensorVec_apply {ι D : Type*}
    (u : ι → ℝ) (s : D → ℝ) (p : ι × D) :
    gtdsTensorVec u s p = u p.1 * s p.2 := by rfl
@[simp] theorem gtdsTensorVec_zero_left {ι D : Type*} (s : D → ℝ) :
    gtdsTensorVec (0 : ι → ℝ) s = 0 := by ext p; simp
@[simp] theorem gtdsTensorVec_zero_right {ι D : Type*} (u : ι → ℝ) :
    gtdsTensorVec u (0 : D → ℝ) = 0 := by ext p; simp
theorem gtdsTensorVec_add_left {ι D : Type*} (u₁ u₂ : ι → ℝ) (s : D → ℝ) :
    gtdsTensorVec (u₁ + u₂) s = gtdsTensorVec u₁ s + gtdsTensorVec u₂ s := by
  ext p; simp [add_mul]
theorem gtdsTensorVec_add_right {ι D : Type*} (u : ι → ℝ) (s₁ s₂ : D → ℝ) :
    gtdsTensorVec u (s₁ + s₂) = gtdsTensorVec u s₁ + gtdsTensorVec u s₂ := by
  ext p; simp [mul_add]
theorem gtdsTensorVec_smul_left {ι D : Type*} (c : ℝ) (u : ι → ℝ) (s : D → ℝ) :
    gtdsTensorVec (c • u) s = c • gtdsTensorVec u s := by ext p; simp [mul_assoc]
theorem gtdsTensorVec_smul_right {ι D : Type*} (c : ℝ) (u : ι → ℝ) (s : D → ℝ) :
    gtdsTensorVec u (c • s) = c • gtdsTensorVec u s := by
  ext p; simp [mul_left_comm]
/-- Action of a Kronecker product `A ⊗ₖ B` on `gtdsTensorVec u s`. -/
theorem gtdsTensorVec_kronecker_mulVec {ι₁ ι₂ D₁ D₂ : Type*} [Fintype ι₂] [Fintype D₂]
    (A : Matrix ι₁ ι₂ ℝ) (B : Matrix D₁ D₂ ℝ) (u : ι₂ → ℝ) (s : D₂ → ℝ) :
    (A ⊗ₖ B) *ᵥ gtdsTensorVec u s = gtdsTensorVec (A *ᵥ u) (B *ᵥ s) := by
  simpa [gtdsTensorVec_def] using Matrix.kronecker_mulVec_mul A B u s
/-- If `gtdsTensorVec u v = 0` and `v ≠ 0`, then `u = 0`. -/
theorem gtdsTensorVec_eq_zero_left_of_ne_zero {ι D : Type*} {u : ι → ℝ} {v : D → ℝ}
    (hv : v ≠ 0) (h : gtdsTensorVec u v = 0) : u = 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  ext i
  exact (mul_eq_zero.mp (by simpa using congrFun h (i, a))).resolve_right ha

/-- Packs `0`-, `1`-, and `2`-cell vector signals into a spinor-state vector on
`SpinorIdx V₀ V₁ V₂ × D`. -/
def gtdsSpinorPack (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ) (x₂ : V₂ × D → ℝ) :
    SpinorIdx V₀ V₁ V₂ × D → ℝ :=
  fun p ↦ match p.1 with
    | Sum.inl i => x₀ (i, p.2)
    | Sum.inr (Sum.inl e) => x₁ (e, p.2)
    | Sum.inr (Sum.inr r) => x₂ (r, p.2)
/-- Definitional equation for `gtdsSpinorPack`. -/
theorem gtdsSpinorPack_def (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ) (x₂ : V₂ × D → ℝ) :
    gtdsSpinorPack x₀ x₁ x₂ = fun p ↦ match p.1 with
      | Sum.inl i => x₀ (i, p.2)
      | Sum.inr (Sum.inl e) => x₁ (e, p.2)
      | Sum.inr (Sum.inr r) => x₂ (r, p.2) := by rfl
@[simp, grind =] theorem gtdsSpinorPack_inl (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ)
    (x₂ : V₂ × D → ℝ) (i : V₀) (a : D) :
    gtdsSpinorPack x₀ x₁ x₂ (Sum.inl i, a) = x₀ (i, a) := by rfl
@[simp, grind =] theorem gtdsSpinorPack_inr_inl (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ)
    (x₂ : V₂ × D → ℝ) (e : V₁) (a : D) :
    gtdsSpinorPack x₀ x₁ x₂ (Sum.inr (Sum.inl e), a) = x₁ (e, a) := by rfl
@[simp, grind =] theorem gtdsSpinorPack_inr_inr (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ)
    (x₂ : V₂ × D → ℝ) (r : V₂) (a : D) :
    gtdsSpinorPack x₀ x₁ x₂ (Sum.inr (Sum.inr r), a) = x₂ (r, a) := by rfl
@[simp] theorem gtdsSpinorPack_zero :
    gtdsSpinorPack (0 : V₀ × D → ℝ) (0 : V₁ × D → ℝ) (0 : V₂ × D → ℝ) = 0 := by
  ext ⟨i | e | r, a⟩ <;> simp
theorem gtdsSpinorPack_add (x₀ y₀ : V₀ × D → ℝ) (x₁ y₁ : V₁ × D → ℝ) (x₂ y₂ : V₂ × D → ℝ) :
    gtdsSpinorPack x₀ x₁ x₂ + gtdsSpinorPack y₀ y₁ y₂ =
      gtdsSpinorPack (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) := by ext ⟨i | e | r, a⟩ <;> simp
/-- Tensor product of `spinorVec u₀ u₁ u₂` with `v` packs the three block tensor vectors. -/
theorem gtdsSpinorPack_tensorVec (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) (v : D → ℝ) :
    gtdsTensorVec (spinorVec u₀ u₁ u₂) v =
      gtdsSpinorPack (gtdsTensorVec u₀ v) (gtdsTensorVec u₁ v)
        (gtdsTensorVec u₂ v) := by
  ext ⟨i | e | r, a⟩ <;> simp

/-- First gamma matrix `γ_{[1]} = diag(I_{N₀} ⊗ γ₀^{(1)}, I_{N₁} ⊗ γ₁^{(1)}, 0)`. -/
def gammaMatrixOne [DecidableEq V₀] [DecidableEq V₁] (γ₀₁ γ₁₁ : Matrix D D ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  spinorFromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 0 0 0 0 0 0 ⊗ₖ γ₀₁ +
    spinorFromBlocks 0 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ γ₁₁
/-- Definitional equation for `gammaMatrixOne`. -/
theorem gammaMatrixOne_def [DecidableEq V₀] [DecidableEq V₁] (γ₀₁ γ₁₁ : Matrix D D ℝ) :
    gammaMatrixOne (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) γ₀₁ γ₁₁ =
      spinorFromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 0 0 0 0 0 0 ⊗ₖ γ₀₁ +
        spinorFromBlocks 0 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ γ₁₁ := by rfl
@[simp, grind =] theorem gammaMatrixOne_apply₀₀ [DecidableEq V₀] [DecidableEq V₁]
    (γ₀₁ γ₁₁ : Matrix D D ℝ) (i j : V₀) (a b : D) :
    gammaMatrixOne (V₁ := V₁) (V₂ := V₂) γ₀₁ γ₁₁ (Sum.inl i, a) (Sum.inl j, b) =
      ((1 : Matrix V₀ V₀ ℝ) ⊗ₖ γ₀₁) (i, a) (j, b) := by simp [gammaMatrixOne_def]
@[simp, grind =] theorem gammaMatrixOne_apply₁₁ [DecidableEq V₀] [DecidableEq V₁]
    (γ₀₁ γ₁₁ : Matrix D D ℝ) (i j : V₁) (a b : D) :
    gammaMatrixOne (V₀ := V₀) (V₂ := V₂) γ₀₁ γ₁₁
        (Sum.inr (Sum.inl i), a) (Sum.inr (Sum.inl j), b) =
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ γ₁₁) (i, a) (j, b) := by simp [gammaMatrixOne_def]
@[simp, grind =] theorem gammaMatrixOne_apply₂₂ [DecidableEq V₀] [DecidableEq V₁]
    (γ₀₁ γ₁₁ : Matrix D D ℝ) (i j : V₂) (a b : D) :
    gammaMatrixOne (V₀ := V₀) (V₁ := V₁) γ₀₁ γ₁₁
        (Sum.inr (Sum.inr i), a) (Sum.inr (Sum.inr j), b) = 0 := by simp [gammaMatrixOne_def]
@[simp] theorem gammaMatrixOne_zero [DecidableEq V₀] [DecidableEq V₁] :
    gammaMatrixOne (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) (0 : Matrix D D ℝ) 0 = 0 := by
  simp [gammaMatrixOne_def]

/-- Second gamma matrix `γ_{[2]} = diag(0, I_{N₁} ⊗ γ₁^{(2)}, I_{N₂} ⊗ γ₂^{(2)})`. -/
def gammaMatrixTwo [DecidableEq V₁] [DecidableEq V₂] (γ₁₂ γ₂₂ : Matrix D D ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  spinorFromBlocks 0 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ γ₁₂ +
    spinorFromBlocks 0 0 0 0 0 0 0 0 (1 : Matrix V₂ V₂ ℝ) ⊗ₖ γ₂₂
/-- Definitional equation for `gammaMatrixTwo`. -/
theorem gammaMatrixTwo_def [DecidableEq V₁] [DecidableEq V₂] (γ₁₂ γ₂₂ : Matrix D D ℝ) :
    gammaMatrixTwo (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) γ₁₂ γ₂₂ =
      spinorFromBlocks 0 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0 0 ⊗ₖ γ₁₂ +
        spinorFromBlocks 0 0 0 0 0 0 0 0 (1 : Matrix V₂ V₂ ℝ) ⊗ₖ γ₂₂ := by rfl
@[simp, grind =] theorem gammaMatrixTwo_apply₀₀ [DecidableEq V₁] [DecidableEq V₂]
    (γ₁₂ γ₂₂ : Matrix D D ℝ) (i j : V₀) (a b : D) :
    gammaMatrixTwo (V₁ := V₁) (V₂ := V₂) γ₁₂ γ₂₂ (Sum.inl i, a) (Sum.inl j, b) = 0 := by
  simp [gammaMatrixTwo_def]
@[simp, grind =] theorem gammaMatrixTwo_apply₁₁ [DecidableEq V₁] [DecidableEq V₂]
    (γ₁₂ γ₂₂ : Matrix D D ℝ) (i j : V₁) (a b : D) :
    gammaMatrixTwo (V₀ := V₀) (V₂ := V₂) γ₁₂ γ₂₂
        (Sum.inr (Sum.inl i), a) (Sum.inr (Sum.inl j), b) =
      ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ γ₁₂) (i, a) (j, b) := by simp [gammaMatrixTwo_def]
@[simp, grind =] theorem gammaMatrixTwo_apply₂₂ [DecidableEq V₁] [DecidableEq V₂]
    (γ₁₂ γ₂₂ : Matrix D D ℝ) (i j : V₂) (a b : D) :
    gammaMatrixTwo (V₀ := V₀) (V₁ := V₁) γ₁₂ γ₂₂
        (Sum.inr (Sum.inr i), a) (Sum.inr (Sum.inr j), b) =
      ((1 : Matrix V₂ V₂ ℝ) ⊗ₖ γ₂₂) (i, a) (j, b) := by simp [gammaMatrixTwo_def]
@[simp] theorem gammaMatrixTwo_zero [DecidableEq V₁] [DecidableEq V₂] :
    gammaMatrixTwo (V₀ := V₀) (V₁ := V₁) (V₂ := V₂) (0 : Matrix D D ℝ) 0 = 0 := by
  simp [gammaMatrixTwo_def]

/-- Cellwise lift `(F X)_{c, a} = f(X_c)_a` of a local state map `f : (D → ℝ) → (D → ℝ)`. -/
def gtdsLiftMap {ι D : Type*} (f : (D → ℝ) → (D → ℝ)) (X : ι × D → ℝ) : ι × D → ℝ :=
  fun p ↦ f (fun a ↦ X (p.1, a)) p.2
/-- Definitional equation for `gtdsLiftMap`. -/
theorem gtdsLiftMap_def {ι D : Type*} (f : (D → ℝ) → (D → ℝ)) (X : ι × D → ℝ) :
    gtdsLiftMap f X = fun p ↦ f (fun a ↦ X (p.1, a)) p.2 := by rfl
@[simp, grind =] theorem gtdsLiftMap_apply {ι D : Type*} (f : (D → ℝ) → (D → ℝ))
    (X : ι × D → ℝ) (p : ι × D) : gtdsLiftMap f X p = f (fun a ↦ X (p.1, a)) p.2 := by rfl
theorem gtdsLiftMap_slice {ι D : Type*} (f : (D → ℝ) → (D → ℝ))
    (X : ι × D → ℝ) (c : ι) :
    (fun a ↦ gtdsLiftMap f X (c, a)) = f (fun a ↦ X (c, a)) := by rfl

private theorem gtdsLiftMap_eq_spinorPack (h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    gtdsLiftMap h X = gtdsSpinorPack
      (fun p ↦ h (fun a ↦ X (Sum.inl p.1, a)) p.2)
      (fun p ↦ h (fun a ↦ X (Sum.inr (Sum.inl p.1), a)) p.2)
      (fun p ↦ h (fun a ↦ X (Sum.inr (Sum.inr p.1), a)) p.2) := by
  ext ⟨c₀ | c₁ | c₂, a⟩ <;> simp

/-- An odd function commutes with multiplication by a sign `c ∈ {1, -1}`. -/
theorem gtdsOdd_smul_sign {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E → F} (hf : Function.Odd f)
    {c : ℝ} (hc : c = 1 ∨ c = -1) (s : E) : f (c • s) = c • f s := by
  rcases hc with rfl | rfl <;> simp [hf s]

/-- For an odd map `f` and a sign vector `u` with entries in `{1, -1}`, `gtdsLiftMap f`
factors through `gtdsTensorVec u s`. -/
theorem gtdsLiftMap_tensorVec_of_odd {ι D : Type*} {f : (D → ℝ) → (D → ℝ)}
    (hf : Function.Odd f) {u : ι → ℝ} (hu : ∀ c, u c = 1 ∨ u c = -1) (s : D → ℝ) :
    gtdsLiftMap f (gtdsTensorVec u s) = gtdsTensorVec u (f s) := by
  ext ⟨c, a⟩
  simp only [gtdsLiftMap_apply, gtdsTensorVec_apply]
  exact congrFun (gtdsOdd_smul_sign hf (hu c) s) a

/-- Block-diagonal orientation-gauge matrix `diag(diag(σ₀), diag(σ₁), diag(σ₂))` on spinors. -/
def gtdsGaugeMatrix [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (σ₀ : V₀ → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks (Matrix.diagonal σ₀) 0 0 0 (Matrix.diagonal σ₁) 0 0 0
    (Matrix.diagonal σ₂)
/-- Definitional equation for `gtdsGaugeMatrix`. -/
theorem gtdsGaugeMatrix_def [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (σ₀ : V₀ → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ) :
    gtdsGaugeMatrix σ₀ σ₁ σ₂ =
      spinorFromBlocks (Matrix.diagonal σ₀) 0 0 0 (Matrix.diagonal σ₁) 0 0 0
        (Matrix.diagonal σ₂) := by rfl
/-- `gtdsGaugeMatrix σ₀ σ₁ σ₂` coincides with `Matrix.diagonal (spinorVec σ₀ σ₁ σ₂)`. -/
theorem gtdsGaugeMatrix_eq_diagonal [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (σ₀ : V₀ → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ) :
    gtdsGaugeMatrix σ₀ σ₁ σ₂ = Matrix.diagonal (spinorVec σ₀ σ₁ σ₂) := by
  ext (i | e | r) (j | f | s) <;> simp [gtdsGaugeMatrix_def, Matrix.diagonal_apply]

private theorem kronecker_mulVec_slice {m n D : Type*} [Fintype n] [Fintype D]
    (B : Matrix m n ℝ) (γ : Matrix D D ℝ) (g : (D → ℝ) → (D → ℝ))
    (w : n → D → ℝ) (i : m) (a : D) :
    ((B ⊗ₖ γ) *ᵥ fun p : n × D ↦ g (w p.1) p.2) (i, a) =
      (γ *ᵥ ∑ j : n, B i j • g (w j)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

section FiniteCoupled

variable [Fintype V₀] [Fintype V₁] [Fintype V₂]
  [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [Fintype D] [DecidableEq D]

/-- Gamma-coupled Dirac operator `𝒟 = γ_{[1]} (D_{[1]} ⊗ I_d) + γ_{[2]} (D_{[2]} ⊗ I_d)`. -/
def coupledDiracOp (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂ × D) (SpinorIdx V₀ V₁ V₂ × D) ℝ :=
  gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ * (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) +
    gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ * (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ))
/-- Definitional equation for `coupledDiracOp`. -/
theorem coupledDiracOp_def (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ =
      gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ * (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) +
        gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ *
          (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) := by rfl

/-- Four-block Kronecker decomposition of `coupledDiracOp`. -/
theorem coupledDiracOp_eq_kronecker_sum (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ =
      (spinorFromBlocks 0 B₁ 0 0 0 0 0 0 0 ⊗ₖ γ₀₁ +
          spinorFromBlocks 0 0 0 B₁ᵀ 0 0 0 0 0 ⊗ₖ γ₁₁) +
        (spinorFromBlocks 0 0 0 0 0 B₂ 0 0 0 ⊗ₖ γ₁₂ +
          spinorFromBlocks 0 0 0 0 0 0 0 B₂ᵀ 0 ⊗ₖ γ₂₂) := by
  have h1 : gammaMatrixOne (V₂ := V₂) γ₀₁ γ₁₁ *
      (diracOne (V₂ := V₂) B₁ ⊗ₖ (1 : Matrix D D ℝ)) =
      spinorFromBlocks 0 B₁ 0 0 0 0 0 0 0 ⊗ₖ γ₀₁ +
        spinorFromBlocks 0 0 0 B₁ᵀ 0 0 0 0 0 ⊗ₖ γ₁₁ := by
    rw [gammaMatrixOne_def, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, diracOne_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp
  have h2 : gammaMatrixTwo (V₀ := V₀) γ₁₂ γ₂₂ *
      (diracTwo (V₀ := V₀) B₂ ⊗ₖ (1 : Matrix D D ℝ)) =
      spinorFromBlocks 0 0 0 0 0 B₂ 0 0 0 ⊗ₖ γ₁₂ +
        spinorFromBlocks 0 0 0 0 0 0 0 B₂ᵀ 0 ⊗ₖ γ₂₂ := by
    rw [gammaMatrixTwo_def, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, diracTwo_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp
  rw [coupledDiracOp_def, h1, h2]

@[simp, grind =] theorem coupledDiracOp_apply₀₁ (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (i : V₀) (j : V₁)
    (a b : D) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ (Sum.inl i, a) (Sum.inr (Sum.inl j), b) =
      (B₁ ⊗ₖ γ₀₁) (i, a) (j, b) := by rw [coupledDiracOp_eq_kronecker_sum]; simp
@[simp, grind =] theorem coupledDiracOp_apply₁₀ (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (i : V₁) (j : V₀)
    (a b : D) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ (Sum.inr (Sum.inl i), a) (Sum.inl j, b) =
      (B₁ᵀ ⊗ₖ γ₁₁) (i, a) (j, b) := by rw [coupledDiracOp_eq_kronecker_sum]; simp
@[simp, grind =] theorem coupledDiracOp_apply₁₂ (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (i : V₁) (j : V₂)
    (a b : D) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂
        (Sum.inr (Sum.inl i), a) (Sum.inr (Sum.inr j), b) =
      (B₂ ⊗ₖ γ₁₂) (i, a) (j, b) := by rw [coupledDiracOp_eq_kronecker_sum]; simp
@[simp, grind =] theorem coupledDiracOp_apply₂₁ (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (i : V₂) (j : V₁)
    (a b : D) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂
        (Sum.inr (Sum.inr i), a) (Sum.inr (Sum.inl j), b) =
      (B₂ᵀ ⊗ₖ γ₂₂) (i, a) (j, b) := by rw [coupledDiracOp_eq_kronecker_sum]; simp

/-- Explicit block action of `coupledDiracOp` in terms of `B₁ ⊗ₖ γ₀₁`, `B₁ᵀ ⊗ₖ γ₁₁`,
`B₂ ⊗ₖ γ₁₂`, and `B₂ᵀ ⊗ₖ γ₂₂`. -/
theorem coupledDiracOp_mulVec_gtdsSpinorPack (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    (x₀ : V₀ × D → ℝ) (x₁ : V₁ × D → ℝ) (x₂ : V₂ × D → ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsSpinorPack x₀ x₁ x₂ =
      gtdsSpinorPack ((B₁ ⊗ₖ γ₀₁) *ᵥ x₁)
        ((B₁ᵀ ⊗ₖ γ₁₁) *ᵥ x₀ + (B₂ ⊗ₖ γ₁₂) *ᵥ x₂)
        ((B₂ᵀ ⊗ₖ γ₂₂) *ᵥ x₁) := by
  have h01 : (spinorFromBlocks (0 : Matrix V₀ V₀ ℝ) B₁ 0 0 0 0 0 0 0 ⊗ₖ γ₀₁) *ᵥ
      gtdsSpinorPack x₀ x₁ x₂ = gtdsSpinorPack ((B₁ ⊗ₖ γ₀₁) *ᵥ x₁) 0 0 := by
    ext ⟨i | e | r, a⟩ <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
  have h10 : (spinorFromBlocks 0 0 (0 : Matrix V₀ V₂ ℝ) B₁ᵀ 0 0 0 0 0 ⊗ₖ γ₁₁) *ᵥ
      gtdsSpinorPack x₀ x₁ x₂ = gtdsSpinorPack 0 ((B₁ᵀ ⊗ₖ γ₁₁) *ᵥ x₀) 0 := by
    ext ⟨i | e | r, a⟩ <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
  have h12 : (spinorFromBlocks (0 : Matrix V₀ V₀ ℝ) 0 0 0 0 B₂ 0 0 0 ⊗ₖ γ₁₂) *ᵥ
      gtdsSpinorPack x₀ x₁ x₂ = gtdsSpinorPack 0 ((B₂ ⊗ₖ γ₁₂) *ᵥ x₂) 0 := by
    ext ⟨i | e | r, a⟩ <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
  have h21 : (spinorFromBlocks (0 : Matrix V₀ V₀ ℝ) 0 0 0 0 0 0 B₂ᵀ 0 ⊗ₖ γ₂₂) *ᵥ
      gtdsSpinorPack x₀ x₁ x₂ = gtdsSpinorPack 0 0 ((B₂ᵀ ⊗ₖ γ₂₂) *ᵥ x₁) := by
    ext ⟨i | e | r, a⟩ <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
  rw [coupledDiracOp_eq_kronecker_sum, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.add_mulVec, h01, h10, h12, h21, gtdsSpinorPack_add, gtdsSpinorPack_add,
    gtdsSpinorPack_add]
  simp

/-- Silencing all four gamma matrices sets `coupledDiracOp` to `0`. -/
@[simp] theorem coupledDiracOp_zero_gamma (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    coupledDiracOp B₁ B₂ (0 : Matrix D D ℝ) 0 0 0 = 0 := by simp [coupledDiracOp_def]

/-- Right-hand side `F(X) - 𝒟 H(X)` of the nonlinear GTDS dynamical system. -/
def gtdsRHS (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) : SpinorIdx V₀ V₁ V₂ × D → ℝ :=
  gtdsLiftMap f X - coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsLiftMap h X
/-- Definitional equation for `gtdsRHS`. -/
theorem gtdsRHS_def (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X =
      gtdsLiftMap f X - coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsLiftMap h X := by rfl
@[simp, grind =] theorem gtdsRHS_apply (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) (p : SpinorIdx V₀ V₁ V₂ × D) :
    gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X p =
      gtdsLiftMap f X p -
        (coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsLiftMap h X) p := by rfl

/-- Trajectory predicate `dX/dt = F(X) - 𝒟 H(X)` for the nonlinear GTDS ODE. -/
def IsGTDSTrajectory (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) : Prop :=
  ∀ t, HasDerivAt X (gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h (X t)) t
/-- Definitional equation for `IsGTDSTrajectory`. -/
theorem isGTDSTrajectory_def (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X =
      ∀ t, HasDerivAt X (gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h (X t)) t := by rfl
@[simp, grind =] theorem isGTDSTrajectory_iff (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X ↔
      ∀ t, HasDerivAt X (gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h (X t)) t := by rfl

private theorem gtdsRHS_slice₀ (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) (i : V₀) (a : D) :
    gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X (Sum.inl i, a) =
      (f (fun b ↦ X (Sum.inl i, b)) -
        γ₀₁ *ᵥ ∑ j : V₁, B₁ i j • h (fun b ↦ X (Sum.inr (Sum.inl j), b))) a := by
  rw [gtdsRHS_apply, gtdsLiftMap_eq_spinorPack h X, coupledDiracOp_mulVec_gtdsSpinorPack,
    gtdsSpinorPack_inl, gtdsLiftMap_apply, Pi.sub_apply,
    kronecker_mulVec_slice B₁ γ₀₁ h (fun j b ↦ X (Sum.inr (Sum.inl j), b)) i a]

private theorem gtdsRHS_slice₁ (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) (e : V₁) (a : D) :
    gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X (Sum.inr (Sum.inl e), a) =
      (f (fun b ↦ X (Sum.inr (Sum.inl e), b)) -
        γ₁₂ *ᵥ ∑ s : V₂, B₂ e s • h (fun b ↦ X (Sum.inr (Sum.inr s), b)) -
        γ₁₁ *ᵥ ∑ j : V₀, B₁ᵀ e j • h (fun b ↦ X (Sum.inl j, b))) a := by
  rw [gtdsRHS_apply, gtdsLiftMap_eq_spinorPack h X, coupledDiracOp_mulVec_gtdsSpinorPack,
    gtdsSpinorPack_inr_inl, gtdsLiftMap_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
    kronecker_mulVec_slice B₁ᵀ γ₁₁ h (fun j b ↦ X (Sum.inl j, b)) e a,
    kronecker_mulVec_slice B₂ γ₁₂ h (fun s b ↦ X (Sum.inr (Sum.inr s), b)) e a]
  ring

private theorem gtdsRHS_slice₂ (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) (r : V₂) (a : D) :
    gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X (Sum.inr (Sum.inr r), a) =
      (f (fun b ↦ X (Sum.inr (Sum.inr r), b)) -
        γ₂₂ *ᵥ ∑ q : V₁, B₂ᵀ r q • h (fun b ↦ X (Sum.inr (Sum.inl q), b))) a := by
  rw [gtdsRHS_apply, gtdsLiftMap_eq_spinorPack h X, coupledDiracOp_mulVec_gtdsSpinorPack,
    gtdsSpinorPack_inr_inr, gtdsLiftMap_apply, Pi.sub_apply,
    kronecker_mulVec_slice B₂ᵀ γ₂₂ h (fun q b ↦ X (Sum.inr (Sum.inl q), b)) r a]

/-- Componentwise characterization of the nonlinear GTDS ODE across `0`-, `1`-, and `2`-cells. -/
theorem isGTDSTrajectory_componentwise_iff (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X ↔
      ∀ t,
        (∀ i : V₀, HasDerivAt (fun s a ↦ X s (Sum.inl i, a))
          (f (fun a ↦ X t (Sum.inl i, a)) -
            γ₀₁ *ᵥ ∑ j : V₁, B₁ i j • h (fun a ↦ X t (Sum.inr (Sum.inl j), a))) t) ∧
        (∀ e : V₁, HasDerivAt (fun s a ↦ X s (Sum.inr (Sum.inl e), a))
          (f (fun a ↦ X t (Sum.inr (Sum.inl e), a)) -
            γ₁₂ *ᵥ ∑ s : V₂, B₂ e s • h (fun a ↦ X t (Sum.inr (Sum.inr s), a)) -
            γ₁₁ *ᵥ ∑ j : V₀, B₁ᵀ e j • h (fun a ↦ X t (Sum.inl j, a))) t) ∧
        (∀ r : V₂, HasDerivAt (fun s a ↦ X s (Sum.inr (Sum.inr r), a))
          (f (fun a ↦ X t (Sum.inr (Sum.inr r), a)) -
            γ₂₂ *ᵥ ∑ q : V₁, B₂ᵀ r q • h (fun a ↦ X t (Sum.inr (Sum.inl q), a))) t) := by
  rw [isGTDSTrajectory_iff]
  refine forall_congr' fun t ↦ ?_
  simp only [hasDerivAt_pi, Prod.forall, Sum.forall, gtdsRHS_slice₀, gtdsRHS_slice₁,
    gtdsRHS_slice₂]

/-- `K = 1` specialization (`B₂ = 0`, `IsEmpty V₂`) of the coupled Dirac ODE in terms of node
signals `u` and edge signals `v`. -/
theorem isGTDSTrajectory_K1_iff [IsEmpty V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (u : ℝ → V₀ → D → ℝ) (v : ℝ → V₁ → D → ℝ) :
    IsGTDSTrajectory B₁ (0 : Matrix V₁ V₂ ℝ) γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
        (fun t ↦ gtdsSpinorPack (fun p ↦ u t p.1 p.2) (fun p ↦ v t p.1 p.2)
          (fun p ↦ isEmptyElim p.1)) ↔
      ∀ t,
        (∀ i : V₀, HasDerivAt (fun s ↦ u s i)
          (f (u t i) - γ₀₁ *ᵥ ∑ q : V₁, B₁ i q • h (v t q)) t) ∧
        (∀ ℓ : V₁, HasDerivAt (fun s ↦ v s ℓ)
          (f (v t ℓ) - γ₁₁ *ᵥ ∑ j : V₀, B₁ᵀ ℓ j • h (u t j)) t) := by
  rw [isGTDSTrajectory_componentwise_iff]
  exact forall_congr' fun t ↦ by simp [IsEmpty.forall_iff]

/-- `K = 2` coupled Dirac ODE in terms of node signals `u`, edge signals `v`, and polygon
signals `z`. -/
theorem isGTDSTrajectory_K2_signals_iff (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (f h : (D → ℝ) → (D → ℝ))
    (u : ℝ → V₀ → D → ℝ) (v : ℝ → V₁ → D → ℝ) (z : ℝ → V₂ → D → ℝ) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
        (fun t ↦ gtdsSpinorPack (fun p ↦ u t p.1 p.2) (fun p ↦ v t p.1 p.2)
          (fun p ↦ z t p.1 p.2)) ↔
      ∀ t,
        (∀ i : V₀, HasDerivAt (fun s ↦ u s i)
          (f (u t i) - γ₀₁ *ᵥ ∑ q : V₁, B₁ i q • h (v t q)) t) ∧
        (∀ ℓ : V₁, HasDerivAt (fun s ↦ v s ℓ)
          (f (v t ℓ) - γ₁₁ *ᵥ ∑ j : V₀, B₁ᵀ ℓ j • h (u t j) -
            γ₁₂ *ᵥ ∑ s : V₂, B₂ ℓ s • h (z t s)) t) ∧
        (∀ r : V₂, HasDerivAt (fun s ↦ z s r)
          (f (z t r) - γ₂₂ *ᵥ ∑ q : V₁, B₂ᵀ r q • h (v t q)) t) := by
  rw [isGTDSTrajectory_componentwise_iff]
  exact forall_congr' fun t ↦ by
    simp only [gtdsSpinorPack_inl, gtdsSpinorPack_inr_inl, gtdsSpinorPack_inr_inr,
      sub_right_comm]

/-- Isolated uncoupled reduction (`γ₀₁ = γ₁₁ = γ₁₂ = γ₂₂ = 0`): silencing the Dirac operator
reduces the GTDS ODE to independent autonomous dynamics `dx_c/dt = f(x_c)` on every cell `c`. -/
theorem isGTDSTrajectory_zero_gamma_iff (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (f h : (D → ℝ) → (D → ℝ)) (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    IsGTDSTrajectory B₁ B₂ (0 : Matrix D D ℝ) 0 0 0 f h X ↔
      ∀ (t : ℝ) (c : SpinorIdx V₀ V₁ V₂),
        HasDerivAt (fun s a ↦ X s (c, a)) (f (fun a ↦ X t (c, a))) t := by
  rw [isGTDSTrajectory_iff]
  exact forall_congr' fun t ↦ by
    simp only [gtdsRHS_def, coupledDiracOp_zero_gamma, Matrix.zero_mulVec, sub_zero,
      hasDerivAt_pi, Prod.forall, gtdsLiftMap_apply]

/-- A `{1, -1}`-valued gauge matrix is involutive: `S * S = 1`. -/
theorem gtdsGaugeMatrix_mul_self {σ₀ : V₀ → ℝ} {σ₁ : V₁ → ℝ} {σ₂ : V₂ → ℝ}
    (hσ₀ : ∀ i, σ₀ i = 1 ∨ σ₀ i = -1)
    (hσ₁ : ∀ e, σ₁ e = 1 ∨ σ₁ e = -1)
    (hσ₂ : ∀ r, σ₂ r = 1 ∨ σ₂ r = -1) :
    gtdsGaugeMatrix σ₀ σ₁ σ₂ * gtdsGaugeMatrix σ₀ σ₁ σ₂ = 1 := by
  have hsq : (fun c ↦ spinorVec σ₀ σ₁ σ₂ c * spinorVec σ₀ σ₁ σ₂ c) = fun _ ↦ 1 := by
    ext (i | e | r)
    · rcases hσ₀ i with h | h <;> simp [h]
    · rcases hσ₁ e with h | h <;> simp [h]
    · rcases hσ₂ r with h | h <;> simp [h]
  rw [gtdsGaugeMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal, hsq, Matrix.diagonal_one]

/-- Conjugation of `coupledDiracOp` under an orientation sign gauge. -/
theorem coupledDiracOp_gauge_conj (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ) (σ₀ : V₀ → ℝ) (σ₁ : V₁ → ℝ) (σ₂ : V₂ → ℝ) :
    coupledDiracOp (Matrix.diagonal σ₀ * B₁ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₁ * B₂ * Matrix.diagonal σ₂) γ₀₁ γ₁₁ γ₁₂ γ₂₂ =
      (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *
        coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *
        (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) := by
  have hB₁T : (Matrix.diagonal σ₀ * B₁ * Matrix.diagonal σ₁)ᵀ =
      Matrix.diagonal σ₁ * B₁ᵀ * Matrix.diagonal σ₀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hB₂T : (Matrix.diagonal σ₁ * B₂ * Matrix.diagonal σ₂)ᵀ =
      Matrix.diagonal σ₂ * B₂ᵀ * Matrix.diagonal σ₁ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [coupledDiracOp_eq_kronecker_sum, coupledDiracOp_eq_kronecker_sum, hB₁T, hB₂T,
    gtdsGaugeMatrix_def]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, spinorFromBlocks_mul]
  simp [Matrix.mul_assoc]

/-- Equivariance of `gtdsRHS` under any `{1, -1}`-valued orientation gauge when `f` and `h`
are odd. -/
theorem gtdsRHS_gauge_equivariant (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {f h : (D → ℝ) → (D → ℝ)} (hf : Function.Odd f) (hh : Function.Odd h)
    {σ₀ : V₀ → ℝ} {σ₁ : V₁ → ℝ} {σ₂ : V₂ → ℝ}
    (hσ₀ : ∀ i, σ₀ i = 1 ∨ σ₀ i = -1)
    (hσ₁ : ∀ e, σ₁ e = 1 ∨ σ₁ e = -1)
    (hσ₂ : ∀ r, σ₂ r = 1 ∨ σ₂ r = -1)
    (X : SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    gtdsRHS (Matrix.diagonal σ₀ * B₁ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₁ * B₂ * Matrix.diagonal σ₂) γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
        ((gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ X) =
      (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ
        gtdsRHS B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X := by
  have hmul : ∀ (Y : SpinorIdx V₀ V₁ V₂ × D → ℝ) (c : SpinorIdx V₀ V₁ V₂) (a : D),
      ((gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ Y) (c, a) =
        spinorVec σ₀ σ₁ σ₂ c * Y (c, a) := fun Y c a ↦ by
    rw [gtdsGaugeMatrix_eq_diagonal]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.diagonal_apply,
      Matrix.one_apply]
  have hσ : ∀ c : SpinorIdx V₀ V₁ V₂,
      spinorVec σ₀ σ₁ σ₂ c = 1 ∨ spinorVec σ₀ σ₁ σ₂ c = -1 := by
    rintro (i | e | r); exacts [hσ₀ i, hσ₁ e, hσ₂ r]
  have hlift : ∀ {g : (D → ℝ) → (D → ℝ)}, Function.Odd g →
      gtdsLiftMap g ((gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ X) =
        (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ gtdsLiftMap g X := by
    intro g hg; ext ⟨c, a⟩
    rw [gtdsLiftMap_apply, hmul, gtdsLiftMap_apply]
    have hsl :
        (fun b ↦ ((gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ X) (c, b)) =
          spinorVec σ₀ σ₁ σ₂ c • fun b ↦ X (c, b) := by
      ext b; exact hmul X c b
    rw [hsl, gtdsOdd_smul_sign hg (hσ c)]; rfl
  have hsq : (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *
      (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, gtdsGaugeMatrix_mul_self hσ₀ hσ₁ hσ₂, Matrix.mul_one,
      Matrix.one_kronecker_one]
  rw [gtdsRHS_def, gtdsRHS_def, hlift hf, hlift hh, coupledDiracOp_gauge_conj,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, hsq, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

/-- Orientation-gauge equivariance of `IsGTDSTrajectory` for odd local maps `f` and `h`. -/
theorem isGTDSTrajectory_gauge_iff (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {f h : (D → ℝ) → (D → ℝ)} (hf : Function.Odd f) (hh : Function.Odd h)
    {σ₀ : V₀ → ℝ} {σ₁ : V₁ → ℝ} {σ₂ : V₂ → ℝ}
    (hσ₀ : ∀ i, σ₀ i = 1 ∨ σ₀ i = -1)
    (hσ₁ : ∀ e, σ₁ e = 1 ∨ σ₁ e = -1)
    (hσ₂ : ∀ r, σ₂ r = 1 ∨ σ₂ r = -1)
    (X : ℝ → SpinorIdx V₀ V₁ V₂ × D → ℝ) :
    IsGTDSTrajectory (Matrix.diagonal σ₀ * B₁ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₁ * B₂ * Matrix.diagonal σ₂) γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
        (fun t ↦ (gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)) *ᵥ X t) ↔
      IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h X := by
  let S := gtdsGaugeMatrix σ₀ σ₁ σ₂ ⊗ₖ (1 : Matrix D D ℝ)
  have hSsq : S * S = 1 := by
    dsimp [S]
    rw [← Matrix.mul_kronecker_mul, gtdsGaugeMatrix_mul_self hσ₀ hσ₁ hσ₂, Matrix.mul_one,
      Matrix.one_kronecker_one]
  refine ⟨fun htraj t ↦ ?_, fun htraj t ↦ ?_⟩
  · have ht := hasDerivAt_mulVec S (htraj t)
    rw [gtdsRHS_gauge_equivariant B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ hf hh hσ₀ hσ₁ hσ₂ (X t)] at ht
    simpa only [S, Matrix.mulVec_mulVec, hSsq, Matrix.one_mulVec] using ht
  · have ht := hasDerivAt_mulVec S (htraj t)
    rwa [← gtdsRHS_gauge_equivariant B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ hf hh hσ₀ hσ₁ hσ₂ (X t)] at ht

end FiniteCoupled

end CoupledDiracAndODE

/-! ### 2. Topological conditions for the existence of a GTDS -/

section TopologicalConditions

variable {V₀ V₁ V₂ D : Type*}

/-- Predicate for a GTDS topological sign spinor `\hat{U} = (u₀, u₁, u₂)` with `u₀ = 1` on nodes
and `u₁, u₂` taking values in `{1, -1}` on higher-dimensional cells. -/
def IsGTDSSignVec (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) : Prop :=
  (∀ i, u₀ i = 1) ∧ (∀ e, u₁ e = 1 ∨ u₁ e = -1) ∧ (∀ r, u₂ r = 1 ∨ u₂ r = -1)
/-- Definitional equation for `IsGTDSSignVec`. -/
theorem isGTDSSignVec_def (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) :
    IsGTDSSignVec u₀ u₁ u₂ =
      ((∀ i, u₀ i = 1) ∧ (∀ e, u₁ e = 1 ∨ u₁ e = -1) ∧ (∀ r, u₂ r = 1 ∨ u₂ r = -1)) := by rfl
@[simp, grind =] theorem isGTDSSignVec_iff (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) :
    IsGTDSSignVec u₀ u₁ u₂ ↔
      (∀ i, u₀ i = 1) ∧ (∀ e, u₁ e = 1 ∨ u₁ e = -1) ∧ (∀ r, u₂ r = 1 ∨ u₂ r = -1) := by rfl

/-- Every coordinate of `spinorVec u₀ u₁ u₂` under `IsGTDSSignVec u₀ u₁ u₂` lies in `{1, -1}`. -/
theorem IsGTDSSignVec.spinorVec_sign {u₀ : V₀ → ℝ} {u₁ : V₁ → ℝ} {u₂ : V₂ → ℝ}
    (hu : IsGTDSSignVec u₀ u₁ u₂) (c : SpinorIdx V₀ V₁ V₂) :
    spinorVec u₀ u₁ u₂ c = 1 ∨ spinorVec u₀ u₁ u₂ c = -1 := by
  rcases c with i | e | r; exacts [Or.inl (hu.1 i), hu.2.1 e, hu.2.2 r]

/-- Hodge orthogonality of coboundaries `B₁ᵀ *ᵥ u₀` and boundaries `B₂ *ᵥ u₂` when
`B₁ * B₂ = 0`. -/
theorem gtdsDotProduct_transpose_mulVec_mulVec_eq_zero [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (u₀ : V₀ → ℝ) (u₂ : V₂ → ℝ) :
    dotProduct (B₁ᵀ *ᵥ u₀) (B₂ *ᵥ u₂) = 0 := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hcomp,
    Matrix.vecMul_zero, zero_dotProduct]

/-- When `B₁ * B₂ = 0`, `B₁ᵀ *ᵥ u₀ + B₂ *ᵥ u₂ = 0` holds iff both summands vanish
separately. -/
theorem gtdsAdd_eq_zero_iff_of_mul_eq_zero [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (u₀ : V₀ → ℝ) (u₂ : V₂ → ℝ) :
    B₁ᵀ *ᵥ u₀ + B₂ *ᵥ u₂ = 0 ↔ B₁ᵀ *ᵥ u₀ = 0 ∧ B₂ *ᵥ u₂ = 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
  have h1 : B₁ᵀ *ᵥ u₀ = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    have hd := congrArg (dotProduct (B₁ᵀ *ᵥ u₀)) hsum
    rwa [dotProduct_add, gtdsDotProduct_transpose_mulVec_mulVec_eq_zero hcomp, add_zero,
      dotProduct_zero] at hd
  rw [h1, zero_add] at hsum; exact ⟨h1, hsum⟩

/-- Equivalence `D \hat{U} = 0 ↔ ℒ \hat{U} = 0` when `B₁ * B₂ = 0`. -/
theorem gtdsDiracOp_spinorVec_eq_zero_iff_laplacian [Fintype V₀] [Fintype V₁]
    [Fintype V₂] {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) :
    diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0 ↔
      diracLaplacian B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0 :=
  diracOp_mulVec_eq_zero_iff_laplacian hcomp (spinorVec u₀ u₁ u₂)

/-- Four-condition boundary/coboundary characterization of
`diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0` when `B₁ * B₂ = 0`. -/
theorem gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions [Fintype V₀] [Fintype V₁]
    [Fintype V₂] {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) :
    diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0 ↔
      B₁ *ᵥ u₁ = 0 ∧ B₁ᵀ *ᵥ u₀ = 0 ∧ B₂ *ᵥ u₂ = 0 ∧ B₂ᵀ *ᵥ u₁ = 0 := by
  have hvec : ∀ (a : V₀ → ℝ) (b : V₁ → ℝ) (c : V₂ → ℝ),
      spinorVec a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := fun a b c ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i),
      funext fun e ↦ congrFun h (Sum.inr (Sum.inl e)),
      funext fun r ↦ congrFun h (Sum.inr (Sum.inr r))⟩,
      fun ⟨ha, hb, hc⟩ ↦ by simp [ha, hb, hc]⟩
  rw [diracOp_eq_spinorFromBlocks, spinorFromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, zero_add, add_zero, hvec,
    gtdsAdd_eq_zero_iff_of_mul_eq_zero hcomp, and_assoc]

section FiniteExistence

variable [Fintype V₀] [Fintype V₁] [Fintype V₂]
  [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [Fintype D] [DecidableEq D]

/-- Given an autonomous trajectory `ds/dt = f(s)`, a sign spinor `\hat{U}` with odd `f, h`
yields a GTDS trajectory `t ↦ \hat{U} ⊗ s(t)` if and only if `𝒟(\hat{U} ⊗ h(s(t))) = 0` for
all `t`. -/
theorem isGTDSTrajectory_tensorVec_iff (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {f h : (D → ℝ) → (D → ℝ)} (hf : Function.Odd f) (hh : Function.Odd h)
    {u₀ : V₀ → ℝ} {u₁ : V₁ → ℝ} {u₂ : V₂ → ℝ} (hu : IsGTDSSignVec u₀ u₁ u₂)
    {s : ℝ → D → ℝ} (hs : ∀ t, HasDerivAt s (f (s t)) t) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
        (fun t ↦ gtdsTensorVec (spinorVec u₀ u₁ u₂) (s t)) ↔
      ∀ t, coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ
        gtdsTensorVec (spinorVec u₀ u₁ u₂) (h (s t)) = 0 := by
  have hderiv : ∀ t, HasDerivAt (fun τ ↦ gtdsTensorVec (spinorVec u₀ u₁ u₂) (s τ))
      (gtdsTensorVec (spinorVec u₀ u₁ u₂) (f (s t))) t := fun t ↦
    hasDerivAt_pi.mpr fun ⟨c, a⟩ ↦
      HasDerivAt.const_mul (spinorVec u₀ u₁ u₂ c) ((hasDerivAt_pi.mp (hs t)) a)
  rw [isGTDSTrajectory_iff]
  refine forall_congr' fun t ↦ ?_
  rw [gtdsRHS_def, gtdsLiftMap_tensorVec_of_odd hf hu.spinorVec_sign,
    gtdsLiftMap_tensorVec_of_odd hh hu.spinorVec_sign]
  exact ⟨fun ht ↦ sub_eq_self.mp ((hderiv t).unique ht).symm,
    fun hzero ↦ by rw [hzero, sub_zero]; exact hderiv t⟩

/-- Explicit block formula for `coupledDiracOp *ᵥ gtdsTensorVec (spinorVec u₀ u₁ u₂) v`. -/
theorem coupledDiracOp_mulVec_tensorVec (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) (v : D → ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsTensorVec (spinorVec u₀ u₁ u₂) v =
      gtdsSpinorPack
        (gtdsTensorVec (B₁ *ᵥ u₁) (γ₀₁ *ᵥ v))
        (gtdsTensorVec (B₁ᵀ *ᵥ u₀) (γ₁₁ *ᵥ v) + gtdsTensorVec (B₂ *ᵥ u₂) (γ₁₂ *ᵥ v))
        (gtdsTensorVec (B₂ᵀ *ᵥ u₁) (γ₂₂ *ᵥ v)) := by
  rw [gtdsSpinorPack_tensorVec, coupledDiracOp_mulVec_gtdsSpinorPack]
  simp only [gtdsTensorVec_kronecker_mulVec]

/-- When `B₁ * B₂ = 0`, any harmonic spinor `D x = 0` satisfies `𝒟(x ⊗ v) = 0` for all `v`. -/
theorem coupledDiracOp_mulVec_tensorVec_eq_zero_of_diracOp_eq_zero
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {x : SpinorIdx V₀ V₁ V₂ → ℝ} (hx : diracOp B₁ B₂ *ᵥ x = 0) (v : D → ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsTensorVec x v = 0 := by
  have hx1 : diracOne B₁ *ᵥ x = 0 := by
    rw [← diracProjectorOne_mul_diracOp hcomp, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hx2 : diracTwo B₂ *ᵥ x = 0 := by
    rw [← diracProjectorTwo_mul_diracOp hcomp, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  simp only [coupledDiracOp_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    gtdsTensorVec_kronecker_mulVec, hx1, hx2, gtdsTensorVec_zero_left, Matrix.mulVec_zero,
    add_zero]

/-- Unconditional GTDS trajectory theorem: when `B₁ * B₂ = 0` and `D \hat{U} = 0`, every
solution `s(t)` of the autonomous system yields a GTDS trajectory `\hat{U} ⊗ s(t)` for odd
`f` and `h`. -/
theorem isGTDSTrajectory_tensorVec_of_diracOp_eq_zero
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ)
    {f h : (D → ℝ) → (D → ℝ)} (hf : Function.Odd f) (hh : Function.Odd h)
    {u₀ : V₀ → ℝ} {u₁ : V₁ → ℝ} {u₂ : V₂ → ℝ} (hu : IsGTDSSignVec u₀ u₁ u₂)
    (hker : diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0)
    {s : ℝ → D → ℝ} (hs : ∀ t, HasDerivAt s (f (s t)) t) :
    IsGTDSTrajectory B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ f h
      (fun t ↦ gtdsTensorVec (spinorVec u₀ u₁ u₂) (s t)) :=
  (isGTDSTrajectory_tensorVec_iff B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ hf hh hu hs).mpr fun t ↦
    coupledDiracOp_mulVec_tensorVec_eq_zero_of_diracOp_eq_zero hcomp γ₀₁ γ₁₁ γ₁₂ γ₂₂ hker
      (h (s t))

/-- Exact converse and iff theorem: when `B₁ * B₂ = 0` and `v` is non-degenerate under all
four gamma couplings (`γ₀₁ v ≠ 0`, `γ₁₁ v ≠ 0`, `γ₁₂ v ≠ 0`, `γ₂₂ v ≠ 0`),
`𝒟(\hat{U} ⊗ v) = 0` holds if and only if `D \hat{U} = 0`. -/
theorem coupledDiracOp_mulVec_tensorVec_eq_zero_iff_diracOp_eq_zero
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    {γ₀₁ γ₁₁ γ₁₂ γ₂₂ : Matrix D D ℝ} {v : D → ℝ}
    (h₀₁ : γ₀₁ *ᵥ v ≠ 0) (h₁₁ : γ₁₁ *ᵥ v ≠ 0) (h₁₂ : γ₁₂ *ᵥ v ≠ 0) (h₂₂ : γ₂₂ *ᵥ v ≠ 0)
    (u₀ : V₀ → ℝ) (u₁ : V₁ → ℝ) (u₂ : V₂ → ℝ) :
    coupledDiracOp B₁ B₂ γ₀₁ γ₁₁ γ₁₂ γ₂₂ *ᵥ gtdsTensorVec (spinorVec u₀ u₁ u₂) v = 0 ↔
      diracOp B₁ B₂ *ᵥ spinorVec u₀ u₁ u₂ = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hker ↦
    coupledDiracOp_mulVec_tensorVec_eq_zero_of_diracOp_eq_zero hcomp γ₀₁ γ₁₁ γ₁₂ γ₂₂ hker v⟩
  rw [coupledDiracOp_mulVec_tensorVec] at hzero
  have h0 : gtdsTensorVec (B₁ *ᵥ u₁) (γ₀₁ *ᵥ v) = 0 :=
    funext fun ⟨i, a⟩ ↦ congrFun hzero (Sum.inl i, a)
  have h1 :
      gtdsTensorVec (B₁ᵀ *ᵥ u₀) (γ₁₁ *ᵥ v) + gtdsTensorVec (B₂ *ᵥ u₂) (γ₁₂ *ᵥ v) = 0 :=
    funext fun ⟨e, a⟩ ↦ congrFun hzero (Sum.inr (Sum.inl e), a)
  have h2 : gtdsTensorVec (B₂ᵀ *ᵥ u₁) (γ₂₂ *ᵥ v) = 0 :=
    funext fun ⟨r, a⟩ ↦ congrFun hzero (Sum.inr (Sum.inr r), a)
  obtain ⟨a, ha⟩ := Function.ne_iff.mp h₁₁
  have hslice : (γ₁₁ *ᵥ v) a • (B₁ᵀ *ᵥ u₀) + (γ₁₂ *ᵥ v) a • (B₂ *ᵥ u₂) = 0 := by
    ext e; simpa [mul_comm] using congrFun h1 (e, a)
  have hB₁Tu₀ : B₁ᵀ *ᵥ u₀ = 0 := by
    refine dotProduct_self_eq_zero.mp ?_
    have hd := congrArg (dotProduct (B₁ᵀ *ᵥ u₀)) hslice
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
      gtdsDotProduct_transpose_mulVec_mulVec_eq_zero hcomp, smul_zero, add_zero,
      dotProduct_zero, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left ha
  rw [hB₁Tu₀, gtdsTensorVec_zero_left, zero_add] at h1
  exact (gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions hcomp u₀ u₁ u₂).mpr
    ⟨gtdsTensorVec_eq_zero_left_of_ne_zero h₀₁ h0, hB₁Tu₀,
      gtdsTensorVec_eq_zero_left_of_ne_zero h₁₂ h1,
      gtdsTensorVec_eq_zero_left_of_ne_zero h₂₂ h2⟩

end FiniteExistence

end TopologicalConditions

end Papers.arxiv_2410_15338
