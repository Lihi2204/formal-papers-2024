module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2401_01290.PetrovGalerkin
public import Papers.arxiv_2401_01290.PolynomialDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# NiTROM Lagrangian, Adjoint Stationarity, and Closed-Form Gradient Operators

This module formalizes the trajectory-constrained Lagrangian, the reduced-order adjoint ordinary
differential equation, the integration-by-parts stationarity derivation, and the closed-form
Euclidean gradient operators from Section 2.3 and Appendix A of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and
Bodony) under standard Lean axioms.

## Main declarations

- **Output residual, Lagrangians, drift Jacobian, and adjoint ODE**:
  `nitromResidual`, `nitromCost_eq_sum_nitromResidual`, `nitromLagrangian`,
  `nitromLagrangian_eq_nitromCost_of_isNiTROMTrajectory`, `nitromCubicLagrangian`,
  `quadReducedDriftJacobian`, `quadReducedDrift_add_smul_eq`, `hasFDerivAt_quadReducedDrift`,
  `hasDerivAt_quadReducedDrift`, `IsAdjointROMTrajectory`,
  `isAdjointROMTrajectory_apply_init_of_eq`.
- **Integration by parts and adjoint stationarity**:
  `integral_dotProduct_deriv_add_init_eq`, `hasDerivAt_nitromLagrangian_zHat`,
  `hasDerivAt_nitromLagrangian_zHat_eq_zero`,
  `eq_two_smul_of_forall_hasDerivAt_single_init_eq_zero`.
- **Closed-form Euclidean gradient operators**:
  `nitromGradPhi`, `transpose_mul_nitromGradPhi`, `nitromGradPsi`, `nitromGradPsi_eq_mul_form`,
  `nitromGradAr`, `nitromGradHr`, `nitromGradBr`, `nitromGradKr`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{prop:gradient}`, `\eqref{eq:lagrangian}`, `\eqref{eq:grad_Phi}`,
    `\eqref{eq:adjoint_rom}` (lines 298–326): `nitromResidual`, `nitromLagrangian`,
    `nitromCubicLagrangian`, `quadReducedDriftJacobian`, `IsAdjointROMTrajectory`,
    `nitromGradPhi`, `nitromGradPsi`, `nitromGradAr`, `nitromGradHr`, `nitromGradBr`,
    `nitromGradKr`.
  - `\label{app:proof}` (lines 860–876): `integral_dotProduct_deriv_add_init_eq`,
    `hasDerivAt_nitromLagrangian_zHat`, `hasDerivAt_nitromLagrangian_zHat_eq_zero`,
    `eq_two_smul_of_forall_hasDerivAt_single_init_eq_zero`.
  - See `README.md#formalization-notes` for details on the two transpose discrepancies in
    Proposition 2.1 (`nitromGradPhi` uses `(Φᵀ * Ψ)⁻¹` and `nitromGradPsi` uses `C i`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2401_01290

/-! ### 1. Output Residual, Lagrangian, Reduced Drift Jacobian, and Adjoint ROM -/

section ResidualAndLagrangian

open Matrix

/-- Sampled output residual $e(t) = y(t) - h(\Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{z}(t))$. -/
noncomputable def nitromResidual {n r p : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) (t : ℝ) :
    p → ℝ := y t - nitromOutput Φ Ψ h zHat t

/-- Definitional expansion of `nitromResidual`. -/
theorem nitromResidual_def {n r p : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) :
    nitromResidual Φ Ψ h y zHat = fun t ↦ y t - nitromOutput Φ Ψ h zHat t := by rfl

@[simp, grind =] theorem nitromResidual_apply {n r p : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) (t : ℝ) :
    nitromResidual Φ Ψ h y zHat t = y t - nitromOutput Φ Ψ h zHat t := by rfl

/-- Reformulation of `nitromCost` via `nitromResidual`. -/
theorem nitromCost_eq_sum_nitromResidual {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) :
    nitromCost Φ Ψ h y zHat times = ∑ i : Fin N,
      dotProduct (nitromResidual Φ Ψ h y zHat (times i))
        (nitromResidual Φ Ψ h y zHat (times i)) := by rw [nitromCost_def]; rfl

variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m] [Fintype p] [DecidableEq r]

/-- Trajectory-constrained NiTROM Lagrangian for quadratic-linear reduced dynamics. -/
noncomputable def nitromLagrangian (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) : ℝ :=
  ∑ i : Fin N, (dotProduct (nitromResidual Φ Ψ h y zHat (times i))
      (nitromResidual Φ Ψ h y zHat (times i)) +
    (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) +
    dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀))

/-- Definitional expansion of `nitromLagrangian`. -/
theorem nitromLagrangian_def (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) : nitromLagrangian Φ Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀ =
      ∑ i : Fin N, (dotProduct (nitromResidual Φ Ψ h y zHat (times i))
          (nitromResidual Φ Ψ h y zHat (times i)) +
        (∫ t in t₀..times i,
          dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) +
        dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀)) := by rfl

/-- On feasible quadratic-linear reduced trajectories, `nitromLagrangian` equals `nitromCost`. -/
theorem nitromLagrangian_eq_nitromCost_of_isNiTROMTrajectory (Φ Ψ : Matrix n r ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ))
    (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) (htimes : ∀ i : Fin N, t₀ ≤ times i)
    (hz : ∀ i : Fin N, IsNiTROMTrajectory Ψ (quadReducedDrift Ar Hr Br) zHat u x₀ t₀ (times i))
    (hzDot : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt zHat (zHatDot t) t) :
    nitromLagrangian Φ Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀ =
      nitromCost Φ Ψ h y zHat times := by
  rw [nitromLagrangian_def, nitromCost_eq_sum_nitromResidual]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isNiTROMTrajectory_def _ _ _ _ _ _ _).mp (hz i) with ⟨hz0, hzderiv⟩
  have hint : (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (htimes i)] at ht
    rw [(hzDot i t ht).unique (hzderiv t ht), sub_self, dotProduct_zero]
  rw [hint, hz0, sub_self, dotProduct_zero, add_zero, add_zero]

/-- Trajectory-constrained NiTROM Lagrangian for cubic-linear reduced dynamics. -/
noncomputable def nitromCubicLagrangian (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : ℝ :=
  ∑ i : Fin N, (dotProduct (nitromResidual Φ Ψ h y zHat (times i))
      (nitromResidual Φ Ψ h y zHat (times i)) +
    (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr Br (zHat t) (u t))) +
    dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀))

/-- Definitional expansion of `nitromCubicLagrangian`. -/
theorem nitromCubicLagrangian_def (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) :
    nitromCubicLagrangian Φ Ψ Ar Kr Br h y u x₀ zHat zHatDot times lam t₀ =
      ∑ i : Fin N, (dotProduct (nitromResidual Φ Ψ h y zHat (times i))
          (nitromResidual Φ Ψ h y zHat (times i)) +
        (∫ t in t₀..times i,
          dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr Br (zHat t) (u t))) +
        dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀)) := by rfl

end ResidualAndLagrangian

section DriftJacobianAndAdjoint

open Matrix

private lemma comp_hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E} (dx : E)
    (hf : HasFDerivAt f f' x) : HasDerivAt (fun s : ℝ ↦ f (x + s • dx)) (f' dx) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • dx) dx 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x using 1 <;> simp
  have hpt : x + (0 : ℝ) • dx = x := by simp
  exact (hpt.symm ▸ hf).comp_hasDerivAt (0 : ℝ) hline

/-- State Jacobian $\partial_z \overline{f}_r(z, u)$ of the quadratic-linear reduced drift. -/
def quadReducedDriftJacobian {r : Type*} [Fintype r] (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (z : r → ℝ) : Matrix r r ℝ :=
  Matrix.of fun a c ↦ Ar a c + ∑ b : r, (Hr a b c + Hr a c b) * z b

/-- Definitional expansion of `quadReducedDriftJacobian`. -/
theorem quadReducedDriftJacobian_def {r : Type*} [Fintype r] (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (z : r → ℝ) : quadReducedDriftJacobian Ar Hr z =
      Matrix.of fun a c ↦ Ar a c + ∑ b : r, (Hr a b c + Hr a c b) * z b := by rfl

@[simp, grind =] theorem quadReducedDriftJacobian_apply {r : Type*} [Fintype r]
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (z : r → ℝ) (a c : r) :
    quadReducedDriftJacobian Ar Hr z a c = Ar a c + ∑ b : r, (Hr a b c + Hr a c b) * z b := by rfl

private lemma quad_cross_sum_eq {r : Type*} [Fintype r] (Hr : r → r → r → ℝ) (z ξ : r → ℝ)
    (a : r) : (∑ b : r, ∑ c : r, Hr a b c * z b * ξ c) + (∑ b : r, ∑ c : r, Hr a b c * ξ b * z c) =
      ∑ c : r, (∑ b : r, (Hr a b c + Hr a c b) * z b) * ξ c := by
  have h2 : (∑ b : r, ∑ c : r, Hr a b c * ξ b * z c) = ∑ c : r, ∑ b : r, Hr a c b * z b * ξ c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_comm (f := fun b c ↦ Hr a b c * z b * ξ c), h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact second-order Taylor expansion of `quadReducedDrift` in the state argument. -/
theorem quadReducedDrift_add_smul_eq {r m : Type*} [Fintype r] [Fintype m] (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (z ξ : r → ℝ) (u : m → ℝ) (s : ℝ) :
    quadReducedDrift Ar Hr Br (z + s • ξ) u =
      quadReducedDrift Ar Hr Br z u + s • (quadReducedDriftJacobian Ar Hr z *ᵥ ξ) +
        (s ^ 2) • quadTensorContract Hr ξ := by
  ext a
  simp only [quadReducedDrift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, quadReducedDriftJacobian_apply, quadTensorContract_apply]
  have hAr : (∑ c : r, Ar a c * (z c + s * ξ c)) =
      (∑ c : r, Ar a c * z c) + s * ∑ c : r, Ar a c * ξ c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hHr : (∑ b : r, ∑ c : r, Hr a b c * (z b + s * ξ b) * (z c + s * ξ c)) =
      (∑ b : r, ∑ c : r, Hr a b c * z b * z c) + s * ((∑ b : r, ∑ c : r, Hr a b c * z b * ξ c) +
        (∑ b : r, ∑ c : r, Hr a b c * ξ b * z c)) +
        s ^ 2 * ∑ b : r, ∑ c : r, Hr a b c * ξ b * ξ c := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hJac : (∑ c : r, (Ar a c + ∑ b : r, (Hr a b c + Hr a c b) * z b) * ξ c) =
      (∑ c : r, Ar a c * ξ c) + ∑ c : r, (∑ b : r, (Hr a b c + Hr a c b) * z b) * ξ c := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  rw [hAr, hHr, quad_cross_sum_eq, hJac]; ring

/-- Fréchet derivative of `z' ↦ quadReducedDrift Ar Hr Br z' u` at `z`. -/
theorem hasFDerivAt_quadReducedDrift {r m : Type*} [Fintype r] [Fintype m] (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (z : r → ℝ) (u : m → ℝ) :
    HasFDerivAt (fun z' ↦ quadReducedDrift Ar Hr Br z' u)
      (quadReducedDriftJacobian Ar Hr z).mulVecLin.toContinuousLinearMap z := by
  let L := (quadReducedDriftJacobian Ar Hr z).mulVecLin.toContinuousLinearMap
  have hpi : HasFDerivAt (fun z' a ↦ quadReducedDrift Ar Hr Br z' u a)
      (ContinuousLinearMap.pi fun a ↦ (ContinuousLinearMap.proj a).comp L) z := by
    rw [hasFDerivAt_pi]; intro a
    have hproj : ∀ b : r, HasFDerivAt (fun z' : r → ℝ ↦ z' b) (ContinuousLinearMap.proj b) z :=
      fun b ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : r ↦ ℝ) b).hasFDerivAt
    have hA := HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦ (hproj c).const_mul (Ar a c)
    have hH := HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ HasFDerivAt.fun_sum
      fun c (_ : c ∈ Finset.univ) ↦ ((hproj b).const_mul (Hr a b c)).mul (hproj c)
    convert (hA.add_const ((Br *ᵥ u) a)).add hH using 1
    · ext z'; rw [quadReducedDrift_apply, quadTensorContract_apply]; rfl
    · ext ξ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, L,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        quadReducedDriftJacobian_apply, add_apply, sum_apply, smul_apply, smul_eq_mul]
      have hHξ : (∑ x : r, ∑ y : r, (Hr a x y * z x * ξ y + z y * (Hr a x y * ξ x))) =
          ∑ c : r, (∑ b : r, (Hr a b c + Hr a c b) * z b) * ξ c := by
        rw [← quad_cross_sum_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hHξ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_mul _ _ _
  convert hpi using 1; ext ξ a; rfl

/-- Directional derivative of `quadReducedDrift` wrt `z` along `ξ`. -/
theorem hasDerivAt_quadReducedDrift {r m : Type*} [Fintype r] [Fintype m] (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (z ξ : r → ℝ) (u : m → ℝ) :
    HasDerivAt (fun s : ℝ ↦ quadReducedDrift Ar Hr Br (z + s • ξ) u)
      (quadReducedDriftJacobian Ar Hr z *ᵥ ξ) 0 :=
  (comp_hasDerivAt_line ξ (hasFDerivAt_quadReducedDrift Ar Hr Br z u)).congr_deriv rfl

variable {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]

/-- Predicate that `lam : ℝ → r → ℝ` solves the reduced-order adjoint equation on `[t₀, tᵢ]`. -/
def IsAdjointROMTrajectory (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (C : Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat lam : ℝ → r → ℝ)
    (t₀ tᵢ : ℝ) : Prop :=
  lam tᵢ = (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ (Cᵀ *ᵥ nitromResidual Φ Ψ h y zHat tᵢ))) ∧
    ∀ t ∈ Set.Icc t₀ tᵢ, HasDerivAt lam (-((quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam t)) t

/-- Definitional expansion of `IsAdjointROMTrajectory`. -/
theorem isAdjointROMTrajectory_def (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (C : Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat lam : ℝ → r → ℝ)
    (t₀ tᵢ : ℝ) : IsAdjointROMTrajectory Φ Ψ Ar Hr C h y zHat lam t₀ tᵢ ↔
      lam tᵢ = (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ (Cᵀ *ᵥ nitromResidual Φ Ψ h y zHat tᵢ))) ∧
        ∀ t ∈ Set.Icc t₀ tᵢ,
          HasDerivAt lam (-((quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam t)) t := by rfl

@[simp, grind =] theorem isAdjointROMTrajectory_iff {Φ Ψ : Matrix n r ℝ} {Ar : Matrix r r ℝ}
    {Hr : r → r → r → ℝ} {C : Matrix p n ℝ} {h : (n → ℝ) → (p → ℝ)} {y : ℝ → p → ℝ}
    {zHat lam : ℝ → r → ℝ} {t₀ tᵢ : ℝ} :
    IsAdjointROMTrajectory Φ Ψ Ar Hr C h y zHat lam t₀ tᵢ ↔
      lam tᵢ = (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ (Cᵀ *ᵥ nitromResidual Φ Ψ h y zHat tᵢ))) ∧
        ∀ t ∈ Set.Icc t₀ tᵢ,
          HasDerivAt lam (-((quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam t)) t := by rfl

/-- When a sample time coincides with `t₀`, `IsAdjointROMTrajectory` directly pins `lam t₀`. -/
theorem isAdjointROMTrajectory_apply_init_of_eq {Φ Ψ : Matrix n r ℝ} {Ar : Matrix r r ℝ}
    {Hr : r → r → r → ℝ} {C : Matrix p n ℝ} {h : (n → ℝ) → (p → ℝ)} {y : ℝ → p → ℝ}
    {zHat lam : ℝ → r → ℝ} {t₀ tᵢ : ℝ} (ht : tᵢ = t₀)
    (hlam : IsAdjointROMTrajectory Φ Ψ Ar Hr C h y zHat lam t₀ tᵢ) :
    lam t₀ = (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ (Cᵀ *ᵥ nitromResidual Φ Ψ h y zHat t₀))) := by
  subst ht; exact hlam.1

end DriftJacobianAndAdjoint

/-! ### 2. Integration by Parts and Reduced-Order Adjoint Stationarity -/

section IntegrationByPartsAndStationarity

open Matrix

/-- Vector integration-by-parts identity on `[t₀, tᵢ]` cancelling the initial `t₀` boundary term. -/
theorem integral_dotProduct_deriv_add_init_eq {r : Type*} [Fintype r]
    {lam lamDot ξ ξDot : ℝ → r → ℝ} {t₀ tᵢ : ℝ} (ht : t₀ ≤ tᵢ)
    (hlam : ∀ t ∈ Set.Icc t₀ tᵢ, HasDerivAt lam (lamDot t) t)
    (hξ : ∀ t ∈ Set.Icc t₀ tᵢ, HasDerivAt ξ (ξDot t) t)
    (hlamInt : ∀ a : r, IntervalIntegrable (fun t ↦ lamDot t a) MeasureTheory.volume t₀ tᵢ)
    (hξInt : ∀ a : r, IntervalIntegrable (fun t ↦ ξDot t a) MeasureTheory.volume t₀ tᵢ) :
    (∫ t in t₀..tᵢ, dotProduct (lam t) (ξDot t)) + dotProduct (lam t₀) (ξ t₀) =
      dotProduct (lam tᵢ) (ξ tᵢ) - ∫ t in t₀..tᵢ, dotProduct (lamDot t) (ξ t) := by
  have huIcc : Set.uIcc t₀ tᵢ = Set.Icc t₀ tᵢ := Set.uIcc_of_le ht
  have hlam_c : ∀ a : r, ∀ t ∈ Set.uIcc t₀ tᵢ, HasDerivAt (fun s ↦ lam s a) (lamDot t a) t :=
    fun a t hm ↦ hasDerivAt_pi.mp (hlam t (huIcc ▸ hm)) a
  have hξ_c : ∀ a : r, ∀ t ∈ Set.uIcc t₀ tᵢ, HasDerivAt (fun s ↦ ξ s a) (ξDot t a) t :=
    fun a t hm ↦ hasDerivAt_pi.mp (hξ t (huIcc ▸ hm)) a
  have hint1 : ∀ a : r,
      IntervalIntegrable (fun t ↦ lam t a * ξDot t a) MeasureTheory.volume t₀ tᵢ :=
    fun a ↦ (hξInt a).continuousOn_mul fun s hs ↦ (hlam_c a s hs).continuousAt.continuousWithinAt
  have hint2 : ∀ a : r,
      IntervalIntegrable (fun t ↦ lamDot t a * ξ t a) MeasureTheory.volume t₀ tᵢ :=
    fun a ↦ (hlamInt a).mul_continuousOn fun s hs ↦ (hξ_c a s hs).continuousAt.continuousWithinAt
  simp only [dotProduct]
  rw [intervalIntegral.integral_finsetSum fun a _ ↦ hint1 a,
    intervalIntegral.integral_finsetSum fun a _ ↦ hint2 a]
  have hibp := fun a : r ↦ intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (hlam_c a) (hξ_c a) (hlamInt a) (hξInt a)
  simp only [hibp, Finset.sum_sub_distrib]; ring

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  convert IntervalIntegrable.sum s hf using 1; ext t; simp

private lemma dotProduct_mulVec_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) : dotProduct x (A *ᵥ y) = dotProduct (Aᵀ *ᵥ x) y :=
  by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma continuous_jacobian_dot {r : Type*} [Fintype r] (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) : Continuous (fun p : (r → ℝ) × (r → ℝ) × (r → ℝ) ↦
      dotProduct p.1 (quadReducedDriftJacobian Ar Hr p.2.1 *ᵥ p.2.2)) := by
  simp only [dotProduct, Matrix.mulVec, quadReducedDriftJacobian_apply]
  exact continuous_finsetSum Finset.univ fun a _ ↦ ((continuous_apply a).comp continuous_fst).mul
    (continuous_finsetSum Finset.univ fun c _ ↦ (continuous_const.add
      (continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul
        ((continuous_apply b).comp (continuous_fst.comp continuous_snd)))).mul
      ((continuous_apply c).comp (continuous_snd.comp continuous_snd)))

private lemma continuous_quadTensor_dot {r : Type*} [Fintype r] (Hr : r → r → r → ℝ) :
    Continuous (fun p : (r → ℝ) × (r → ℝ) ↦ dotProduct p.1 (quadTensorContract Hr p.2)) := by
  simp only [dotProduct, quadTensorContract_apply]
  exact continuous_finsetSum Finset.univ fun a _ ↦ ((continuous_apply a).comp continuous_fst).mul
    (continuous_finsetSum Finset.univ fun b _ ↦ continuous_finsetSum Finset.univ fun c _ ↦
      (continuous_const.mul ((continuous_apply b).comp continuous_snd)).mul
        ((continuous_apply c).comp continuous_snd))

private lemma dotProduct_two_smul_adjoint_terminal {n r p : Type*} [Fintype n] [Fintype r]
    [Fintype p] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (C : Matrix p n ℝ) (e : p → ℝ) (v : r → ℝ) :
    dotProduct ((2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ (Cᵀ *ᵥ e)))) v =
      2 * dotProduct e (C *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ v)) := by
  have hinvT : ((Ψᵀ * Φ)⁻¹)ᵀ = (Φᵀ * Ψ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [smul_dotProduct, smul_eq_mul, dotProduct_mulVec_eq_transpose C, petrovGalerkinDecoder_def,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose Φ,
    dotProduct_mulVec_eq_transpose (Ψᵀ * Φ)⁻¹, hinvT]

private lemma hasDerivAt_residual_sq_curve {n p : Type*} [Fintype n] [Fintype p]
    {x : ℝ → n → ℝ} {dx : n → ℝ} {C : Matrix p n ℝ} {h : (n → ℝ) → (p → ℝ)} {y_i : p → ℝ}
    (hx : HasDerivAt x dx 0) (hh : HasFDerivAt h C.mulVecLin.toContinuousLinearMap (x 0)) :
    HasDerivAt (fun s : ℝ ↦ dotProduct (y_i - h (x s)) (y_i - h (x s)))
      (-2 * dotProduct (y_i - h (x 0)) (C *ᵥ dx)) 0 := by
  have hhx : HasDerivAt (fun s ↦ h (x s)) (C *ᵥ dx) 0 := (hh.comp_hasDerivAt 0 hx).congr_deriv rfl
  have hres : HasDerivAt (fun s ↦ y_i - h (x s)) (-(C *ᵥ dx)) 0 :=
    ((hasDerivAt_const 0 y_i).sub hhx).congr_deriv (zero_sub _)
  have hcoord := hasDerivAt_pi.mp hres
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hcoord k).mul (hcoord k)).congr_deriv ?_
  simp only [dotProduct, Pi.neg_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_quad_scalar (I₀ I₁ I₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ I₀ + s * I₁ - s ^ 2 * I₂) I₁ 0 := by
  convert (((hasDerivAt_id (0 : ℝ)).mul_const I₁).const_add I₀).sub
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const I₂) using 1
  · ext s; simp [sq]
  · simp

variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m] [Fintype p] [DecidableEq r]
  (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ)

/-- Exact first variation of `nitromLagrangian` with respect to `(zHat, zHatDot)` along `(ξ, ξDot)`
after integration by parts on `[t₀, times i]`. -/
theorem hasDerivAt_nitromLagrangian_zHat {N : ℕ} (C : Fin N → Matrix p n ℝ)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot ξ ξDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam lamDot : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) (htimes : ∀ i : Fin N, t₀ ≤ times i)
    (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i)))
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hzCont : ∀ i : Fin N, ContinuousOn zHat (Set.Icc t₀ (times i)))
    (hlam : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt (lam i) (lamDot i t) t)
    (hξ : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt ξ (ξDot t) t)
    (hlamInt : ∀ i : Fin N, ∀ a : r,
      IntervalIntegrable (fun t ↦ lamDot i t a) MeasureTheory.volume t₀ (times i))
    (hξInt : ∀ i : Fin N, ∀ a : r,
      IntervalIntegrable (fun t ↦ ξDot t a) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar Hr Br h y u x₀
        (zHat + s • ξ) (zHatDot + s • ξDot) times lam t₀)
      (∑ i : Fin N, (dotProduct (lam i (times i) - (2 : ℝ) •
          ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i))))) (ξ (times i)) -
        ∫ t in t₀..times i,
          dotProduct (lamDot i t + (quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam i t) (ξ t)))
      0 := by
  simp only [nitromLagrangian_def]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have huIcc : Set.uIcc t₀ (times i) = Set.Icc t₀ (times i) := Set.uIcc_of_le (htimes i)
  let x_i : ℝ → n → ℝ := fun s ↦ petrovGalerkinDecoder Φ Ψ *ᵥ ((zHat + s • ξ) (times i))
  have hx0 : x_i 0 = petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i) := by simp [x_i]
  have hdec : HasDerivAt x_i (petrovGalerkinDecoder Φ Ψ *ᵥ ξ (times i)) 0 :=
    (comp_hasDerivAt_line (ξ (times i))
      (petrovGalerkinDecoder Φ Ψ).mulVecLin.toContinuousLinearMap.hasFDerivAt).congr_deriv rfl
  have hcost_fn : (fun s : ℝ ↦ dotProduct (nitromResidual Φ Ψ h y (zHat + s • ξ) (times i))
        (nitromResidual Φ Ψ h y (zHat + s • ξ) (times i))) =
      fun s ↦ dotProduct (y (times i) - h (x_i s)) (y (times i) - h (x_i s)) := by
    ext s; simp only [nitromResidual_apply, nitromOutput_apply, x_i]
  have hcost_i : HasDerivAt
      (fun s : ℝ ↦ dotProduct (nitromResidual Φ Ψ h y (zHat + s • ξ) (times i))
        (nitromResidual Φ Ψ h y (zHat + s • ξ) (times i)))
      (-2 * dotProduct (nitromResidual Φ Ψ h y zHat (times i))
        (C i *ᵥ (petrovGalerkinDecoder Φ Ψ *ᵥ ξ (times i)))) 0 := by
    rw [hcost_fn]
    refine (hasDerivAt_residual_sq_curve (y_i := y (times i)) hdec (hx0.symm ▸ hh i)).congr_deriv ?_
    rw [hx0, nitromResidual_apply, nitromOutput_apply]
  have hlam_cont : ContinuousOn (lam i) (Set.uIcc t₀ (times i)) := by
    rw [huIcc]; exact fun t ht ↦ (hlam i t ht).continuousAt.continuousWithinAt
  have hξ_cont : ContinuousOn ξ (Set.uIcc t₀ (times i)) := by
    rw [huIcc]; exact fun t ht ↦ (hξ i t ht).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn zHat (Set.uIcc t₀ (times i)) := by rw [huIcc]; exact hzCont i
  have hint_ξDot : IntervalIntegrable (fun t ↦ dotProduct (lam i t) (ξDot t))
      MeasureTheory.volume t₀ (times i) :=
    intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      (hξInt i a).continuousOn_mul ((continuous_apply a).comp_continuousOn hlam_cont)
  have hint_Jξ : IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t))
      MeasureTheory.volume t₀ (times i) :=
    ContinuousOn.intervalIntegrable ((continuous_jacobian_dot Ar Hr).comp_continuousOn
      (hlam_cont.prodMk (hz_cont.prodMk hξ_cont)))
  have hint_quad : IntervalIntegrable (fun t ↦ dotProduct (lam i t) (quadTensorContract Hr (ξ t)))
      MeasureTheory.volume t₀ (times i) :=
    ContinuousOn.intervalIntegrable ((continuous_quadTensor_dot Hr).comp_continuousOn
      (hlam_cont.prodMk hξ_cont))
  have hint_lin : IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (ξDot t - quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t))
      MeasureTheory.volume t₀ (times i) := by
    simpa only [dotProduct_sub] using hint_ξDot.sub hint_Jξ
  let I₁ := ∫ t in t₀..times i,
    dotProduct (lam i t) (ξDot t - quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t)
  have hint_fn : (fun s : ℝ ↦ ∫ t in t₀..times i, dotProduct (lam i t)
        ((zHatDot + s • ξDot) t - quadReducedDrift Ar Hr Br ((zHat + s • ξ) t) (u t))) =
      fun s : ℝ ↦ (∫ t in t₀..times i,
          dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) +
        s * I₁ - s ^ 2 * ∫ t in t₀..times i, dotProduct (lam i t) (quadTensorContract Hr (ξ t)) :=
    funext fun s ↦ by
      have hpt (t : ℝ) : dotProduct (lam i t)
          ((zHatDot + s • ξDot) t - quadReducedDrift Ar Hr Br ((zHat + s • ξ) t) (u t)) =
          dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)) +
            s * dotProduct (lam i t) (ξDot t - quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t) -
            s ^ 2 * dotProduct (lam i t) (quadTensorContract Hr (ξ t)) := by
        simp only [Pi.add_apply, Pi.smul_apply, quadReducedDrift_add_smul_eq, dotProduct,
          Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub ((hzInt i).add (hint_lin.const_mul s))
          (hint_quad.const_mul (s ^ 2)),
        intervalIntegral.integral_add (hzInt i) (hint_lin.const_mul s),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_deriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in t₀..times i, dotProduct (lam i t)
        ((zHatDot + s • ξDot) t - quadReducedDrift Ar Hr Br ((zHat + s • ξ) t) (u t))) I₁ 0 := by
    rw [hint_fn]; exact hasDerivAt_quad_scalar _ I₁ _
  have hinit_fn : (fun s : ℝ ↦ dotProduct (lam i t₀) ((zHat + s • ξ) t₀ - Ψᵀ *ᵥ x₀)) =
      fun s ↦ dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀) + s * dotProduct (lam i t₀) (ξ t₀) := by
    ext s; simp only [Pi.add_apply, Pi.smul_apply]
    rw [show zHat t₀ + s • ξ t₀ - Ψᵀ *ᵥ x₀ = (zHat t₀ - Ψᵀ *ᵥ x₀) + s • ξ t₀ by abel,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hinit_deriv : HasDerivAt (fun s : ℝ ↦ dotProduct (lam i t₀) ((zHat + s • ξ) t₀ - Ψᵀ *ᵥ x₀))
      (dotProduct (lam i t₀) (ξ t₀)) 0 := by
    rw [hinit_fn]; exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
  refine ((hcost_i.fun_add hint_deriv).fun_add hinit_deriv).congr_deriv ?_
  have hibp := integral_dotProduct_deriv_add_init_eq (htimes i) (hlam i) (hξ i) (hlamInt i)
    (hξInt i)
  have hsplit1 : I₁ = (∫ t in t₀..times i, dotProduct (lam i t) (ξDot t)) -
      ∫ t in t₀..times i, dotProduct (lam i t) (quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t) :=
    (intervalIntegral.integral_congr fun t _ ↦ dotProduct_sub _ _ _).trans
      (intervalIntegral.integral_sub hint_ξDot hint_Jξ)
  have hint_lamDotξ : IntervalIntegrable (fun t ↦ dotProduct (lamDot i t) (ξ t))
      MeasureTheory.volume t₀ (times i) :=
    intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      (hlamInt i a).mul_continuousOn ((continuous_apply a).comp_continuousOn hξ_cont)
  have hsplit2 : (∫ t in t₀..times i,
      dotProduct (lamDot i t + (quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam i t) (ξ t)) =
      (∫ t in t₀..times i, dotProduct (lamDot i t) (ξ t)) +
        ∫ t in t₀..times i,
          dotProduct (lam i t) (quadReducedDriftJacobian Ar Hr (zHat t) *ᵥ ξ t) :=
    (intervalIntegral.integral_congr fun t _ ↦ by
        rw [add_dotProduct, ← dotProduct_mulVec_eq_transpose]).trans
      (intervalIntegral.integral_add hint_lamDotξ hint_Jξ)
  rw [sub_dotProduct, dotProduct_two_smul_adjoint_terminal, hsplit1, hsplit2]; linarith only [hibp]

/-- Stationarity of `nitromLagrangian` wrt `(zHat, zHatDot)` when `lam i` solves
`IsAdjointROMTrajectory` on `[t₀, times i]`. -/
theorem hasDerivAt_nitromLagrangian_zHat_eq_zero {N : ℕ} (C : Fin N → Matrix p n ℝ)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot ξ ξDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ)
    (htimes : ∀ i : Fin N, t₀ ≤ times i)
    (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i)))
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hzCont : ∀ i : Fin N, ContinuousOn zHat (Set.Icc t₀ (times i)))
    (hlam : ∀ i : Fin N, IsAdjointROMTrajectory Φ Ψ Ar Hr (C i) h y zHat (lam i) t₀ (times i))
    (hξ : ∀ i : Fin N, ∀ t ∈ Set.Icc t₀ (times i), HasDerivAt ξ (ξDot t) t)
    (hξInt : ∀ i : Fin N, ∀ a : r,
      IntervalIntegrable (fun t ↦ ξDot t a) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar Hr Br h y u x₀
      (zHat + s • ξ) (zHatDot + s • ξDot) times lam t₀) 0 0 := by
  let lamDot : Fin N → ℝ → r → ℝ :=
    fun i t ↦ -((quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam i t)
  have hlamInt : ∀ i : Fin N, ∀ a : r,
      IntervalIntegrable (fun t ↦ lamDot i t a) MeasureTheory.volume t₀ (times i) := fun i a ↦ by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (htimes i)]
    have hlam_cont : ContinuousOn (lam i) (Set.Icc t₀ (times i)) :=
      fun t ht ↦ ((hlam i).2 t ht).continuousAt.continuousWithinAt
    simp only [lamDot, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      quadReducedDriftJacobian_apply]
    exact (continuousOn_finsetSum Finset.univ fun c _ ↦
      (continuousOn_const.add (continuousOn_finsetSum Finset.univ fun b _ ↦
        continuousOn_const.mul ((continuous_apply b).comp_continuousOn (hzCont i)))).mul
        ((continuous_apply c).comp_continuousOn hlam_cont)).neg
  refine (hasDerivAt_nitromLagrangian_zHat Φ Ψ Ar Hr Br C h y u x₀ zHat zHatDot ξ ξDot times
    lam lamDot t₀ htimes hh hzInt hzCont (fun i ↦ (hlam i).2) hξ hlamInt hξInt).congr_deriv ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hint0 : (∫ t in t₀..times i,
      dotProduct (lamDot i t + (quadReducedDriftJacobian Ar Hr (zHat t))ᵀ *ᵥ lam i t) (ξ t)) = 0 :=
    by simp [lamDot]
  rw [(hlam i).1, sub_self, zero_dotProduct, hint0, sub_zero]

/-- For a single sample at `t₀` (`times 0 = t₀`), vanishing first variation of `nitromLagrangian`
along constant state perturbations uniquely recovers `lam 0 t₀`. -/
theorem eq_two_smul_of_forall_hasDerivAt_single_init_eq_zero (C : Fin 1 → Matrix p n ℝ)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
    (zHat zHatDot : ℝ → r → ℝ) (times : Fin 1 → ℝ) (lam : Fin 1 → ℝ → r → ℝ) (t₀ : ℝ)
    (ht0 : times 0 = t₀)
    (hh : HasFDerivAt h (C 0).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat t₀))
    (hopt : ∀ v : r → ℝ, HasDerivAt (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar Hr Br h y u x₀
      (zHat + s • (fun _ ↦ v)) zHatDot times lam t₀) 0 0) :
    lam 0 t₀ = (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ ((C 0)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat t₀))) := by
  let w := lam 0 t₀ -
    (2 : ℝ) • ((Φᵀ * Ψ)⁻¹ *ᵥ (Φᵀ *ᵥ ((C 0)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat t₀)))
  let x_0 : ℝ → n → ℝ := fun s ↦ petrovGalerkinDecoder Φ Ψ *ᵥ (zHat t₀ + s • w)
  have hx0 : x_0 0 = petrovGalerkinDecoder Φ Ψ *ᵥ zHat t₀ := by simp [x_0]
  have hdec : HasDerivAt x_0 (petrovGalerkinDecoder Φ Ψ *ᵥ w) 0 :=
    (comp_hasDerivAt_line w
      (petrovGalerkinDecoder Φ Ψ).mulVecLin.toContinuousLinearMap.hasFDerivAt).congr_deriv rfl
  have hcost := hasDerivAt_residual_sq_curve (y_i := y t₀) hdec (hx0.symm ▸ hh)
  have hinit : HasDerivAt (fun s : ℝ ↦ dotProduct (lam 0 t₀) (zHat t₀ + s • w - Ψᵀ *ᵥ x₀))
      (dotProduct (lam 0 t₀) w) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).mul_const (dotProduct (lam 0 t₀) w)).const_add
      (dotProduct (lam 0 t₀) (zHat t₀ - Ψᵀ *ᵥ x₀)) using 1
    · ext s; rw [show zHat t₀ + s • w - Ψᵀ *ᵥ x₀ = (zHat t₀ - Ψᵀ *ᵥ x₀) + s • w by abel,
        dotProduct_add, dotProduct_smul, smul_eq_mul, id_eq]
    · ring
  have hcalc : HasDerivAt (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar Hr Br h y u x₀
      (zHat + s • (fun _ ↦ w)) zHatDot times lam t₀) (dotProduct w w) 0 := by
    convert hcost.add hinit using 1
    · ext s; simp [nitromLagrangian_def, ht0, nitromResidual_apply, nitromOutput_apply, x_0]
    · rw [hx0]; simp only [w, nitromResidual_apply, nitromOutput_apply, sub_dotProduct,
        dotProduct_two_smul_adjoint_terminal]; ring
  have hsum0 : ∑ a : r, w a ^ 2 = 0 := by simpa only [dotProduct, sq] using hcalc.unique (hopt w)
  refine sub_eq_zero.mp (funext fun a ↦ sq_eq_zero_iff.mp ?_)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)

end IntegrationByPartsAndStationarity

/-! ### 3. Closed-Form Euclidean Gradient Operators and Geometric Identities -/

section GradientOperators

open Matrix

/-- Closed-form Euclidean gradient of `nitromLagrangian` with respect to `Φ`. -/
noncomputable def nitromGradPhi {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq n] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) : Matrix n r ℝ :=
  -((2 : ℝ) • ∑ i : Fin N, (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) *
    Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i)) (zHat (times i)) *
    (Φᵀ * Ψ)⁻¹)

/-- Definitional expansion of `nitromGradPhi`. -/
theorem nitromGradPhi_def {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq n]
    [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ) :
    nitromGradPhi Φ Ψ h y zHat times C = -((2 : ℝ) • ∑ i : Fin N, (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) *
      Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i)) (zHat (times i)) *
      (Φᵀ * Ψ)⁻¹) := by rfl

/-- Horizontal-space orthogonality: when `IsUnit (Ψᵀ * Φ)`, `Φᵀ * nitromGradPhi ... = 0`. -/
theorem transpose_mul_nitromGradPhi {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (C : Fin N → Matrix p n ℝ) : Φᵀ * nitromGradPhi Φ Ψ h y zHat times C = 0 := by
  have hMTdet : IsUnit (Φᵀ * Ψ).det := by
    rw [show Φᵀ * Ψ = (Ψᵀ * Φ)ᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
      Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hproj0 : Φᵀ * (1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc Φᵀ (Ψ * (Φᵀ * Ψ)⁻¹) Φᵀ,
      ← Matrix.mul_assoc Φᵀ Ψ (Φᵀ * Ψ)⁻¹, Matrix.mul_nonsing_inv _ hMTdet, Matrix.one_mul,
      sub_self]
  rw [nitromGradPhi_def, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_sum]
  suffices hsum : (∑ i : Fin N, Φᵀ * ((1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ) *
      Matrix.vecMulVec ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i)) (zHat (times i)) *
      (Φᵀ * Ψ)⁻¹)) = 0 by rw [hsum, smul_zero, neg_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hproj0, Matrix.zero_mul, Matrix.zero_mul]

section GradientOperatorsPsi

variable {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]

/-- Closed-form Euclidean gradient of `nitromLagrangian` with respect to `Ψ`. -/
noncomputable def nitromGradPsi (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (x₀ : n → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : Matrix n r ℝ :=
  ∑ i : Fin N, ((2 : ℝ) • Matrix.vecMulVec (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))
      ((petrovGalerkinDecoder Φ Ψ)ᵀ *ᵥ ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i))) -
    Matrix.vecMulVec x₀ (lam i t₀))

/-- Definitional expansion of `nitromGradPsi`. -/
theorem nitromGradPsi_def (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (x₀ : n → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀ =
      ∑ i : Fin N, ((2 : ℝ) • Matrix.vecMulVec (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))
          ((petrovGalerkinDecoder Φ Ψ)ᵀ *ᵥ ((C i)ᵀ *ᵥ nitromResidual Φ Ψ h y zHat (times i))) -
        Matrix.vecMulVec x₀ (lam i t₀)) := by rfl

/-- Explicit matrix-product representation of `nitromGradPsi` matching
$2 \Phi (\Psi^{\mathsf{T}} \Phi)^{-1} \hat{z}(t_i) e(t_i)^{\mathsf{T}} C(t_i) \Phi
(\Psi^{\mathsf{T}} \Phi)^{-1} - x_0 \lambda_i(t_0)^{\mathsf{T}}$. -/
theorem nitromGradPsi_eq_mul_form (Φ Ψ : Matrix n r ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (x₀ : n → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (C : Fin N → Matrix p n ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) :
    nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀ = ∑ i : Fin N,
      ((2 : ℝ) • (Φ * (Ψᵀ * Φ)⁻¹ * Matrix.replicateCol Unit (zHat (times i)) *
          Matrix.replicateRow Unit (nitromResidual Φ Ψ h y zHat (times i)) *
          C i * Φ * (Ψᵀ * Φ)⁻¹) - Matrix.vecMulVec x₀ (lam i t₀)) := by
  rw [nitromGradPsi_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; ext a b; rw [← petrovGalerkinDecoder_def]
  have hassoc : petrovGalerkinDecoder Φ Ψ * Matrix.replicateCol Unit (zHat (times i)) *
      Matrix.replicateRow Unit (nitromResidual Φ Ψ h y zHat (times i)) * C i * Φ * (Ψᵀ * Φ)⁻¹ =
      (petrovGalerkinDecoder Φ Ψ * Matrix.replicateCol Unit (zHat (times i))) *
        ((Matrix.replicateRow Unit (nitromResidual Φ Ψ h y zHat (times i)) * C i) *
          petrovGalerkinDecoder Φ Ψ) := by rw [petrovGalerkinDecoder_def]; simp [Matrix.mul_assoc]
  rw [hassoc]; simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end GradientOperatorsPsi

/-- Closed-form Euclidean gradient of `nitromLagrangian` with respect to `Ar`. -/
noncomputable def nitromGradAr {r : Type*} [Fintype r] (zHat : ℝ → r → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : Matrix r r ℝ :=
  -∑ i : Fin N, ∫ t in t₀..times i, Matrix.vecMulVec (lam i t) (zHat t)

/-- Definitional expansion of `nitromGradAr`. -/
theorem nitromGradAr_def {r : Type*} [Fintype r] (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : nitromGradAr zHat times lam t₀ =
      -∑ i : Fin N, ∫ t in t₀..times i, Matrix.vecMulVec (lam i t) (zHat t) := by rfl

/-- Closed-form Euclidean gradient of `nitromLagrangian` with respect to `Hr`. -/
noncomputable def nitromGradHr {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : r → r → r → ℝ :=
  fun a b c ↦ -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c

/-- Definitional expansion of `nitromGradHr`. -/
theorem nitromGradHr_def {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : nitromGradHr zHat times lam t₀ =
      fun a b c ↦ -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c := by rfl

@[simp, grind =] theorem nitromGradHr_apply {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) (a b c : r) :
    nitromGradHr zHat times lam t₀ a b c =
      -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c := by rfl

/-- Closed-form Euclidean gradient of `nitromLagrangian` with respect to `Br`. -/
noncomputable def nitromGradBr {r m : Type*} [Fintype r] [Fintype m] (u : ℝ → m → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : Matrix r m ℝ :=
  -∑ i : Fin N, ∫ t in t₀..times i, Matrix.vecMulVec (lam i t) (u t)

/-- Definitional expansion of `nitromGradBr`. -/
theorem nitromGradBr_def {r m : Type*} [Fintype r] [Fintype m] (u : ℝ → m → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : nitromGradBr u times lam t₀ =
      -∑ i : Fin N, ∫ t in t₀..times i, Matrix.vecMulVec (lam i t) (u t) := by rfl

/-- Closed-form Euclidean gradient of `nitromCubicLagrangian` with respect to `Kr`. -/
noncomputable def nitromGradKr {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : r → r → r → r → ℝ :=
  fun a b c d ↦ -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c * zHat t d

/-- Definitional expansion of `nitromGradKr`. -/
theorem nitromGradKr_def {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) : nitromGradKr zHat times lam t₀ =
      fun a b c d ↦
        -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c * zHat t d := by rfl

@[simp, grind =] theorem nitromGradKr_apply {r : Type*} (zHat : ℝ → r → ℝ) {N : ℕ}
    (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ) (a b c d : r) :
    nitromGradKr zHat times lam t₀ a b c d =
      -∑ i : Fin N, ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c * zHat t d := by rfl

end GradientOperators

end Papers.arxiv_2401_01290
