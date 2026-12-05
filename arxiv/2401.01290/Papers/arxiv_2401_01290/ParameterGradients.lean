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
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2401_01290.LagrangianGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# NiTROM Parameter-Block Fréchet and Directional Derivatives

This module formalizes the Appendix A matrix-inverse directional derivatives (`\eqref{890}`) and
the closed-form Fréchet and directional derivatives of the trajectory-constrained NiTROM Lagrangian
`nitromLagrangian` across all five parameter blocks (`Φ`, `Ψ`, `Ar`, `Hr`, `Br`) plus the
fourth-order cubic tensor `Kr` (`nitromCubicLagrangian`) from Section 2.3 (Proposition 2.1) and
Appendix A of `manuscript.tex` (`arXiv:2401.01290v1`, Padovan,
Vollmer, and Bodony) under standard Lean axioms.

## Main declarations

- **Euclidean inner-product functionals and matrix-inverse derivatives**:
  `matrixTraceInnerCLM`, `tensor3InnerCLM`, `tensor4InnerCLM`, `invTransposeMulRightCLM`,
  `invTransposeMulLeftCLM`, `hasFDerivAt_inv_transpose_mul_right`,
  `hasDerivAt_inv_transpose_mul_right`, `hasFDerivAt_inv_transpose_mul_left`,
  `hasDerivAt_inv_transpose_mul_left`, `hasDerivAt_petrovGalerkinDecoder_left`,
  `hasDerivAt_petrovGalerkinDecoder_right`.
- **Parameter-block Fréchet and directional derivatives**:
  `trace_nitromGradAr_mul`, `tensor3InnerCLM_nitromGradHr`, `trace_nitromGradBr_mul`,
  `hasFDerivAt_nitromLagrangian_phi`, `hasDerivAt_nitromLagrangian_phi`,
  `hasFDerivAt_nitromLagrangian_psi`, `hasDerivAt_nitromLagrangian_psi`,
  `hasFDerivAt_nitromLagrangian_ar`, `hasDerivAt_nitromLagrangian_ar`,
  `hasFDerivAt_nitromLagrangian_hr`, `hasDerivAt_nitromLagrangian_hr`,
  `hasFDerivAt_nitromLagrangian_br`, `hasDerivAt_nitromLagrangian_br`,
  `hasFDerivAt_nitromCubicLagrangian_kr`, `hasDerivAt_nitromCubicLagrangian_kr`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{prop:gradient}`, `\eqref{eq:grad_Phi}` (lines 298–326) and `\label{app:proof}`
    (lines 877–894).
  - See `Papers.«arxiv-2401.01290».GradientCounterexamples` and `README.md#formalization-notes` for
    the two transpose discrepancies in Proposition 2.1 (`nitromGradPhi` and `nitromGradPsi` carry
    the exact Fréchet/Riesz gradients proved here).
-/

public section
open scoped Matrix Matrix.Norms.Frobenius
namespace Papers.arxiv_2401_01290

/-! ### 1. Euclidean Inner Product Operators and Matrix-Inverse Directional Derivatives -/

section InnerProductsAndMatrixInverse
open Matrix

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x dx : E) :
    HasDerivAt (fun s : ℝ ↦ x + s • dx) dx 0 := by
  convert ((hasDerivAt_id (0 : ℝ)).smul_const dx).const_add x using 1 <;> simp
private lemma comp_hasDerivAt_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E} (dx : E)
    (hf : HasFDerivAt f f' x) : HasDerivAt (fun s : ℝ ↦ f (x + s • dx)) (f' dx) 0 := by
  have hpt : x + (0 : ℝ) • dx = x := by simp
  exact (hpt.symm ▸ hf).comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x dx)

/-- Continuous linear functional `Δ ↦ (Gᵀ * Δ).trace` for the Euclidean matrix inner product. -/
noncomputable def matrixTraceInnerCLM {α β : Type*} [Fintype α] [Fintype β] (G : Matrix α β ℝ) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  ({ toFun := fun Δ ↦ (Gᵀ * Δ).trace
     map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
     map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } :
    Matrix α β ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
theorem matrixTraceInnerCLM_def {α β : Type*} [Fintype α] [Fintype β] (G : Matrix α β ℝ) :
    (matrixTraceInnerCLM G : Matrix α β ℝ → ℝ) = fun Δ ↦ (Gᵀ * Δ).trace := by rfl
@[simp, grind =] theorem matrixTraceInnerCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (G Δ : Matrix α β ℝ) : matrixTraceInnerCLM G Δ = (Gᵀ * Δ).trace := by rfl

/-- Continuous linear functional for the Euclidean inner product with a third-order tensor. -/
noncomputable def tensor3InnerCLM {r : Type*} [Fintype r] (G : r → r → r → ℝ) :
    (r → r → r → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun Δ ↦ ∑ a : r, ∑ b : r, ∑ c : r, G a b c * Δ a b c
     map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := fun _ _ ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
       exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
         Finset.sum_congr rfl fun _ _ ↦ by ring } : (r → r → r → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
theorem tensor3InnerCLM_def {r : Type*} [Fintype r] (G : r → r → r → ℝ) :
    (tensor3InnerCLM G : (r → r → r → ℝ) → ℝ) =
      fun Δ ↦ ∑ a : r, ∑ b : r, ∑ c : r, G a b c * Δ a b c := by rfl
@[simp, grind =] theorem tensor3InnerCLM_apply {r : Type*} [Fintype r] (G Δ : r → r → r → ℝ) :
    tensor3InnerCLM G Δ = ∑ a : r, ∑ b : r, ∑ c : r, G a b c * Δ a b c := by rfl

/-- Continuous linear functional for the Euclidean inner product with a fourth-order tensor. -/
noncomputable def tensor4InnerCLM {r : Type*} [Fintype r] (G : r → r → r → r → ℝ) :
    (r → r → r → r → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun Δ ↦ ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, G a b c d * Δ a b c d
     map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
     map_smul' := fun _ _ ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
       exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
         Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring } :
    (r → r → r → r → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
theorem tensor4InnerCLM_def {r : Type*} [Fintype r] (G : r → r → r → r → ℝ) :
    (tensor4InnerCLM G : (r → r → r → r → ℝ) → ℝ) =
      fun Δ ↦ ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, G a b c d * Δ a b c d := by rfl
@[simp, grind =] theorem tensor4InnerCLM_apply {r : Type*} [Fintype r] (G Δ : r → r → r → r → ℝ) :
    tensor4InnerCLM G Δ = ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, G a b c d * Δ a b c d := by rfl

/-- Continuous linear map `ξ ↦ -(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹`. -/
noncomputable def invTransposeMulRightCLM {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) : Matrix n r ℝ →L[ℝ] Matrix r r ℝ :=
  ({ toFun := fun ξ ↦ -(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹
     map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
    Matrix n r ℝ →ₗ[ℝ] Matrix r r ℝ).toContinuousLinearMap
theorem invTransposeMulRightCLM_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) : (invTransposeMulRightCLM Φ Ψ : Matrix n r ℝ → Matrix r r ℝ) =
      fun ξ ↦ -(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹ := by rfl
@[simp, grind =] theorem invTransposeMulRightCLM_apply {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ Ψ ξ : Matrix n r ℝ) :
    invTransposeMulRightCLM Φ Ψ ξ = -(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹ := by rfl

/-- Continuous linear map `η ↦ -(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹`. -/
noncomputable def invTransposeMulLeftCLM {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) : Matrix n r ℝ →L[ℝ] Matrix r r ℝ :=
  ({ toFun := fun η ↦ -(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹
     map_add' := fun _ _ ↦ by
       rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
     map_smul' := fun _ _ ↦ by
       rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
         RingHom.id_apply] } : Matrix n r ℝ →ₗ[ℝ] Matrix r r ℝ).toContinuousLinearMap
theorem invTransposeMulLeftCLM_def {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (Φ Ψ : Matrix n r ℝ) : (invTransposeMulLeftCLM Φ Ψ : Matrix n r ℝ → Matrix r r ℝ) =
      fun η ↦ -(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹ := by rfl
@[simp, grind =] theorem invTransposeMulLeftCLM_apply {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] (Φ Ψ η : Matrix n r ℝ) :
    invTransposeMulLeftCLM Φ Ψ η = -(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹ := by rfl

private lemma hasFDerivAt_matrix_inv {r : Type*} [Fintype r] [DecidableEq r] {B : Matrix r r ℝ}
    (hB : IsUnit B) : HasFDerivAt (fun X : Matrix r r ℝ ↦ X⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix r r ℝ) B⁻¹ B⁻¹) B := by
  let u : (Matrix r r ℝ)ˣ := hB.unit
  have hu_val : (↑u : Matrix r r ℝ) = B := IsUnit.unit_spec hB
  have hu_inv : (↑u⁻¹ : Matrix r r ℝ) = B⁻¹ := by
    rw [← Ring.inverse_unit u, hu_val, Matrix.nonsing_inv_eq_ringInverse]
  rw [show (fun X : Matrix r r ℝ ↦ X⁻¹) = Ring.inverse from
    funext Matrix.nonsing_inv_eq_ringInverse]
  have hraw := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu_val, hu_inv] at hraw; exact hraw

/-- Fréchet derivative of `Φ' ↦ (Ψᵀ * Φ')⁻¹` at `Φ` when `IsUnit (Ψᵀ * Φ)` (`manuscript.tex`,
line 890). -/
theorem hasFDerivAt_inv_transpose_mul_right {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    HasFDerivAt (fun Φ' : Matrix n r ℝ ↦ (Ψᵀ * Φ')⁻¹) (invTransposeMulRightCLM Φ Ψ) Φ := by
  let L : Matrix n r ℝ →L[ℝ] Matrix r r ℝ :=
    ({ toFun := fun ξ ↦ Ψᵀ * ξ
       map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
       map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, RingHom.id_apply] } :
      Matrix n r ℝ →ₗ[ℝ] Matrix r r ℝ).toContinuousLinearMap
  refine ((hasFDerivAt_matrix_inv hM).comp Φ L.hasFDerivAt).congr_fderiv
    (DFunLike.ext _ _ fun ξ ↦ ?_)
  change -((Ψᵀ * Φ)⁻¹ * (Ψᵀ * ξ) * (Ψᵀ * Φ)⁻¹) = -(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
/-- Directional derivative of `(Ψᵀ * (Φ + s • ξ))⁻¹` at `s = 0` (`manuscript.tex`, line 890). -/
theorem hasDerivAt_inv_transpose_mul_right {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (ξ : Matrix n r ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Ψᵀ * (Φ + s • ξ))⁻¹) (-(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹) 0 :=
  comp_hasDerivAt_line ξ (hasFDerivAt_inv_transpose_mul_right hM)

/-- Fréchet derivative of `Ψ' ↦ (Ψ'ᵀ * Φ)⁻¹` at `Ψ` when `IsUnit (Ψᵀ * Φ)`. -/
theorem hasFDerivAt_inv_transpose_mul_left {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    HasFDerivAt (fun Ψ' : Matrix n r ℝ ↦ (Ψ'ᵀ * Φ)⁻¹) (invTransposeMulLeftCLM Φ Ψ) Ψ := by
  let L : Matrix n r ℝ →L[ℝ] Matrix r r ℝ :=
    ({ toFun := fun η ↦ ηᵀ * Φ
       map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mul]
       map_smul' := fun _ _ ↦ by rw [Matrix.transpose_smul, Matrix.smul_mul, RingHom.id_apply] } :
      Matrix n r ℝ →ₗ[ℝ] Matrix r r ℝ).toContinuousLinearMap
  refine ((hasFDerivAt_matrix_inv hM).comp Ψ L.hasFDerivAt).congr_fderiv
    (DFunLike.ext _ _ fun η ↦ ?_)
  change -((Ψᵀ * Φ)⁻¹ * (ηᵀ * Φ) * (Ψᵀ * Φ)⁻¹) = -(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
/-- Directional derivative of `((Ψ + s • η)ᵀ * Φ)⁻¹` at `s = 0`. -/
theorem hasDerivAt_inv_transpose_mul_left {n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (η : Matrix n r ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Ψ + s • η)ᵀ * Φ)⁻¹) (-(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹) 0 :=
  comp_hasDerivAt_line η (hasFDerivAt_inv_transpose_mul_left hM)

private noncomputable def matrixEntryCLM {α β : Type*} [Fintype α] [Fintype β] (a : α) (b : β) :
    Matrix α β ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix α β ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
@[simp] private lemma matrixEntryCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (a : α) (b : β) (M : Matrix α β ℝ) : matrixEntryCLM a b M = M a b := rfl
private noncomputable def matrixUnflattenCLM (α β : Type*) [Fintype α] [Fintype β] :
    (α × β → ℝ) →L[ℝ] Matrix α β ℝ :=
  ({ toFun := fun p ↦ Matrix.of fun a b ↦ p (a, b)
     map_add' := fun _ _ ↦ by ext a b; rfl
     map_smul' := fun _ _ ↦ by ext a b; rfl } :
    (α × β → ℝ) →ₗ[ℝ] Matrix α β ℝ).toContinuousLinearMap
@[simp] private lemma matrixUnflattenCLM_apply {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (a : α) (b : β) : matrixUnflattenCLM α β p a b = p (a, b) := rfl

private lemma hasFDerivAt_matrix_mul_sq {E n r : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite n] [Fintype r] {f : E → Matrix n r ℝ} {f' : E →L[ℝ] Matrix n r ℝ}
    {g : E → Matrix r r ℝ} {g' : E →L[ℝ] Matrix r r ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (L : E →L[ℝ] Matrix n r ℝ) (hL : ∀ dx, L dx = f' dx * g x + f x * g' dx) :
    HasFDerivAt (fun y ↦ f y * g y) L x := by
  have : Fintype n := Fintype.ofFinite n
  have hpi : HasFDerivAt (fun y (p : n × r) ↦ ∑ k : r, f y p.1 k * g y k p.2)
      (ContinuousLinearMap.pi fun p : n × r ↦ ∑ k : r,
        (g x k p.2 • (matrixEntryCLM p.1 k).comp f' +
          f x p.1 k • (matrixEntryCLM k p.2).comp g')) x := by
    rw [hasFDerivAt_pi]; intro p
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((matrixEntryCLM p.1 k).hasFDerivAt.comp x hf).mul
        ((matrixEntryCLM k p.2).hasFDerivAt.comp x hg)).congr_fderiv
      (DFunLike.ext _ _ fun dx ↦ ?_)
    simp only [sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change f x p.1 k * g' dx k p.2 + g x k p.2 * f' dx p.1 k =
      g x k p.2 * f' dx p.1 k + f x p.1 k * g' dx k p.2; ring
  have hfn : (fun y ↦ f y * g y) =
      fun y ↦ matrixUnflattenCLM n r (fun p : n × r ↦ ∑ k : r, f y p.1 k * g y k p.2) := by
    ext y a b; rfl
  rw [hfn]; refine ((matrixUnflattenCLM n r).hasFDerivAt.comp x hpi).congr_fderiv
    (DFunLike.ext _ _ fun dx ↦ ?_)
  have hval : ((matrixUnflattenCLM n r).comp (ContinuousLinearMap.pi fun p : n × r ↦ ∑ k : r,
      (g x k p.2 • (matrixEntryCLM p.1 k).comp f' +
        f x p.1 k • (matrixEntryCLM k p.2).comp g'))) dx = f' dx * g x + f x * g' dx := by
    ext a b
    have hsum : (∑ k : r, (g x k b • (matrixEntryCLM a k).comp f' +
        f x a k • (matrixEntryCLM k b).comp g')) dx =
        ∑ k : r, (g x k b * f' dx a k + f x a k * g' dx k b) := by
      simp only [sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ rfl
    exact hsum.trans (by
      simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  exact hval.trans (hL dx).symm

private lemma hasFDerivAt_petrovGalerkinDecoder_left {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    HasFDerivAt (fun Φ' ↦ petrovGalerkinDecoder Φ' Ψ)
      (({ toFun := fun ξ ↦ ξ * (Ψᵀ * Φ)⁻¹ - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹
          map_add' := fun _ _ ↦ by simp only [Matrix.add_mul, Matrix.mul_add]; abel
          map_smul' := fun _ _ ↦ by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, RingHom.id_apply] } :
        Matrix n r ℝ →ₗ[ℝ] Matrix n r ℝ).toContinuousLinearMap) Φ := by
  have hf : HasFDerivAt (fun Φ' : Matrix n r ℝ ↦ Φ') (ContinuousLinearMap.id ℝ _) Φ :=
    hasFDerivAt_id Φ
  have hg : HasFDerivAt (fun Φ' : Matrix n r ℝ ↦ (Ψᵀ * Φ')⁻¹) (invTransposeMulRightCLM Φ Ψ) Φ :=
    hasFDerivAt_inv_transpose_mul_right hM
  rw [show (fun Φ' ↦ petrovGalerkinDecoder Φ' Ψ) = fun Φ' ↦ Φ' * (Ψᵀ * Φ')⁻¹ from
    funext fun Φ' ↦ petrovGalerkinDecoder_def Φ' Ψ]
  refine hasFDerivAt_matrix_mul_sq hf hg _ fun ξ ↦ ?_
  change ξ * (Ψᵀ * Φ)⁻¹ - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹ =
    ξ * (Ψᵀ * Φ)⁻¹ + Φ * (-(Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹)
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]

private lemma hasFDerivAt_petrovGalerkinDecoder_right {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) :
    HasFDerivAt (fun Ψ' ↦ petrovGalerkinDecoder Φ Ψ')
      (({ toFun := fun η ↦ -Φ * (Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹
          map_add' := fun _ _ ↦ by simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun _ _ ↦ by
            simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
              RingHom.id_apply] } :
        Matrix n r ℝ →ₗ[ℝ] Matrix n r ℝ).toContinuousLinearMap) Ψ := by
  have hf : HasFDerivAt (fun _ : Matrix n r ℝ ↦ Φ) (0 : Matrix n r ℝ →L[ℝ] Matrix n r ℝ) Ψ :=
    hasFDerivAt_const Φ Ψ
  have hg : HasFDerivAt (fun Ψ' : Matrix n r ℝ ↦ (Ψ'ᵀ * Φ)⁻¹) (invTransposeMulLeftCLM Φ Ψ) Ψ :=
    hasFDerivAt_inv_transpose_mul_left hM
  rw [show (fun Ψ' ↦ petrovGalerkinDecoder Φ Ψ') = fun Ψ' ↦ Φ * (Ψ'ᵀ * Φ)⁻¹ from
    funext fun Ψ' ↦ petrovGalerkinDecoder_def Φ Ψ']
  refine hasFDerivAt_matrix_mul_sq hf hg _ fun η ↦ ?_
  change -Φ * (Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹ =
    (0 : Matrix n r ℝ) * (Ψᵀ * Φ)⁻¹ + Φ * (-(Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹)
  simp only [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Directional derivative of `petrovGalerkinDecoder` with respect to `Φ` along `ξ`. -/
theorem hasDerivAt_petrovGalerkinDecoder_left {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (ξ : Matrix n r ℝ) :
    HasDerivAt (fun s : ℝ ↦ petrovGalerkinDecoder (Φ + s • ξ) Ψ)
      (ξ * (Ψᵀ * Φ)⁻¹ - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹) 0 :=
  comp_hasDerivAt_line ξ (hasFDerivAt_petrovGalerkinDecoder_left hM)

/-- Directional derivative of `petrovGalerkinDecoder` with respect to `Ψ` along `η`. -/
theorem hasDerivAt_petrovGalerkinDecoder_right {n r : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (η : Matrix n r ℝ) :
    HasDerivAt (fun s : ℝ ↦ petrovGalerkinDecoder Φ (Ψ + s • η))
      (-Φ * (Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹) 0 :=
  comp_hasDerivAt_line η (hasFDerivAt_petrovGalerkinDecoder_right hM)

end InnerProductsAndMatrixInverse

/-! ### 2. Fréchet and Directional Derivatives of All Parameter Blocks -/

section BlockGradients
open Matrix

private lemma dotProduct_mulVec_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : α → ℝ) (y : β → ℝ) : dotProduct x (A *ᵥ y) = dotProduct (Aᵀ *ᵥ x) y :=
  by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma trace_transpose_vecMulVec_mul {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (q : β → ℝ) (Δ : Matrix α β ℝ) :
    ((Matrix.vecMulVec w q)ᵀ * Δ).trace = dotProduct w (Δ *ᵥ q) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mul_vecMulVec_mul_transpose {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (v : γ → ℝ) (z : δ → ℝ) (B : Matrix β δ ℝ) :
    A * Matrix.vecMulVec v z * Bᵀ = Matrix.vecMulVec (A *ᵥ v) (B *ᵥ z) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_residual_sq {E n p : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [Fintype p] {g : E → n → ℝ} {g' : E →L[ℝ] (n → ℝ)} {x₀ : E} {C : Matrix p n ℝ}
    {h : (n → ℝ) → (p → ℝ)} {y_i : p → ℝ} (hg : HasFDerivAt g g' x₀)
    (hh : HasFDerivAt h C.mulVecLin.toContinuousLinearMap (g x₀)) :
    HasFDerivAt (fun x ↦ dotProduct (y_i - h (g x)) (y_i - h (g x)))
      (({ toFun := fun v ↦ -2 * dotProduct (y_i - h (g x₀)) (C *ᵥ v)
          map_add' := fun _ _ ↦ by rw [Matrix.mulVec_add, dotProduct_add]; ring
          map_smul' := fun _ _ ↦ by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring } :
        (n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap.comp g') x₀ := by
  have hres := (hasFDerivAt_const y_i x₀).fun_sub (hh.comp x₀ hg)
  have hcoord := fun k : p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : p ↦ ℝ) k).hasFDerivAt.comp x₀ hres
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hcoord k).mul (hcoord k)).congr_fderiv
    (DFunLike.ext _ _ fun dx ↦ ?_)
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    zero_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Function.comp_apply, Pi.sub_apply,
    Pi.zero_apply, dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_of_sub_eq_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {L : E →L[ℝ] ℝ} {x : E} (h : ∀ y, f y - f x = L (y - x)) :
    HasFDerivAt f L x := by
  have hfn : f = fun y ↦ (f x - L x) + L y := funext fun y ↦ by
    have hy := h y; rw [map_sub] at hy; linarith
  rw [hfn]; exact L.hasFDerivAt.const_add _

private lemma intervalIntegrable_finsetSum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  convert IntervalIntegrable.sum s hf using 1; ext t; simp

private lemma integral_vecMulVec_apply {α β : Type*} [Fintype α] [Fintype β]
    {v : ℝ → α → ℝ} {w : ℝ → β → ℝ} {t₀ tᵢ : ℝ}
    (hint : ∀ a : α, ∀ b : β,
      IntervalIntegrable (fun t ↦ v t a * w t b) MeasureTheory.volume t₀ tᵢ)
    (a : α) (b : β) :
    (∫ t in t₀..tᵢ, Matrix.vecMulVec (v t) (w t)) a b = ∫ t in t₀..tᵢ, v t a * w t b := by
  classical
  have hpi : IntervalIntegrable (fun t (p : α × β) ↦ v t p.1 * w t p.2)
      MeasureTheory.volume t₀ tᵢ := by
    have heq : (fun t (p : α × β) ↦ v t p.1 * w t p.2) =
        fun t ↦ ∑ p : α × β, (v t p.1 * w t p.2) • Pi.single p (1 : ℝ) := by
      ext t p; simp [Pi.single_apply]
    rw [heq]
    exact intervalIntegrable_finsetSum Finset.univ fun p _ ↦
      (hint p.1 p.2).smul_continuousOn continuousOn_const
  have hmat : (∫ t in t₀..tᵢ, Matrix.vecMulVec (v t) (w t)) =
      matrixUnflattenCLM α β (∫ x in t₀..tᵢ, fun p : α × β ↦ v x p.1 * w x p.2) :=
    (matrixUnflattenCLM α β).intervalIntegral_comp_comm hpi
  exact (congrFun (congrFun hmat a) b).trans
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α × β ↦ ℝ)
      (a, b)).intervalIntegral_comp_comm hpi).symm

private lemma trace_neg_sum_integral_vecMulVec {α β : Type*} [Fintype α] [Fintype β] {N : ℕ}
    {v : Fin N → ℝ → α → ℝ} {w : ℝ → β → ℝ} {times : Fin N → ℝ} {t₀ : ℝ}
    (hint : ∀ i : Fin N, ∀ a : α, ∀ b : β,
      IntervalIntegrable (fun t ↦ v i t a * w t b) MeasureTheory.volume t₀ (times i))
    (Δ : Matrix α β ℝ) :
    ((-∑ i : Fin N, ∫ t in t₀..times i, Matrix.vecMulVec (v i t) (w t))ᵀ * Δ).trace =
      -∑ i : Fin N, ∫ t in t₀..times i, dotProduct (v i t) (Δ *ᵥ w t) := by
  rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.transpose_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    integral_vecMulVec_apply (hint i)]
  have h1 (b : β) : (∑ a : α, (∫ t in t₀..times i, v i t a * w t b) * Δ a b) =
      ∫ t in t₀..times i, ∑ a : α, v i t a * Δ a b * w t b := by
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum fun a _ ↦ (hint i a b).mul_const (Δ a b)]
    exact intervalIntegral.integral_congr fun t _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [h1]
  rw [← intervalIntegral.integral_finsetSum fun b _ ↦ intervalIntegrable_finsetSum Finset.univ
    fun a _ ↦ by
      have heq : (fun t ↦ v i t a * Δ a b * w t b) = fun t ↦ (v i t a * w t b) * Δ a b :=
        funext fun _ ↦ by ring
      rw [heq]; exact (hint i a b).mul_const (Δ a b)]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean trace inner product of `nitromGradAr` against a perturbation `Δ`. -/
theorem trace_nitromGradAr_mul {r : Type*} [Fintype r] {N : ℕ} {zHat : ℝ → r → ℝ}
    {times : Fin N → ℝ} {lam : Fin N → ℝ → r → ℝ} {t₀ : ℝ}
    (hint : ∀ i : Fin N, ∀ a b : r,
      IntervalIntegrable (fun t ↦ lam i t a * zHat t b) MeasureTheory.volume t₀ (times i))
    (Δ : Matrix r r ℝ) :
    ((nitromGradAr zHat times lam t₀)ᵀ * Δ).trace =
      -∑ i : Fin N, ∫ t in t₀..times i, dotProduct (lam i t) (Δ *ᵥ zHat t) := by
  rw [nitromGradAr_def]; exact trace_neg_sum_integral_vecMulVec hint Δ

/-- Euclidean trace inner product of `nitromGradBr` against a perturbation `Δ`. -/
theorem trace_nitromGradBr_mul {r m : Type*} [Fintype r] [Fintype m] {N : ℕ} {u : ℝ → m → ℝ}
    {times : Fin N → ℝ} {lam : Fin N → ℝ → r → ℝ} {t₀ : ℝ}
    (hint : ∀ i : Fin N, ∀ a : r, ∀ b : m,
      IntervalIntegrable (fun t ↦ lam i t a * u t b) MeasureTheory.volume t₀ (times i))
    (Δ : Matrix r m ℝ) :
    ((nitromGradBr u times lam t₀)ᵀ * Δ).trace =
      -∑ i : Fin N, ∫ t in t₀..times i, dotProduct (lam i t) (Δ *ᵥ u t) := by
  rw [nitromGradBr_def]; exact trace_neg_sum_integral_vecMulVec hint Δ

/-- Euclidean third-order tensor inner product of `nitromGradHr` against a perturbation `Δ`. -/
theorem tensor3InnerCLM_nitromGradHr {r : Type*} [Fintype r] {N : ℕ} {zHat : ℝ → r → ℝ}
    {times : Fin N → ℝ} {lam : Fin N → ℝ → r → ℝ} {t₀ : ℝ}
    (hint : ∀ i : Fin N, ∀ a b c : r, IntervalIntegrable
      (fun t ↦ lam i t a * zHat t b * zHat t c) MeasureTheory.volume t₀ (times i))
    (Δ : r → r → r → ℝ) :
    tensor3InnerCLM (nitromGradHr zHat times lam t₀) Δ =
      -∑ i : Fin N, ∫ t in t₀..times i, dotProduct (lam i t) (quadTensorContract Δ (zHat t)) := by
  simp only [tensor3InnerCLM_apply, nitromGradHr_apply, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, ← intervalIntegral.integral_mul_const]
  congr 1
  let f (a b c : r) (i : Fin N) : ℝ :=
    ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c * Δ a b c
  have hcomm : (∑ a : r, ∑ b : r, ∑ c : r, ∑ i : Fin N, f a b c i) =
      ∑ i : Fin N, ∑ a : r, ∑ b : r, ∑ c : r, f a b c i := by
    calc (∑ a : r, ∑ b : r, ∑ c : r, ∑ i : Fin N, f a b c i)
        = ∑ a : r, ∑ b : r, ∑ i : Fin N, ∑ c : r, f a b c i :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ a : r, ∑ i : Fin N, ∑ b : r, ∑ c : r, f a b c i :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ a : r, ∑ b : r, ∑ c : r, f a b c i := Finset.sum_comm
  rw [hcomm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  have h3 (a b c : r) := (hint i a b c).mul_const (Δ a b c)
  have hc1 (a b : r) := (intervalIntegral.integral_finsetSum (s := Finset.univ)
    fun c _ ↦ h3 a b c).symm
  have hb1 (a : r) := (intervalIntegral.integral_finsetSum (s := Finset.univ) fun b _ ↦
    intervalIntegrable_finsetSum Finset.univ fun c _ ↦ h3 a b c).symm
  simp_rw [hc1, hb1]
  rw [← intervalIntegral.integral_finsetSum fun a _ ↦
    intervalIntegrable_finsetSum Finset.univ fun b _ ↦
      intervalIntegrable_finsetSum Finset.univ fun c _ ↦ h3 a b c]
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simp only [dotProduct, quadTensorContract_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of `nitromLagrangian` with respect to `Φ` at `Φ` (`IsUnit (Ψᵀ * Φ)`). -/
theorem hasFDerivAt_nitromLagrangian_phi {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) {N : ℕ}
    (C : Fin N → Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ)
    (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) :
    HasFDerivAt
      (fun Φ' ↦ nitromLagrangian Φ' Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (matrixTraceInnerCLM (nitromGradPhi Φ Ψ h y zHat times C)) Φ := by
  let evalVec (z : r → ℝ) : Matrix n r ℝ →L[ℝ] (n → ℝ) :=
    ({ toFun := fun M ↦ M *ᵥ z
       map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
       map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, RingHom.id_apply] } :
      Matrix n r ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
  have hfn : (fun Φ' ↦ nitromLagrangian Φ' Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀) =
      fun Φ' ↦ ∑ i : Fin N,
        (dotProduct (y (times i) - h (petrovGalerkinDecoder Φ' Ψ *ᵥ zHat (times i)))
            (y (times i) - h (petrovGalerkinDecoder Φ' Ψ *ᵥ zHat (times i))) +
          ((∫ t in t₀..times i,
              dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) +
            dotProduct (lam i t₀) (zHat t₀ - Ψᵀ *ᵥ x₀))) := by
    ext Φ'; rw [nitromLagrangian_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [nitromResidual_apply, nitromOutput_apply, add_assoc]
  rw [hfn]
  refine (HasFDerivAt.fun_sum fun i _ ↦ (hasFDerivAt_residual_sq
    ((evalVec (zHat (times i))).hasFDerivAt.comp Φ (hasFDerivAt_petrovGalerkinDecoder_left hM))
    (hh i)).add_const _).congr_fderiv (DFunLike.ext _ _ fun ξ ↦ ?_)
  simp only [sum_apply]
  change (∑ i : Fin N, -2 * dotProduct
      (y (times i) - h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i)))
      (C i *ᵥ ((ξ * (Ψᵀ * Φ)⁻¹ - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹) *ᵥ zHat (times i)))) =
    ((nitromGradPhi Φ Ψ h y zHat times C)ᵀ * ξ).trace
  have hinvT : ((Ψᵀ * Φ)⁻¹)ᵀ = (Φᵀ * Ψ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [nitromGradPhi_def, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.trace_neg, Matrix.trace_smul, Matrix.transpose_sum, Matrix.sum_mul,
    Matrix.trace_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hinvT, mul_vecMulVec_mul_transpose, trace_transpose_vecMulVec_mul, nitromResidual_apply,
    nitromOutput_apply, dotProduct_mulVec_eq_transpose (C i)]
  have hsub : (ξ * (Ψᵀ * Φ)⁻¹ - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ * ξ * (Ψᵀ * Φ)⁻¹) *ᵥ zHat (times i) =
      (1 - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ) *ᵥ (ξ *ᵥ ((Ψᵀ * Φ)⁻¹ *ᵥ zHat (times i))) := by
    simp only [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hprojT : (1 - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ)ᵀ = 1 - Ψ * (Φᵀ * Ψ)⁻¹ * Φᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinvT, Matrix.mul_assoc]
  rw [hsub, dotProduct_mulVec_eq_transpose (1 - Φ * (Ψᵀ * Φ)⁻¹ * Ψᵀ), hprojT, hinvT]; ring

/-- Directional derivative of `nitromLagrangian` wrt `Φ` along `ξ`. -/
theorem hasDerivAt_nitromLagrangian_phi {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq n] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) {N : ℕ}
    (C : Fin N → Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ)
    (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) (ξ : Matrix n r ℝ) (hh : ∀ i : Fin N, HasFDerivAt h
      (C i).mulVecLin.toContinuousLinearMap (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) :
    HasDerivAt
      (fun s : ℝ ↦ nitromLagrangian (Φ + s • ξ) Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (((nitromGradPhi Φ Ψ h y zHat times C)ᵀ * ξ).trace) 0 :=
  comp_hasDerivAt_line ξ
    (hasFDerivAt_nitromLagrangian_phi hM Ar Hr Br C h y u x₀ zHat zHatDot times lam t₀ hh)

/-- Fréchet derivative of `nitromLagrangian` with respect to `Ψ` at `Ψ` (`IsUnit (Ψᵀ * Φ)`). -/
theorem hasFDerivAt_nitromLagrangian_psi {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) {N : ℕ}
    (C : Fin N → Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ)
    (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) (hh : ∀ i : Fin N, HasFDerivAt h (C i).mulVecLin.toContinuousLinearMap
      (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) :
    HasFDerivAt
      (fun Ψ' ↦ nitromLagrangian Φ Ψ' Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (matrixTraceInnerCLM (nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)) Ψ := by
  let evalVec (z : r → ℝ) : Matrix n r ℝ →L[ℝ] (n → ℝ) :=
    ({ toFun := fun M ↦ M *ᵥ z
       map_add' := fun _ _ ↦ Matrix.add_mulVec _ _ _
       map_smul' := fun _ _ ↦ by rw [Matrix.smul_mulVec, RingHom.id_apply] } :
      Matrix n r ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
  let initCLM (i : Fin N) : Matrix n r ℝ →L[ℝ] ℝ :=
    ({ toFun := fun η ↦ -dotProduct (lam i t₀) (ηᵀ *ᵥ x₀)
       map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, Matrix.add_mulVec, dotProduct_add]; ring
       map_smul' := fun _ _ ↦ by
         rw [Matrix.transpose_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
           RingHom.id_apply]; ring } : Matrix n r ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hinit (i : Fin N) : HasFDerivAt
      (fun Ψ' : Matrix n r ℝ ↦ dotProduct (lam i t₀) (zHat t₀ - Ψ'ᵀ *ᵥ x₀)) (initCLM i) Ψ := by
    have hfn_i : (fun Ψ' : Matrix n r ℝ ↦ dotProduct (lam i t₀) (zHat t₀ - Ψ'ᵀ *ᵥ x₀)) =
        fun Ψ' ↦ dotProduct (lam i t₀) (zHat t₀) + initCLM i Ψ' := by
      ext Ψ'; change dotProduct (lam i t₀) (zHat t₀ - Ψ'ᵀ *ᵥ x₀) =
        dotProduct (lam i t₀) (zHat t₀) + -dotProduct (lam i t₀) (Ψ'ᵀ *ᵥ x₀)
      rw [dotProduct_sub]; ring
    rw [hfn_i]; exact (initCLM i).hasFDerivAt.const_add _
  have hfn : (fun Ψ' ↦ nitromLagrangian Φ Ψ' Ar Hr Br h y u x₀ zHat zHatDot times lam t₀) =
      fun Ψ' ↦ ∑ i : Fin N,
        ((dotProduct (y (times i) - h (petrovGalerkinDecoder Φ Ψ' *ᵥ zHat (times i)))
            (y (times i) - h (petrovGalerkinDecoder Φ Ψ' *ᵥ zHat (times i))) +
          (∫ t in t₀..times i,
            dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))) +
          dotProduct (lam i t₀) (zHat t₀ - Ψ'ᵀ *ᵥ x₀)) := by
    ext Ψ'; rw [nitromLagrangian_def]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [nitromResidual_apply, nitromOutput_apply]
  rw [hfn]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ((hasFDerivAt_residual_sq
    ((evalVec (zHat (times i))).hasFDerivAt.comp Ψ (hasFDerivAt_petrovGalerkinDecoder_right hM))
    (hh i)).add_const _).fun_add (hinit i)).congr_fderiv (DFunLike.ext _ _ fun η ↦ ?_)
  simp only [sum_apply]
  change (∑ i : Fin N, (-2 * dotProduct
      (y (times i) - h (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i)))
      (C i *ᵥ ((-Φ * (Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹) *ᵥ zHat (times i))) +
      -dotProduct (lam i t₀) (ηᵀ *ᵥ x₀))) =
    ((nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)ᵀ * η).trace
  rw [nitromGradPsi_def, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_transpose_vecMulVec_mul,
    trace_transpose_vecMulVec_mul, nitromResidual_apply, nitromOutput_apply]
  have hdec_η : -Φ * (Ψᵀ * Φ)⁻¹ * ηᵀ * Φ * (Ψᵀ * Φ)⁻¹ =
      -(petrovGalerkinDecoder Φ Ψ * ηᵀ * petrovGalerkinDecoder Φ Ψ) := by
    rw [petrovGalerkinDecoder_def]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  rw [hdec_η, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose (C i),
    dotProduct_mulVec_eq_transpose (petrovGalerkinDecoder Φ Ψ),
    dotProduct_mulVec_eq_transpose ηᵀ, Matrix.transpose_transpose,
    dotProduct_comm (η *ᵥ _), dotProduct_mulVec_eq_transpose η x₀,
    dotProduct_comm (ηᵀ *ᵥ x₀)]; ring

/-- Directional derivative of `nitromLagrangian` wrt `Ψ` along `η`. -/
theorem hasDerivAt_nitromLagrangian_psi {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq r] {Φ Ψ : Matrix n r ℝ} (hM : IsUnit (Ψᵀ * Φ))
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) {N : ℕ}
    (C : Fin N → Matrix p n ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ)
    (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ)
    (t₀ : ℝ) (η : Matrix n r ℝ) (hh : ∀ i : Fin N, HasFDerivAt h
      (C i).mulVecLin.toContinuousLinearMap (petrovGalerkinDecoder Φ Ψ *ᵥ zHat (times i))) :
    HasDerivAt
      (fun s : ℝ ↦ nitromLagrangian Φ (Ψ + s • η) Ar Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (((nitromGradPsi Φ Ψ h y x₀ zHat times C lam t₀)ᵀ * η).trace) 0 :=
  comp_hasDerivAt_line η
    (hasFDerivAt_nitromLagrangian_psi hM Ar Hr Br C h y u x₀ zHat zHatDot times lam t₀ hh)

section AffineBlocks
variable {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m] [Fintype p] [DecidableEq r]
  (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ)
  (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (u : ℝ → m → ℝ) (x₀ : n → ℝ)
  (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ)

/-- Fréchet derivative of `nitromLagrangian` with respect to `Ar`. -/
theorem hasFDerivAt_nitromLagrangian_ar
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzInt : ∀ i : Fin N, ∀ a b : r,
      IntervalIntegrable (fun t ↦ lam i t a * zHat t b) MeasureTheory.volume t₀ (times i)) :
    HasFDerivAt (fun Ar' ↦ nitromLagrangian Φ Ψ Ar' Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (matrixTraceInnerCLM (nitromGradAr zHat times lam t₀)) Ar := by
  refine hasFDerivAt_of_sub_eq_clm fun Ar' ↦ ?_
  change _ - _ = ((nitromGradAr zHat times lam t₀)ᵀ * (Ar' - Ar)).trace
  rw [trace_nitromGradAr_mul hlamzInt (Ar' - Ar),
    nitromLagrangian_def, nitromLagrangian_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_Δ : IntervalIntegrable (fun t ↦ dotProduct (lam i t) ((Ar' - Ar) *ᵥ zHat t))
      MeasureTheory.volume t₀ (times i) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      intervalIntegrable_finsetSum Finset.univ fun b _ ↦ by
        have heq : (fun t ↦ lam i t a * ((Ar' - Ar) a b * zHat t b)) =
            fun t ↦ (lam i t a * zHat t b) * (Ar' - Ar) a b := funext fun _ ↦ by ring
        rw [heq]; exact (hlamzInt i a b).mul_const _
  have hsub : (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar' Hr Br (zHat t) (u t))) =
      (∫ t in t₀..times i,
        dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) -
        ∫ t in t₀..times i, dotProduct (lam i t) ((Ar' - Ar) *ᵥ zHat t) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral.integral_sub (hzInt i) hint_Δ)
    rw [← dotProduct_sub]; congr 1; ext a; simp [quadReducedDrift_apply, Matrix.sub_mulVec]; ring
  rw [hsub]; ring

/-- Directional derivative of `nitromLagrangian` wrt `Ar` along `ΔA`. -/
theorem hasDerivAt_nitromLagrangian_ar (ΔA : Matrix r r ℝ)
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzInt : ∀ i : Fin N, ∀ a b : r,
      IntervalIntegrable (fun t ↦ lam i t a * zHat t b) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt
      (fun s : ℝ ↦ nitromLagrangian Φ Ψ (Ar + s • ΔA) Hr Br h y u x₀ zHat zHatDot times lam t₀)
      (((nitromGradAr zHat times lam t₀)ᵀ * ΔA).trace) 0 :=
  comp_hasDerivAt_line ΔA
    (hasFDerivAt_nitromLagrangian_ar Φ Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀ hzInt hlamzInt)

/-- Fréchet derivative of `nitromLagrangian` with respect to `Hr`. -/
theorem hasFDerivAt_nitromLagrangian_hr
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzzInt : ∀ i : Fin N, ∀ a b c : r, IntervalIntegrable
      (fun t ↦ lam i t a * zHat t b * zHat t c) MeasureTheory.volume t₀ (times i)) :
    HasFDerivAt (fun Hr' ↦ nitromLagrangian Φ Ψ Ar Hr' Br h y u x₀ zHat zHatDot times lam t₀)
      (tensor3InnerCLM (nitromGradHr zHat times lam t₀)) Hr := by
  refine hasFDerivAt_of_sub_eq_clm fun Hr' ↦ ?_
  rw [tensor3InnerCLM_nitromGradHr hlamzzInt (Hr' - Hr), nitromLagrangian_def, nitromLagrangian_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_Δ : IntervalIntegrable (fun t ↦ dotProduct (lam i t)
      (quadTensorContract (Hr' - Hr) (zHat t))) MeasureTheory.volume t₀ (times i) := by
    simp only [dotProduct, quadTensorContract_apply, Finset.mul_sum]
    exact intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      intervalIntegrable_finsetSum Finset.univ fun b _ ↦
        intervalIntegrable_finsetSum Finset.univ fun c _ ↦ by
          have heq : (fun t ↦ lam i t a * ((Hr' - Hr) a b c * zHat t b * zHat t c)) =
              fun t ↦ (lam i t a * zHat t b * zHat t c) * (Hr' - Hr) a b c :=
            funext fun _ ↦ by ring
          rw [heq]; exact (hlamzzInt i a b c).mul_const _
  have hsub : (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr' Br (zHat t) (u t))) =
      (∫ t in t₀..times i,
        dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) -
        ∫ t in t₀..times i, dotProduct (lam i t) (quadTensorContract (Hr' - Hr) (zHat t)) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral.integral_sub (hzInt i) hint_Δ)
    rw [← dotProduct_sub]; congr 1; ext a
    simp only [Pi.sub_apply, quadReducedDrift_apply, quadTensorContract_apply]
    have hq : (∑ b : r, ∑ c : r, Hr' a b c * zHat t b * zHat t c) -
        (∑ b : r, ∑ c : r, Hr a b c * zHat t b * zHat t c) =
        ∑ b : r, ∑ c : r, (Hr' a b c - Hr a b c) * zHat t b * zHat t c := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hsub]; ring

/-- Directional derivative of `nitromLagrangian` wrt `Hr` along `ΔH`. -/
theorem hasDerivAt_nitromLagrangian_hr (ΔH : r → r → r → ℝ)
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzzInt : ∀ i : Fin N, ∀ a b c : r, IntervalIntegrable
      (fun t ↦ lam i t a * zHat t b * zHat t c) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt
      (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar (Hr + s • ΔH) Br h y u x₀ zHat zHatDot times lam t₀)
      (∑ a : r, ∑ b : r, ∑ c : r, nitromGradHr zHat times lam t₀ a b c * ΔH a b c) 0 :=
  comp_hasDerivAt_line ΔH (hasFDerivAt_nitromLagrangian_hr Φ Ψ Ar Hr Br h y u x₀ zHat zHatDot times
    lam t₀ hzInt hlamzzInt)

/-- Fréchet derivative of `nitromLagrangian` with respect to `Br`. -/
theorem hasFDerivAt_nitromLagrangian_br
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamuInt : ∀ i : Fin N, ∀ a : r, ∀ b : m,
      IntervalIntegrable (fun t ↦ lam i t a * u t b) MeasureTheory.volume t₀ (times i)) :
    HasFDerivAt (fun Br' ↦ nitromLagrangian Φ Ψ Ar Hr Br' h y u x₀ zHat zHatDot times lam t₀)
      (matrixTraceInnerCLM (nitromGradBr u times lam t₀)) Br := by
  refine hasFDerivAt_of_sub_eq_clm fun Br' ↦ ?_
  change _ - _ = ((nitromGradBr u times lam t₀)ᵀ * (Br' - Br)).trace
  rw [trace_nitromGradBr_mul hlamuInt (Br' - Br),
    nitromLagrangian_def, nitromLagrangian_def, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_Δ : IntervalIntegrable (fun t ↦ dotProduct (lam i t) ((Br' - Br) *ᵥ u t))
      MeasureTheory.volume t₀ (times i) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      intervalIntegrable_finsetSum Finset.univ fun b _ ↦ by
        have heq : (fun t ↦ lam i t a * ((Br' - Br) a b * u t b)) =
            fun t ↦ (lam i t a * u t b) * (Br' - Br) a b := funext fun _ ↦ by ring
        rw [heq]; exact (hlamuInt i a b).mul_const _
  have hsub : (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br' (zHat t) (u t))) =
      (∫ t in t₀..times i,
        dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t))) -
        ∫ t in t₀..times i, dotProduct (lam i t) ((Br' - Br) *ᵥ u t) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral.integral_sub (hzInt i) hint_Δ)
    rw [← dotProduct_sub]; congr 1; ext a; simp [quadReducedDrift_apply, Matrix.sub_mulVec]; ring
  rw [hsub]; ring

/-- Directional derivative of `nitromLagrangian` wrt `Br` along `ΔB`. -/
theorem hasDerivAt_nitromLagrangian_br (ΔB : Matrix r m ℝ)
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - quadReducedDrift Ar Hr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamuInt : ∀ i : Fin N, ∀ a : r, ∀ b : m,
      IntervalIntegrable (fun t ↦ lam i t a * u t b) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt
      (fun s : ℝ ↦ nitromLagrangian Φ Ψ Ar Hr (Br + s • ΔB) h y u x₀ zHat zHatDot times lam t₀)
      (((nitromGradBr u times lam t₀)ᵀ * ΔB).trace) 0 :=
  comp_hasDerivAt_line ΔB
    (hasFDerivAt_nitromLagrangian_br Φ Ψ Ar Hr Br h y u x₀ zHat zHatDot times lam t₀ hzInt hlamuInt)

end AffineBlocks

/-- Fréchet derivative of `nitromCubicLagrangian` with respect to the cubic tensor `Kr`. -/
theorem hasFDerivAt_nitromCubicLagrangian_kr {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ)
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzzzInt : ∀ i : Fin N, ∀ a b c d : r, IntervalIntegrable
      (fun t ↦ lam i t a * zHat t b * zHat t c * zHat t d) MeasureTheory.volume t₀ (times i)) :
    HasFDerivAt
      (fun Kr' ↦ nitromCubicLagrangian Φ Ψ Ar Kr' Br h y u x₀ zHat zHatDot times lam t₀)
      (tensor4InnerCLM (nitromGradKr zHat times lam t₀)) Kr := by
  refine hasFDerivAt_of_sub_eq_clm fun Kr' ↦ ?_
  have hlin : tensor4InnerCLM (nitromGradKr zHat times lam t₀) (Kr' - Kr) =
      -∑ i : Fin N, ∫ t in t₀..times i,
        dotProduct (lam i t) (cubicTensorContract (Kr' - Kr) (zHat t)) := by
    simp only [tensor4InnerCLM_apply, nitromGradKr_apply, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul, ← intervalIntegral.integral_mul_const]
    congr 1
    let f (a b c d : r) (i : Fin N) : ℝ :=
      ∫ t in t₀..times i, lam i t a * zHat t b * zHat t c * zHat t d * (Kr' - Kr) a b c d
    have hcomm : (∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, ∑ i : Fin N, f a b c d i) =
        ∑ i : Fin N, ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, f a b c d i := by
      calc (∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, ∑ i : Fin N, f a b c d i)
          = ∑ a : r, ∑ b : r, ∑ c : r, ∑ i : Fin N, ∑ d : r, f a b c d i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : r, ∑ b : r, ∑ i : Fin N, ∑ c : r, ∑ d : r, f a b c d i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : r, ∑ i : Fin N, ∑ b : r, ∑ c : r, ∑ d : r, f a b c d i :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, f a b c d i := Finset.sum_comm
    rw [hcomm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    have h4 (a b c d : r) := (hlamzzzInt i a b c d).mul_const ((Kr' - Kr) a b c d)
    have hd1 (a b c : r) := (intervalIntegral.integral_finsetSum (s := Finset.univ)
      fun d _ ↦ h4 a b c d).symm
    have hc1 (a b : r) := (intervalIntegral.integral_finsetSum (s := Finset.univ) fun c _ ↦
      intervalIntegrable_finsetSum Finset.univ fun d _ ↦ h4 a b c d).symm
    have hb1 (a : r) := (intervalIntegral.integral_finsetSum (s := Finset.univ) fun b _ ↦
      intervalIntegrable_finsetSum Finset.univ fun c _ ↦
        intervalIntegrable_finsetSum Finset.univ fun d _ ↦ h4 a b c d).symm
    simp_rw [hd1, hc1, hb1]
    rw [← intervalIntegral.integral_finsetSum fun a _ ↦
      intervalIntegrable_finsetSum Finset.univ fun b _ ↦
        intervalIntegrable_finsetSum Finset.univ fun c _ ↦
          intervalIntegrable_finsetSum Finset.univ fun d _ ↦ h4 a b c d]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [dotProduct, cubicTensorContract_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, nitromCubicLagrangian_def, nitromCubicLagrangian_def, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_Δ : IntervalIntegrable (fun t ↦ dotProduct (lam i t)
      (cubicTensorContract (Kr' - Kr) (zHat t))) MeasureTheory.volume t₀ (times i) := by
    simp only [dotProduct, cubicTensorContract_apply, Finset.mul_sum]
    exact intervalIntegrable_finsetSum Finset.univ fun a _ ↦
      intervalIntegrable_finsetSum Finset.univ fun b _ ↦
        intervalIntegrable_finsetSum Finset.univ fun c _ ↦
          intervalIntegrable_finsetSum Finset.univ fun d _ ↦ by
            have heq : (fun t ↦ lam i t a *
                ((Kr' - Kr) a b c d * zHat t b * zHat t c * zHat t d)) =
                fun t ↦ (lam i t a * zHat t b * zHat t c * zHat t d) * (Kr' - Kr) a b c d :=
              funext fun _ ↦ by ring
            rw [heq]; exact (hlamzzzInt i a b c d).mul_const _
  have hsub : (∫ t in t₀..times i,
      dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr' Br (zHat t) (u t))) =
      (∫ t in t₀..times i,
        dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr Br (zHat t) (u t))) -
        ∫ t in t₀..times i, dotProduct (lam i t) (cubicTensorContract (Kr' - Kr) (zHat t)) := by
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans
      (intervalIntegral.integral_sub (hzInt i) hint_Δ)
    rw [← dotProduct_sub]; congr 1; ext a
    simp only [Pi.sub_apply, cubicReducedDrift_apply, cubicTensorContract_apply]
    have hc : (∑ b : r, ∑ c : r, ∑ d : r, Kr' a b c d * zHat t b * zHat t c * zHat t d) -
        (∑ b : r, ∑ c : r, ∑ d : r, Kr a b c d * zHat t b * zHat t c * zHat t d) =
        ∑ b : r, ∑ c : r, ∑ d : r,
          (Kr' a b c d - Kr a b c d) * zHat t b * zHat t c * zHat t d := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hsub]; ring

/-- Directional derivative of `nitromCubicLagrangian` wrt `Kr` along `ΔK`. -/
theorem hasDerivAt_nitromCubicLagrangian_kr {n r m p : Type*} [Fintype n] [Fintype r] [Fintype m]
    [Fintype p] [DecidableEq r] (Φ Ψ : Matrix n r ℝ) (Ar : Matrix r r ℝ)
    (Kr ΔK : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ)
    (u : ℝ → m → ℝ) (x₀ : n → ℝ) (zHat zHatDot : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (lam : Fin N → ℝ → r → ℝ) (t₀ : ℝ)
    (hzInt : ∀ i : Fin N, IntervalIntegrable
      (fun t ↦ dotProduct (lam i t) (zHatDot t - cubicReducedDrift Ar Kr Br (zHat t) (u t)))
      MeasureTheory.volume t₀ (times i))
    (hlamzzzInt : ∀ i : Fin N, ∀ a b c d : r, IntervalIntegrable
      (fun t ↦ lam i t a * zHat t b * zHat t c * zHat t d) MeasureTheory.volume t₀ (times i)) :
    HasDerivAt
      (fun s : ℝ ↦ nitromCubicLagrangian Φ Ψ Ar (Kr + s • ΔK) Br h y u x₀ zHat zHatDot times lam t₀)
      (∑ a : r, ∑ b : r, ∑ c : r, ∑ d : r, nitromGradKr zHat times lam t₀ a b c d * ΔK a b c d) 0 :=
  comp_hasDerivAt_line ΔK (hasFDerivAt_nitromCubicLagrangian_kr Φ Ψ Ar Kr Br h y u x₀ zHat zHatDot
    times lam t₀ hzInt hlamzzzInt)

end BlockGradients
end Papers.arxiv_2401_01290
