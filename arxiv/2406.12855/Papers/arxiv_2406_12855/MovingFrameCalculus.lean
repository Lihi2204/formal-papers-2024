module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Clifford Coordinate Calculus and Cartan Moving Frame Equations

This module formalizes the coordinate partial derivative calculus on $Cl_{1,9}$ and the first half
of Section 2.2 of Shou-Jyun Zou (2024):
- Coordinate partial derivative calculus (`partialCl`, `DifferentiableClAt`) on $Cl_{1,9}$.
- Orthonormality of the spinor-deformed frame $\mathbf{e}_I = \tilde{\psi}\hat{e}_I\psi$.
- Reversal skew-symmetry of the Killing bivector $\Omega_\alpha$ and preservation of
  $\tilde{\psi}\psi = 1$.
- Clifford commutator identities
  $[\hat{e}_I, \Omega_\alpha] = \sum_J \omega_{\alpha I}{}^J \hat{e}_J$ and the theorem that a
  solution $\psi$ to the Killing spin field equation $\partial_\alpha \psi = \Omega_\alpha \psi$
  generates a Cartan moving frame.

## Main declarations

- `differentiableClAt_const`, `differentiableClAt_add`, `differentiableClAt_smul`,
  `differentiableClAt_mul`, `differentiableClAt_reverse`: differentiability rules for Clifford
  multivector fields.
- `partialCl_const`, `partialCl_add`, `partialCl_smul`, `partialCl_mul`, `partialCl_reverse`,
  `partialCl_iota`: coordinate partial derivative calculus in $Cl_{1,9}$.
- `deformedFrame_orthonormal`: orthonormality $\mathbf{e}_I \cdot \mathbf{e}_J = \eta_{IJ}$ of
  the deformed frame.
- `reverse_killingBivector`, `partialCl_reverse_mul_self_eq_zero`: skew-reversal of $\Omega_\alpha$
  and conservation of $\tilde{\psi}\psi$.
- `eHat_comm_killingBivector`, `deformedFrame_satisfies_movingFrame_eq`: spin field solutions to
  the Killing spin field equation satisfy Cartan's moving frame equations.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 2.1 (`eq:moving_frame_equation`) and Section 2.2 (`eq:killing_spin_field_equation`
  through the moving frame equation derivation), `arXiv:2406.12855v1`.

## Formalization notes

None in the results of Sections 2.1 and 2.2 formalized here.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### Coordinate Partial Derivative Calculus on `Cl19` -/

/-- Constant Clifford multivector fields are differentiable everywhere. -/
theorem differentiableClAt_const (c : Cl19) (x : Fin 4 → ℝ) : DifferentiableClAt (fun _ ↦ c) x := by
  rw [differentiableClAt_iff]; exact differentiableAt_const _

/-- The coordinate partial derivative of a constant Clifford multivector field vanishes. -/
theorem partialCl_const (alpha : Fin 4) (c : Cl19) (x : Fin 4 → ℝ) :
    partialCl alpha (fun _ ↦ c) x = 0 := by
  rw [partialCl_def, fderiv_const_apply (multivectorCoords c)]; simp

/-- Sum of two differentiable Clifford multivector fields is differentiable. -/
theorem differentiableClAt_add {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    DifferentiableClAt (fun y ↦ ψ₁ y + ψ₂ y) x := by
  rw [differentiableClAt_iff] at h₁ h₂ ⊢; simpa only [map_add] using h₁.fun_add h₂

/-- Coordinate partial derivative is additive. -/
theorem partialCl_add (alpha : Fin 4) {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    partialCl alpha (fun y ↦ ψ₁ y + ψ₂ y) x = partialCl alpha ψ₁ x + partialCl alpha ψ₂ x := by
  rw [differentiableClAt_iff] at h₁ h₂; rw [partialCl_def, partialCl_def, partialCl_def]
  simp only [map_add, fderiv_fun_add h₁ h₂, add_apply]

/-- Difference of two differentiable Clifford multivector fields is differentiable. -/
theorem differentiableClAt_sub {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    DifferentiableClAt (fun y ↦ ψ₁ y - ψ₂ y) x := by
  rw [differentiableClAt_iff] at h₁ h₂ ⊢; simpa only [map_sub] using h₁.fun_sub h₂

/-- Coordinate partial derivative distributes over subtraction. -/
theorem partialCl_sub (alpha : Fin 4) {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    partialCl alpha (fun y ↦ ψ₁ y - ψ₂ y) x = partialCl alpha ψ₁ x - partialCl alpha ψ₂ x := by
  rw [differentiableClAt_iff] at h₁ h₂; rw [partialCl_def, partialCl_def, partialCl_def]
  simp only [map_sub, fderiv_fun_sub h₁ h₂, sub_apply]

/-- Scalar product of a differentiable scalar function and a differentiable Clifford field is
differentiable. -/
theorem differentiableClAt_smul {c : (Fin 4 → ℝ) → ℝ} {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hψ : DifferentiableClAt ψ x) :
    DifferentiableClAt (fun y ↦ c y • ψ y) x := by
  rw [differentiableClAt_iff] at hψ ⊢; simpa only [map_smul] using hc.fun_smul hψ

/-- Leibniz rule for scalar multiplication of a Clifford multivector field. -/
theorem partialCl_smul (alpha : Fin 4) {c : (Fin 4 → ℝ) → ℝ} {ψ : (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (hc : DifferentiableAt ℝ c x) (hψ : DifferentiableClAt ψ x) :
    partialCl alpha (fun y ↦ c y • ψ y) x =
      c x • partialCl alpha ψ x + fderiv ℝ c x (Pi.single alpha 1) • ψ x := by
  rw [differentiableClAt_iff] at hψ; rw [partialCl_def, partialCl_def]
  simp only [map_smul, fderiv_fun_smul hc hψ]; simp [add_comm]

/-- A finite sum of differentiable Clifford multivector fields is differentiable. -/
theorem differentiableClAt_sum {ι : Type*} (s : Finset ι) {ψ : ι → (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (h : ∀ i ∈ s, DifferentiableClAt (ψ i) x) :
    DifferentiableClAt (fun y ↦ ∑ i ∈ s, ψ i y) x := by
  rw [differentiableClAt_iff]; simp only [map_sum]
  exact DifferentiableAt.fun_sum fun i hi ↦ (differentiableClAt_iff (ψ i) x).mp (h i hi)

/-- Coordinate partial derivative commutes with finite sums. -/
theorem partialCl_sum (alpha : Fin 4) {ι : Type*} (s : Finset ι) {ψ : ι → (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (h : ∀ i ∈ s, DifferentiableClAt (ψ i) x) :
    partialCl alpha (fun y ↦ ∑ i ∈ s, ψ i y) x = ∑ i ∈ s, partialCl alpha (ψ i) x := by
  rw [partialCl_def]
  simp only [map_sum, fderiv_fun_sum fun i hi ↦ (differentiableClAt_iff (ψ i) x).mp (h i hi),
    sum_apply, partialCl_def]

private noncomputable def coordLinear (L : Cl19 →ₗ[ℝ] Cl19) :
    (Finset (Fin 10) → ℝ) →L[ℝ] (Finset (Fin 10) → ℝ) :=
  (multivectorCoords.toLinearMap.comp
    (L.comp multivectorCoords.symm.toLinearMap)).toContinuousLinearMap

/-- Composition of a differentiable Clifford field with an $\mathbb{R}$-linear endomorphism of
$Cl_{1,9}$ is differentiable. -/
theorem differentiableClAt_linearMap (L : Cl19 →ₗ[ℝ] Cl19) {ψ : (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (hψ : DifferentiableClAt ψ x) : DifferentiableClAt (fun y ↦ L (ψ y)) x := by
  rw [differentiableClAt_iff] at hψ ⊢
  have hfun : (fun y ↦ multivectorCoords (L (ψ y))) =
      (coordLinear L) ∘ (fun y ↦ multivectorCoords (ψ y)) := by ext y; simp [coordLinear]
  rw [hfun]; exact (coordLinear L).differentiableAt.comp x hψ

/-- Coordinate partial derivative commutes with any $\mathbb{R}$-linear endomorphism of
$Cl_{1,9}$. -/
theorem partialCl_linearMap (alpha : Fin 4) (L : Cl19 →ₗ[ℝ] Cl19) {ψ : (Fin 4 → ℝ) → Cl19}
    {x : Fin 4 → ℝ} (hψ : DifferentiableClAt ψ x) :
    partialCl alpha (fun y ↦ L (ψ y)) x = L (partialCl alpha ψ x) := by
  rw [differentiableClAt_iff] at hψ; rw [partialCl_def, partialCl_def]
  have hfun : (fun y ↦ multivectorCoords (L (ψ y))) =
      (coordLinear L) ∘ (fun y ↦ multivectorCoords (ψ y)) := by ext y; simp [coordLinear]
  rw [hfun, fderiv_comp x (coordLinear L).differentiableAt hψ, ContinuousLinearMap.fderiv]
  simp [coordLinear]

/-- Reversal of a differentiable Clifford multivector field is differentiable. -/
theorem differentiableClAt_reverse {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hψ : DifferentiableClAt ψ x) : DifferentiableClAt (fun y ↦ reverse (ψ y)) x :=
  differentiableClAt_linearMap reverse hψ

/-- Coordinate partial derivative commutes with Clifford reversal:
$\partial_\alpha(\tilde{\psi}) = \widetilde{\partial_\alpha\psi}$. -/
theorem partialCl_reverse (alpha : Fin 4) {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hψ : DifferentiableClAt ψ x) :
    partialCl alpha (fun y ↦ reverse (ψ y)) x = reverse (partialCl alpha ψ x) :=
  partialCl_linearMap alpha reverse hψ

private noncomputable def coordMulBilinear :
    (Finset (Fin 10) → ℝ) →L[ℝ] (Finset (Fin 10) → ℝ) →L[ℝ] (Finset (Fin 10) → ℝ) :=
  let M : (Finset (Fin 10) → ℝ) →ₗ[ℝ] (Finset (Fin 10) → ℝ) →ₗ[ℝ] (Finset (Fin 10) → ℝ) :=
    { toFun := fun a ↦
        { toFun := fun b ↦ multivectorCoords (multivectorCoords.symm a * multivectorCoords.symm b)
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp }
  (LinearMap.toContinuousLinearMap.toLinearMap.comp M).toContinuousLinearMap

/-- Clifford product of two differentiable Clifford multivector fields is differentiable. -/
theorem differentiableClAt_mul {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    DifferentiableClAt (fun y ↦ ψ₁ y * ψ₂ y) x := by
  rw [differentiableClAt_iff] at h₁ h₂ ⊢
  have hfun : (fun y ↦ multivectorCoords (ψ₁ y * ψ₂ y)) =
      (fun y ↦ coordMulBilinear (multivectorCoords (ψ₁ y)) (multivectorCoords (ψ₂ y))) := by
    ext y; simp [coordMulBilinear]
  rw [hfun]
  exact (coordMulBilinear.hasFDerivAt_of_bilinear h₁.hasFDerivAt h₂.hasFDerivAt).differentiableAt

/-- Leibniz rule for the Clifford product of two multivector fields:
$\partial_\alpha(\psi_1\psi_2) = (\partial_\alpha\psi_1)\psi_2 + \psi_1(\partial_\alpha\psi_2)$. -/
theorem partialCl_mul (alpha : Fin 4) {ψ₁ ψ₂ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (h₁ : DifferentiableClAt ψ₁ x) (h₂ : DifferentiableClAt ψ₂ x) :
    partialCl alpha (fun y ↦ ψ₁ y * ψ₂ y) x =
      partialCl alpha ψ₁ x * ψ₂ x + ψ₁ x * partialCl alpha ψ₂ x := by
  rw [differentiableClAt_iff] at h₁ h₂; rw [partialCl_def, partialCl_def, partialCl_def]
  have hfun : (fun y ↦ multivectorCoords (ψ₁ y * ψ₂ y)) =
      (fun y ↦ coordMulBilinear (multivectorCoords (ψ₁ y)) (multivectorCoords (ψ₂ y))) := by
    ext y; simp [coordMulBilinear]
  rw [hfun, coordMulBilinear.fderiv_of_bilinear h₁ h₂]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    map_add]
  have hR : multivectorCoords.symm (((ContinuousLinearMap.compL ℝ (Fin 4 → ℝ)
      (Finset (Fin 10) → ℝ) (Finset (Fin 10) → ℝ))
      (coordMulBilinear (multivectorCoords (ψ₁ x)))
      (fderiv ℝ (fun y ↦ multivectorCoords (ψ₂ y)) x)) (Pi.single alpha 1)) =
      ψ₁ x * multivectorCoords.symm
        (fderiv ℝ (fun y ↦ multivectorCoords (ψ₂ y)) x (Pi.single alpha 1)) :=
    multivectorCoords.injective (by simp [coordMulBilinear])
  have hL : multivectorCoords.symm (coordMulBilinear
      (fderiv ℝ (fun y ↦ multivectorCoords (ψ₁ y)) x (Pi.single alpha 1))
      (multivectorCoords (ψ₂ x))) =
      multivectorCoords.symm
        (fderiv ℝ (fun y ↦ multivectorCoords (ψ₁ y)) x (Pi.single alpha 1)) * ψ₂ x :=
    multivectorCoords.injective (by simp [coordMulBilinear])
  rw [hR, hL, add_comm]

private noncomputable def coordIota : (Fin 10 → ℝ) →L[ℝ] (Finset (Fin 10) → ℝ) :=
  (multivectorCoords.toLinearMap.comp (ι minkowskiForm)).toContinuousLinearMap

private noncomputable def iotaInvMin : Cl19 →ₗ[ℝ] (Fin 10 → ℝ) :=
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ιInv minkowskiForm

private theorem iotaInvMin_iota (v : Fin 10 → ℝ) : iotaInvMin (ι minkowskiForm v) = v := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact ιInv_ι minkowskiForm v

private noncomputable def iotaInvCoord : (Finset (Fin 10) → ℝ) →L[ℝ] (Fin 10 → ℝ) :=
  (iotaInvMin.comp multivectorCoords.symm.toLinearMap).toContinuousLinearMap

/-- A differentiable vector field in $\mathbb{R}^{1,9}$ embeds as a differentiable Clifford
1-vector field. -/
theorem differentiableClAt_iota {v : (Fin 4 → ℝ) → (Fin 10 → ℝ)} {x : Fin 4 → ℝ}
    (hv : DifferentiableAt ℝ v x) : DifferentiableClAt (fun y ↦ ι minkowskiForm (v y)) x := by
  rw [differentiableClAt_iff]
  have hfun : (fun y ↦ multivectorCoords (ι minkowskiForm (v y))) = coordIota ∘ v := by
    ext y; simp [coordIota]
  rw [hfun]; exact coordIota.differentiableAt.comp x hv

/-- Coordinate partial derivative commutes with the Clifford vector embedding `ι minkowskiForm`. -/
theorem partialCl_iota (alpha : Fin 4) {v : (Fin 4 → ℝ) → (Fin 10 → ℝ)} {x : Fin 4 → ℝ}
    (hv : DifferentiableAt ℝ v x) :
    partialCl alpha (fun y ↦ ι minkowskiForm (v y)) x =
      ι minkowskiForm (fun K ↦ fderiv ℝ (fun y ↦ v y K) x (Pi.single alpha 1)) := by
  rw [partialCl_def]
  have hfun : (fun y ↦ multivectorCoords (ι minkowskiForm (v y))) = coordIota ∘ v := by
    ext y; simp [coordIota]
  rw [hfun, fderiv_comp x coordIota.differentiableAt hv, ContinuousLinearMap.fderiv]
  apply multivectorCoords.injective
  have h1 : multivectorCoords (multivectorCoords.symm
      ((coordIota.comp (fderiv ℝ v x)) (Pi.single alpha 1))) =
      multivectorCoords (ι minkowskiForm (fderiv ℝ v x (Pi.single alpha 1))) := by
    simp [coordIota]
  have hK (K : Fin 10) : fderiv ℝ (fun y ↦ v y K) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) K).comp (fderiv ℝ v x) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) K).hasFDerivAt.comp x
      hv.hasFDerivAt).fderiv
  rw [h1]; congr 2; ext K; rw [hK K]; rfl

/-- Componentwise coordinate partial derivative of a differentiable vector field in
$\mathbb{R}^{1,9}$ extracted from `partialCl` on its Clifford embedding. -/
theorem fderiv_component_eq_of_partialCl_iota (alpha : Fin 4) {v : (Fin 4 → ℝ) → (Fin 10 → ℝ)}
    {x : Fin 4 → ℝ} (hv : DifferentiableAt ℝ v x) {w : Fin 10 → ℝ}
    (hw : partialCl alpha (fun y ↦ ι minkowskiForm (v y)) x = ι minkowskiForm w) (K : Fin 10) :
    fderiv ℝ (fun y ↦ v y K) x (Pi.single alpha 1) = w K := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact congrFun ((CliffordAlgebra.ι_injective (Q := minkowskiForm))
    ((partialCl_iota alpha hv).symm.trans hw)) K

private theorem differentiableClAt_doubleSum_smul_const {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : (Fin 4 → ℝ) → ι → κ → ℝ) (v : ι → κ → Cl19) (c : ℝ) {x : Fin 4 → ℝ}
    (hf : ∀ i j, DifferentiableAt ℝ (fun y ↦ f y i j) x) :
    DifferentiableClAt (fun y ↦ c • ∑ i ∈ s, ∑ j ∈ t, f y i j • v i j) x :=
  differentiableClAt_smul (differentiableAt_const _)
    (differentiableClAt_sum _ fun i _ ↦ differentiableClAt_sum _ fun j _ ↦
      differentiableClAt_smul (hf i j) (differentiableClAt_const _ x))

private theorem partialCl_doubleSum_smul_const {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : (Fin 4 → ℝ) → ι → κ → ℝ) (v : ι → κ → Cl19) (c : ℝ) {x : Fin 4 → ℝ} (alpha : Fin 4)
    (hf : ∀ i j, DifferentiableAt ℝ (fun y ↦ f y i j) x) :
    partialCl alpha (fun y ↦ c • ∑ i ∈ s, ∑ j ∈ t, f y i j • v i j) x =
      c • ∑ i ∈ s, ∑ j ∈ t, (fderiv ℝ (fun y ↦ f y i j) x (Pi.single alpha 1)) • v i j := by
  have hd : ∀ i, DifferentiableClAt (fun y ↦ ∑ j ∈ t, f y i j • v i j) x := fun i ↦
    differentiableClAt_sum _ fun j _ ↦
      differentiableClAt_smul (hf i j) (differentiableClAt_const _ x)
  rw [partialCl_smul alpha (differentiableAt_const _) (differentiableClAt_sum _ fun i _ ↦ hd i),
    fderiv_const_apply, zero_apply, zero_smul, add_zero, partialCl_sum alpha _ fun i _ ↦ hd i]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialCl_sum alpha _ fun j _ ↦
    differentiableClAt_smul (hf i j) (differentiableClAt_const _ x)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [partialCl_smul alpha (hf i j) (differentiableClAt_const _ x),
      partialCl_const, smul_zero, zero_add]

/-- Differentiability of the Killing bivector $\Omega_\beta(x)$ at $x$ whenever $\omega, H, A$
are differentiable at $x$. -/
theorem differentiableClAt_killingBivector
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ} {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ} {x : Fin 4 → ℝ} (beta : Fin 4)
    (homega : ∀ mu nu, DifferentiableAt ℝ (fun y ↦ omega y beta mu nu) x)
    (hH : ∀ mu i, DifferentiableAt ℝ (fun y ↦ H y beta mu i) x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y beta i j) x) :
    DifferentiableClAt (fun y ↦ killingBivector omega H A y beta) x := by
  simp_rw [killingBivector_def]
  exact differentiableClAt_add
    (differentiableClAt_add
      (differentiableClAt_doubleSum_smul_const _ _ (fun y mu nu ↦ omega y beta mu nu) _ _ homega)
      (differentiableClAt_doubleSum_smul_const _ _ (fun y mu i ↦ H y beta mu i) _ _ hH))
    (differentiableClAt_doubleSum_smul_const _ _ (fun y i j ↦ A y beta i j) _ _ hA)

/-- Coordinate partial derivative $\partial_\alpha \Omega_\beta(x)$ expressed in terms of the
partial derivatives of $\omega, H, A$. -/
theorem partialCl_killingBivector
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ} {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ} {x : Fin 4 → ℝ} (alpha beta : Fin 4)
    (homega : ∀ mu nu, DifferentiableAt ℝ (fun y ↦ omega y beta mu nu) x)
    (hH : ∀ mu i, DifferentiableAt ℝ (fun y ↦ H y beta mu i) x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y beta i j) x) :
    partialCl alpha (fun y ↦ killingBivector omega H A y beta) x =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        (fderiv ℝ (fun y ↦ omega y beta mu nu) x (Pi.single alpha 1)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
        (fderiv ℝ (fun y ↦ H y beta mu i) x (Pi.single alpha 1)) •
          (eHat (tangentIdx mu) * eHat (normalIdx i))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        (fderiv ℝ (fun y ↦ A y beta i j) x (Pi.single alpha 1)) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  simp_rw [killingBivector_def]
  rw [partialCl_add alpha
      (differentiableClAt_add
        (differentiableClAt_doubleSum_smul_const _ _ (fun y mu nu ↦ omega y beta mu nu) _ _ homega)
        (differentiableClAt_doubleSum_smul_const _ _ (fun y mu i ↦ H y beta mu i) _ _ hH))
      (differentiableClAt_doubleSum_smul_const _ _ (fun y i j ↦ A y beta i j) _ _ hA),
    partialCl_add alpha
      (differentiableClAt_doubleSum_smul_const _ _ (fun y mu nu ↦ omega y beta mu nu) _ _ homega)
      (differentiableClAt_doubleSum_smul_const _ _ (fun y mu i ↦ H y beta mu i) _ _ hH),
    partialCl_doubleSum_smul_const _ _ (fun y mu nu ↦ omega y beta mu nu) _ _ alpha homega,
    partialCl_doubleSum_smul_const _ _ (fun y mu i ↦ H y beta mu i) _ _ alpha hH,
    partialCl_doubleSum_smul_const _ _ (fun y i j ↦ A y beta i j) _ _ alpha hA]

/-! ### Orthonormality of Deformed Moving Frame -/

/-- In the finite-dimensional algebra $Cl_{1,9}$, a left inverse with respect to reversal is also a
right inverse: $\tilde{u} u = 1 \implies u \tilde{u} = 1$. -/
theorem mul_reverse_eq_one_of_reverse_mul_eq_one {u : Cl19} (hu : reverse u * u = 1) :
    u * reverse u = 1 := by
  have hinj : Function.Injective (LinearMap.mulLeft ℝ u) := fun a b hab ↦ by
    simp only [LinearMap.mulLeft_apply] at hab
    simpa only [← mul_assoc, hu, one_mul] using congrArg (reverse u * ·) hab
  let e : Cl19 ≃ₗ[ℝ] Cl19 := LinearEquiv.ofInjectiveEndo (LinearMap.mulLeft ℝ u) hinj
  have he : u * e.symm 1 = 1 := e.apply_symm_apply 1
  have hrev : reverse u = e.symm 1 := by
    calc reverse u = reverse u * (u * e.symm 1) := by rw [he, mul_one]
      _ = e.symm 1 := by rw [← mul_assoc, hu, one_mul]
  rw [hrev, he]

private theorem polar_minkowskiForm_eq (v w : Fin 10 → ℝ) :
    QuadraticMap.polar minkowskiForm v w = 2 * minkowskiInner v w := by
  change minkowskiForm (v + w) - minkowskiForm v - minkowskiForm w = 2 * minkowskiInner v w
  rw [minkowskiForm_apply, minkowskiForm_apply, minkowskiForm_apply,
    minkowskiInner_def, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun K _ ↦ by simp only [Pi.add_apply]; ring

/-- The spinor-deformed moving frame $\mathbf{e}_I = \tilde{\psi}\hat{e}_I\psi$ is orthonormal:
$\mathbf{e}_I \cdot \mathbf{e}_J = \eta_{IJ}$. -/
theorem deformedFrame_orthonormal {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    (hψ : IsSpinField U ψ) {x : Fin 4 → ℝ} (hx : x ∈ U) (I J : Fin 10) :
    minkowskiInner (deformedFrame ψ x I) (deformedFrame ψ x J) = if I = J then eta I else 0 := by
  have hnorm : reverse (ψ x) * ψ x = 1 := ((isSpinField_iff U ψ).mp hψ).2.1 x hx
  have hnorm' : ψ x * reverse (ψ x) = 1 := mul_reverse_eq_one_of_reverse_mul_eq_one hnorm
  have hanti : ι minkowskiForm (deformedFrame ψ x I) * ι minkowskiForm (deformedFrame ψ x J) +
      ι minkowskiForm (deformedFrame ψ x J) * ι minkowskiForm (deformedFrame ψ x I) =
      algebraMap ℝ Cl19 (2 * minkowskiInner (deformedFrame ψ x I) (deformedFrame ψ x J)) := by
    rw [ι_mul_ι_add_swap, polar_minkowskiForm_eq]
  have hconj : ι minkowskiForm (deformedFrame ψ x I) * ι minkowskiForm (deformedFrame ψ x J) +
      ι minkowskiForm (deformedFrame ψ x J) * ι minkowskiForm (deformedFrame ψ x I) =
      reverse (ψ x) * (eHat I * eHat J + eHat J * eHat I) * ψ x := by
    rw [ι_deformedFrame hψ hx I, ι_deformedFrame hψ hx J]
    calc (reverse (ψ x) * eHat I * ψ x) * (reverse (ψ x) * eHat J * ψ x) +
          (reverse (ψ x) * eHat J * ψ x) * (reverse (ψ x) * eHat I * ψ x)
        = reverse (ψ x) * (eHat I * (ψ x * reverse (ψ x)) * eHat J +
            eHat J * (ψ x * reverse (ψ x)) * eHat I) * ψ x := by noncomm_ring
      _ = reverse (ψ x) * (eHat I * eHat J + eHat J * eHat I) * ψ x := by
          rw [hnorm', mul_one, mul_one]
  have _ : Nontrivial Cl19 := ⟨⟨eHat 0, 0, fun h ↦ by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    have h0 := CliffordAlgebra.ι_injective (Q := minkowskiForm)
      ((eHat_def 0).symm.trans (h.trans (map_zero _).symm))
    exact one_ne_zero (congrFun h0 0)⟩⟩
  have hinj : Function.Injective (algebraMap ℝ Cl19) := RingHom.injective _
  split_ifs with hIJ
  · subst hIJ
    have hdiag : eHat I * eHat I + eHat I * eHat I = algebraMap ℝ Cl19 (2 * eta I) := by
      rw [eHat_mul_self, ← map_add, two_mul]
    rw [hdiag, ← Algebra.commutes, mul_assoc, hnorm, mul_one] at hconj
    have h2 : 2 * minkowskiInner (deformedFrame ψ x I) (deformedFrame ψ x I) = 2 * eta I :=
      hinj (hanti.symm.trans hconj)
    linarith
  · rw [eHat_mul_eHat_add_swap_of_ne hIJ, mul_zero, zero_mul, ← map_zero (algebraMap ℝ Cl19)]
      at hconj
    have h2 : 2 * minkowskiInner (deformedFrame ψ x I) (deformedFrame ψ x J) = 0 :=
      hinj (hanti.symm.trans hconj)
    linarith

/-! ### Skew-Reversal of $\Omega_\alpha$ and Conservation of $\tilde{\psi}\psi$ -/

private theorem reverse_sum2_bivector {ι κ : Type*} [Fintype ι] [Fintype κ]
    (emb₁ : ι ↪ Fin 10) (emb₂ : κ ↪ Fin 10) (M : ι → κ → ℝ)
    (hM : ∀ a b, emb₁ a = emb₂ b → M a b = 0) :
    ∑ a : ι, ∑ b : κ, M a b • reverse (eHat (emb₁ a) * eHat (emb₂ b)) =
      -(∑ a : ι, ∑ b : κ, M a b • (eHat (emb₁ a) * eHat (emb₂ b))) := by
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : emb₁ a = emb₂ b
  · simp [hM a b hab]
  · rw [reverse_eHat_mul_eHat_of_ne hab, smul_neg]

/-- The Killing bivector generator $\Omega_\alpha$ reverses with a minus sign:
$\widetilde{\Omega_\alpha} = -\Omega_\alpha$. -/
theorem reverse_killingBivector {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) (x : Fin 4 → ℝ) (alpha : Fin 4) :
    reverse (killingBivector omega H A x alpha) = -killingBivector omega H A x alpha := by
  rw [killingBivector_def]; simp only [map_add, map_smul, map_sum]
  have h1 := reverse_sum2_bivector ⟨tangentIdx, tangentIdx_injective⟩
    ⟨tangentIdx, tangentIdx_injective⟩ (omega x alpha) fun nu sigma h ↦ by
      have h' := tangentIdx_injective h; subst h'; have := homega x alpha nu nu; linarith
  have h2 := reverse_sum2_bivector ⟨tangentIdx, tangentIdx_injective⟩
    ⟨normalIdx, normalIdx_injective⟩ (H x alpha) fun nu i h ↦
      absurd h (tangentIdx_ne_normalIdx nu i)
  have h3 := reverse_sum2_bivector ⟨normalIdx, normalIdx_injective⟩
    ⟨normalIdx, normalIdx_injective⟩ (A x alpha) fun i j h ↦ by
      have h' := normalIdx_injective h; subst h'; have := hA x alpha i i; linarith
  simp only [Function.Embedding.coeFn_mk] at h1 h2 h3
  rw [h1, h2, h3]; simp only [smul_neg]; abel

/-- Any solution to $\partial_\alpha \psi = \Omega_\alpha \psi$ with skew-symmetric $\omega, A$
satisfies $\partial_\alpha(\tilde{\psi}\psi) = 0$. -/
theorem partialCl_reverse_mul_self_eq_zero
    {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    {x : Fin 4 → ℝ} (alpha : Fin 4) (hdiff : DifferentiableClAt ψ x)
    (hkilling : partialCl alpha ψ x = killingBivector omega H A x alpha * ψ x) :
    partialCl alpha (fun y ↦ reverse (ψ y) * ψ y) x = 0 := by
  rw [partialCl_mul alpha (differentiableClAt_reverse hdiff) hdiff,
    partialCl_reverse alpha hdiff, hkilling, reverse.map_mul,
    reverse_killingBivector homega hA x alpha]
  noncomm_ring

/-! ### Clifford Commutator Identities and Cartan Moving Frame Equations -/

/-- Commutator $[\hat{e}_K, \hat{e}_I \hat{e}_J]$ for distinct $I \neq J$. -/
theorem eHat_comm_eHat_mul_eHat {I J : Fin 10} (hIJ : I ≠ J) (K : Fin 10) :
    eHat K * (eHat I * eHat J) - (eHat I * eHat J) * eHat K =
      (if K = I then (2 * eta I) • eHat J else 0) -
      (if K = J then (2 * eta J) • eHat I else 0) := by
  by_cases hKI : K = I
  · subst hKI; simp only [↓reduceIte, hIJ, sub_zero]
    have h1 : eHat K * (eHat K * eHat J) - (eHat K * eHat J) * eHat K =
        (eHat K * eHat K) * eHat J - eHat K * (eHat J * eHat K) := by noncomm_ring
    rw [h1, eHat_mul_self, eHat_mul_eHat_of_ne hIJ.symm, mul_neg, sub_neg_eq_add,
      ← mul_assoc, eHat_mul_self, ← Algebra.smul_def, ← two_smul ℝ, smul_smul]
  · by_cases hKJ : K = J
    · subst hKJ; simp only [hKI, ↓reduceIte, zero_sub]
      have h1 : eHat K * (eHat I * eHat K) - (eHat I * eHat K) * eHat K =
          (eHat K * eHat I) * eHat K - eHat I * (eHat K * eHat K) := by noncomm_ring
      rw [h1, eHat_mul_eHat_of_ne hKI, eHat_mul_self, neg_mul, mul_assoc, eHat_mul_self,
        ← Algebra.commutes, ← Algebra.smul_def, sub_eq_add_neg, ← neg_add, ← two_smul ℝ,
        smul_smul, ← neg_smul]
    · simp only [hKI, hKJ, ↓reduceIte, sub_self]
      have h1 : eHat K * (eHat I * eHat J) - (eHat I * eHat J) * eHat K =
          (eHat K * eHat I) * eHat J - eHat I * (eHat J * eHat K) := by noncomm_ring
      rw [h1, eHat_mul_eHat_of_ne hKI, eHat_mul_eHat_of_ne (Ne.symm hKJ)]; noncomm_ring

private theorem eHat_comm_antisymmBlock {ι : Type*} [Fintype ι]
    (emb : ι ↪ Fin 10) (M : ι → ι → ℝ) (hM : ∀ a b, M a b = -M b a) (a₀ : ι) :
    eHat (emb a₀) * (∑ a : ι, ∑ b : ι, M a b • (eHat (emb a) * eHat (emb b))) -
    (∑ a : ι, ∑ b : ι, M a b • (eHat (emb a) * eHat (emb b))) * eHat (emb a₀) =
      ∑ b : ι, (4 * (eta (emb a₀) * M a₀ b)) • eHat (emb b) := by
  classical
  have hite0 : ∀ {P : Prop} [Decidable P] (v : Cl19), ¬P → (if P then v else 0) = 0 :=
    fun _ h ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsplit : ∑ a : ι, (eHat (emb a₀) * (∑ b : ι, M a b • (eHat (emb a) * eHat (emb b))) -
      (∑ b : ι, M a b • (eHat (emb a) * eHat (emb b))) * eHat (emb a₀)) =
      ∑ a : ι, ∑ b : ι, M a b •
        (eHat (emb a₀) * (eHat (emb a) * eHat (emb b)) -
          (eHat (emb a) * eHat (emb b)) * eHat (emb a₀)) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  rw [hsplit]
  have hterm : ∀ a b : ι, M a b •
      (eHat (emb a₀) * (eHat (emb a) * eHat (emb b)) -
        (eHat (emb a) * eHat (emb b)) * eHat (emb a₀)) =
      (if a₀ = a then (2 * eta (emb a₀) * M a₀ b) • eHat (emb b) else 0) +
      (if a₀ = b then (2 * eta (emb a₀) * M a₀ a) • eHat (emb a) else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab; have h0 : M a a = 0 := by have := hM a a; linarith
      simp only [h0, zero_smul]
      by_cases h1 : a₀ = a
      · subst h1; simp [h0]
      · simp [h1]
    · rw [eHat_comm_eHat_mul_eHat (fun h ↦ hab (emb.injective h)) (emb a₀)]
      simp only [emb.injective.eq_iff]
      by_cases h1 : a₀ = a
      · subst h1; simp [hab, smul_smul, mul_comm]
      · by_cases h2 : a₀ = b
        · subst h2; simp only [hite0 _ h1, ↓reduceIte, zero_sub, zero_add, smul_neg, smul_smul]
          rw [hM a a₀, ← neg_smul]; exact congrArg (· • _) (by ring)
        · simp only [h1, h2, ↓reduceIte, sub_self, smul_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [← add_smul]; exact congrArg (· • _) (by ring)

private theorem comm_linearCombo (e x₁ x₂ x₃ : Cl19) (c₁ c₂ c₃ : ℝ) :
    e * (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) - (c₁ • x₁ + c₂ • x₂ + c₃ • x₃) * e =
      c₁ • (e * x₁ - x₁ * e) + c₂ • (e * x₂ - x₂ * e) + c₃ • (e * x₃ - x₃ * e) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel

private theorem eHat_comm_doubleSum_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (emb₁ : ι ↪ Fin 10) (emb₂ : κ ↪ Fin 10) (M : ι → κ → ℝ) (K : Fin 10)
    (hK₁ : ∀ a, K ≠ emb₁ a) (hK₂ : ∀ b, K ≠ emb₂ b) :
    eHat K * (∑ a : ι, ∑ b : κ, M a b • (eHat (emb₁ a) * eHat (emb₂ b))) -
    (∑ a : ι, ∑ b : κ, M a b • (eHat (emb₁ a) * eHat (emb₂ b))) * eHat K = 0 := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro a _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero; intro b _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  by_cases hab : emb₁ a = emb₂ b
  · rw [hab, eHat_mul_self, Algebra.commutes, sub_self, smul_zero]
  · rw [eHat_comm_eHat_mul_eHat hab K]; simp [hK₁ a, hK₂ b]

/-- Commutator $[\hat{e}_\mu, \Omega_\alpha]$ along a tangent direction $\mu \in \{0,1,2,3\}$. -/
theorem eHat_tangent_comm_killingBivector
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (x : Fin 4 → ℝ) (alpha mu : Fin 4) :
    eHat (tangentIdx mu) * killingBivector omega H A x alpha -
      killingBivector omega H A x alpha * eHat (tangentIdx mu) =
      (∑ beta : Fin 4, (eta (tangentIdx mu) * omega x alpha mu beta) • eHat (tangentIdx beta)) +
      (∑ i : Fin 6, (eta (tangentIdx mu) * H x alpha mu i) • eHat (normalIdx i)) := by
  rw [killingBivector_def]
  have h1 := eHat_comm_antisymmBlock ⟨tangentIdx, tangentIdx_injective⟩
    (omega x alpha) (homega x alpha) mu
  have h2 : eHat (tangentIdx mu) *
      (∑ nu : Fin 4, ∑ i : Fin 6,
        H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) -
      (∑ nu : Fin 4, ∑ i : Fin 6,
        H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) *
      eHat (tangentIdx mu) =
      ∑ i : Fin 6, (2 * (eta (tangentIdx mu) * H x alpha mu i)) • eHat (normalIdx i) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hsplit : ∑ nu : Fin 4, (eHat (tangentIdx mu) *
        (∑ i : Fin 6, H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) -
        (∑ i : Fin 6, H x alpha nu i • (eHat (tangentIdx nu) * eHat (normalIdx i))) *
        eHat (tangentIdx mu)) =
        ∑ nu : Fin 4, ∑ i : Fin 6, H x alpha nu i •
          (eHat (tangentIdx mu) * (eHat (tangentIdx nu) * eHat (normalIdx i)) -
            (eHat (tangentIdx nu) * eHat (normalIdx i)) * eHat (tangentIdx mu)) :=
      Finset.sum_congr rfl fun nu _ ↦ by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [hsplit, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ nu : Fin 4, H x alpha nu i •
        (eHat (tangentIdx mu) * (eHat (tangentIdx nu) * eHat (normalIdx i)) -
          (eHat (tangentIdx nu) * eHat (normalIdx i)) * eHat (tangentIdx mu)) =
        if mu = nu then (2 * (eta (tangentIdx mu) * H x alpha mu i)) • eHat (normalIdx i)
        else 0 := by
      intro nu
      rw [eHat_comm_eHat_mul_eHat (tangentIdx_ne_normalIdx nu i) (tangentIdx mu)]
      simp only [tangentIdx_inj, tangentIdx_ne_normalIdx, ↓reduceIte, sub_zero]
      by_cases hmn : mu = nu
      · subst hmn; simp only [↓reduceIte, smul_smul]; exact congrArg (· • _) (by ring)
      · simp [hmn]
    simp_rw [hterm]; simp
  have h3 := eHat_comm_doubleSum_eq_zero ⟨normalIdx, normalIdx_injective⟩
    ⟨normalIdx, normalIdx_injective⟩ (A x alpha) (tangentIdx mu)
    (fun i ↦ tangentIdx_ne_normalIdx mu i) (fun j ↦ tangentIdx_ne_normalIdx mu j)
  simp only [Function.Embedding.coeFn_mk] at h1 h3
  rw [comm_linearCombo, h1, h2, h3, smul_zero, add_zero, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun beta _ ↦ by rw [smul_smul]; congr 1; ring
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring

/-- Commutator $[\hat{e}_i, \Omega_\alpha]$ along a normal direction $i \in \{0,\dots,5\}$. -/
theorem eHat_normal_comm_killingBivector
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (i : Fin 6) :
    eHat (normalIdx i) * killingBivector omega H A x alpha -
      killingBivector omega H A x alpha * eHat (normalIdx i) =
      -(∑ beta : Fin 4, H x alpha beta i • eHat (tangentIdx beta)) +
      (∑ j : Fin 6, A x alpha i j • eHat (normalIdx j)) := by
  rw [killingBivector_def]
  have h1 := eHat_comm_doubleSum_eq_zero ⟨tangentIdx, tangentIdx_injective⟩
    ⟨tangentIdx, tangentIdx_injective⟩ (omega x alpha) (normalIdx i)
    (fun nu ↦ normalIdx_ne_tangentIdx i nu) (fun sigma ↦ normalIdx_ne_tangentIdx i sigma)
  have h2 : eHat (normalIdx i) *
      (∑ beta : Fin 4, ∑ j : Fin 6,
        H x alpha beta j • (eHat (tangentIdx beta) * eHat (normalIdx j))) -
      (∑ beta : Fin 4, ∑ j : Fin 6,
        H x alpha beta j • (eHat (tangentIdx beta) * eHat (normalIdx j))) *
      eHat (normalIdx i) =
      -(∑ beta : Fin 4, (2 * H x alpha beta i) • eHat (tangentIdx beta)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun beta _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    have hterm : ∀ j : Fin 6, H x alpha beta j •
        (eHat (normalIdx i) * (eHat (tangentIdx beta) * eHat (normalIdx j)) -
          (eHat (tangentIdx beta) * eHat (normalIdx j)) * eHat (normalIdx i)) =
        if i = j then -((2 * H x alpha beta i) • eHat (tangentIdx beta)) else 0 := by
      intro j
      rw [eHat_comm_eHat_mul_eHat (tangentIdx_ne_normalIdx beta j) (normalIdx i)]
      simp only [normalIdx_ne_tangentIdx, normalIdx_inj, ↓reduceIte, zero_sub]
      by_cases hij : i = j
      · subst hij; simp [smul_neg, smul_smul, mul_comm]
      · simp [hij]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h3 := eHat_comm_antisymmBlock ⟨normalIdx, normalIdx_injective⟩ (A x alpha) (hA x alpha) i
  simp only [Function.Embedding.coeFn_mk, eta_normalIdx, one_mul] at h1 h3
  rw [comm_linearCombo, h1, h2, h3, smul_zero, zero_add, smul_neg, Finset.smul_sum,
    Finset.smul_sum]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun beta _ ↦ by rw [smul_smul]; congr 1; ring
  · exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; ring

private theorem sum_fin10_split (f : Fin 10 → Cl19) :
    ∑ J : Fin 10, f J = (∑ beta : Fin 4, f (tangentIdx beta)) + (∑ j : Fin 6, f (normalIdx j)) := by
  have ht : tangentIdx = Fin.castAdd 6 := funext fun _ ↦ Fin.ext (by simp)
  have hn : normalIdx = Fin.natAdd 4 := funext fun _ ↦ Fin.ext (by simp [Nat.add_comm])
  rw [ht, hn]; exact Fin.sum_univ_add (a := 4) (b := 6) f

/-- Unified Clifford commutator identity:
$[\hat{e}_I, \Omega_\alpha] = \sum_{J=0}^9 \omega_{\alpha I}{}^J \hat{e}_J$. -/
theorem eHat_comm_killingBivector
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (x : Fin 4 → ℝ) (alpha : Fin 4) (I : Fin 10) :
    eHat I * killingBivector omega H A x alpha -
      killingBivector omega H A x alpha * eHat I =
      ∑ J : Fin 10, fullConnection omega H A x alpha I J • eHat J := by
  rcases eq_tangentIdx_or_normalIdx I with ⟨mu, rfl⟩ | ⟨i, rfl⟩
  · rw [eHat_tangent_comm_killingBivector homega, sum_fin10_split]
    simp only [fullConnection_tangent_tangent, fullConnection_tangent_normal]
  · rw [eHat_normal_comm_killingBivector hA, sum_fin10_split]
    simp only [fullConnection_normal_tangent, fullConnection_normal_normal, neg_smul,
      Finset.sum_neg_distrib]

/-- Differentiability of the deformed moving frame $\mathbf{e}_I(x)$ at $x$ whenever $\psi$ is
differentiable at $x$. -/
theorem differentiableAt_deformedFrame {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hψ : DifferentiableClAt ψ x) (I : Fin 10) :
    DifferentiableAt ℝ (fun y ↦ deformedFrame ψ y I) x := by
  have hcl : DifferentiableClAt (fun y ↦ reverse (ψ y) * eHat I * ψ y) x :=
    differentiableClAt_mul
      (differentiableClAt_mul (differentiableClAt_reverse hψ) (differentiableClAt_const _ x)) hψ
  rw [differentiableClAt_iff] at hcl
  have hfun : (fun y ↦ deformedFrame ψ y I) =
      iotaInvCoord ∘ (fun y ↦ multivectorCoords (reverse (ψ y) * eHat I * ψ y)) := by
    ext y; simp [deformedFrame_def, iotaInvCoord, iotaInvMin]
  rw [hfun]; exact iotaInvCoord.differentiableAt.comp x hcl

/-- Main Theorem (Section 2.2): If $\psi$ is a spin field satisfying the Killing spin field
equation $\partial_\alpha \psi = \Omega_\alpha \psi$ with skew-symmetric $\omega$ and $A$, then
the deformed frame $\mathbf{e}_I = \tilde{\psi}\hat{e}_I\psi$ satisfies Cartan's moving frame
differential equation $\partial_\alpha \mathbf{e}_I = \sum_J \omega_{\alpha I}{}^J \mathbf{e}_J$. -/
theorem deformedFrame_satisfies_movingFrame_eq
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hψ : IsSpinField U ψ) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (alpha : Fin 4) (I : Fin 10) :
    fderiv ℝ (fun y ↦ deformedFrame ψ y I) x (Pi.single alpha 1) =
      ∑ J : Fin 10, fullConnection omega H A x alpha I J • deformedFrame ψ x J := by
  have hks := (satisfiesKillingSpinEq_iff U ψ omega H A).mp hkilling
  have hdiff : DifferentiableClAt ψ x := hks.1 x hx
  have hcl : DifferentiableClAt (fun y ↦ reverse (ψ y) * eHat I * ψ y) x :=
    differentiableClAt_mul
      (differentiableClAt_mul (differentiableClAt_reverse hdiff) (differentiableClAt_const _ x))
      hdiff
  have hderiv_cl : partialCl alpha (fun y ↦ reverse (ψ y) * eHat I * ψ y) x =
      ι minkowskiForm
        (∑ J : Fin 10, fullConnection omega H A x alpha I J • deformedFrame ψ x J) := by
    rw [partialCl_mul alpha
          (differentiableClAt_mul (differentiableClAt_reverse hdiff) (differentiableClAt_const _ x))
          hdiff,
        partialCl_mul alpha (differentiableClAt_reverse hdiff) (differentiableClAt_const _ x),
        partialCl_reverse alpha hdiff, partialCl_const, hks.2 x hx alpha, reverse.map_mul,
        reverse_killingBivector homega hA x alpha]
    have halg : (reverse (ψ x) * -killingBivector omega H A x alpha * eHat I +
          reverse (ψ x) * 0) * ψ x +
          reverse (ψ x) * eHat I * (killingBivector omega H A x alpha * ψ x) =
        reverse (ψ x) * (eHat I * killingBivector omega H A x alpha -
          killingBivector omega H A x alpha * eHat I) * ψ x := by noncomm_ring
    rw [halg, eHat_comm_killingBivector homega hA x alpha I,
      Finset.mul_sum, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ by
      rw [mul_smul_comm, smul_mul_assoc, map_smul, ι_deformedFrame hψ hx J]
  have hfun : (fun y ↦ deformedFrame ψ y I) =
      iotaInvCoord ∘ (fun y ↦ multivectorCoords (reverse (ψ y) * eHat I * ψ y)) := by
    ext y; simp [deformedFrame_def, iotaInvCoord, iotaInvMin]
  rw [differentiableClAt_iff] at hcl
  rw [hfun, fderiv_comp x iotaInvCoord.differentiableAt hcl, ContinuousLinearMap.fderiv]
  have hinv : iotaInvCoord
      (fderiv ℝ (fun y ↦ multivectorCoords (reverse (ψ y) * eHat I * ψ y)) x (Pi.single alpha 1)) =
      iotaInvMin (partialCl alpha (fun y ↦ reverse (ψ y) * eHat I * ψ y) x) := by
    simp [iotaInvCoord, partialCl_def]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [hinv, hderiv_cl, iotaInvMin_iota]

end

end Papers.arxiv_2406_12855
