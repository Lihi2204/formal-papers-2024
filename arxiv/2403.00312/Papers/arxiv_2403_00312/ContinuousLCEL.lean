module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğul Esen, Ayten Gezici, Hasan Gümral,
   "Discrete Dynamics on Locally Conformal Framework", arXiv:2403.00312 (v1),
   https://arxiv.org/abs/2403.00312. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_00312/README.md.
-/

public import PaperLib.Geometry.Manifold.CartanCalculus
public import PaperLib.Geometry.Symplectic.LocallyConformal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2403_00312.ContinuousLCS
public import Papers.arxiv_2403_00312.ContinuousLCSGluing
public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CurveInTotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Locally Conformally Lagrangian Dynamics

Formalization of the manifold-level constructions in Section 2.2 of Oğul
Esen, Ayten Gezici, and Hasan Gümral, *Discrete Dynamics on Locally Conformal Framework*
(`arXiv:2403.00312v1`), built on canonical `TauCeti` and `PaperLib` forms, tangent/cotangent
bundles, Legendre transforms, and locally conformal symplectic (LCS) geometry under standard Lean
axioms. (Coordinate realizations on `E × E` and `(Fin n → ℝ) × (Fin n → ℝ)` and the joint
non-vacuity witness on `ℝ` live in `Papers.arxiv_2403_00312.ContinuousLCELCoordinates`.)

## Main results

1. **Vertical Liouville vector field & energy identity (`TangentBundle I Q`)**:
   - `tangentLiouvilleVector` and `mvfderiv_tangentLiouvilleVector_sub`.
2. **Conformal rescaling of Lagrangians, Legendre maps, Cartan forms & energies**:
   - `localConformalLagrangian`, `legendreMap_localConformalLagrangian`,
     `lagrangianEnergy_localConformalLagrangian`,
     `isRegularLagrangian_localConformalLagrangian_iff`, `cartanForm_localConformalLagrangian`,
     and `lcsCartanTwoForm`, plus `localTangentLCSDiagram_commutes`, LCS characterization, and
     LCEL covariance equivalence (`isLCSHamiltonianVectorField_lcsCartanTwoForm_iff`).
3. **Open-cover conformal gluing on `TangentBundle I Q`**:
   - `tangentOpens`, `tangentOpenInclusion`, `tangentOpensDiffeo`,
     `pushforwardTangentOpenVectorField`, `conformalTangentVectorFieldGluing`,
     `conformalLagrangianGluing`, overlap
     compatibilities, global LCS structure
     (`isLocallyConformalSymplectic_lcsCartanTwoForm_of_openCover`), and open-cover LCEL
     equivalence (`isLCSHamiltonianVectorField_lcsCartanTwoForm_of_openCover`,
     `isLCSHamiltonianVectorField_lcsCartanTwoForm_conformalGluing`,
     `exists_isLCSHamiltonianVectorField_lcsCartanTwoForm_of_regular`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00312

open Bundle TauCeti TopologicalSpace
open scoped ContDiff Manifold

/-! ### Section 1: Manifold-Level Local and Conformal Lagrangian Dynamics -/

section TangentLiouville
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  [IsManifold I 1 Q]

/-- The vertical Liouville vector field `Δ(q, v) = (0, v) = v^i ∂/∂v^i` on `TangentBundle I Q`. -/
def tangentLiouvilleVector (v : TangentBundle I Q) : TangentSpace I.tangent v :=
  ((0 : E), (v.2 : E))
/-- Defining formula for `tangentLiouvilleVector`. -/
theorem tangentLiouvilleVector_def : (tangentLiouvilleVector : (v : TangentBundle I Q) →
    TangentSpace I.tangent v) = fun v ↦ ((0 : E), (v.2 : E)) := by rfl
/-- First (horizontal) component of `tangentLiouvilleVector`. -/
@[simp, grind =] theorem tangentLiouvilleVector_fst (v : TangentBundle I Q) :
    (tangentLiouvilleVector v).1 = 0 := by rfl
/-- Second (vertical) component of `tangentLiouvilleVector`. -/
@[simp, grind =] theorem tangentLiouvilleVector_snd (v : TangentBundle I Q) :
    (tangentLiouvilleVector v).2 = v.2 := by rfl

/-- Pointwise identity `Δ(L)(v) = FL(v)(v)` along the vertical Liouville vector field. -/
theorem mvfderiv_tangentLiouvilleVector {L : TangentBundle I Q → ℝ} {v : TangentBundle I Q}
    (hL : MDifferentiableAt I.tangent 𝓘(ℝ, ℝ) L v) :
    mvfderiv I.tangent L v (tangentLiouvilleVector v) = (legendreMap L v).2 v.2 := by
  let w₀ : E := v.2
  let γ : ℝ → TangentBundle I Q := fun r ↦ TotalSpace.mk' E v.proj (w₀ + r • w₀)
  have hγ0 : γ 0 = v := TotalSpace.ext rfl (heq_of_eq (by dsimp [γ]; rw [zero_smul, add_zero]))
  have hγ : HasMFDerivAt 𝓘(ℝ) I.tangent γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((0 : E), w₀)) := by
    have h0 := TauCeti.Manifold.hasMFDerivAt_totalSpaceMk_add_smul
      (IB := I) (F := E) (V := TangentSpace I) v.proj v.2 v.2
    rwa [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self] at h0
  have hLγ : HasDerivAt (L ∘ γ) (mvfderiv I.tangent L v (tangentLiouvilleVector v)) 0 := by
    have h1 := TauCeti.Manifold.hasDerivAt_comp_curve (γ := γ) (t := 0) (w := ((0 : E), w₀))
      (by rwa [hγ0]) hγ
    have hcongr : ∀ (x : TangentBundle I Q) (hx : x = v) (u : TangentSpace I.tangent x),
        HEq u (tangentLiouvilleVector v) →
        mvfderiv I.tangent L x u = mvfderiv I.tangent L v (tangentLiouvilleVector v) := by
      rintro _ rfl u hu; cases hu; rfl
    rwa [hcongr (γ 0) hγ0 ((0 : E), w₀) HEq.rfl] at h1
  have hmk := (contMDiff_tangentBundle_mk_constBase (I := I) (M := Q) (n := (∞ : ℕ∞ω))
    (v := fun w : E ↦ w) contMDiff_id v.proj w₀).mdifferentiableAt (by simp)
  have hL_at : HasFDerivAt (fun w : E ↦ L (TotalSpace.mk' E v.proj w))
      (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) w₀) (w₀ + (0 : ℝ) • w₀) := by
    rw [zero_smul, add_zero]
    exact (hL.comp w₀ hmk).differentiableAt.hasFDerivAt
  rw [legendreMap_snd]
  exact hLγ.unique (hL_at.comp_hasDerivAt (0 : ℝ) <| by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const w₀).const_add w₀; rwa [one_smul] at h)

/-- **Energy via the Liouville vector field**: `Δ(L)(v) - L(v) = E_L(v)`. -/
theorem mvfderiv_tangentLiouvilleVector_sub {L : TangentBundle I Q → ℝ} {v : TangentBundle I Q}
    (hL : MDifferentiableAt I.tangent 𝓘(ℝ, ℝ) L v) :
    mvfderiv I.tangent L v (tangentLiouvilleVector v) - L v = lagrangianEnergy L v := by
  rw [mvfderiv_tangentLiouvilleVector hL, lagrangianEnergy_apply]

end TangentLiouville

section TangentConformalLagrangian
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Locally conformal rescaling `L_α(v) = e^{-σ(π(v))} L(v)` of a Lagrangian on `TQ`. -/
def localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯) (L : TangentBundle I Q → ℝ)
    (v : TangentBundle I Q) : ℝ := Real.exp (-σ v.proj) * L v
/-- Defining formula for `localConformalLagrangian`. -/
theorem localConformalLagrangian_def (σ : C^∞⟮I, Q; ℝ⟯) (L : TangentBundle I Q → ℝ) :
    localConformalLagrangian σ L = fun v ↦ Real.exp (-σ v.proj) * L v := by rfl
/-- Pointwise evaluation of `localConformalLagrangian`. -/
@[simp, grind =] theorem localConformalLagrangian_apply (σ : C^∞⟮I, Q; ℝ⟯)
    (L : TangentBundle I Q → ℝ) (v : TangentBundle I Q) :
    localConformalLagrangian σ L v = Real.exp (-σ v.proj) * L v := by rfl

/-- Conformal rescaling of the Legendre map: `FL_α(v) = e^{-σ(π v)} FL(v)`. -/
theorem legendreMap_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯)
    (L : TangentBundle I Q → ℝ) (v : TangentBundle I Q) :
    legendreMap (localConformalLagrangian σ L) v =
      TotalSpace.mk' (E →L[ℝ] ℝ) v.proj (Real.exp (-σ v.proj) • (legendreMap L v).2) := by
  refine CotangentBundle.ext (proj_legendreMap _ _) fun w ↦ ?_
  rw [legendreMap_snd, legendreMap_snd, show
      (fun u : E ↦ localConformalLagrangian σ L (TotalSpace.mk' E v.proj u)) =
        Real.exp (-σ v.proj) • (fun u : E ↦ L (TotalSpace.mk' E v.proj u)) from
      funext fun _ ↦ rfl, fderiv_const_smul_field]; rfl

/-- Conformal rescaling of the Lagrangian energy:
`E_{L_α}(v) = e^{-σ(π v)} E_L(v)`. -/
theorem lagrangianEnergy_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯)
    (L : TangentBundle I Q → ℝ) (v : TangentBundle I Q) :
    lagrangianEnergy (localConformalLagrangian σ L) v =
      Real.exp (-σ v.proj) * lagrangianEnergy L v := by
  rw [lagrangianEnergy_apply, legendreMap_localConformalLagrangian, lagrangianEnergy_apply,
    localConformalLagrangian_apply]
  change Real.exp (-σ v.proj) * (legendreMap L v).2 v.2 - Real.exp (-σ v.proj) * L v = _; ring

/-- Conformal rescaling of the fiber Hessian: `D_v² L_α(v) = e^{-σ(π v)} D_v² L(v)`. -/
theorem fiberHessian_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯)
    (L : TangentBundle I Q → ℝ) (v : TangentBundle I Q) :
    fiberHessian (localConformalLagrangian σ L) v = Real.exp (-σ v.proj) • fiberHessian L v := by
  have h1 : (fun w : E ↦ localConformalLagrangian σ L (TotalSpace.mk' E v.proj w)) =
      Real.exp (-σ v.proj) • (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) := funext fun _ ↦ rfl
  rw [fiberHessian_def, fiberHessian_def]
  have hfd : fderiv ℝ (fun w : E ↦ localConformalLagrangian σ L (TotalSpace.mk' E v.proj w)) =
      Real.exp (-σ v.proj) • fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) :=
    funext fun _ ↦ by rw [h1, fderiv_const_smul_field]
  have h2 := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (E := E)
    (f := fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w))) (Real.exp (-σ v.proj))) (v.2 : E)
  rw [hfd]; exact h2

/-- Conformal invariance of Lagrangian regularity: `L_α` is regular iff `L` is regular. -/
theorem isRegularLagrangian_localConformalLagrangian_iff (σ : C^∞⟮I, Q; ℝ⟯)
    (L : TangentBundle I Q → ℝ) :
    IsRegularLagrangian (localConformalLagrangian σ L) ↔ IsRegularLagrangian L := by
  simp only [isRegularLagrangian_iff, fiberHessian_localConformalLagrangian]
  exact forall_congr' fun v ↦
    ContinuousLinearMap.isInvertible_smul_iff (Real.exp_pos (-σ v.proj)).ne'

variable [IsManifold I ∞ Q]

/-- Pullback of a smooth conformal factor `σ : Q → ℝ` along `π : TQ → Q`. -/
def tangentBaseFactor (σ : C^∞⟮I, Q; ℝ⟯) : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯ :=
  σ.comp ⟨TotalSpace.proj, Bundle.contMDiff_proj _⟩
/-- Defining formula for `tangentBaseFactor`. -/
theorem tangentBaseFactor_def (σ : C^∞⟮I, Q; ℝ⟯) :
    tangentBaseFactor σ = σ.comp ⟨TotalSpace.proj, Bundle.contMDiff_proj _⟩ := by rfl
/-- Pointwise evaluation of `tangentBaseFactor`. -/
@[simp, grind =] theorem tangentBaseFactor_apply (σ : C^∞⟮I, Q; ℝ⟯) (v : TangentBundle I Q) :
    tangentBaseFactor σ v = σ v.proj := by rfl

/-- Semi-basic Lee one-form `φ = π^* ϑ` on `TQ` pulled back from a base one-form `ϑ` on `Q`. -/
def tangentPullbackLeeForm (ϑ : SmoothForm I Q ℝ 1) :
    SmoothForm I.tangent (TangentBundle I Q) ℝ 1 :=
  SmoothForm.mpullback (TotalSpace.proj : TangentBundle I Q → Q) (Bundle.contMDiff_proj _) ϑ
/-- Defining formula for `tangentPullbackLeeForm`. -/
theorem tangentPullbackLeeForm_def (ϑ : SmoothForm I Q ℝ 1) : tangentPullbackLeeForm ϑ =
    SmoothForm.mpullback (TotalSpace.proj : TangentBundle I Q → Q)
      (Bundle.contMDiff_proj _) ϑ := by rfl
/-- Pointwise evaluation of `tangentPullbackLeeForm`. -/
@[simp, grind =] theorem tangentPullbackLeeForm_apply (ϑ : SmoothForm I Q ℝ 1)
    (v : TangentBundle I Q) (ξ : Fin 1 → TangentSpace I.tangent v) :
    (tangentPullbackLeeForm ϑ).1 v ξ =
      ϑ.1 v.proj ![mfderiv I.tangent I (TotalSpace.proj : TangentBundle I Q → Q) v (ξ 0)] := by
  rw [tangentPullbackLeeForm_def, SmoothForm.mpullback_apply]
  congr 1; funext i; rw [Fin.fin_one_eq_zero i]; rfl

/-- Exact semi-basic Lee one-form `φ = d(σ ∘ π)` on `TQ`. -/
def tangentLeeForm (σ : C^∞⟮I, Q; ℝ⟯) : SmoothForm I.tangent (TangentBundle I Q) ℝ 1 :=
  mextDerivₗ I.tangent 0 (SmoothForm.ofFunction (tangentBaseFactor σ))
/-- Defining formula for `tangentLeeForm`. -/
theorem tangentLeeForm_def (σ : C^∞⟮I, Q; ℝ⟯) : tangentLeeForm σ =
    mextDerivₗ I.tangent 0 (SmoothForm.ofFunction (tangentBaseFactor σ)) := by rfl
/-- `tangentLeeForm σ` equals `tangentPullbackLeeForm (dσ)`. -/
theorem tangentLeeForm_eq_tangentPullbackLeeForm (σ : C^∞⟮I, Q; ℝ⟯) :
    tangentLeeForm σ = tangentPullbackLeeForm (mextDerivₗ I 0 (SmoothForm.ofFunction σ)) := by
  rw [tangentLeeForm_def, tangentPullbackLeeForm_def, ← SmoothForm.mextDerivₗ_mpullback]
  congr 1; apply Subtype.ext; funext v; ext u
  simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, tangentBaseFactor_apply]
/-- Pointwise evaluation of `tangentLeeForm`. -/
@[simp, grind =] theorem tangentLeeForm_apply (σ : C^∞⟮I, Q; ℝ⟯) (v : TangentBundle I Q)
    (ξ : Fin 1 → TangentSpace I.tangent v) : (tangentLeeForm σ).1 v ξ = mvfderiv I σ v.proj
      (mfderiv I.tangent I (TotalSpace.proj : TangentBundle I Q → Q) v (ξ 0)) := by
  rw [tangentLeeForm_eq_tangentPullbackLeeForm, tangentPullbackLeeForm_apply,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]
/-- `tangentLeeForm σ` is closed. -/
theorem isClosed_tangentLeeForm (σ : C^∞⟮I, Q; ℝ⟯) : (tangentLeeForm σ).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ (SmoothForm.ofFunction (tangentBaseFactor σ))

/-- `localConformalLagrangian σ L` inherits `C^n` regularity from `L` for `n : ℕ∞`. -/
theorem contMDiff_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯) {L : TangentBundle I Q → ℝ}
    {n : ℕ∞} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) n L) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ) n (localConformalLagrangian σ L) :=
  (((Real.contDiff_exp.contMDiff (n := ∞)).comp
    (tangentBaseFactor σ).contMDiff.neg).of_le (WithTop.coe_le_coe.mpr le_top)).mul hL

/-- Smooth map version of `localConformalLagrangian`. -/
def localConformalLagrangianMap (σ : C^∞⟮I, Q; ℝ⟯)
    (L : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯) : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯ :=
  ⟨localConformalLagrangian σ L, contMDiff_localConformalLagrangian σ L.contMDiff⟩
/-- Pointwise evaluation of `localConformalLagrangianMap`. -/
@[simp, grind =] theorem localConformalLagrangianMap_apply (σ : C^∞⟮I, Q; ℝ⟯)
    (L : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯) (v : TangentBundle I Q) :
    localConformalLagrangianMap σ L v = Real.exp (-σ v.proj) * L v := by rfl

/-- Global-to-local relation `\label{loc-Lagrange}`: `e^σ L_α = L`. -/
theorem expContMDiffMap_mul_localConformalLagrangianMap (σ : C^∞⟮I, Q; ℝ⟯)
    (L : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯) :
    expContMDiffMap (tangentBaseFactor σ) * localConformalLagrangianMap σ L = L := by
  ext v; simp [expContMDiffMap_apply, ← mul_assoc, ← Real.exp_add]

/-- Conformal rescaling of the Cartan one-form:
`θ_{L_α} = e^{-σ} θ_L`. -/
theorem cartanForm_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    cartanForm (localConformalLagrangian σ L) (contMDiff_localConformalLagrangian σ hL) =
      expSMulEquiv 1 (tangentBaseFactor σ) (-1) (cartanForm L hL) := by
  apply Subtype.ext; funext v; ext ξ
  rw [cartanForm_apply, legendreMap_localConformalLagrangian, coe_expSMulEquiv,
    ContinuousAlternatingMap.smul_apply, cartanForm_apply]
  change Real.exp (-σ v.proj) * _ = Real.exp ((-1 : ℝ) * σ v.proj) * _; simp

/-- Global Cartan one-form in terms of the local Cartan one-form:
`θ_L = e^σ θ_{L_α}`. -/
theorem expSMulEquiv_cartanForm_localConformalLagrangian (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    expSMulEquiv 1 (tangentBaseFactor σ) 1 (cartanForm (localConformalLagrangian σ L)
      (contMDiff_localConformalLagrangian σ hL)) = cartanForm L hL := by
  rw [cartanForm_localConformalLagrangian, ← expSMulEquiv_symm (t := 1),
    LinearEquiv.apply_symm_apply]

/-- Smooth energy `E_L` bundled as a `C^∞` map on `TQ`. -/
def energyContMDiffMap (L : TangentBundle I Q → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) : C^∞⟮I.tangent, TangentBundle I Q; ℝ⟯ :=
  ⟨lagrangianEnergy L, contMDiff_lagrangianEnergy hL le_rfl⟩
/-- Defining formula for `energyContMDiffMap`. -/
theorem energyContMDiffMap_def (L : TangentBundle I Q → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    (energyContMDiffMap L hL : TangentBundle I Q → ℝ) = lagrangianEnergy L := by rfl
/-- Pointwise evaluation of `energyContMDiffMap`. -/
@[simp, grind =] theorem energyContMDiffMap_apply (L : TangentBundle I Q → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (v : TangentBundle I Q) :
    energyContMDiffMap L hL v = lagrangianEnergy L v := by rfl

/-- Global energy relation: `e^σ E_{L_α} = E_L`. -/
theorem expContMDiffMap_mul_energyContMDiffMap_localConformal (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    expContMDiffMap (tangentBaseFactor σ) * energyContMDiffMap (localConformalLagrangian σ L)
      (contMDiff_localConformalLagrangian σ hL) = energyContMDiffMap L hL := by
  ext v; simp [expContMDiffMap_apply, lagrangianEnergy_localConformalLagrangian, ← mul_assoc,
    ← Real.exp_add]

/-- **Locally conformally Poincaré–Cartan two-form**: `ω_φ = -d_φ θ_L`. -/
def lcsCartanTwoForm (η : SmoothForm I.tangent (TangentBundle I Q) ℝ 1)
    (L : TangentBundle I Q → ℝ) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothTwoForm I.tangent (TangentBundle I Q) :=
  -SmoothForm.lichnerowiczDerivₗ η 1 (cartanForm L hL)
/-- Defining formula for `lcsCartanTwoForm`. -/
theorem lcsCartanTwoForm_def (η : SmoothForm I.tangent (TangentBundle I Q) ℝ 1)
    (L : TangentBundle I Q → ℝ) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    lcsCartanTwoForm η L hL = -SmoothForm.lichnerowiczDerivₗ η 1 (cartanForm L hL) := by rfl

/-- Splitting identity: `ω_φ = ω_L + φ ∧ θ_L`. -/
theorem lcsCartanTwoForm_eq_cartanTwoForm_add_wedge
    (η : SmoothForm I.tangent (TangentBundle I Q) ℝ 1) (L : TangentBundle I Q → ℝ)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    lcsCartanTwoForm η L hL = cartanTwoForm L hL + SmoothForm.wedge η (cartanForm L hL) := by
  apply Subtype.ext; funext v; ext ξ
  rw [lcsCartanTwoForm_def, SmoothForm.lichnerowiczDerivₗ_def, cartanTwoForm_eq_neg_mextDerivₗ]
  change -((mextDerivₗ I.tangent 1 (cartanForm L hL)).1 v ξ -
    (SmoothForm.wedge η (cartanForm L hL)).1 v ξ) = -(mextDerivₗ I.tangent 1
    (cartanForm L hL)).1 v ξ + (SmoothForm.wedge η (cartanForm L hL)).1 v ξ; ring

/-- Conformal relation: `ω_φ = e^σ ω_{L_α}`. -/
theorem lcsCartanTwoForm_tangentLeeForm_eq_expSMul (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    lcsCartanTwoForm (tangentLeeForm σ) L hL = expSMulEquiv 2 (tangentBaseFactor σ) 1
      (cartanTwoForm (localConformalLagrangian σ L)
        (contMDiff_localConformalLagrangian σ hL)) := by
  have hg := SmoothForm.lichnerowiczDerivₗ_add_mextDeriv (tangentBaseFactor σ)
    (0 : SmoothForm I.tangent (TangentBundle I Q) ℝ 1) (cartanForm L hL)
  rw [zero_add, SmoothForm.lichnerowiczDerivₗ_zero_oneForm,
    ← cartanForm_localConformalLagrangian σ hL] at hg
  rw [lcsCartanTwoForm_def, tangentLeeForm_def, hg, ← map_neg, ← cartanTwoForm_eq_neg_mextDerivₗ]

/-- Global Poincaré–Cartan decomposition:
`-dθ_L = -dσ ∧ (e^σ θ_α) + e^σ ω_α`. -/
theorem cartanTwoForm_eq_neg_wedge_add_expSMul (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    cartanTwoForm L hL = -SmoothForm.wedge (tangentLeeForm σ)
        (expSMulEquiv 1 (tangentBaseFactor σ) 1 (cartanForm (localConformalLagrangian σ L)
          (contMDiff_localConformalLagrangian σ hL))) + expSMulEquiv 2 (tangentBaseFactor σ) 1
        (cartanTwoForm (localConformalLagrangian σ L)
          (contMDiff_localConformalLagrangian σ hL)) := by
  rw [expSMulEquiv_cartanForm_localConformalLagrangian σ hL,
    ← lcsCartanTwoForm_tangentLeeForm_eq_expSMul σ hL,
    lcsCartanTwoForm_eq_cartanTwoForm_add_wedge]; abel

/-- **Commutativity of the Section 2.2 tangent-bundle LCS diagram** (L398–407):
relates `θ_α`, `θ_L`, `ω_α`, `ω_L`, and `ω_φ` via `-d`, `-d_φ`, `e^σ`, and `ω_L + φ ∧ θ_L`. -/
theorem localTangentLCSDiagram_commutes (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    let L_α := localConformalLagrangian σ L
    let hLα := contMDiff_localConformalLagrangian σ hL
    expSMulEquiv 1 (tangentBaseFactor σ) 1 (cartanForm L_α hLα) = cartanForm L hL ∧
    -mextDerivₗ I.tangent 1 (cartanForm L_α hLα) = cartanTwoForm L_α hLα ∧
    expSMulEquiv 2 (tangentBaseFactor σ) 1 (cartanTwoForm L_α hLα) =
      lcsCartanTwoForm (tangentLeeForm σ) L hL ∧
    -SmoothForm.lichnerowiczDerivₗ (tangentLeeForm σ) 1 (cartanForm L hL) =
      lcsCartanTwoForm (tangentLeeForm σ) L hL ∧
    -mextDerivₗ I.tangent 1 (cartanForm L hL) = cartanTwoForm L hL ∧
    cartanTwoForm L hL + SmoothForm.wedge (tangentLeeForm σ) (cartanForm L hL) =
      lcsCartanTwoForm (tangentLeeForm σ) L hL :=
  ⟨expSMulEquiv_cartanForm_localConformalLagrangian σ hL,
    (cartanTwoForm_eq_neg_mextDerivₗ _).symm,
    (lcsCartanTwoForm_tangentLeeForm_eq_expSMul σ hL).symm, (lcsCartanTwoForm_def _ _ _).symm,
    (cartanTwoForm_eq_neg_mextDerivₗ _).symm,
    (lcsCartanTwoForm_eq_cartanTwoForm_add_wedge (tangentLeeForm σ) L hL).symm⟩

/-- `d_η ω_η = 0` whenever `η` is closed. -/
theorem lichnerowiczDeriv_lcsCartanTwoForm_eq_zero
    {η : SmoothForm I.tangent (TangentBundle I Q) ℝ 1} (hη : η.IsClosed)
    (L : TangentBundle I Q → ℝ) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothForm.lichnerowiczDerivₗ η 2 (lcsCartanTwoForm η L hL) = 0 := by
  rw [lcsCartanTwoForm_def, map_neg]
  have h0 := LinearMap.congr_fun
    (SmoothForm.lichnerowiczDerivₗ_comp_lichnerowiczDerivₗ_of_isClosed hη 1) (cartanForm L hL)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h0; rw [h0, neg_zero]

/-- **LCS characterization of `lcsCartanTwoForm`**: `(d(σ ∘ π), ω_φ)` is LCS iff `ω_{L_α}`
is symplectic. -/
theorem isLocallyConformalSymplectic_lcsCartanTwoForm_iff (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothTwoForm.IsLocallyConformalSymplectic (tangentLeeForm σ)
        (lcsCartanTwoForm (tangentLeeForm σ) L hL) ↔ (cartanTwoForm (localConformalLagrangian σ L)
          (contMDiff_localConformalLagrangian σ hL)).IsSymplectic := by
  rw [lcsCartanTwoForm_tangentLeeForm_eq_expSMul, tangentLeeForm_def,
    isLocallyConformalSymplectic_expSMulEquiv_iff]

/-- For a smooth regular Lagrangian `L` on a boundaryless manifold with complete model space,
`(d(σ ∘ π), ω_φ)` is an LCS structure on `TQ`. -/
theorem isLocallyConformalSymplectic_lcsCartanTwoForm [CompleteSpace E]
    [BoundarylessManifold I.tangent (TangentBundle I Q)] (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (hreg : IsRegularLagrangian L) : SmoothTwoForm.IsLocallyConformalSymplectic (tangentLeeForm σ)
      (lcsCartanTwoForm (tangentLeeForm σ) L hL) := by
  rw [isLocallyConformalSymplectic_lcsCartanTwoForm_iff]
  exact ((isRegularLagrangian_localConformalLagrangian_iff σ L).mpr
    hreg).isSymplectic_cartanTwoForm (contMDiff_localConformalLagrangian σ hL)

/-- **Global and local LCEL covariance equivalence (`\label{locEL}` ↔ `\label{LCEL-global}`)**:
`ι_ξ ω_φ = d_φ E_L` holds on `TQ` iff `ι_ξ ω_{L_α} = d E_{L_α}` holds for `L_α = e^{-σ} L`. -/
theorem isLCSHamiltonianVectorField_lcsCartanTwoForm_iff (σ : C^∞⟮I, Q; ℝ⟯)
    {L : TangentBundle I Q → ℝ} (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (ξ : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I Q → Type _)⟯) :
    IsLCSHamiltonianVectorField (tangentLeeForm σ) (lcsCartanTwoForm (tangentLeeForm σ) L hL)
        (energyContMDiffMap L hL) ξ ↔ (cartanTwoForm (localConformalLagrangian σ L)
      (contMDiff_localConformalLagrangian σ hL)).IsHamiltonianVectorField
      (lagrangianEnergy (localConformalLagrangian σ L)) ξ := by
  have hLα := contMDiff_localConformalLagrangian σ hL
  rw [lcsCartanTwoForm_tangentLeeForm_eq_expSMul σ hL, tangentLeeForm_def,
    ← expContMDiffMap_mul_energyContMDiffMap_localConformal σ hL]
  exact isLCSHamiltonianVectorField_expSMul_iff (tangentBaseFactor σ)
    (energyContMDiffMap (localConformalLagrangian σ L) hLα) (cartanTwoForm _ hLα) ξ

end TangentConformalLagrangian

section TangentOpenGluing
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]

/-- Open subset `TV = π⁻¹(V) ⊆ TQ` lying over an open set `V ⊆ Q`. -/
def tangentOpens [IsManifold I 1 Q] (V : Opens Q) : Opens (TangentBundle I Q) :=
  ⟨{v | v.proj ∈ V}, V.isOpen.preimage (FiberBundle.continuous_proj E (TangentSpace I))⟩
/-- Membership in `tangentOpens V` is membership of the base projection in `V`. -/
@[simp, grind =] theorem mem_tangentOpens [IsManifold I 1 Q] (V : Opens Q)
    (v : TangentBundle I Q) : v ∈ tangentOpens V ↔ v.proj ∈ V := Iff.rfl

/-- Canonical smooth inclusion `TV → TQ` of the tangent bundle of an open subset `V ⊆ Q`. -/
def tangentOpenInclusion (V : Opens Q) (p : TangentBundle I V) : TangentBundle I Q :=
  tangentMap I I (Subtype.val : V → Q) p
/-- Explicit bundle formula for `tangentOpenInclusion`. -/
@[simp, grind =] theorem tangentOpenInclusion_apply (V : Opens Q) (p : TangentBundle I V) :
    tangentOpenInclusion V p = TotalSpace.mk' E (p.proj : Q)
      (Manifold.tangentSpaceOpenEquiv (I := I) p.proj p.2) := Manifold.tangentMap_subtype_val p
/-- Base projection of `tangentOpenInclusion V p` is `(p.proj : Q)`. -/
@[grind =] theorem proj_tangentOpenInclusion (V : Opens Q) (p : TangentBundle I V) :
    (tangentOpenInclusion V p).proj = (p.proj : Q) := by rw [tangentOpenInclusion_apply]

/-- Fiber derivative compatibility under `tangentOpenInclusion V`. -/
theorem legendreMap_comp_tangentOpenInclusion_snd (V : Opens Q) (L : TangentBundle I Q → ℝ)
    (p : TangentBundle I V) (w : TangentSpace I p.proj) :
    (legendreMap (L ∘ tangentOpenInclusion (I := I) V) p).2 w =
      (legendreMap L (tangentOpenInclusion (I := I) V p)).2
        (Manifold.tangentSpaceOpenEquiv (I := I) p.proj w) := by
  rw [legendreMap_snd, legendreMap_snd, show
      (fun u : E ↦ (L ∘ tangentOpenInclusion (I := I) V) (TotalSpace.mk' E p.proj u)) =
        fun u : E ↦ L (TotalSpace.mk' E (p.proj : Q) u) from funext fun u ↦ by
      rw [Function.comp_apply, tangentOpenInclusion_apply]
      exact congrArg (fun z : E ↦ L (TotalSpace.mk' E (p.proj : Q) z))
        (Manifold.tangentSpaceOpenEquiv_apply p.proj (u : TangentSpace I p.proj)),
    proj_tangentOpenInclusion, show ((tangentOpenInclusion (I := I) V p).2 : E) = p.2 from by
      rw [tangentOpenInclusion_apply]; exact Manifold.tangentSpaceOpenEquiv_apply p.proj p.2,
    Manifold.tangentSpaceOpenEquiv_apply]; rfl

/-- Energy compatibility under `tangentOpenInclusion V`. -/
theorem lagrangianEnergy_comp_tangentOpenInclusion (V : Opens Q) (L : TangentBundle I Q → ℝ)
    (p : TangentBundle I V) : lagrangianEnergy (L ∘ tangentOpenInclusion (I := I) V) p =
      lagrangianEnergy L (tangentOpenInclusion (I := I) V p) := by
  rw [lagrangianEnergy_apply, lagrangianEnergy_apply, legendreMap_comp_tangentOpenInclusion_snd,
    Function.comp_apply, tangentOpenInclusion_apply]

variable [IsManifold I ∞ Q]

/-- Smoothness of `tangentOpenInclusion V`. -/
theorem contMDiff_tangentOpenInclusion (V : Opens Q) :
    ContMDiff I.tangent I.tangent ∞ (tangentOpenInclusion (I := I) V) :=
  (contMDiff_subtype_val (I := I) (U := V) (n := ∞)).contMDiff_tangentMap (by simp)

private theorem inTriv_tangentOpens_eventuallyEq (V : Opens Q) (z : tangentOpens (I := I) V) :
    ∀ᶠ w in nhds z, (trivializationAt E (TangentSpace I : V → Type _) (⟨z.1.proj, z.2⟩ : V)
      (TotalSpace.mk' E (⟨w.1.proj, w.2⟩ : V) ((Manifold.tangentSpaceOpenEquiv (I := I)
        ⟨w.1.proj, w.2⟩).symm w.1.2))).2 =
      (trivializationAt E (TangentSpace I : Q → Type _) z.1.proj w.1).2 := by
  let x : V := ⟨z.1.proj, z.2⟩
  let eV := trivializationAt E (TangentSpace I : V → Type _) x
  let eQ := trivializationAt E (TangentSpace I : Q → Type _) z.1.proj
  have hQ : ContinuousAt (fun w : tangentOpens (I := I) V ↦ w.1.proj) z :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp continuousAt_subtype_val
  have hV : ContinuousAt (fun w : tangentOpens (I := I) V ↦ (⟨w.1.proj, w.2⟩ : V)) z :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hQ
  filter_upwards [hV.eventually (eV.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)), hQ.eventually (eQ.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ z.1.proj)), hV.eventually
      (Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x)] with
    w hyV hyQ hsymm
  rw [← eV.continuousLinearMapAt_apply_of_mem (R := ℝ) hyV,
    ← eQ.continuousLinearMapAt_apply_of_mem (R := ℝ) hyQ,
    show (Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1.proj, w.2⟩).symm w.1.2 =
        eV.symmL ℝ ⟨w.1.proj, w.2⟩ (eQ.continuousLinearMapAt ℝ w.1.proj w.1.2) from
      (Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1.proj, w.2⟩).injective <| by
        rw [ContinuousLinearEquiv.apply_symm_apply, hsymm _]
        exact (eQ.symmL_continuousLinearMapAt hyQ w.1.2).symm,
    eV.continuousLinearMapAt_symmL hyV]

/-- Smooth diffeomorphism `TV ≃ₘ π⁻¹(V) ⊆ TQ` identifying the tangent bundle of an open subset
`V ⊆ Q` with the open subset `tangentOpens V` of `TQ`. -/
def tangentOpensDiffeo (V : Opens Q) :
    TangentBundle I V ≃ₘ⟮I.tangent, I.tangent⟯ tangentOpens (I := I) V where
  toFun p := ⟨tangentOpenInclusion V p, p.proj.2⟩
  invFun v := TotalSpace.mk' E (⟨v.1.proj, v.2⟩ : V)
    ((Manifold.tangentSpaceOpenEquiv (I := I) ⟨v.1.proj, v.2⟩).symm v.1.2)
  left_inv := fun ⟨⟨x, hx⟩, w⟩ ↦ TotalSpace.ext
    (Subtype.ext (by dsimp only; exact proj_tangentOpenInclusion V _))
    (heq_of_eq <| by
      dsimp only [TotalSpace.mk']; rw [Manifold.tangentSpaceOpenEquiv_symm_apply]
      change ((tangentOpenInclusion V ⟨⟨x, hx⟩, w⟩).2 : E) = (w : E)
      rw [tangentOpenInclusion_apply]; exact Manifold.tangentSpaceOpenEquiv_apply _ w)
  right_inv := fun ⟨⟨x, w⟩, hx⟩ ↦ Subtype.ext <| TotalSpace.ext
    (by dsimp only; exact proj_tangentOpenInclusion V _)
    (heq_of_eq <| by
      change ((tangentOpenInclusion V (TotalSpace.mk' E (⟨x, hx⟩ : V)
        ((Manifold.tangentSpaceOpenEquiv (I := I) ⟨x, hx⟩).symm w))).2 : E) = (w : E)
      rw [tangentOpenInclusion_apply]; dsimp only [TotalSpace.mk']
      rw [Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_symm_apply])
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (tangentOpens V) _).mp (contMDiff_tangentOpenInclusion V)
  contMDiff_invFun z := Bundle.contMDiffAt_totalSpace_iff.2
    ⟨(ContMDiffAt.subtypeVal_comp_iff V _ z).mp
      (((Bundle.contMDiff_proj (TangentSpace I)).comp contMDiff_subtype_val) z),
     (((contMDiffAt_totalSpace_iff.1 (contMDiffAt_id (I := I.tangent) (n := ∞)
        (x := z.1))).2).comp z (contMDiff_subtype_val z)).congr_of_eventuallyEq
        (inTriv_tangentOpens_eventuallyEq V z)⟩

/-- The diffeomorphism `tangentOpensDiffeo V` acts via `tangentOpenInclusion V`. -/
@[simp, grind =] theorem coe_tangentOpensDiffeo (V : Opens Q) (p : TangentBundle I V) :
    (tangentOpensDiffeo V p).1 = tangentOpenInclusion V p := by rfl
/-- Base projection of the inverse diffeomorphism `(tangentOpensDiffeo V).symm`. -/
@[simp, grind =] theorem tangentOpensDiffeo_symm_proj (V : Opens Q)
    (v : tangentOpens (I := I) V) :
    (((tangentOpensDiffeo V).symm v).proj : Q) = v.1.proj := by rfl

/-- Pullback of the global Cartan one-form along `tangentOpenInclusion V` is the Cartan one-form
of the restricted Lagrangian. -/
theorem mpullback_tangentOpenInclusion_cartanForm (V : Opens Q) {L : TangentBundle I Q → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) V) (contMDiff_tangentOpenInclusion V)
        (cartanForm L hL) = cartanForm (L ∘ tangentOpenInclusion (I := I) V)
      (hL.comp (contMDiff_tangentOpenInclusion V)) := by
  apply Subtype.ext; funext p; ext ξ
  rw [SmoothForm.mpullback_apply, cartanForm_apply, cartanForm_apply,
    legendreMap_comp_tangentOpenInclusion_snd]
  have hLhs := mfderiv_comp_apply p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    ((Bundle.contMDiff_proj _ _).mdifferentiableAt one_ne_zero) (ξ 0)
  have hRhs := mfderiv_comp_apply p ((Bundle.contMDiff_proj _ _).mdifferentiableAt one_ne_zero)
    ((contMDiff_tangentOpenInclusion V p).mdifferentiableAt (by simp)) (ξ 0)
  rw [show (Subtype.val : V → Q) ∘ TotalSpace.proj = TotalSpace.proj ∘ tangentOpenInclusion
    (I := I) V from funext fun q ↦ (proj_tangentOpenInclusion V q).symm] at hLhs
  exact congrArg (fun u : E ↦ (legendreMap L (tangentOpenInclusion V p)).2 u)
    (by have h := hRhs.symm.trans hLhs; rwa [Manifold.mfderiv_subtype_val] at h)

/-- Pullback of the global Cartan two-form along `tangentOpenInclusion V` is the Cartan two-form
of the restricted Lagrangian. -/
theorem mpullback_tangentOpenInclusion_cartanTwoForm (V : Opens Q) {L : TangentBundle I Q → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) V) (contMDiff_tangentOpenInclusion V)
        (cartanTwoForm L hL) = cartanTwoForm (L ∘ tangentOpenInclusion (I := I) V)
      (hL.comp (contMDiff_tangentOpenInclusion V)) := by
  rw [cartanTwoForm_eq_neg_mextDerivₗ, cartanTwoForm_eq_neg_mextDerivₗ, map_neg,
    ← SmoothForm.mextDerivₗ_mpullback, mpullback_tangentOpenInclusion_cartanForm]

private theorem mpullback_congr_fun {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {k : ℕ} {f₁ f₂ : M₁ → M₂}
    (hf₁ : ContMDiff I₁ I₂ ∞ f₁) (hf₂ : ContMDiff I₁ I₂ ∞ f₂) (h : f₁ = f₂)
    (η : SmoothForm I₂ M₂ ℝ k) :
    SmoothForm.mpullback f₁ hf₁ η = SmoothForm.mpullback f₂ hf₂ η := by subst h; rfl

private theorem cartanForm_congr {L₁ L₂ : TangentBundle I Q → ℝ}
    (h₁ : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L₁) (h₂ : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L₂)
    (h : L₁ = L₂) : cartanForm L₁ h₁ = cartanForm L₂ h₂ := by subst h; rfl

private theorem cartanTwoForm_congr {L₁ L₂ : TangentBundle I Q → ℝ}
    (h₁ : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L₁) (h₂ : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L₂)
    (h : L₁ = L₂) : cartanTwoForm L₁ h₁ = cartanTwoForm L₂ h₂ := by subst h; rfl

private theorem mpullback_tangentMap_mpullback_tangentOpenInclusion {k : ℕ} {U V : Opens Q}
    (hUV : U ≤ V) (η : SmoothForm I.tangent (TangentBundle I Q) ℝ k) :
    SmoothForm.mpullback (tangentMap I I (Opens.inclusion hUV))
        ((contMDiff_inclusion hUV (n := ∞)).contMDiff_tangentMap (by simp))
        (SmoothForm.mpullback (tangentOpenInclusion (I := I) V) (contMDiff_tangentOpenInclusion V)
          η) = SmoothForm.mpullback (tangentOpenInclusion (I := I) U)
        (contMDiff_tangentOpenInclusion U) η := by
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  refine mpullback_congr_fun
    ((contMDiff_tangentOpenInclusion V).comp
      ((contMDiff_inclusion hUV (n := ∞)).contMDiff_tangentMap (by simp)))
    (contMDiff_tangentOpenInclusion U) (funext fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)) η
  change ((tangentOpenInclusion V (tangentMap I I (Opens.inclusion hUV) p)).2 : E) =
    ((tangentOpenInclusion U p).2 : E)
  rw [tangentOpenInclusion_apply, tangentOpenInclusion_apply, tangentMap,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.mfderiv_inclusion_apply,
    Manifold.tangentSpaceOpenEquiv_apply]

private theorem mpullback_lichnerowiczDerivₗ {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (f : N → TangentBundle I Q)
    (hf : ContMDiff J I.tangent ∞ f) (η : SmoothForm I.tangent (TangentBundle I Q) ℝ 1) {k : ℕ}
    (α : SmoothForm I.tangent (TangentBundle I Q) ℝ k) : SmoothForm.mpullback f hf
      (SmoothForm.lichnerowiczDerivₗ η k α) = SmoothForm.lichnerowiczDerivₗ
        (SmoothForm.mpullback f hf η) k (SmoothForm.mpullback f hf α) := by
  rw [SmoothForm.lichnerowiczDerivₗ_def, SmoothForm.lichnerowiczDerivₗ_def, map_sub,
    ← SmoothForm.mextDerivₗ_mpullback, SmoothForm.mpullback_cast, SmoothForm.mpullback_wedge]

private theorem mpullback_tangentOpenInclusion_tangentPullbackLeeForm (V : Opens Q)
    (σV : C^∞⟮I, V; ℝ⟯) (ϑ : SmoothForm I Q ℝ 1) (hϑ : SmoothForm.mpullback
      (Subtype.val : V → Q) contMDiff_subtype_val ϑ = mextDerivₗ I 0 (SmoothForm.ofFunction σV)) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) V) (contMDiff_tangentOpenInclusion V)
        (tangentPullbackLeeForm ϑ) = tangentLeeForm σV := by
  rw [tangentPullbackLeeForm_def, tangentLeeForm_eq_tangentPullbackLeeForm,
    tangentPullbackLeeForm_def, ← hϑ, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  exact mpullback_congr_fun _ _ (funext fun p ↦ proj_tangentOpenInclusion V p) ϑ

private theorem mpullback_subtype_val_tangentOpens_eq_expSMul (V : Opens Q)
    (σV : C^∞⟮I, V; ℝ⟯) (Ωloc : SmoothTwoForm I.tangent (TangentBundle I V))
    (Ω : SmoothTwoForm I.tangent (TangentBundle I Q))
    (hΩ : SmoothForm.mpullback (tangentOpenInclusion (I := I) V)
      (contMDiff_tangentOpenInclusion V) Ω = expSMulEquiv 2 (tangentBaseFactor σV) 1 Ωloc) :
    SmoothForm.mpullback (Subtype.val : tangentOpens (I := I) V → TangentBundle I Q)
        contMDiff_subtype_val Ω =
      expSMulEquiv 2 ((tangentBaseFactor σV).comp
          (tangentOpensDiffeo (I := I) V).symm.toContMDiffMap) 1
        (SmoothForm.mpullback (tangentOpensDiffeo (I := I) V).symm
          (tangentOpensDiffeo (I := I) V).symm.contMDiff Ωloc) := by
  have hcomp : Subtype.val ∘ ⇑(tangentOpensDiffeo (I := I) V) =
      tangentOpenInclusion (I := I) V := funext (coe_tangentOpensDiffeo V)
  refine SmoothForm.mpullback_injective_of_rightInverse (tangentOpensDiffeo V).contMDiff
    (tangentOpensDiffeo V).symm.contMDiff (tangentOpensDiffeo V).right_inv ?_
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    mpullback_congr_fun _ (contMDiff_tangentOpenInclusion V) hcomp, hΩ]; symm
  have h1 := SmoothForm.mpullback_mpullback_symm (tangentOpensDiffeo V) Ωloc
  apply Subtype.ext; funext p; ext ξ
  have hpt := congrArg (fun η ↦ η.1 p ξ) h1; rw [SmoothForm.mpullback_apply] at hpt
  rw [SmoothForm.mpullback_apply, coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply,
    coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply, hpt,
    show ((tangentBaseFactor σV).comp (tangentOpensDiffeo (I := I) V).symm.toContMDiffMap)
        (tangentOpensDiffeo V p) = tangentBaseFactor σV p from
      congrArg (tangentBaseFactor σV) ((tangentOpensDiffeo V).symm_apply_apply p)]

private theorem mpullback_subtype_val_tangentOpens_leeForm_eq (V : Opens Q) (σV : C^∞⟮I, V; ℝ⟯)
    (φ : SmoothForm I.tangent (TangentBundle I Q) ℝ 1)
    (hφ : SmoothForm.mpullback (tangentOpenInclusion (I := I) V)
      (contMDiff_tangentOpenInclusion V) φ = tangentLeeForm σV) :
    SmoothForm.mpullback (Subtype.val : tangentOpens (I := I) V → TangentBundle I Q)
        contMDiff_subtype_val φ =
      mextDerivₗ I.tangent 0 (SmoothForm.ofFunction
        ((tangentBaseFactor σV).comp (tangentOpensDiffeo (I := I) V).symm.toContMDiffMap)) := by
  have hcomp : Subtype.val ∘ ⇑(tangentOpensDiffeo (I := I) V) =
      tangentOpenInclusion (I := I) V := funext (coe_tangentOpensDiffeo V)
  refine SmoothForm.mpullback_injective_of_rightInverse (tangentOpensDiffeo V).contMDiff
    (tangentOpensDiffeo V).symm.contMDiff (tangentOpensDiffeo V).right_inv ?_
  have hσeq : SmoothForm.mpullback (tangentOpensDiffeo V) (tangentOpensDiffeo V).contMDiff
      (SmoothForm.ofFunction ((tangentBaseFactor σV).comp
        (tangentOpensDiffeo (I := I) V).symm.toContMDiffMap)) =
      SmoothForm.ofFunction (tangentBaseFactor σV) := by
    apply Subtype.ext; funext p; ext u
    simp only [SmoothForm.mpullback_apply, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    exact congrArg (tangentBaseFactor σV) ((tangentOpensDiffeo V).symm_apply_apply p)
  rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp, ← SmoothForm.mextDerivₗ_mpullback,
    hσeq, ← tangentLeeForm_def, mpullback_congr_fun _ (contMDiff_tangentOpenInclusion V) hcomp, hφ]

private theorem isLocallyConformalSymplectic_of_tangentOpenCover {ι : Type*}
    (V : ι → Opens Q) (hcover : ∀ x : Q, ∃ α, x ∈ V α) (σ : (α : ι) → C^∞⟮I, V α; ℝ⟯)
    (Ωloc : (α : ι) → SmoothTwoForm I.tangent (TangentBundle I (V α)))
    (hSymp : ∀ α, (Ωloc α).IsSymplectic) (Ω : SmoothTwoForm I.tangent (TangentBundle I Q))
    (φ : SmoothForm I.tangent (TangentBundle I Q) ℝ 1)
    (hΩ : ∀ α, SmoothForm.mpullback (tangentOpenInclusion (I := I) (V α))
        (contMDiff_tangentOpenInclusion (V α)) Ω =
      expSMulEquiv 2 (tangentBaseFactor (σ α)) 1 (Ωloc α))
    (hφ : ∀ α, SmoothForm.mpullback (tangentOpenInclusion (I := I) (V α))
        (contMDiff_tangentOpenInclusion (V α)) φ = tangentLeeForm (σ α)) :
    SmoothTwoForm.IsLocallyConformalSymplectic φ Ω :=
  isLocallyConformalSymplectic_of_openCover (fun α ↦ tangentOpens (I := I) (V α))
    (fun v ↦ hcover v.proj)
    (fun α ↦ (tangentBaseFactor (σ α)).comp (tangentOpensDiffeo (I := I) (V α)).symm.toContMDiffMap)
    (fun α ↦ SmoothForm.mpullback (tangentOpensDiffeo (I := I) (V α)).symm
      (tangentOpensDiffeo (I := I) (V α)).symm.contMDiff (Ωloc α))
    (fun α ↦ ((tangentOpensDiffeo (V α)).symm.isLocalDiffeomorph.isSymplectic_mpullback_iff
      (tangentOpensDiffeo (V α)).symm.surjective).mpr (hSymp α))
    Ω φ
    (fun α ↦ mpullback_subtype_val_tangentOpens_eq_expSMul (V α) (σ α) (Ωloc α) Ω (hΩ α))
    (fun α ↦ mpullback_subtype_val_tangentOpens_leeForm_eq (V α) (σ α) φ (hφ α))

/-- Pushforward of a smooth vector field `Y` on `TV` to the open subset `tangentOpens V ⊆ TQ`
via the diffeomorphism `(tangentOpensDiffeo V).symm`. -/
def pushforwardTangentOpenVectorField (V : Opens Q)
    (Y : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I V → Type _)⟯) :
    Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : tangentOpens (I := I) V → Type _)⟯ :=
  ⟨VectorField.mpullback I.tangent I.tangent (tangentOpensDiffeo (I := I) V).symm Y, by
    let d := tangentOpensDiffeo (I := I) V
    have htm : ContMDiff I.tangent I.tangent.tangent ∞
        (fun w : tangentOpens (I := I) V ↦ tangentMap I.tangent I.tangent d
          ⟨d.symm w, Y (d.symm w)⟩) :=
      (d.contMDiff.contMDiff_tangentMap (by simp)).comp (Y.contMDiff.comp d.symm.contMDiff)
    have heq : (fun w : tangentOpens (I := I) V ↦
          (⟨w, VectorField.mpullback I.tangent I.tangent d.symm Y w⟩ :
            TangentBundle I.tangent (tangentOpens (I := I) V))) =
        fun w ↦ tangentMap I.tangent I.tangent d ⟨d.symm w, Y (d.symm w)⟩ := by
      funext w
      obtain ⟨p, rfl⟩ := d.surjective w
      rw [d.coe_toEquiv, d.symm_apply_apply]
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      change VectorField.mpullback I.tangent I.tangent d.symm Y (d p) =
        mfderiv I.tangent I.tangent d p (Y p)
      calc
        VectorField.mpullback I.tangent I.tangent d.symm Y (d p)
            = mfderiv I.tangent I.tangent d p (mfderiv I.tangent I.tangent d.symm (d p)
                (VectorField.mpullback I.tangent I.tangent d.symm Y (d p))) :=
              (d.mfderiv_apply_mfderiv_symm_apply (by simp) p _).symm
        _ = mfderiv I.tangent I.tangent d p (Y (d.symm (d p))) := by
              rw [d.symm.mfderiv_apply_mpullback (by simp) Y (d p)]
        _ = mfderiv I.tangent I.tangent d p (Y p) := by rw [d.symm_apply_apply]
    exact heq ▸ htm⟩

/-- Defining formula for `pushforwardTangentOpenVectorField`. -/
theorem pushforwardTangentOpenVectorField_def (V : Opens Q)
    (Y : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I V → Type _)⟯) :
    (pushforwardTangentOpenVectorField V Y :
      (v : tangentOpens (I := I) V) → TangentSpace I.tangent v) =
      VectorField.mpullback I.tangent I.tangent (tangentOpensDiffeo (I := I) V).symm Y := by rfl

/-- Evaluation of `pushforwardTangentOpenVectorField` at `tangentOpensDiffeo V p`. -/
@[simp, grind =] theorem pushforwardTangentOpenVectorField_apply_diffeo (V : Opens Q)
    (Y : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I V → Type _)⟯)
    (p : TangentBundle I V) :
    pushforwardTangentOpenVectorField V Y (tangentOpensDiffeo (I := I) V p) =
      mfderiv I.tangent I.tangent (tangentOpensDiffeo (I := I) V) p (Y p) := by
  let d := tangentOpensDiffeo (I := I) V
  change VectorField.mpullback I.tangent I.tangent d.symm Y (d p) =
    mfderiv I.tangent I.tangent d p (Y p)
  calc
    VectorField.mpullback I.tangent I.tangent d.symm Y (d p)
        = mfderiv I.tangent I.tangent d p (mfderiv I.tangent I.tangent d.symm (d p)
            (VectorField.mpullback I.tangent I.tangent d.symm Y (d p))) :=
          (d.mfderiv_apply_mfderiv_symm_apply (by simp) p _).symm
    _ = mfderiv I.tangent I.tangent d p (Y (d.symm (d p))) := by
          rw [d.symm.mfderiv_apply_mpullback (by simp) Y (d p)]
    _ = mfderiv I.tangent I.tangent d p (Y p) := by rw [d.symm_apply_apply]

/-- Ambient `TQ` tangent vector image of `pushforwardTangentOpenVectorField`. -/
theorem tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField (V : Opens Q)
    (Y : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I V → Type _)⟯)
    (p : TangentBundle I V) :
    Manifold.tangentSpaceOpenEquiv (I := I.tangent) (tangentOpensDiffeo (I := I) V p)
        (pushforwardTangentOpenVectorField V Y (tangentOpensDiffeo (I := I) V p)) =
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) V) p (Y p) := by
  rw [pushforwardTangentOpenVectorField_apply_diffeo]
  have hcomp : tangentOpenInclusion (I := I) V =
      (Subtype.val : tangentOpens (I := I) V → TangentBundle I Q) ∘
        tangentOpensDiffeo (I := I) V := funext fun q ↦ (coe_tangentOpensDiffeo V q).symm
  rw [hcomp, mfderiv_comp_apply p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
    ((tangentOpensDiffeo (I := I) V).mdifferentiable (by simp) p), Manifold.mfderiv_subtype_val]
  rfl

private theorem isHamiltonianVectorField_pushforwardTangentOpenVectorField_iff
    {V₀ : Opens Q} {L₀ : TangentBundle I V₀ → ℝ} (hL₀ : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L₀)
    (Y₀ : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I V₀ → Type _)⟯) :
    SmoothTwoForm.IsHamiltonianVectorField
        (SmoothForm.mpullback (tangentOpensDiffeo (I := I) V₀).symm
          (tangentOpensDiffeo (I := I) V₀).symm.contMDiff (cartanTwoForm L₀ hL₀))
        ((energyContMDiffMap L₀ hL₀).comp (tangentOpensDiffeo (I := I) V₀).symm.toContMDiffMap)
        (pushforwardTangentOpenVectorField V₀ Y₀) ↔
      (cartanTwoForm L₀ hL₀).IsHamiltonianVectorField (lagrangianEnergy L₀) Y₀ := by
  let d := tangentOpensDiffeo (I := I) V₀
  constructor
  · intro hX
    have hpb := hX.mpullback d.contMDiff
      (fun p ↦ (((energyContMDiffMap L₀ hL₀).comp d.symm.toContMDiffMap).contMDiff
        (d p)).mdifferentiableAt (by simp))
      (fun p ↦ (pushforwardTangentOpenVectorField_apply_diffeo V₀ Y₀ p).symm)
    rw [SmoothForm.mpullback_mpullback_symm] at hpb
    have hE : (⇑((energyContMDiffMap L₀ hL₀).comp d.symm.toContMDiffMap)) ∘ d =
        lagrangianEnergy L₀ := funext fun p ↦ by
      rw [Function.comp_apply, ContMDiffMap.comp_apply]
      change energyContMDiffMap L₀ hL₀ (d.symm (d p)) = lagrangianEnergy L₀ p
      rw [d.symm_apply_apply, energyContMDiffMap_apply]
    rwa [hE] at hpb
  · intro hY
    exact hY.mpullback d.symm.contMDiff
      (fun w ↦ ((contMDiff_lagrangianEnergy (m := ∞) hL₀ le_rfl)
        (d.symm w)).mdifferentiableAt (by simp))
      (fun w ↦ d.symm.mfderiv_apply_mpullback (by simp) Y₀ w)

omit [IsManifold I ∞ Q] in
private theorem tangentOpenInclusion_tangentMap_inf_eq {ι : Type*} (V : ι → Opens Q)
    (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)) :
    tangentOpenInclusion (I := I) (V α) (tangentMap I I (Opens.inclusion inf_le_left) q) =
      tangentOpenInclusion (I := I) (V β) (tangentMap I I (Opens.inclusion inf_le_right) q) := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  rw [tangentOpenInclusion_apply, tangentOpenInclusion_apply, tangentMap, tangentMap,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply,
    Manifold.mfderiv_inclusion_apply, Manifold.mfderiv_inclusion_apply]

section TangentVectorFieldGluing
variable {ι : Type*} (V : ι → Opens Q)

private theorem pushforwardTangentOpenVectorField_overlap_agree
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q)))
    (α β : ι) (w : ↥(tangentOpens (I := I) (V α) ⊓ tangentOpens (I := I) (V β))) :
    Manifold.tangentSpaceOpenEquiv (I := I.tangent) (Opens.inclusion inf_le_left w)
        (pushforwardTangentOpenVectorField (V α) (Yloc α) (Opens.inclusion inf_le_left w)) =
      Manifold.tangentSpaceOpenEquiv (I := I.tangent) (Opens.inclusion inf_le_right w)
        (pushforwardTangentOpenVectorField (V β) (Yloc β) (Opens.inclusion inf_le_right w)) := by
  let q : TangentBundle I ↥(V α ⊓ V β) := TotalSpace.mk' E ⟨w.1.proj, w.2⟩ (w.1.2 : E)
  have hL : Opens.inclusion (inf_le_left :
      tangentOpens (I := I) (V α) ⊓ tangentOpens (I := I) (V β) ≤ tangentOpens (I := I) (V α)) w =
      tangentOpensDiffeo (I := I) (V α) (tangentMap I I (Opens.inclusion inf_le_left) q) := by
    apply Subtype.ext; rw [coe_tangentOpensDiffeo]
    refine TotalSpace.ext (by rw [proj_tangentOpenInclusion]; rfl) (heq_of_eq ?_)
    change (w.1.2 : E) = ((tangentOpenInclusion (I := I) (V α)
      (tangentMap I I (Opens.inclusion inf_le_left) q)).2 : E)
    rw [tangentOpenInclusion_apply, tangentMap, Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.mfderiv_inclusion_apply]
  have hR : Opens.inclusion (inf_le_right :
      tangentOpens (I := I) (V α) ⊓ tangentOpens (I := I) (V β) ≤ tangentOpens (I := I) (V β)) w =
      tangentOpensDiffeo (I := I) (V β) (tangentMap I I (Opens.inclusion inf_le_right) q) := by
    apply Subtype.ext; rw [coe_tangentOpensDiffeo]
    refine TotalSpace.ext (by rw [proj_tangentOpenInclusion]; rfl) (heq_of_eq ?_)
    change (w.1.2 : E) = ((tangentOpenInclusion (I := I) (V β)
      (tangentMap I I (Opens.inclusion inf_le_right) q)).2 : E)
    rw [tangentOpenInclusion_apply, tangentMap, Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.mfderiv_inclusion_apply]
  rw [hL, hR, tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField,
    tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField]
  exact hYagree α β q

/-- **Gluing local vector fields on `TV_α` to `ξ_L` on `TQ`**:
given local smooth vector fields `Yloc α` on `TV_α` agreeing on overlaps `T(V_α ∩ V_β)`,
glue them to a global smooth vector field `ξ_L` on `TQ`. -/
def conformalTangentVectorFieldGluing (hcover : ∀ x : Q, ∃ α, x ∈ V α)
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q))) :
    Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I Q → Type _)⟯ :=
  conformalVectorFieldGluing (fun α ↦ tangentOpens (I := I) (V α))
    (fun v ↦ let ⟨α, hα⟩ := hcover v.proj; ⟨α, (mem_tangentOpens (V α) v).mpr hα⟩)
    (fun α ↦ pushforwardTangentOpenVectorField (V α) (Yloc α))
    (pushforwardTangentOpenVectorField_overlap_agree V Yloc hYagree)

/-- Defining formula for `conformalTangentVectorFieldGluing`. -/
theorem conformalTangentVectorFieldGluing_def (hcover : ∀ x : Q, ∃ α, x ∈ V α)
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q))) :
    (conformalTangentVectorFieldGluing V hcover Yloc hYagree :
      (v : TangentBundle I Q) → TangentSpace I.tangent v) =
      conformalVectorFieldGluingVal (fun α ↦ tangentOpens (I := I) (V α))
        (fun v ↦ let ⟨α, hα⟩ := hcover v.proj; ⟨α, (mem_tangentOpens (V α) v).mpr hα⟩)
        (fun α ↦ pushforwardTangentOpenVectorField (V α) (Yloc α)) :=
  conformalVectorFieldGluing_def _ _ _ _

/-- Local restriction identity `\xi_L\vert_\alpha = Y_\alpha` for
`conformalTangentVectorFieldGluing`. -/
theorem conformalTangentVectorFieldGluing_comp_tangentOpenInclusion
    (hcover : ∀ x : Q, ∃ α, x ∈ V α)
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q)))
    (α : ι) (p : TangentBundle I (V α)) :
    conformalTangentVectorFieldGluing V hcover Yloc hYagree
        (tangentOpenInclusion (I := I) (V α) p) =
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α)) p (Yloc α p) := by
  have h1 := conformalVectorFieldGluing_coe_mem (fun α ↦ tangentOpens (I := I) (V α))
    (fun v ↦ let ⟨α, hα⟩ := hcover v.proj; ⟨α, (mem_tangentOpens (V α) v).mpr hα⟩)
    (fun α ↦ pushforwardTangentOpenVectorField (V α) (Yloc α))
    (pushforwardTangentOpenVectorField_overlap_agree V Yloc hYagree) α
    (tangentOpensDiffeo (I := I) (V α) p)
  rw [coe_tangentOpensDiffeo] at h1
  exact h1.trans (tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField (V α) (Yloc α) p)

/-- Whenever a global vector field `ξ_L` restricts to `Yloc α` on every `TV_α`, the local vector
fields automatically agree on overlaps `T(V_α ∩ V_β)`. -/
theorem conformalTangentVectorFieldGluing_overlap_eq
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (ξ_L : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I Q → Type _)⟯)
    (hξ : ∀ α (p : TangentBundle I (V α)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α)) p (Yloc α p) =
        ξ_L (tangentOpenInclusion (I := I) (V α) p))
    (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)) :
    mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
        (tangentMap I I (Opens.inclusion inf_le_left) q)
        (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
        (tangentMap I I (Opens.inclusion inf_le_right) q)
        (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q)) := by
  rw [hξ α _, hξ β _, tangentOpenInclusion_tangentMap_inf_eq]

end TangentVectorFieldGluing

section GluingCompatibility
variable {ι : Type*} (V : ι → Opens Q) (hcover : ∀ x : Q, ∃ α, x ∈ V α)
  (σ : (α : ι) → C^∞⟮I, V α; ℝ⟯) (Lloc : (α : ι) → TangentBundle I (V α) → ℝ)

/-- **Conformal gluing of local Lagrangians**: given an
open cover `{V α}` of `Q`, conformal factors `σ α`, and local Lagrangians `Lloc α` agreeing under
`e^{σ α} Lloc α = e^{σ β} Lloc β` on overlaps, glue them to a global Lagrangian `L : TQ → ℝ`. -/
def conformalLagrangianGluing (v : TangentBundle I Q) : ℝ :=
  Real.exp (σ (hcover v.proj).choose ⟨v.proj, (hcover v.proj).choose_spec⟩) *
    Lloc (hcover v.proj).choose
      ((tangentOpensDiffeo (V (hcover v.proj).choose)).symm ⟨v, (hcover v.proj).choose_spec⟩)

section WithOverlapCompat
variable
  (hcompat : ∀ (α β : ι) (p : TangentBundle I ↥(V α ⊓ V β)),
    Real.exp (σ α (Opens.inclusion inf_le_left p.proj)) *
        Lloc α (tangentMap I I (Opens.inclusion inf_le_left) p) =
      Real.exp (σ β (Opens.inclusion inf_le_right p.proj)) *
        Lloc β (tangentMap I I (Opens.inclusion inf_le_right) p))
include hcover hcompat

/-- **Local restriction formula `\label{loc-Lagrange}`**: `L|_α = e^{σ_α} L_α`. -/
theorem conformalLagrangianGluing_comp_tangentOpenInclusion (α : ι) (p : TangentBundle I (V α)) :
    conformalLagrangianGluing V hcover σ Lloc (tangentOpenInclusion (V α) p) =
      Real.exp (σ α p.proj) * Lloc α p := by
  dsimp only [conformalLagrangianGluing]
  set β := (hcover (tangentOpenInclusion (V α) p).proj).choose
  set hx : (tangentOpenInclusion (V α) p).proj ∈ V β :=
    (hcover (tangentOpenInclusion (V α) p).proj).choose_spec
  let q : TangentBundle I ↥(V α ⊓ V β) := TotalSpace.mk' E
    ⟨(p.proj : Q), ⟨p.proj.2, (proj_tangentOpenInclusion (V α) p) ▸ hx⟩⟩ (p.2 : E)
  have hqL : tangentMap I I (Opens.inclusion inf_le_left) q = p :=
    TotalSpace.ext (Subtype.ext rfl)
      (heq_of_eq <| by rw [tangentMap, Manifold.mfderiv_inclusion_apply])
  have hqR : tangentMap I I (Opens.inclusion inf_le_right) q = (tangentOpensDiffeo (V β)).symm
      (⟨tangentOpenInclusion (V α) p, hx⟩ : tangentOpens (I := I) (V β)) :=
    EquivLike.injective (tangentOpensDiffeo (V β)) <| by
      rw [(tangentOpensDiffeo (V β)).apply_symm_apply]; apply Subtype.ext
      rw [coe_tangentOpensDiffeo]; refine TotalSpace.ext
        ((proj_tangentOpenInclusion _ _).trans (proj_tangentOpenInclusion _ _).symm)
        (heq_of_eq ?_)
      change ((tangentOpenInclusion (V β)
        (tangentMap I I (Opens.inclusion inf_le_right) q)).2 : E) =
        ((tangentOpenInclusion (V α) p).2 : E)
      rw [tangentOpenInclusion_apply, tangentOpenInclusion_apply, tangentMap,
        Manifold.tangentSpaceOpenEquiv_apply, Manifold.mfderiv_inclusion_apply,
        Manifold.tangentSpaceOpenEquiv_apply]
  have hc := hcompat α β q
  rw [hqL, hqR, show Opens.inclusion inf_le_left q.proj = p.proj from Subtype.ext rfl,
    show Opens.inclusion inf_le_right q.proj = ⟨(tangentOpenInclusion (V α) p).proj, hx⟩ from
      Subtype.ext (proj_tangentOpenInclusion _ _).symm] at hc; exact hc.symm

/-- Smoothness of the conformally glued global Lagrangian `L : TQ → ℝ`. -/
theorem contMDiff_conformalLagrangianGluing
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) :
    ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (conformalLagrangianGluing V hcover σ Lloc) := by
  intro v; obtain ⟨α, hx⟩ := hcover v.proj
  have hchart := ((Real.contDiff_exp.contMDiff.comp (tangentBaseFactor (σ α)).contMDiff).mul
    (hLloc α)).comp (tangentOpensDiffeo (V α)).symm.contMDiff
  have heq : (fun w : tangentOpens (I := I) (V α) ↦ conformalLagrangianGluing V hcover σ Lloc
      w.1) = (fun p : TangentBundle I (V α) ↦ Real.exp (σ α p.proj) * Lloc α p) ∘
        (tangentOpensDiffeo (V α)).symm := funext fun w ↦ by
    have hpt : tangentOpenInclusion (I := I) (V α) ((tangentOpensDiffeo (V α)).symm w) = w.1 := by
      rw [← coe_tangentOpensDiffeo, (tangentOpensDiffeo (V α)).apply_symm_apply w]
    rw [Function.comp_apply, ← hpt]
    exact conformalLagrangianGluing_comp_tangentOpenInclusion V hcover σ Lloc hcompat α _
  exact (contMDiffAt_subtype_iff (x := (⟨v, hx⟩ : tangentOpens (I := I) (V α)))).mp
    (heq ▸ hchart (⟨v, hx⟩ : tangentOpens (I := I) (V α)))

private theorem localConformalLagrangian_conformalGluing_eq (α : ι) :
    localConformalLagrangian (σ α)
      (conformalLagrangianGluing V hcover σ Lloc ∘ tangentOpenInclusion (V α)) = Lloc α :=
  funext fun p ↦ by
    rw [localConformalLagrangian_apply, Function.comp_apply,
      conformalLagrangianGluing_comp_tangentOpenInclusion V hcover σ Lloc hcompat,
      ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Gluing Cartan one-forms**: on every chart `TV_α`, the global
Cartan one-form restricts to `e^{σ_α} θ_{L_α}`. -/
theorem mpullback_tangentOpenInclusion_cartanForm_conformalGluing
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (α : ι) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) (V α))
      (contMDiff_tangentOpenInclusion (V α)) (cartanForm (conformalLagrangianGluing V hcover σ
        Lloc) (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)) =
      expSMulEquiv 1 (tangentBaseFactor (σ α)) 1 (cartanForm (Lloc α) (hLloc α)) := by
  have hL := contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc
  rw [mpullback_tangentOpenInclusion_cartanForm,
    ← expSMulEquiv_cartanForm_localConformalLagrangian (σ α)
      (hL.comp (contMDiff_tangentOpenInclusion (V α)))]
  congr 1; exact cartanForm_congr _ _
    (localConformalLagrangian_conformalGluing_eq V hcover σ Lloc hcompat α)

/-- **Overlap compatibility for Cartan one-forms**: `e^{σ_α} θ_α = e^{σ_β} θ_β`
on `T(V_α ∩ V_β)`. -/
theorem conformalLagrangianGluing_overlap_cartanForm
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (α β : ι) :
    SmoothForm.mpullback (tangentMap I I (Opens.inclusion (inf_le_left : V α ⊓ V β ≤ V α)))
        ((contMDiff_inclusion inf_le_left (n := ∞)).contMDiff_tangentMap (by simp))
        (expSMulEquiv 1 (tangentBaseFactor (σ α)) 1 (cartanForm (Lloc α) (hLloc α))) =
      SmoothForm.mpullback (tangentMap I I (Opens.inclusion (inf_le_right : V α ⊓ V β ≤ V β)))
        ((contMDiff_inclusion inf_le_right (n := ∞)).contMDiff_tangentMap (by simp))
        (expSMulEquiv 1 (tangentBaseFactor (σ β)) 1 (cartanForm (Lloc β) (hLloc β))) := by
  rw [← mpullback_tangentOpenInclusion_cartanForm_conformalGluing V hcover σ Lloc hcompat hLloc α,
    ← mpullback_tangentOpenInclusion_cartanForm_conformalGluing V hcover σ Lloc hcompat hLloc β,
    mpullback_tangentMap_mpullback_tangentOpenInclusion inf_le_left,
    mpullback_tangentMap_mpullback_tangentOpenInclusion inf_le_right]

/-- **Gluing energy**: `E_L|_α = e^{σ_α} E_{L_α}`. -/
theorem lagrangianEnergy_conformalGluing_comp_tangentOpenInclusion (α : ι)
    (p : TangentBundle I (V α)) : lagrangianEnergy (conformalLagrangianGluing V hcover σ Lloc)
      (tangentOpenInclusion (V α) p) = Real.exp (σ α p.proj) * lagrangianEnergy (Lloc α) p := by
  have hres := lagrangianEnergy_localConformalLagrangian (σ α)
    (conformalLagrangianGluing V hcover σ Lloc ∘ tangentOpenInclusion (V α)) p
  rw [localConformalLagrangian_conformalGluing_eq V hcover σ Lloc hcompat α,
    lagrangianEnergy_comp_tangentOpenInclusion] at hres
  have hmul := congrArg (Real.exp (σ α p.proj) * ·) hres.symm
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

/-- **Gluing LCS Poincaré–Cartan two-forms**: given a global closed
one-form `ϑ` restricting to `d(σ_α)` on `V_α`, `ω_{π^* ϑ}` restricts to `e^{σ_α} ω_{L_α}` on
every `TV_α`. -/
theorem mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α))) (α : ι) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) (V α))
      (contMDiff_tangentOpenInclusion (V α)) (lcsCartanTwoForm (tangentPullbackLeeForm ϑ)
        (conformalLagrangianGluing V hcover σ Lloc)
        (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)) =
      expSMulEquiv 2 (tangentBaseFactor (σ α)) 1 (cartanTwoForm (Lloc α) (hLloc α)) := by
  rw [lcsCartanTwoForm_def, map_neg, mpullback_lichnerowiczDerivₗ,
    mpullback_tangentOpenInclusion_tangentPullbackLeeForm (V α) (σ α) ϑ (hϑ α),
    mpullback_tangentOpenInclusion_cartanForm, ← lcsCartanTwoForm_def,
    lcsCartanTwoForm_tangentLeeForm_eq_expSMul (σ α)]
  congr 1; exact cartanTwoForm_congr _ _
    (localConformalLagrangian_conformalGluing_eq V hcover σ Lloc hcompat α)

/-- **Overlap compatibility for Poincaré–Cartan two-forms**:
`e^{σ_α} ω_α = e^{σ_β} ω_β` on `T(V_α ∩ V_β)`. -/
theorem conformalLagrangianGluing_overlap_cartanTwoForm
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α))) (α β : ι) :
    SmoothForm.mpullback (tangentMap I I (Opens.inclusion (inf_le_left : V α ⊓ V β ≤ V α)))
        ((contMDiff_inclusion inf_le_left (n := ∞)).contMDiff_tangentMap (by simp))
        (expSMulEquiv 2 (tangentBaseFactor (σ α)) 1 (cartanTwoForm (Lloc α) (hLloc α))) =
      SmoothForm.mpullback (tangentMap I I (Opens.inclusion (inf_le_right : V α ⊓ V β ≤ V β)))
        ((contMDiff_inclusion inf_le_right (n := ∞)).contMDiff_tangentMap (by simp))
        (expSMulEquiv 2 (tangentBaseFactor (σ β)) 1 (cartanTwoForm (Lloc β) (hLloc β))) := by
  rw [← mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing V hcover σ Lloc hcompat
      hLloc ϑ hϑ α, ← mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing V hcover σ
      Lloc hcompat hLloc ϑ hϑ β, mpullback_tangentMap_mpullback_tangentOpenInclusion inf_le_left,
    mpullback_tangentMap_mpullback_tangentOpenInclusion inf_le_right]

/-- **Global LCS structure from an open cover of regular local Lagrangians**: if regular local
Lagrangians `Lloc α` satisfy `e^{σ_α} L_α = e^{σ_β} L_β` and `ϑ|_α = dσ_α`, then
`(π^* ϑ, ω_{π^* ϑ})` is LCS on `TQ`. -/
theorem isLocallyConformalSymplectic_lcsCartanTwoForm_of_openCover [CompleteSpace E]
    [I.Boundaryless] (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α))
    (hreg : ∀ α, IsRegularLagrangian (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α))) :
    SmoothTwoForm.IsLocallyConformalSymplectic (tangentPullbackLeeForm ϑ)
      (lcsCartanTwoForm (tangentPullbackLeeForm ϑ) (conformalLagrangianGluing V hcover σ Lloc)
        (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)) :=
  isLocallyConformalSymplectic_of_tangentOpenCover V hcover σ (fun α ↦ cartanTwoForm (Lloc α)
    (hLloc α)) (fun α ↦ (hreg α).isSymplectic_cartanTwoForm (hLloc α)) _ _
    (fun α ↦ mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing V hcover σ Lloc
      hcompat hLloc ϑ hϑ α)
    (fun α ↦ mpullback_tangentOpenInclusion_tangentPullbackLeeForm (V α) (σ α) ϑ (hϑ α))

/-- **Local Poincaré–Cartan decomposition**:
`ω_L|_α = -dσ_α ∧ (e^{σ_α} θ_α) + e^{σ_α} ω_α`. -/
theorem mpullback_tangentOpenInclusion_cartanTwoForm_conformalGluing
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (α : ι) :
    SmoothForm.mpullback (tangentOpenInclusion (I := I) (V α))
        (contMDiff_tangentOpenInclusion (V α))
        (cartanTwoForm (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)) =
      -SmoothForm.wedge (tangentLeeForm (σ α))
          (expSMulEquiv 1 (tangentBaseFactor (σ α)) 1 (cartanForm (Lloc α) (hLloc α))) +
        expSMulEquiv 2 (tangentBaseFactor (σ α)) 1 (cartanTwoForm (Lloc α) (hLloc α)) := by
  have hL := contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc
  rw [mpullback_tangentOpenInclusion_cartanTwoForm, cartanTwoForm_eq_neg_wedge_add_expSMul (σ α)]
  have hres := localConformalLagrangian_conformalGluing_eq V hcover σ Lloc hcompat α
  have hc1 := cartanForm_congr (contMDiff_localConformalLagrangian (σ α)
    (hL.comp (contMDiff_tangentOpenInclusion (V α)))) (hLloc α) hres
  have hc2 := cartanTwoForm_congr (contMDiff_localConformalLagrangian (σ α)
    (hL.comp (contMDiff_tangentOpenInclusion (V α)))) (hLloc α) hres
  rw [hc1, hc2]

/-- **Bundled global energy relation**: `E_L|_α = e^{σ_α} E_{L_α}` as
smooth maps on `TV_α`. -/
theorem energyContMDiffMap_conformalGluing_comp_tangentOpenInclusion
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (α : ι) :
    (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
        (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)).comp
        ⟨tangentOpenInclusion (I := I) (V α), contMDiff_tangentOpenInclusion (V α)⟩ =
      expContMDiffMap (tangentBaseFactor (σ α)) * energyContMDiffMap (Lloc α) (hLloc α) := by
  ext p
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, expContMDiffMap_apply,
    tangentBaseFactor_apply, energyContMDiffMap_apply]
  exact lagrangianEnergy_conformalGluing_comp_tangentOpenInclusion V hcover σ Lloc hcompat α p

private theorem energyContMDiffMap_conformalGluing_comp_subtype_val
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (α : ι) :
    (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
        (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc) :
          TangentBundle I Q → ℝ) ∘
        (Subtype.val : tangentOpens (I := I) (V α) → TangentBundle I Q) =
      expContMDiffMap ((tangentBaseFactor (σ α)).comp
          (tangentOpensDiffeo (I := I) (V α)).symm.toContMDiffMap) *
        (energyContMDiffMap (Lloc α) (hLloc α)).comp
          (tangentOpensDiffeo (I := I) (V α)).symm.toContMDiffMap := by
  funext w
  have hpt : tangentOpenInclusion (I := I) (V α) ((tangentOpensDiffeo (I := I) (V α)).symm w) =
      w.1 := by
    rw [← coe_tangentOpensDiffeo, (tangentOpensDiffeo (I := I) (V α)).apply_symm_apply w]
  rw [Function.comp_apply, energyContMDiffMap_apply, Pi.mul_apply, expContMDiffMap_apply,
    ContMDiffMap.comp_apply, ContMDiffMap.comp_apply]
  change _ = Real.exp (tangentBaseFactor (σ α) ((tangentOpensDiffeo (I := I) (V α)).symm w)) *
    energyContMDiffMap (Lloc α) (hLloc α) ((tangentOpensDiffeo (I := I) (V α)).symm w)
  rw [tangentBaseFactor_apply, energyContMDiffMap_apply, ← hpt]
  exact lagrangianEnergy_conformalGluing_comp_tangentOpenInclusion V hcover σ Lloc hcompat α _

/-- **Open-cover LCEL ↔ local EL equivalence (`\label{locEL}` ↔ `\label{LCEL-global}`)**:
`ι_{ξ_L} ω_φ = d_φ E_L` holds globally on `TQ` iff `ι_{Y_α} ω_{L_α} = d E_{L_α}` holds on
every `TV_α`, provided `ξ_L|_α = Y_α`. -/
theorem isLCSHamiltonianVectorField_lcsCartanTwoForm_of_openCover
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α)))
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (ξ_L : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I Q → Type _)⟯)
    (hξ : ∀ α (p : TangentBundle I (V α)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α)) p (Yloc α p) =
        ξ_L (tangentOpenInclusion (I := I) (V α) p)) :
    IsLCSHamiltonianVectorField (tangentPullbackLeeForm ϑ)
        (lcsCartanTwoForm (tangentPullbackLeeForm ϑ)
          (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        ξ_L ↔
      ∀ α, (cartanTwoForm (Lloc α) (hLloc α)).IsHamiltonianVectorField
        (lagrangianEnergy (Lloc α)) (Yloc α) := by
  have hopen := isLCSHamiltonianVectorField_of_openCover
    (fun α ↦ tangentOpens (I := I) (V α))
    (fun v ↦ let ⟨α, hα⟩ := hcover v.proj; ⟨α, (mem_tangentOpens (V α) v).mpr hα⟩)
    (fun α ↦ (tangentBaseFactor (σ α)).comp (tangentOpensDiffeo (I := I) (V α)).symm.toContMDiffMap)
    (fun α ↦ SmoothForm.mpullback (tangentOpensDiffeo (I := I) (V α)).symm
      (tangentOpensDiffeo (I := I) (V α)).symm.contMDiff (cartanTwoForm (Lloc α) (hLloc α)))
    (fun α ↦ (energyContMDiffMap (Lloc α) (hLloc α)).comp
      (tangentOpensDiffeo (I := I) (V α)).symm.toContMDiffMap)
    (fun α ↦ pushforwardTangentOpenVectorField (V α) (Yloc α))
    (lcsCartanTwoForm (tangentPullbackLeeForm ϑ) (conformalLagrangianGluing V hcover σ Lloc)
      (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
    (tangentPullbackLeeForm ϑ)
    (fun α ↦ mpullback_subtype_val_tangentOpens_eq_expSMul (V α) (σ α)
      (cartanTwoForm (Lloc α) (hLloc α)) _
      (mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing V hcover σ Lloc hcompat
        hLloc ϑ hϑ α))
    (fun α ↦ mpullback_subtype_val_tangentOpens_leeForm_eq (V α) (σ α) _
      (mpullback_tangentOpenInclusion_tangentPullbackLeeForm (V α) (σ α) ϑ (hϑ α)))
    (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
      (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
    ξ_L
    (energyContMDiffMap_conformalGluing_comp_subtype_val V hcover σ Lloc hcompat hLloc)
    (fun α w ↦ by
      let d := tangentOpensDiffeo (I := I) (V α)
      let p := d.symm w
      have hw : w = d p := (d.apply_symm_apply w).symm
      rw [hw, tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField, hξ α p,
        coe_tangentOpensDiffeo])
  exact hopen.trans (forall_congr' fun α ↦
    isHamiltonianVectorField_pushforwardTangentOpenVectorField_iff (hLloc α) (Yloc α))

/-- **Glued open-cover LCEL ↔ local EL equivalence (`\label{locEL}` ↔ `\label{LCEL-global}`)**:
specialization of `isLCSHamiltonianVectorField_lcsCartanTwoForm_of_openCover` to
`ξ_L = conformalTangentVectorFieldGluing V hcover Yloc hYagree`. -/
theorem isLCSHamiltonianVectorField_lcsCartanTwoForm_conformalGluing
    (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α)))
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q))) :
    IsLCSHamiltonianVectorField (tangentPullbackLeeForm ϑ)
        (lcsCartanTwoForm (tangentPullbackLeeForm ϑ)
          (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        (conformalTangentVectorFieldGluing V hcover Yloc hYagree) ↔
      ∀ α, (cartanTwoForm (Lloc α) (hLloc α)).IsHamiltonianVectorField
        (lagrangianEnergy (Lloc α)) (Yloc α) :=
  isLCSHamiltonianVectorField_lcsCartanTwoForm_of_openCover V hcover σ Lloc hcompat hLloc ϑ hϑ
    Yloc (conformalTangentVectorFieldGluing V hcover Yloc hYagree)
    (fun α p ↦ (conformalTangentVectorFieldGluing_comp_tangentOpenInclusion
      V hcover Yloc hYagree α p).symm)

/-- **Automatic gluing for regular local Euler–Lagrange fields**: under `[CompleteSpace E]` and
`[I.Boundaryless]`, regular local Euler–Lagrange vector fields `Yloc α` automatically agree on
overlaps and glue to a global LCEL vector field `ξ_L` on `TQ`. -/
theorem exists_isLCSHamiltonianVectorField_lcsCartanTwoForm_of_regular [CompleteSpace E]
    [I.Boundaryless] (hLloc : ∀ α, ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (Lloc α))
    (hreg : ∀ α, IsRegularLagrangian (Lloc α)) (ϑ : SmoothForm I Q ℝ 1)
    (hϑ : ∀ α, SmoothForm.mpullback (Subtype.val : V α → Q) contMDiff_subtype_val ϑ =
      mextDerivₗ I 0 (SmoothForm.ofFunction (σ α)))
    (Yloc : (α : ι) → Cₛ^∞⟮I.tangent; E × E,
      (TangentSpace I.tangent : TangentBundle I (V α) → Type _)⟯)
    (hloc : ∀ α, (cartanTwoForm (Lloc α) (hLloc α)).IsHamiltonianVectorField
      (lagrangianEnergy (Lloc α)) (Yloc α)) :
    ∃ ξ_L : Cₛ^∞⟮I.tangent; E × E, (TangentSpace I.tangent : TangentBundle I Q → Type _)⟯,
      IsLCSHamiltonianVectorField (tangentPullbackLeeForm ϑ)
        (lcsCartanTwoForm (tangentPullbackLeeForm ϑ)
          (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        (energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
          (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc))
        ξ_L ∧
      ∀ α (p : TangentBundle I (V α)),
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α)) p (Yloc α p) =
          ξ_L (tangentOpenInclusion (I := I) (V α) p) := by
  let Ω := lcsCartanTwoForm (tangentPullbackLeeForm ϑ)
    (conformalLagrangianGluing V hcover σ Lloc)
    (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)
  let φ := tangentPullbackLeeForm ϑ
  let H := energyContMDiffMap (conformalLagrangianGluing V hcover σ Lloc)
    (contMDiff_conformalLagrangianGluing V hcover σ Lloc hcompat hLloc)
  have hLCS := isLocallyConformalSymplectic_lcsCartanTwoForm_of_openCover V hcover σ Lloc hcompat
    hLloc hreg ϑ hϑ
  have heval (γ : ι) (p : TangentBundle I (V γ))
      (w : TangentSpace I.tangent (tangentOpenInclusion (I := I) (V γ) p)) :
      SmoothBundleForm.eval₂ Ω (tangentOpenInclusion (I := I) (V γ) p)
          (mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V γ)) p (Yloc γ p)) w =
        mvfderiv I.tangent H (tangentOpenInclusion (I := I) (V γ) p) w -
          H (tangentOpenInclusion (I := I) (V γ) p) *
            φ.1 (tangentOpenInclusion (I := I) (V γ) p) ![w] := by
    let d := tangentOpensDiffeo (I := I) (V γ)
    let σ' := (tangentBaseFactor (σ γ)).comp d.symm.toContMDiffMap
    let Ω' := SmoothForm.mpullback d.symm d.symm.contMDiff (cartanTwoForm (Lloc γ) (hLloc γ))
    let H' := (energyContMDiffMap (Lloc γ) (hLloc γ)).comp d.symm.toContMDiffMap
    let X' := pushforwardTangentOpenVectorField (V γ) (Yloc γ)
    have hX' := (isHamiltonianVectorField_pushforwardTangentOpenVectorField_iff (hLloc γ)
      (Yloc γ)).mpr (hloc γ)
    have hLCS' := (isLCSHamiltonianVectorField_expSMul_iff σ' H' Ω' X').mpr hX'
    rw [← mpullback_subtype_val_tangentOpens_leeForm_eq (V γ) (σ γ) φ
        (mpullback_tangentOpenInclusion_tangentPullbackLeeForm (V γ) (σ γ) ϑ (hϑ γ)),
      ← mpullback_subtype_val_tangentOpens_eq_expSMul (V γ) (σ γ)
        (cartanTwoForm (Lloc γ) (hLloc γ)) Ω
        (mpullback_tangentOpenInclusion_lcsCartanTwoForm_conformalGluing V hcover σ Lloc hcompat
          hLloc ϑ hϑ γ),
      show expContMDiffMap σ' * H' = H.comp ⟨Subtype.val, contMDiff_subtype_val⟩ from
        (ContMDiffMap.ext fun y ↦ congrFun
          (energyContMDiffMap_conformalGluing_comp_subtype_val V hcover σ Lloc hcompat
            hLloc γ) y).symm] at hLCS'
    let w' : TangentSpace I.tangent (d p) := (w : E × E)
    have hpt := (isLCSHamiltonianVectorField_iff_eval₂ _ _ _ _).mp hLCS' (d p) w'
    have hΩpt : SmoothBundleForm.eval₂ (SmoothForm.mpullback
        (Subtype.val : tangentOpens (I := I) (V γ) → TangentBundle I Q) contMDiff_subtype_val Ω)
        (d p) (X' (d p)) w' =
        SmoothBundleForm.eval₂ Ω (d p).1
          ((mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V γ)) p (Yloc γ p) :
            E × E) : TangentSpace I.tangent (d p).1)
          (w : E × E) := by
      dsimp only [X', d]
      rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ← tangentSpaceOpenEquiv_pushforwardTangentOpenVectorField (V γ) (Yloc γ) p,
        Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply]
    have hdH : mvfderiv I.tangent (H.comp ⟨Subtype.val, contMDiff_subtype_val⟩) (d p) w' =
        mvfderiv I.tangent H (d p).1 (w : E × E) := by
      change mvfderiv I.tangent (H ∘ (Subtype.val : tangentOpens (I := I) (V γ) →
        TangentBundle I Q)) (d p) w' = _
      rw [mvfderiv_comp_apply (d p) ((H.contMDiff _).mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero), Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply]
    have hφpt : (SmoothForm.mpullback (Subtype.val : tangentOpens (I := I) (V γ) →
        TangentBundle I Q) contMDiff_subtype_val φ).1 (d p) ![w'] =
        φ.1 (d p).1 ![((w : E × E) : TangentSpace I.tangent (d p).1)] := by
      rw [SmoothForm.mpullback_apply]; congr 1; funext i
      rw [Fin.fin_one_eq_zero i, Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Matrix.cons_val_zero, Manifold.tangentSpaceOpenEquiv_apply]; rfl
    have hHpt : (H.comp ⟨Subtype.val, contMDiff_subtype_val⟩) (d p) = H (d p).1 := rfl
    rw [hΩpt, hdH, hφpt, hHpt] at hpt
    have htransport (x₁ x₂ : TangentBundle I Q) (hx : x₁ = x₂) (u v : E × E) :
        (SmoothBundleForm.eval₂ Ω x₁ u v =
          mvfderiv I.tangent H x₁ v - H x₁ * φ.1 x₁ ![v]) →
        (SmoothBundleForm.eval₂ Ω x₂ u v =
          mvfderiv I.tangent H x₂ v - H x₂ * φ.1 x₂ ![v]) := fun h ↦ by subst hx; exact h
    exact htransport (d p).1 (tangentOpenInclusion (I := I) (V γ) p)
      (coe_tangentOpensDiffeo (V γ) p) _ w hpt
  have hYagree : ∀ (α β : ι) (q : TangentBundle I ↥(V α ⊓ V β)),
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α))
          (tangentMap I I (Opens.inclusion inf_le_left) q)
          (Yloc α (tangentMap I I (Opens.inclusion inf_le_left) q)) =
        mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β))
          (tangentMap I I (Opens.inclusion inf_le_right) q)
          (Yloc β (tangentMap I I (Opens.inclusion inf_le_right) q)) := by
    intro α β q
    let pα := tangentMap I I (Opens.inclusion inf_le_left) q
    let pβ := tangentMap I I (Opens.inclusion inf_le_right) q
    let uα : TangentSpace I.tangent (tangentOpenInclusion (I := I) (V α) pα) :=
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V α)) pα (Yloc α pα)
    let uβ : TangentSpace I.tangent (tangentOpenInclusion (I := I) (V β) pβ) :=
      mfderiv I.tangent I.tangent (tangentOpenInclusion (I := I) (V β)) pβ (Yloc β pβ)
    let uβ' : TangentSpace I.tangent (tangentOpenInclusion (I := I) (V α) pα) := (uβ : E × E)
    have hv := tangentOpenInclusion_tangentMap_inf_eq V α β q
    have hcongr (v₁ v₂ : TangentBundle I Q) (hv' : v₁ = v₂) (u : E × E) (w : E × E) :
        SmoothBundleForm.eval₂ Ω v₁ u w = SmoothBundleForm.eval₂ Ω v₂ u w := by
      subst hv'; rfl
    have hsub : uα - uβ' = 0 :=
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hLCS.isNondegenerate)
        (tangentOpenInclusion (I := I) (V α) pα) (uα - uβ') fun w ↦ by
        have h1 := heval α pα w
        have h2 := heval β pβ w
        rw [← hcongr _ _ hv uβ w] at h2
        have hlin : SmoothBundleForm.eval₂ Ω (tangentOpenInclusion (I := I) (V α) pα)
            (uα - uβ') w =
            SmoothBundleForm.eval₂ Ω (tangentOpenInclusion (I := I) (V α) pα) uα w -
              SmoothBundleForm.eval₂ Ω (tangentOpenInclusion (I := I) (V α) pα) uβ' w := by
          rw [← SmoothTwoForm.flat_apply, ← SmoothTwoForm.flat_apply, ← SmoothTwoForm.flat_apply,
            map_sub, sub_apply]
        rw [hlin, h1, h2]
        have hrhs : mvfderiv I.tangent H (tangentOpenInclusion (I := I) (V α) pα) w -
            H (tangentOpenInclusion (I := I) (V α) pα) *
              φ.1 (tangentOpenInclusion (I := I) (V α) pα) ![w] =
            mvfderiv I.tangent H (tangentOpenInclusion (I := I) (V β) pβ) w -
              H (tangentOpenInclusion (I := I) (V β) pβ) *
                φ.1 (tangentOpenInclusion (I := I) (V β) pβ) ![w] := by
          have hsub_rhs (v₁ v₂ : TangentBundle I Q) (hv' : v₁ = v₂) :
              mvfderiv I.tangent H v₁ w - H v₁ * φ.1 v₁ ![w] =
                mvfderiv I.tangent H v₂ w - H v₂ * φ.1 v₂ ![w] := by subst hv'; rfl
          exact hsub_rhs _ _ hv
        rw [hrhs, sub_self]
    exact sub_eq_zero.mp hsub
  refine ⟨conformalTangentVectorFieldGluing V hcover Yloc hYagree,
    (isLCSHamiltonianVectorField_lcsCartanTwoForm_conformalGluing V hcover σ Lloc hcompat
      hLloc ϑ hϑ Yloc hYagree).mpr hloc,
    fun α p ↦ (conformalTangentVectorFieldGluing_comp_tangentOpenInclusion
      V hcover Yloc hYagree α p).symm⟩

end WithOverlapCompat
end GluingCompatibility
end TangentOpenGluing

end Papers.arxiv_2403_00312

end
