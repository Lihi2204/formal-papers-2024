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
public import Papers.arxiv_2403_00312.ContinuousLCS
public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Coordinate Realizations of Locally Conformally Lagrangian Dynamics

Formalization of the coordinate-space (`E × E` and `(Fin n → ℝ) × (Fin n → ℝ)`) constructions
and joint non-vacuity witness in Section 2.2 of Oğul Esen, Ayten Gezici,
and Hasan Gümral, *Discrete Dynamics on Locally Conformal Framework* (`arXiv:2403.00312v1`),
built on canonical `TauCeti` and `PaperLib` smooth forms and Euler–Lagrange / LCS APIs under
standard Lean axioms.

## Main results

1. **Coordinate and normed-space realizations (`E × E` and `(Fin n → ℝ) × (Fin n → ℝ)`)**:
   - Linear Cartan forms (`linearCartanOneForm`, `linearCartanTwoForm`),
     `eval₂_linearCartanTwoForm`, and Darboux formula matching `\label{loc-PC}`, plus regularity ↔
     symplecticity in finite dimensions (`isSymplectic_linearCartanTwoForm_iff`).
   - Classical Euler–Lagrange equivalence and locally
     conformally Euler–Lagrange equivalence, plus
     constant-`σ` reduction to Euler–Lagrange.
2. **Joint non-vacuity witness on `ℝ`**:
   - Regular Lagrangian `L(q, v) = (1/2) e^q v^2`, conformal factor `σ(q) = q`, genuine LCS
     structure with nonzero Lee form, LCEL vector field `ξ(q, v) = (v, 0)`, and trajectory
     `q(t) = q₀ + v₀ t` (`lcelWitness_properties`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00312

open TauCeti
open scoped ContDiff Manifold

/-! ### Section 2: Coordinate Realizations (`E × E` and `(Fin n → ℝ) × (Fin n → ℝ)`) -/

section CoordinateLCEL

section
variable {E : Type*}
/-- Local conformally rescaled Lagrangian `L_α(q, v) = e^{-σ(q)} L(q, v)` on `E × E`. -/
def linearLocalConformalLagrangian (σ : E → ℝ) (L : E × E → ℝ) (x : E × E) : ℝ :=
  Real.exp (-σ x.1) * L x
/-- Defining formula for `linearLocalConformalLagrangian`. -/
theorem linearLocalConformalLagrangian_def (σ : E → ℝ) (L : E × E → ℝ) :
    linearLocalConformalLagrangian σ L = fun x ↦ Real.exp (-σ x.1) * L x := by rfl
/-- Pointwise evaluation of `linearLocalConformalLagrangian`. -/
@[simp, grind =] theorem linearLocalConformalLagrangian_apply (σ : E → ℝ) (L : E × E → ℝ)
    (x : E × E) : linearLocalConformalLagrangian σ L x = Real.exp (-σ x.1) * L x := by rfl
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def sndSliceCLM : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)

private theorem hasFDerivAt_sndSlice_fderiv {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) (x : E × E) :
    HasFDerivAt (fun y : E × E ↦ fderiv ℝ (fun v ↦ L (y.1, v)) y.2)
      (sndSliceCLM.comp (fderiv ℝ (fderiv ℝ L) x)) x := by
  rw [show (fun y : E × E ↦ fderiv ℝ (fun v ↦ L (y.1, v)) y.2) = fun y ↦ sndSliceCLM
    (fderiv ℝ L y) from funext fun y ↦ TauCeti.fderiv_slice_right (hL.differentiable (by simp) y)]
  exact (sndSliceCLM (E := E)).hasFDerivAt.comp x
    (((hL.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt

private theorem fin_clm_eq_sum {n : ℕ} (f : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    f w = ∑ i : Fin n, w i * f (Pi.single i 1) := by
  conv_lhs => rw [show w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) from
    funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private theorem fin_bilin_sum {n : ℕ}
    (B : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ)
    (p₁ p₂ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) (a b : Fin n → ℝ) :
    B (p₁ b) (p₂ a) = ∑ i : Fin n, ∑ j : Fin n,
      B (p₁ (Pi.single j 1)) (p₂ (Pi.single i 1)) * (a i * b j) := by
  change ((B (p₁ b)).comp p₂) a = _; rw [fin_clm_eq_sum ((B (p₁ b)).comp p₂)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change a i * (B.flip (p₂ (Pi.single i 1)) ∘SL p₁) b = _
  rw [fin_clm_eq_sum (B.flip (p₂ (Pi.single i 1)) ∘SL p₁), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply]
    ring

/-- Smoothness of the linear Legendre map `FL(q, v) = (q, ∂_v L(q, v))` for `C^∞` `L`. -/
theorem contDiff_linearLegendreMap {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (linearLegendreMap L) := by
  rw [show linearLegendreMap L = fun x : E × E ↦ (x.1, sndSliceCLM (fderiv ℝ L x)) from
    funext fun x ↦ Prod.ext (TauCeti.linearLegendreMap_fst L x)
      ((linearLegendreMap_snd L x).trans (TauCeti.fderiv_slice_right
        (hL.differentiable (by simp) x)))]
  exact contDiff_fst.prodMk
    ((sndSliceCLM (E := E)).contDiff.comp (hL.fderiv_right (m := ∞) (by simp)))

/-- Local Poincaré–Cartan one-form `θ_L = (FL)^* Θ` on `E × E`. -/
def linearCartanOneForm {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  SmoothForm.mpullback (linearLegendreMap L) (contDiff_linearLegendreMap hL).contMDiff
    (localLiouvilleForm E)
/-- Defining formula for `linearCartanOneForm`. -/
theorem linearCartanOneForm_def {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    linearCartanOneForm hL = SmoothForm.mpullback (linearLegendreMap L)
      (contDiff_linearLegendreMap hL).contMDiff (localLiouvilleForm E) := by rfl

/-- Pointwise evaluation of `linearCartanOneForm`. -/
@[simp, grind =] theorem linearCartanOneForm_apply {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (x : E × E) (ξ : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) : (linearCartanOneForm hL).1 x ξ =
      fderiv ℝ (fun v ↦ L (x.1, v)) x.2 (NormedSpace.fromTangentSpace x (ξ 0)).1 := by
  rw [linearCartanOneForm_def, SmoothForm.mpullback_apply, localLiouvilleForm_apply,
    linearLegendreMap_snd]
  have h2 : fderiv ℝ (Prod.fst ∘ linearLegendreMap L) x (NormedSpace.fromTangentSpace x (ξ 0)) =
      (NormedSpace.fromTangentSpace x (ξ 0)).1 := by
    rw [show Prod.fst ∘ linearLegendreMap L = Prod.fst from
      funext fun y ↦ TauCeti.linearLegendreMap_fst L y, fderiv_fst]; rfl
  rw [fderiv_comp x differentiableAt_fst ((contDiff_linearLegendreMap hL).differentiable
    (by simp) x), ContinuousLinearMap.comp_apply, fderiv_fst] at h2
  congr 1; rw [mfderiv_eq_fderiv]; exact h2

/-- Local Poincaré–Cartan two-form `ω_L = -dθ_L` on `E × E`. -/
def linearCartanTwoForm {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    SmoothTwoForm 𝓘(ℝ, E × E) (E × E) := -mextDerivₗ 𝓘(ℝ, E × E) 1 (linearCartanOneForm hL)
/-- Defining formula for `linearCartanTwoForm`. -/
theorem linearCartanTwoForm_def {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    linearCartanTwoForm hL = -mextDerivₗ 𝓘(ℝ, E × E) 1 (linearCartanOneForm hL) := by rfl

/-- Pullback identity `ω_L = (FL)^* Ω_Q` on `E × E`. -/
theorem linearCartanTwoForm_eq_mpullback {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    linearCartanTwoForm hL = SmoothForm.mpullback (linearLegendreMap L)
      (contDiff_linearLegendreMap hL).contMDiff (localSymplecticForm E) := by
  rw [linearCartanTwoForm_def, linearCartanOneForm_def, localSymplecticForm_def, map_neg,
    SmoothForm.mextDerivₗ_mpullback]

private theorem fderiv_linearLegendreMap_apply {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (x w : E × E) : fderiv ℝ (linearLegendreMap L) x w =
      (w.1, (fderiv ℝ (fderiv ℝ L) x w).comp (ContinuousLinearMap.inr ℝ E E)) := by
  rw [show linearLegendreMap L = fun y : E × E ↦ (y.1, fderiv ℝ (fun v ↦ L (y.1, v)) y.2)
    from funext fun y ↦ Prod.ext (TauCeti.linearLegendreMap_fst L y) (linearLegendreMap_snd L y),
    (hasFDerivAt_fst.prodMk (hasFDerivAt_sndSlice_fderiv hL x)).fderiv]; rfl

/-- **Local Poincaré–Cartan two-form formula**:
`ω_L(u, v) = (D₁ D₂ L(x)(v_q, u_q) - D₁ D₂ L(x)(u_q, v_q)) +
(D₂² L(x)(v_v, u_q) - D₂² L(x)(u_v, v_q))`. -/
theorem eval₂_linearCartanTwoForm {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) (x : E × E)
    (u v : TangentSpace 𝓘(ℝ, E × E) x) : SmoothBundleForm.eval₂ (linearCartanTwoForm hL) x u v =
      (fderiv ℝ (fderiv ℝ L) x (v.1, 0) (0, u.1) - fderiv ℝ (fderiv ℝ L) x (u.1, 0) (0, v.1)) +
      (fderiv ℝ (fderiv ℝ L) x (0, v.2) (0, u.1) -
        fderiv ℝ (fderiv ℝ L) x (0, u.2) (0, v.1)) := by
  have hmf (w : TangentSpace 𝓘(ℝ, E × E) x) : NormedSpace.fromTangentSpace (linearLegendreMap L x)
      (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × StrongDual ℝ E) (linearLegendreMap L) x w) = (w.1,
        (fderiv ℝ (fderiv ℝ L) x (NormedSpace.fromTangentSpace x w)).comp (.inr ℝ E E)) := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_linearLegendreMap_apply hL]; rfl
  have hsp (w : TangentSpace 𝓘(ℝ, E × E) x) (z : E) : fderiv ℝ (fderiv ℝ L) x
      (NormedSpace.fromTangentSpace x w) (0, z) = fderiv ℝ (fderiv ℝ L) x (w.1, 0) (0, z) +
        fderiv ℝ (fderiv ℝ L) x (0, w.2) (0, z) := by
    rw [show NormedSpace.fromTangentSpace x w = (w.1, 0) + (0, w.2) from
      Prod.ext (add_zero _).symm (zero_add _).symm, map_add, add_apply]
  rw [linearCartanTwoForm_eq_mpullback, SmoothForm.eval₂_mpullback, eval₂_localSymplecticForm,
    hmf u, hmf v]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  change fderiv ℝ (fderiv ℝ L) x (NormedSpace.fromTangentSpace x v) (0, u.1) -
    fderiv ℝ (fderiv ℝ L) x (NormedSpace.fromTangentSpace x u) (0, v.1) = _
  rw [hsp u v.1, hsp v u.1]; ring

/-- **Darboux coordinate formula for `ω_α`**: on `(Fin n → ℝ) × (Fin n → ℝ)`,
`ω_L = (∂²L/∂q̇^i ∂q^j) dq^i ∧ dq^j + (∂²L/∂q̇^i ∂q̇^j) dq^i ∧ dq̇^j`. -/
theorem eval₂_darbouxCartanTwoForm {n : ℕ} {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}
    (hL : ContDiff ℝ ∞ L) (x : (Fin n → ℝ) × (Fin n → ℝ))
    (u v : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x) :
    SmoothBundleForm.eval₂ (linearCartanTwoForm hL) x u v =
      ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ L) x (Pi.single j 1, 0) (0, Pi.single i 1) *
          (u.1 i * v.1 j - v.1 i * u.1 j) + ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ L) x (0, Pi.single j 1) (0, Pi.single i 1) *
          (u.1 i * v.2 j - v.1 i * u.2 j) := by
  have hf := fin_bilin_sum (fderiv ℝ (fderiv ℝ L) x) (.inl ℝ _ _) (.inr ℝ _ _)
  have hs := fin_bilin_sum (fderiv ℝ (fderiv ℝ L) x) (.inr ℝ _ _) (.inr ℝ _ _)
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at hf hs
  rw [eval₂_linearCartanTwoForm, hf u.1 v.1, hf v.1 u.1, hs u.1 v.2, hs v.1 u.2]
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- Fiber Hessian `D_v² L(q, v) : E →L[ℝ] E →L[ℝ] ℝ` on `E × E`. -/
def linearFiberHessian (L : E × E → ℝ) (x : E × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L (x.1, w)) v) x.2
/-- Defining formula for `linearFiberHessian`. -/
theorem linearFiberHessian_def (L : E × E → ℝ) (x : E × E) :
    linearFiberHessian L x = fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L (x.1, w)) v) x.2 := by rfl

/-- Evaluation of `linearFiberHessian L x` equals the second vertical derivative of `L`. -/
theorem linearFiberHessian_apply {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) (x : E × E) (u w : E) :
    linearFiberHessian L x u w = fderiv ℝ (fderiv ℝ L) x (0, u) (0, w) := by
  rcases x with ⟨q, v⟩; rw [linearFiberHessian_def]
  change fderiv ℝ ((fun y : E × E ↦ fderiv ℝ (fun t ↦ L (y.1, t)) y.2) ∘ Prod.mk q) v u w = _
  rw [((hasFDerivAt_sndSlice_fderiv hL (q, v)).comp v (hasFDerivAt_prodMk_right q v)).fderiv]; rfl

/-- Regularity of a Lagrangian `L : E × E → ℝ`: every fiber Hessian is invertible. -/
def IsRegularLinearLagrangian (L : E × E → ℝ) : Prop :=
  ∀ x : E × E, (linearFiberHessian L x).IsInvertible
/-- Unfolding characterization of `IsRegularLinearLagrangian`. -/
theorem isRegularLinearLagrangian_iff (L : E × E → ℝ) :
    IsRegularLinearLagrangian L ↔ ∀ x : E × E, (linearFiberHessian L x).IsInvertible := Iff.rfl

/-- Regularity implies symplecticity of `linearCartanTwoForm` in arbitrary normed spaces. -/
theorem isSymplectic_linearCartanTwoForm_of_isRegular {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (hreg : IsRegularLinearLagrangian L) : (linearCartanTwoForm hL).IsSymplectic := by
  refine ⟨?_, ?_⟩
  · rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, linearCartanTwoForm_def, map_neg]
    exact neg_eq_zero.mpr (LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ _ 1) _)
  · rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]; intro x u hu
    have hsymm := (hL.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have h1 : u.1 = 0 := (hreg x).injective <| (ContinuousLinearMap.ext fun δv ↦ by
      have h := hu ((NormedSpace.fromTangentSpace x).symm (0, δv))
      rw [eval₂_linearCartanTwoForm] at h
      simp only [NormedSpace.fromTangentSpace_symm_apply, Prod.mk_zero_zero, map_zero,
        zero_apply, sub_self, sub_zero, zero_add] at h
      rwa [linearFiberHessian_apply hL, hsymm.eq (0, u.1) (0, δv)]).trans (map_zero _).symm
    have h2 : u.2 = 0 := (hreg x).injective <| (ContinuousLinearMap.ext fun δq ↦ by
      have h := hu ((NormedSpace.fromTangentSpace x).symm (δq, 0))
      rw [eval₂_linearCartanTwoForm] at h
      simp only [NormedSpace.fromTangentSpace_symm_apply, h1, Prod.mk_zero_zero, map_zero,
        zero_apply, sub_self, zero_sub, zero_add, neg_eq_zero] at h
      rwa [linearFiberHessian_apply hL]).trans (map_zero _).symm
    exact Prod.ext h1 h2

/-- **Symplecticity characterization**: in finite dimensions, `ω_L` is symplectic iff `L` is
regular. -/
theorem isSymplectic_linearCartanTwoForm_iff [FiniteDimensional ℝ E] {L : E × E → ℝ}
    (hL : ContDiff ℝ ∞ L) :
    (linearCartanTwoForm hL).IsSymplectic ↔ IsRegularLinearLagrangian L := by
  refine ⟨fun hSymp x ↦ ContinuousLinearMap.isInvertible_of_injective fun u w hw ↦ ?_,
    isSymplectic_linearCartanTwoForm_of_isRegular hL⟩
  have hsub : linearFiberHessian L x (u - w) = 0 := by rw [map_sub, hw, sub_self]
  have hu : (NormedSpace.fromTangentSpace x).symm (0, u - w) = 0 :=
    (SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hSymp.isNondegenerate) x _ fun v ↦ by
      rw [eval₂_linearCartanTwoForm]
      simp only [NormedSpace.fromTangentSpace_symm_apply, Prod.mk_zero_zero, map_zero,
        zero_apply, sub_self, zero_add, ← linearFiberHessian_apply hL, hsub]
  simpa [sub_eq_zero] using
    congrArg (fun z : TangentSpace 𝓘(ℝ, E × E) x ↦ (NormedSpace.fromTangentSpace x z).2) hu

/-- Energy function `E_L(q, v) = ∂_v L(q, v)(v) - L(q, v)` on `E × E`. -/
def linearLagrangianEnergy (L : E × E → ℝ) (x : E × E) : ℝ :=
  fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x
/-- Defining formula for `linearLagrangianEnergy`. -/
theorem linearLagrangianEnergy_def (L : E × E → ℝ) (x : E × E) :
    linearLagrangianEnergy L x = fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x := by rfl

/-- Smoothness of `linearLagrangianEnergy`. -/
theorem contDiff_linearLagrangianEnergy {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (linearLagrangianEnergy L) := by
  rw [show linearLagrangianEnergy L = fun x : E × E ↦ sndSliceCLM (fderiv ℝ L x) x.2 - L x from
    funext fun x ↦ by
      rw [linearLagrangianEnergy_def, TauCeti.fderiv_slice_right (hL.differentiable (by simp) x)]
      rfl]
  exact (((sndSliceCLM (E := E)).contDiff.comp
    (hL.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_snd).sub hL

/-- Smooth energy map `E_L` on `E × E`. -/
def linearLagrangianEnergyMap {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    C^∞⟮𝓘(ℝ, E × E), E × E; ℝ⟯ :=
  ⟨linearLagrangianEnergy L, (contDiff_linearLagrangianEnergy hL).contMDiff⟩
/-- Pointwise evaluation of `linearLagrangianEnergyMap`. -/
@[simp, grind =] theorem linearLagrangianEnergyMap_apply {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (x : E × E) : linearLagrangianEnergyMap hL x = linearLagrangianEnergy L x := by rfl

private theorem fderiv_linearLagrangianEnergy_apply {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (x δ : E × E) : fderiv ℝ (linearLagrangianEnergy L) x δ =
      fderiv ℝ (fderiv ℝ L) x δ (0, x.2) - fderiv ℝ L x (δ.1, 0) := by
  have hL1 := hL.differentiable (by simp)
  have heq := DFunLike.congr_fun (((hasFDerivAt_sndSlice_fderiv hL x).clm_apply
    hasFDerivAt_snd).fun_sub (hL1 x).hasFDerivAt).fderiv δ
  simp only [sub_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, sndSliceCLM,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply] at heq
  rw [TauCeti.fderiv_slice_right (hL1 x), ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply] at heq
  have hsp : fderiv ℝ L x δ = fderiv ℝ L x (δ.1, 0) + fderiv ℝ L x (0, δ.2) := by
    conv_lhs => rw [show δ = (δ.1, 0) + (0, δ.2) from Prod.ext (add_zero _).symm
      (zero_add _).symm]
    exact map_add _ _ _
  change fderiv ℝ (linearLagrangianEnergy L) x δ = _ at heq; rw [heq, hsp]; ring

/-- **Coordinate Euler–Lagrange equivalence**: for a regular `C^∞` Lagrangian
`L` on `E × E`, `ι_Y ω_L = dE_L` holds iff `Y(q, v).1 = v` and
`D₁ D₂ L(q, v)(v) + D₂² L(q, v)(Y(q, v).2) = D₁ L(q, v)`. -/
theorem isHamiltonianVectorField_linearCartanTwoForm_iff {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (hreg : IsRegularLinearLagrangian L)
    (Y : Cₛ^∞⟮𝓘(ℝ, E × E); E × E, (TangentSpace 𝓘(ℝ, E × E) : E × E → Type _)⟯) :
    (linearCartanTwoForm hL).IsHamiltonianVectorField (linearLagrangianEnergy L) Y ↔
      ∀ x : E × E, (Y x).1 = x.2 ∧ ∀ δq : E, fderiv ℝ (fderiv ℝ L) x (x.2, 0) (0, δq) +
        fderiv ℝ (fderiv ℝ L) x (0, (Y x).2) (0, δq) = fderiv ℝ L x (δq, 0) := by
  rw [SmoothTwoForm.isHamiltonianVectorField_iff]; refine forall_congr' fun x ↦ ?_
  have hsymm := (hL.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  constructor
  · intro h
    have h1 : (Y x).1 = x.2 := (hreg x).injective <| ContinuousLinearMap.ext fun δv ↦ by
      have hv := h ((NormedSpace.fromTangentSpace x).symm (0, δv))
      rw [eval₂_linearCartanTwoForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        fderiv_linearLagrangianEnergy_apply hL] at hv
      simp only [NormedSpace.fromTangentSpace_symm_apply, Prod.mk_zero_zero, map_zero,
        zero_apply, sub_zero, zero_add] at hv
      rwa [linearFiberHessian_apply hL, linearFiberHessian_apply hL,
        hsymm.eq (0, (Y x).1) (0, δv), hsymm.eq (0, x.2) (0, δv)]
    refine ⟨h1, fun δq ↦ ?_⟩
    have hq := h ((NormedSpace.fromTangentSpace x).symm (δq, 0))
    rw [eval₂_linearCartanTwoForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      fderiv_linearLagrangianEnergy_apply hL] at hq
    simp only [NormedSpace.fromTangentSpace_symm_apply, h1, Prod.mk_zero_zero, map_zero,
      zero_apply, zero_sub] at hq; linarith [hq]
  · rintro ⟨h1, h2⟩ v; let v₀ : E × E := NormedSpace.fromTangentSpace x v
    rw [eval₂_linearCartanTwoForm, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, fderiv_linearLagrangianEnergy_apply hL]
    have hL_v : fderiv ℝ (fderiv ℝ L) x v₀ (0, x.2) = fderiv ℝ (fderiv ℝ L) x (v.1, 0) (0, x.2) +
        fderiv ℝ (fderiv ℝ L) x (0, v.2) (0, x.2) := by
      rw [show v₀ = (v.1, 0) + (0, v.2) from Prod.ext (add_zero _).symm (zero_add _).symm,
        map_add, add_apply]
    have hv1 : v₀.1 = v.1 := rfl; rw [h1, hL_v, hv1, ← h2 v.1]; ring

/-- **Integral-curve Euler–Lagrange equations**: along an integral curve `γ`
of `Y` satisfying `ι_Y ω_L = dE_L`, `q'(t) = v(t)` and
`d/dt ∂_v L(q(t), v(t)) = ∂_q L(q(t), v(t))`. -/
theorem hasDerivAt_linearEulerLagrange {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L)
    (hreg : IsRegularLinearLagrangian L)
    {Y : Cₛ^∞⟮𝓘(ℝ, E × E); E × E, (TangentSpace 𝓘(ℝ, E × E) : E × E → Type _)⟯}
    (hY : (linearCartanTwoForm hL).IsHamiltonianVectorField (linearLagrangianEnergy L) Y)
    {γ : ℝ → E × E} {t : ℝ} (hγ : HasDerivAt γ (NormedSpace.fromTangentSpace (γ t) (Y (γ t))) t) :
    HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((γ s).1, u)) (γ s).2)
        (fderiv ℝ (fun y ↦ L (y, (γ t).2)) (γ t).1) t := by
  obtain ⟨h1, h2⟩ := (isHamiltonianVectorField_linearCartanTwoForm_iff hL hreg Y).mp hY (γ t)
  let y₀ : E × E := NormedSpace.fromTangentSpace (γ t) (Y (γ t))
  have hfst := hγ.fst; rw [NormedSpace.fromTangentSpace_apply] at hfst; refine ⟨h1 ▸ hfst, ?_⟩
  refine ((hasFDerivAt_sndSlice_fderiv hL (γ t)).comp_hasDerivAt t hγ).congr_deriv ?_
  ext δq; change fderiv ℝ (fderiv ℝ L) (γ t) y₀ (0, δq) = _
  rw [show y₀ = ((γ t).2, 0) + (0, (Y (γ t)).2) from Prod.ext (by
      dsimp only [y₀]; rw [NormedSpace.fromTangentSpace_apply, Prod.fst_add, add_zero]; exact h1)
    (zero_add _).symm, map_add, add_apply, h2 δq,
    TauCeti.fderiv_slice_left (hL.differentiable (by simp) _)]; rfl

/-- Lifting a smooth conformal factor `σ : E → ℝ` to `E × E`. -/
def linearTangentBaseFactor (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : C^∞⟮𝓘(ℝ, E × E), E × E; ℝ⟯ :=
  σ.comp ⟨Prod.fst, contDiff_fst.contMDiff⟩
/-- Defining formula for `linearTangentBaseFactor`. -/
theorem linearTangentBaseFactor_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    linearTangentBaseFactor σ = σ.comp ⟨Prod.fst, contDiff_fst.contMDiff⟩ := by rfl
/-- Pointwise evaluation of `linearTangentBaseFactor`. -/
@[simp, grind =] theorem linearTangentBaseFactor_apply (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E × E) :
    linearTangentBaseFactor σ x = σ x.1 := by rfl

/-- Semi-basic exact Lee one-form `φ = d(σ ∘ fst)` on `E × E`. -/
def linearTangentLeeForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, E × E) 0 (SmoothForm.ofFunction (linearTangentBaseFactor σ))
/-- Defining formula for `linearTangentLeeForm`. -/
theorem linearTangentLeeForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : linearTangentLeeForm σ =
    mextDerivₗ 𝓘(ℝ, E × E) 0 (SmoothForm.ofFunction (linearTangentBaseFactor σ)) := by rfl
/-- Pointwise evaluation of `linearTangentLeeForm`. -/
@[simp, grind =] theorem linearTangentLeeForm_apply (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E × E)
    (v : Fin 1 → TangentSpace 𝓘(ℝ, E × E) x) :
    (linearTangentLeeForm σ).1 x v = fderiv ℝ σ x.1 (NormedSpace.fromTangentSpace x (v 0)).1 := by
  have hv : v = ![v 0] := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
  rw [hv, linearTangentLeeForm_def, ← SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, show (linearTangentBaseFactor σ : E × E → ℝ) = σ ∘ Prod.fst
      from rfl, fderiv_comp x ((σ.contMDiff.contDiff.differentiable (by simp)) x.1)
      differentiableAt_fst, ContinuousLinearMap.comp_apply, fderiv_fst]; rfl

/-- Smoothness of `linearLocalConformalLagrangian`. -/
theorem contDiff_linearLocalConformalLagrangian {σ : E → ℝ} {L : E × E → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (linearLocalConformalLagrangian σ L) :=
  (Real.contDiff_exp.comp (hσ.comp contDiff_fst).neg).mul hL

/-- Locally conformally Poincaré–Cartan two-form `ω_φ = -d_φ θ_L` on `E × E`. -/
def linearLCSCartanTwoForm (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    SmoothTwoForm 𝓘(ℝ, E × E) (E × E) :=
  -SmoothForm.lichnerowiczDerivₗ (linearTangentLeeForm σ) 1 (linearCartanOneForm hL)
/-- Defining formula for `linearLCSCartanTwoForm`. -/
theorem linearLCSCartanTwoForm_def (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {L : E × E → ℝ}
    (hL : ContDiff ℝ ∞ L) : linearLCSCartanTwoForm σ hL =
      -SmoothForm.lichnerowiczDerivₗ (linearTangentLeeForm σ) 1 (linearCartanOneForm hL) := by rfl

private theorem linearLCSCartanTwoForm_eq_expSMul (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {L : E × E → ℝ}
    (hL : ContDiff ℝ ∞ L) :
    let hLα := contDiff_linearLocalConformalLagrangian σ.contMDiff.contDiff hL
    linearLCSCartanTwoForm σ hL =
      expSMulEquiv 2 (linearTangentBaseFactor σ) 1 (linearCartanTwoForm hLα) := by
  intro hLα
  have hθ : linearCartanOneForm hLα =
      expSMulEquiv 1 (linearTangentBaseFactor σ) (-1) (linearCartanOneForm hL) := by
    apply Subtype.ext; funext x; ext ξ
    rw [linearCartanOneForm_apply, coe_expSMulEquiv, ContinuousAlternatingMap.smul_apply,
      linearCartanOneForm_apply, show (fun v : E ↦ linearLocalConformalLagrangian σ L (x.1, v)) =
        Real.exp (-σ x.1) • (fun v : E ↦ L (x.1, v)) from funext fun _ ↦ rfl,
      fderiv_const_smul_field]
    change Real.exp (-σ x.1) * _ = Real.exp ((-1 : ℝ) * σ x.1) * _; simp
  have hg := SmoothForm.lichnerowiczDerivₗ_add_mextDeriv (linearTangentBaseFactor σ)
    (0 : SmoothForm 𝓘(ℝ, E × E) (E × E) ℝ 1) (linearCartanOneForm hL)
  rw [zero_add, SmoothForm.lichnerowiczDerivₗ_zero_oneForm, ← hθ] at hg
  rw [linearLCSCartanTwoForm_def, linearTangentLeeForm_def, hg, ← map_neg,
    ← linearCartanTwoForm_def]

private theorem linearFiberHessian_linearLocalConformalLagrangian (σ : E → ℝ) (L : E × E → ℝ)
    (x : E × E) : linearFiberHessian (linearLocalConformalLagrangian σ L) x =
      Real.exp (-σ x.1) • linearFiberHessian L x := by
  have h1 : (fun w ↦ linearLocalConformalLagrangian σ L (x.1, w)) =
      Real.exp (-σ x.1) • (fun w ↦ L (x.1, w)) := funext fun _ ↦ rfl
  rw [linearFiberHessian_def, linearFiberHessian_def,
    show (fun v ↦ fderiv ℝ (fun w ↦ linearLocalConformalLagrangian σ L (x.1, w)) v) =
      Real.exp (-σ x.1) • (fun v ↦ fderiv ℝ (fun w ↦ L (x.1, w)) v) from
      funext fun _ ↦ by rw [h1, fderiv_const_smul_field], fderiv_const_smul_field]; rfl

/-- Conformal invariance of `IsRegularLinearLagrangian`. -/
theorem isRegularLinearLagrangian_localConformal_iff (σ : E → ℝ) (L : E × E → ℝ) :
    IsRegularLinearLagrangian (linearLocalConformalLagrangian σ L) ↔
      IsRegularLinearLagrangian L := by
  simp only [isRegularLinearLagrangian_iff, linearFiberHessian_linearLocalConformalLagrangian]
  exact forall_congr' fun x ↦
    ContinuousLinearMap.isInvertible_smul_iff (Real.exp_pos (-σ x.1)).ne'

/-- LCS characterization of `linearLCSCartanTwoForm` in finite dimensions. -/
theorem isLocallyConformalSymplectic_linearLCSCartanTwoForm_iff [FiniteDimensional ℝ E]
    (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    SmoothTwoForm.IsLocallyConformalSymplectic (linearTangentLeeForm σ)
        (linearLCSCartanTwoForm σ hL) ↔ IsRegularLinearLagrangian L := by
  rw [linearLCSCartanTwoForm_eq_expSMul σ hL, linearTangentLeeForm_def,
    isLocallyConformalSymplectic_expSMulEquiv_iff, isSymplectic_linearCartanTwoForm_iff,
    isRegularLinearLagrangian_localConformal_iff]

private theorem expContMDiffMap_mul_linearLagrangianEnergyMap (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) :
    let hLα := contDiff_linearLocalConformalLagrangian σ.contMDiff.contDiff hL
    expContMDiffMap (linearTangentBaseFactor σ) * linearLagrangianEnergyMap hLα =
      linearLagrangianEnergyMap hL := by
  intro hLα; ext x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, expContMDiffMap_apply,
    linearTangentBaseFactor_apply, linearLagrangianEnergyMap_apply, linearLagrangianEnergy_def]
  rw [show (fun v : E ↦ linearLocalConformalLagrangian σ L (x.1, v)) =
      Real.exp (-σ x.1) • (fun v : E ↦ L (x.1, v)) from funext fun _ ↦ rfl,
    fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul,
    linearLocalConformalLagrangian_apply]
  have he : Real.exp (σ x.1) * Real.exp (-σ x.1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x) * he

private theorem hasFDerivAt_exp_neg_fst {σ : E → ℝ} {x : E × E} (hσ : DifferentiableAt ℝ σ x.1) :
    HasFDerivAt (fun y : E × E ↦ Real.exp (-σ y.1))
      ((-Real.exp (-σ x.1)) • ((fderiv ℝ σ x.1).comp (ContinuousLinearMap.fst ℝ E E))) x := by
  refine ((Real.hasDerivAt_exp (-σ x.1)).comp_hasFDerivAt x
    (hσ.hasFDerivAt.neg.comp x hasFDerivAt_fst)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro d; simp

private theorem fderiv_linearLocalConformalLagrangian_fst {σ : E → ℝ} {L : E × E → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hL : ContDiff ℝ ∞ L) (x : E × E) (δq : E) :
    fderiv ℝ (linearLocalConformalLagrangian σ L) x (δq, 0) =
      Real.exp (-σ x.1) * (fderiv ℝ L x (δq, 0) - fderiv ℝ σ x.1 δq * L x) := by
  have hm := ((hasFDerivAt_exp_neg_fst ((hσ.differentiable (by simp)) x.1)).fun_mul
    ((hL.differentiable (by simp)) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : E × E ↦ Real.exp (-σ y.1) * L y) x (δq, 0) = _
  rw [hm]; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul]; ring

private theorem fderiv_fderiv_linearLocalConformalLagrangian {σ : E → ℝ} {L : E × E → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hL : ContDiff ℝ ∞ L) (x d : E × E) (δq : E) :
    fderiv ℝ (fderiv ℝ (linearLocalConformalLagrangian σ L)) x d (0, δq) =
      Real.exp (-σ x.1) * fderiv ℝ (fderiv ℝ L) x d (0, δq) -
        Real.exp (-σ x.1) * fderiv ℝ σ x.1 d.1 * fderiv ℝ L x (0, δq) := by
  let Lα := linearLocalConformalLagrangian σ L
  have hLα := contDiff_linearLocalConformalLagrangian hσ hL
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : E), δq)
  have hd2 {f : E × E → ℝ} (hf : ContDiff ℝ ∞ f) : HasFDerivAt
      (fun y : E × E ↦ fderiv ℝ f y (0, δq)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    ev.hasFDerivAt.comp x
      (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  have hLHS := hd2 hLα
  rw [show (fun y : E × E ↦ fderiv ℝ Lα y (0, δq)) =
      fun y ↦ Real.exp (-σ y.1) * fderiv ℝ L y (0, δq) from funext fun ⟨yq, yv⟩ ↦ by
    have hs1 := DFunLike.congr_fun
      (TauCeti.fderiv_slice_right (hLα.differentiable (by simp) (yq, yv))) δq
    have hs2 := DFunLike.congr_fun
      (TauCeti.fderiv_slice_right (hL.differentiable (by simp) (yq, yv))) δq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hs1 hs2
    change fderiv ℝ Lα (yq, yv) (0, δq) = Real.exp (-σ yq) * fderiv ℝ L (yq, yv) (0, δq)
    rw [← hs1, ← hs2, show (fun w : E ↦ Lα (yq, w)) =
        Real.exp (-σ yq) • (fun w : E ↦ L (yq, w)) from funext fun _ ↦ rfl,
      fderiv_const_smul_field]; rfl] at hLHS
  have hsame := DFunLike.congr_fun (hLHS.unique ((hasFDerivAt_exp_neg_fst
    ((hσ.differentiable (by simp)) x.1)).fun_mul (hd2 hL))) d
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, ev] at hsame
  rw [hsame]; ring

/-- **Coordinate LCEL equivalence (`\label{LCEL-global}` ↔ `\label{LCEL}`)**: for a regular `C^∞`
Lagrangian `L` on `E × E`, `ι_ξ ω_φ = d_φ E_L` holds iff `ξ(q, v).1 = v` and
`D₁ D₂ L(q, v)(v) + D₂² L(q, v)(ξ(q, v).2) - D₁ L(q, v) =
(Dσ(q)(v)) • D₂ L(q, v) - L(q, v) • Dσ(q)`. -/
theorem isLCSHamiltonianVectorField_linearLCSCartanTwoForm_iff (σ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
    {L : E × E → ℝ} (hL : ContDiff ℝ ∞ L) (hreg : IsRegularLinearLagrangian L)
    (ξ : Cₛ^∞⟮𝓘(ℝ, E × E); E × E, (TangentSpace 𝓘(ℝ, E × E) : E × E → Type _)⟯) :
    IsLCSHamiltonianVectorField (linearTangentLeeForm σ) (linearLCSCartanTwoForm σ hL)
        (linearLagrangianEnergyMap hL) ξ ↔ ∀ x : E × E, (ξ x).1 = x.2 ∧
      ∀ δq : E, fderiv ℝ (fderiv ℝ L) x (x.2, 0) (0, δq) +
          fderiv ℝ (fderiv ℝ L) x (0, (ξ x).2) (0, δq) - fderiv ℝ L x (δq, 0) =
        fderiv ℝ σ x.1 x.2 * fderiv ℝ L x (0, δq) - L x * fderiv ℝ σ x.1 δq := by
  have hσ := σ.contMDiff.contDiff; have hLα := contDiff_linearLocalConformalLagrangian hσ hL
  rw [linearLCSCartanTwoForm_eq_expSMul σ hL, linearTangentLeeForm_def,
    ← expContMDiffMap_mul_linearLagrangianEnergyMap σ hL,
    isLCSHamiltonianVectorField_expSMul_iff (linearTangentBaseFactor σ)
      (linearLagrangianEnergyMap hLα) (linearCartanTwoForm hLα) ξ]
  change (linearCartanTwoForm hLα).IsHamiltonianVectorField (linearLagrangianEnergy _) ξ ↔ _
  rw [isHamiltonianVectorField_linearCartanTwoForm_iff hLα
    ((isRegularLinearLagrangian_localConformal_iff σ L).mpr hreg) ξ]
  refine forall_congr' fun x ↦ and_congr Iff.rfl (forall_congr' fun δq ↦ ?_)
  rw [fderiv_fderiv_linearLocalConformalLagrangian hσ hL x (x.2, 0) δq,
    fderiv_fderiv_linearLocalConformalLagrangian hσ hL x (0, (ξ x).2) δq,
    fderiv_linearLocalConformalLagrangian_fst hσ hL x δq]
  simp only [map_zero, mul_zero, zero_mul, sub_zero]
  refine ⟨fun h ↦ mul_left_cancel₀ (Real.exp_pos (-σ x.1)).ne' (by linear_combination h),
    fun h ↦ by linear_combination Real.exp (-σ x.1) * h⟩

/-- **Darboux index-by-index LCEL equivalence**: on `(Fin n → ℝ) × (Fin n → ℝ)`,
`ι_ξ ω_φ = d_φ E_L` holds iff `ξ(q, v).1 = v` and for every coordinate `i`,
`D₁ (∂L/∂v^i)(q, v)(v) + D₂ (∂L/∂v^i)(q, v)(ξ(q, v).2) - ∂L/∂q^i =
(∑ j, ∂σ/∂q^j v^j) ∂L/∂v^i - (∂σ/∂q^i) L`. -/
theorem isLCSHamiltonianVectorField_darbouxLCSCartanTwoForm_iff {n : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hL : ContDiff ℝ ∞ L) (hreg : IsRegularLinearLagrangian L)
    (ξ : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯) :
    IsLCSHamiltonianVectorField (linearTangentLeeForm σ) (linearLCSCartanTwoForm σ hL)
        (linearLagrangianEnergyMap hL) ξ ↔ ∀ (q v : Fin n → ℝ), (ξ (q, v)).1 = v ∧
      ∀ i : Fin n, fderiv ℝ (fderiv ℝ L) (q, v) (v, 0) (0, Pi.single i 1) +
          fderiv ℝ (fderiv ℝ L) (q, v) (0, (ξ (q, v)).2) (0, Pi.single i 1) -
          fderiv ℝ L (q, v) (Pi.single i 1, 0) =
        (∑ j : Fin n, fderiv ℝ σ q (Pi.single j 1) * v j) *
          fderiv ℝ L (q, v) (0, Pi.single i 1) - L (q, v) * fderiv ℝ σ q (Pi.single i 1) := by
  rw [isLCSHamiltonianVectorField_linearLCSCartanTwoForm_iff σ hL hreg ξ]
  have hsum (q v : Fin n → ℝ) :
      fderiv ℝ σ q v = ∑ j : Fin n, fderiv ℝ σ q (Pi.single j 1) * v j := by
    rw [fin_clm_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨fun h q v ↦ ⟨(h (q, v)).1, fun i ↦ ?_⟩, fun h ⟨q, v⟩ ↦ ⟨(h q v).1, fun δq ↦ ?_⟩⟩
  · have hi := (h (q, v)).2 (Pi.single i 1); rwa [← hsum q v]
  · have h12 (a : (Fin n → ℝ) × (Fin n → ℝ)) :=
      fin_clm_eq_sum ((fderiv ℝ (fderiv ℝ L) (q, v) a).comp (.inr ℝ _ _)) δq
    have hf := fin_clm_eq_sum ((fderiv ℝ L (q, v)).comp (.inl ℝ _ _)) δq
    have hs := fin_clm_eq_sum ((fderiv ℝ L (q, v)).comp (.inr ℝ _ _)) δq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at h12 hf hs
    change fderiv ℝ (fderiv ℝ L) (q, v) (v, 0) (0, δq) + fderiv ℝ (fderiv ℝ L) (q, v)
        (0, (ξ (q, v)).2) (0, δq) - fderiv ℝ L (q, v) (δq, 0) =
      fderiv ℝ σ q v * fderiv ℝ L (q, v) (0, δq) - L (q, v) * fderiv ℝ σ q δq
    rw [h12 (v, 0), h12 (0, (ξ (q, v)).2), hf, hs, fin_clm_eq_sum (fderiv ℝ σ q) δq, hsum q v,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_add, ← mul_sub, (h q v).2 i]; ring

/-- **Integral-curve LCEL equations**: along an integral curve `γ` of `ξ`,
`q'(t) = v(t)` and
`d/dt (∂L/∂v^i(q(t), v(t))) - ∂L/∂q^i = (∑ j, ∂σ/∂q^j v^j) ∂L/∂v^i - (∂σ/∂q^i) L`. -/
theorem hasDerivAt_darbouxLCEL {n : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯)
    {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hL : ContDiff ℝ ∞ L) (hreg : IsRegularLinearLagrangian L)
    {ξ : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯}
    (hξ : IsLCSHamiltonianVectorField (linearTangentLeeForm σ) (linearLCSCartanTwoForm σ hL)
      (linearLagrangianEnergyMap hL) ξ) {γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hγ : HasDerivAt γ (NormedSpace.fromTangentSpace (γ t) (ξ (γ t))) t) (i : Fin n) :
    HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((γ s).1, u)) (γ s).2 (Pi.single i 1))
        (fderiv ℝ (fun y ↦ L (y, (γ t).2)) (γ t).1 (Pi.single i 1) +
          (∑ j : Fin n, fderiv ℝ σ (γ t).1 (Pi.single j 1) * (γ t).2 j) *
            fderiv ℝ (fun u ↦ L ((γ t).1, u)) (γ t).2 (Pi.single i 1) -
          L (γ t) * fderiv ℝ σ (γ t).1 (Pi.single i 1)) t := by
  obtain ⟨h1, h2⟩ :=
    (isLCSHamiltonianVectorField_darbouxLCSCartanTwoForm_iff σ hL hreg ξ).mp hξ (γ t).1 (γ t).2
  let ξ₀ : (Fin n → ℝ) × (Fin n → ℝ) := NormedSpace.fromTangentSpace (γ t) (ξ (γ t))
  have hfst := hγ.fst; rw [NormedSpace.fromTangentSpace_apply] at hfst; refine ⟨h1 ▸ hfst, ?_⟩
  have hL1 := hL.differentiable (by simp)
  refine ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp_hasDerivAt t
    ((hasFDerivAt_sndSlice_fderiv hL (γ t)).comp_hasDerivAt t hγ)).congr_deriv ?_
  change fderiv ℝ (fderiv ℝ L) (γ t) ξ₀ (0, Pi.single i 1) = _
  rw [show ξ₀ = ((γ t).2, 0) + (0, (ξ (γ t)).2) from Prod.ext (by
      dsimp only [ξ₀]; rw [NormedSpace.fromTangentSpace_apply, Prod.fst_add, add_zero]
      simpa [Prod.mk.eta] using h1) (zero_add _).symm,
    map_add, add_apply, TauCeti.fderiv_slice_left (hL1 _), TauCeti.fderiv_slice_right (hL1 _)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]; rw [add_sub_assoc]; exact eq_add_of_sub_eq' (h2 i)

/-- **Reduction to classical Euler–Lagrange equations**: for constant `σ`,
`linearLCSCartanTwoForm` equations reduce to the classical Euler–Lagrange equations. -/
theorem isLCSHamiltonianVectorField_darbouxLCSCartanTwoForm_const_iff {n : ℕ} (c : ℝ)
    {L : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hL : ContDiff ℝ ∞ L) (hreg : IsRegularLinearLagrangian L)
    (ξ : Cₛ^∞⟮𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)); (Fin n → ℝ) × (Fin n → ℝ),
      (TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) :
        (Fin n → ℝ) × (Fin n → ℝ) → Type _)⟯) :
    IsLCSHamiltonianVectorField
        (linearTangentLeeForm (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯))
        (linearLCSCartanTwoForm (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) hL)
        (linearLagrangianEnergyMap hL) ξ ↔ ∀ (q v : Fin n → ℝ), (ξ (q, v)).1 = v ∧
      ∀ i : Fin n, fderiv ℝ (fderiv ℝ L) (q, v) (v, 0) (0, Pi.single i 1) +
        fderiv ℝ (fderiv ℝ L) (q, v) (0, (ξ (q, v)).2) (0, Pi.single i 1) -
        fderiv ℝ L (q, v) (Pi.single i 1, 0) = 0 := by
  rw [isLCSHamiltonianVectorField_darbouxLCSCartanTwoForm_iff _ hL hreg ξ]
  have hf0 (q : Fin n → ℝ) (k : Fin n) : fderiv ℝ (ContMDiffMap.const c :
      C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯) q (Pi.single k 1) = 0 := by
    change fderiv ℝ (fun _ : Fin n → ℝ ↦ c) q (Pi.single k 1) = 0; simp
  simp [hf0]

end CoordinateLCEL

/-! ### Section 3: Joint Non-Vacuity Witness on `ℝ` -/

section LCELWitness

/-- Conformal factor `σ(q) = q` on `ℝ` for the LCEL witness. -/
def lcelWitnessSigma : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contDiff_id.contMDiff⟩
/-- Pointwise evaluation of `lcelWitnessSigma`. -/
@[simp, grind =] theorem lcelWitnessSigma_apply (q : ℝ) : lcelWitnessSigma q = q := by rfl

/-- Conformally scaled Lagrangian `L(q, v) = (1/2) e^q v^2` on `ℝ × ℝ`. -/
def lcelWitnessL (x : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp x.1 * x.2 ^ 2
/-- Smoothness of `lcelWitnessL`. -/
theorem contDiff_lcelWitnessL : ContDiff ℝ ∞ lcelWitnessL :=
  (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)).mul (contDiff_snd.pow 2)

/-- Local unscaled kinetic Lagrangian `L_α(q, v) = (1/2) v^2` on `ℝ × ℝ`. -/
def lcelWitnessLocalL (x : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * x.2 ^ 2
/-- Smoothness of `lcelWitnessLocalL`. -/
theorem contDiff_lcelWitnessLocalL : ContDiff ℝ ∞ lcelWitnessLocalL :=
  contDiff_const.mul (contDiff_snd.pow 2)

/-- The LCEL vector field `ξ(q, v) = (v, 0)` on `ℝ × ℝ`. -/
def lcelWitnessField :
    Cₛ^∞⟮𝓘(ℝ, ℝ × ℝ); ℝ × ℝ, (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)⟯ :=
  ⟨fun x ↦ (NormedSpace.fromTangentSpace x).symm (x.2, 0), by
    have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun x : ℝ × ℝ ↦ (x, (x.2, (0 : ℝ)))) :=
      contMDiff_id.prodMk (contDiff_snd.prodMk contDiff_const).contMDiff
    rw [chartedSpaceSelf_prod] at hpair
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair⟩
/-- Pointwise evaluation of `lcelWitnessField`. -/
@[simp, grind =] theorem lcelWitnessField_apply (x : ℝ × ℝ) :
    lcelWitnessField x = (NormedSpace.fromTangentSpace x).symm (x.2, 0) := by rfl

private theorem lcelWitness_local_eq :
    linearLocalConformalLagrangian lcelWitnessSigma lcelWitnessL = lcelWitnessLocalL := by
  funext ⟨q, v⟩; simp only [linearLocalConformalLagrangian_apply, lcelWitnessSigma_apply,
    lcelWitnessL, lcelWitnessLocalL]
  have he : Real.exp (-q) * Real.exp q = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (1 / 2 * v ^ 2) * he

private theorem fderiv_lcelWitnessLocalL (y : ℝ × ℝ) :
    fderiv ℝ lcelWitnessLocalL y = y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) y.2 y.2 := by
    convert (hasDerivAt_pow 2 y.2).const_mul (1 / 2 : ℝ) using 1; ring
  change fderiv ℝ ((fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ∘ Prod.snd) y (a, b) = _
  rw [(hd.hasFDerivAt.comp y (hasFDerivAt_snd (p := y))).fderiv]; simp [smul_eq_mul, mul_comm]

/-- Regularity of `lcelWitnessL`: `D_v² L(q, v) = e^q • id` is invertible everywhere. -/
theorem isRegularLinearLagrangian_lcelWitnessL : IsRegularLinearLagrangian lcelWitnessL := by
  rw [← isRegularLinearLagrangian_localConformal_iff lcelWitnessSigma lcelWitnessL,
    lcelWitness_local_eq]
  intro ⟨q, v⟩; apply ContinuousLinearMap.isInvertible_of_injective; intro u w huw
  have hfun (a : ℝ) : linearFiberHessian lcelWitnessLocalL (q, v) a (1 : ℝ) = a := by
    rw [linearFiberHessian_apply contDiff_lcelWitnessLocalL, show fderiv ℝ lcelWitnessLocalL =
        fun y : ℝ × ℝ ↦ y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ from
      funext fderiv_lcelWitnessLocalL,
      (hasFDerivAt_snd.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv]; simp
  have h1 := DFunLike.congr_fun huw (1 : ℝ); rwa [hfun u, hfun w] at h1

/-- **Joint non-vacuity witness for Section 2.2 on `ℝ`**:
`(d(q), ω_φ)` is a genuine LCS structure with nonzero Lee form `φ = dq ≠ 0`, `ξ(q, v) = (v, 0)`
satisfies the LCEL equation `ι_ξ ω_φ = d_φ E_L`, and `γ(t) = (q₀ + v₀ t, v₀)` is a global
integral curve satisfying the LCEL differential equation. -/
theorem lcelWitness_properties (q₀ v₀ : ℝ) :
    linearTangentLeeForm lcelWitnessSigma ≠ 0 ∧
    SmoothTwoForm.IsLocallyConformalSymplectic (linearTangentLeeForm lcelWitnessSigma)
      (linearLCSCartanTwoForm lcelWitnessSigma contDiff_lcelWitnessL) ∧
    IsLCSHamiltonianVectorField (linearTangentLeeForm lcelWitnessSigma)
      (linearLCSCartanTwoForm lcelWitnessSigma contDiff_lcelWitnessL)
      (linearLagrangianEnergyMap contDiff_lcelWitnessL) lcelWitnessField ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (q₀ + v₀ * s, v₀)) (NormedSpace.fromTangentSpace
        (q₀ + v₀ * t, v₀) (lcelWitnessField (q₀ + v₀ * t, v₀))) t ∧
      HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun u ↦ lcelWitnessL (q₀ + v₀ * s, u)) v₀ 1)
        (fderiv ℝ (fun y ↦ lcelWitnessL (y, v₀)) (q₀ + v₀ * t) 1 +
          fderiv ℝ lcelWitnessSigma (q₀ + v₀ * t) v₀ * fderiv ℝ (fun u ↦ lcelWitnessL
            (q₀ + v₀ * t, u)) v₀ 1 - lcelWitnessL (q₀ + v₀ * t, v₀) *
          fderiv ℝ lcelWitnessSigma (q₀ + v₀ * t) 1) t) := by
  have hne : linearTangentLeeForm lcelWitnessSigma ≠ 0 := fun h0 ↦ one_ne_zero <| by
    let p₀ : ℝ × ℝ := ((0 : ℝ), (0 : ℝ))
    have hev := congrArg (fun α : SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 ↦
      (α.toContMDiffSection p₀) ![(NormedSpace.fromTangentSpace p₀).symm (1, 0)]) h0
    rw [TauCeti.SmoothForm.zero_toContMDiffSection, TauCeti.SmoothForm.toContMDiffSection_apply,
      ContMDiffSection.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, linearTangentLeeForm_apply] at hev
    change fderiv ℝ id (0 : ℝ) ((NormedSpace.fromTangentSpace p₀)
      ((NormedSpace.fromTangentSpace p₀).symm (1, 0))).1 = 0 at hev
    rwa [fderiv_id, ContinuousLinearEquiv.apply_symm_apply] at hev
  have hLCEL : IsLCSHamiltonianVectorField (linearTangentLeeForm lcelWitnessSigma)
      (linearLCSCartanTwoForm lcelWitnessSigma contDiff_lcelWitnessL)
      (linearLagrangianEnergyMap contDiff_lcelWitnessL) lcelWitnessField := by
    rw [linearLCSCartanTwoForm_eq_expSMul lcelWitnessSigma contDiff_lcelWitnessL,
      linearTangentLeeForm_def,
      ← expContMDiffMap_mul_linearLagrangianEnergyMap lcelWitnessSigma contDiff_lcelWitnessL,
      isLCSHamiltonianVectorField_expSMul_iff]
    change (linearCartanTwoForm _).IsHamiltonianVectorField (linearLagrangianEnergy _) _
    rw [isHamiltonianVectorField_linearCartanTwoForm_iff _
      ((isRegularLinearLagrangian_localConformal_iff lcelWitnessSigma lcelWitnessL).mpr
        isRegularLinearLagrangian_lcelWitnessL)]
    intro ⟨q, v⟩; refine ⟨rfl, fun δq ↦ ?_⟩
    change fderiv ℝ (fderiv ℝ (linearLocalConformalLagrangian lcelWitnessSigma lcelWitnessL))
        (q, v) (v, 0) (0, δq) +
      fderiv ℝ (fderiv ℝ (linearLocalConformalLagrangian lcelWitnessSigma lcelWitnessL))
        (q, v) (0, (lcelWitnessField (q, v)).2) (0, δq) =
      fderiv ℝ (linearLocalConformalLagrangian lcelWitnessSigma lcelWitnessL) (q, v) (δq, 0)
    rw [lcelWitness_local_eq, fderiv_lcelWitnessLocalL, show fderiv ℝ lcelWitnessLocalL =
        fun y : ℝ × ℝ ↦ y.2 • ContinuousLinearMap.snd ℝ ℝ ℝ from funext fderiv_lcelWitnessLocalL,
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q, v))).smul_const
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv]
    simp [NormedSpace.fromTangentSpace_symm_apply]
  refine ⟨hne, (isLocallyConformalSymplectic_linearLCSCartanTwoForm_iff
    lcelWitnessSigma contDiff_lcelWitnessL).mpr isRegularLinearLagrangian_lcelWitnessL, hLCEL,
    fun t ↦ ?_⟩
  have hq : HasDerivAt (fun s : ℝ ↦ q₀ + v₀ * s) v₀ t := by
    convert ((hasDerivAt_id' t).const_mul v₀).const_add q₀ using 1; ring
  have hv (s : ℝ) : fderiv ℝ (fun u ↦ lcelWitnessL (q₀ + v₀ * s, u)) v₀ 1 =
      Real.exp (q₀ + v₀ * s) * v₀ := by
    have hd : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (q₀ + v₀ * s) * u ^ 2)
        (Real.exp (q₀ + v₀ * s) * v₀) v₀ := by
      convert (hasDerivAt_pow 2 v₀).const_mul ((1 / 2 : ℝ) * Real.exp (q₀ + v₀ * s)) using 1; ring
    change fderiv ℝ (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (q₀ + v₀ * s) * u ^ 2) v₀ 1 = _
    rw [hd.hasFDerivAt.fderiv]; simp [smul_eq_mul]
  have hqd : fderiv ℝ (fun y ↦ lcelWitnessL (y, v₀)) (q₀ + v₀ * t) 1 =
      (1 / 2 : ℝ) * Real.exp (q₀ + v₀ * t) * v₀ ^ 2 := by
    change fderiv ℝ (fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp y * v₀ ^ 2) (q₀ + v₀ * t) 1 = _
    rw [(((Real.hasDerivAt_exp (q₀ + v₀ * t)).const_mul (1 / 2 : ℝ)).mul_const
      (v₀ ^ 2)).hasFDerivAt.fderiv]; simp [smul_eq_mul]
  have hid (x : ℝ) : fderiv ℝ (lcelWitnessSigma : ℝ → ℝ) (q₀ + v₀ * t) x = x := by
    change fderiv ℝ id (q₀ + v₀ * t) x = x; rw [fderiv_id]; rfl
  refine ⟨by rw [lcelWitnessField_apply, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply]; exact hq.prodMk (hasDerivAt_const t v₀), ?_⟩
  simp_rw [hv, hqd, hid]
  refine (show HasDerivAt (fun s : ℝ ↦ Real.exp (q₀ + v₀ * s) * v₀)
      (Real.exp (q₀ + v₀ * t) * v₀ ^ 2) t from by
    convert hq.exp.mul_const v₀ using 1; ring).congr_deriv (by simp [lcelWitnessL]; ring)

end LCELWitness

end Papers.arxiv_2403_00312

end
