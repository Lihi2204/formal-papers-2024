module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19536.PreliminariesGradient

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $1$-Meridional Mappings and Radially Holomorphic Functions in $\mathbb{R}^3$

This module formalizes the first part of Section 5 of Dmitry Bryukhov, *"Potential Vector Fields in
$\mathbb{R}^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"*
(`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 1665–1742, 1776–1789, and
1844–1848), under standard Lean axioms.

## Main declarations

* `meridianMap`, `IsMeridionalCRPairOn`, `IsMeridionalVel1PairOn`, `meridional1Field3`,
  `meridional1JacobianMatrix`, `meridional1JacobianMatrix_charpoly`,
  `meridional1JacobianMatrix_det_eq_zero_iff`: the $\alpha = 1$ meridian Cauchy–Riemann and
  velocity systems, explicit $3 \times 3$ Jacobian matrix, factored characteristic polynomial, and
  degenerate-point characterization.
* `radialQuatFunc`, `radialDerivPair`, `radialCauchyRiemannPair`, `radialDerivOp`,
  `radialCauchyRiemannOp`, `IsRadiallyHolomorphicOn`, `IsRadiallyAntiHolomorphicOn`,
  `radialCauchyRiemannOp_eq_zero_iff`, `isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn`,
  `harmonic_of_isMeridionalCRPairOn`, `isRadiallyHolomorphicOn_contDiffOn`,
  `radialDerivOp_eq_partialDeriv0_and_isRadiallyHolomorphicOn`: reduced-quaternion radial functions,
  the radial differential operators $\partial_{\mathrm{rad}}$ and
  $\overline{\partial}_{\mathrm{rad}}$
  (including ray and longitudinal line-derivative representations), radially holomorphic and
  anti-holomorphic functions, equivalence with the meridian Cauchy–Riemann system, $C^\infty$
  regularity, and harmonicity.

## Source correspondence

* Section 5 (`sec5`, lines 1665–1742, 1776–1789, 1844–1848):
  - $\alpha = 1$ systems & Jacobian (lines 1671–1723): eqns `CR-merid`, `Bryukhov-vector-1`,
    `VG tensor-merid-1`, `characteristic-1`, roots, and `degenerate-1`.
  - Radially holomorphic operators & regularity (lines 1725–1742, 1776–1789, 1844–1848):
    Definition 26 (`CRDO-con`), equivalence with `IsMeridionalCRPairOn` (`invar`), 2D
    harmonicity, and $C^\infty$ regularity.
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coordCLM2 (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Meridian projection $(x_0, x_1, x_2) \mapsto (x_0, \rho(x))$ from $\mathbb{R}^3$ to
$\mathbb{R}^2$. -/
@[expose] def meridianMap (x : Vec3) : Vec2 := vec2 (x 0) (cylRho x)

/-- Unfolding lemma for `meridianMap`. -/
theorem meridianMap_def (x : Vec3) : meridianMap x = vec2 (x 0) (cylRho x) := by rfl

@[simp, grind =]
theorem meridianMap_apply_zero (x : Vec3) : meridianMap x 0 = x 0 := by rfl

@[simp, grind =]
theorem meridianMap_apply_one (x : Vec3) : meridianMap x 1 = cylRho x := by rfl

private theorem contDiffAt_cylRho_pos {x : Vec3} (hx : 0 < cylRho x) (k : ℕ∞) :
    ContDiffAt ℝ k cylRho x := by
  have hsq : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact (sq_pos_of_pos hx).ne'
  have hc : ContDiffAt ℝ k (fun y : Vec3 ↦ coordCLM3 1 y ^ 2 + coordCLM3 2 y ^ 2) x :=
    (((coordCLM3 1).contDiff.pow 2).add ((coordCLM3 2).contDiff.pow 2)).contDiffAt
  exact (Real.contDiffAt_sqrt hsq).comp x
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))

private theorem partialDeriv_cylRho {x : Vec3} (hx : 0 < cylRho x) :
    DifferentiableAt ℝ cylRho x ∧
      partialDeriv 0 cylRho x = 0 ∧
      partialDeriv 1 cylRho x = x 1 / cylRho x ∧
      partialDeriv 2 cylRho x = x 2 / cylRho x := by
  have hdiff := (contDiffAt_cylRho_pos hx 1).differentiableAt one_ne_zero
  have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hpoly_fd : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2)
      ((coordCLM3 1 x • coordCLM3 1 + coordCLM3 1 x • coordCLM3 1) +
        (coordCLM3 2 x • coordCLM3 2 + coordCLM3 2 x • coordCLM3 2)) x := by
    simp only [sq]
    exact ((coordCLM3 1).hasFDerivAt.mul (coordCLM3 1).hasFDerivAt).add
      ((coordCLM3 2).hasFDerivAt.mul (coordCLM3 2).hasFDerivAt)
  have hs := Real.hasDerivAt_sqrt hsq_pos.ne'
  have hp : ∀ i : Fin 3, partialDeriv i cylRho x =
      partialDeriv i (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x / (2 * cylRho x) := fun i ↦ by
    change partialDeriv i (fun y : Vec3 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) x = _
    rw [partialDeriv_comp_real i hs.differentiableAt hpoly_fd.differentiableAt, hs.deriv,
      ← cylRho_def]
    ring
  have hp0 : partialDeriv 0 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 0 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM3, EuclideanSpace.proj]
  have hp1 : partialDeriv 1 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 1 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM3, EuclideanSpace.proj]; ring
  have hp2 : partialDeriv 2 (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x = 2 * x 2 := by
    rw [partialDeriv_def, hpoly_fd.fderiv]; simp [coordCLM3, EuclideanSpace.proj]; ring
  refine ⟨hdiff, ?_, ?_, ?_⟩
  · rw [hp 0, hp0]; ring
  · rw [hp 1, hp1]; field_simp [hx.ne']
  · rw [hp 2, hp2]; field_simp [hx.ne']

private def vec2PairCLM : (ℝ × ℝ) →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ vec2 p.1 p.2
      map_add' := fun a b ↦ by apply ext_vec2 <;> simp
      map_smul' := fun r a ↦ by apply ext_vec2 <;> simp }

private theorem hasFDerivAt_meridianMap {x : Vec3} (hx : 0 < cylRho x) :
    HasFDerivAt meridianMap
      (vec2PairCLM.comp ((coordCLM3 0).prod (fderiv ℝ cylRho x))) x := by
  have hpair : HasFDerivAt (fun y : Vec3 ↦ (coordCLM3 0 y, cylRho y))
      ((coordCLM3 0).prod (fderiv ℝ cylRho x)) x :=
    (coordCLM3 0).hasFDerivAt.prodMk (partialDeriv_cylRho hx).1.hasFDerivAt
  have hcomp := vec2PairCLM.hasFDerivAt.comp x hpair
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem partialDeriv_meridianMap_comp {f : Vec2 → ℝ} {x : Vec3}
    (hx : 0 < cylRho x) (hf : DifferentiableAt ℝ f (vec2 (x 0) (cylRho x))) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x ∧
      partialDeriv 0 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        partialDeriv 0 f (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 1 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        (x 1 / cylRho x) * partialDeriv 1 f (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 2 (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
        (x 2 / cylRho x) * partialDeriv 1 f (vec2 (x 0) (cylRho x)) := by
  have hm := hasFDerivAt_meridianMap hx
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ f (meridianMap y))
      ((fderiv ℝ f (meridianMap x)).comp _) x := hf.hasFDerivAt.comp x hm
  have heval : ∀ i : Fin 3, partialDeriv i (fun y : Vec3 ↦ f (vec2 (y 0) (cylRho y))) x =
      fderiv ℝ f (vec2 (x 0) (cylRho x))
        (vec2 (if i = 0 then 1 else 0) (partialDeriv i cylRho x)) := fun i ↦ by
    change partialDeriv i (fun y : Vec3 ↦ f (meridianMap y)) x = _
    rw [partialDeriv_def, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, vec2PairCLM, LinearMap.coe_toContinuousLinearMap']
    congr 1
    apply ext_vec2
    · simp only [ContinuousLinearMap.prod_apply, coordCLM3, EuclideanSpace.proj, Fin.isValue]
      fin_cases i <;> simp
    · simp only [ContinuousLinearMap.prod_apply, partialDeriv_def]
      rfl
  have hdecomp : ∀ a b : ℝ,
      vec2 a b = a • EuclideanSpace.single (0 : Fin 2) 1 +
        b • EuclideanSpace.single (1 : Fin 2) 1 := fun a b ↦ by
    apply ext_vec2 <;> simp
  have hlin : ∀ a b : ℝ,
      fderiv ℝ f (vec2 (x 0) (cylRho x)) (vec2 a b) =
        a * partialDeriv 0 f (vec2 (x 0) (cylRho x)) +
          b * partialDeriv 1 f (vec2 (x 0) (cylRho x)) := fun a b ↦ by
    rw [hdecomp a b, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partialDeriv_def,
      partialDeriv_def]
  obtain ⟨_, hp0, hp1, hp2⟩ := partialDeriv_cylRho hx
  refine ⟨hcomp.differentiableAt, ?_, ?_, ?_⟩
  · rw [heval 0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hp0, hlin]; ring
  · rw [heval 1, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hp1, hlin]; ring
  · rw [heval 2, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hp2, hlin]; ring

private theorem partialDeriv_component_differentiableAt2 {f : Vec2 → ℝ} {p : Vec2}
    (hf : ContDiffAt ℝ 2 f p) (i : Fin 2) : DifferentiableAt ℝ (partialDeriv i f) p :=
  (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1)))

/-! ### 1. $\alpha = 1$ Meridional Systems, Jacobian, Roots, and Degenerate Points -/

/-- The $\alpha = 1$ meridian Cauchy–Riemann system
$\partial_{x_0} u_0 - \partial_\rho u_\rho = 0$, $\partial_\rho u_0 = -\partial_{x_0} u_\rho$
on `U ⊆ Vec2`. -/
@[expose] def IsMeridionalCRPairOn (u₀ uRho : Vec2 → ℝ) (U : Set Vec2) : Prop :=
  ∀ p ∈ U,
    partialDeriv 0 u₀ p - partialDeriv 1 uRho p = 0 ∧
      partialDeriv 1 u₀ p = -partialDeriv 0 uRho p

/-- Unfolding lemma for `IsMeridionalCRPairOn`. -/
theorem isMeridionalCRPairOn_def (u₀ uRho : Vec2 → ℝ) (U : Set Vec2) :
    IsMeridionalCRPairOn u₀ uRho U ↔
      ∀ p ∈ U, partialDeriv 0 u₀ p - partialDeriv 1 uRho p = 0 ∧
        partialDeriv 1 u₀ p = -partialDeriv 0 uRho p := by exact Iff.rfl

/-- The $\alpha = 1$ meridional velocity system
$\partial_{x_0} V_0 + \partial_\rho V_\rho = 0$, $\partial_\rho V_0 = \partial_{x_0} V_\rho$
on `U ⊆ Vec2`. -/
@[expose] def IsMeridionalVel1PairOn (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) : Prop :=
  ∀ p ∈ U,
    partialDeriv 0 V₀ p + partialDeriv 1 VRho p = 0 ∧
      partialDeriv 1 V₀ p = partialDeriv 0 VRho p

/-- Unfolding lemma for `IsMeridionalVel1PairOn`. -/
theorem isMeridionalVel1PairOn_def (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) :
    IsMeridionalVel1PairOn V₀ VRho U ↔
      ∀ p ∈ U, partialDeriv 0 V₀ p + partialDeriv 1 VRho p = 0 ∧
        partialDeriv 1 V₀ p = partialDeriv 0 VRho p := by exact Iff.rfl

/-- Under $(u_0, u_\rho) = (V_0, -V_\rho)$, the meridian Cauchy–Riemann system is equivalent to
the $\alpha = 1$ meridional velocity system. -/
theorem isMeridionalCRPairOn_neg_iff (V₀ VRho : Vec2 → ℝ) (U : Set Vec2) :
    IsMeridionalCRPairOn V₀ (fun p ↦ -VRho p) U ↔ IsMeridionalVel1PairOn V₀ VRho U := by
  refine forall₂_congr fun p _ ↦ ?_
  simp only [partialDeriv_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- 3D meridional vector field $\vec V = (V_0(x_0, \rho), (x_1/\rho) V_\rho(x_0, \rho),
(x_2/\rho) V_\rho(x_0, \rho))$ lifted from `(V₀, VRho)` on the meridian plane. -/
@[expose] def meridional1Field3 (V₀ VRho : Vec2 → ℝ) (x : Vec3) : Vec3 :=
  vec3 (V₀ (vec2 (x 0) (cylRho x)))
    (x 1 / cylRho x * VRho (vec2 (x 0) (cylRho x)))
    (x 2 / cylRho x * VRho (vec2 (x 0) (cylRho x)))

/-- Unfolding lemma for `meridional1Field3`. -/
theorem meridional1Field3_def (V₀ VRho : Vec2 → ℝ) (x : Vec3) :
    meridional1Field3 V₀ VRho x =
      vec3 (V₀ (vec2 (x 0) (cylRho x)))
        (x 1 / cylRho x * VRho (vec2 (x 0) (cylRho x)))
        (x 2 / cylRho x * VRho (vec2 (x 0) (cylRho x))) := by rfl

@[simp, grind =]
theorem meridional1Field3_apply_zero (V₀ VRho : Vec2 → ℝ) (x : Vec3) :
    meridional1Field3 V₀ VRho x 0 = V₀ (vec2 (x 0) (cylRho x)) := by rfl

@[simp, grind =]
theorem meridional1Field3_apply_one (V₀ VRho : Vec2 → ℝ) (x : Vec3) :
    meridional1Field3 V₀ VRho x 1 = x 1 / cylRho x * VRho (vec2 (x 0) (cylRho x)) := by rfl

@[simp, grind =]
theorem meridional1Field3_apply_two (V₀ VRho : Vec2 → ℝ) (x : Vec3) :
    meridional1Field3 V₀ VRho x 2 = x 2 / cylRho x * VRho (vec2 (x 0) (cylRho x)) := by rfl

/-- Explicit $\alpha = 1$ Jacobian matrix $\mathbf{J}(\vec V)$ at $(x_1, x_2)$ with
$\rho = \sqrt{x_1^2 + x_2^2}$, $V_\rho = \mathrm{vr}$, $\partial_{x_0} V_\rho = d_0\mathrm{vr}$,
$\partial_\rho V_\rho = d_1\mathrm{vr}$. -/
def meridional1JacobianMatrix (x₁ x₂ vr d₀vr d₁vr : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
  ![![-d₁vr, d₀vr * (x₁ / ρ), d₀vr * (x₂ / ρ)],
    ![d₀vr * (x₁ / ρ), d₁vr * (x₁ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₂ ^ 2 / ρ ^ 2),
      (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)],
    ![d₀vr * (x₂ / ρ), (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2),
      d₁vr * (x₂ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₁ ^ 2 / ρ ^ 2)]]

/-- Unfolding lemma for `meridional1JacobianMatrix`. -/
theorem meridional1JacobianMatrix_def (x₁ x₂ vr d₀vr d₁vr : ℝ) :
    meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr =
      let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
      ![![-d₁vr, d₀vr * (x₁ / ρ), d₀vr * (x₂ / ρ)],
        ![d₀vr * (x₁ / ρ), d₁vr * (x₁ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₂ ^ 2 / ρ ^ 2),
          (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)],
        ![d₀vr * (x₂ / ρ), (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2),
          d₁vr * (x₂ ^ 2 / ρ ^ 2) + (vr / ρ) * (x₁ ^ 2 / ρ ^ 2)]] := by
  rfl

/-- On open `U ⊆ {p : Vec2 | 0 < p 1}`, the lifted 3D meridional field `meridional1Field3 V₀ VRho`
solves the $\alpha = 1$ cylindrically layered potential system on the preimage domain iff
`(V₀, VRho)` solves `IsMeridionalVel1PairOn V₀ VRho U`, and wherever `IsMeridionalVel1PairOn` holds
its Jacobian matrix equals `meridional1JacobianMatrix`. -/
theorem meridional1Field3_isCylLayered_and_jacobian {V₀ VRho : Vec2 → ℝ} {U : Set Vec2}
    (hU : IsOpen U) (hU_pos : ∀ p ∈ U, 0 < p 1)
    (hV₀ : ContDiffOn ℝ 1 V₀ U) (hVRho : ContDiffOn ℝ 1 VRho U) :
    let Ω : Set Vec3 := {x : Vec3 | vec2 (x 0) (cylRho x) ∈ U}
    (IsCylLayeredPotentialFieldOn 1 (meridional1Field3 V₀ VRho) Ω ↔
      IsMeridionalVel1PairOn V₀ VRho U) ∧
      (IsMeridionalVel1PairOn V₀ VRho U →
        ∀ x ∈ Ω, jacobianMatrix (meridional1Field3 V₀ VRho) x =
          meridional1JacobianMatrix (x 1) (x 2) (VRho (vec2 (x 0) (cylRho x)))
            (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
            (partialDeriv 1 VRho (vec2 (x 0) (cylRho x)))) := by
  intro Ω
  have hx_pos : ∀ x ∈ Ω, 0 < cylRho x := fun x hx ↦ hU_pos (vec2 (x 0) (cylRho x)) hx
  have hderivs : ∀ x ∈ Ω,
      let p := vec2 (x 0) (cylRho x)
      let ρ := cylRho x
      let vr := VRho p
      let d₀v0 := partialDeriv 0 V₀ p
      let d₁v0 := partialDeriv 1 V₀ p
      let d₀vr := partialDeriv 0 VRho p
      let d₁vr := partialDeriv 1 VRho p
      partialDeriv 0 (fun y ↦ meridional1Field3 V₀ VRho y 0) x = d₀v0 ∧
      partialDeriv 1 (fun y ↦ meridional1Field3 V₀ VRho y 0) x = (x 1 / ρ) * d₁v0 ∧
      partialDeriv 2 (fun y ↦ meridional1Field3 V₀ VRho y 0) x = (x 2 / ρ) * d₁v0 ∧
      partialDeriv 0 (fun y ↦ meridional1Field3 V₀ VRho y 1) x = d₀vr * (x 1 / ρ) ∧
      partialDeriv 1 (fun y ↦ meridional1Field3 V₀ VRho y 1) x =
        d₁vr * (x 1 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 2 ^ 2 / ρ ^ 2) ∧
      partialDeriv 2 (fun y ↦ meridional1Field3 V₀ VRho y 1) x =
        (d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2) ∧
      partialDeriv 0 (fun y ↦ meridional1Field3 V₀ VRho y 2) x = d₀vr * (x 2 / ρ) ∧
      partialDeriv 1 (fun y ↦ meridional1Field3 V₀ VRho y 2) x =
        (d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2) ∧
      partialDeriv 2 (fun y ↦ meridional1Field3 V₀ VRho y 2) x =
        d₁vr * (x 2 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 1 ^ 2 / ρ ^ 2) := by
    intro x hx
    have hρ : 0 < cylRho x := hx_pos x hx
    have hρ_ne : cylRho x ≠ 0 := hρ.ne'
    have hρ_sq : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
    have hv0d : DifferentiableAt ℝ V₀ (vec2 (x 0) (cylRho x)) :=
      (hV₀.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hvrd : DifferentiableAt ℝ VRho (vec2 (x 0) (cylRho x)) :=
      (hVRho.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    obtain ⟨_, h0_0, h0_1, h0_2⟩ := partialDeriv_meridianMap_comp hρ hv0d
    obtain ⟨hvr_diff, hvr_0, hvr_1, hvr_2⟩ := partialDeriv_meridianMap_comp hρ hvrd
    obtain ⟨hρ_diff, hρ_0, hρ_1, hρ_2⟩ := partialDeriv_cylRho hρ
    have hc1d : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x := (coordCLM3 1).differentiableAt
    have hc2d : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coordCLM3 2).differentiableAt
    have hq1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1 / cylRho y) x :=
      (hc1d.mul (hρ_diff.inv hρ_ne)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (y 1) (cylRho y))
    have hq2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2 / cylRho y) x :=
      (hc2d.mul (hρ_diff.inv hρ_ne)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv (y 2) (cylRho y))
    have hq1_0 : partialDeriv 0 (fun y : Vec3 ↦ y 1 / cylRho y) x = 0 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 1) 0 hc1d hρ_diff hρ_ne, hρ_0,
        partialDeriv_coord_ne (by decide) x]; ring
    have hq1_1 : partialDeriv 1 (fun y : Vec3 ↦ y 1 / cylRho y) x = x 2 ^ 2 / cylRho x ^ 3 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 1) 1 hc1d hρ_diff hρ_ne, hρ_1,
        partialDeriv_coord_same]; field_simp [hρ_ne]; linarith [hρ_sq]
    have hq1_2 : partialDeriv 2 (fun y : Vec3 ↦ y 1 / cylRho y) x =
        -(x 1 * x 2) / cylRho x ^ 3 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 1) 2 hc1d hρ_diff hρ_ne, hρ_2,
        partialDeriv_coord_ne (by decide) x]; field_simp [hρ_ne]; ring
    have hq2_0 : partialDeriv 0 (fun y : Vec3 ↦ y 2 / cylRho y) x = 0 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 2) 0 hc2d hρ_diff hρ_ne, hρ_0,
        partialDeriv_coord_ne (by decide) x]; ring
    have hq2_1 : partialDeriv 1 (fun y : Vec3 ↦ y 2 / cylRho y) x =
        -(x 1 * x 2) / cylRho x ^ 3 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 2) 1 hc2d hρ_diff hρ_ne, hρ_1,
        partialDeriv_coord_ne (by decide) x]; field_simp [hρ_ne]; ring
    have hq2_2 : partialDeriv 2 (fun y : Vec3 ↦ y 2 / cylRho y) x = x 1 ^ 2 / cylRho x ^ 3 := by
      rw [partialDeriv_div (f := fun y : Vec3 ↦ y 2) 2 hc2d hρ_diff hρ_ne, hρ_2,
        partialDeriv_coord_same]; field_simp [hρ_ne]; linarith [hρ_sq]
    simp only [meridional1Field3, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    refine ⟨h0_0, h0_1, h0_2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [partialDeriv_mul 0 hq1 hvr_diff, hq1_0, hvr_0]; ring
    · rw [partialDeriv_mul 1 hq1 hvr_diff, hq1_1, hvr_1]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 2 hq1 hvr_diff, hq1_2, hvr_2]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 0 hq2 hvr_diff, hq2_0, hvr_0]; ring
    · rw [partialDeriv_mul 1 hq2 hvr_diff, hq2_1, hvr_1]; field_simp [hρ_ne]; ring
    · rw [partialDeriv_mul 2 hq2 hvr_diff, hq2_2, hvr_2]; field_simp [hρ_ne]; ring
  refine ⟨?_, fun hPair x hx ↦ ?_⟩
  · constructor
    · intro hCyl p hpU
      let x : Vec3 := vec3 (p 0) (p 1) 0
      have hp1 : 0 < p 1 := hU_pos p hpU
      have hρx : cylRho x = p 1 := by simp [x, cylRho_vec3, Real.sqrt_sq hp1.le]
      have hx_eq : vec2 (x 0) (cylRho x) = p := by apply ext_vec2 <;> simp [x, hρx]
      have hx_mem : x ∈ Ω := by change vec2 (x 0) (cylRho x) ∈ U; rwa [hx_eq]
      obtain ⟨d00, d01, _, d10, d11, _, _, _, d22⟩ := hderivs x hx_mem
      obtain ⟨hdiv, hcurl⟩ := hCyl x hx_mem
      rw [curl3_eq_zero_iff] at hcurl
      rw [div3_def, d00, d11, d22, hx_eq, hρx] at hdiv
      simp only [meridional1Field3, vec3_apply_one, vec3_apply_two, hρx] at hdiv
      have hx1 : x 1 = p 1 := rfl
      have hx2 : x 2 = 0 := rfl
      rw [hx1, hx2, show vec2 (x 0) (p 1) = p by apply ext_vec2 <;> simp [x]] at hdiv
      have hdiv' : partialDeriv 0 V₀ p + partialDeriv 1 VRho p = 0 := by
        field_simp [hp1.ne'] at hdiv
        have hmul2 : p 1 ^ 3 * (partialDeriv 0 V₀ p + partialDeriv 1 VRho p) = 0 := by linarith
        exact (mul_eq_zero.mp hmul2).resolve_left (pow_ne_zero 3 hp1.ne')
      have h01 := hcurl.1
      rw [d10, d01, hx_eq, hρx, hx1, div_self hp1.ne', mul_one, one_mul] at h01
      exact ⟨hdiv', h01.symm⟩
    · intro hPair x hx
      obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hderivs x hx
      obtain ⟨hpair1, hpair2⟩ := hPair (vec2 (x 0) (cylRho x)) hx
      have hρ : 0 < cylRho x := hx_pos x hx
      have hρ_ne : cylRho x ≠ 0 := hρ.ne'
      have hρ_sq : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
      refine ⟨?_, ?_⟩
      · rw [div3_def, d00, d11, d22]
        simp only [meridional1Field3, vec3_apply_one, vec3_apply_two]
        rw [← mul_right_inj' (pow_ne_zero 3 hρ_ne), mul_zero]
        have hpoly : cylRho x ^ 3 * (partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) +
            (partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) * (x 1 ^ 2 / cylRho x ^ 2) +
              VRho (vec2 (x 0) (cylRho x)) / cylRho x * (x 2 ^ 2 / cylRho x ^ 2)) +
            (partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) * (x 2 ^ 2 / cylRho x ^ 2) +
              VRho (vec2 (x 0) (cylRho x)) / cylRho x * (x 1 ^ 2 / cylRho x ^ 2)) -
            1 * (x 1 / cylRho x ^ 2 * (x 1 / cylRho x * VRho (vec2 (x 0) (cylRho x))) +
              x 2 / cylRho x ^ 2 * (x 2 / cylRho x * VRho (vec2 (x 0) (cylRho x))))) =
            cylRho x ^ 3 * partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) +
              (x 1 ^ 2 + x 2 ^ 2) * cylRho x * partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) := by
          field_simp [hρ_ne]; ring
        rw [hpoly, ← hρ_sq, show cylRho x ^ 3 * partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) +
            cylRho x ^ 2 * cylRho x * partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) =
            cylRho x ^ 3 * (partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) +
              partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) by ring, hpair1, mul_zero]
      · rw [curl3_eq_zero_iff, d01, d02, d10, d12, d20, d21, hpair2]
        exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨d00, d01, d02, d10, d11, d12, d20, d21, d22⟩ := hderivs x hx
    obtain ⟨hpair1, hpair2⟩ := hPair (vec2 (x 0) (cylRho x)) hx
    have hv0 : partialDeriv 0 V₀ (vec2 (x 0) (cylRho x)) =
        -partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) := by linarith
    ext l m
    fin_cases l <;> fin_cases m <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      rw [jacobianMatrix_apply] <;>
      first | (rw [d00, hv0]; rfl) | (rw [d01, hpair2, mul_comm]; rfl) |
        (rw [d02, hpair2, mul_comm]; rfl) | (rw [d10]; rfl) | (rw [d11]; rfl) |
        (rw [d12]; rfl) | (rw [d20]; rfl) | (rw [d21]; rfl) | (rw [d22]; rfl)

/-- Exact characteristic polynomial of `meridional1JacobianMatrix` when `ρ = √(x₁² + x₂²) > 0`:
$\chi(\lambda) = \lambda^3 - \frac{V_\rho}{\rho}\lambda^2 -
\left[(\partial_{x_0}V_\rho)^2 + (\partial_\rho V_\rho)^2\right]\lambda +
\frac{V_\rho}{\rho}\left[(\partial_{x_0}V_\rho)^2 + (\partial_\rho V_\rho)^2\right]$,
factoring completely into $(\lambda - V_\rho/\rho)(\lambda - s)(\lambda + s)$ where
$s = \sqrt{(\partial_{x_0}V_\rho)^2 + (\partial_\rho V_\rho)^2}$. -/
theorem meridional1JacobianMatrix_charpoly {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    let s : ℝ := Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2)
    (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).charpoly =
      X ^ 3 - C (vr / ρ) * X ^ 2 - C (d₀vr ^ 2 + d₁vr ^ 2) * X +
        C ((vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2)) ∧
      (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).charpoly =
        (X - C (vr / ρ)) * (X - C s) * (X - C (-s)) := by
  intro ρ s
  have hρ_sq : ρ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hs_sq : s ^ 2 = d₀vr ^ 2 + d₁vr ^ 2 := Real.sq_sqrt (by positivity)
  rw [charpoly_fin_three_eq_invariants]
  have hI : invariantI (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr) = vr / ρ := by
    rw [invariantI_eq_add_diag]
    simp only [meridional1JacobianMatrix, cons_val_zero, cons_val_one, cons_val_two]
    change -d₁vr + (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
      (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) = vr / ρ
    have halg :
        -d₁vr + (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
          (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) =
          -d₁vr + (d₁vr + vr / ρ) * ((x₁ ^ 2 + x₂ ^ 2) / ρ ^ 2) := by
      field_simp [hρ_ne]
      ring
    rw [halg, ← hρ_sq, div_self (pow_ne_zero 2 hρ_ne), mul_one]; ring
  have hII :
      invariantII (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr) = -(d₀vr ^ 2 + d₁vr ^ 2) := by
    rw [invariantII_def]
    simp only [meridional1JacobianMatrix, cons_val_zero, cons_val_one, cons_val_two]
    change -d₁vr * (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
        -d₁vr * (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) +
        (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
          (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) -
        d₀vr * (x₁ / ρ) * (d₀vr * (x₁ / ρ)) -
        d₀vr * (x₂ / ρ) * (d₀vr * (x₂ / ρ)) -
        (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) =
      -(d₀vr ^ 2 + d₁vr ^ 2)
    have halg :
        -d₁vr * (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) +
          -d₁vr * (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) +
          (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
            (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) -
          d₀vr * (x₁ / ρ) * (d₀vr * (x₁ / ρ)) -
          d₀vr * (x₂ / ρ) * (d₀vr * (x₂ / ρ)) -
          (d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) =
          (-d₁vr ^ 2 - d₀vr ^ 2 - d₁vr * vr / ρ) * ((x₁ ^ 2 + x₂ ^ 2) / ρ ^ 2) +
            (d₁vr * vr / ρ) * ((x₁ ^ 2 + x₂ ^ 2) ^ 2 / ρ ^ 4) := by
      field_simp [hρ_ne]; ring
    rw [halg, ← hρ_sq, div_self (pow_ne_zero 2 hρ_ne),
      show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring, div_self (pow_ne_zero 4 hρ_ne)]
    ring
  have hIII : invariantIII (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr) =
      -(vr / ρ * (d₀vr ^ 2 + d₁vr ^ 2)) := by
    rw [invariantIII_def, Matrix.det_fin_three]
    simp only [meridional1JacobianMatrix, cons_val_zero, cons_val_one, cons_val_two]
    change -d₁vr * (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
          (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) -
        -d₁vr * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) *
          ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) -
        d₀vr * (x₁ / ρ) * (d₀vr * (x₁ / ρ)) *
          (d₁vr * (x₂ ^ 2 / ρ ^ 2) + vr / ρ * (x₁ ^ 2 / ρ ^ 2)) +
        d₀vr * (x₁ / ρ) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) * (d₀vr * (x₂ / ρ)) +
        d₀vr * (x₂ / ρ) * (d₀vr * (x₁ / ρ)) * ((d₁vr - vr / ρ) * (x₁ * x₂ / ρ ^ 2)) -
        d₀vr * (x₂ / ρ) * (d₁vr * (x₁ ^ 2 / ρ ^ 2) + vr / ρ * (x₂ ^ 2 / ρ ^ 2)) *
          (d₀vr * (x₂ / ρ)) = _
    have hlin : x₁ ^ 2 = ρ ^ 2 - x₂ ^ 2 := by linarith [hρ_sq]
    field_simp [hρ_ne]
    rw [hlin]; ring
  rw [hI, hII, hIII]
  refine ⟨by simp only [map_neg]; ring, ?_⟩
  have hC : C (s ^ 2) = C (d₀vr ^ 2 + d₁vr ^ 2) := by rw [hs_sq]
  have hfac : (X - C (vr / ρ)) * (X - C s) * (X - C (-s)) =
      X ^ 3 - C (vr / ρ) * X ^ 2 - C (s ^ 2) * X + C ((vr / ρ) * s ^ 2) := by
    simp only [map_neg, map_mul, map_pow]; ring
  rw [hfac, hC]
  have hmulC : C (vr / ρ * s ^ 2) = C (vr / ρ) * C (s ^ 2) := map_mul C _ _
  rw [hmulC, hC, ← map_mul]
  simp only [map_neg]
  ring

/-- Explicit determinant and degenerate-point characterization of `meridional1JacobianMatrix`:
for $\rho = \sqrt{x_1^2 + x_2^2} > 0$, $\det = 0 \iff V_\rho = 0 \lor (\partial_{x_0}V_\rho)^2 +
(\partial_\rho V_\rho)^2 = 0$ (equivalently $V_\rho = 0 \lor (\partial_{x_0}V_\rho = 0 \wedge
\partial_\rho V_\rho = 0)$). -/
theorem meridional1JacobianMatrix_det_eq_zero_iff {x₁ x₂ vr d₀vr d₁vr : ℝ}
    (hρ : 0 < Real.sqrt (x₁ ^ 2 + x₂ ^ 2)) :
    let ρ : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
    (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det =
        -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2) ∧
      ((meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det = 0 ↔
        vr = 0 ∨ d₀vr ^ 2 + d₁vr ^ 2 = 0) ∧
      ((meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det = 0 ↔
        vr = 0 ∨ (d₀vr = 0 ∧ d₁vr = 0)) := by
  intro ρ
  have hcp := (meridional1JacobianMatrix_charpoly (x₁ := x₁) (x₂ := x₂)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ).1
  have hcoeff0 := congr_arg (fun p : ℝ[X] ↦ p.coeff 0) hcp
  have hdet0 : (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det =
      -(meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
    norm_num
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
    Nat.reduceEqDiff, ite_false, ite_true, mul_zero, sub_zero, zero_add] at hcoeff0
  have hdet : (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det =
      -(vr / ρ) * (d₀vr ^ 2 + d₁vr ^ 2) := by
    rw [hdet0, hcoeff0]; ring
  have h1 : (meridional1JacobianMatrix x₁ x₂ vr d₀vr d₁vr).det = 0 ↔
      vr = 0 ∨ d₀vr ^ 2 + d₁vr ^ 2 = 0 := by
    rw [hdet, mul_eq_zero, neg_eq_zero, div_eq_zero_iff, or_iff_left hρ.ne']
  have hsum : d₀vr ^ 2 + d₁vr ^ 2 = 0 ↔ d₀vr = 0 ∧ d₁vr = 0 :=
    ⟨fun h ↦ ⟨by nlinarith [sq_nonneg d₀vr, sq_nonneg d₁vr],
      by nlinarith [sq_nonneg d₀vr, sq_nonneg d₁vr]⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  exact ⟨hdet, h1, h1.trans (or_congr_right hsum)⟩

/-! ### 2. Radial Operators and Radially Holomorphic Functions -/

/-- Reduced-quaternion radial function $G(x) = g(x_0, \rho) + I(x) \hat{g}(x_0, \rho)$ on
$\mathbb{R}^3$. -/
@[expose] def radialQuatFunc (g gHat : Vec2 → ℝ) (x : Vec3) : Quaternion ℝ :=
  (g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) +
    radialImagUnit x * (gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ)

/-- Unfolding lemma for `radialQuatFunc`. -/
theorem radialQuatFunc_def (g gHat : Vec2 → ℝ) (x : Vec3) :
    radialQuatFunc g gHat x =
      (g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) +
        radialImagUnit x * (gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ) := by rfl

/-- Quaternion conjugate $\overline{G}(x) = g(x_0, \rho) - I(x) \hat{g}(x_0, \rho)$ of
`radialQuatFunc`. -/
@[simp, grind =]
theorem star_radialQuatFunc (g gHat : Vec2 → ℝ) (x : Vec3) :
    star (radialQuatFunc g gHat x) =
      (g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) -
        radialImagUnit x * (gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ) := by
  ext <;> simp [radialQuatFunc] <;> ring

/-- Reduced-quaternion $k$-part of `radialQuatFunc` vanishes identically. -/
@[simp, grind =]
theorem radialQuatFunc_imK (g gHat : Vec2 → ℝ) (x : Vec3) :
    (radialQuatFunc g gHat x).imK = 0 := by
  simp [radialQuatFunc]

/-- Real part of `radialQuatFunc g gHat x` equals $g(x_0, \rho)$. -/
@[simp, grind =]
theorem radialQuatFunc_re (g gHat : Vec2 → ℝ) (x : Vec3) :
    (radialQuatFunc g gHat x).re = g (vec2 (x 0) (cylRho x)) := by
  simp [radialQuatFunc]

/-- Scalar-part / radial-imaginary-part extensionality for `radialQuatFunc` off the $x_0$-axis. -/
theorem radialQuatFunc_eq_zero_iff {g gHat : Vec2 → ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    radialQuatFunc g gHat x = 0 ↔
      g (vec2 (x 0) (cylRho x)) = 0 ∧ gHat (vec2 (x 0) (cylRho x)) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [radialQuatFunc, h1, h2]⟩
  have hre : (radialQuatFunc g gHat x).re = 0 := by rw [h]; rfl
  rw [radialQuatFunc_re] at hre
  have him1 : (radialQuatFunc g gHat x).imI = 0 := by rw [h]; rfl
  have him2 : (radialQuatFunc g gHat x).imJ = 0 := by rw [h]; rfl
  have h1 : (radialQuatFunc g gHat x).imI = x 1 / cylRho x * gHat (vec2 (x 0) (cylRho x)) := by
    simp [radialQuatFunc]
  have h2 : (radialQuatFunc g gHat x).imJ = x 2 / cylRho x * gHat (vec2 (x 0) (cylRho x)) := by
    simp [radialQuatFunc]
  rw [h1] at him1
  rw [h2] at him2
  rcases (cylRho_pos_iff x).mp hx with hx1 | hx2
  · have hdiv : x 1 / cylRho x ≠ 0 := div_ne_zero hx1 hx.ne'
    exact ⟨hre, (mul_eq_zero.mp him1).resolve_left hdiv⟩
  · have hdiv : x 2 / cylRho x ≠ 0 := div_ne_zero hx2 hx.ne'
    exact ⟨hre, (mul_eq_zero.mp him2).resolve_left hdiv⟩

/-- Meridian component pair of the radial derivative operator $\partial_{\mathrm{rad}}$:
$(\frac{1}{2}(\partial_{x_0} g + \partial_\rho \hat{g}),
\frac{1}{2}(\partial_{x_0} \hat{g} - \partial_\rho g))$. -/
def radialDerivPair (g gHat : Vec2 → ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun p ↦ (partialDeriv 0 g p + partialDeriv 1 gHat p) / 2,
   fun p ↦ (partialDeriv 0 gHat p - partialDeriv 1 g p) / 2)

/-- Unfolding lemma for `radialDerivPair`. -/
theorem radialDerivPair_def (g gHat : Vec2 → ℝ) :
    radialDerivPair g gHat =
      (fun p ↦ (partialDeriv 0 g p + partialDeriv 1 gHat p) / 2,
       fun p ↦ (partialDeriv 0 gHat p - partialDeriv 1 g p) / 2) := by rfl

/-- Meridian component pair of the radial Cauchy–Riemann operator
$\overline{\partial}_{\mathrm{rad}}$:
$(\frac{1}{2}(\partial_{x_0} g - \partial_\rho \hat{g}),
\frac{1}{2}(\partial_{x_0} \hat{g} + \partial_\rho g))$. -/
def radialCauchyRiemannPair (g gHat : Vec2 → ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun p ↦ (partialDeriv 0 g p - partialDeriv 1 gHat p) / 2,
   fun p ↦ (partialDeriv 0 gHat p + partialDeriv 1 g p) / 2)

/-- Unfolding lemma for `radialCauchyRiemannPair`. -/
theorem radialCauchyRiemannPair_def (g gHat : Vec2 → ℝ) :
    radialCauchyRiemannPair g gHat =
      (fun p ↦ (partialDeriv 0 g p - partialDeriv 1 gHat p) / 2,
       fun p ↦ (partialDeriv 0 gHat p + partialDeriv 1 g p) / 2) := by rfl

/-- Radial differential operator $\partial_{\mathrm{rad}}(g + I \hat{g}) =
\frac{1}{2}(\partial_{x_0} - I \partial_\rho)(g + I \hat{g})$ evaluated at `x : Vec3`. -/
def radialDerivOp (g gHat : Vec2 → ℝ) (x : Vec3) : Quaternion ℝ :=
  radialQuatFunc (radialDerivPair g gHat).1 (radialDerivPair g gHat).2 x

/-- Unfolding lemma for `radialDerivOp`. -/
theorem radialDerivOp_def (g gHat : Vec2 → ℝ) (x : Vec3) :
    radialDerivOp g gHat x =
      radialQuatFunc (radialDerivPair g gHat).1 (radialDerivPair g gHat).2 x := by rfl

/-- Radial Cauchy–Riemann operator $\overline{\partial}_{\mathrm{rad}}(g + I \hat{g}) =
\frac{1}{2}(\partial_{x_0} + I \partial_\rho)(g + I \hat{g})$ evaluated at `x : Vec3`. -/
def radialCauchyRiemannOp (g gHat : Vec2 → ℝ) (x : Vec3) : Quaternion ℝ :=
  radialQuatFunc (radialCauchyRiemannPair g gHat).1 (radialCauchyRiemannPair g gHat).2 x

/-- Unfolding lemma for `radialCauchyRiemannOp`. -/
theorem radialCauchyRiemannOp_def (g gHat : Vec2 → ℝ) (x : Vec3) :
    radialCauchyRiemannOp g gHat x =
      radialQuatFunc (radialCauchyRiemannPair g gHat).1
        (radialCauchyRiemannPair g gHat).2 x := by rfl

private def quatCoeCLM : ℝ →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r ↦ (r : Quaternion ℝ)
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp [Quaternion.coe_mul_eq_smul] }

/-- Longitudinal line derivative $\partial_{x_0} G$ and radial ray derivative $\partial_\rho G$
of $G = g + I \hat{g}$, showing that $\frac{1}{2}(\partial_{x_0} - I \partial_\rho)G =
\partial_{\mathrm{rad}} G$ and $\frac{1}{2}(\partial_{x_0} + I \partial_\rho)G =
\overline{\partial}_{\mathrm{rad}} G$ off the $x_0$-axis. -/
theorem radialDerivOp_and_radialCauchyRiemannOp_eq_ray_derivs {g gHat : Vec2 → ℝ} {x : Vec3}
    (hx : 0 < cylRho x)
    (hg : DifferentiableAt ℝ g (vec2 (x 0) (cylRho x)))
    (hgHat : DifferentiableAt ℝ gHat (vec2 (x 0) (cylRho x))) :
    let d₀G := (partialDeriv 0 g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) +
      radialImagUnit x * (partialDeriv 0 gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ)
    let d₁G := (partialDeriv 1 g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) +
      radialImagUnit x * (partialDeriv 1 gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ)
    HasDerivAt (fun s ↦ radialQuatFunc g gHat (vec3 s (x 1) (x 2))) d₀G (x 0) ∧
      HasDerivAt (fun t ↦ radialQuatFunc g gHat
          (vec3 (x 0) (t * (x 1 / cylRho x)) (t * (x 2 / cylRho x)))) d₁G (cylRho x) ∧
      (1 / 2 : ℝ) • (d₀G - radialImagUnit x * d₁G) = radialDerivOp g gHat x ∧
      (1 / 2 : ℝ) • (d₀G + radialImagUnit x * d₁G) = radialCauchyRiemannOp g gHat x := by
  intro d₀G d₁G
  have hI_sq : radialImagUnit x ^ 2 = -1 := radialImagUnit_sq hx
  have hI_mul_self : radialImagUnit x * radialImagUnit x = -1 := by simpa [sq] using hI_sq
  have hconst_ray : ∀ t : ℝ, 0 < t →
      cylRho (vec3 (x 0) (t * (x 1 / cylRho x)) (t * (x 2 / cylRho x))) = t ∧
      radialImagUnit (vec3 (x 0) (t * (x 1 / cylRho x)) (t * (x 2 / cylRho x))) =
        radialImagUnit x := by
    intro t ht
    have hsum : (x 1 / cylRho x) ^ 2 + (x 2 / cylRho x) ^ 2 = 1 := by
      have hsq := cylRho_sq x
      field_simp [hx.ne']
      linarith
    have hρt : cylRho (vec3 (x 0) (t * (x 1 / cylRho x)) (t * (x 2 / cylRho x))) = t := by
      rw [cylRho_vec3]
      have hfac : (t * (x 1 / cylRho x)) ^ 2 + (t * (x 2 / cylRho x)) ^ 2 = t ^ 2 := by
        calc (t * (x 1 / cylRho x)) ^ 2 + (t * (x 2 / cylRho x)) ^ 2
            = t ^ 2 * ((x 1 / cylRho x) ^ 2 + (x 2 / cylRho x) ^ 2) := by ring
          _ = t ^ 2 := by rw [hsum, mul_one]
      rw [hfac, Real.sqrt_sq ht.le]
    refine ⟨hρt, by ext <;> simp [hρt, mul_div_cancel_left₀ _ ht.ne']⟩
  have hlong_eq : ∀ s : ℝ, radialQuatFunc g gHat (vec3 s (x 1) (x 2)) =
      (g (vec2 s (cylRho x)) : Quaternion ℝ) +
        radialImagUnit x * (gHat (vec2 s (cylRho x)) : Quaternion ℝ) := fun s ↦ by
    have hρs : cylRho (vec3 s (x 1) (x 2)) = cylRho x := rfl
    have hIs : radialImagUnit (vec3 s (x 1) (x 2)) = radialImagUnit x := by
      ext <;> simp [hρs]
    simp [radialQuatFunc, hρs, hIs]
  have hlong_path : HasDerivAt (fun s : ℝ ↦ vec2 s (cylRho x))
      (EuclideanSpace.single (0 : Fin 2) 1) (x 0) := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, cylRho x)) ((1, 0) : ℝ × ℝ) (x 0) :=
      (hasDerivAt_id (x 0)).prodMk (hasDerivAt_const (x 0) (cylRho x))
    exact (vec2PairCLM.hasFDerivAt.comp_hasDerivAt (x 0) hpair).congr_deriv
      (by apply ext_vec2 <;> simp [vec2PairCLM])
  have hdg0 : HasDerivAt (fun s ↦ g (vec2 s (cylRho x)))
      (partialDeriv 0 g (vec2 (x 0) (cylRho x))) (x 0) := by
    simpa only [Function.comp_def, ← partialDeriv_def] using
      hg.hasFDerivAt.comp_hasDerivAt (x 0) hlong_path
  have hdgHat0 : HasDerivAt (fun s ↦ gHat (vec2 s (cylRho x)))
      (partialDeriv 0 gHat (vec2 (x 0) (cylRho x))) (x 0) := by
    simpa only [Function.comp_def, ← partialDeriv_def] using
      hgHat.hasFDerivAt.comp_hasDerivAt (x 0) hlong_path
  have hD0 : HasDerivAt (fun s ↦ radialQuatFunc g gHat (vec3 s (x 1) (x 2))) d₀G (x 0) := by
    simp_rw [hlong_eq]
    exact (quatCoeCLM.hasFDerivAt.comp_hasDerivAt (x 0) hdg0).add
      ((quatCoeCLM.hasFDerivAt.comp_hasDerivAt (x 0) hdgHat0).const_mul (radialImagUnit x))
  have hray_path : HasDerivAt (fun t : ℝ ↦ vec2 (x 0) t)
      (EuclideanSpace.single (1 : Fin 2) 1) (cylRho x) := by
    have hpair : HasDerivAt (fun t : ℝ ↦ (x 0, t)) ((0, 1) : ℝ × ℝ) (cylRho x) :=
      (hasDerivAt_const (cylRho x) (x 0)).prodMk (hasDerivAt_id (cylRho x))
    exact (vec2PairCLM.hasFDerivAt.comp_hasDerivAt (cylRho x) hpair).congr_deriv
      (by apply ext_vec2 <;> simp [vec2PairCLM])
  have hdg1 : HasDerivAt (fun t ↦ g (vec2 (x 0) t))
      (partialDeriv 1 g (vec2 (x 0) (cylRho x))) (cylRho x) := by
    simpa only [Function.comp_def, ← partialDeriv_def] using
      hg.hasFDerivAt.comp_hasDerivAt (cylRho x) hray_path
  have hdgHat1 : HasDerivAt (fun t ↦ gHat (vec2 (x 0) t))
      (partialDeriv 1 gHat (vec2 (x 0) (cylRho x))) (cylRho x) := by
    simpa only [Function.comp_def, ← partialDeriv_def] using
      hgHat.hasFDerivAt.comp_hasDerivAt (cylRho x) hray_path
  have hD1_aux : HasDerivAt (fun t : ℝ ↦ (g (vec2 (x 0) t) : Quaternion ℝ) +
      radialImagUnit x * (gHat (vec2 (x 0) t) : Quaternion ℝ)) d₁G (cylRho x) :=
    (quatCoeCLM.hasFDerivAt.comp_hasDerivAt (cylRho x) hdg1).add
      ((quatCoeCLM.hasFDerivAt.comp_hasDerivAt (cylRho x) hdgHat1).const_mul (radialImagUnit x))
  have hD1 : HasDerivAt (fun t ↦ radialQuatFunc g gHat
      (vec3 (x 0) (t * (x 1 / cylRho x)) (t * (x 2 / cylRho x)))) d₁G (cylRho x) := by
    refine hD1_aux.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with t ht
    obtain ⟨hρt, hIt⟩ := hconst_ray t ht
    simp [radialQuatFunc, hρt, hIt]
  have hmul : radialImagUnit x * d₁G =
      radialImagUnit x * (partialDeriv 1 g (vec2 (x 0) (cylRho x)) : Quaternion ℝ) -
        (partialDeriv 1 gHat (vec2 (x 0) (cylRho x)) : Quaternion ℝ) := by
    dsimp only [d₁G]; rw [mul_add, ← mul_assoc, hI_mul_self]; noncomm_ring
  have hrad_deriv : (1 / 2 : ℝ) • (d₀G - radialImagUnit x * d₁G) = radialDerivOp g gHat x := by
    rw [hmul, ← Quaternion.coe_mul_eq_smul]
    ext <;> simp [d₀G, radialDerivOp, radialQuatFunc, radialDerivPair,
      -Quaternion.coe_div, -Quaternion.coe_inv] <;> ring
  have hcr_deriv : (1 / 2 : ℝ) • (d₀G + radialImagUnit x * d₁G) =
      radialCauchyRiemannOp g gHat x := by
    rw [hmul, ← Quaternion.coe_mul_eq_smul]
    ext <;> simp [d₀G, radialCauchyRiemannOp, radialQuatFunc, radialCauchyRiemannPair,
      -Quaternion.coe_div, -Quaternion.coe_inv] <;> ring
  exact ⟨hD0, hD1, hrad_deriv, hcr_deriv⟩

/-- Radially holomorphic reduced-quaternion function on $\Lambda \subset \mathbb{R}^3$:
$\Lambda$ is open, simply connected, avoids the $x_0$-axis ($\rho > 0$ on $\Lambda$),
$(g, \hat{g})$ are $C^1$ on the meridian projection, and
$\overline{\partial}_{\mathrm{rad}}(g + I\hat{g}) = 0$ on $\Lambda$. -/
@[expose] def IsRadiallyHolomorphicOn (g gHat : Vec2 → ℝ) (Λ : Set Vec3) : Prop :=
  IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho x) ∧
    ContDiffOn ℝ 1 g (meridianMap '' Λ) ∧ ContDiffOn ℝ 1 gHat (meridianMap '' Λ) ∧
    ∀ x ∈ Λ, radialCauchyRiemannOp g gHat x = 0

/-- Unfolding lemma for `IsRadiallyHolomorphicOn`. -/
theorem isRadiallyHolomorphicOn_def (g gHat : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyHolomorphicOn g gHat Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho x) ∧
        ContDiffOn ℝ 1 g (meridianMap '' Λ) ∧ ContDiffOn ℝ 1 gHat (meridianMap '' Λ) ∧
        ∀ x ∈ Λ, radialCauchyRiemannOp g gHat x = 0 := by exact Iff.rfl

/-- Radially anti-holomorphic reduced-quaternion function $\overline{G}(x) = g - I \hat{g}$
when $G = g + I \hat{g}$ is radially holomorphic on $\Lambda$. -/
@[expose] def IsRadiallyAntiHolomorphicOn (g gHat : Vec2 → ℝ) (Λ : Set Vec3) : Prop :=
  IsRadiallyHolomorphicOn g (fun p ↦ -gHat p) Λ

/-- `g - I gHat` is radially anti-holomorphic iff `g + I gHat` is radially holomorphic. -/
theorem isRadiallyAntiHolomorphicOn_neg_iff (g gHat : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyAntiHolomorphicOn g (fun p ↦ -gHat p) Λ ↔ IsRadiallyHolomorphicOn g gHat Λ := by
  simp only [IsRadiallyAntiHolomorphicOn, neg_neg]

/-- Pointwise equivalence: off the $x_0$-axis, $\overline{\partial}_{\mathrm{rad}} G(x) = 0$ iff
the meridian Cauchy–Riemann equations hold at $(x_0, \rho)$. -/
theorem radialCauchyRiemannOp_eq_zero_iff {g gHat : Vec2 → ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    radialCauchyRiemannOp g gHat x = 0 ↔
      partialDeriv 0 g (vec2 (x 0) (cylRho x)) - partialDeriv 1 gHat (vec2 (x 0) (cylRho x)) = 0 ∧
      partialDeriv 1 g (vec2 (x 0) (cylRho x)) = -partialDeriv 0 gHat (vec2 (x 0) (cylRho x)) := by
  rw [radialCauchyRiemannOp, radialQuatFunc_eq_zero_iff hx]
  dsimp only [radialCauchyRiemannPair]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Domain equivalence: $G = g + I \hat{g}$ is radially holomorphic on $\Lambda$ iff $\Lambda$ is
open, simply connected with $\rho > 0$, $(g, \hat{g})$ are $C^1$ on `meridianMap '' Λ`, and
$(g, \hat{g})$ satisfy `IsMeridionalCRPairOn g gHat (meridianMap '' Λ)`. -/
theorem isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn (g gHat : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyHolomorphicOn g gHat Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho x) ∧
        ContDiffOn ℝ 1 g (meridianMap '' Λ) ∧ ContDiffOn ℝ 1 gHat (meridianMap '' Λ) ∧
        IsMeridionalCRPairOn g gHat (meridianMap '' Λ) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hρ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hcr p ⟨x, hxΛ, hp⟩
    rw [← hp]
    exact (radialCauchyRiemannOp_eq_zero_iff (hρ x hxΛ)).mp (hcr x hxΛ)
  · intro hpair x hxΛ
    exact (radialCauchyRiemannOp_eq_zero_iff (hρ x hxΛ)).mpr
      (hpair (meridianMap x) ⟨x, hxΛ, rfl⟩)

/-- For $C^2$ solutions $(g, \hat{g})$ of the $\alpha = 1$ meridian Cauchy–Riemann system on an
open set $U \subset \mathbb{R}^2$, both $g$ and $\hat{g}$ are 2D harmonic:
$\partial_{x_0}^2 g + \partial_\rho^2 g = 0$ and
$\partial_{x_0}^2 \hat{g} + \partial_\rho^2 \hat{g} = 0$. -/
theorem harmonic_of_isMeridionalCRPairOn {g gHat : Vec2 → ℝ} {U : Set Vec2}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hgHat : ContDiffOn ℝ 2 gHat U)
    (hCR : IsMeridionalCRPairOn g gHat U) :
    ∀ p ∈ U,
      partialDeriv 0 (partialDeriv 0 g) p + partialDeriv 1 (partialDeriv 1 g) p = 0 ∧
        partialDeriv 0 (partialDeriv 0 gHat) p + partialDeriv 1 (partialDeriv 1 gHat) p = 0 := by
  intro p hp
  have hU_nhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hg2 : ContDiffAt ℝ 2 g p := hg.contDiffAt hU_nhds
  have hgHat2 : ContDiffAt ℝ 2 gHat p := hgHat.contDiffAt hU_nhds
  have hev1 : (fun q ↦ partialDeriv 0 g q - partialDeriv 1 gHat q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_nhds] with q hq using (hCR q hq).1
  have hev2 : (fun q ↦ partialDeriv 1 g q) =ᶠ[𝓝 p] (fun q ↦ -partialDeriv 0 gHat q) := by
    filter_upwards [hU_nhds] with q hq using (hCR q hq).2
  have hd0g : DifferentiableAt ℝ (partialDeriv 0 g) p :=
    partialDeriv_component_differentiableAt2 hg2 0
  have hd1g : DifferentiableAt ℝ (partialDeriv 1 g) p :=
    partialDeriv_component_differentiableAt2 hg2 1
  have hd0gHat : DifferentiableAt ℝ (partialDeriv 0 gHat) p :=
    partialDeriv_component_differentiableAt2 hgHat2 0
  have hd1gHat : DifferentiableAt ℝ (partialDeriv 1 gHat) p :=
    partialDeriv_component_differentiableAt2 hgHat2 1
  have h10 : partialDeriv 0 (partialDeriv 0 g) p - partialDeriv 0 (partialDeriv 1 gHat) p = 0 := by
    have hcon := partialDeriv_congr_nhds 0 hev1
    rw [partialDeriv_sub 0 hd0g hd1gHat, partialDeriv_const] at hcon
    exact hcon
  have h11 : partialDeriv 1 (partialDeriv 0 g) p - partialDeriv 1 (partialDeriv 1 gHat) p = 0 := by
    have hcon := partialDeriv_congr_nhds 1 hev1
    rw [partialDeriv_sub 1 hd0g hd1gHat, partialDeriv_const] at hcon
    exact hcon
  have h20 : partialDeriv 0 (partialDeriv 1 g) p = -partialDeriv 0 (partialDeriv 0 gHat) p := by
    have hcon := partialDeriv_congr_nhds 0 hev2
    rwa [partialDeriv_neg] at hcon
  have h21 : partialDeriv 1 (partialDeriv 1 g) p = -partialDeriv 1 (partialDeriv 0 gHat) p := by
    have hcon := partialDeriv_congr_nhds 1 hev2
    rwa [partialDeriv_neg] at hcon
  have hcomm_g := partialDeriv_comm hg2 0 1
  have hcomm_gHat := partialDeriv_comm hgHat2 0 1
  exact ⟨by linarith, by linarith⟩

/-- Every radially holomorphic function $G = g + I \hat{g}$ on $\Lambda$ has $C^\infty$
(in particular $C^2$) meridian components on the open projection $\mathrm{meridianMap}'' \Lambda$
via complex analyticity of $(x_0, \rho) \mapsto g(x_0, \rho) + i \hat{g}(x_0, \rho)$. -/
theorem isRadiallyHolomorphicOn_contDiffOn {g gHat : Vec2 → ℝ} {Λ : Set Vec3}
    (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    ContDiffOn ℝ ⊤ g (meridianMap '' Λ) ∧ ContDiffOn ℝ ⊤ gHat (meridianMap '' Λ) := by
  obtain ⟨hΛ_open, _, hΛ_pos, hg_c1, hgHat_c1, hCR⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hG
  have hU_open : IsOpen (meridianMap '' Λ) := isOpen_image_vec2_cylRho hΛ_open hΛ_pos
  let extract : ℂ →L[ℝ] Vec2 := vec2PairCLM.comp (Complex.reCLM.prod Complex.imCLM)
  let embed : Vec2 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (coordCLM2 0) + Complex.I • Complex.ofRealCLM.comp (coordCLM2 1)
  have hextract_embed : ∀ q : Vec2, extract (embed q) = q := fun q ↦ by
    apply ext_vec2 <;> simp [extract, embed, coordCLM2, EuclideanSpace.proj, vec2PairCLM]
  let V : Set ℂ := extract ⁻¹' (meridianMap '' Λ)
  have hV_open : IsOpen V := hU_open.preimage extract.continuous
  let F : ℂ → ℂ := fun z ↦ (g (extract z) : ℂ) + Complex.I * (gHat (extract z) : ℂ)
  have hF_diff : DifferentiableOn ℂ F V := fun z hz ↦ by
    have hp : extract z ∈ meridianMap '' Λ := hz
    have hg_fd := (hg_c1.contDiffAt (hU_open.mem_nhds hp)).differentiableAt one_ne_zero
    have hgh_fd := (hgHat_c1.contDiffAt (hU_open.mem_nhds hp)).differentiableAt one_ne_zero
    have hF_fd : HasFDerivAt F
        (Complex.ofRealCLM.comp ((fderiv ℝ g (extract z)).comp extract) +
          (Complex.I • Complex.ofRealCLM).comp
            ((fderiv ℝ gHat (extract z)).comp extract)) z :=
      ((Complex.ofRealCLM.hasFDerivAt.comp z (hg_fd.hasFDerivAt.comp z extract.hasFDerivAt)).add
        ((Complex.I • Complex.ofRealCLM).hasFDerivAt.comp z
          (hgh_fd.hasFDerivAt.comp z extract.hasFDerivAt))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [F])
    let c : ℂ := (partialDeriv 0 g (extract z) : ℂ) +
      Complex.I * (partialDeriv 0 gHat (extract z) : ℂ)
    have heqL : (Complex.ofRealCLM.comp ((fderiv ℝ g (extract z)).comp extract) +
        (Complex.I • Complex.ofRealCLM).comp ((fderiv ℝ gHat (extract z)).comp extract)) =
        (ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ := by
      ext1 w
      obtain ⟨hcr1, hcr2⟩ := hCR (extract z) hp
      have hex_w : extract w = w.re • EuclideanSpace.single (0 : Fin 2) 1 +
          w.im • EuclideanSpace.single (1 : Fin 2) 1 := by
        apply ext_vec2 <;> simp [extract, vec2PairCLM]
      have fd_ex : ∀ f : Vec2 → ℝ, fderiv ℝ f (extract z) (extract w) =
          w.re * partialDeriv 0 f (extract z) + w.im * partialDeriv 1 f (extract z) := fun f ↦ by
        rw [hex_w, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          partialDeriv_def, partialDeriv_def]
      apply Complex.ext
      · simp [fd_ex, c, sub_eq_zero.mp hcr1, hcr2]; ring
      · simp [fd_ex, c, sub_eq_zero.mp hcr1, hcr2]
    rw [heqL] at hF_fd
    have hF_o : (fun h ↦ F (z + h) - F z - ContinuousLinearMap.toSpanSingleton ℂ c h) =o[𝓝 0]
        fun h ↦ h := (hasFDerivAt_iff_isLittleO_nhds_zero (𝕜 := ℝ)).mp hF_fd
    exact (hasDerivAt_iff_hasFDerivAt.mpr
      (hasFDerivAt_iff_isLittleO_nhds_zero.mpr hF_o)).differentiableAt.differentiableWithinAt
  have hF_cd : ContDiffOn ℝ ⊤ F V :=
    (((Complex.analyticOnNhd_iff_differentiableOn hV_open).mpr hF_diff).contDiffOn
      hV_open.uniqueDiffOn).restrict_scalars ℝ
  have hmap : Set.MapsTo embed (meridianMap '' Λ) V := fun q hq ↦ by
    change extract (embed q) ∈ meridianMap '' Λ; rwa [hextract_embed]
  exact ⟨(Complex.reCLM.contDiff.contDiffOn.comp (hF_cd.comp embed.contDiff.contDiffOn hmap)
      (Set.mapsTo_univ _ _)).congr fun q _ ↦ by simp [F, hextract_embed],
    (Complex.imCLM.contDiff.contDiffOn.comp (hF_cd.comp embed.contDiff.contDiffOn hmap)
      (Set.mapsTo_univ _ _)).congr fun q _ ↦ by simp [F, hextract_embed]⟩

/-- When $G = g + I \hat{g}$ is radially holomorphic on `Λ`, its derivative $\partial_{\mathrm{rad}}
G$ coincides with $(\partial_{x_0} g, \partial_{x_0} \hat{g})$ and is itself radially holomorphic
on `Λ`. -/
theorem radialDerivOp_eq_partialDeriv0_and_isRadiallyHolomorphicOn
    {g gHat : Vec2 → ℝ} {Λ : Set Vec3} (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    (∀ x ∈ Λ, radialDerivOp g gHat x =
      radialQuatFunc (partialDeriv 0 g) (partialDeriv 0 gHat) x) ∧
      IsRadiallyHolomorphicOn (partialDeriv 0 g) (partialDeriv 0 gHat) Λ := by
  obtain ⟨hΛ_open, hΛ_sc, hΛ_pos, _, _, hCR⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hG
  have hU : IsOpen (meridianMap '' Λ) := isOpen_image_vec2_cylRho hΛ_open hΛ_pos
  obtain ⟨hg_top, hgHat_top⟩ := isRadiallyHolomorphicOn_contDiffOn hG
  have hg2 : ContDiffOn ℝ 2 g (meridianMap '' Λ) := hg_top.of_le le_top
  have hgHat2 : ContDiffOn ℝ 2 gHat (meridianMap '' Λ) := hgHat_top.of_le le_top
  have cd_pd0 : ∀ f : Vec2 → ℝ, ContDiffOn ℝ 2 f (meridianMap '' Λ) →
      ContDiffOn ℝ 1 (partialDeriv 0 f) (meridianMap '' Λ) := fun f hf p hp ↦ by
    have hfd := (hf.contDiffAt (hU.mem_nhds hp)).fderiv_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have happ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).contDiff (n := 1)
    exact (happ.contDiffAt.comp p hfd).contDiffWithinAt
  refine ⟨fun x hx ↦ ?_, hΛ_open, hΛ_sc, hΛ_pos, cd_pd0 g hg2, cd_pd0 gHat hgHat2, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hCR (meridianMap x) ⟨x, hx, rfl⟩
    dsimp [meridianMap] at h1 h2
    simp only [radialDerivOp, radialQuatFunc, radialDerivPair]
    congr 1; · congr 1; linarith
    · congr 2; linarith
  · have hU_nhds := hU.mem_nhds ⟨x, hx, rfl⟩
    have hcomm_g := partialDeriv_comm (hg2.contDiffAt hU_nhds) 0 1
    have hcomm_gHat := partialDeriv_comm (hgHat2.contDiffAt hU_nhds) 0 1
    have hc1 : partialDeriv 0 (partialDeriv 0 g) (meridianMap x) -
        partialDeriv 0 (partialDeriv 1 gHat) (meridianMap x) = 0 := by
      have hev1 : (fun q ↦ partialDeriv 0 g q - partialDeriv 1 gHat q) =ᶠ[𝓝 (meridianMap x)]
          fun _ ↦ (0 : ℝ) := by filter_upwards [hU_nhds] with q hq using (hCR q hq).1
      have hcon := partialDeriv_congr_nhds 0 hev1
      rwa [partialDeriv_sub 0 (partialDeriv_component_differentiableAt2 (hg2.contDiffAt hU_nhds) 0)
        (partialDeriv_component_differentiableAt2 (hgHat2.contDiffAt hU_nhds) 1),
        partialDeriv_const] at hcon
    have hc3 : partialDeriv 0 (partialDeriv 1 g) (meridianMap x) =
        -partialDeriv 0 (partialDeriv 0 gHat) (meridianMap x) := by
      have hev2 : (fun q ↦ partialDeriv 1 g q) =ᶠ[𝓝 (meridianMap x)]
          (fun q ↦ -partialDeriv 0 gHat q) := by
        filter_upwards [hU_nhds] with q hq using (hCR q hq).2
      have hcon := partialDeriv_congr_nhds 0 hev2
      rwa [partialDeriv_neg] at hcon
    rw [radialCauchyRiemannOp_eq_zero_iff (hΛ_pos x hx)]
    dsimp [meridianMap] at hc1 hc3 hcomm_g hcomm_gHat ⊢
    exact ⟨by linarith [hc1, hcomm_gHat], by linarith [hc3, hcomm_g]⟩

end Papers.arxiv_2412_19536
