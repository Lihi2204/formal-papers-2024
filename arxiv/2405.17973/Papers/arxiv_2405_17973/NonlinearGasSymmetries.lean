module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kaptsov, "Symmetries of linear and
   nonlinear partial differential equations", arXiv:2405.17973 (v1),
   https://arxiv.org/abs/2405.17973v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_17973/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2405_17973.PhysicalSymmetries

/-!
# Point and Canonical Symmetries of the Nonlinear Gas Dynamics System

This module formalizes the statement in Section 3 (line 188) of Oleg Kaptsov, *Symmetries of
linear and nonlinear partial differential equations* (`arXiv:2405.17973v1`), that the **nonlinear**
stationary gas dynamics system (Equation (8)) admits the rotation, scaling, and
translation operators:
$$-v\frac{\partial}{\partial u} + u\frac{\partial}{\partial v}
  - y\frac{\partial}{\partial x} + x\frac{\partial}{\partial y}, \quad
  x\frac{\partial}{\partial x} + y\frac{\partial}{\partial y}, \quad
  \frac{\partial}{\partial x}, \quad \frac{\partial}{\partial y}.$$

## Main declarations

* `Papers.arxiv_2405_17973.jetOrder0`, `Papers.arxiv_2405_17973.jetDx`,
  `Papers.arxiv_2405_17973.jetDy`: first-order 2D jet indices.
* `Papers.arxiv_2405_17973.gasDynamicsJetOp`,
  `Papers.arxiv_2405_17973.isGasDynamicsSolution_iff_gasDynamicsJetOp`: jet-space
  representation of the nonlinear stationary gas dynamics system (8).
* `Papers.arxiv_2405_17973.gasDynamicsTransXChar`,
  `Papers.arxiv_2405_17973.gasDynamicsTransYChar`,
  `Papers.arxiv_2405_17973.gasDynamicsScalingChar`,
  `Papers.arxiv_2405_17973.gasDynamicsRotationChar`: canonical evolutionary characteristics
  for the four point operators on line 188.
* `Papers.arxiv_2405_17973.admitsNonlinearCanonicalOperator_gasDynamicsTransX`,
  `Papers.arxiv_2405_17973.admitsNonlinearCanonicalOperator_gasDynamicsTransY`,
  `Papers.arxiv_2405_17973.admitsNonlinearCanonicalOperator_gasDynamicsScaling`,
  `Papers.arxiv_2405_17973.admitsNonlinearCanonicalOperator_gasDynamicsRotation`: proofs that
  all four characteristics satisfy `AdmitsNonlinearCanonicalOperator 1 (gasDynamicsJetOp bs Ω)`.
* `Papers.arxiv_2405_17973.translateVelocityField`,
  `Papers.arxiv_2405_17973.scaleVelocityField`,
  `Papers.arxiv_2405_17973.rotateVelocityField` and
  `Papers.arxiv_2405_17973.isGasDynamicsSolution_translate`,
  `Papers.arxiv_2405_17973.isGasDynamicsSolution_scale`,
  `Papers.arxiv_2405_17973.isGasDynamicsSolution_rotate`: finite point-group symmetries
  preserving solutions of the nonlinear system (8).

## Source correspondence

* `main.tex` (`arXiv:2405.17973v1`), Section 2 (Remark, lines 90–93)
  and Section 3 (lines 175–190): nonlinear defining equation `X L(u) = M L(u)` and the four
  point symmetries admitted by system (8).

## Formalization notes

* None.
-/

public noncomputable section

open Finset TopologicalSpace
open scoped ContDiff

namespace Papers.arxiv_2405_17973

section JetOperatorAndCanonicalSymmetries

/-- Order-0 multi-index `(0, 0)` in `JetIndex 2 1`. -/
def jetOrder0 : JetIndex 2 1 :=
  ⟨0, by simp⟩

/-- First-order `x`-derivative multi-index `(1, 0)` in `JetIndex 2 1`. -/
def jetDx : JetIndex 2 1 :=
  ⟨Pi.single idx0 1, by simp [idx0_def]⟩

/-- First-order `y`-derivative multi-index `(0, 1)` in `JetIndex 2 1`. -/
def jetDy : JetIndex 2 1 :=
  ⟨Pi.single idx1 1, by simp [idx1_def]⟩

theorem jetExtension_order0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    jetExtension 1 uv p j jetOrder0 = uv j p := by
  rw [jetExtension_apply, jetOrder0, multiIndexPartialDeriv_zero]
  rfl

theorem jetExtension_dx {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    jetExtension 1 uv p j jetDx = partialDeriv Ω idx0 (uv j) p := by
  rw [jetExtension_apply, jetDx, multiIndexPartialDeriv_single, pow_one]
  rfl

theorem jetExtension_dy {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    jetExtension 1 uv p j jetDy = partialDeriv Ω idx1 (uv j) p := by
  rw [jetExtension_apply, jetDy, multiIndexPartialDeriv_single, pow_one]
  rfl

theorem totalDerivJet_order0 {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (η : (Fin 2 → SmoothMap Ω ℝ) → (Fin 2 → SmoothMap Ω ℝ))
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    totalDerivJet 1 η uv p j jetOrder0 = η uv j p := by
  rw [totalDerivJet_apply, jetOrder0, multiIndexPartialDeriv_zero]
  rfl

theorem totalDerivJet_dx {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (η : (Fin 2 → SmoothMap Ω ℝ) → (Fin 2 → SmoothMap Ω ℝ))
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    totalDerivJet 1 η uv p j jetDx = partialDeriv Ω idx0 (η uv j) p := by
  rw [totalDerivJet_apply, jetDx, multiIndexPartialDeriv_single, pow_one]
  rfl

theorem totalDerivJet_dy {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (η : (Fin 2 → SmoothMap Ω ℝ) → (Fin 2 → SmoothMap Ω ℝ))
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) (j : Fin 2) :
    totalDerivJet 1 η uv p j jetDy = partialDeriv Ω idx1 (η uv j) p := by
  rw [totalDerivJet_apply, jetDy, multiIndexPartialDeriv_single, pow_one]
  rfl

/-- Jet-space representation of the nonlinear stationary gas dynamics system (Equation (8)):
`F₀(z) = u_y - v_x`, `F₁(z) = (u² - c²(u² + v²)) u_x + 2 u v u_y + (v² - c²(u² + v²)) v_y`. -/
def gasDynamicsJetOp (bs : BernoulliSoundSpeed) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (_p : Ω) (z : JetFiber 2 2 1) : Fin 2 → ℝ :=
  let u := z idx0 jetOrder0
  let v := z idx1 jetOrder0
  let ux := z idx0 jetDx
  let uy := z idx0 jetDy
  let vx := z idx1 jetDx
  let vy := z idx1 jetDy
  let cSq := bs.cSqOfSpeedSq (u ^ 2 + v ^ 2)
  pair2 (uy - vx) ((u ^ 2 - cSq) * ux + 2 * u * v * uy + (v ^ 2 - cSq) * vy)

@[simp]
theorem gasDynamicsJetOp_apply_zero (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (p : Ω) (z : JetFiber 2 2 1) :
    gasDynamicsJetOp bs Ω p z idx0 = z idx0 jetDy - z idx1 jetDx := by
  rw [gasDynamicsJetOp, pair2_zero]

@[simp]
theorem gasDynamicsJetOp_apply_one (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (p : Ω) (z : JetFiber 2 2 1) :
    gasDynamicsJetOp bs Ω p z idx1 =
      (z idx0 jetOrder0 ^ 2 - bs.cSqOfSpeedSq (z idx0 jetOrder0 ^ 2 + z idx1 jetOrder0 ^ 2)) *
          z idx0 jetDx +
        2 * z idx0 jetOrder0 * z idx1 jetOrder0 * z idx0 jetDy +
        (z idx1 jetOrder0 ^ 2 - bs.cSqOfSpeedSq (z idx0 jetOrder0 ^ 2 + z idx1 jetOrder0 ^ 2)) *
          z idx1 jetDy := by
  rw [gasDynamicsJetOp, pair2_one]

/-- A smooth velocity field `uv` satisfies `IsGasDynamicsSolution bs uv` if and only if
`gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) = 0` everywhere on `Ω`. -/
theorem isGasDynamicsSolution_iff_gasDynamicsJetOp (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω ℝ) :
    IsGasDynamicsSolution bs uv ↔
      ∀ p : Ω, gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) = 0 := by
  rw [isGasDynamicsSolution_iff]
  constructor
  · intro h p
    obtain ⟨h0, h1⟩ := h p
    ext i
    fin_cases i
    · change gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx0 = 0
      rw [gasDynamicsJetOp_apply_zero, jetExtension_dy, jetExtension_dx]
      exact h0
    · change gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx1 = 0
      rw [gasDynamicsJetOp_apply_one]
      simp only [jetExtension_order0, jetExtension_dx, jetExtension_dy]
      exact h1
  · intro h p
    have h0 : gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx0 = 0 := congrFun (h p) idx0
    have h1 : gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx1 = 0 := congrFun (h p) idx1
    rw [gasDynamicsJetOp_apply_zero, jetExtension_dy, jetExtension_dx] at h0
    rw [gasDynamicsJetOp_apply_one] at h1
    simp only [jetExtension_order0, jetExtension_dx, jetExtension_dy] at h1
    exact ⟨h0, h1⟩

/-- Smooth composition `p ↦ bs.cSqOfSpeedSq (u(p)² + v(p)²)` on `Ω`. -/
def cSqAlong (bs : BernoulliSoundSpeed) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (uv : Fin 2 → SmoothMap Ω ℝ) : SmoothMap Ω ℝ :=
  let speedSq : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ((uv idx0).extend x) ^ 2 + ((uv idx1).extend x) ^ 2
  have hSpeed : ContDiffOn ℝ ∞ speedSq Ω :=
    ((uv idx0).contDiffOn_extend.pow 2).add ((uv idx1).contDiffOn_extend.pow 2)
  SmoothMap.ofContDiffOn (bs.cSqOfSpeedSq ∘ speedSq) (bs.smooth_cSq.comp_contDiffOn hSpeed)

@[simp]
theorem cSqAlong_apply (bs : BernoulliSoundSpeed) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) :
    cSqAlong bs Ω uv p = bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2) := by
  simp [cSqAlong]

private theorem partialDeriv_cSqAlong (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω ℝ)
    (k : Fin 2) (p : Ω) :
    partialDeriv Ω k (cSqAlong bs Ω uv) p =
      deriv bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2) *
        (2 * uv idx0 p * partialDeriv Ω k (uv idx0) p +
          2 * uv idx1 p * partialDeriv Ω k (uv idx1) p) := by
  let u0 := (uv idx0).extend
  let u1 := (uv idx1).extend
  let speedSq : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ u0 x ^ 2 + u1 x ^ 2
  have hSpeed : ContDiffOn ℝ ∞ speedSq Ω :=
    ((uv idx0).contDiffOn_extend.pow 2).add ((uv idx1).contDiffOn_extend.pow 2)
  have hu0At : HasFDerivAt u0 (fderiv ℝ u0 p.1) p.1 :=
    (((uv idx0).contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hu1At : HasFDerivAt u1 (fderiv ℝ u1 p.1) p.1 :=
    (((uv idx1).contDiffAt_extend p.2).differentiableAt (by simp)).hasFDerivAt
  have hSpeedAt : HasFDerivAt speedSq
      ((2 * u0 p.1) • fderiv ℝ u0 p.1 + (2 * u1 p.1) • fderiv ℝ u1 p.1) p.1 := by
    have h0 : HasFDerivAt (fun x ↦ u0 x * u0 x) ((2 * u0 p.1) • fderiv ℝ u0 p.1) p.1 := by
      have hm : (fun x ↦ u0 x * u0 x) = (u0 * u0) := rfl
      rw [hm]
      simpa [two_mul, add_smul] using hu0At.mul hu0At
    have h1 : HasFDerivAt (fun x ↦ u1 x * u1 x) ((2 * u1 p.1) • fderiv ℝ u1 p.1) p.1 := by
      have hm : (fun x ↦ u1 x * u1 x) = (u1 * u1) := rfl
      rw [hm]
      simpa [two_mul, add_smul] using hu1At.mul hu1At
    have heq : speedSq = fun x ↦ u0 x * u0 x + u1 x * u1 x := by
      ext x; simp [speedSq, sq]
    rw [heq]
    exact h0.add h1
  have hcAt : HasDerivAt bs.cSqOfSpeedSq (deriv bs.cSqOfSpeedSq (speedSq p.1)) (speedSq p.1) :=
    (bs.smooth_cSq.differentiable (by simp) (speedSq p.1)).hasDerivAt
  have hComp : HasFDerivAt (bs.cSqOfSpeedSq ∘ speedSq)
      (deriv bs.cSqOfSpeedSq (speedSq p.1) •
        ((2 * u0 p.1) • fderiv ℝ u0 p.1 + (2 * u1 p.1) • fderiv ℝ u1 p.1)) p.1 :=
    hcAt.comp_hasFDerivAt p.1 hSpeedAt
  rw [partialDeriv_def, SmoothMap.partialDerivCLM_def]
  change SmoothMap.lineDerivCLM ℝ (EuclideanSpace.single k 1)
    (SmoothMap.ofContDiffOn (bs.cSqOfSpeedSq ∘ speedSq)
      (bs.smooth_cSq.comp_contDiffOn hSpeed)) p = _
  rw [SmoothMap.lineDerivCLM_ofContDiffOn_eq_fderiv, hComp.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have hdu0 : fderiv ℝ u0 p.1 (EuclideanSpace.single k 1) = partialDeriv Ω k (uv idx0) p :=
    (partialDeriv_apply_eq_fderiv k (uv idx0) p).symm
  have hdu1 : fderiv ℝ u1 p.1 (EuclideanSpace.single k 1) = partialDeriv Ω k (uv idx1) p :=
    (partialDeriv_apply_eq_fderiv k (uv idx1) p).symm
  have hu0_val : u0 p.1 = uv idx0 p := (uv idx0).extend_coe p
  have hu1_val : u1 p.1 = uv idx1 p := (uv idx1).extend_coe p
  rw [hdu0, hdu1, hu0_val, hu1_val]
  have hs_val : speedSq p.1 = uv idx0 p ^ 2 + uv idx1 p ^ 2 := by
    simp [speedSq, u0, u1]
  rw [hs_val]

/-- Smooth residual tuple `F(u, v) : Fin 2 → SmoothMap Ω ℝ` of the nonlinear stationary gas
dynamics system (8). -/
def gasDynamicsResidual (bs : BernoulliSoundSpeed) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (uv : Fin 2 → SmoothMap Ω ℝ) : Fin 2 → SmoothMap Ω ℝ :=
  pair2
    (partialDeriv Ω idx1 (uv idx0) - partialDeriv Ω idx0 (uv idx1))
    ((uv idx0 ^ 2 - cSqAlong bs Ω uv) * partialDeriv Ω idx0 (uv idx0) +
      2 * uv idx0 * uv idx1 * partialDeriv Ω idx1 (uv idx0) +
      (uv idx1 ^ 2 - cSqAlong bs Ω uv) * partialDeriv Ω idx1 (uv idx1))

@[simp]
theorem gasDynamicsResidual_apply_zero (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (uv : Fin 2 → SmoothMap Ω ℝ) :
    gasDynamicsResidual bs Ω uv idx0 =
      partialDeriv Ω idx1 (uv idx0) - partialDeriv Ω idx0 (uv idx1) := by
  rw [gasDynamicsResidual, pair2_zero]

@[simp]
theorem gasDynamicsResidual_apply_one (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (uv : Fin 2 → SmoothMap Ω ℝ) :
    gasDynamicsResidual bs Ω uv idx1 =
      (uv idx0 ^ 2 - cSqAlong bs Ω uv) * partialDeriv Ω idx0 (uv idx0) +
        2 * uv idx0 * uv idx1 * partialDeriv Ω idx1 (uv idx0) +
        (uv idx1 ^ 2 - cSqAlong bs Ω uv) * partialDeriv Ω idx1 (uv idx1) := by
  rw [gasDynamicsResidual, pair2_one]

private theorem smoothMap_sq_apply' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (f : SmoothMap Ω ℝ) (p : Ω) : (f ^ 2) p = (f p) ^ 2 := by
  rw [sq, sq]
  simp

private theorem smoothMap_two_apply' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (p : Ω) : (2 : SmoothMap Ω ℝ) p = 2 := by
  have h : (2 : SmoothMap Ω ℝ) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h]
  simp
  norm_num

theorem gasDynamicsResidual_eq_jetOp (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (uv : Fin 2 → SmoothMap Ω ℝ)
    (p : Ω) (i : Fin 2) :
    gasDynamicsResidual bs Ω uv i p = gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) i := by
  fin_cases i
  · change gasDynamicsResidual bs Ω uv idx0 p =
      gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx0
    rw [gasDynamicsResidual_apply_zero, gasDynamicsJetOp_apply_zero, jetExtension_dy,
      jetExtension_dx]
    simp
  · change gasDynamicsResidual bs Ω uv idx1 p =
      gasDynamicsJetOp bs Ω p (jetExtension 1 uv p) idx1
    rw [gasDynamicsResidual_apply_one, gasDynamicsJetOp_apply_one,
      jetExtension_order0, jetExtension_order0, jetExtension_dx, jetExtension_dy,
      jetExtension_dy]
    simp [smoothMap_sq_apply', smoothMap_two_apply']

private theorem hasFDerivAt_jetMul {z₀ : JetFiber 2 2 1} {f g : JetFiber 2 2 1 → ℝ}
    {f' g' : JetFiber 2 2 1 →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' z₀) (hg : HasFDerivAt g g' z₀) :
    HasFDerivAt (fun z ↦ f z * g z) (f z₀ • g' + g z₀ • f') z₀ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx0 1)
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx1 1)
  have hpair : HasFDerivAt (fun z ↦ e0 (f z) + e1 (g z))
      (e0.comp f' + e1.comp g') z₀ :=
    (e0.hasFDerivAt.comp z₀ hf).add (e1.hasFDerivAt.comp z₀ hg)
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p1 y)
      (p0 (e0 (f z₀) + e1 (g z₀)) • p1 + p1 (e0 (f z₀) + e1 (g z₀)) • p0)
      (e0 (f z₀) + e1 (g z₀)) :=
    p0.hasFDerivAt.mul p1.hasFDerivAt
  have hcomp := hmul.comp z₀ hpair
  have hfun : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ p0 y * p1 y) ∘
      fun z ↦ e0 (f z) + e1 (g z)) = fun z ↦ f z * g z := by
    ext z
    simp [p0, p1, e0, e1, idx0_def, idx1_def]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp [p0, p1, e0, e1, idx0_def, idx1_def]
  ring

private theorem prolongedAction_gasDynamicsJetOp (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (η : (Fin 2 → SmoothMap Ω ℝ) → (Fin 2 → SmoothMap Ω ℝ))
    (uv : Fin 2 → SmoothMap Ω ℝ) (p : Ω) :
    let u := uv idx0 p
    let v := uv idx1 p
    let ux := partialDeriv Ω idx0 (uv idx0) p
    let uy := partialDeriv Ω idx1 (uv idx0) p
    let vy := partialDeriv Ω idx1 (uv idx1) p
    let cSq := bs.cSqOfSpeedSq (u ^ 2 + v ^ 2)
    let cSq' := deriv bs.cSqOfSpeedSq (u ^ 2 + v ^ 2)
    let hu := η uv idx0 p
    let hv := η uv idx1 p
    let hux := partialDeriv Ω idx0 (η uv idx0) p
    let huy := partialDeriv Ω idx1 (η uv idx0) p
    let hvx := partialDeriv Ω idx0 (η uv idx1) p
    let hvy := partialDeriv Ω idx1 (η uv idx1) p
    DifferentiableAt ℝ (gasDynamicsJetOp bs Ω p) (jetExtension 1 uv p) ∧
      prolongedAction 1 η (gasDynamicsJetOp bs Ω) uv p idx0 = huy - hvx ∧
      prolongedAction 1 η (gasDynamicsJetOp bs Ω) uv p idx1 =
        (u ^ 2 - cSq) * hux + 2 * u * v * huy + (v ^ 2 - cSq) * hvy +
          (2 * u * ux + 2 * v * uy - 2 * u * cSq' * (ux + vy)) * hu +
          (2 * u * uy + 2 * v * vy - 2 * v * cSq' * (ux + vy)) * hv := by
  let projJ (j : Fin 2) (α : JetIndex 2 1) : JetFiber 2 2 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : JetIndex 2 1 ↦ ℝ) α).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ JetIndex 2 1 → ℝ) j)
  let pu := projJ idx0 jetOrder0
  let pv := projJ idx1 jetOrder0
  let pux := projJ idx0 jetDx
  let puy := projJ idx0 jetDy
  let pvx := projJ idx1 jetDx
  let pvy := projJ idx1 jetDy
  let z₀ := jetExtension 1 uv p
  let w := totalDerivJet 1 η uv p
  have hpu : HasFDerivAt pu pu z₀ := pu.hasFDerivAt
  have hpv : HasFDerivAt pv pv z₀ := pv.hasFDerivAt
  have hpux : HasFDerivAt pux pux z₀ := pux.hasFDerivAt
  have hpuy : HasFDerivAt puy puy z₀ := puy.hasFDerivAt
  have hpvx : HasFDerivAt pvx pvx z₀ := pvx.hasFDerivAt
  have hpvy : HasFDerivAt pvy pvy z₀ := pvy.hasFDerivAt
  have hF0 : HasFDerivAt (fun z ↦ gasDynamicsJetOp bs Ω p z idx0) (puy - pvx) z₀ := by
    have heq : (fun z ↦ gasDynamicsJetOp bs Ω p z idx0) = fun z ↦ puy z - pvx z := by
      ext z; rw [gasDynamicsJetOp_apply_zero]; rfl
    rw [heq]
    exact hpuy.sub hpvx
  have hpu2 : HasFDerivAt (fun z ↦ pu z ^ 2) ((2 * pu z₀) • pu) z₀ := by
    have hsq : (fun z ↦ pu z ^ 2) = fun z ↦ pu z * pu z := by ext z; ring
    rw [hsq]
    exact (hasFDerivAt_jetMul hpu hpu).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hpv2 : HasFDerivAt (fun z ↦ pv z ^ 2) ((2 * pv z₀) • pv) z₀ := by
    have hsq : (fun z ↦ pv z ^ 2) = fun z ↦ pv z * pv z := by ext z; ring
    rw [hsq]
    exact (hasFDerivAt_jetMul hpv hpv).congr_fderiv (by
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring)
  have hspeed : HasFDerivAt (fun z ↦ pu z ^ 2 + pv z ^ 2)
      ((2 * pu z₀) • pu + (2 * pv z₀) • pv) z₀ :=
    hpu2.add hpv2
  let cSq' := deriv bs.cSqOfSpeedSq (pu z₀ ^ 2 + pv z₀ ^ 2)
  have hcAt : HasDerivAt bs.cSqOfSpeedSq cSq' (pu z₀ ^ 2 + pv z₀ ^ 2) :=
    (bs.smooth_cSq.differentiable (by simp) _).hasDerivAt
  have hcSq : HasFDerivAt (fun z ↦ bs.cSqOfSpeedSq (pu z ^ 2 + pv z ^ 2))
      (cSq' • ((2 * pu z₀) • pu + (2 * pv z₀) • pv)) z₀ :=
    hcAt.comp_hasFDerivAt z₀ hspeed
  have ht1 := hasFDerivAt_jetMul (hpu2.sub hcSq) hpux
  have ht2 := hasFDerivAt_jetMul (hasFDerivAt_jetMul (hpu.const_mul 2) hpv) hpuy
  have ht3 := hasFDerivAt_jetMul (hpv2.sub hcSq) hpvy
  have hF1 := (ht1.add ht2).add ht3
  have hF1_eq : (fun z ↦ gasDynamicsJetOp bs Ω p z idx1) =
      fun z ↦ (pu z ^ 2 - bs.cSqOfSpeedSq (pu z ^ 2 + pv z ^ 2)) * pux z +
        (2 * pu z) * pv z * puy z +
        (pv z ^ 2 - bs.cSqOfSpeedSq (pu z ^ 2 + pv z ^ 2)) * pvy z := by
    ext z
    rw [gasDynamicsJetOp_apply_one]
    simp only [pu, pv, pux, puy, pvy, projJ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  let df1 : JetFiber 2 2 1 →L[ℝ] ℝ :=
    ((pu z₀ ^ 2 - bs.cSqOfSpeedSq (pu z₀ ^ 2 + pv z₀ ^ 2)) • pux +
      pux z₀ • ((2 * pu z₀) • pu - cSq' • ((2 * pu z₀) • pu + (2 * pv z₀) • pv))) +
    (((2 * pu z₀) * pv z₀) • puy +
      puy z₀ • ((2 * pu z₀) • pv + pv z₀ • ((2 : ℝ) • pu))) +
    ((pv z₀ ^ 2 - bs.cSqOfSpeedSq (pu z₀ ^ 2 + pv z₀ ^ 2)) • pvy +
      pvy z₀ • ((2 * pv z₀) • pv - cSq' • ((2 * pu z₀) • pu + (2 * pv z₀) • pv)))
  have hF : HasFDerivAt (gasDynamicsJetOp bs Ω p)
      (ContinuousLinearMap.pi (pair2 (puy - pvx) df1)) z₀ := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> dsimp only
    · simpa [pair2_zero] using hF0
    · change HasFDerivAt (fun z ↦ gasDynamicsJetOp bs Ω p z idx1)
        (pair2 (puy - pvx) df1 idx1) z₀
      rw [hF1_eq, pair2_one]
      exact hF1
  have hfd_eq := hF.fderiv
  have hcomp0 : prolongedAction 1 η (gasDynamicsJetOp bs Ω) uv p idx0 =
      (puy - pvx) w := by
    rw [prolongedAction_def, hfd_eq]
    simp [pair2_zero, w]
  have hcomp1 : prolongedAction 1 η (gasDynamicsJetOp bs Ω) uv p idx1 = df1 w := by
    rw [prolongedAction_def, hfd_eq]
    simp [pair2_one, w]
  refine ⟨hF.differentiableAt, ?_, ?_⟩
  · rw [hcomp0]
    simp only [sub_apply, puy, pvx, projJ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, w, totalDerivJet_dx, totalDerivJet_dy]
  · rw [hcomp1]
    simp only [df1, cSq', add_apply, sub_apply, smul_apply, smul_eq_mul, pu, pv, pux, puy, pvy,
      projJ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, z₀, w,
      jetExtension_order0, jetExtension_dx, jetExtension_dy,
      totalDerivJet_order0, totalDerivJet_dx, totalDerivJet_dy]
    ring

/-- Canonical evolutionary characteristic for `x`-translation `∂_x` (line 190):
`η(u, v) = (-u_x, -v_x)`. -/
def gasDynamicsTransXChar {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) : Fin 2 → SmoothMap Ω ℝ :=
  pair2 (-partialDeriv Ω idx0 (uv idx0)) (-partialDeriv Ω idx0 (uv idx1))

/-- Canonical evolutionary characteristic for `y`-translation `∂_y` (line 190):
`η(u, v) = (-u_y, -v_y)`. -/
def gasDynamicsTransYChar {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) : Fin 2 → SmoothMap Ω ℝ :=
  pair2 (-partialDeriv Ω idx1 (uv idx0)) (-partialDeriv Ω idx1 (uv idx1))

/-- Canonical evolutionary characteristic for scaling `x ∂_x + y ∂_y` (line 190):
`η(u, v) = (-x u_x - y u_y, -x v_x - y v_y)`. -/
def gasDynamicsScalingChar {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) : Fin 2 → SmoothMap Ω ℝ :=
  pair2
    (-coordSmoothMap Ω idx0 * partialDeriv Ω idx0 (uv idx0) -
      coordSmoothMap Ω idx1 * partialDeriv Ω idx1 (uv idx0))
    (-coordSmoothMap Ω idx0 * partialDeriv Ω idx0 (uv idx1) -
      coordSmoothMap Ω idx1 * partialDeriv Ω idx1 (uv idx1))

/-- Canonical evolutionary characteristic for the rotation operator
`-v ∂_u + u ∂_v - y ∂_x + x ∂_y` (line 189) acting on velocity fields `(u(x, y), v(x, y))`:
`η(u, v) = (-v + y u_x - x u_y, u + y v_x - x v_y)`. -/
def gasDynamicsRotationChar {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (uv : Fin 2 → SmoothMap Ω ℝ) : Fin 2 → SmoothMap Ω ℝ :=
  pair2
    (-uv idx1 + coordSmoothMap Ω idx1 * partialDeriv Ω idx0 (uv idx0) -
      coordSmoothMap Ω idx0 * partialDeriv Ω idx1 (uv idx0))
    (uv idx0 + coordSmoothMap Ω idx1 * partialDeriv Ω idx0 (uv idx1) -
      coordSmoothMap Ω idx0 * partialDeriv Ω idx1 (uv idx1))

private theorem partialDeriv_coord00 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx0 (coordSmoothMap Ω idx0) = 1 := by
  simp

private theorem partialDeriv_coord01 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx0 (coordSmoothMap Ω idx1) = 0 := by
  simp [idx0_def, idx1_def]

private theorem partialDeriv_coord10 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx1 (coordSmoothMap Ω idx0) = 0 := by
  simp [idx0_def, idx1_def]

private theorem partialDeriv_coord11 (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    partialDeriv Ω idx1 (coordSmoothMap Ω idx1) = 1 := by
  simp

private theorem partialDeriv_two_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2) :
    partialDeriv Ω i 2 = 0 := by
  have h1 : (1 : SmoothMap Ω ℝ) = SmoothMap.const 1 := by ext p; simp
  have h2 : (2 : SmoothMap Ω ℝ) = 1 + 1 := (one_add_one_eq_two).symm
  rw [h2, map_add, h1, partialDeriv_const, add_zero]

private theorem partialDeriv_comm_apply' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (i j : Fin 2) (f : SmoothMap Ω ℝ) :
    partialDeriv Ω i (partialDeriv Ω j f) = partialDeriv Ω j (partialDeriv Ω i f) :=
  LinearMap.congr_fun (partialDeriv_comm (Ω := Ω) i j) f

private theorem partialDeriv_gasDynamicsResidual_zero (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω ℝ) (k : Fin 2) (p : Ω) :
    partialDeriv Ω k (gasDynamicsResidual bs Ω uv idx0) p =
      partialDeriv Ω k (partialDeriv Ω idx1 (uv idx0)) p -
        partialDeriv Ω k (partialDeriv Ω idx0 (uv idx1)) p := by
  rw [gasDynamicsResidual_apply_zero, map_sub]
  rfl

private theorem partialDeriv_gasDynamicsResidual_one (bs : BernoulliSoundSpeed)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (uv : Fin 2 → SmoothMap Ω ℝ) (k : Fin 2) (p : Ω) :
    partialDeriv Ω k (gasDynamicsResidual bs Ω uv idx1) p =
      (uv idx0 p ^ 2 - bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2)) *
          partialDeriv Ω k (partialDeriv Ω idx0 (uv idx0)) p +
        2 * uv idx0 p * uv idx1 p * partialDeriv Ω k (partialDeriv Ω idx1 (uv idx0)) p +
        (uv idx1 p ^ 2 - bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2)) *
          partialDeriv Ω k (partialDeriv Ω idx1 (uv idx1)) p +
        (2 * uv idx0 p * partialDeriv Ω idx0 (uv idx0) p +
          2 * uv idx1 p * partialDeriv Ω idx1 (uv idx0) p -
          2 * uv idx0 p * deriv bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2) *
            (partialDeriv Ω idx0 (uv idx0) p + partialDeriv Ω idx1 (uv idx1) p)) *
          partialDeriv Ω k (uv idx0) p +
        (2 * uv idx0 p * partialDeriv Ω idx1 (uv idx0) p +
          2 * uv idx1 p * partialDeriv Ω idx1 (uv idx1) p -
          2 * uv idx1 p * deriv bs.cSqOfSpeedSq (uv idx0 p ^ 2 + uv idx1 p ^ 2) *
            (partialDeriv Ω idx0 (uv idx0) p + partialDeriv Ω idx1 (uv idx1) p)) *
          partialDeriv Ω k (uv idx1) p := by
  rw [gasDynamicsResidual_apply_one]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, map_sub, Derivation.leibniz_pow,
    Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
    partialDeriv_two_eq_zero, smoothMap_sq_apply', smoothMap_two_apply',
    add_apply, mul_apply, sub_apply, zero_apply, cSqAlong_apply]
  rw [partialDeriv_cSqAlong bs uv k p]
  ring

/-- **Line 188 (`∂_x` on nonlinear system (8))**: `gasDynamicsTransXChar` satisfies the nonlinear
defining equation `X(F(u)) = (-∂_x) F(u)` (`AdmitsNonlinearCanonicalOperator`). -/
theorem admitsNonlinearCanonicalOperator_gasDynamicsTransX (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    AdmitsNonlinearCanonicalOperator 1 (gasDynamicsJetOp bs Ω) gasDynamicsTransXChar := by
  rw [admitsNonlinearCanonicalOperator_iff]
  intro uv
  refine ⟨fun p ↦ (prolongedAction_gasDynamicsJetOp bs gasDynamicsTransXChar uv p).1,
    gasDynamicsResidual bs Ω uv, gasDynamicsResidual_eq_jetOp bs Ω uv,
    -matrixMonomialDiffOp Ω (Pi.single idx0 1) 1, fun p i ↦ ?_⟩
  obtain ⟨_, hP0, hP1⟩ := prolongedAction_gasDynamicsJetOp bs gasDynamicsTransXChar uv p
  have hM0 : (-matrixMonomialDiffOp Ω (Pi.single idx0 1) 1).apply
      (gasDynamicsResidual bs Ω uv) idx0 p =
      -partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx0) p := by
    simp [-partialDeriv_apply, matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single,
      Fin.sum_univ_two, idx0_def]
  have hM1 : (-matrixMonomialDiffOp Ω (Pi.single idx0 1) 1).apply
      (gasDynamicsResidual bs Ω uv) idx1 p =
      -partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx1) p := by
    simp [-partialDeriv_apply, matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single,
      Fin.sum_univ_two, idx0_def]
  fin_cases i
  · change prolongedAction 1 gasDynamicsTransXChar (gasDynamicsJetOp bs Ω) uv p idx0 =
      (-matrixMonomialDiffOp Ω (Pi.single idx0 1) 1).apply
        (gasDynamicsResidual bs Ω uv) idx0 p
    rw [hP0, hM0, partialDeriv_gasDynamicsResidual_zero]
    simp only [gasDynamicsTransXChar, pair2_zero, pair2_one, map_neg, neg_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0)]
    ring
  · change prolongedAction 1 gasDynamicsTransXChar (gasDynamicsJetOp bs Ω) uv p idx1 =
      (-matrixMonomialDiffOp Ω (Pi.single idx0 1) 1).apply
        (gasDynamicsResidual bs Ω uv) idx1 p
    rw [hP1, hM1, partialDeriv_gasDynamicsResidual_one]
    simp only [gasDynamicsTransXChar, pair2_zero, pair2_one, map_neg, neg_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0),
      partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring

/-- **Line 188 (`∂_y` on nonlinear system (8))**: `gasDynamicsTransYChar` satisfies the nonlinear
defining equation `X(F(u)) = (-∂_y) F(u)` (`AdmitsNonlinearCanonicalOperator`). -/
theorem admitsNonlinearCanonicalOperator_gasDynamicsTransY (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    AdmitsNonlinearCanonicalOperator 1 (gasDynamicsJetOp bs Ω) gasDynamicsTransYChar := by
  rw [admitsNonlinearCanonicalOperator_iff]
  intro uv
  refine ⟨fun p ↦ (prolongedAction_gasDynamicsJetOp bs gasDynamicsTransYChar uv p).1,
    gasDynamicsResidual bs Ω uv, gasDynamicsResidual_eq_jetOp bs Ω uv,
    -matrixMonomialDiffOp Ω (Pi.single idx1 1) 1, fun p i ↦ ?_⟩
  obtain ⟨_, hP0, hP1⟩ := prolongedAction_gasDynamicsJetOp bs gasDynamicsTransYChar uv p
  have hM0 : (-matrixMonomialDiffOp Ω (Pi.single idx1 1) 1).apply
      (gasDynamicsResidual bs Ω uv) idx0 p =
      -partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx0) p := by
    simp [-partialDeriv_apply, matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single,
      Fin.sum_univ_two, idx1_def]
  have hM1 : (-matrixMonomialDiffOp Ω (Pi.single idx1 1) 1).apply
      (gasDynamicsResidual bs Ω uv) idx1 p =
      -partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx1) p := by
    simp [-partialDeriv_apply, matrixMonomialDiffOp_apply, multiIndexPartialDeriv_single,
      Fin.sum_univ_two, idx1_def]
  fin_cases i
  · change prolongedAction 1 gasDynamicsTransYChar (gasDynamicsJetOp bs Ω) uv p idx0 =
      (-matrixMonomialDiffOp Ω (Pi.single idx1 1) 1).apply
        (gasDynamicsResidual bs Ω uv) idx0 p
    rw [hP0, hM0, partialDeriv_gasDynamicsResidual_zero]
    simp only [gasDynamicsTransYChar, pair2_zero, pair2_one, map_neg, neg_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring
  · change prolongedAction 1 gasDynamicsTransYChar (gasDynamicsJetOp bs Ω) uv p idx1 =
      (-matrixMonomialDiffOp Ω (Pi.single idx1 1) 1).apply
        (gasDynamicsResidual bs Ω uv) idx1 p
    rw [hP1, hM1, partialDeriv_gasDynamicsResidual_one]
    simp only [gasDynamicsTransYChar, pair2_zero, pair2_one, map_neg, neg_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0)]
    ring

/-- **Line 188 (scaling `x ∂_x + y ∂_y` on nonlinear system (8))**: `gasDynamicsScalingChar`
satisfies the nonlinear defining equation `X(F(u)) = (-x ∂_x - y ∂_y - 1) F(u)`. -/
theorem admitsNonlinearCanonicalOperator_gasDynamicsScaling (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    AdmitsNonlinearCanonicalOperator 1 (gasDynamicsJetOp bs Ω) gasDynamicsScalingChar := by
  rw [admitsNonlinearCanonicalOperator_iff]
  intro uv
  let xC := coordSmoothMap Ω idx0
  let yC := coordSmoothMap Ω idx1
  let M : MatrixDiffOp Ω 2 :=
    matrixMonomialDiffOp Ω (Pi.single idx0 1) (Matrix.of ![![-xC, 0], ![0, -xC]]) +
      matrixMonomialDiffOp Ω (Pi.single idx1 1) (Matrix.of ![![-yC, 0], ![0, -yC]]) - 1
  refine ⟨fun p ↦ (prolongedAction_gasDynamicsJetOp bs gasDynamicsScalingChar uv p).1,
    gasDynamicsResidual bs Ω uv, gasDynamicsResidual_eq_jetOp bs Ω uv, M, fun p i ↦ ?_⟩
  obtain ⟨_, hP0, hP1⟩ := prolongedAction_gasDynamicsJetOp bs gasDynamicsScalingChar uv p
  have hM0 : M.apply (gasDynamicsResidual bs Ω uv) idx0 p =
      -(p.1.ofLp idx0 * partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx0) p +
        p.1.ofLp idx1 * partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx0) p +
        gasDynamicsResidual bs Ω uv idx0 p) := by
    simp [-partialDeriv_apply, M, xC, yC, matrixMonomialDiffOp_apply,
      multiIndexPartialDeriv_single, Fin.sum_univ_two, idx0_def, idx1_def]
    ring
  have hM1 : M.apply (gasDynamicsResidual bs Ω uv) idx1 p =
      -(p.1.ofLp idx0 * partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx1) p +
        p.1.ofLp idx1 * partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx1) p +
        gasDynamicsResidual bs Ω uv idx1 p) := by
    simp [-partialDeriv_apply, M, xC, yC, matrixMonomialDiffOp_apply,
      multiIndexPartialDeriv_single, Fin.sum_univ_two, idx0_def, idx1_def]
    ring
  fin_cases i
  · change prolongedAction 1 gasDynamicsScalingChar (gasDynamicsJetOp bs Ω) uv p idx0 =
      M.apply (gasDynamicsResidual bs Ω uv) idx0 p
    rw [hP0, hM0, partialDeriv_gasDynamicsResidual_zero, partialDeriv_gasDynamicsResidual_zero,
      gasDynamicsResidual_apply_zero]
    simp only [gasDynamicsScalingChar, pair2_zero, pair2_one, map_sub, map_neg,
      Derivation.leibniz, smul_eq_mul, partialDeriv_coord00, partialDeriv_coord01,
      partialDeriv_coord10, partialDeriv_coord11, sub_apply, add_apply, mul_apply, neg_apply,
      one_apply, zero_apply, coordSmoothMap_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0),
      partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring
  · change prolongedAction 1 gasDynamicsScalingChar (gasDynamicsJetOp bs Ω) uv p idx1 =
      M.apply (gasDynamicsResidual bs Ω uv) idx1 p
    rw [hP1, hM1, partialDeriv_gasDynamicsResidual_one, partialDeriv_gasDynamicsResidual_one,
      gasDynamicsResidual_apply_one]
    simp only [gasDynamicsScalingChar, pair2_zero, pair2_one, map_sub, map_neg,
      Derivation.leibniz, smul_eq_mul, partialDeriv_coord00, partialDeriv_coord01,
      partialDeriv_coord10, partialDeriv_coord11, sub_apply, add_apply, mul_apply, neg_apply,
      one_apply, zero_apply, coordSmoothMap_apply, smoothMap_sq_apply', smoothMap_two_apply',
      cSqAlong_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0),
      partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring

/-- **Line 188 (rotation `-v ∂_u + u ∂_v - y ∂_x + x ∂_y` on nonlinear system (8))**:
`gasDynamicsRotationChar` satisfies the nonlinear defining equation `X(F(u)) = M_rot F(u)` with
`M_rot = [[y ∂_x - x ∂_y, 0], [u² - v², y ∂_x - x ∂_y]]`. -/
theorem admitsNonlinearCanonicalOperator_gasDynamicsRotation (bs : BernoulliSoundSpeed)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    AdmitsNonlinearCanonicalOperator 1 (gasDynamicsJetOp bs Ω) gasDynamicsRotationChar := by
  rw [admitsNonlinearCanonicalOperator_iff]
  intro uv
  let xC := coordSmoothMap Ω idx0
  let yC := coordSmoothMap Ω idx1
  let M : MatrixDiffOp Ω 2 :=
    matrixMonomialDiffOp Ω (Pi.single idx0 1) (Matrix.of ![![yC, 0], ![0, yC]]) +
      matrixMonomialDiffOp Ω (Pi.single idx1 1) (Matrix.of ![![-xC, 0], ![0, -xC]]) +
      matrixMonomialDiffOp Ω 0 (Matrix.of ![![0, 0], ![uv idx0 ^ 2 - uv idx1 ^ 2, 0]])
  refine ⟨fun p ↦ (prolongedAction_gasDynamicsJetOp bs gasDynamicsRotationChar uv p).1,
    gasDynamicsResidual bs Ω uv, gasDynamicsResidual_eq_jetOp bs Ω uv, M, fun p i ↦ ?_⟩
  obtain ⟨_, hP0, hP1⟩ := prolongedAction_gasDynamicsJetOp bs gasDynamicsRotationChar uv p
  have hM0 : M.apply (gasDynamicsResidual bs Ω uv) idx0 p =
      p.1.ofLp idx1 * partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx0) p -
        p.1.ofLp idx0 * partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx0) p := by
    simp [-partialDeriv_apply, M, xC, yC, matrixMonomialDiffOp_apply,
      multiIndexPartialDeriv_single, multiIndexPartialDeriv_zero, Fin.sum_univ_two,
      idx0_def, idx1_def]
    ring
  have hM1 : M.apply (gasDynamicsResidual bs Ω uv) idx1 p =
      (uv idx0 p ^ 2 - uv idx1 p ^ 2) * gasDynamicsResidual bs Ω uv idx0 p +
        p.1.ofLp idx1 * partialDeriv Ω idx0 (gasDynamicsResidual bs Ω uv idx1) p -
        p.1.ofLp idx0 * partialDeriv Ω idx1 (gasDynamicsResidual bs Ω uv idx1) p := by
    simp [-partialDeriv_apply, M, xC, yC, matrixMonomialDiffOp_apply,
      multiIndexPartialDeriv_single, multiIndexPartialDeriv_zero, Fin.sum_univ_two,
      smoothMap_sq_apply', idx0_def, idx1_def]
    ring
  fin_cases i
  · change prolongedAction 1 gasDynamicsRotationChar (gasDynamicsJetOp bs Ω) uv p idx0 =
      M.apply (gasDynamicsResidual bs Ω uv) idx0 p
    rw [hP0, hM0, partialDeriv_gasDynamicsResidual_zero, partialDeriv_gasDynamicsResidual_zero]
    simp only [gasDynamicsRotationChar, pair2_zero, pair2_one, map_sub, map_add, map_neg,
      Derivation.leibniz, smul_eq_mul, partialDeriv_coord00, partialDeriv_coord01,
      partialDeriv_coord10, partialDeriv_coord11, sub_apply, add_apply, neg_apply, mul_apply,
      one_apply, zero_apply, coordSmoothMap_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0),
      partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring
  · change prolongedAction 1 gasDynamicsRotationChar (gasDynamicsJetOp bs Ω) uv p idx1 =
      M.apply (gasDynamicsResidual bs Ω uv) idx1 p
    rw [hP1, hM1, partialDeriv_gasDynamicsResidual_one, partialDeriv_gasDynamicsResidual_one,
      gasDynamicsResidual_apply_zero]
    simp only [gasDynamicsRotationChar, pair2_zero, pair2_one, map_sub, map_add, map_neg,
      Derivation.leibniz, smul_eq_mul, partialDeriv_coord00, partialDeriv_coord01,
      partialDeriv_coord10, partialDeriv_coord11, sub_apply, add_apply, neg_apply, mul_apply,
      one_apply, zero_apply, coordSmoothMap_apply]
    rw [partialDeriv_comm_apply' idx1 idx0 (uv idx0),
      partialDeriv_comm_apply' idx1 idx0 (uv idx1)]
    ring

end JetOperatorAndCanonicalSymmetries

section PointSymmetriesOfSolutions

private theorem partialDeriv_compCLM {Ω' Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hφ : ContDiffOn ℝ ∞ φ Ω') (hmaps : Set.MapsTo φ Ω' Ω)
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ p : Ω', HasFDerivAt φ L p.1)
    (f : SmoothMap Ω ℝ) (k : Fin 2) (p : Ω') :
    partialDeriv Ω' k (SmoothMap.compCLM ℝ φ hφ hmaps f) p =
      partialDeriv Ω idx0 f ⟨φ p.1, hmaps p.2⟩ * (L (EuclideanSpace.single k 1)).ofLp idx0 +
        partialDeriv Ω idx1 f ⟨φ p.1, hmaps p.2⟩ * (L (EuclideanSpace.single k 1)).ofLp idx1 := by
  let fext := f.extend
  have hfAt : HasFDerivAt fext (fderiv ℝ fext (φ p.1)) (φ p.1) :=
    ((f.contDiffAt_extend (hmaps p.2)).differentiableAt (by simp)).hasFDerivAt
  have hcompAt : HasFDerivAt (fext ∘ φ) ((fderiv ℝ fext (φ p.1)).comp L) p.1 :=
    hfAt.comp p.1 (hL p)
  have hcongr : (SmoothMap.compCLM ℝ φ hφ hmaps f).extend =ᶠ[nhds p.1] fext ∘ φ := by
    filter_upwards [Ω'.isOpen.mem_nhds p.2] with z hz
    rw [(SmoothMap.compCLM ℝ φ hφ hmaps f).extend_apply_of_mem hz,
      SmoothMap.compCLM_apply]
    exact (f.extend_apply_of_mem (hmaps hz)).symm
  rw [partialDeriv_apply_eq_fderiv, hcongr.fderiv_eq, hcompAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hw : L (EuclideanSpace.single k 1) =
      (L (EuclideanSpace.single k 1)).ofLp idx0 • EuclideanSpace.single idx0 1 +
        (L (EuclideanSpace.single k 1)).ofLp idx1 • EuclideanSpace.single idx1 1 := by
    ext i
    fin_cases i <;> simp [idx0_def, idx1_def]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    partialDeriv_apply_eq_fderiv idx0 f ⟨φ p.1, hmaps p.2⟩,
    partialDeriv_apply_eq_fderiv idx1 f ⟨φ p.1, hmaps p.2⟩]
  ring

/-- Translated velocity field `uv_trans(x, y) = uv(x - a, y - b)` on `Ω'`. -/
def translateVelocityField {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (a b : ℝ)
    (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (fun z ↦ z - vec2 a b) Ω' Ω) : Fin 2 → SmoothMap Ω' ℝ :=
  fun i ↦ SmoothMap.compCLM ℝ (fun z ↦ z - vec2 a b)
    (contDiff_id.sub contDiff_const).contDiffOn hmaps (uv i)

/-- **Line 188 (translation invariance of (8))**: Translations `(x, y) ↦ (x - a, y - b)` map
solutions of `IsGasDynamicsSolution bs` to solutions. -/
theorem isGasDynamicsSolution_translate (bs : BernoulliSoundSpeed)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (a b : ℝ) (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (fun z ↦ z - vec2 a b) Ω' Ω)
    (hsol : IsGasDynamicsSolution bs uv) :
    IsGasDynamicsSolution bs (translateVelocityField a b uv hmaps) := by
  rw [isGasDynamicsSolution_iff] at hsol ⊢
  intro p
  have hL : ∀ q : Ω',
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - vec2 a b)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q.1 :=
    fun q ↦ (hasFDerivAt_id q.1).sub_const (vec2 a b)
  have hd : ∀ (j k : Fin 2),
      partialDeriv Ω' k (translateVelocityField a b uv hmaps j) p =
        partialDeriv Ω k (uv j) ⟨p.1 - vec2 a b, hmaps p.2⟩ := fun j k ↦ by
    have hp := partialDeriv_compCLM (fun z ↦ z - vec2 a b)
      (contDiff_id.sub contDiff_const).contDiffOn hmaps hL (uv j) k p
    fin_cases k <;>
      simpa [-partialDeriv_apply, translateVelocityField, idx0_def, idx1_def] using hp
  have hv0 : translateVelocityField a b uv hmaps idx0 p =
      uv idx0 ⟨p.1 - vec2 a b, hmaps p.2⟩ := by
    simp [translateVelocityField]
  have hv1 : translateVelocityField a b uv hmaps idx1 p =
      uv idx1 ⟨p.1 - vec2 a b, hmaps p.2⟩ := by
    simp [translateVelocityField]
  rw [hv0, hv1, hd idx0 idx1, hd idx1 idx0, hd idx0 idx0, hd idx1 idx1]
  exact hsol ⟨p.1 - vec2 a b, hmaps p.2⟩

/-- Scaled velocity field `uv_scale(x, y) = uv(lam • (x, y))` on `Ω'`. -/
def scaleVelocityField {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (lam : ℝ)
    (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam • z) Ω' Ω) :
    Fin 2 → SmoothMap Ω' ℝ :=
  fun i ↦ SmoothMap.compCLM ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam • z)
    (contDiff_id.const_smul lam).contDiffOn hmaps (uv i)

/-- **Line 188 (scaling invariance of (8))**: Spatial dilations `(x, y) ↦ (λ x, λ y)` map
solutions of `IsGasDynamicsSolution bs` to solutions. -/
theorem isGasDynamicsSolution_scale (bs : BernoulliSoundSpeed)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (lam : ℝ) (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam • z) Ω' Ω)
    (hsol : IsGasDynamicsSolution bs uv) :
    IsGasDynamicsSolution bs (scaleVelocityField lam uv hmaps) := by
  rw [isGasDynamicsSolution_iff] at hsol ⊢
  intro p
  have hL : ∀ q : Ω',
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam • z)
        (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q.1 :=
    fun q ↦ (hasFDerivAt_id q.1).const_smul lam
  have hd : ∀ (j k : Fin 2),
      partialDeriv Ω' k (scaleVelocityField lam uv hmaps j) p =
        lam * partialDeriv Ω k (uv j) ⟨lam • p.1, hmaps p.2⟩ := fun j k ↦ by
    have hp := partialDeriv_compCLM (fun z : EuclideanSpace ℝ (Fin 2) ↦ lam • z)
      (contDiff_id.const_smul lam).contDiffOn hmaps hL (uv j) k p
    fin_cases k <;>
      simpa [-partialDeriv_apply, scaleVelocityField, idx0_def, idx1_def, mul_comm] using hp
  have hv0 : scaleVelocityField lam uv hmaps idx0 p =
      uv idx0 ⟨lam • p.1, hmaps p.2⟩ := by
    simp [scaleVelocityField]
  have hv1 : scaleVelocityField lam uv hmaps idx1 p =
      uv idx1 ⟨lam • p.1, hmaps p.2⟩ := by
    simp [scaleVelocityField]
  obtain ⟨h0, h1⟩ := hsol ⟨lam • p.1, hmaps p.2⟩
  dsimp only at h0 h1 ⊢
  rw [hv0, hv1, hd idx0 idx1, hd idx1 idx0, hd idx0 idx0, hd idx1 idx1]
  constructor
  · linear_combination lam * h0
  · linear_combination lam * h1

/-- Planar rotation linear map `R_θ(x, y) = (cos θ x - sin θ y, sin θ x + cos θ y)`. -/
def rotCLM (θ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj idx1
  let e0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx0 1)
  let e1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single idx1 1)
  e0.comp ((Real.cos θ • p0) - (Real.sin θ • p1)) +
    e1.comp ((Real.sin θ • p0) + (Real.cos θ • p1))

@[simp]
theorem rotCLM_ofLp_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (rotCLM θ z).ofLp idx0 = Real.cos θ * z.ofLp idx0 - Real.sin θ * z.ofLp idx1 := by
  simp [rotCLM, idx0_def, idx1_def]

@[simp]
theorem rotCLM_ofLp_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (rotCLM θ z).ofLp idx1 = Real.sin θ * z.ofLp idx0 + Real.cos θ * z.ofLp idx1 := by
  simp [rotCLM, idx0_def, idx1_def]

private theorem rotCLM_single_zero (θ : ℝ) :
    (rotCLM θ (EuclideanSpace.single idx0 1)).ofLp idx0 = Real.cos θ ∧
      (rotCLM θ (EuclideanSpace.single idx0 1)).ofLp idx1 = Real.sin θ := by
  simp [rotCLM_ofLp_zero, rotCLM_ofLp_one, idx0_def, idx1_def]

private theorem rotCLM_single_one (θ : ℝ) :
    (rotCLM θ (EuclideanSpace.single idx1 1)).ofLp idx0 = -Real.sin θ ∧
      (rotCLM θ (EuclideanSpace.single idx1 1)).ofLp idx1 = Real.cos θ := by
  simp [rotCLM_ofLp_zero, rotCLM_ofLp_one, idx0_def, idx1_def]

/-- Simultaneously rotated velocity field
`(ũ, ṽ)(x, y) = R_θ(u(R_{-θ}(x, y)), v(R_{-θ}(x, y)))` generated by the infinitesimal
rotation operator `-v ∂_u + u ∂_v - y ∂_x + x ∂_y` (line 189). -/
def rotateVelocityField {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ)
    (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (rotCLM (-θ)) Ω' Ω) : Fin 2 → SmoothMap Ω' ℝ :=
  let uBack := SmoothMap.compCLM ℝ (rotCLM (-θ)) (rotCLM (-θ)).contDiff.contDiffOn hmaps (uv idx0)
  let vBack := SmoothMap.compCLM ℝ (rotCLM (-θ)) (rotCLM (-θ)).contDiff.contDiffOn hmaps (uv idx1)
  pair2
    (Real.cos θ • uBack - Real.sin θ • vBack)
    (Real.sin θ • uBack + Real.cos θ • vBack)

/-- **Line 188 (rotation invariance of (8))**: Simultaneous planar rotations of `(x, y)` and
`(u, v)` generated by `-v ∂_u + u ∂_v - y ∂_x + x ∂_y` map solutions of `IsGasDynamicsSolution bs`
to solutions. -/
theorem isGasDynamicsSolution_rotate (bs : BernoulliSoundSpeed)
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))} (θ : ℝ) (uv : Fin 2 → SmoothMap Ω ℝ)
    (hmaps : Set.MapsTo (rotCLM (-θ)) Ω' Ω)
    (hsol : IsGasDynamicsSolution bs uv) :
    IsGasDynamicsSolution bs (rotateVelocityField θ uv hmaps) := by
  rw [isGasDynamicsSolution_iff] at hsol ⊢
  intro p
  let uBack :=
    SmoothMap.compCLM ℝ (rotCLM (-θ)) (rotCLM (-θ)).contDiff.contDiffOn hmaps (uv idx0)
  let vBack :=
    SmoothMap.compCLM ℝ (rotCLM (-θ)) (rotCLM (-θ)).contDiff.contDiffOn hmaps (uv idx1)
  have hL : ∀ q : Ω', HasFDerivAt (rotCLM (-θ)) (rotCLM (-θ)) q.1 :=
    fun q ↦ (rotCLM (-θ)).hasFDerivAt
  have hdBack : ∀ (f : SmoothMap Ω ℝ) (k : Fin 2),
      partialDeriv Ω' k (SmoothMap.compCLM ℝ (rotCLM (-θ))
        (rotCLM (-θ)).contDiff.contDiffOn hmaps f) p =
        partialDeriv Ω idx0 f ⟨rotCLM (-θ) p.1, hmaps p.2⟩ *
            (rotCLM (-θ) (EuclideanSpace.single k 1)).ofLp idx0 +
          partialDeriv Ω idx1 f ⟨rotCLM (-θ) p.1, hmaps p.2⟩ *
            (rotCLM (-θ) (EuclideanSpace.single k 1)).ofLp idx1 :=
    fun f k ↦ partialDeriv_compCLM (rotCLM (-θ))
      (rotCLM (-θ)).contDiff.contDiffOn hmaps hL f k p
  have hdu0 := hdBack (uv idx0) idx0
  have hdu1 := hdBack (uv idx0) idx1
  have hdv0 := hdBack (uv idx1) idx0
  have hdv1 := hdBack (uv idx1) idx1
  obtain ⟨hc00, hc01⟩ := rotCLM_single_zero (-θ)
  obtain ⟨hc10, hc11⟩ := rotCLM_single_one (-θ)
  rw [hc00, hc01, Real.cos_neg, Real.sin_neg] at hdu0 hdv0
  rw [hc10, hc11, Real.cos_neg, Real.sin_neg] at hdu1 hdv1
  have h0_rot : rotateVelocityField θ uv hmaps idx0 =
      Real.cos θ • uBack - Real.sin θ • vBack := by
    rw [rotateVelocityField, pair2_zero]
  have h1_rot : rotateVelocityField θ uv hmaps idx1 =
      Real.sin θ • uBack + Real.cos θ • vBack := by
    rw [rotateVelocityField, pair2_one]
  obtain ⟨hsol0, hsol1⟩ := hsol ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  dsimp only at hsol0 hsol1 ⊢
  rw [h0_rot, h1_rot]
  simp only [map_sub, Derivation.map_smul, map_add, sub_apply, add_apply, smul_apply, smul_eq_mul,
    uBack, vBack, SmoothMap.compCLM_apply]
  rw [hdu0, hdu1, hdv0, hdv1]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hspeed :
      (Real.cos θ * uv idx0 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ -
          Real.sin θ * uv idx1 ⟨rotCLM (-θ) p.1, hmaps p.2⟩) ^ 2 +
        (Real.sin θ * uv idx0 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ +
          Real.cos θ * uv idx1 ⟨rotCLM (-θ) p.1, hmaps p.2⟩) ^ 2 =
        uv idx0 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ ^ 2 +
          uv idx1 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ ^ 2 := by
    linear_combination
      (uv idx0 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ ^ 2 +
        uv idx1 ⟨rotCLM (-θ) p.1, hmaps p.2⟩ ^ 2) * hcs
  rw [hspeed]
  set u₀ := uv idx0 ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set v₀ := uv idx1 ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set ux := partialDeriv Ω idx0 (uv idx0) ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set uy := partialDeriv Ω idx1 (uv idx0) ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set vx := partialDeriv Ω idx0 (uv idx1) ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set vy := partialDeriv Ω idx1 (uv idx1) ⟨rotCLM (-θ) p.1, hmaps p.2⟩
  set cSq := bs.cSqOfSpeedSq (u₀ ^ 2 + v₀ ^ 2)
  set c := Real.cos θ
  set s := Real.sin θ
  constructor
  · linear_combination hsol0 + (uy - vx) * hcs
  · linear_combination (c ^ 2 + s ^ 2) ^ 2 * hsol1 +
      ((c * u₀ - s * v₀) * (s * u₀ + c * v₀) * (c ^ 2 + s ^ 2) -
        (c ^ 2 + s ^ 2) ^ 2 * u₀ * v₀) * hsol0 +
      cSq * (c ^ 2 + s ^ 2) * (ux + vy) * hcs

end PointSymmetriesOfSolutions

end Papers.arxiv_2405_17973
