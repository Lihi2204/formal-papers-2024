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

public import Papers.arxiv_2412_19536.MeridionalMappings
public import Papers.arxiv_2412_19536.RadiallyHolomorphicOps
public import Papers.arxiv_2412_19536.StokesBeltrami

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Half-Integer Bessel and Exponential Radially Holomorphic Model (Section 5, Example 2)

This module formalizes Section 5, Example 2 (and the preceding half-integer Bessel
specialization) of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 1850–2011), under standard Lean axioms.

## Main declarations

* `expSuperpositionPair`, `expSuperpositionQuat`, `expSuperpositionVel`: meridian potential pair
  $(g, \hat{g})$, reduced-quaternion potential $G(x) = g + I\hat{g}$, and velocity meridional
  field $\vec V = (V_0, (x_1/\rho)V_\rho, (x_2/\rho)V_\rho)$ for the exponential superposition.
* `expSuperposition_bessel_eq`, `expSuperposition_levelSurface_iff`: half-integer Bessel
  specialization ($\alpha = 1$) identifying `epdMode 1 beta 1 1 a₁ a₂` with
  `(expSuperpositionPair beta A₁ A₂).1` for $\beta > 0$, $\rho > 0$, and
  $a_k = -A_k \sqrt{\pi\beta/2}$, together with the level-surface equation (`L1904–1907`).
* `expSuperpositionQuat_eq_superposition_radialExp`: closed-form representation
  $G(x) = A_2 e^{\beta x} + A_1 I e^{\beta x}$ in terms of the complex-to-quaternion embedding of
  $e^{\beta(x_0 + i\rho)}$, applying Proposition 7 (`Bryukhov-arXiv-15Sep26-3D.tex` line 1791) and
  Corollary 8 (`Bryukhov-arXiv-15Sep26-3D.tex` line 1823) to $e^{\beta x}$.
* `expSuperposition_isRadiallyHolomorphicOn`, `expSuperpositionVel_eq_vec3OfQuat_star_deriv`:
  radial holomorphicity of `expSuperpositionPair`, exact radial derivative
  $\partial_{\mathrm{rad}} G(x) = \beta G(x)$, identification of `expSuperpositionVel` with
  $\overline{F(x)} = V_0 + I V_\rho$, and GASPT potential properties.
* `expSuperpositionVel_derivs_and_isMeridional`, `expSuperpositionVel_reduced_ratios`,
  `expSuperpositionVel_streamline_reduced_dx0`: exact partial derivatives of $(V_0, V_\rho)$,
  $\alpha = 1$ meridional velocity system satisfaction, $1$-meridional mapping classification, and
  the $\cot(\beta\rho)$ / $\tan(\beta\rho)$ reduced streamline ODEs (`L1959–1977`).
* `expSuperpositionEig0`, `expSuperpositionEig1`, `expSuperpositionEig2`,
  `expSuperpositionVel_jacobian_eigenvalues_and_degenerate_iff`: explicit Jacobian eigenvalues
  $\lambda_0, \lambda_{1,2}$ and degenerate-point equations (`L1993–2009`).
* `expSuperpositionVel_eq_zero_iff`, `expSuperpositionVel_zeroSet_empty_iff`,
  `expSuperpositionVel_zeroSet_empty_witness`, `not_expSuperpositionVel_zeroSet_always_empty`,
  `not_expSuperpositionVel_zeroSet_always_empty_of_pos`: sharp zero-set characterization,
  emptiness criterion for $(A_1, A_2) \ne (0, 0)$ with $\beta \ne 0$, degenerate witness at
  $(A_1, A_2) = (0, 0)$, and explicit universal-negation disproofs of the unguarded zero-set
  emptiness claim (`L1979–1986`).

## Source correspondence

* Section 5 (`sec5`, lines 1850–1907) and Example 2 (lines 1909–2011): half-integer Bessel
  $J_{1/2}, Y_{1/2}$ specialization (`EPD 1`), `GASP-1`, level surfaces, `exponential`, radial
  derivatives, reduced $\cot$/$\tan$ streamline ODEs, $1$-meridional lifting, zero-set
  characterization, eigenvalues, and degenerate points (applying the reversed radially holomorphic
  function of Proposition 7 at line 1791 and linear superposition of Corollary 8 at line 1823).

## Formalization notes

* In `Bryukhov-arXiv-15Sep26-3D.tex` lines 1979–1986 (Example 2), the zero set of $\vec V$ is
  stated to be empty without excluding $(A^1_{\breve{\beta}}, A^2_{\breve{\beta}}) = (0, 0)$ (under
  $\breve{\beta} > 0$ from line 1877): `expSuperpositionVel_eq_zero_iff` and
  `expSuperpositionVel_zeroSet_empty_iff` prove emptiness holds iff $A_1 \ne 0 \vee A_2 \ne 0$
  (for $\beta \ne 0$ on nonempty $\Lambda \subset \{\rho > 0\}$),
  `expSuperpositionVel_zeroSet_empty_witness` exhibits $\vec V \equiv 0$ when $A_1 = A_2 = 0$, and
  `not_expSuperpositionVel_zeroSet_always_empty` /
  `not_expSuperpositionVel_zeroSet_always_empty_of_pos` establish explicit universal-negation
  disproofs under all standing hypotheses.
-/

public section
noncomputable section

open Set
open scoped Quaternion

namespace Papers.arxiv_2412_19536

private def coord2CLM' (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def coord3CLM' (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ### Section 5, Example 2: Half-Integer Bessel and Exponential Radially Holomorphic Model -/

/-- Meridian pair $(g, \hat{g})$ of the radially holomorphic exponential superposition
$G(x) = A_2 e^{\beta x} + A_1 I e^{\beta x}$. -/
def expSuperpositionPair (beta A₁ A₂ : ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun q ↦ Real.exp (beta * q 0) * (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)),
   fun q ↦ Real.exp (beta * q 0) * (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)))

/-- Unfolding lemma for `expSuperpositionPair`. -/
theorem expSuperpositionPair_def (beta A₁ A₂ : ℝ) :
    expSuperpositionPair beta A₁ A₂ =
      (fun q ↦ Real.exp (beta * q 0) * (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)),
       fun q ↦ Real.exp (beta * q 0) * (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1))) :=
  by rfl

/-- Reduced-quaternion potential $G(x) = g + I\hat{g} = A_2 e^{\beta x} + A_1 I e^{\beta x}$. -/
def expSuperpositionQuat (beta A₁ A₂ : ℝ) (x : Vec3) : Quaternion ℝ :=
  let pair := expSuperpositionPair beta A₁ A₂
  radialQuatFunc pair.1 pair.2 x

/-- Unfolding lemma for `expSuperpositionQuat`. -/
theorem expSuperpositionQuat_def (beta A₁ A₂ : ℝ) (x : Vec3) :
    expSuperpositionQuat beta A₁ A₂ x =
      radialQuatFunc (expSuperpositionPair beta A₁ A₂).1
        (expSuperpositionPair beta A₁ A₂).2 x := by rfl

/-- The scalar part of `expSuperpositionQuat` coincides with the GASP `(expSuperpositionPair).1`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1928–1929). -/
@[simp, grind =]
theorem expSuperpositionQuat_re (beta A₁ A₂ : ℝ) (x : Vec3) :
    (expSuperpositionQuat beta A₁ A₂ x).re =
      (expSuperpositionPair beta A₁ A₂).1 (vec2 (x 0) (cylRho x)) :=
  radialQuatFunc_re _ _ x

/-- Velocity meridional field $\vec V = (V_0, (x_1/\rho) V_\rho, (x_2/\rho) V_\rho)$ derived from
$\nabla g$ for the half-integer Bessel exponential potential. -/
def expSuperpositionVel (beta A₁ A₂ : ℝ) (x : Vec3) : Vec3 :=
  let V₀ : Vec2 → ℝ := fun q ↦
    beta * Real.exp (beta * q 0) * (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1))
  let VRho : Vec2 → ℝ := fun q ↦
    -beta * Real.exp (beta * q 0) * (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1))
  meridional1Field3 V₀ VRho x

/-- Unfolding lemma for `expSuperpositionVel`. -/
theorem expSuperpositionVel_def (beta A₁ A₂ : ℝ) (x : Vec3) :
    expSuperpositionVel beta A₁ A₂ x =
      meridional1Field3
        (fun q ↦ beta * Real.exp (beta * q 0) *
          (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)))
        (fun q ↦ -beta * Real.exp (beta * q 0) *
          (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1))) x := by rfl

/-- Half-integer Bessel identity for $\alpha = 1$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1864–1902):
when $\beta > 0$, $\rho > 0$, $b_1 = b_2 = 1$, and $a_k = -A_k \sqrt{\pi \beta / 2}$, the separated
EPD mode `epdMode 1 beta 1 1 a₁ a₂ q` coincides with the scalar part $g(x_0, \rho)$ of
`expSuperpositionPair`. -/
theorem expSuperposition_bessel_eq {beta A₁ A₂ x₀ rho : ℝ} (hbeta : 0 < beta) (hrho : 0 < rho) :
    let a₁ : ℝ := -A₁ * Real.sqrt (Real.pi * beta / 2)
    let a₂ : ℝ := -A₂ * Real.sqrt (Real.pi * beta / 2)
    epdMode 1 beta 1 1 a₁ a₂ (vec2 x₀ rho) =
      (expSuperpositionPair beta A₁ A₂).1 (vec2 x₀ rho) := by
  intro a₁ a₂
  have hbr : 0 < beta * rho := mul_pos hbeta hrho
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0_eq : epdModeX0 beta 1 1 x₀ = Real.exp (beta * x₀) := by
    rw [epdModeX0_def, Real.cosh_eq, Real.sinh_eq]; ring
  have hJ : Complex.besselJ (((1 - 1 + 1) / 2 : ℝ) : ℂ) ((beta : ℂ) * (rho : ℂ)) =
      (Real.besselJ (1 / 2) (beta * rho) : ℂ) := by
    rw [show (((1 - 1 + 1) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_mul, Real.ofReal_besselJ_of_pos (1 / 2) hbr]
  have hY : Complex.besselY (((1 - 1 + 1) / 2 : ℝ) : ℂ) ((beta : ℂ) * (rho : ℂ)) =
      ((-Real.besselJ (-1 / 2) (beta * rho) : ℝ) : ℂ) := by
    have hhalf : (((1 - 1 + 1) / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [hhalf, ← Complex.ofReal_mul, Complex.besselY_one_half (Complex.ofReal_ne_zero.mpr hbr.ne'),
      show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
      ← Real.ofReal_besselJ_of_pos (-1 / 2) hbr, Complex.ofReal_neg]
  have hpow : (rho : ℂ) ^ (((1 - 1 + 1) / 2 : ℝ) : ℂ) = (Real.sqrt rho : ℂ) := by
    rw [show (((1 - 1 + 1) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow hrho.le, ← Real.sqrt_eq_rpow]
  have hJ_val : Real.besselJ (1 / 2) (beta * rho) =
      Real.sqrt (2 / (Real.pi * (beta * rho))) * Real.sin (beta * rho) :=
    Real.besselJ_one_half hbr
  have hY_val : Real.besselJ (-1 / 2) (beta * rho) =
      Real.sqrt (2 / (Real.pi * (beta * rho))) * Real.cos (beta * rho) :=
    Real.besselJ_neg_one_half hbr
  have hcancel : Real.sqrt rho * Real.sqrt (Real.pi * beta / 2) *
      Real.sqrt (2 / (Real.pi * (beta * rho))) = 1 := by
    rw [← Real.sqrt_mul hrho.le, ← Real.sqrt_mul (by positivity)]
    have hprod : rho * (Real.pi * beta / 2) * (2 / (Real.pi * (beta * rho))) = 1 := by
      field_simp [hpi.ne', hbeta.ne', hrho.ne']
    rw [hprod, Real.sqrt_one]
  have hrho_eq : epdModeRho 1 beta a₁ a₂ rho =
      -A₁ * Real.sin (beta * rho) + A₂ * Real.cos (beta * rho) := by
    rw [epdModeRho_def, besselPowerModeℂ_def]
    simp only [hpow, hJ, hY, hJ_val, hY_val]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    calc Real.sqrt rho *
          (a₁ * (Real.sqrt (2 / (Real.pi * (beta * rho))) * Real.sin (beta * rho)) +
            a₂ * -(Real.sqrt (2 / (Real.pi * (beta * rho))) * Real.cos (beta * rho)))
        = -A₁ * (Real.sqrt rho * Real.sqrt (Real.pi * beta / 2) *
              Real.sqrt (2 / (Real.pi * (beta * rho)))) * Real.sin (beta * rho) +
            A₂ * (Real.sqrt rho * Real.sqrt (Real.pi * beta / 2) *
              Real.sqrt (2 / (Real.pi * (beta * rho)))) * Real.cos (beta * rho) := by
          dsimp only [a₁, a₂]; ring
      _ = -A₁ * Real.sin (beta * rho) + A₂ * Real.cos (beta * rho) := by
          rw [hcancel]; ring
  rw [epdMode_def, vec2_apply_zero, vec2_apply_one, hx0_eq, hrho_eq]; rfl

/-- Representation of `expSuperpositionQuat beta A₁ A₂ x` as the linear superposition
$A_2 e^{\beta x} + A_1 I e^{\beta x}$ of the radially holomorphic exponential function and its
reversed counterpart (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1911–1929, applying Proposition 7 at
line 1791 and Corollary 8 at line 1823). -/
theorem expSuperpositionQuat_eq_superposition_radialExp (beta A₁ A₂ : ℝ) {x : Vec3}
    (hx : 0 < cylRho x) :
    expSuperpositionQuat beta A₁ A₂ x =
        (A₂ : Quaternion ℝ) * embedComplexToQuat x (Complex.exp ((beta : ℂ) * radialComplexZ x)) +
          (A₁ : Quaternion ℝ) * radialImagUnit x *
            embedComplexToQuat x (Complex.exp ((beta : ℂ) * radialComplexZ x)) ∧
      embedComplexToQuat x (Complex.exp ((beta : ℂ) * radialComplexZ x)) =
        (Real.exp (beta * x 0) : Quaternion ℝ) *
          ((Real.cos (beta * cylRho x) : Quaternion ℝ) +
            radialImagUnit x * (Real.sin (beta * cylRho x) : Quaternion ℝ)) := by
  have hexpC : Complex.exp ((beta : ℂ) * radialComplexZ x) =
      (Real.exp (beta * x 0) : ℂ) *
        ((Real.cos (beta * cylRho x) : ℂ) + Complex.I * (Real.sin (beta * cylRho x) : ℂ)) := by
    have hz : (beta : ℂ) * radialComplexZ x =
        ((beta * x 0 : ℝ) : ℂ) + ((beta * cylRho x : ℝ) : ℂ) * Complex.I := by
      rw [show radialComplexZ x = (x 0 : ℂ) + (cylRho x : ℂ) * Complex.I from rfl]
      push_cast
      ring
    rw [hz, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I,
      mul_comm ((Real.sin (beta * cylRho x) : ℂ)) Complex.I]
  have hExp : embedComplexToQuat x (Complex.exp ((beta : ℂ) * radialComplexZ x)) =
      (Real.exp (beta * x 0) : Quaternion ℝ) *
        ((Real.cos (beta * cylRho x) : Quaternion ℝ) +
          radialImagUnit x * (Real.sin (beta * cylRho x) : Quaternion ℝ)) := by
    rw [hexpC, embedComplexToQuat_mul hx, embedComplexToQuat_ofReal, embedComplexToQuat_add,
      embedComplexToQuat_ofReal, embedComplexToQuat_mul hx, embedComplexToQuat_I,
      embedComplexToQuat_ofReal]
  refine ⟨?_, hExp⟩
  rw [hExp, expSuperpositionQuat_def, radialQuatFunc_def]
  dsimp only [expSuperpositionPair, vec2_apply_zero, vec2_apply_one]
  have hunit : x 1 ^ 2 * (cylRho x)⁻¹ ^ 2 + x 2 ^ 2 * (cylRho x)⁻¹ ^ 2 = 1 := by
    rw [← add_mul, ← cylRho_sq x, ← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
  ext <;> simp
  · linear_combination (Real.exp (beta * x 0) * A₁ * Real.sin (beta * cylRho x)) * hunit
  · ring
  · ring
  · ring

private theorem expSuperpositionPair_contDiff (beta A₁ A₂ : ℝ) :
    ContDiff ℝ 2 (expSuperpositionPair beta A₁ A₂).1 ∧
      ContDiff ℝ 2 (expSuperpositionPair beta A₁ A₂).2 := by
  have c0 : ContDiff ℝ 2 (fun q : Vec2 ↦ coord2CLM' 0 q) := (coord2CLM' 0).contDiff
  have c1 : ContDiff ℝ 2 (fun q : Vec2 ↦ coord2CLM' 1 q) := (coord2CLM' 1).contDiff
  have he : ContDiff ℝ 2 (fun q : Vec2 ↦ Real.exp (beta * q 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul c0)
  have hs : ContDiff ℝ 2 (fun q : Vec2 ↦ Real.sin (beta * q 1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul c1)
  have hc : ContDiff ℝ 2 (fun q : Vec2 ↦ Real.cos (beta * q 1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul c1)
  exact ⟨he.mul ((contDiff_const.mul hs).add (contDiff_const.mul hc)),
    he.mul ((contDiff_const.mul hc).add (contDiff_const.mul hs))⟩

private theorem expSuperpositionPair_partials (beta A₁ A₂ : ℝ) (q : Vec2) :
    let g := (expSuperpositionPair beta A₁ A₂).1
    let gHat := (expSuperpositionPair beta A₁ A₂).2
    partialDeriv 0 g q = beta * g q ∧
      partialDeriv 1 g q = -beta * gHat q ∧
      partialDeriv 0 gHat q = beta * gHat q ∧
      partialDeriv 1 gHat q = beta * g q := by
  intro g gHat
  have hdiff_exp : DifferentiableAt ℝ (fun q : Vec2 ↦ Real.exp (beta * q 0)) q :=
    ((Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM' 0).contDiff)).differentiable
      (by decide : (⊤ : WithTop ℕ∞) ≠ 0)) q
  have hdiff_sin : DifferentiableAt ℝ (fun q : Vec2 ↦ Real.sin (beta * q 1)) q :=
    ((Real.contDiff_sin.comp (contDiff_const.mul (coord2CLM' 1).contDiff)).differentiable
      (by decide : (⊤ : WithTop ℕ∞) ≠ 0)) q
  have hdiff_cos : DifferentiableAt ℝ (fun q : Vec2 ↦ Real.cos (beta * q 1)) q :=
    ((Real.contDiff_cos.comp (contDiff_const.mul (coord2CLM' 1).contDiff)).differentiable
      (by decide : (⊤ : WithTop ℕ∞) ≠ 0)) q
  have hlin0 : HasDerivAt (fun t : ℝ ↦ beta * t) beta (q 0) :=
    ((hasDerivAt_id' (q 0)).const_mul beta).congr_deriv (by ring)
  have hlin1 : HasDerivAt (fun t : ℝ ↦ beta * t) beta (q 1) :=
    ((hasDerivAt_id' (q 1)).const_mul beta).congr_deriv (by ring)
  have h0e : partialDeriv 0 (fun q : Vec2 ↦ Real.exp (beta * q 0)) q =
      beta * Real.exp (beta * q 0) := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.exp (beta * t)) (Real.exp (beta * q 0) * beta) (q 0) :=
      (Real.hasDerivAt_exp (beta * q 0)).comp (q 0) hlin0
    have hp := partialDeriv_comp_real (n := 2) 0 hd.differentiableAt (coord2CLM' 0).differentiableAt
    change partialDeriv 0 (fun y ↦ Real.exp (beta * coord2CLM' 0 y)) q = _
    rw [hp]
    change deriv (fun t ↦ Real.exp (beta * t)) (q 0) * partialDeriv 0 (fun y : Vec2 ↦ y 0) q = _
    rw [hd.deriv, partialDeriv_coord_same]; ring
  have h1e : partialDeriv 1 (fun q : Vec2 ↦ Real.exp (beta * q 0)) q = 0 := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.exp (beta * t)) (Real.exp (beta * q 0) * beta) (q 0) :=
      (Real.hasDerivAt_exp (beta * q 0)).comp (q 0) hlin0
    have hp := partialDeriv_comp_real (n := 2) 1 hd.differentiableAt (coord2CLM' 0).differentiableAt
    change partialDeriv 1 (fun y ↦ Real.exp (beta * coord2CLM' 0 y)) q = 0
    rw [hp]; change _ * partialDeriv 1 (fun y : Vec2 ↦ y 0) q = 0
    rw [partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
  have h0s : partialDeriv 0 (fun q : Vec2 ↦ Real.sin (beta * q 1)) q = 0 := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.sin (beta * t)) (Real.cos (beta * q 1) * beta) (q 1) :=
      (Real.hasDerivAt_sin (beta * q 1)).comp (q 1) hlin1
    have hp := partialDeriv_comp_real (n := 2) 0 hd.differentiableAt (coord2CLM' 1).differentiableAt
    change partialDeriv 0 (fun y ↦ Real.sin (beta * coord2CLM' 1 y)) q = 0
    rw [hp]; change _ * partialDeriv 0 (fun y : Vec2 ↦ y 1) q = 0
    rw [partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  have h1s : partialDeriv 1 (fun q : Vec2 ↦ Real.sin (beta * q 1)) q =
      beta * Real.cos (beta * q 1) := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.sin (beta * t)) (Real.cos (beta * q 1) * beta) (q 1) :=
      (Real.hasDerivAt_sin (beta * q 1)).comp (q 1) hlin1
    have hp := partialDeriv_comp_real (n := 2) 1 hd.differentiableAt (coord2CLM' 1).differentiableAt
    change partialDeriv 1 (fun y ↦ Real.sin (beta * coord2CLM' 1 y)) q = _
    rw [hp]
    change deriv (fun t ↦ Real.sin (beta * t)) (q 1) * partialDeriv 1 (fun y : Vec2 ↦ y 1) q = _
    rw [hd.deriv, partialDeriv_coord_same]; ring
  have h0c : partialDeriv 0 (fun q : Vec2 ↦ Real.cos (beta * q 1)) q = 0 := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.cos (beta * t)) (-Real.sin (beta * q 1) * beta) (q 1) :=
      (Real.hasDerivAt_cos (beta * q 1)).comp (q 1) hlin1
    have hp := partialDeriv_comp_real (n := 2) 0 hd.differentiableAt (coord2CLM' 1).differentiableAt
    change partialDeriv 0 (fun y ↦ Real.cos (beta * coord2CLM' 1 y)) q = 0
    rw [hp]; change _ * partialDeriv 0 (fun y : Vec2 ↦ y 1) q = 0
    rw [partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  have h1c : partialDeriv 1 (fun q : Vec2 ↦ Real.cos (beta * q 1)) q =
      -beta * Real.sin (beta * q 1) := by
    have hd :
        HasDerivAt (fun t : ℝ ↦ Real.cos (beta * t)) (-Real.sin (beta * q 1) * beta) (q 1) :=
      (Real.hasDerivAt_cos (beta * q 1)).comp (q 1) hlin1
    have hp := partialDeriv_comp_real (n := 2) 1 hd.differentiableAt (coord2CLM' 1).differentiableAt
    change partialDeriv 1 (fun y ↦ Real.cos (beta * coord2CLM' 1 y)) q = _
    rw [hp]
    change deriv (fun t ↦ Real.cos (beta * t)) (q 1) * partialDeriv 1 (fun y : Vec2 ↦ y 1) q = _
    rw [hd.deriv, partialDeriv_coord_same]; ring
  have hdg : DifferentiableAt ℝ (fun q : Vec2 ↦
      -A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)) q :=
    (hdiff_sin.const_mul (-A₁)).add (hdiff_cos.const_mul A₂)
  have hdgh : DifferentiableAt ℝ (fun q : Vec2 ↦
      A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)) q :=
    (hdiff_cos.const_mul A₁).add (hdiff_sin.const_mul A₂)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := partialDeriv_mul 0 hdiff_exp hdg (x := q)
    change partialDeriv 0 g q = _ at hm
    rw [hm, h0e,
      partialDeriv_add 0 (hdiff_sin.const_mul (-A₁)) (hdiff_cos.const_mul A₂),
      partialDeriv_const_mul 0 (-A₁) hdiff_sin, partialDeriv_const_mul 0 A₂ hdiff_cos,
      h0s, h0c]
    dsimp only [g, expSuperpositionPair]; ring
  · have hm := partialDeriv_mul 1 hdiff_exp hdg (x := q)
    change partialDeriv 1 g q = _ at hm
    rw [hm, h1e,
      partialDeriv_add 1 (hdiff_sin.const_mul (-A₁)) (hdiff_cos.const_mul A₂),
      partialDeriv_const_mul 1 (-A₁) hdiff_sin, partialDeriv_const_mul 1 A₂ hdiff_cos,
      h1s, h1c]
    dsimp only [gHat, expSuperpositionPair]; ring
  · have hm := partialDeriv_mul 0 hdiff_exp hdgh (x := q)
    change partialDeriv 0 gHat q = _ at hm
    rw [hm, h0e,
      partialDeriv_add 0 (hdiff_cos.const_mul A₁) (hdiff_sin.const_mul A₂),
      partialDeriv_const_mul 0 A₁ hdiff_cos, partialDeriv_const_mul 0 A₂ hdiff_sin,
      h0c, h0s]
    dsimp only [gHat, expSuperpositionPair]; ring
  · have hm := partialDeriv_mul 1 hdiff_exp hdgh (x := q)
    change partialDeriv 1 gHat q = _ at hm
    rw [hm, h1e,
      partialDeriv_add 1 (hdiff_cos.const_mul A₁) (hdiff_sin.const_mul A₂),
      partialDeriv_const_mul 1 A₁ hdiff_cos, partialDeriv_const_mul 1 A₂ hdiff_sin,
      h1c, h1s]
    dsimp only [g, expSuperpositionPair]; ring

/-- The meridian pair `expSuperpositionPair` is radially holomorphic on any simply connected open
$\Lambda \subset \{\rho > 0\}$, its radial derivative equals $\beta G(x)$, its meridian
velocity components coincide with $(\partial_{x_0} g, \partial_\rho g)$, and it forms a radially
holomorphic derivative and GASPT potential for $(\beta g, -\beta \hat{g})$. -/
theorem expSuperposition_isRadiallyHolomorphicOn (beta A₁ A₂ : ℝ) {Λ : Set Vec3}
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x) :
    let pair := expSuperpositionPair beta A₁ A₂
    IsRadiallyHolomorphicOn pair.1 pair.2 Λ ∧
      (∀ x ∈ Λ, radialDerivOp pair.1 pair.2 x =
        (beta : Quaternion ℝ) * expSuperpositionQuat beta A₁ A₂ x) ∧
      (∀ x ∈ Λ, expSuperpositionVel beta A₁ A₂ x =
        meridional1Field3 (partialDeriv 0 pair.1) (partialDeriv 1 pair.1) x) ∧
      IsRadiallyHolomorphicDerivOn
        (u₀ := fun q ↦ beta * pair.1 q) (uRho := fun q ↦ beta * pair.2 q)
        (g := pair.1) (gHat := pair.2) Λ ∧
      IsRadiallyHolomorphicPotentialOn (g := pair.1) (gHat := pair.2)
        (V₀ := fun q ↦ beta * pair.1 q) (VRho := fun q ↦ -beta * pair.2 q) Λ := by
  intro pair
  have hcd := expSuperpositionPair_contDiff beta A₁ A₂
  have hhol : IsRadiallyHolomorphicOn pair.1 pair.2 Λ := by
    rw [isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn]
    refine ⟨hΛ_open, hΛ_sc, hΛ_pos, (hcd.1.of_le (by norm_num)).contDiffOn,
      (hcd.2.of_le (by norm_num)).contDiffOn, fun p _ ↦ ?_⟩
    obtain ⟨h0g, h1g, h0gh, h1gh⟩ := expSuperpositionPair_partials beta A₁ A₂ p
    exact ⟨by linarith, by linarith⟩
  have hp0 : partialDeriv 0 pair.1 = fun q ↦ beta * pair.1 q :=
    funext fun q ↦ (expSuperpositionPair_partials beta A₁ A₂ q).1
  have hp0_hat : partialDeriv 0 pair.2 = fun q ↦ beta * pair.2 q :=
    funext fun q ↦ (expSuperpositionPair_partials beta A₁ A₂ q).2.2.1
  have hp1 : partialDeriv 1 pair.1 = fun q ↦ -beta * pair.2 q :=
    funext fun q ↦ (expSuperpositionPair_partials beta A₁ A₂ q).2.1
  obtain ⟨hder, hpot⟩ := isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn hhol
  rw [hp0, hp0_hat] at hder hpot
  rw [show (fun p ↦ -(beta * pair.2 p)) = fun q ↦ -beta * pair.2 q from
    funext fun _ ↦ by ring] at hpot
  refine ⟨hhol, fun x _ ↦ ?_, fun x _ ↦ ?_, hder, hpot⟩
  · obtain ⟨h0g, h1g, h0gh, h1gh⟩ :=
      expSuperpositionPair_partials beta A₁ A₂ (vec2 (x 0) (cylRho x))
    have hcomm : (beta : Quaternion ℝ) * radialImagUnit x =
        radialImagUnit x * (beta : Quaternion ℝ) :=
      Algebra.commutes beta (radialImagUnit x)
    rw [radialDerivOp_def, radialDerivPair_def, expSuperpositionQuat_def, radialQuatFunc_def]
    dsimp only
    rw [radialQuatFunc_def, h0g, h1g, h0gh, h1gh]
    have hre : (((beta * pair.1 (vec2 (x 0) (cylRho x)) +
        beta * pair.1 (vec2 (x 0) (cylRho x))) / 2 : ℝ) : Quaternion ℝ) =
        (beta : Quaternion ℝ) * (pair.1 (vec2 (x 0) (cylRho x)) : Quaternion ℝ) := by
      rw [← Quaternion.coe_mul]; congr 1; ring
    have him : (((beta * pair.2 (vec2 (x 0) (cylRho x)) -
        (-beta * pair.2 (vec2 (x 0) (cylRho x)))) / 2 : ℝ) : Quaternion ℝ) =
        (beta : Quaternion ℝ) * (pair.2 (vec2 (x 0) (cylRho x)) : Quaternion ℝ) := by
      rw [← Quaternion.coe_mul]; congr 1; ring
    rw [hre, him, mul_add (beta : Quaternion ℝ), ← mul_assoc (radialImagUnit x), ← hcomm,
      mul_assoc]
  · rw [hp0, hp1]
    apply ext_vec3
    · simp [expSuperpositionVel, meridional1Field3_apply_zero, pair, expSuperpositionPair]; ring
    · simp only [expSuperpositionVel, meridional1Field3_apply_one, vec2_apply_zero,
        vec2_apply_one, pair, expSuperpositionPair]
      ring
    · simp only [expSuperpositionVel, meridional1Field3_apply_two, vec2_apply_zero,
        vec2_apply_one, pair, expSuperpositionPair]
      ring

/-- Sharp zero-set characterization for `expSuperpositionVel`: for $\beta \ne 0$ and
$\rho(x) > 0$, `expSuperpositionVel beta A₁ A₂ x = 0` iff $A_1 = 0 \wedge A_2 = 0$. -/
theorem expSuperpositionVel_eq_zero_iff {beta A₁ A₂ : ℝ} (hbeta : beta ≠ 0) {x : Vec3}
    (hx : 0 < cylRho x) :
    expSuperpositionVel beta A₁ A₂ x = 0 ↔ A₁ = 0 ∧ A₂ = 0 := by
  constructor
  · intro h0
    have hc0 : expSuperpositionVel beta A₁ A₂ x 0 = 0 := by rw [h0]; rfl
    have hc1 : expSuperpositionVel beta A₁ A₂ x 1 = 0 := by rw [h0]; rfl
    have hc2 : expSuperpositionVel beta A₁ A₂ x 2 = 0 := by rw [h0]; rfl
    simp only [expSuperpositionVel, meridional1Field3_apply_zero, meridional1Field3_apply_one,
      meridional1Field3_apply_two, vec2_apply_zero, vec2_apply_one] at hc0 hc1 hc2
    have hexp : Real.exp (beta * x 0) ≠ 0 := (Real.exp_pos _).ne'
    have hV0 : -A₁ * Real.sin (beta * cylRho x) + A₂ * Real.cos (beta * cylRho x) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero hbeta hexp)
    have hVRho_mul : ∀ c : ℝ, c / cylRho x ≠ 0 →
        c / cylRho x * (-beta * Real.exp (beta * x 0) *
          (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x))) = 0 →
        A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x) = 0 := by
      intro c hc hterm
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hc)).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr hbeta) hexp)
    have hVRho : A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x) = 0 := by
      rcases (cylRho_pos_iff x).mp hx with hx1 | hx2
      · exact hVRho_mul (x 1) (div_ne_zero hx1 hx.ne') hc1
      · exact hVRho_mul (x 2) (div_ne_zero hx2 hx.ne') hc2
    have h1 : A₁ * (Real.sin (beta * cylRho x) ^ 2 + Real.cos (beta * cylRho x) ^ 2) = 0 := by
      linear_combination -Real.sin (beta * cylRho x) * hV0 + Real.cos (beta * cylRho x) * hVRho
    have h2 : A₂ * (Real.sin (beta * cylRho x) ^ 2 + Real.cos (beta * cylRho x) ^ 2) = 0 := by
      linear_combination Real.cos (beta * cylRho x) * hV0 + Real.sin (beta * cylRho x) * hVRho
    rw [Real.sin_sq_add_cos_sq, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    apply ext_vec3 <;> simp [expSuperpositionVel]

private lemma openPosQuad3_exp_props :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
    IsOpen Λ ∧ IsSimplyConnected Λ ∧ Λ.Nonempty ∧
      (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧ (∀ x ∈ Λ, 0 < cylRho x) := by
  intro Λ
  have hp : vec3 0 1 1 ∈ Λ := by simp [Λ]
  have hne : Λ.Nonempty := ⟨vec3 0 1 1, hp⟩
  have hopen : IsOpen Λ :=
    (isOpen_lt continuous_const (coord3CLM' 1).continuous).inter
      (isOpen_lt continuous_const (coord3CLM' 2).continuous)
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  have hnz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 := fun _ hx ↦ ⟨hx.1.ne', hx.2.ne'⟩
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl hx.1.ne')
  exact ⟨hopen, hsc, hne, hnz, hρ⟩

/-- For $\beta \ne 0$ on any nonempty subset $\Lambda \subset \{\rho > 0\}$, the zero set of
`expSuperpositionVel beta A₁ A₂` in $\Lambda$ is empty if and only if $(A_1, A_2) \ne (0, 0)$. -/
theorem expSuperpositionVel_zeroSet_empty_iff {beta A₁ A₂ : ℝ} (hbeta : beta ≠ 0)
    {Λ : Set Vec3} (hΛ_ne : Λ.Nonempty) (hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x) :
    {x ∈ Λ | expSuperpositionVel beta A₁ A₂ x = 0} = ∅ ↔ A₁ ≠ 0 ∨ A₂ ≠ 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun h x ⟨hxΛ, hx0⟩ ↦
    (not_and_or.mpr h) ((expSuperpositionVel_eq_zero_iff hbeta (hΛ_pos x hxΛ)).mp hx0)⟩
  obtain ⟨x, hx⟩ := hΛ_ne
  exact not_and_or.mp fun hA ↦ h x ⟨hx,
    (expSuperpositionVel_eq_zero_iff hbeta (hΛ_pos x hx)).mpr hA⟩

/-- Counterexample witness when $A_1 = A_2 = 0$: every point in the domain is a zero of
`expSuperpositionVel beta 0 0`. -/
theorem expSuperpositionVel_zeroSet_empty_witness (beta : ℝ) (x : Vec3) :
    expSuperpositionVel beta 0 0 x = 0 := by
  apply ext_vec3 <;> simp [expSuperpositionVel]

/-- Explicit universal-negation disproof of the zero-set emptiness claim in Section 5, Example 2
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1979–1986): even under all standing hypotheses
($\beta \ne 0$ and a nonempty simply connected open domain $\Lambda \subset \{\rho > 0\}$), the
zero set of `expSuperpositionVel beta A₁ A₂` in $\Lambda$ need not be empty (witnessed at
$(\beta, A_1, A_2) = (1, 0, 0)$ on $\Lambda = \{x \in \mathbb{R}^3 \mid x_1 > 0 \land x_2 > 0\}$
with $(0, 1, 1) \in \Lambda$). -/
theorem not_expSuperpositionVel_zeroSet_always_empty :
    ¬ ∀ (beta A₁ A₂ : ℝ) (Λ : Set Vec3),
      beta ≠ 0 → IsOpen Λ → IsSimplyConnected Λ → Λ.Nonempty →
      (∀ x ∈ Λ, 0 < cylRho x) →
      {x ∈ Λ | expSuperpositionVel beta A₁ A₂ x = 0} = ∅ := by
  intro h
  obtain ⟨hopen, hsc, hne, _, hρ⟩ := openPosQuad3_exp_props
  have hempty : {x ∈ ({x : Vec3 | 0 < x 1 ∧ 0 < x 2} : Set Vec3) |
      expSuperpositionVel 1 0 0 x = 0} = ∅ :=
    h 1 0 0 {x : Vec3 | 0 < x 1 ∧ 0 < x 2} one_ne_zero hopen hsc hne hρ
  have hmem : vec3 0 1 1 ∈ {x ∈ ({x : Vec3 | 0 < x 1 ∧ 0 < x 2} : Set Vec3) |
      expSuperpositionVel 1 0 0 x = 0} :=
    ⟨by simp, expSuperpositionVel_zeroSet_empty_witness 1 (vec3 0 1 1)⟩
  rw [hempty] at hmem
  exact hmem

/-- Sharper universal-negation disproof matching the stronger standing hypotheses
$\breve{\beta} > 0$ (`Bryukhov-arXiv-15Sep26-3D.tex` line 1877) and simply connected open
$\Lambda \subset \{x_1 \ne 0 \land x_2 \ne 0\}$ (`Bryukhov-arXiv-15Sep26-3D.tex`
lines 1733–1734). -/
theorem not_expSuperpositionVel_zeroSet_always_empty_of_pos :
    ¬ ∀ (beta A₁ A₂ : ℝ) (Λ : Set Vec3),
      0 < beta → IsOpen Λ → IsSimplyConnected Λ → Λ.Nonempty →
      (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) →
      {x ∈ Λ | expSuperpositionVel beta A₁ A₂ x = 0} = ∅ := by
  intro h
  obtain ⟨hopen, hsc, hne, hnz, _⟩ := openPosQuad3_exp_props
  have hempty : {x ∈ ({x : Vec3 | 0 < x 1 ∧ 0 < x 2} : Set Vec3) |
      expSuperpositionVel 1 0 0 x = 0} = ∅ :=
    h 1 0 0 {x : Vec3 | 0 < x 1 ∧ 0 < x 2} zero_lt_one hopen hsc hne hnz
  have hmem : vec3 0 1 1 ∈ {x ∈ ({x : Vec3 | 0 < x 1 ∧ 0 < x 2} : Set Vec3) |
      expSuperpositionVel 1 0 0 x = 0} :=
    ⟨by simp, expSuperpositionVel_zeroSet_empty_witness 1 (vec3 0 1 1)⟩
  rw [hempty] at hmem
  exact hmem

/-- Exact meridian derivatives (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1945–1949, 1988–1991) and
$1$-meridional classification of `expSuperpositionVel`: the velocity components $(V_0, V_\rho)$
satisfy the stated partial derivative formulas, solve `IsMeridionalVel1PairOn` on
$\{q \mid 0 < q_1\}$, and lift to a $1$-meridional mapping of the second kind on every simply
connected open $\Lambda \subset \{x_1 \ne 0 \land x_2 \ne 0\}$. -/
theorem expSuperpositionVel_derivs_and_isMeridional (beta A₁ A₂ : ℝ) :
    let V₀ : Vec2 → ℝ := fun q ↦
      beta * Real.exp (beta * q 0) * (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1))
    let VRho : Vec2 → ℝ := fun q ↦
      -beta * Real.exp (beta * q 0) * (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1))
    (∀ q : Vec2,
      partialDeriv 0 V₀ q = beta ^ 2 * Real.exp (beta * q 0) *
        (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)) ∧
      partialDeriv 1 V₀ q = -beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)) ∧
      partialDeriv 0 VRho q = -beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)) ∧
      partialDeriv 1 VRho q = beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.sin (beta * q 1) - A₂ * Real.cos (beta * q 1))) ∧
    IsMeridionalVel1PairOn V₀ VRho {q : Vec2 | 0 < q 1} ∧
    ∀ {Λ : Set Vec3}, IsOpen Λ → IsSimplyConnected Λ → (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) →
      IsAlphaMeridionalSecondKind 1 (expSuperpositionVel beta A₁ A₂) Λ := by
  intro V₀ VRho
  have hcd := expSuperpositionPair_contDiff beta A₁ A₂
  have hd0 : ∀ q, DifferentiableAt ℝ (expSuperpositionPair beta A₁ A₂).1 q := fun q ↦
    (hcd.1.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)) q
  have hd1 : ∀ q, DifferentiableAt ℝ (expSuperpositionPair beta A₁ A₂).2 q := fun q ↦
    (hcd.2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)) q
  have hV₀_eq : V₀ = fun q ↦ beta * (expSuperpositionPair beta A₁ A₂).1 q :=
    funext fun q ↦ by simp only [V₀, expSuperpositionPair]; ring
  have hVRho_eq : VRho = fun q ↦ -beta * (expSuperpositionPair beta A₁ A₂).2 q :=
    funext fun q ↦ by simp only [VRho, expSuperpositionPair]; ring
  have hders : ∀ q : Vec2,
      partialDeriv 0 V₀ q = beta ^ 2 * Real.exp (beta * q 0) *
        (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1)) ∧
      partialDeriv 1 V₀ q = -beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)) ∧
      partialDeriv 0 VRho q = -beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1)) ∧
      partialDeriv 1 VRho q = beta ^ 2 * Real.exp (beta * q 0) *
        (A₁ * Real.sin (beta * q 1) - A₂ * Real.cos (beta * q 1)) := fun q ↦ by
    obtain ⟨h0g, h1g, h0gh, h1gh⟩ := expSuperpositionPair_partials beta A₁ A₂ q
    rw [hV₀_eq, hVRho_eq, partialDeriv_const_mul 0 beta (hd0 q),
      partialDeriv_const_mul 1 beta (hd0 q), partialDeriv_const_mul 0 (-beta) (hd1 q),
      partialDeriv_const_mul 1 (-beta) (hd1 q), h0g, h1g, h0gh, h1gh]
    simp only [expSuperpositionPair]; refine ⟨by ring, by ring, by ring, by ring⟩
  have hPair : IsMeridionalVel1PairOn V₀ VRho {q : Vec2 | 0 < q 1} := fun q _ ↦ by
    obtain ⟨a, b, c, d⟩ := hders q
    rw [a, b, c, d]; exact ⟨by ring, rfl⟩
  have hcd_v : ContDiffOn ℝ 1 V₀ {q : Vec2 | 0 < q 1} ∧
      ContDiffOn ℝ 1 VRho {q : Vec2 | 0 < q 1} :=
    ⟨by rw [hV₀_eq]; exact (contDiff_const.mul (hcd.1.of_le (by norm_num))).contDiffOn,
      by rw [hVRho_eq]; exact (contDiff_const.mul (hcd.2.of_le (by norm_num))).contDiffOn⟩
  refine ⟨hders, hPair, fun {Λ} hopen hsc hnz ↦ ?_⟩
  let U : Set Vec2 := {q : Vec2 | 0 < q 1}
  have hU : IsOpen U := isOpen_lt continuous_const (coord2CLM' 1).continuous
  have hPair1 : IsMeridionalVelocityPairOn 1 V₀ VRho U := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := hPair q hq
    exact ⟨by rw [sub_self, zero_mul, sub_zero, h1, mul_zero], h2⟩
  have hmem : ∀ x ∈ Λ, vec2 (x 0) (cylRho x) ∈ U := fun x hx ↦
    (cylRho_pos_iff x).mpr (Or.inl (hnz x hx).1)
  exact isAlphaMeridionalSecondKind_meridionalField3 one_ne_zero hopen hsc hnz
    hU (fun _ h ↦ h) hmem hcd_v.1 hcd_v.2 hPair1

/-- Level-surface equation for the generalized axially symmetric potential `GASP-1`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1904–1907): for $C \ne 0$, $g(x_0, \rho) = C$ iff
$e^{-\beta x_0} = (-A_1 \sin(\beta\rho) + A_2 \cos(\beta\rho)) / C$. -/
theorem expSuperposition_levelSurface_iff {beta A₁ A₂ x₀ rho level : ℝ} (hC : level ≠ 0) :
    (expSuperpositionPair beta A₁ A₂).1 (vec2 x₀ rho) = level ↔
      Real.exp (-beta * x₀) =
        (-A₁ * Real.sin (beta * rho) + A₂ * Real.cos (beta * rho)) / level := by
  have hexp : Real.exp (beta * x₀) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : Real.exp (-beta * x₀) = (Real.exp (beta * x₀))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  simp only [expSuperpositionPair, vec2_apply_zero, vec2_apply_one]
  rw [hinv, eq_div_iff hC, inv_mul_eq_iff_eq_mul₀ hexp]
  constructor <;> intro h <;> linarith

/-- Explicit identification of `expSuperpositionVel` with the radially anti-holomorphic derivative
$\overline{F(x)} = V_0 + I V_\rho$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1931–1957). -/
theorem expSuperpositionVel_eq_vec3OfQuat_star_deriv (beta A₁ A₂ : ℝ) (x : Vec3) :
    let pair := expSuperpositionPair beta A₁ A₂
    let V₀ := beta * Real.exp (beta * x 0) *
      (-A₁ * Real.sin (beta * cylRho x) + A₂ * Real.cos (beta * cylRho x))
    let VRho := -beta * Real.exp (beta * x 0) *
      (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x))
    star (radialDerivOp pair.1 pair.2 x) =
        (V₀ : Quaternion ℝ) + radialImagUnit x * (VRho : Quaternion ℝ) ∧
      expSuperpositionVel beta A₁ A₂ x = vec3OfQuat (star (radialDerivOp pair.1 pair.2 x)) := by
  intro pair V₀ VRho
  obtain ⟨h0g, h1g, h0gh, h1gh⟩ :=
    expSuperpositionPair_partials beta A₁ A₂ (vec2 (x 0) (cylRho x))
  have hstar : star (radialDerivOp pair.1 pair.2 x) =
      (V₀ : Quaternion ℝ) + radialImagUnit x * (VRho : Quaternion ℝ) := by
    rw [radialDerivOp_def, radialDerivPair_def, star_radialQuatFunc]
    dsimp only [pair]
    rw [h0g, h1g, h0gh, h1gh, expSuperpositionPair_def]
    dsimp only
    ext <;> simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, V₀, VRho] <;> ring
  refine ⟨hstar, ?_⟩
  rw [hstar, expSuperpositionVel_def]
  apply ext_vec3 <;>
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, V₀, VRho]

/-- Reduced velocity ratios $V_1/V_0$ and $V_2/V_0$ for `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1959–1977): when $\rho > 0$ and $V_0 \ne 0$, the ratios
take the stated $\cot(\beta\rho)$ form whenever $\sin(\beta\rho) \ne 0$ and the stated
$\tan(\beta\rho)$ form whenever $\cos(\beta\rho) \ne 0$. -/
theorem expSuperpositionVel_reduced_ratios {beta A₁ A₂ : ℝ} {x : Vec3} (hx : 0 < cylRho x)
    (hV0 : expSuperpositionVel beta A₁ A₂ x 0 ≠ 0) :
    (Real.sin (beta * cylRho x) ≠ 0 →
      A₁ - A₂ * Real.cot (beta * cylRho x) ≠ 0 ∧
      expSuperpositionVel beta A₁ A₂ x 1 / expSuperpositionVel beta A₁ A₂ x 0 =
        (x 1 * (A₁ * Real.cot (beta * cylRho x) + A₂)) /
          (cylRho x * (A₁ - A₂ * Real.cot (beta * cylRho x))) ∧
      expSuperpositionVel beta A₁ A₂ x 2 / expSuperpositionVel beta A₁ A₂ x 0 =
        (x 2 * (A₁ * Real.cot (beta * cylRho x) + A₂)) /
          (cylRho x * (A₁ - A₂ * Real.cot (beta * cylRho x)))) ∧
    (Real.cos (beta * cylRho x) ≠ 0 →
      A₁ * Real.tan (beta * cylRho x) - A₂ ≠ 0 ∧
      expSuperpositionVel beta A₁ A₂ x 1 / expSuperpositionVel beta A₁ A₂ x 0 =
        (x 1 * (A₁ + A₂ * Real.tan (beta * cylRho x))) /
          (cylRho x * (A₁ * Real.tan (beta * cylRho x) - A₂)) ∧
      expSuperpositionVel beta A₁ A₂ x 2 / expSuperpositionVel beta A₁ A₂ x 0 =
        (x 2 * (A₁ + A₂ * Real.tan (beta * cylRho x))) /
          (cylRho x * (A₁ * Real.tan (beta * cylRho x) - A₂))) := by
  have hV0_orig : expSuperpositionVel beta A₁ A₂ x 0 ≠ 0 := hV0
  have hv0_unfold : expSuperpositionVel beta A₁ A₂ x 0 = beta * Real.exp (beta * x 0) *
      (-A₁ * Real.sin (beta * cylRho x) + A₂ * Real.cos (beta * cylRho x)) := by rfl
  rw [hv0_unfold] at hV0
  have hbeta : beta ≠ 0 := fun h ↦ hV0 (by rw [h, zero_mul, zero_mul])
  have htrig_ne : -A₁ * Real.sin (beta * cylRho x) + A₂ * Real.cos (beta * cylRho x) ≠ 0 :=
    fun h ↦ hV0 (by rw [h, mul_zero])
  refine ⟨fun hsin ↦ ?_, fun hcos ↦ ?_⟩
  · have hsin' : Real.sin (cylRho x * beta) ≠ 0 := by rwa [mul_comm]
    have hden : A₁ - A₂ * Real.cot (beta * cylRho x) ≠ 0 := by
      rw [Real.cot_eq_cos_div_sin]
      intro h0
      apply htrig_ne
      have hmul := congr_arg (fun t ↦ Real.sin (beta * cylRho x) * t) h0
      field_simp [hsin] at hmul
      linarith
    refine ⟨hden, ?_, ?_⟩ <;>
    · rw [div_eq_div_iff hV0_orig (mul_ne_zero hx.ne' hden)]
      simp only [expSuperpositionVel_def, meridional1Field3_apply_zero,
        meridional1Field3_apply_one, meridional1Field3_apply_two, vec2_apply_zero,
        vec2_apply_one, Real.cot_eq_cos_div_sin]
      field_simp [hx.ne', hsin, hsin']
      ring
  · have hcos' : Real.cos (cylRho x * beta) ≠ 0 := by rwa [mul_comm]
    have hden : A₁ * Real.tan (beta * cylRho x) - A₂ ≠ 0 := by
      rw [Real.tan_eq_sin_div_cos]
      intro h0
      apply htrig_ne
      have hmul := congr_arg (fun t ↦ Real.cos (beta * cylRho x) * t) h0
      field_simp [hcos] at hmul
      linarith
    refine ⟨hden, ?_, ?_⟩ <;>
    · rw [div_eq_div_iff hV0_orig (mul_ne_zero hx.ne' hden)]
      simp only [expSuperpositionVel_def, meridional1Field3_apply_zero,
        meridional1Field3_apply_one, meridional1Field3_apply_two, vec2_apply_zero,
        vec2_apply_one, Real.tan_eq_sin_div_cos]
      field_simp [hx.ne', hcos, hcos']
      ring

/-- Reduced streamline ODEs $dx_1/dx_0$ and $dx_2/dx_0$ for `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1959–1977) via `streamline_reduced_dx0`. -/
theorem expSuperpositionVel_streamline_reduced_dx0 {beta A₁ A₂ : ℝ} {γ : ℝ → Vec3}
    {I : Set ℝ} {x₁ x₂ : ℝ → ℝ} (hI : IsOpen I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (expSuperpositionVel beta A₁ A₂ (γ t)) t)
    (hρ : ∀ t ∈ I, 0 < cylRho (γ t))
    (hV0 : ∀ t ∈ I, expSuperpositionVel beta A₁ A₂ (γ t) 0 ≠ 0)
    (hx₁ : ∀ t ∈ I, x₁ (γ t 0) = γ t 1) (hx₂ : ∀ t ∈ I, x₂ (γ t 0) = γ t 2)
    (hx₁_diff : ∀ t ∈ I, DifferentiableAt ℝ x₁ (γ t 0))
    (hx₂_diff : ∀ t ∈ I, DifferentiableAt ℝ x₂ (γ t 0)) :
    ∀ t ∈ I,
      (Real.sin (beta * cylRho (γ t)) ≠ 0 →
        deriv x₁ (γ t 0) = (γ t 1 * (A₁ * Real.cot (beta * cylRho (γ t)) + A₂)) /
          (cylRho (γ t) * (A₁ - A₂ * Real.cot (beta * cylRho (γ t)))) ∧
        deriv x₂ (γ t 0) = (γ t 2 * (A₁ * Real.cot (beta * cylRho (γ t)) + A₂)) /
          (cylRho (γ t) * (A₁ - A₂ * Real.cot (beta * cylRho (γ t))))) ∧
      (Real.cos (beta * cylRho (γ t)) ≠ 0 →
        deriv x₁ (γ t 0) = (γ t 1 * (A₁ + A₂ * Real.tan (beta * cylRho (γ t)))) /
          (cylRho (γ t) * (A₁ * Real.tan (beta * cylRho (γ t)) - A₂)) ∧
        deriv x₂ (γ t 0) = (γ t 2 * (A₁ + A₂ * Real.tan (beta * cylRho (γ t)))) /
          (cylRho (γ t) * (A₁ * Real.tan (beta * cylRho (γ t)) - A₂))) := by
  have hred := streamline_reduced_dx0 (V := fun _ ↦ expSuperpositionVel beta A₁ A₂) (μ := 0)
    hI hγ hV0 hx₁ hx₂ hx₁_diff hx₂_diff
  intro t ht
  obtain ⟨hd1, hd2⟩ := hred t ht
  obtain ⟨hcot, htan⟩ := expSuperpositionVel_reduced_ratios (hρ t ht) (hV0 t ht)
  refine ⟨fun hsin ↦ ?_, fun hcos ↦ ?_⟩
  · obtain ⟨_, r1, r2⟩ := hcot hsin
    exact ⟨hd1.trans r1, hd2.trans r2⟩
  · obtain ⟨_, r1, r2⟩ := htan hcos
    exact ⟨hd1.trans r1, hd2.trans r2⟩

/-- Eigenvalue $\lambda_0 = V_\rho / \rho$ of the Jacobian of `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1995–1997). -/
def expSuperpositionEig0 (beta A₁ A₂ : ℝ) (x : Vec3) : ℝ :=
  -beta * Real.exp (beta * x 0) * (cylRho x)⁻¹ *
    (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x))

/-- Unfolding lemma for `expSuperpositionEig0`. -/
theorem expSuperpositionEig0_def (beta A₁ A₂ : ℝ) (x : Vec3) :
    expSuperpositionEig0 beta A₁ A₂ x =
      -beta * Real.exp (beta * x 0) * (cylRho x)⁻¹ *
        (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) := by rfl

/-- Positive eigenvalue $\lambda_1$ of the Jacobian of `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1998–2001). -/
def expSuperpositionEig1 (beta A₁ A₂ : ℝ) (x : Vec3) : ℝ :=
  beta ^ 2 * Real.exp (beta * x 0) * Real.sqrt
    ((A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) ^ 2 +
      (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x)) ^ 2)

/-- Unfolding lemma for `expSuperpositionEig1`. -/
theorem expSuperpositionEig1_def (beta A₁ A₂ : ℝ) (x : Vec3) :
    expSuperpositionEig1 beta A₁ A₂ x =
      beta ^ 2 * Real.exp (beta * x 0) * Real.sqrt
        ((A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) ^ 2 +
          (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x)) ^ 2) := by rfl

/-- Negative eigenvalue $\lambda_2$ of the Jacobian of `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1998–2001). -/
def expSuperpositionEig2 (beta A₁ A₂ : ℝ) (x : Vec3) : ℝ :=
  -expSuperpositionEig1 beta A₁ A₂ x

/-- Unfolding lemma for `expSuperpositionEig2`. -/
theorem expSuperpositionEig2_def (beta A₁ A₂ : ℝ) (x : Vec3) :
    expSuperpositionEig2 beta A₁ A₂ x = -expSuperpositionEig1 beta A₁ A₂ x := by rfl

/-- Jacobian eigenvalues and degenerate-point characterization for `expSuperpositionVel`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1993–2009): for $\rho(x) > 0$, the characteristic polynomial
of `jacobianMatrix (expSuperpositionVel beta A₁ A₂) x` factors completely over $\mathbb{R}$ with
roots `expSuperpositionEig0`, `expSuperpositionEig1`, `expSuperpositionEig2`, and the Jacobian
determinant vanishes iff $\beta = 0$ or one of the two printed degeneracy equations holds
(equivalently $A_1 \cos(\beta\rho) + A_2 \sin(\beta\rho) = 0$ when $\beta \ne 0$). -/
theorem expSuperpositionVel_jacobian_eigenvalues_and_degenerate_iff (beta A₁ A₂ : ℝ) {x : Vec3}
    (hx : 0 < cylRho x) :
    let l0 := expSuperpositionEig0 beta A₁ A₂ x
    let l1 := expSuperpositionEig1 beta A₁ A₂ x
    let l2 := expSuperpositionEig2 beta A₁ A₂ x
    (jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).charpoly =
        (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) *
          (Polynomial.X - Polynomial.C l2) ∧
      (jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).charpoly.roots = {l0, l1, l2} ∧
      ((jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).det = 0 ↔
        beta = 0 ∨
          (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x) = 0 ∨
            (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) ^ 2 +
              (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x)) ^ 2 = 0)) ∧
      (beta ≠ 0 → ((jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).det = 0 ↔
        A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x) = 0)) := by
  intro l0 l1 l2
  let V₀ : Vec2 → ℝ := fun q ↦
    beta * Real.exp (beta * q 0) * (-A₁ * Real.sin (beta * q 1) + A₂ * Real.cos (beta * q 1))
  let VRho : Vec2 → ℝ := fun q ↦
    -beta * Real.exp (beta * q 0) * (A₁ * Real.cos (beta * q 1) + A₂ * Real.sin (beta * q 1))
  let U : Set Vec2 := {q : Vec2 | 0 < q 1}
  have hU : IsOpen U := isOpen_lt continuous_const (coord2CLM' 1).continuous
  have hcd := expSuperpositionPair_contDiff beta A₁ A₂
  have hV₀_eq : V₀ = fun q ↦ beta * (expSuperpositionPair beta A₁ A₂).1 q :=
    funext fun q ↦ by simp only [V₀, expSuperpositionPair]; ring
  have hVRho_eq : VRho = fun q ↦ -beta * (expSuperpositionPair beta A₁ A₂).2 q :=
    funext fun q ↦ by simp only [VRho, expSuperpositionPair]; ring
  have hcd_v0 : ContDiffOn ℝ 1 V₀ U := by
    rw [hV₀_eq]; exact (contDiff_const.mul (hcd.1.of_le (by norm_num))).contDiffOn
  have hcd_vr : ContDiffOn ℝ 1 VRho U := by
    rw [hVRho_eq]; exact (contDiff_const.mul (hcd.2.of_le (by norm_num))).contDiffOn
  obtain ⟨hders, hPair, _⟩ := expSuperpositionVel_derivs_and_isMeridional beta A₁ A₂
  have hjac : jacobianMatrix (expSuperpositionVel beta A₁ A₂) x =
      meridional1JacobianMatrix (x 1) (x 2) (VRho (vec2 (x 0) (cylRho x)))
        (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
        (partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) :=
    (meridional1Field3_isCylLayered_and_jacobian hU (fun _ h ↦ h) hcd_v0 hcd_vr).2
      hPair x hx
  have hρ_sqrt : 0 < Real.sqrt (x 1 ^ 2 + x 2 ^ 2) := hx
  obtain ⟨_, _, hd0vr, hd1vr⟩ := hders (vec2 (x 0) (cylRho x))
  have hcp := (meridional1JacobianMatrix_charpoly (x₁ := x 1) (x₂ := x 2)
    (vr := VRho (vec2 (x 0) (cylRho x)))
    (d₀vr := partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
    (d₁vr := partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) hρ_sqrt).2
  have hl0_eq : VRho (vec2 (x 0) (cylRho x)) / Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = l0 := by
    change _ / cylRho x = _
    simp only [VRho, vec2_apply_zero, vec2_apply_one, l0, expSuperpositionEig0, div_eq_mul_inv]
    ring
  have hsum_eq : partialDeriv 0 VRho (vec2 (x 0) (cylRho x)) ^ 2 +
      partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) ^ 2 =
      (beta ^ 2 * Real.exp (beta * x 0)) ^ 2 *
        ((A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) ^ 2 +
          (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x)) ^ 2) := by
    rw [hd0vr, hd1vr]
    simp only [vec2_apply_zero, vec2_apply_one]
    ring
  have hl1_eq : Real.sqrt (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)) ^ 2 +
      partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) ^ 2) = l1 := by
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rfl
  have hl2_eq : -Real.sqrt (partialDeriv 0 VRho (vec2 (x 0) (cylRho x)) ^ 2 +
      partialDeriv 1 VRho (vec2 (x 0) (cylRho x)) ^ 2) = l2 := by
    rw [hl1_eq]; rfl
  have hcp_eq : (jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).charpoly =
      (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) *
        (Polynomial.X - Polynomial.C l2) := by
    rw [hjac, hcp, hl0_eq, hl2_eq, hl1_eq]
  have hroots_eq : (jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).charpoly.roots =
      {l0, l1, l2} := by
    rw [hcp_eq, Polynomial.roots_mul
        (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero l0)
          (Polynomial.X_sub_C_ne_zero l1)) (Polynomial.X_sub_C_ne_zero l2)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero l0)
        (Polynomial.X_sub_C_ne_zero l1)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hdet_iff := (meridional1JacobianMatrix_det_eq_zero_iff (x₁ := x 1) (x₂ := x 2)
    (vr := VRho (vec2 (x 0) (cylRho x)))
    (d₀vr := partialDeriv 0 VRho (vec2 (x 0) (cylRho x)))
    (d₁vr := partialDeriv 1 VRho (vec2 (x 0) (cylRho x))) hρ_sqrt).2.1
  rw [← hjac] at hdet_iff
  have hexp_ne : Real.exp (beta * x 0) ≠ 0 := (Real.exp_pos _).ne'
  have hdet_full : (jacobianMatrix (expSuperpositionVel beta A₁ A₂) x).det = 0 ↔
      beta = 0 ∨
        (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x) = 0 ∨
          (A₁ * Real.cos (beta * cylRho x) + A₂ * Real.sin (beta * cylRho x)) ^ 2 +
            (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x)) ^ 2 = 0) := by
    rw [hdet_iff, hsum_eq]
    simp only [VRho, vec2_apply_zero, vec2_apply_one, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff
      (by norm_num : 2 ≠ 0), hexp_ne, or_false]
    constructor
    · rintro (h | h)
      · rcases h with rfl | hlin
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hlin)
      · rcases h with rfl | hsum
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hsum)
    · rintro (rfl | hlin | hsum)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hlin)
      · exact Or.inr (Or.inr hsum)
  refine ⟨hcp_eq, hroots_eq, hdet_full, fun hbeta ↦ ?_⟩
  rw [hdet_full, or_iff_right hbeta]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with h | h
  · exact h
  · nlinarith [sq_nonneg (A₁ * Real.sin (beta * cylRho x) - A₂ * Real.cos (beta * cylRho x))]

end Papers.arxiv_2412_19536
