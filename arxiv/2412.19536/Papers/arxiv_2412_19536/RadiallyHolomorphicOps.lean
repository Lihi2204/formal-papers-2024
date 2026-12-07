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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2412_19536.RadiallyHolomorphic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Elementary Radially Holomorphic Functions, Primitives, and Potentials

This module formalizes the concluding portion of Section 5 of Dmitry Bryukhov, *"Potential Vector
Fields in $\mathbb{R}^3$ and $\alpha$-Meridional Mappings of the Second Kind
$(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines
1745–1842), under standard Lean axioms.

## Main declarations

* `embedComplexToQuat`, `radialComplexZ`, `radialPow`, `radialZPow`, `radialExp`, `radialCos`,
  `radialSin`, `radialLog`: the complex-to-reduced-quaternion algebra embedding and the elementary
  radially holomorphic functions ($x^n$ for $n \in \mathbb{N}$ and $n \in \mathbb{Z}$, $e^x$,
  $\cos x$, $\sin x$, $\ln x$) together with their radial holomorphicity and exact derivative
  identities.
* `IsRadiallyHolomorphicPrimitiveOn`, `IsRadiallyHolomorphicPotentialOn`,
  `IsRadiallyHolomorphicDerivOn`, `isRadiallyHolomorphicPrimitiveOn_def`,
  `isRadiallyHolomorphicPotentialOn_def`, `isRadiallyHolomorphicDerivOn_def`,
  `isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn`,
  `isRadiallyAntiHolomorphicOn_iff_radialDerivOp_eq_zero`, `reversedRadialPair`,
  `isRadiallyHolomorphicOn_reversed`, `radialDerivOp_reversed`,
  `meridional_streamlines_orthogonal_equipotentials`,
  `meridional_streamlines_orthogonal_equipotentials_nonzero`,
  `isRadiallyHolomorphicOn_linear_superposition`,
  `isRadiallyHolomorphicPotentialOn_superposition_reversed`,
  `radialAntiHolomorphic_petr4_and_equilibria_eq`,
  `radiallyHolomorphic_nonvacuity_witness`: primitives, GASPT potentials, anti-holomorphic
  characterization via $\partial_{\mathrm{rad}}$, reversed functions $I G = -\hat{g} + I g$
  (Proposition 7) and their radial derivatives, orthogonality of streamlines and equipotential
  lines, linear superpositions (Corollary 8), the reduced-quaternion ODE $\dot{x} = \overline{F(x)}$
  (`Petr-4`), and a concrete non-vacuity witness.

## Source correspondence

* Section 5 (`sec5`, lines 1745–1842):
  - Elementary functions & derivatives (lines 1745–1754): `embedComplexToQuat`,
    `complexHolomorphic_radialQuat_and_deriv`, `elementary_radial_closed_forms`,
    `radialCos_radialSin_symm_exp_forms`, `elementary_radial_holomorphic_and_derivs`,
    `elementary_radial_zpow_holomorphic_and_deriv`.
  - Primitives, potentials, reversed functions, orthogonality, superpositions & quaternion ODE
    (lines 1756–1842): Definitions 27–28 (`primitive`),
    `isRadiallyAntiHolomorphicOn_iff_radialDerivOp_eq_zero`, Proposition 7 (`L1791`),
    `radialDerivOp_reversed`, streamline–equipotential orthogonality (`L1820–1821`), Corollary 8
    (`L1823`, `invar`, conjugate velocity fields), and `Petr-4` (`L1832–1842`).
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Gradient Quaternion RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coordCLM2 (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def coordCLM3 (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private def complexEmbed2CLM : Vec2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coordCLM2 0) +
    (Complex.I • Complex.ofRealCLM).comp (coordCLM2 1)

private theorem complexEmbed2CLM_apply (q : Vec2) :
    complexEmbed2CLM q = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
  simp [complexEmbed2CLM, coordCLM2, EuclideanSpace.proj, mul_comm]

private theorem contDiff_complexEmbed2 :
    ContDiff ℝ 1 (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) := by
  simpa only [← complexEmbed2CLM_apply] using complexEmbed2CLM.contDiff

/-! ### 3. Elementary Radially Holomorphic Functions and Derivatives -/

/-- The real $\mathbb{R}$-algebra embedding $\mathbb{C} \to \mathbb{H}$ sending $a + b i \mapsto
a + b I(x)$ for any fixed unit imaginary direction $I(x)$ ($I(x)^2 = -1$). -/
@[expose] def embedComplexToQuat (x : Vec3) (z : ℂ) : Quaternion ℝ :=
  (z.re : Quaternion ℝ) + radialImagUnit x * (z.im : Quaternion ℝ)

/-- Unfolding lemma for `embedComplexToQuat`. -/
theorem embedComplexToQuat_def (x : Vec3) (z : ℂ) :
    embedComplexToQuat x z =
      (z.re : Quaternion ℝ) + radialImagUnit x * (z.im : Quaternion ℝ) := by rfl

@[simp, grind =]
theorem embedComplexToQuat_zero (x : Vec3) : embedComplexToQuat x 0 = 0 := by
  simp [embedComplexToQuat]

@[simp, grind =]
theorem embedComplexToQuat_one (x : Vec3) : embedComplexToQuat x 1 = 1 := by
  simp [embedComplexToQuat]

@[simp, grind =]
theorem embedComplexToQuat_ofReal (x : Vec3) (r : ℝ) :
    embedComplexToQuat x (r : ℂ) = (r : Quaternion ℝ) := by
  simp [embedComplexToQuat]

@[simp, grind =]
theorem embedComplexToQuat_I (x : Vec3) : embedComplexToQuat x Complex.I = radialImagUnit x := by
  simp [embedComplexToQuat]

theorem embedComplexToQuat_add (x : Vec3) (z w : ℂ) :
    embedComplexToQuat x (z + w) = embedComplexToQuat x z + embedComplexToQuat x w := by
  simp only [embedComplexToQuat, Complex.add_re, Complex.add_im, Quaternion.coe_add, mul_add]
  abel

theorem embedComplexToQuat_sub (x : Vec3) (z w : ℂ) :
    embedComplexToQuat x (z - w) = embedComplexToQuat x z - embedComplexToQuat x w := by
  simp only [embedComplexToQuat, Complex.sub_re, Complex.sub_im, Quaternion.coe_sub, mul_sub]
  abel

theorem embedComplexToQuat_neg (x : Vec3) (z : ℂ) :
    embedComplexToQuat x (-z) = -embedComplexToQuat x z := by
  simp only [embedComplexToQuat, Complex.neg_re, Complex.neg_im, Quaternion.coe_neg, mul_neg]
  abel

theorem embedComplexToQuat_mul {x : Vec3} (hx : 0 < cylRho x) (z w : ℂ) :
    embedComplexToQuat x (z * w) = embedComplexToQuat x z * embedComplexToQuat x w := by
  have hρ : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
  ext <;> simp [embedComplexToQuat]
  · field_simp [hx.ne']
    linear_combination -(z.im * w.im) * hρ
  · ring
  · ring
  · ring

theorem embedComplexToQuat_pow {x : Vec3} (hx : 0 < cylRho x) (z : ℂ) :
    ∀ n : ℕ, embedComplexToQuat x (z ^ n) = (embedComplexToQuat x z) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, embedComplexToQuat_mul hx, embedComplexToQuat_pow hx z n, pow_succ]

theorem embedComplexToQuat_inv {x : Vec3} (hx : 0 < cylRho x) {z : ℂ} (hz : z ≠ 0) :
    embedComplexToQuat x z⁻¹ = (embedComplexToQuat x z)⁻¹ := by
  have h1 : embedComplexToQuat x z * embedComplexToQuat x z⁻¹ = 1 := by
    rw [← embedComplexToQuat_mul hx, mul_inv_cancel₀ hz, embedComplexToQuat_one]
  exact (inv_eq_of_mul_eq_one_right h1).symm

theorem embedComplexToQuat_zpow {x : Vec3} (hx : 0 < cylRho x) {z : ℂ} (hz : z ≠ 0) :
    ∀ n : ℤ, embedComplexToQuat x (z ^ n) = (embedComplexToQuat x z) ^ n
  | (n : ℕ) => by simp [embedComplexToQuat_pow hx z n]
  | Int.negSucc n => by
      rw [zpow_negSucc, zpow_negSucc, embedComplexToQuat_inv hx (pow_ne_zero _ hz),
        embedComplexToQuat_pow hx]

/-- Lifting any complex-differentiable function $f : \mathbb{C} \to \mathbb{C}$ via
$g(x_0, \rho) = \mathrm{Re}\,f(x_0 + i \rho)$, $\hat{g}(x_0, \rho) = \mathrm{Im}\,f(x_0 + i \rho)$
gives `radialQuatFunc g gHat x = embedComplexToQuat x (f (x₀ + i ρ))`, which satisfies the
meridian Cauchy–Riemann equations and has radial derivative
$\partial_{\mathrm{rad}} = f'(x_0 + i\rho)$. -/
theorem complexHolomorphic_radialQuat_and_deriv (f : ℂ → ℂ) {p : Vec2}
    (hf : DifferentiableAt ℂ f (p 0 + p 1 * Complex.I)) :
    let g : Vec2 → ℝ := fun q ↦ (f (q 0 + q 1 * Complex.I)).re
    let gHat : Vec2 → ℝ := fun q ↦ (f (q 0 + q 1 * Complex.I)).im
    (∀ x : Vec3, radialQuatFunc g gHat x =
      embedComplexToQuat x (f ((x 0 : ℂ) + (cylRho x : ℂ) * Complex.I))) ∧
      (partialDeriv 0 g p = (deriv f (p 0 + p 1 * Complex.I)).re ∧
        partialDeriv 1 g p = -(deriv f (p 0 + p 1 * Complex.I)).im ∧
        partialDeriv 0 gHat p = (deriv f (p 0 + p 1 * Complex.I)).im ∧
        partialDeriv 1 gHat p = (deriv f (p 0 + p 1 * Complex.I)).re) ∧
      (partialDeriv 0 g p - partialDeriv 1 gHat p = 0 ∧
        partialDeriv 1 g p = -partialDeriv 0 gHat p) ∧
      (∀ x : Vec3, vec2 (x 0) (cylRho x) = p →
        radialCauchyRiemannOp g gHat x = 0 ∧
        radialDerivOp g gHat x =
          embedComplexToQuat x (deriv f (p 0 + p 1 * Complex.I))) := by
  intro g gHat
  let z : ℂ := p 0 + p 1 * Complex.I
  have hembed : (fun q : Vec2 ↦ (q 0 : ℂ) + (q 1 : ℂ) * Complex.I) = complexEmbed2CLM :=
    funext fun q ↦ (complexEmbed2CLM_apply q).symm
  have hf_real : HasFDerivAt (fun q : Vec2 ↦ f (q 0 + q 1 * Complex.I))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ).comp
        complexEmbed2CLM) p := by
    have h1 : HasFDerivAt f
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ) z :=
      hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hz : z = complexEmbed2CLM p := congr_fun hembed p
    have h1' : HasFDerivAt f
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
        (complexEmbed2CLM p) := hz ▸ h1
    simpa only [Function.comp_def, ← hembed] using h1'.comp p complexEmbed2CLM.hasFDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp p hf_real
  have him := Complex.imCLM.hasFDerivAt.comp p hf_real
  have hd0g : partialDeriv 0 g p = (deriv f z).re := by
    change fderiv ℝ (Complex.reCLM ∘ fun q : Vec2 ↦ f (q 0 + q 1 * Complex.I)) p
      (EuclideanSpace.single 0 1) = _
    rw [hre.fderiv]; simp [complexEmbed2CLM, coordCLM2, EuclideanSpace.proj]
  have hd1g : partialDeriv 1 g p = -(deriv f z).im := by
    change fderiv ℝ (Complex.reCLM ∘ fun q : Vec2 ↦ f (q 0 + q 1 * Complex.I)) p
      (EuclideanSpace.single 1 1) = _
    rw [hre.fderiv]; simp [complexEmbed2CLM, coordCLM2, EuclideanSpace.proj]
  have hd0gHat : partialDeriv 0 gHat p = (deriv f z).im := by
    change fderiv ℝ (Complex.imCLM ∘ fun q : Vec2 ↦ f (q 0 + q 1 * Complex.I)) p
      (EuclideanSpace.single 0 1) = _
    rw [him.fderiv]; simp [complexEmbed2CLM, coordCLM2, EuclideanSpace.proj]
  have hd1gHat : partialDeriv 1 gHat p = (deriv f z).re := by
    change fderiv ℝ (Complex.imCLM ∘ fun q : Vec2 ↦ f (q 0 + q 1 * Complex.I)) p
      (EuclideanSpace.single 1 1) = _
    rw [him.fderiv]; simp [complexEmbed2CLM, coordCLM2, EuclideanSpace.proj]
  refine ⟨fun _ ↦ rfl, ⟨hd0g, hd1g, hd0gHat, hd1gHat⟩,
    ⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩
  simp only [radialCauchyRiemannOp_def, radialDerivOp_def, radialQuatFunc_def,
    radialCauchyRiemannPair_def, radialDerivPair_def, hx, hd0g, hd1g, hd0gHat, hd1gHat, sub_self,
    zero_div, add_neg_cancel, add_self_div_two, sub_neg_eq_add, Quaternion.coe_zero, mul_zero,
    add_zero]
  refine ⟨trivial, ?_⟩
  simp [embedComplexToQuat, z]

/-- Meridian complex coordinate $z(x) = x_0 + i \rho$ as a function on `Vec3`. -/
@[expose] def radialComplexZ (x : Vec3) : ℂ := (x 0 : ℂ) + (cylRho x : ℂ) * Complex.I

/-- Radial power function $x^n = r^n(\cos n\varphi + I \sin n\varphi)$ (equivalently
$(\mathrm{reducedQuat}\,x)^n$) on `Vec3`. -/
@[expose] def radialPow (n : ℕ) (x : Vec3) : Quaternion ℝ := (reducedQuat x) ^ n

/-- Integer radial power function $x^n = r^n(\cos n\varphi + I \sin n\varphi)$ (equivalently
$(\mathrm{reducedQuat}\,x)^n$ for $n \in \mathbb{Z}$) on `Vec3`. -/
@[expose] def radialZPow (n : ℤ) (x : Vec3) : Quaternion ℝ := (reducedQuat x) ^ n

/-- Radial exponential function $e^x = e^{x_0}(\cos \rho + I \sin \rho)$ on `Vec3`. -/
@[expose] def radialExp (x : Vec3) : Quaternion ℝ :=
  embedComplexToQuat x (Complex.exp (radialComplexZ x))

/-- Radial cosine $\cos x = \frac{1}{2}(e^{Ix} + e^{-Ix})$ on `Vec3`. -/
@[expose] def radialCos (x : Vec3) : Quaternion ℝ :=
  embedComplexToQuat x (Complex.cos (radialComplexZ x))

/-- Radial sine $\sin x = -\frac{I}{2}(e^{Ix} - e^{-Ix})$ on `Vec3`. -/
@[expose] def radialSin (x : Vec3) : Quaternion ℝ :=
  embedComplexToQuat x (Complex.sin (radialComplexZ x))

/-- Radial logarithm $\ln x = \ln r + I \varphi$ on `Vec3` off the nonpositive axis
(via principal complex log of $x_0 + i \rho$). -/
@[expose] def radialLog (x : Vec3) : Quaternion ℝ :=
  embedComplexToQuat x (Complex.log (radialComplexZ x))

private theorem embedComplexToQuat_radialComplexZ {x : Vec3} (hx : 0 < cylRho x) :
    embedComplexToQuat x (radialComplexZ x) = reducedQuat x := by
  have hcomm : (cylRho x : Quaternion ℝ) * radialImagUnit x =
      radialImagUnit x * (cylRho x : Quaternion ℝ) := Algebra.commutes (cylRho x) (radialImagUnit x)
  rw [reducedQuat_eq_re_add_radialImagUnit hx, radialComplexZ, embedComplexToQuat_add,
    embedComplexToQuat_ofReal, embedComplexToQuat_mul hx, embedComplexToQuat_ofReal,
    embedComplexToQuat_I, hcomm]

/-- Trigonometric and logarithmic closed forms of `radialPow`, `radialExp`, `radialCos`,
`radialSin`, and `radialLog`: matching $r^n(\cos n\varphi + I\sin n\varphi)$,
$e^{x_0}(\cos\rho + I\sin\rho)$, $\frac{1}{2}(e^{-i z} + e^{i z})$,
$\frac{i}{2}(e^{-i z} - e^{i z})$, and $\ln r + I\varphi$ with $r = \sqrt{x_0^2 + \rho^2}$,
$\varphi = \mathrm{cylPhi}\,x$, and $x_0 + i \rho \in \mathrm{slitPlane}$. -/
theorem elementary_radial_closed_forms {x : Vec3} (hx : 0 < cylRho x) :
    (∀ n : ℕ, radialPow n x = (‖x‖ ^ n : Quaternion ℝ) *
      ((Real.cos ((n : ℝ) * cylPhi x) : Quaternion ℝ) +
        radialImagUnit x * (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ))) ∧
      radialExp x = (Real.exp (x 0) : Quaternion ℝ) *
        ((Real.cos (cylRho x) : Quaternion ℝ) +
          radialImagUnit x * (Real.sin (cylRho x) : Quaternion ℝ)) ∧
      radialCos x = embedComplexToQuat x
        ((1 / 2 : ℂ) * (Complex.exp (-Complex.I * radialComplexZ x) +
          Complex.exp (Complex.I * radialComplexZ x))) ∧
      radialSin x = embedComplexToQuat x
        ((Complex.I / 2 : ℂ) * (Complex.exp (-Complex.I * radialComplexZ x) -
          Complex.exp (Complex.I * radialComplexZ x))) ∧
      (radialComplexZ x ∈ Complex.slitPlane ∧
        radialLog x = (Real.log ‖x‖ : Quaternion ℝ) +
          radialImagUnit x * (cylPhi x : Quaternion ℝ)) := by
  have him_pos : 0 < (radialComplexZ x).im := by simpa [radialComplexZ] using hx
  have hnorm : ‖radialComplexZ x‖ = ‖x‖ := by
    have hsq : ‖radialComplexZ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_eq_sq_add_cylRho_sq]
      simp [radialComplexZ, sq]
    nlinarith [norm_nonneg (radialComplexZ x), norm_nonneg x]
  have harg : Complex.arg (radialComplexZ x) = cylPhi x := by
    rw [Complex.arg_of_im_pos him_pos, hnorm]; simp [radialComplexZ, cylPhi]
  have hslit : radialComplexZ x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr him_pos.ne')
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_, hslit, ?_⟩
  · have hpolar : radialComplexZ x = (‖x‖ : ℂ) * Complex.exp ((cylPhi x : ℂ) * Complex.I) := by
      simpa [hnorm, harg] using (Complex.norm_mul_exp_arg_mul_I (radialComplexZ x)).symm
    have hpowC : (radialComplexZ x) ^ n = ((‖x‖ ^ n : ℝ) : ℂ) *
        ((Real.cos ((n : ℝ) * cylPhi x) : ℂ) +
          (Real.sin ((n : ℝ) * cylPhi x) : ℂ) * Complex.I) := by
      calc (radialComplexZ x) ^ n
          = ((‖x‖ : ℂ) * Complex.exp ((cylPhi x : ℂ) * Complex.I)) ^ n := by rw [hpolar]
        _ = (‖x‖ : ℂ) ^ n * (Complex.exp ((cylPhi x : ℂ) * Complex.I)) ^ n := mul_pow _ _ _
        _ = ((‖x‖ ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * ((cylPhi x : ℂ) * Complex.I)) := by
            rw [← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        _ = ((‖x‖ ^ n : ℝ) : ℂ) *
              Complex.exp ((((n : ℝ) * cylPhi x : ℝ) : ℂ) * Complex.I) := by
            congr 2; push_cast; ring
        _ = ((‖x‖ ^ n : ℝ) : ℂ) * ((Real.cos ((n : ℝ) * cylPhi x) : ℂ) +
              (Real.sin ((n : ℝ) * cylPhi x) : ℂ) * Complex.I) := by
            rw [Complex.exp_ofReal_mul_I]
    have hcomm : (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ) * radialImagUnit x =
        radialImagUnit x * (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ) :=
      Algebra.commutes (Real.sin ((n : ℝ) * cylPhi x)) (radialImagUnit x)
    rw [radialPow, ← embedComplexToQuat_radialComplexZ hx, ← embedComplexToQuat_pow hx, hpowC,
      embedComplexToQuat_mul hx, embedComplexToQuat_ofReal, embedComplexToQuat_add,
      embedComplexToQuat_ofReal, embedComplexToQuat_mul hx, embedComplexToQuat_ofReal,
      embedComplexToQuat_I, hcomm, ← Quaternion.coe_pow]
  · have hexp : Complex.exp (radialComplexZ x) =
        ((Real.exp (x 0) : ℂ)) * ((Real.cos (cylRho x) : ℂ) +
          Complex.I * (Real.sin (cylRho x) : ℂ)) := by
      rw [radialComplexZ, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm Complex.I]
    rw [radialExp, hexp, embedComplexToQuat_mul hx, embedComplexToQuat_ofReal,
      embedComplexToQuat_add, embedComplexToQuat_ofReal, embedComplexToQuat_mul hx,
      embedComplexToQuat_I, embedComplexToQuat_ofReal]
  · rw [radialCos, Complex.cos]
    congr 1; simp only [neg_mul, mul_comm (radialComplexZ x) Complex.I]; ring
  · rw [radialSin, Complex.sin]
    congr 1; simp only [neg_mul, mul_comm (radialComplexZ x) Complex.I]; ring
  · simp [radialLog, embedComplexToQuat, Complex.log_re, Complex.log_im, hnorm, harg]

/-- Symmetric exponential display forms of `radialCos` and `radialSin`
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1751–1752): $\cos x = \frac{1}{2}(e^{Ix} + e^{-Ix})$ and
$\sin x = -\frac{I}{2}(e^{Ix} - e^{-Ix})$. -/
theorem radialCos_radialSin_symm_exp_forms (x : Vec3) :
    radialCos x = embedComplexToQuat x
        ((1 / 2 : ℂ) * (Complex.exp (Complex.I * radialComplexZ x) +
          Complex.exp (-Complex.I * radialComplexZ x))) ∧
      radialSin x = embedComplexToQuat x
        (-(Complex.I / 2 : ℂ) * (Complex.exp (Complex.I * radialComplexZ x) -
          Complex.exp (-Complex.I * radialComplexZ x))) := by
  refine ⟨?_, ?_⟩
  · rw [radialCos, Complex.cos]
    congr 1; simp only [neg_mul, mul_comm (radialComplexZ x) Complex.I]; ring
  · rw [radialSin, Complex.sin]
    congr 1; simp only [neg_mul, mul_comm (radialComplexZ x) Complex.I]; ring

/-- All five elementary functions ($x^n$, $e^x$, $\cos x$, $\sin x$, $\ln x$) are radially
holomorphic on any simply connected open $\Lambda \subset \{x \mid \rho(x) > 0\}$, and satisfy
the exact radial derivative laws $(x^n)' = n x^{n-1}$, $(e^x)' = e^x$, $(\cos x)' = -\sin x$,
$(\sin x)' = \cos x$, and $(\ln x)' = x^{-1}$. -/
theorem elementary_radial_holomorphic_and_derivs {Λ : Set Vec3}
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x) :
    (∀ n : ℕ,
      let g : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).re
      let gHat : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).im
      IsRadiallyHolomorphicOn g gHat Λ ∧
        ∀ x ∈ Λ, radialQuatFunc g gHat x = radialPow n x ∧
          radialDerivOp g gHat x = (n : Quaternion ℝ) * radialPow (n - 1) x) ∧
      (let g : Vec2 → ℝ := fun q ↦ (Complex.exp ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re
      let gHat : Vec2 → ℝ := fun q ↦ (Complex.exp ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im
      IsRadiallyHolomorphicOn g gHat Λ ∧
        ∀ x ∈ Λ, radialQuatFunc g gHat x = radialExp x ∧ radialDerivOp g gHat x = radialExp x) ∧
      (let g : Vec2 → ℝ := fun q ↦ (Complex.cos ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re
      let gHat : Vec2 → ℝ := fun q ↦ (Complex.cos ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im
      IsRadiallyHolomorphicOn g gHat Λ ∧
        ∀ x ∈ Λ, radialQuatFunc g gHat x = radialCos x ∧ radialDerivOp g gHat x = -radialSin x) ∧
      (let g : Vec2 → ℝ := fun q ↦ (Complex.sin ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re
      let gHat : Vec2 → ℝ := fun q ↦ (Complex.sin ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im
      IsRadiallyHolomorphicOn g gHat Λ ∧
        ∀ x ∈ Λ, radialQuatFunc g gHat x = radialSin x ∧ radialDerivOp g gHat x = radialCos x) ∧
      (let g : Vec2 → ℝ := fun q ↦ (Complex.log ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re
      let gHat : Vec2 → ℝ := fun q ↦ (Complex.log ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im
      IsRadiallyHolomorphicOn g gHat Λ ∧
        ∀ x ∈ Λ, radialQuatFunc g gHat x = radialLog x ∧
          radialDerivOp g gHat x = (reducedQuat x)⁻¹) := by
  have hwrap : ∀ (f : ℂ → ℂ), (∀ p ∈ meridianMap '' Λ, ContDiffAt ℂ 1 f (p 0 + p 1 * Complex.I)) →
      (∀ p ∈ meridianMap '' Λ, DifferentiableAt ℂ f (p 0 + p 1 * Complex.I)) →
      IsRadiallyHolomorphicOn (fun q ↦ (f (q 0 + q 1 * Complex.I)).re)
        (fun q ↦ (f (q 0 + q 1 * Complex.I)).im) Λ := by
    intro f hfc hfd
    refine ⟨hΛ_open, hΛ_sc, hΛ_pos, ?_, ?_, fun x hx ↦ ?_⟩
    · refine ContDiffOn.comp (Complex.reCLM.contDiff.contDiffOn) ?_ (Set.mapsTo_image _ _)
      intro p hp
      exact ((hfc p hp).restrict_scalars ℝ).comp p
        contDiff_complexEmbed2.contDiffAt |>.contDiffWithinAt
    · refine ContDiffOn.comp (Complex.imCLM.contDiff.contDiffOn) ?_ (Set.mapsTo_image _ _)
      intro p hp
      exact ((hfc p hp).restrict_scalars ℝ).comp p
        contDiff_complexEmbed2.contDiffAt |>.contDiffWithinAt
    · exact ((complexHolomorphic_radialQuat_and_deriv f
        (hfd (meridianMap x) ⟨x, hx, rfl⟩)).2.2.2 x rfl).1
  refine ⟨fun n ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hwrap (fun z ↦ z ^ n) (fun _ _ ↦ (contDiff_id.pow n).contDiffAt)
        (fun _ _ ↦ differentiableAt_id.pow n), fun x hx ↦ ?_⟩
    have hxρ := hΛ_pos x hx
    have hpow : radialQuatFunc (fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).re)
        (fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).im) x = radialPow n x := by
      have h1 := (complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) (fun z : ℂ ↦ z ^ n)
        (differentiableAt_id.pow n)).1 x
      rw [h1]
      change embedComplexToQuat x ((radialComplexZ x) ^ n) = (reducedQuat x) ^ n
      rw [embedComplexToQuat_pow hxρ, embedComplexToQuat_radialComplexZ hxρ]
    have hder : deriv (fun z : ℂ ↦ z ^ n) (radialComplexZ x) =
        (n : ℂ) * (radialComplexZ x) ^ (n - 1) :=
      (((hasDerivAt_id (radialComplexZ x)).pow n).congr_deriv (mul_one _)).deriv
    have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) (fun z : ℂ ↦ z ^ n)
      (differentiableAt_id.pow n)).2.2.2 x rfl).2
    change radialDerivOp (fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).re)
        (fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).im) x =
      embedComplexToQuat x (deriv (fun z : ℂ ↦ z ^ n) (radialComplexZ x)) at h2
    rw [hder] at h2
    refine ⟨hpow, ?_⟩
    rw [h2, embedComplexToQuat_mul hxρ,
      show embedComplexToQuat x (n : ℂ) = (n : Quaternion ℝ) from by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, embedComplexToQuat_ofReal]; rfl,
      embedComplexToQuat_pow hxρ, embedComplexToQuat_radialComplexZ hxρ]; rfl
  · refine ⟨hwrap Complex.exp (fun _ _ ↦ Complex.contDiff_exp.contDiffAt)
        (fun _ _ ↦ Complex.differentiableAt_exp), fun x _ ↦ ⟨rfl, ?_⟩⟩
    have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) Complex.exp
      Complex.differentiableAt_exp).2.2.2 x rfl).2
    simpa [Complex.deriv_exp, radialExp, radialComplexZ] using h2
  · refine ⟨hwrap Complex.cos (fun _ _ ↦ Complex.contDiff_cos.contDiffAt)
        (fun _ _ ↦ Complex.differentiableAt_cos), fun x _ ↦ ⟨rfl, ?_⟩⟩
    have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) Complex.cos
      Complex.differentiableAt_cos).2.2.2 x rfl).2
    rw [h2, Complex.deriv_cos, embedComplexToQuat_neg]; rfl
  · refine ⟨hwrap Complex.sin (fun _ _ ↦ Complex.contDiff_sin.contDiffAt)
        (fun _ _ ↦ Complex.differentiableAt_sin), fun x _ ↦ ⟨rfl, ?_⟩⟩
    have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) Complex.sin
      Complex.differentiableAt_sin).2.2.2 x rfl).2
    simpa [Complex.deriv_sin, radialSin, radialCos, radialComplexZ] using h2
  · have hslit : ∀ x ∈ Λ, radialComplexZ x ∈ Complex.slitPlane := fun x hx ↦
      (elementary_radial_closed_forms (hΛ_pos x hx)).2.2.2.2.1
    have hslit' :
        ∀ p ∈ meridianMap '' Λ, (p 0 : ℂ) + (p 1 : ℂ) * Complex.I ∈ Complex.slitPlane :=
      fun p ⟨x, hx, hp⟩ ↦ by rw [← hp]; exact hslit x hx
    refine ⟨hwrap Complex.log
        (fun p hp ↦ Complex.contDiffAt_log (hslit' p hp))
        (fun p hp ↦ Complex.differentiableAt_log (hslit' p hp)), fun x hx ↦ ?_⟩
    have hxρ := hΛ_pos x hx
    have hz_slit := hslit x hx
    have hz_ne : radialComplexZ x ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    refine ⟨rfl, ?_⟩
    have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) Complex.log
      (Complex.differentiableAt_log hz_slit)).2.2.2 x rfl).2
    change radialDerivOp (fun q ↦ (Complex.log ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re)
        (fun q ↦ (Complex.log ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im) x =
      embedComplexToQuat x (deriv Complex.log (radialComplexZ x)) at h2
    rw [h2, Complex.deriv_log hz_slit, embedComplexToQuat_inv hxρ hz_ne,
      embedComplexToQuat_radialComplexZ hxρ]

/-- Integer power law for radially holomorphic functions (`Bryukhov-arXiv-15Sep26-3D.tex` line
1749): for every integer $n \in \mathbb{Z}$, $(x_0 + i \rho)^n$ yields a radially holomorphic
function `radialZPow n x = r^n(\cos n\varphi + I\sin n\varphi)` on any simply connected open
$\Lambda \subset \{\rho > 0\}$ with exact radial derivative $[x^n]' = n x^{n-1}$
(covering in particular $x^{-1}$ and $x^{-2}$). -/
theorem elementary_radial_zpow_holomorphic_and_deriv {Λ : Set Vec3}
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x)
    (n : ℤ) :
    let g : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).re
    let gHat : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ n).im
    IsRadiallyHolomorphicOn g gHat Λ ∧
      ∀ x ∈ Λ, radialQuatFunc g gHat x = radialZPow n x ∧
        radialZPow n x = (‖x‖ ^ n : Quaternion ℝ) *
          ((Real.cos ((n : ℝ) * cylPhi x) : Quaternion ℝ) +
            radialImagUnit x * (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ)) ∧
        radialDerivOp g gHat x = (n : Quaternion ℝ) * radialZPow (n - 1) x := by
  intro g gHat
  have hz_ne : ∀ x ∈ Λ, radialComplexZ x ≠ 0 := fun x hx ↦
    Complex.slitPlane_ne_zero (elementary_radial_closed_forms (hΛ_pos x hx)).2.2.2.2.1
  have hp_ne : ∀ p ∈ meridianMap '' Λ, (p 0 : ℂ) + (p 1 : ℂ) * Complex.I ≠ 0 :=
    fun p ⟨x, hx, hp⟩ ↦ by rw [← hp]; exact hz_ne x hx
  have hzpow_cd : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℂ 1 (fun w : ℂ ↦ w ^ n) z := fun z hz ↦ by
    cases n with
    | ofNat k =>
        exact (contDiffAt_id.pow k).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ zpow_natCast _ _)
    | negSucc k =>
        exact ((contDiffAt_id.pow (k + 1)).inv (pow_ne_zero _ hz)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ zpow_negSucc _ _)
  have hzpow_diff : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ (fun w : ℂ ↦ w ^ n) z := fun z hz ↦
    differentiableAt_id.zpow (Or.inl hz)
  have hhol : IsRadiallyHolomorphicOn g gHat Λ := by
    refine ⟨hΛ_open, hΛ_sc, hΛ_pos, ?_, ?_, fun x hx ↦ ?_⟩
    · refine ContDiffOn.comp (Complex.reCLM.contDiff.contDiffOn) ?_ (Set.mapsTo_image _ _)
      intro p hp
      exact ((hzpow_cd _ (hp_ne p hp)).restrict_scalars ℝ).comp p
        contDiff_complexEmbed2.contDiffAt |>.contDiffWithinAt
    · refine ContDiffOn.comp (Complex.imCLM.contDiff.contDiffOn) ?_ (Set.mapsTo_image _ _)
      intro p hp
      exact ((hzpow_cd _ (hp_ne p hp)).restrict_scalars ℝ).comp p
        contDiff_complexEmbed2.contDiffAt |>.contDiffWithinAt
    · exact ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) (fun w : ℂ ↦ w ^ n)
        (hzpow_diff (radialComplexZ x) (hz_ne x hx))).2.2.2 x rfl).1
  refine ⟨hhol, fun x hx ↦ ?_⟩
  have hxρ := hΛ_pos x hx
  have hzx_ne := hz_ne x hx
  have h1 := (complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) (fun w : ℂ ↦ w ^ n)
    (hzpow_diff (radialComplexZ x) hzx_ne)).1 x
  have hzpow_eq : radialQuatFunc g gHat x = radialZPow n x := by
    rw [h1]
    change embedComplexToQuat x ((radialComplexZ x) ^ n) = (reducedQuat x) ^ n
    rw [embedComplexToQuat_zpow hxρ hzx_ne, embedComplexToQuat_radialComplexZ hxρ]
  have him_pos : 0 < (radialComplexZ x).im := by simpa [radialComplexZ] using hxρ
  have hnorm : ‖radialComplexZ x‖ = ‖x‖ := by
    have hsq : ‖radialComplexZ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_eq_sq_add_cylRho_sq]
      simp [radialComplexZ, sq]
    nlinarith [norm_nonneg (radialComplexZ x), norm_nonneg x]
  have harg : Complex.arg (radialComplexZ x) = cylPhi x := by
    rw [Complex.arg_of_im_pos him_pos, hnorm]
    simp only [radialComplexZ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rfl
  have hpolar : radialComplexZ x = (‖x‖ : ℂ) * Complex.exp ((cylPhi x : ℂ) * Complex.I) := by
    simpa [hnorm, harg] using (Complex.norm_mul_exp_arg_mul_I (radialComplexZ x)).symm
  have hzpowC : (radialComplexZ x) ^ n = ((‖x‖ ^ n : ℝ) : ℂ) *
      ((Real.cos ((n : ℝ) * cylPhi x) : ℂ) +
        (Real.sin ((n : ℝ) * cylPhi x) : ℂ) * Complex.I) := by
    calc (radialComplexZ x) ^ n
        = ((‖x‖ : ℂ) * Complex.exp ((cylPhi x : ℂ) * Complex.I)) ^ n := by rw [hpolar]
      _ = (‖x‖ : ℂ) ^ n * (Complex.exp ((cylPhi x : ℂ) * Complex.I)) ^ n := mul_zpow _ _ _
      _ = ((‖x‖ ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * ((cylPhi x : ℂ) * Complex.I)) := by
          rw [← Complex.ofReal_zpow, ← Complex.exp_int_mul]
      _ = ((‖x‖ ^ n : ℝ) : ℂ) *
            Complex.exp ((((n : ℝ) * cylPhi x : ℝ) : ℂ) * Complex.I) := by
          congr 2; push_cast; ring
      _ = ((‖x‖ ^ n : ℝ) : ℂ) * ((Real.cos ((n : ℝ) * cylPhi x) : ℂ) +
            (Real.sin ((n : ℝ) * cylPhi x) : ℂ) * Complex.I) := by
          rw [Complex.exp_ofReal_mul_I]
  have hcomm : (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ) * radialImagUnit x =
      radialImagUnit x * (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ) :=
    Algebra.commutes (Real.sin ((n : ℝ) * cylPhi x)) (radialImagUnit x)
  have hclosed : radialZPow n x = (‖x‖ ^ n : Quaternion ℝ) *
      ((Real.cos ((n : ℝ) * cylPhi x) : Quaternion ℝ) +
        radialImagUnit x * (Real.sin ((n : ℝ) * cylPhi x) : Quaternion ℝ)) := by
    rw [radialZPow, ← embedComplexToQuat_radialComplexZ hxρ, ← embedComplexToQuat_zpow hxρ hzx_ne,
      hzpowC, embedComplexToQuat_mul hxρ, embedComplexToQuat_ofReal, embedComplexToQuat_add,
      embedComplexToQuat_ofReal, embedComplexToQuat_mul hxρ, embedComplexToQuat_ofReal,
      embedComplexToQuat_I, hcomm, ← Quaternion.coe_zpow]
  have hder : deriv (fun w : ℂ ↦ w ^ n) (radialComplexZ x) =
      (n : ℂ) * (radialComplexZ x) ^ (n - 1) :=
    (hasDerivAt_zpow n (radialComplexZ x) (Or.inl hzx_ne)).deriv
  have h2 := ((complexHolomorphic_radialQuat_and_deriv (p := meridianMap x) (fun w : ℂ ↦ w ^ n)
    (hzpow_diff (radialComplexZ x) hzx_ne)).2.2.2 x rfl).2
  change radialDerivOp g gHat x =
    embedComplexToQuat x (deriv (fun w : ℂ ↦ w ^ n) (radialComplexZ x)) at h2
  rw [hder] at h2
  refine ⟨hzpow_eq, hclosed, ?_⟩
  rw [h2, embedComplexToQuat_mul hxρ,
    show embedComplexToQuat x (n : ℂ) = (n : Quaternion ℝ) from by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, embedComplexToQuat_ofReal]; rfl,
    embedComplexToQuat_zpow hxρ hzx_ne, embedComplexToQuat_radialComplexZ hxρ]
  rfl

/-! ### 4. Radially Holomorphic Primitives, Potentials, Reversed Functions, and Orthogonality -/

/-- Radially holomorphic primitive $G = g + I \hat{g}$ of $F = u_0 + I u_\rho$ in $\Lambda$:
both are radially holomorphic in $\Lambda$ and $\partial_{\mathrm{rad}} G = F$. -/
@[expose] def IsRadiallyHolomorphicPrimitiveOn (g gHat u₀ uRho : Vec2 → ℝ) (Λ : Set Vec3) :
    Prop :=
  IsRadiallyHolomorphicOn g gHat Λ ∧ IsRadiallyHolomorphicOn u₀ uRho Λ ∧
    ∀ x ∈ Λ, radialDerivOp g gHat x = radialQuatFunc u₀ uRho x

/-- Unfolding lemma for `IsRadiallyHolomorphicPrimitiveOn`. -/
theorem isRadiallyHolomorphicPrimitiveOn_def (g gHat u₀ uRho : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat) (u₀ := u₀) (uRho := uRho) Λ ↔
      IsRadiallyHolomorphicOn g gHat Λ ∧ IsRadiallyHolomorphicOn u₀ uRho Λ ∧
        ∀ x ∈ Λ, radialDerivOp g gHat x = radialQuatFunc u₀ uRho x := by exact Iff.rfl

/-- Radially holomorphic potential $G = g + I \hat{g}$ in $\Lambda$ associated with the $\alpha = 1$
meridional velocity field $(V_0, V_\rho)$ (`IsMeridionalVel1PairOn` with $u_0 = V_0$,
$u_\rho = -V_\rho$). -/
@[expose] def IsRadiallyHolomorphicPotentialOn (g gHat V₀ VRho : Vec2 → ℝ) (Λ : Set Vec3) :
    Prop :=
  IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat)
    (u₀ := V₀) (uRho := fun p ↦ -VRho p) Λ ∧
    IsMeridionalVel1PairOn V₀ VRho (meridianMap '' Λ)

/-- Unfolding lemma for `IsRadiallyHolomorphicPotentialOn`. -/
theorem isRadiallyHolomorphicPotentialOn_def (g gHat V₀ VRho : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyHolomorphicPotentialOn (g := g) (gHat := gHat) (V₀ := V₀) (VRho := VRho) Λ ↔
      IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat)
        (u₀ := V₀) (uRho := fun p ↦ -VRho p) Λ ∧
        IsMeridionalVel1PairOn V₀ VRho (meridianMap '' Λ) := by exact Iff.rfl

/-- Derivative relation: $F = u_0 + I u_\rho$ is the first derivative of $G = g + I \hat{g}$ on
$\Lambda$. -/
@[expose] def IsRadiallyHolomorphicDerivOn (u₀ uRho g gHat : Vec2 → ℝ) (Λ : Set Vec3) : Prop :=
  IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat) (u₀ := u₀) (uRho := uRho) Λ

/-- Unfolding lemma for `IsRadiallyHolomorphicDerivOn`. -/
theorem isRadiallyHolomorphicDerivOn_def (u₀ uRho g gHat : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyHolomorphicDerivOn (u₀ := u₀) (uRho := uRho) (g := g) (gHat := gHat) Λ ↔
      IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat) (u₀ := u₀) (uRho := uRho) Λ :=
  by exact Iff.rfl

/-- Every radially holomorphic function $G = g + I \hat{g}$ on $\Lambda$ has first radial
derivative $F = \partial_{x_0} g + I \partial_{x_0} \hat{g}$ and is a radially holomorphic
GASPT potential with velocity pair $(\partial_{x_0} g, -\partial_{x_0} \hat{g})$. -/
theorem isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn
    {g gHat : Vec2 → ℝ} {Λ : Set Vec3} (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    IsRadiallyHolomorphicDerivOn (u₀ := partialDeriv 0 g) (uRho := partialDeriv 0 gHat)
      (g := g) (gHat := gHat) Λ ∧
      IsRadiallyHolomorphicPotentialOn (g := g) (gHat := gHat)
        (V₀ := partialDeriv 0 g) (VRho := fun p ↦ -partialDeriv 0 gHat p) Λ := by
  obtain ⟨heq, hF⟩ := radialDerivOp_eq_partialDeriv0_and_isRadiallyHolomorphicOn hG
  have hprim : IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat)
      (u₀ := partialDeriv 0 g) (uRho := partialDeriv 0 gHat) Λ := ⟨hG, hF, heq⟩
  have hcr : IsMeridionalCRPairOn (partialDeriv 0 g) (partialDeriv 0 gHat) (meridianMap '' Λ) :=
    ((isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn _ _ Λ).mp hF).2.2.2.2.2
  have hvel : IsMeridionalVel1PairOn (partialDeriv 0 g) (fun p ↦ -partialDeriv 0 gHat p)
      (meridianMap '' Λ) := by
    rw [← isMeridionalCRPairOn_neg_iff]
    simpa only [neg_neg] using hcr
  refine ⟨hprim, ⟨⟨hG, ?_, ?_⟩, hvel⟩⟩
  · simpa only [neg_neg] using hF
  · simpa only [neg_neg] using heq

/-- Radially anti-holomorphic functions $\overline{F} = u - I v$ are characterized by
$\partial_{\mathrm{rad}}(u + I v) = 0$ on $\Lambda$, and when $F = u_0 + I u_\rho$ is radially
holomorphic on $\Lambda$, $\overline{F} = u_0 - I u_\rho$ is radially anti-holomorphic and
satisfies the $\alpha = 1$ meridional velocity system (`Bryukhov-arXiv-15Sep26-3D.tex` lines
1767–1769 and 1838–1839). -/
theorem isRadiallyAntiHolomorphicOn_iff_radialDerivOp_eq_zero
    (u v : Vec2 → ℝ) (Λ : Set Vec3) :
    IsRadiallyAntiHolomorphicOn u v Λ ↔
      IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, 0 < cylRho x) ∧
        ContDiffOn ℝ 1 u (meridianMap '' Λ) ∧ ContDiffOn ℝ 1 v (meridianMap '' Λ) ∧
        ∀ x ∈ Λ, radialDerivOp u v x = 0 := by
  change IsRadiallyHolomorphicOn u (fun p ↦ -v p) Λ ↔ _
  rw [isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hρ ↦
    and_congr_right fun _ ↦ ?_
  have hcd : ContDiffOn ℝ 1 (fun p ↦ -v p) (meridianMap '' Λ) ↔
      ContDiffOn ℝ 1 v (meridianMap '' Λ) :=
    ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩
  rw [hcd]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hcr x hx
    have hxρ := hρ x hx
    obtain ⟨h1, h2⟩ := hcr (meridianMap x) ⟨x, hx, rfl⟩
    simp only [partialDeriv_neg, meridianMap_def] at h1 h2
    rw [radialDerivOp_def, radialDerivPair_def, radialQuatFunc_eq_zero_iff hxρ]
    dsimp only
    exact ⟨by linarith, by linarith⟩
  · intro hderiv p ⟨x, hx, hp⟩
    rw [← hp]
    have hxρ := hρ x hx
    have hd := hderiv x hx
    rw [radialDerivOp_def, radialDerivPair_def, radialQuatFunc_eq_zero_iff hxρ] at hd
    dsimp only at hd
    obtain ⟨h1, h2⟩ := hd
    simp only [partialDeriv_neg, meridianMap_def]
    exact ⟨by linarith, by linarith⟩

/-- Reversed pair $(-\hat{g}, g)$ corresponding to $\Theta = I G = -\hat{g} + I g$. -/
def reversedRadialPair (g gHat : Vec2 → ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun p ↦ -gHat p, g)

/-- Unfolding lemma for `reversedRadialPair`. -/
theorem reversedRadialPair_def (g gHat : Vec2 → ℝ) :
    reversedRadialPair g gHat = (fun p ↦ -gHat p, g) := by rfl

/-- Algebraic identity $I(x) \cdot G(x) = -\hat{g}(x_0, \rho) + I(x)\, g(x_0, \rho)$ off the
$x_0$-axis. -/
theorem radialImagUnit_mul_radialQuatFunc {g gHat : Vec2 → ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    radialImagUnit x * radialQuatFunc g gHat x =
      radialQuatFunc (reversedRadialPair g gHat).1 (reversedRadialPair g gHat).2 x := by
  have hI_mul_self : radialImagUnit x * radialImagUnit x = -1 := by
    simpa [sq] using radialImagUnit_sq hx
  simp only [radialQuatFunc_def, reversedRadialPair]
  rw [mul_add, ← mul_assoc, hI_mul_self]
  ext <;> simp

/-- If $G = g + I \hat{g}$ is radially holomorphic on $\Lambda$, then the reversed function
$\Theta = I G = -\hat{g} + I g$ is also radially holomorphic on $\Lambda$ (Proposition 7,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 1791–1813). -/
theorem isRadiallyHolomorphicOn_reversed {g gHat : Vec2 → ℝ} {Λ : Set Vec3}
    (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    IsRadiallyHolomorphicOn (reversedRadialPair g gHat).1 (reversedRadialPair g gHat).2 Λ := by
  obtain ⟨hΛ_open, hΛ_sc, hΛ_pos, hg_c1, hgHat_c1, hCR⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hG
  rw [isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn]
  refine ⟨hΛ_open, hΛ_sc, hΛ_pos, hgHat_c1.neg, hg_c1, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hCR p hp
  simp only [reversedRadialPair, partialDeriv_neg]
  exact ⟨by linarith, by linarith⟩

/-- Derivative of the reversed radially holomorphic function $\Theta = I G$ (Proposition 7,
`Bryukhov-arXiv-15Sep26-3D.tex` lines 1791–1813): when $G = g + I \hat{g}$ is radially holomorphic
on $\Lambda$, $\partial_{\mathrm{rad}}(I G)(x) = I(x)\,\partial_{\mathrm{rad}} G(x)$ for all
$x \in \Lambda$, its derivative components $(\Psi_0, \Psi_\rho) = (\partial_{x_0}(-\hat{g}),
\partial_{x_0} g)$ satisfy `IsMeridionalCRPairOn` on `meridianMap '' Λ`, and the conjugated
components $(\Psi_0, -\Psi_\rho)$ satisfy `IsMeridionalVel1PairOn` on `meridianMap '' Λ`. -/
theorem radialDerivOp_reversed {g gHat : Vec2 → ℝ} {Λ : Set Vec3}
    (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    let rev := reversedRadialPair g gHat
    let psi₀ : Vec2 → ℝ := partialDeriv 0 rev.1
    let psiRho : Vec2 → ℝ := partialDeriv 0 rev.2
    (∀ x ∈ Λ, radialDerivOp rev.1 rev.2 x = radialImagUnit x * radialDerivOp g gHat x) ∧
      IsMeridionalCRPairOn psi₀ psiRho (meridianMap '' Λ) ∧
      IsMeridionalVel1PairOn psi₀ (fun p ↦ -psiRho p) (meridianMap '' Λ) := by
  intro rev psi₀ psiRho
  have hRev : IsRadiallyHolomorphicOn rev.1 rev.2 Λ := isRadiallyHolomorphicOn_reversed hG
  obtain ⟨hrev_deriv, hrev_F⟩ := radialDerivOp_eq_partialDeriv0_and_isRadiallyHolomorphicOn hRev
  obtain ⟨hg_deriv, _⟩ := radialDerivOp_eq_partialDeriv0_and_isRadiallyHolomorphicOn hG
  have hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x := hG.2.2.1
  have hcr : IsMeridionalCRPairOn psi₀ psiRho (meridianMap '' Λ) :=
    ((isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn psi₀ psiRho Λ).mp hrev_F).2.2.2.2.2
  have hvel : IsMeridionalVel1PairOn psi₀ (fun p ↦ -psiRho p) (meridianMap '' Λ) := by
    rw [← isMeridionalCRPairOn_neg_iff]
    simpa only [neg_neg] using hcr
  refine ⟨fun x hx ↦ ?_, hcr, hvel⟩
  rw [hrev_deriv x hx, hg_deriv x hx, radialImagUnit_mul_radialQuatFunc (hΛ_pos x hx)]
  have hfn : partialDeriv 0 rev.1 = fun p ↦ -partialDeriv 0 gHat p := by
    funext p
    exact partialDeriv_neg 0 gHat p
  rw [hfn]
  rfl

/-- Streamline–equipotential orthogonality in the meridian half-plane: for a radially holomorphic
potential $G = g + I \hat{g}$, the gradients of $g$ and $\hat{g}$ in $\mathbb{R}^2$ are orthogonal
everywhere on $\mathrm{meridianMap}'' \Lambda$. -/
theorem meridional_streamlines_orthogonal_equipotentials
    {g gHat : Vec2 → ℝ} {Λ : Set Vec3} (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    ∀ p ∈ meridianMap '' Λ,
      ⟪gradient g p, gradient gHat p⟫ = 0 ∧
        (partialDeriv 0 g p ^ 2 + partialDeriv 1 g p ^ 2 = 0 ↔
          partialDeriv 0 g p = 0 ∧ partialDeriv 1 g p = 0) := by
  obtain ⟨_, _, _, _, _, hCR⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hG
  intro p hp
  obtain ⟨h1, h2⟩ := hCR p hp
  refine ⟨?_, ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (partialDeriv 0 g p)],
    by nlinarith [sq_nonneg (partialDeriv 1 g p)]⟩, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv]
  have h1' : partialDeriv 0 g p = partialDeriv 1 gHat p := sub_eq_zero.mp h1
  rw [h1', h2]
  ring

/-- Any real linear combination $c_1 G_1 + c_2 G_2$ (and in particular $c_1 G + c_2 I G$) of
radially holomorphic functions on $\Lambda$ is radially holomorphic on $\Lambda$, yields a radially
holomorphic derivative and GASPT potential, and satisfies $\mathbb{R}$-linearity of
$\partial_{\mathrm{rad}}$. -/
theorem isRadiallyHolomorphicOn_linear_superposition
    {g₁ gHat₁ g₂ gHat₂ : Vec2 → ℝ} {Λ : Set Vec3} (c₁ c₂ : ℝ)
    (h1 : IsRadiallyHolomorphicOn g₁ gHat₁ Λ) (h2 : IsRadiallyHolomorphicOn g₂ gHat₂ Λ) :
    let gSum : Vec2 → ℝ := fun p ↦ c₁ * g₁ p + c₂ * g₂ p
    let gHatSum : Vec2 → ℝ := fun p ↦ c₁ * gHat₁ p + c₂ * gHat₂ p
    IsRadiallyHolomorphicOn gSum gHatSum Λ ∧
      IsRadiallyHolomorphicDerivOn (u₀ := partialDeriv 0 gSum) (uRho := partialDeriv 0 gHatSum)
        (g := gSum) (gHat := gHatSum) Λ ∧
      IsRadiallyHolomorphicPotentialOn (g := gSum) (gHat := gHatSum)
        (V₀ := partialDeriv 0 gSum) (VRho := fun p ↦ -partialDeriv 0 gHatSum p) Λ ∧
      ∀ x ∈ Λ, radialQuatFunc gSum gHatSum x =
          (c₁ : Quaternion ℝ) * radialQuatFunc g₁ gHat₁ x +
            (c₂ : Quaternion ℝ) * radialQuatFunc g₂ gHat₂ x ∧
        radialDerivOp gSum gHatSum x =
          (c₁ : Quaternion ℝ) * radialDerivOp g₁ gHat₁ x +
            (c₂ : Quaternion ℝ) * radialDerivOp g₂ gHat₂ x := by
  intro gSum gHatSum
  obtain ⟨hΛ_open, hΛ_sc, hΛ_pos, hg1_c1, hgHat1_c1, hCR1⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g₁ gHat₁ Λ).mp h1
  obtain ⟨_, _, _, hg2_c1, hgHat2_c1, hCR2⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g₂ gHat₂ Λ).mp h2
  have hU : IsOpen (meridianMap '' Λ) := isOpen_image_vec2_cylRho hΛ_open hΛ_pos
  have pd_lin : ∀ (i : Fin 2) {f₁ f₂ : Vec2 → ℝ} {p : Vec2}, p ∈ meridianMap '' Λ →
      ContDiffOn ℝ 1 f₁ (meridianMap '' Λ) → ContDiffOn ℝ 1 f₂ (meridianMap '' Λ) →
      partialDeriv i (fun q ↦ c₁ * f₁ q + c₂ * f₂ q) p =
        c₁ * partialDeriv i f₁ p + c₂ * partialDeriv i f₂ p := fun i {_ _ _} hp hf1 hf2 ↦ by
    have d1 := (hf1.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have d2 := (hf2.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    rw [partialDeriv_add i (d1.const_mul c₁) (d2.const_mul c₂),
      partialDeriv_const_mul i c₁ d1, partialDeriv_const_mul i c₂ d2]
  have hSum : IsRadiallyHolomorphicOn gSum gHatSum Λ := by
    rw [isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn]
    refine ⟨hΛ_open, hΛ_sc, hΛ_pos,
      (contDiffOn_const.mul hg1_c1).add (contDiffOn_const.mul hg2_c1),
      (contDiffOn_const.mul hgHat1_c1).add (contDiffOn_const.mul hgHat2_c1), fun p hp ↦ ?_⟩
    obtain ⟨a1, b1⟩ := hCR1 p hp; obtain ⟨a2, b2⟩ := hCR2 p hp
    rw [pd_lin 0 hp hg1_c1 hg2_c1, pd_lin 1 hp hgHat1_c1 hgHat2_c1,
      pd_lin 1 hp hg1_c1 hg2_c1, pd_lin 0 hp hgHat1_c1 hgHat2_c1]
    exact ⟨by linear_combination c₁ * a1 + c₂ * a2, by linear_combination c₁ * b1 + c₂ * b2⟩
  obtain ⟨hderiv, hpot⟩ := isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn hSum
  refine ⟨hSum, hderiv, hpot, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [radialQuatFunc_def, radialQuatFunc_def, radialQuatFunc_def]
    dsimp only [gSum, gHatSum]
    ext <;> simp <;> ring
  · have hp_mem : meridianMap x ∈ meridianMap '' Λ := ⟨x, hx, rfl⟩
    simp only [radialDerivOp_def, radialDerivPair_def, radialQuatFunc_def]
    dsimp only [gSum, gHatSum]
    rw [show vec2 (x 0) (cylRho x) = meridianMap x from rfl,
      pd_lin 0 hp_mem hg1_c1 hg2_c1, pd_lin 1 hp_mem hgHat1_c1 hgHat2_c1,
      pd_lin 0 hp_mem hgHat1_c1 hgHat2_c1, pd_lin 1 hp_mem hg1_c1 hg2_c1]
    ext <;> simp [div_eq_mul_inv] <;> ring

/-- Corollary 8 (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1823–1830): any linear superposition
$c_1 G + c_2 (I G)$ of a radially holomorphic function $G = g + I \hat{g}$ and its reversed
function $I G = -\hat{g} + I g$ yields a radially holomorphic GASPT potential on $\Lambda$. -/
theorem isRadiallyHolomorphicPotentialOn_superposition_reversed
    {g gHat : Vec2 → ℝ} {Λ : Set Vec3} (c₁ c₂ : ℝ)
    (hG : IsRadiallyHolomorphicOn g gHat Λ) :
    let rev := reversedRadialPair g gHat
    let gSum : Vec2 → ℝ := fun p ↦ c₁ * g p + c₂ * rev.1 p
    let gHatSum : Vec2 → ℝ := fun p ↦ c₁ * gHat p + c₂ * rev.2 p
    IsRadiallyHolomorphicPotentialOn (g := gSum) (gHat := gHatSum)
      (V₀ := partialDeriv 0 gSum) (VRho := fun p ↦ -partialDeriv 0 gHatSum p) Λ :=
  (isRadiallyHolomorphicOn_linear_superposition c₁ c₂ hG
    (isRadiallyHolomorphicOn_reversed hG)).2.2.1

/-- Nonzero-velocity orthogonality of streamlines and equipotential lines
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1820–1822): at every point $x \in \Lambda$ where the
meridional velocity $\vec V(x)$ lifted from $(\partial_{x_0} g, \partial_\rho g)$ is nonzero, both
$\nabla g$ and $\nabla \hat{g}$ are nonzero on `meridianMap x` and mutually perpendicular. -/
theorem meridional_streamlines_orthogonal_equipotentials_nonzero
    {g gHat : Vec2 → ℝ} {Λ : Set Vec3} (hG : IsRadiallyHolomorphicOn g gHat Λ)
    {x : Vec3} (hx : x ∈ Λ)
    (hnonzero : meridional1Field3 (partialDeriv 0 g) (partialDeriv 1 g) x ≠ 0) :
    let p := meridianMap x
    gradient g p ≠ 0 ∧ gradient gHat p ≠ 0 ∧ ⟪gradient g p, gradient gHat p⟫ = 0 := by
  intro p
  obtain ⟨_, _, _, _, _, hCR⟩ :=
    (isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hG
  have hp : p ∈ meridianMap '' Λ := ⟨x, hx, rfl⟩
  obtain ⟨h1, h2⟩ := hCR p hp
  have hcr1 : partialDeriv 0 g p = partialDeriv 1 gHat p := sub_eq_zero.mp h1
  have hgrad_nz : partialDeriv 0 g p ≠ 0 ∨ partialDeriv 1 g p ≠ 0 := by
    by_contra! hc
    apply hnonzero
    apply ext_vec3
    · rw [meridional1Field3_apply_zero, ← meridianMap_def, show meridianMap x = p from rfl, hc.1]
      simp
    · rw [meridional1Field3_apply_one, ← meridianMap_def, show meridianMap x = p from rfl, hc.2,
        mul_zero]
      simp
    · rw [meridional1Field3_apply_two, ← meridianMap_def, show meridianMap x = p from rfl, hc.2,
        mul_zero]
      simp
  have hng : gradient g p ≠ 0 := fun h0 ↦ by
    rcases hgrad_nz with h | h
    · exact h (by rw [← gradient_apply_eq_partialDeriv, h0]; rfl)
    · exact h (by rw [← gradient_apply_eq_partialDeriv, h0]; rfl)
  have hngh : gradient gHat p ≠ 0 := fun h0 ↦ by
    rcases hgrad_nz with h | h
    · exact h (by rw [hcr1, ← gradient_apply_eq_partialDeriv, h0]; rfl)
    · exact h (by rw [h2, ← gradient_apply_eq_partialDeriv, h0]; simp)
  exact ⟨hng, hngh, (meridional_streamlines_orthogonal_equipotentials hG p hp).1⟩

private def reducedQuatCLM' : Vec3 →L[ℝ] Quaternion ℝ :=
  LinearMap.mkContinuous
    { toFun := reducedQuat
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }
    1 (fun x ↦ by change ‖reducedQuat x‖ ≤ 1 * ‖x‖; simp [norm_reducedQuat])

private def vec3OfQuatCLM' : Quaternion ℝ →L[ℝ] Vec3 :=
  LinearMap.mkContinuous
    { toFun := vec3OfQuat
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun c q ↦ by ext <;> simp }
    1 (fun q ↦ by
      change ‖vec3OfQuat q‖ ≤ 1 * ‖q‖
      have hle : ‖vec3OfQuat q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [norm_sq_vec3, sq (‖q‖), ← Quaternion.normSq_eq_norm_mul_self,
          ← Quaternion.inner_self, Quaternion.inner_def, re_mul_star_quat]
        simp only [vec3OfQuat_apply_zero, vec3OfQuat_apply_one, vec3OfQuat_apply_two]
        linarith [sq_nonneg q.imK]
      rw [one_mul]; nlinarith [norm_nonneg (vec3OfQuat q), norm_nonneg q])

/-- Reduced-quaternion ODE equivalence (`Petr-4`, `Bryukhov-arXiv-15Sep26-3D.tex` lines
1832–1842): for a meridional velocity pair $(V_0, V_\rho) = (u_0, -u_\rho)$, the reduced
quaternion of `meridional1Field3 V₀ VRho x` equals $\overline{F(x)} = V_0 + I V_\rho$, the
reduced-quaternion ODE $\frac{dx}{dt} = \overline{F(x)}$ is equivalent to $\dot{\gamma}(t) =
\vec V(\gamma(t))$, and the zero set of $\overline{F}$ on $\Lambda$ coincides with the
equilibria set of $\vec V$ in $\Lambda$. -/
theorem radialAntiHolomorphic_petr4_and_equilibria_eq (V₀ VRho : Vec2 → ℝ) (Λ : Set Vec3) :
    (∀ x : Vec3, reducedQuat (meridional1Field3 V₀ VRho x) = radialQuatFunc V₀ VRho x ∧
      radialQuatFunc V₀ VRho x = star (radialQuatFunc V₀ (fun p ↦ -VRho p) x)) ∧
    (∀ (γ : ℝ → Vec3) (t : ℝ),
      HasDerivAt (fun s ↦ reducedQuat (γ s)) (radialQuatFunc V₀ VRho (γ t)) t ↔
        HasDerivAt γ (meridional1Field3 V₀ VRho (γ t)) t) ∧
    {x ∈ Λ | radialQuatFunc V₀ VRho x = 0} =
      equilibriaSetOn (meridional1Field3 V₀ VRho) Λ := by
  have hq : ∀ x : Vec3, reducedQuat (meridional1Field3 V₀ VRho x) = radialQuatFunc V₀ VRho x :=
    fun x ↦ by
      rw [radialQuatFunc_def]
      ext <;> simp [mul_comm]
  have hstar : ∀ x : Vec3,
      radialQuatFunc V₀ VRho x = star (radialQuatFunc V₀ (fun p ↦ -VRho p) x) := fun x ↦ by
    rw [star_radialQuatFunc, radialQuatFunc_def]
    ext <;> simp
  refine ⟨fun x ↦ ⟨hq x, hstar x⟩, fun γ t ↦ ?_, ?_⟩
  · rw [← hq (γ t)]
    refine ⟨fun hd ↦ ?_, fun hv ↦ reducedQuatCLM'.hasFDerivAt.comp_hasDerivAt t hv⟩
    have hv := vec3OfQuatCLM'.hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun s ↦ vec3OfQuat (reducedQuat (γ s)))
      (vec3OfQuat (reducedQuat (meridional1Field3 V₀ VRho (γ t)))) t at hv
    simpa only [vec3OfQuat_reducedQuat] using hv
  · ext x
    simp only [Set.mem_ofPred_eq, mem_equilibriaSetOn_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [← hq x]
    have h0 : vec3OfQuat 0 = 0 := by ext <;> rfl
    exact ⟨fun h ↦ by simpa only [vec3OfQuat_reducedQuat, h0] using congr_arg vec3OfQuat h,
      fun h ↦ by rw [h]; ext <;> simp⟩

/-- Non-vacuity witness for Section 5 radially holomorphic predicates: on the convex open quadrant
$\Lambda = \{x \in \mathbb{R}^3 \mid x_1 > 0 \land x_2 > 0\}$, the quadratic radial power
$G(x) = x^2$ is nonzero at $(1, 1, 1)$ with nonzero radial derivative $2 x$, and witnesses
`IsRadiallyHolomorphicOn`, `IsRadiallyAntiHolomorphicOn`, `IsMeridionalCRPairOn`,
`IsMeridionalVel1PairOn`, `IsRadiallyHolomorphicPrimitiveOn`, `IsRadiallyHolomorphicDerivOn`,
and `IsRadiallyHolomorphicPotentialOn`. -/
theorem radiallyHolomorphic_nonvacuity_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
    let g : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 2).re
    let gHat : Vec2 → ℝ := fun q ↦ (((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 2).im
    Λ.Nonempty ∧
      radialQuatFunc g gHat (vec3 1 1 1) ≠ 0 ∧
      radialDerivOp g gHat (vec3 1 1 1) ≠ 0 ∧
      IsRadiallyHolomorphicOn g gHat Λ ∧
      IsRadiallyAntiHolomorphicOn g (fun p ↦ -gHat p) Λ ∧
      IsMeridionalCRPairOn g gHat (meridianMap '' Λ) ∧
      IsMeridionalVel1PairOn (partialDeriv 0 g) (fun p ↦ -partialDeriv 0 gHat p)
        (meridianMap '' Λ) ∧
      IsRadiallyHolomorphicPrimitiveOn (g := g) (gHat := gHat)
        (u₀ := partialDeriv 0 g) (uRho := partialDeriv 0 gHat) Λ ∧
      IsRadiallyHolomorphicDerivOn (u₀ := partialDeriv 0 g) (uRho := partialDeriv 0 gHat)
        (g := g) (gHat := gHat) Λ ∧
      IsRadiallyHolomorphicPotentialOn (g := g) (gHat := gHat)
        (V₀ := partialDeriv 0 g) (VRho := fun p ↦ -partialDeriv 0 gHat p) Λ := by
  intro Λ g gHat
  have hopen : IsOpen Λ :=
    (isOpen_lt continuous_const (coordCLM3 1).continuous).inter
      (isOpen_lt continuous_const (coordCLM3 2).continuous)
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hne : Λ.Nonempty := ⟨vec3 1 1 1, by simp [Λ]⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl hx.1.ne')
  obtain ⟨hhol, hpow⟩ := (elementary_radial_holomorphic_and_derivs hopen hsc hρ).1 2
  have hx0 : vec3 1 1 1 ∈ Λ := by simp [Λ]
  obtain ⟨hq_eq, hder_eq⟩ := hpow (vec3 1 1 1) hx0
  have hq_ne : radialQuatFunc g gHat (vec3 1 1 1) ≠ 0 := fun h0 ↦ by
    have hre : (radialQuatFunc g gHat (vec3 1 1 1)).re = 0 := by rw [h0]; rfl
    rw [hq_eq, radialPow, reducedQuat_sq_eq, reducedQuat_re] at hre
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hre
    norm_num at hre
  have hder_ne : radialDerivOp g gHat (vec3 1 1 1) ≠ 0 := fun h0 ↦ by
    have hre : (radialDerivOp g gHat (vec3 1 1 1)).re = 0 := by rw [h0]; rfl
    rw [hder_eq, radialPow, pow_one,
      show ((2 : ℕ) : Quaternion ℝ) = ((2 : ℝ) : Quaternion ℝ) by norm_cast] at hre
    have h2 : ((2 : ℝ) : Quaternion ℝ) * reducedQuat (vec3 1 1 1) =
        reducedQuat (vec3 2 2 2) := by
      ext <;> simp [reducedQuat_def]
    rw [h2, reducedQuat_re, vec3_apply_zero] at hre
    norm_num at hre
  have hanti : IsRadiallyAntiHolomorphicOn g (fun p ↦ -gHat p) Λ :=
    (isRadiallyAntiHolomorphicOn_neg_iff g gHat Λ).mpr hhol
  have hcr : IsMeridionalCRPairOn g gHat (meridianMap '' Λ) :=
    ((isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn g gHat Λ).mp hhol).2.2.2.2.2
  obtain ⟨hder, hpot⟩ := isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn hhol
  exact ⟨hne, hq_ne, hder_ne, hhol, hanti, hcr, hpot.2, hder, hder, hpot⟩

end Papers.arxiv_2412_19536
