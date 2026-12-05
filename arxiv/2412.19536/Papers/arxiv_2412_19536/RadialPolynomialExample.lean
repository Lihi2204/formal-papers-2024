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
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quartic Radially Holomorphic Polynomial Potential (Section 5, Example 3)

Section 5, Example 3 of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"*
(`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` L2013–2108), under standard Lean axioms:

* Complex/quaternionic model & algebra: `quarticComplex`, `quarticDerivComplex`,
  `quarticPotPair`, `quarticPotQuat`, `quarticDerivQuat`, `quarticAntiQuat`, `quarticVelPair`,
  `quarticVel`, `quarticQuat_eq_reducedQuat`.
* Radial holomorphicity, GASPT/harmonic pullback, `Petr-4`, `V_0-3`:
  `quartic_isRadiallyHolomorphic_and_potential`, `quartic_petr4_iff`, `quarticVel_reduced_ratios`,
  `quarticVel_streamline_reduced_dx0`.
* Zero sets & branch/sign refutations (`L2075–2089`): `quarticVel_eq_zero_iff_polyn4`,
  `quarticVel_eq_zero_iff_closed_form`, `quarticVel_eq_zero_iff_mu2_zero`,
  `not_quartic_minus_branch_real_sol`, `not_quartic_squared_eqs_suff_zero` (squaring
  $2 x_0 \sqrt{x_0^2 + \mu_2} = \mu_1$ introduces an impossible minus branch and drops $x_0 > 0$).
* Partials, eigenvalues, degeneracy, witness: `quarticVelPair_partials`, `quarticEig0`,
  `quarticEig1`, `quarticEig2`, `quarticVel_jacobian_eigenvalues_and_degenerate_iff`,
  `quartic_nonvacuity_witness`.
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Quaternion Topology

namespace Papers.arxiv_2412_19536

private def coord2CLM'' (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def coord3CLM'' (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma quat_coe_mul_comm (r : ℝ) (q : Quaternion ℝ) :
    (r : Quaternion ℝ) * q = q * (r : Quaternion ℝ) := Algebra.commutes r q

private theorem radialComplexZ_def' (x : Vec3) :
    radialComplexZ x = (x 0 : ℂ) + (cylRho x : ℂ) * Complex.I := by rfl

private theorem embedComplexToQuat_radialComplexZ' {x : Vec3} (hx : 0 < cylRho x) :
    embedComplexToQuat x (radialComplexZ x) = reducedQuat x := by
  rw [reducedQuat_eq_re_add_radialImagUnit hx, radialComplexZ_def', embedComplexToQuat_add,
    embedComplexToQuat_ofReal, embedComplexToQuat_mul hx, embedComplexToQuat_ofReal,
    embedComplexToQuat_I, quat_coe_mul_comm]

private theorem star_embedComplexToQuat (x : Vec3) (z : ℂ) :
    star (embedComplexToQuat x z) = embedComplexToQuat x (star z) := by
  rw [embedComplexToQuat_def, embedComplexToQuat_def, star_add, Quaternion.star_coe, star_mul,
    Quaternion.star_coe, star_radialImagUnit, RCLike.star_def, Complex.conj_re, Complex.conj_im,
    Quaternion.coe_neg, mul_neg, quat_coe_mul_comm, ← mul_neg]

/-! ### 1. Quartic Polynomial Definitions and Algebraic Identifications -/

/-- Complex quartic polynomial $z \mapsto \frac{i}{4} z^4 + \frac{\mu_1 + i \mu_2}{2} z^2$. -/
def quarticComplex (μ₁ μ₂ : ℝ) (z : ℂ) : ℂ :=
  (Complex.I / 4) * z ^ 4 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) / 2 * z ^ 2

/-- Unfolding lemma for `quarticComplex`. -/
theorem quarticComplex_def (μ₁ μ₂ : ℝ) (z : ℂ) : quarticComplex μ₁ μ₂ z =
    (Complex.I / 4) * z ^ 4 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) / 2 * z ^ 2 := by rfl

/-- Complex derivative $z \mapsto i z^3 + (\mu_1 + i \mu_2) z$. -/
def quarticDerivComplex (μ₁ μ₂ : ℝ) (z : ℂ) : ℂ :=
  Complex.I * z ^ 3 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) * z

/-- Unfolding lemma for `quarticDerivComplex`. -/
theorem quarticDerivComplex_def (μ₁ μ₂ : ℝ) (z : ℂ) : quarticDerivComplex μ₁ μ₂ z =
    Complex.I * z ^ 3 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) * z := by rfl

/-- Meridian potential pair $(g, \hat{g})$
(`Bryukhov-arXiv-15Sep26-3D.tex` L2023, `gasp-polyn-4`). -/
def quarticPotPair (μ₁ μ₂ : ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun q ↦ (-q 0 ^ 3 * q 1 + q 0 * q 1 ^ 3) + (μ₁ / 2) * (q 0 ^ 2 - q 1 ^ 2) - μ₂ * q 0 * q 1,
   fun q ↦ (q 0 ^ 4 - 6 * q 0 ^ 2 * q 1 ^ 2 + q 1 ^ 4) / 4 +
     μ₁ * q 0 * q 1 + (μ₂ / 2) * (q 0 ^ 2 - q 1 ^ 2))

/-- Unfolding lemma for `quarticPotPair`. -/
theorem quarticPotPair_def (μ₁ μ₂ : ℝ) : quarticPotPair μ₁ μ₂ =
    (fun q ↦ (-q 0 ^ 3 * q 1 + q 0 * q 1 ^ 3) + (μ₁ / 2) * (q 0 ^ 2 - q 1 ^ 2) - μ₂ * q 0 * q 1,
     fun q ↦ (q 0 ^ 4 - 6 * q 0 ^ 2 * q 1 ^ 2 + q 1 ^ 4) / 4 +
       μ₁ * q 0 * q 1 + (μ₂ / 2) * (q 0 ^ 2 - q 1 ^ 2)) := by rfl

@[simp, grind =]
theorem quarticPotPair_fst_apply (μ₁ μ₂ : ℝ) (q : Vec2) : (quarticPotPair μ₁ μ₂).1 q =
    (-q 0 ^ 3 * q 1 + q 0 * q 1 ^ 3) + (μ₁ / 2) * (q 0 ^ 2 - q 1 ^ 2) - μ₂ * q 0 * q 1 := by rfl

@[simp, grind =]
theorem quarticPotPair_snd_apply (μ₁ μ₂ : ℝ) (q : Vec2) : (quarticPotPair μ₁ μ₂).2 q =
    (q 0 ^ 4 - 6 * q 0 ^ 2 * q 1 ^ 2 + q 1 ^ 4) / 4 +
      μ₁ * q 0 * q 1 + (μ₂ / 2) * (q 0 ^ 2 - q 1 ^ 2) := by rfl

/-- Reduced-quaternion quartic potential $G(x) = g + I \hat{g}$. -/
def quarticPotQuat (μ₁ μ₂ : ℝ) (x : Vec3) : Quaternion ℝ :=
  radialQuatFunc (quarticPotPair μ₁ μ₂).1 (quarticPotPair μ₁ μ₂).2 x

/-- Unfolding lemma for `quarticPotQuat`. -/
theorem quarticPotQuat_def (μ₁ μ₂ : ℝ) (x : Vec3) : quarticPotQuat μ₁ μ₂ x =
    radialQuatFunc (quarticPotPair μ₁ μ₂).1 (quarticPotPair μ₁ μ₂).2 x := by rfl

/-- Reduced-quaternion derivative $F(x) = I x^3 + a_1 x$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2029). -/
def quarticDerivQuat (μ₁ μ₂ : ℝ) (x : Vec3) : Quaternion ℝ :=
  embedComplexToQuat x (quarticDerivComplex μ₁ μ₂ (radialComplexZ x))

/-- Unfolding lemma for `quarticDerivQuat`. -/
theorem quarticDerivQuat_def (μ₁ μ₂ : ℝ) (x : Vec3) : quarticDerivQuat μ₁ μ₂ x =
    embedComplexToQuat x (quarticDerivComplex μ₁ μ₂ (radialComplexZ x)) := by rfl

/-- Conjugate quaternion $\overline{F(x)} = -I \overline{x}^3 + \overline{a_1} \overline{x} =
V_0 + I V_\rho$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2032, L2047–2048). -/
def quarticAntiQuat (μ₁ μ₂ : ℝ) (x : Vec3) : Quaternion ℝ := star (quarticDerivQuat μ₁ μ₂ x)

/-- Unfolding lemma for `quarticAntiQuat`. -/
theorem quarticAntiQuat_def (μ₁ μ₂ : ℝ) (x : Vec3) :
    quarticAntiQuat μ₁ μ₂ x = star (quarticDerivQuat μ₁ μ₂ x) := by rfl

/-- Meridian velocity pair $(V_0, V_\rho)$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2039–2040). -/
def quarticVelPair (μ₁ μ₂ : ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun q ↦ -3 * q 0 ^ 2 * q 1 + q 1 ^ 3 + μ₁ * q 0 - μ₂ * q 1,
   fun q ↦ -q 0 ^ 3 + 3 * q 0 * q 1 ^ 2 - μ₁ * q 1 - μ₂ * q 0)

/-- Unfolding lemma for `quarticVelPair`. -/
theorem quarticVelPair_def (μ₁ μ₂ : ℝ) : quarticVelPair μ₁ μ₂ =
    (fun q ↦ -3 * q 0 ^ 2 * q 1 + q 1 ^ 3 + μ₁ * q 0 - μ₂ * q 1,
     fun q ↦ -q 0 ^ 3 + 3 * q 0 * q 1 ^ 2 - μ₁ * q 1 - μ₂ * q 0) := by rfl

@[simp, grind =]
theorem quarticVelPair_fst_apply (μ₁ μ₂ : ℝ) (q : Vec2) :
    (quarticVelPair μ₁ μ₂).1 q = -3 * q 0 ^ 2 * q 1 + q 1 ^ 3 + μ₁ * q 0 - μ₂ * q 1 := by rfl

@[simp, grind =]
theorem quarticVelPair_snd_apply (μ₁ μ₂ : ℝ) (q : Vec2) :
    (quarticVelPair μ₁ μ₂).2 q = -q 0 ^ 3 + 3 * q 0 * q 1 ^ 2 - μ₁ * q 1 - μ₂ * q 0 := by rfl

/-- Three-dimensional meridional velocity field $\vec V$ of the quartic model. -/
def quarticVel (μ₁ μ₂ : ℝ) (x : Vec3) : Vec3 :=
  meridional1Field3 (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2 x

/-- Unfolding lemma for `quarticVel`. -/
theorem quarticVel_def (μ₁ μ₂ : ℝ) (x : Vec3) : quarticVel μ₁ μ₂ x =
    meridional1Field3 (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2 x := by rfl

private theorem quarticComplex_re_im (μ₁ μ₂ : ℝ) (q : Vec2) :
    (quarticComplex μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re = (quarticPotPair μ₁ μ₂).1 q ∧
    (quarticComplex μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im = (quarticPotPair μ₁ μ₂).2 q := by
  rw [quarticComplex_def, quarticPotPair_fst_apply, quarticPotPair_snd_apply]
  exact ⟨by simp [Complex.add_re, Complex.mul_re, pow_succ]; ring,
    by simp [Complex.add_im, Complex.mul_im, pow_succ]; ring⟩

private theorem quarticDerivComplex_re_im (μ₁ μ₂ : ℝ) (q : Vec2) :
    (quarticDerivComplex μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).re =
      (quarticVelPair μ₁ μ₂).1 q ∧
    (quarticDerivComplex μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)).im =
      -(quarticVelPair μ₁ μ₂).2 q := by
  rw [quarticDerivComplex_def, quarticVelPair_fst_apply, quarticVelPair_snd_apply]
  exact ⟨by simp [Complex.add_re, Complex.mul_re, pow_succ]; ring,
    by simp [Complex.add_im, Complex.mul_im, pow_succ]; ring⟩

/-- Literal reduced-quaternion algebraic identifications on $\rho(x) > 0$
(`Bryukhov-arXiv-15Sep26-3D.tex` L2017, L2029, L2032, L2047–2048). -/
theorem quarticQuat_eq_reducedQuat (μ₁ μ₂ : ℝ) {x : Vec3} (hx : 0 < cylRho x) :
    let qx := reducedQuat x; let I := radialImagUnit x; let q := vec2 (x 0) (cylRho x)
    let a₁ : Quaternion ℝ := (μ₁ : Quaternion ℝ) + I * (μ₂ : Quaternion ℝ)
    quarticPotQuat μ₁ μ₂ x =
        (I / (4 : Quaternion ℝ)) * qx ^ 4 + (a₁ / (2 : Quaternion ℝ)) * qx ^ 2 ∧
      quarticDerivQuat μ₁ μ₂ x = I * qx ^ 3 + a₁ * qx ∧
      quarticAntiQuat μ₁ μ₂ x = -I * (star qx) ^ 3 + star a₁ * star qx ∧
      quarticAntiQuat μ₁ μ₂ x = ((quarticVelPair μ₁ μ₂).1 q : Quaternion ℝ) +
        I * ((quarticVelPair μ₁ μ₂).2 q : Quaternion ℝ) ∧
      quarticVel μ₁ μ₂ x = vec3OfQuat (quarticAntiQuat μ₁ μ₂ x) := by
  intro qx I q a₁
  have hz_eq : radialComplexZ x = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
    rw [radialComplexZ_def', vec2_apply_zero, vec2_apply_one]
  have ha1_emb : embedComplexToQuat x ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) = a₁ := by
    rw [embedComplexToQuat_add, embedComplexToQuat_ofReal, embedComplexToQuat_mul hx,
      embedComplexToQuat_I, embedComplexToQuat_ofReal]
  have hfour : embedComplexToQuat x (Complex.I / 4) = I / (4 : Quaternion ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, embedComplexToQuat_mul hx, embedComplexToQuat_I,
      show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, embedComplexToQuat_ofReal,
      show ((4⁻¹ : ℝ) : Quaternion ℝ) = (4 : Quaternion ℝ)⁻¹ by rw [Quaternion.coe_inv]; congr 1]
  have ha1_half : embedComplexToQuat x (((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) / 2) =
      a₁ / (2 : Quaternion ℝ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, embedComplexToQuat_mul hx, ha1_emb,
      show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, embedComplexToQuat_ofReal,
      show ((2⁻¹ : ℝ) : Quaternion ℝ) = (2 : Quaternion ℝ)⁻¹ by rw [Quaternion.coe_inv]; congr 1]
  have hG : quarticPotQuat μ₁ μ₂ x =
      (I / (4 : Quaternion ℝ)) * qx ^ 4 + (a₁ / (2 : Quaternion ℝ)) * qx ^ 2 := by
    rw [show quarticPotQuat μ₁ μ₂ x = embedComplexToQuat x (quarticComplex μ₁ μ₂ (radialComplexZ x))
        from by rw [quarticPotQuat_def, radialQuatFunc_def, embedComplexToQuat_def, hz_eq,
          (quarticComplex_re_im μ₁ μ₂ q).1, (quarticComplex_re_im μ₁ μ₂ q).2],
      quarticComplex_def, embedComplexToQuat_add, embedComplexToQuat_mul hx,
      embedComplexToQuat_mul hx, hfour, ha1_half, embedComplexToQuat_pow hx,
      embedComplexToQuat_pow hx, embedComplexToQuat_radialComplexZ' hx]
  have hF : quarticDerivQuat μ₁ μ₂ x = I * qx ^ 3 + a₁ * qx := by
    rw [quarticDerivQuat_def, quarticDerivComplex_def, embedComplexToQuat_add,
      embedComplexToQuat_mul hx, embedComplexToQuat_mul hx, embedComplexToQuat_I, ha1_emb,
      embedComplexToQuat_pow hx, embedComplexToQuat_radialComplexZ' hx]
  have hcomm (a b : ℂ) : embedComplexToQuat x a * embedComplexToQuat x b =
      embedComplexToQuat x b * embedComplexToQuat x a := by
    rw [← embedComplexToQuat_mul hx, ← embedComplexToQuat_mul hx, mul_comm]
  have hanti1 : quarticAntiQuat μ₁ μ₂ x = -I * (star qx) ^ 3 + star a₁ * star qx := by
    rw [quarticAntiQuat_def, hF, star_add, star_mul, star_mul, star_pow, star_radialImagUnit,
      show star qx = embedComplexToQuat x (star (radialComplexZ x)) from by
        dsimp only [qx]; rw [← embedComplexToQuat_radialComplexZ' hx, star_embedComplexToQuat],
      show star a₁ = embedComplexToQuat x (star ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))) from by
        rw [← ha1_emb, star_embedComplexToQuat],
      show embedComplexToQuat x (star (radialComplexZ x)) ^ 3 * (-I) =
          -I * embedComplexToQuat x (star (radialComplexZ x)) ^ 3 from by
        rw [mul_neg, neg_mul]; congr 1; dsimp only [I]
        rw [← embedComplexToQuat_pow hx, ← embedComplexToQuat_I, hcomm, embedComplexToQuat_I,
          embedComplexToQuat_pow hx], hcomm]
  have hanti2 : quarticAntiQuat μ₁ μ₂ x = ((quarticVelPair μ₁ μ₂).1 q : Quaternion ℝ) +
      I * ((quarticVelPair μ₁ μ₂).2 q : Quaternion ℝ) := by
    rw [quarticAntiQuat_def, quarticDerivQuat_def, star_embedComplexToQuat, embedComplexToQuat_def]
    simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im, hz_eq,
      (quarticDerivComplex_re_im μ₁ μ₂ q).1, (quarticDerivComplex_re_im μ₁ μ₂ q).2, neg_neg]; rfl
  refine ⟨hG, hF, hanti1, hanti2, ?_⟩
  rw [hanti2, quarticVel_def]; apply ext_vec3
  · rw [meridional1Field3_apply_zero, vec3OfQuat_apply_zero, Quaternion.re_add, Quaternion.re_coe,
      Quaternion.re_mul, radialImagUnit_re, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe]; ring
  · rw [meridional1Field3_apply_one, vec3OfQuat_apply_one, Quaternion.imI_add, Quaternion.imI_coe,
      Quaternion.imI_mul, radialImagUnit_re, radialImagUnit_imI, radialImagUnit_imJ,
      radialImagUnit_imK, Quaternion.re_coe, Quaternion.imJ_coe, Quaternion.imK_coe]; ring
  · rw [meridional1Field3_apply_two, vec3OfQuat_apply_two, Quaternion.imJ_add, Quaternion.imJ_coe,
      Quaternion.imJ_mul, radialImagUnit_re, radialImagUnit_imI, radialImagUnit_imJ,
      radialImagUnit_imK, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imK_coe]; ring

/-! ### 2. Radial Holomorphicity, GASPT Potential, Harmonic Pullback, and Meridional Fields -/

private theorem quarticComplex_hasDerivAt (μ₁ μ₂ : ℝ) (z : ℂ) :
    HasDerivAt (quarticComplex μ₁ μ₂) (quarticDerivComplex μ₁ μ₂ z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (Complex.I / 4) * w ^ 4) (Complex.I * z ^ 3) z :=
    ((hasDerivAt_pow 4 z).const_mul (Complex.I / 4)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ ↦ (((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) / 2) * w ^ 2)
      (((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) * z) z :=
    ((hasDerivAt_pow 2 z).const_mul (((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) / 2)).congr_deriv
      (by ring)
  exact (h1.add h2).congr_deriv (by rw [quarticDerivComplex_def])

private theorem quarticDerivComplex_hasDerivAt (μ₁ μ₂ : ℝ) (z : ℂ) :
    HasDerivAt (quarticDerivComplex μ₁ μ₂)
      (3 * Complex.I * z ^ 2 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w ^ 3) (3 * Complex.I * z ^ 2) z :=
    ((hasDerivAt_pow 3 z).const_mul Complex.I).congr_deriv (by ring)
  have h2 : HasDerivAt (fun w : ℂ ↦ ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) * w)
      ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))
  exact h1.add h2

private lemma quarticPotPair_contDiff_and_partials (μ₁ μ₂ : ℝ) :
    ContDiff ℝ 2 (quarticPotPair μ₁ μ₂).1 ∧ ContDiff ℝ 2 (quarticPotPair μ₁ μ₂).2 ∧
    ContDiff ℝ 1 (quarticVelPair μ₁ μ₂).1 ∧ ContDiff ℝ 1 (quarticVelPair μ₁ μ₂).2 ∧
    (∀ q : Vec2, partialDeriv 0 (quarticPotPair μ₁ μ₂).1 q = (quarticVelPair μ₁ μ₂).1 q ∧
      partialDeriv 1 (quarticPotPair μ₁ μ₂).1 q = (quarticVelPair μ₁ μ₂).2 q ∧
      partialDeriv 0 (quarticPotPair μ₁ μ₂).2 q = -(quarticVelPair μ₁ μ₂).2 q ∧
      partialDeriv 1 (quarticPotPair μ₁ μ₂).2 q = (quarticVelPair μ₁ μ₂).1 q) := by
  let f0 := coord2CLM'' 0; let f1 := coord2CLM'' 1
  have c0 : ContDiff ℝ 2 f0 := f0.contDiff; have c1 : ContDiff ℝ 2 f1 := f1.contDiff
  have c0' : ContDiff ℝ 1 f0 := c0.of_le (by norm_num); have c1' : ContDiff ℝ 1 f1 :=
    c1.of_le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, fun q ↦ ?_⟩
  · rw [show (quarticPotPair μ₁ μ₂).1 = fun q ↦ (-f0 q ^ 3 * f1 q + f0 q * f1 q ^ 3) +
        (μ₁ / 2) * (f0 q ^ 2 - f1 q ^ 2) - μ₂ * f0 q * f1 q from
      funext fun q ↦ quarticPotPair_fst_apply μ₁ μ₂ q]
    exact ((((c0.pow 3).neg.mul c1).add (c0.mul (c1.pow 3))).add
      (contDiff_const.mul ((c0.pow 2).sub (c1.pow 2)))).sub ((contDiff_const.mul c0).mul c1)
  · rw [show (quarticPotPair μ₁ μ₂).2 = fun q ↦ (f0 q ^ 4 - 6 * f0 q ^ 2 * f1 q ^ 2 +
        f1 q ^ 4) / 4 + μ₁ * f0 q * f1 q + (μ₂ / 2) * (f0 q ^ 2 - f1 q ^ 2) from
      funext fun q ↦ quarticPotPair_snd_apply μ₁ μ₂ q]
    exact (((((c0.pow 4).sub ((contDiff_const.mul (c0.pow 2)).mul (c1.pow 2))).add
      (c1.pow 4)).div_const 4).add ((contDiff_const.mul c0).mul c1)).add
      (contDiff_const.mul ((c0.pow 2).sub (c1.pow 2)))
  · rw [show (quarticVelPair μ₁ μ₂).1 = fun q ↦ -3 * f0 q ^ 2 * f1 q + f1 q ^ 3 +
        μ₁ * f0 q - μ₂ * f1 q from funext fun q ↦ quarticVelPair_fst_apply μ₁ μ₂ q]
    exact ((((contDiff_const.mul (c0'.pow 2)).mul c1').add (c1'.pow 3)).add
      (contDiff_const.mul c0')).sub (contDiff_const.mul c1')
  · rw [show (quarticVelPair μ₁ μ₂).2 = fun q ↦ -f0 q ^ 3 + 3 * f0 q * f1 q ^ 2 -
        μ₁ * f1 q - μ₂ * f0 q from funext fun q ↦ quarticVelPair_snd_apply μ₁ μ₂ q]
    exact (((c0'.pow 3).neg.add ((contDiff_const.mul c0').mul (c1'.pow 2))).sub
      (contDiff_const.mul c1')).sub (contDiff_const.mul c0')
  · have hdiff := quarticComplex_hasDerivAt μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)
    have hcomp := complexHolomorphic_radialQuat_and_deriv (quarticComplex μ₁ μ₂)
      hdiff.differentiableAt
    rw [show (fun r : Vec2 ↦ (quarticComplex μ₁ μ₂ ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I)).re) =
        (quarticPotPair μ₁ μ₂).1 from funext fun r ↦ (quarticComplex_re_im μ₁ μ₂ r).1,
      show (fun r : Vec2 ↦ (quarticComplex μ₁ μ₂ ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I)).im) =
        (quarticPotPair μ₁ μ₂).2 from funext fun r ↦ (quarticComplex_re_im μ₁ μ₂ r).2,
      hdiff.deriv, (quarticDerivComplex_re_im μ₁ μ₂ q).1,
      (quarticDerivComplex_re_im μ₁ μ₂ q).2, neg_neg] at hcomp; exact hcomp.2.1

/-- Exact meridian partial derivatives (`Bryukhov-arXiv-15Sep26-3D.tex` L2092–2093) and
`IsMeridionalVel1PairOn` on `{q : Vec2 | 0 < q 1}`. -/
theorem quarticVelPair_partials (μ₁ μ₂ : ℝ) :
    (∀ q : Vec2, partialDeriv 0 (quarticVelPair μ₁ μ₂).1 q = -6 * q 0 * q 1 + μ₁ ∧
      partialDeriv 1 (quarticVelPair μ₁ μ₂).1 q = -3 * q 0 ^ 2 + 3 * q 1 ^ 2 - μ₂ ∧
      partialDeriv 0 (quarticVelPair μ₁ μ₂).2 q = -3 * q 0 ^ 2 + 3 * q 1 ^ 2 - μ₂ ∧
      partialDeriv 1 (quarticVelPair μ₁ μ₂).2 q = 6 * q 0 * q 1 - μ₁) ∧
    IsMeridionalVel1PairOn (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2
      {q : Vec2 | 0 < q 1} := by
  have hders (q : Vec2) : partialDeriv 0 (quarticVelPair μ₁ μ₂).1 q = -6 * q 0 * q 1 + μ₁ ∧
      partialDeriv 1 (quarticVelPair μ₁ μ₂).1 q = -3 * q 0 ^ 2 + 3 * q 1 ^ 2 - μ₂ ∧
      partialDeriv 0 (quarticVelPair μ₁ μ₂).2 q = -3 * q 0 ^ 2 + 3 * q 1 ^ 2 - μ₂ ∧
      partialDeriv 1 (quarticVelPair μ₁ μ₂).2 q = 6 * q 0 * q 1 - μ₁ := by
    have hdiff := quarticDerivComplex_hasDerivAt μ₁ μ₂ ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I)
    have hcomp := complexHolomorphic_radialQuat_and_deriv (quarticDerivComplex μ₁ μ₂)
      hdiff.differentiableAt
    rw [show (fun r : Vec2 ↦
        (quarticDerivComplex μ₁ μ₂ ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I)).re) =
        (quarticVelPair μ₁ μ₂).1 from funext fun r ↦ (quarticDerivComplex_re_im μ₁ μ₂ r).1,
      show (fun r : Vec2 ↦
        (quarticDerivComplex μ₁ μ₂ ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I)).im) =
        fun r ↦ -(quarticVelPair μ₁ μ₂).2 r from
        funext fun r ↦ (quarticDerivComplex_re_im μ₁ μ₂ r).2, hdiff.deriv] at hcomp
    obtain ⟨hd0v0, hd1v0, hd0neg, hd1neg⟩ := hcomp.2.1; rw [partialDeriv_neg] at hd0neg hd1neg
    have hre' : (3 * Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 2 +
        ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))).re = -6 * q 0 * q 1 + μ₁ := by
      simp [Complex.add_re, Complex.mul_re, pow_succ]; ring
    have him' : (3 * Complex.I * ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I) ^ 2 +
        ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))).im = 3 * q 0 ^ 2 - 3 * q 1 ^ 2 + μ₂ := by
      simp [Complex.add_im, Complex.mul_im, pow_succ]; ring
    rw [hre'] at hd0v0 hd1neg; rw [him'] at hd1v0 hd0neg
    exact ⟨hd0v0, by linarith, by linarith, by linarith⟩
  refine ⟨hders, fun q _ ↦ ?_⟩
  obtain ⟨h00, h01, h10, h11⟩ := hders q; rw [h00, h01, h10, h11]; exact ⟨by ring, rfl⟩

private lemma pullback_quartic_gradient (μ₁ μ₂ : ℝ) {x : Vec3} (hx : 0 < cylRho x)
    (hg_cd : ContDiff ℝ 2 (quarticPotPair μ₁ μ₂).1)
    (hders : partialDeriv 0 (quarticPotPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) =
        (quarticVelPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) ∧
      partialDeriv 1 (quarticPotPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) =
        (quarticVelPair μ₁ μ₂).2 (vec2 (x 0) (cylRho x))) :
    gradient (pullbackCyl (quarticPotPair μ₁ μ₂).1) x = quarticVel μ₁ μ₂ x := by
  have hc1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x := (coord3CLM'' 1).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coord3CLM'' 2).differentiableAt
  have hpoly_d : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2) x :=
    (hc1.fun_pow 2).add (hc2.fun_pow 2)
  have hs := Real.hasDerivAt_sqrt (x := x 1 ^ 2 + x 2 ^ 2)
    (by rw [← cylRho_sq]; exact (sq_pos_of_pos hx).ne')
  have hρ_d : DifferentiableAt ℝ cylRho x := hs.differentiableAt.comp x hpoly_d
  have hp_sq (j i : Fin 3) :
      partialDeriv i (fun y : Vec3 ↦ y j ^ 2) x = if j = i then 2 * x j else 0 := by
    have hcj : DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x := (coord3CLM'' j).differentiableAt
    rw [show (fun y : Vec3 ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun _ ↦ sq _,
      partialDeriv_mul i hcj hcj, partialDeriv_coord]; split_ifs <;> ring
  have hp_ρ (i : Fin 3) : partialDeriv i cylRho x = ((if (1 : Fin 3) = i then 2 * x 1 else 0) +
      (if (2 : Fin 3) = i then 2 * x 2 else 0)) / (2 * cylRho x) := by
    change partialDeriv i (fun y : Vec3 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) x = _
    rw [partialDeriv_comp_real (n := 3) i hs.differentiableAt hpoly_d, hs.deriv, ← cylRho_def,
      partialDeriv_add i (hc1.fun_pow 2) (hc2.fun_pow 2), hp_sq 1 i, hp_sq 2 i]; ring
  have hmap_fd : HasFDerivAt (fun y : Vec3 ↦ vec2 (y 0) (cylRho y))
      (((coord3CLM'' 0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
        ((fderiv ℝ cylRho x).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) x := by
    refine (((coord3CLM'' 0).hasFDerivAt (x := x)).smul_const _ |>.add
      (hρ_d.hasFDerivAt.smul_const _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ ?_)
    apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, coord3CLM'', EuclideanSpace.proj]
  have hcomp := ((hg_cd.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0))
    (vec2 (x 0) (cylRho x))).hasFDerivAt.comp x hmap_fd
  have hpd (i : Fin 3) : partialDeriv i (pullbackCyl (quarticPotPair μ₁ μ₂).1) x =
      partialDeriv 0 (quarticPotPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) * (if i = 0 then 1 else 0) +
        partialDeriv 1 (quarticPotPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) *
          partialDeriv i cylRho x := by
    rw [show pullbackCyl (quarticPotPair μ₁ μ₂).1 =
        (quarticPotPair μ₁ μ₂).1 ∘ fun y : Vec3 ↦ vec2 (y 0) (cylRho y) from
        funext fun y ↦ pullbackCyl_apply _ y, partialDeriv_def, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      map_add, map_smul, smul_eq_mul, ← partialDeriv_def]
    rw [show coord3CLM'' 0 (EuclideanSpace.single i (1 : ℝ)) = if i = 0 then 1 else 0 by
      fin_cases i <;> simp [coord3CLM'', EuclideanSpace.proj]]; ring
  have hρ0 : partialDeriv 0 cylRho x = 0 := by simp [hp_ρ 0]
  have hρ1 : partialDeriv 1 cylRho x = x 1 / cylRho x := by simp [hp_ρ 1]; field_simp [hx.ne']
  have hρ2 : partialDeriv 2 cylRho x = x 2 / cylRho x := by simp [hp_ρ 2]; field_simp [hx.ne']
  rw [quarticVel_def]; apply ext_vec3
  · rw [gradient_apply_eq_partialDeriv, meridional1Field3_apply_zero, hpd 0, hders.1, hρ0]; simp
  · rw [gradient_apply_eq_partialDeriv, meridional1Field3_apply_one, hpd 1, hders.2, hρ1]
    simp [mul_comm, div_eq_mul_inv]
  · rw [gradient_apply_eq_partialDeriv, meridional1Field3_apply_two, hpd 2, hders.2, hρ2]
    simp [mul_comm, div_eq_mul_inv]

/-- Radial holomorphicity, exact radial derivative $\partial_{\mathrm{rad}} G = F$, GASPT
potential, $1$-axial-hyperbolic harmonic pullback potential (`pullbackCyl g` has gradient
`quarticVel`), and $1$-meridional classifications (`Bryukhov-arXiv-15Sep26-3D.tex` L2027–2041). -/
theorem quartic_isRadiallyHolomorphic_and_potential (μ₁ μ₂ : ℝ) {Λ : Set Vec3}
    (hΛ_open : IsOpen Λ) (hΛ_sc : IsSimplyConnected Λ) (hΛ_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) :
    let pair := quarticPotPair μ₁ μ₂; let vpair := quarticVelPair μ₁ μ₂
    let h := pullbackCyl pair.1
    IsRadiallyHolomorphicOn pair.1 pair.2 Λ ∧
      (∀ x ∈ Λ, radialDerivOp pair.1 pair.2 x = quarticDerivQuat μ₁ μ₂ x) ∧
      IsRadiallyHolomorphicDerivOn
        (u₀ := vpair.1) (uRho := fun q ↦ -vpair.2 q) (g := pair.1) (gHat := pair.2) Λ ∧
      IsRadiallyHolomorphicPotentialOn (g := pair.1) (gHat := pair.2)
        (V₀ := vpair.1) (VRho := vpair.2) Λ ∧
      IsAxialHyperbolicHarmonicPotential 1 h Λ ∧
      (∀ x ∈ Λ, gradient h x = quarticVel μ₁ μ₂ x) ∧
      IsAlphaMeridionalSecondKind 1 (quarticVel μ₁ μ₂) Λ ∧
      IsAlphaMeridionalFirstKind 1 (conjField3 (quarticVel μ₁ μ₂)) Λ := by
  intro pair vpair h
  have hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl (hΛ_nz x hx).1)
  obtain ⟨hg_cd, hgh_cd, hv0_cd, hvr_cd, hders⟩ := quarticPotPair_contDiff_and_partials μ₁ μ₂
  have hhol : IsRadiallyHolomorphicOn pair.1 pair.2 Λ := by
    rw [isRadiallyHolomorphicOn_iff_isMeridionalCRPairOn]
    refine ⟨hΛ_open, hΛ_sc, hΛ_pos, (hg_cd.of_le (by norm_num)).contDiffOn,
      (hgh_cd.of_le (by norm_num)).contDiffOn, fun p _ ↦ ?_⟩
    obtain ⟨h0g, h1g, h0gh, h1gh⟩ := hders p; exact ⟨by linarith, by linarith⟩
  have hrad_deriv : ∀ x ∈ Λ, radialDerivOp pair.1 pair.2 x = quarticDerivQuat μ₁ μ₂ x :=
    fun x _ ↦ by
      let q := vec2 (x 0) (cylRho x); obtain ⟨h0g, h1g, h0gh, h1gh⟩ := hders q
      rw [radialDerivOp_def, radialDerivPair_def, radialQuatFunc_def, quarticDerivQuat_def,
        embedComplexToQuat_def, show radialComplexZ x = (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
          rw [radialComplexZ_def', vec2_apply_zero, vec2_apply_one],
        (quarticDerivComplex_re_im μ₁ μ₂ q).1, (quarticDerivComplex_re_im μ₁ μ₂ q).2]
      dsimp only; rw [show vec2 (x 0) (cylRho x) = q from rfl, h0g, h1g, h0gh, h1gh,
        show (vpair.1 q + vpair.1 q) / 2 = vpair.1 q by ring,
        show (-vpair.2 q - vpair.2 q) / 2 = -vpair.2 q by ring]
  have hpot_raw := isRadiallyHolomorphicPotentialOn_of_isRadiallyHolomorphicOn hhol
  have hp0_g : partialDeriv 0 pair.1 = vpair.1 := funext fun q ↦ (hders q).1
  have hp0_gh : partialDeriv 0 pair.2 = fun q ↦ -vpair.2 q := funext fun q ↦ (hders q).2.2.1
  have hneg_vr : (fun q ↦ -partialDeriv 0 pair.2 q) = vpair.2 :=
    funext fun q ↦ by simp only [hp0_gh, neg_neg]
  have hharm2D := harmonic_of_isMeridionalCRPairOn (isOpen_image_vec2_cylRho hΛ_open hΛ_pos)
    hg_cd.contDiffOn hgh_cd.contDiffOn fun q _ ↦ by
      obtain ⟨h0g, h1g, h0gh, h1gh⟩ := hders q; exact ⟨by linarith, by linarith⟩
  have hax_harm : IsAxialHyperbolicHarmonicPotential 1 h Λ :=
    (isAxialHyperbolicHarmonicPotential_pullback_iff_isEllipticEPDOn (D := meridianMap '' Λ)
      one_pos hΛ_open hΛ_sc hΛ_pos (fun x hx ↦ ⟨x, hx, rfl⟩)
      (fun q ⟨x, hx, hxq⟩ ↦ ⟨x, hx, hxq⟩) hg_cd.contDiffOn).mpr fun q hq ↦ by
        change q 1 * (partialDeriv 0 (partialDeriv 0 pair.1) q +
          partialDeriv 1 (partialDeriv 1 pair.1) q) - (1 - 1) * partialDeriv 1 pair.1 q = 0
        rw [(hharm2D q hq).1]; ring
  have hmer2 : IsAlphaMeridionalSecondKind 1 (quarticVel μ₁ μ₂) Λ := by
    rw [show quarticVel μ₁ μ₂ = meridional1Field3 (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2
      from funext fun x ↦ quarticVel_def μ₁ μ₂ x]
    exact isAlphaMeridionalSecondKind_meridionalField3 one_ne_zero hΛ_open hΛ_sc hΛ_nz
      (isOpen_lt continuous_const (coord2CLM'' 1).continuous) (fun _ h ↦ h)
      (fun x hx ↦ hΛ_pos x hx) hv0_cd.contDiffOn hvr_cd.contDiffOn fun q hq ↦ by
        obtain ⟨h1, h2⟩ := (quarticVelPair_partials μ₁ μ₂).2 q hq
        exact ⟨by rw [sub_self, zero_mul, sub_zero, h1, mul_zero], h2⟩
  exact ⟨hhol, hrad_deriv, by rw [← hp0_g, ← hp0_gh]; exact hpot_raw.1,
    by rw [← hp0_g, ← hneg_vr]; exact hpot_raw.2, hax_harm,
    fun x hx ↦ pullback_quartic_gradient μ₁ μ₂ (hΛ_pos x hx) hg_cd ⟨(hders _).1, (hders _).2.1⟩,
    hmer2, (isAlphaMeridionalSecondKind_iff_firstKind_conjField3 1 (quarticVel μ₁ μ₂) Λ).mp hmer2⟩

/-! ### 3. Reduced-Quaternion ODE Equivalence (`Petr-4`) and Streamline ODEs (`V_0-3`) -/

/-- Reduced-quaternion ODE equivalence `Petr-4` (`Bryukhov-arXiv-15Sep26-3D.tex` L2043–2049). -/
theorem quartic_petr4_iff (μ₁ μ₂ : ℝ) {γ : ℝ → Vec3} {t : ℝ} (hρ : 0 < cylRho (γ t)) :
    HasDerivAt (fun s ↦ reducedQuat (γ s)) (quarticAntiQuat μ₁ μ₂ (γ t)) t ↔
      HasDerivAt γ (quarticVel μ₁ μ₂ (γ t)) t := by
  have heq : quarticAntiQuat μ₁ μ₂ (γ t) =
      radialQuatFunc (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2 (γ t) := by
    rw [(quarticQuat_eq_reducedQuat μ₁ μ₂ hρ).2.2.2.1, radialQuatFunc_def]
  rw [heq, quarticVel_def]
  exact (radialAntiHolomorphic_petr4_and_equilibria_eq
    (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2 Set.univ).2.1 γ t

/-- Reduced streamline ratios (`V_0-3`, `Bryukhov-arXiv-15Sep26-3D.tex` L2051–2057). -/
theorem quarticVel_reduced_ratios (μ₁ μ₂ : ℝ) {x : Vec3} (hx : 0 < cylRho x)
    (hV0 : quarticVel μ₁ μ₂ x 0 ≠ 0) :
    let V := quarticVel μ₁ μ₂ x; let ρ := cylRho x
    ρ * (-3 * x 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * x 0 - μ₂ * ρ) ≠ 0 ∧
      V 1 / V 0 = (x 1 * (-x 0 ^ 3 + 3 * x 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * x 0)) /
        (ρ * (-3 * x 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * x 0 - μ₂ * ρ)) ∧
      V 2 / V 0 = (x 2 * (-x 0 ^ 3 + 3 * x 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * x 0)) /
        (ρ * (-3 * x 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * x 0 - μ₂ * ρ)) := by
  intro V ρ
  have hv0 : V 0 = -3 * x 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * x 0 - μ₂ * ρ := by
    change quarticVel μ₁ μ₂ x 0 = _; rw [quarticVel_def, meridional1Field3_apply_zero,
      quarticVelPair_fst_apply, vec2_apply_zero, vec2_apply_one]
  have hv1 : V 1 = (x 1 / ρ) * (-x 0 ^ 3 + 3 * x 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * x 0) := by
    change quarticVel μ₁ μ₂ x 1 = _; rw [quarticVel_def, meridional1Field3_apply_one,
      quarticVelPair_snd_apply, vec2_apply_zero, vec2_apply_one]
  have hv2 : V 2 = (x 2 / ρ) * (-x 0 ^ 3 + 3 * x 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * x 0) := by
    change quarticVel μ₁ μ₂ x 2 = _; rw [quarticVel_def, meridional1Field3_apply_two,
      quarticVelPair_snd_apply, vec2_apply_zero, vec2_apply_one]
  have hv0_ne : -3 * x 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * x 0 - μ₂ * ρ ≠ 0 := by rwa [← hv0]
  refine ⟨mul_ne_zero hx.ne' hv0_ne, ?_, ?_⟩ <;> [rw [hv0, hv1]; rw [hv0, hv2]] <;>
    field_simp [hx.ne', hv0_ne]

/-- Reduced streamline ODEs `V_0-3` and local $C^1$ parameterization existence
(`Bryukhov-arXiv-15Sep26-3D.tex` L2051–2057). -/
theorem quarticVel_streamline_reduced_dx0 (μ₁ μ₂ : ℝ) {γ : ℝ → Vec3} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hγ : ∀ t ∈ I, HasDerivAt γ (quarticVel μ₁ μ₂ (γ t)) t)
    (hρ : ∀ t ∈ I, 0 < cylRho (γ t)) (hV0 : quarticVel μ₁ μ₂ (γ t₀) 0 ≠ 0) :
    ∃ (U J : Set ℝ) (x₁ x₂ : ℝ → ℝ),
      IsOpen U ∧ γ t₀ 0 ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧
      (∀ t ∈ J, γ t 0 ∈ U ∧ x₁ (γ t 0) = γ t 1 ∧ x₂ (γ t 0) = γ t 2) ∧
      ContDiffOn ℝ 1 x₁ U ∧ ContDiffOn ℝ 1 x₂ U ∧
      ∀ t ∈ J, let ρ := cylRho (γ t)
        deriv x₁ (γ t 0) = (γ t 1 * (-γ t 0 ^ 3 + 3 * γ t 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * γ t 0)) /
            (ρ * (-3 * γ t 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * γ t 0 - μ₂ * ρ)) ∧
          deriv x₂ (γ t 0) = (γ t 2 * (-γ t 0 ^ 3 + 3 * γ t 0 * ρ ^ 2 - μ₁ * ρ - μ₂ * γ t 0)) /
            (ρ * (-3 * γ t 0 ^ 2 * ρ + ρ ^ 3 + μ₁ * γ t 0 - μ₂ * ρ)) := by
  have hV_cont : ContinuousOn (fun t ↦ quarticVel μ₁ μ₂ (γ t)) I := by
    obtain ⟨_, _, hv0_cd, hvr_cd, _⟩ := quarticPotPair_contDiff_and_partials μ₁ μ₂
    have hcd := contDiffOn_meridionalField3 (V₀ := (quarticVelPair μ₁ μ₂).1)
      (VRho := (quarticVelPair μ₁ μ₂).2) (U := {q : Vec2 | 0 < q 1})
      (Λ := {x : Vec3 | 0 < cylRho x}) (fun _ hx ↦ hx)
      (isOpen_lt continuous_const (coord2CLM'' 1).continuous) (fun _ hx ↦ hx)
      hv0_cd.contDiffOn hvr_cd.contDiffOn
    rw [show meridionalField3 (quarticVelPair μ₁ μ₂).1 (quarticVelPair μ₁ μ₂).2 =
        quarticVel μ₁ μ₂ from funext fun x ↦ by rw [quarticVel_def]; rfl] at hcd
    exact hcd.continuousOn.comp (fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt) hρ
  obtain ⟨U, J, x₁, x₂, hU, hx₀_U, hJ, ht₀_J, hJI, hgraph, hV0_U, hx1_cd, hx2_cd, hderiv, _⟩ :=
    exists_streamline_reduced_dx0_local (V := fun _ ↦ quarticVel μ₁ μ₂) (μ := 0)
      hI ht₀ hγ hV_cont hV0
  refine ⟨U, J, x₁, x₂, hU, hx₀_U, hJ, ht₀_J, hJI, hgraph, hx1_cd, hx2_cd, fun t ht ↦ ?_⟩
  have hV0_t : quarticVel μ₁ μ₂ (γ t) 0 ≠ 0 := by
    have hv := hV0_U (γ t 0) (hgraph t ht).1
    rwa [show vec3 (γ t 0) (x₁ (γ t 0)) (x₂ (γ t 0)) = γ t by
      apply ext_vec3 <;> [rw [vec3_apply_zero]; rw [vec3_apply_one, (hgraph t ht).2.1];
        rw [vec3_apply_two, (hgraph t ht).2.2]]] at hv
  have hrat := quarticVel_reduced_ratios μ₁ μ₂ (hρ t (hJI ht)) hV0_t
  exact ⟨(hderiv t ht).1.trans hrat.2.1, (hderiv t ht).2.trans hrat.2.2⟩

/-! ### 4. Zero-Set Characterizations (`polyn-4`, Closed Form, and Branch/Sign Refutations) -/

private lemma quarticVel_eq_zero_iff_merid {μ₁ μ₂ : ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    quarticVel μ₁ μ₂ x = 0 ↔ (quarticVelPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) = 0 ∧
      (quarticVelPair μ₁ μ₂).2 (vec2 (x 0) (cylRho x)) = 0 := by
  constructor
  · intro h0
    have hc0 : quarticVel μ₁ μ₂ x 0 = 0 := by rw [h0]; rfl
    have hc1 : quarticVel μ₁ μ₂ x 1 = 0 := by rw [h0]; rfl
    have hc2 : quarticVel μ₁ μ₂ x 2 = 0 := by rw [h0]; rfl
    rw [quarticVel_def, meridional1Field3_apply_zero] at hc0
    rw [quarticVel_def, meridional1Field3_apply_one] at hc1
    rw [quarticVel_def, meridional1Field3_apply_two] at hc2
    refine ⟨hc0, ?_⟩
    rcases (cylRho_pos_iff x).mp hx with hx1 | hx2
    · exact (mul_eq_zero.mp hc1).resolve_left (div_ne_zero hx1 hx.ne')
    · exact (mul_eq_zero.mp hc2).resolve_left (div_ne_zero hx2 hx.ne')
  · rintro ⟨h1, h2⟩; rw [quarticVel_def]; apply ext_vec3
    · rw [meridional1Field3_apply_zero, h1]; rfl
    · rw [meridional1Field3_apply_one, h2, mul_zero]; rfl
    · rw [meridional1Field3_apply_two, h2, mul_zero]; rfl

private lemma quartic_pair_zero_iff_z_sq {μ₁ μ₂ : ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    (quarticVelPair μ₁ μ₂).1 (vec2 (x 0) (cylRho x)) = 0 ∧
        (quarticVelPair μ₁ μ₂).2 (vec2 (x 0) (cylRho x)) = 0 ↔
      cylRho x ^ 2 = x 0 ^ 2 + μ₂ ∧ 2 * x 0 * cylRho x = μ₁ := by
  let q := vec2 (x 0) (cylRho x); let z : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := fun h0 ↦ hx.ne' <| by simpa [z, q] using congrArg Complex.im h0
  have hd := quarticDerivComplex_re_im μ₁ μ₂ q
  have hq_iff : (quarticVelPair μ₁ μ₂).1 q = 0 ∧ (quarticVelPair μ₁ μ₂).2 q = 0 ↔
      quarticDerivComplex μ₁ μ₂ z = 0 := by
    rw [Complex.ext_iff]; simp only [Complex.zero_re, Complex.zero_im]
    dsimp only [z]; rw [hd.1, hd.2, neg_eq_zero]
  rw [hq_iff, show quarticDerivComplex μ₁ μ₂ z =
      z * (Complex.I * z ^ 2 + ((μ₁ : ℂ) + Complex.I * (μ₂ : ℂ))) by
        rw [quarticDerivComplex_def]; ring, mul_eq_zero, or_iff_right hz_ne, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im,
    sq, z, q, vec2_apply_zero, vec2_apply_one]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact `polyn-4` zero-set equivalence and automatic $0 < x_0$ positivity
(`Bryukhov-arXiv-15Sep26-3D.tex` L2059–2073). -/
theorem quarticVel_eq_zero_iff_polyn4 {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) {x : Vec3}
    (hx : 0 < cylRho x) :
    (quarticVel μ₁ μ₂ x = 0 ↔
      cylRho x ^ 2 = x 0 ^ 2 + μ₂ ∧ 2 * x 0 * Real.sqrt (x 0 ^ 2 + μ₂) = μ₁) ∧
    (quarticVel μ₁ μ₂ x = 0 → 0 < x 0) := by
  refine ⟨?_, fun hv ↦ ?_⟩
  · rw [quarticVel_eq_zero_iff_merid hx, quartic_pair_zero_iff_z_sq hx]
    exact ⟨fun ⟨hsq, hlin⟩ ↦ ⟨hsq, by rw [← hsq, Real.sqrt_sq hx.le]; exact hlin⟩,
      fun ⟨hsq, hsqrt⟩ ↦ ⟨hsq, by rw [← hsq, Real.sqrt_sq hx.le] at hsqrt; exact hsqrt⟩⟩
  · have hlin := (quartic_pair_zero_iff_z_sq hx).mp ((quarticVel_eq_zero_iff_merid hx).mp hv) |>.2
    nlinarith

/-- Exact closed-form zero-set equivalence (`Bryukhov-arXiv-15Sep26-3D.tex` L2075–2081). -/
theorem quarticVel_eq_zero_iff_closed_form {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) {x : Vec3}
    (hx : 0 < cylRho x) :
    quarticVel μ₁ μ₂ x = 0 ↔ 0 < x 0 ∧
      x 0 ^ 2 = -μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 ∧
      cylRho x ^ 2 = μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 := by
  rw [quarticVel_eq_zero_iff_merid hx, quartic_pair_zero_iff_z_sq hx]
  constructor
  · rintro ⟨hsq, hlin⟩
    have hsum : (x 0 ^ 2 + cylRho x ^ 2) ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 := by
      rw [show (x 0 ^ 2 + cylRho x ^ 2) ^ 2 =
          (2 * x 0 * cylRho x) ^ 2 + (cylRho x ^ 2 - x 0 ^ 2) ^ 2 by ring, hlin, hsq]; ring_nf
    have hrad : x 0 ^ 2 + cylRho x ^ 2 = Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) := by
      rw [← hsum, Real.sqrt_sq (by positivity)]
    exact ⟨by nlinarith, by linarith, by linarith⟩
  · rintro ⟨hx0, hx0sq, hrhosq⟩
    have hprod_sq : (2 * x 0 * cylRho x) ^ 2 = μ₁ ^ 2 := by
      rw [show (2 * x 0 * cylRho x) ^ 2 = 4 * x 0 ^ 2 * cylRho x ^ 2 by ring, hx0sq, hrhosq,
        show 4 * (-μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2) *
          (μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2) =
          Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) ^ 2 - μ₂ ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring
    exact ⟨by linarith, by nlinarith [mul_pos (mul_pos zero_lt_two hx0) hx]⟩

/-- Exact $\mu_2 = 0$ specialization (`Bryukhov-arXiv-15Sep26-3D.tex` L2083–2089). -/
theorem quarticVel_eq_zero_iff_mu2_zero {μ₁ : ℝ} (hμ₁ : 0 < μ₁) {x : Vec3}
    (hx : 0 < cylRho x) :
    quarticVel μ₁ 0 x = 0 ↔ 0 < x 0 ∧ cylRho x ^ 2 = x 0 ^ 2 ∧ 2 * x 0 ^ 2 = μ₁ := by
  rw [quarticVel_eq_zero_iff_closed_form hμ₁ hx,
    show Real.sqrt (μ₁ ^ 2 + 0 ^ 2) = μ₁ by simp [Real.sqrt_sq hμ₁.le]]
  exact ⟨fun ⟨hx0, _, _⟩ ↦ ⟨hx0, by linarith, by linarith⟩,
    fun ⟨hx0, _, _⟩ ↦ ⟨hx0, by linarith, by linarith⟩⟩

/-- Refutation of the minus branch in `Bryukhov-arXiv-15Sep26-3D.tex` L2078–2079. -/
theorem not_quartic_minus_branch_real_sol {μ₁ : ℝ} (hμ₁ : 0 < μ₁) (μ₂ : ℝ) :
    -μ₂ / 2 - Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 < 0 ∧
      μ₂ / 2 - Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 < 0 := by
  have hlt : |μ₂| ^ 2 < Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), sq_abs]; linarith [sq_pos_of_pos hμ₁]
  have hb := abs_lt.mp (by nlinarith [abs_nonneg μ₂, Real.sqrt_nonneg (μ₁ ^ 2 + μ₂ ^ 2)] :
    |μ₂| < Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2))
  exact ⟨by linarith, by linarith⟩

/-- Explicit counterexample to dropping $x_0 > 0$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2078–2089). -/
theorem not_quartic_squared_eqs_suff_zero :
    let μ₁ : ℝ := 2; let μ₂ : ℝ := 0; let x : Vec3 := vec3 (-1) (3 / 5) (4 / 5)
    0 < μ₁ ∧ x 0 ≠ 0 ∧ x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ cylRho x = 1 ∧
      cylRho x ^ 2 = x 0 ^ 2 ∧ 2 * x 0 ^ 2 = μ₁ ∧
      x 0 ^ 2 = -μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 ∧
      cylRho x ^ 2 = μ₂ / 2 + Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) / 2 ∧ quarticVel μ₁ μ₂ x ≠ 0 := by
  intro μ₁ μ₂ x
  have hρ : cylRho x = 1 := by rw [cylRho_vec3]; norm_num
  have hx0 : x 0 = -1 := rfl
  have hrt : Real.sqrt (μ₁ ^ 2 + μ₂ ^ 2) = 2 := by simp [μ₁, μ₂]
  refine ⟨by norm_num, by rw [hx0]; norm_num, by simp [x], by simp [x], hρ,
    by rw [hρ, hx0]; norm_num, by rw [hx0]; norm_num, by rw [hx0, hrt]; norm_num,
    by rw [hρ, hrt]; norm_num, fun hv0 ↦ ?_⟩
  have h := (quarticVel_eq_zero_iff_polyn4 (by norm_num) (by rw [hρ]; norm_num)).2 hv0
  rw [hx0] at h; norm_num at h

/-! ### 5. Eigenvalues, Characteristic Polynomial, Degeneracy, and Non-Vacuity -/

/-- Eigenvalue $\lambda_0 = V_\rho / \rho$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2098). -/
def quarticEig0 (μ₁ μ₂ : ℝ) (x : Vec3) : ℝ :=
  -x 0 ^ 3 / cylRho x + 3 * x 0 * cylRho x - μ₁ - μ₂ * (x 0 / cylRho x)

/-- Unfolding lemma for `quarticEig0`. -/
theorem quarticEig0_def (μ₁ μ₂ : ℝ) (x : Vec3) : quarticEig0 μ₁ μ₂ x =
    -x 0 ^ 3 / cylRho x + 3 * x 0 * cylRho x - μ₁ - μ₂ * (x 0 / cylRho x) := by rfl

/-- Nonnegative eigenvalue $\lambda_1$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2099). -/
def quarticEig1 (μ₁ μ₂ : ℝ) (x : Vec3) : ℝ :=
  Real.sqrt ((3 * x 0 ^ 2 - 3 * cylRho x ^ 2 + μ₂) ^ 2 + (6 * x 0 * cylRho x - μ₁) ^ 2)

/-- Unfolding lemma for `quarticEig1`. -/
theorem quarticEig1_def (μ₁ μ₂ : ℝ) (x : Vec3) : quarticEig1 μ₁ μ₂ x =
    Real.sqrt ((3 * x 0 ^ 2 - 3 * cylRho x ^ 2 + μ₂) ^ 2 +
      (6 * x 0 * cylRho x - μ₁) ^ 2) := by rfl

/-- Nonpositive eigenvalue $\lambda_2 = -\lambda_1$ (`Bryukhov-arXiv-15Sep26-3D.tex` L2099). -/
def quarticEig2 (μ₁ μ₂ : ℝ) (x : Vec3) : ℝ := -quarticEig1 μ₁ μ₂ x

/-- Unfolding lemma for `quarticEig2`. -/
theorem quarticEig2_def (μ₁ μ₂ : ℝ) (x : Vec3) :
    quarticEig2 μ₁ μ₂ x = -quarticEig1 μ₁ μ₂ x := by rfl

/-- Exact $3 \times 3$ Jacobian matrix, characteristic polynomial factorization, eigenvalues
$\lambda_0, \lambda_{1,2}$, and degenerate-point equivalence (`Bryukhov-arXiv-15Sep26-3D.tex`
L2096–2106). -/
theorem quarticVel_jacobian_eigenvalues_and_degenerate_iff (μ₁ μ₂ : ℝ) {x : Vec3}
    (hx : 0 < cylRho x) :
    let l0 := quarticEig0 μ₁ μ₂ x; let l1 := quarticEig1 μ₁ μ₂ x; let l2 := quarticEig2 μ₁ μ₂ x
    let vr := (quarticVelPair μ₁ μ₂).2 (meridianMap x)
    let d₀vr := partialDeriv 0 (quarticVelPair μ₁ μ₂).2 (meridianMap x)
    let d₁vr := partialDeriv 1 (quarticVelPair μ₁ μ₂).2 (meridianMap x)
    jacobianMatrix (quarticVel μ₁ μ₂) x =
        meridional1JacobianMatrix (x 1) (x 2) vr d₀vr d₁vr ∧
      (jacobianMatrix (quarticVel μ₁ μ₂) x).charpoly =
        (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) *
          (Polynomial.X - Polynomial.C l2) ∧
      (jacobianMatrix (quarticVel μ₁ μ₂) x).charpoly.roots = {l0, l1, l2} ∧
      ((jacobianMatrix (quarticVel μ₁ μ₂) x).det = 0 ↔
        x 0 ^ 3 - 3 * x 0 * cylRho x ^ 2 + μ₁ * cylRho x + μ₂ * x 0 = 0 ∨
          (3 * x 0 ^ 2 - 3 * cylRho x ^ 2 + μ₂) ^ 2 + (6 * x 0 * cylRho x - μ₁) ^ 2 = 0) := by
  intro l0 l1 l2 vr d₀vr d₁vr
  obtain ⟨_, _, hv0_cd, hvr_cd, _⟩ := quarticPotPair_contDiff_and_partials μ₁ μ₂
  obtain ⟨hders, hPair⟩ := quarticVelPair_partials μ₁ μ₂
  have hjac : jacobianMatrix (quarticVel μ₁ μ₂) x =
      meridional1JacobianMatrix (x 1) (x 2) vr d₀vr d₁vr :=
    (meridional1Field3_isCylLayered_and_jacobian
      (isOpen_lt continuous_const (coord2CLM'' 1).continuous) (fun _ h ↦ h) hv0_cd.contDiffOn
      hvr_cd.contDiffOn).2 hPair x hx
  have hvr_eq : vr = -x 0 ^ 3 + 3 * x 0 * cylRho x ^ 2 - μ₁ * cylRho x - μ₂ * x 0 := by
    rw [show vr = (quarticVelPair μ₁ μ₂).2 (meridianMap x) from rfl, quarticVelPair_snd_apply,
      meridianMap_apply_zero, meridianMap_apply_one]
  obtain ⟨_, _, hd0vr, hd1vr⟩ := hders (meridianMap x)
  have hd0_eq : d₀vr = -3 * x 0 ^ 2 + 3 * cylRho x ^ 2 - μ₂ := by
    change partialDeriv 0 (quarticVelPair μ₁ μ₂).2 (meridianMap x) = _
    rw [hd0vr, meridianMap_apply_zero, meridianMap_apply_one]
  have hd1_eq : d₁vr = 6 * x 0 * cylRho x - μ₁ := by
    change partialDeriv 1 (quarticVelPair μ₁ μ₂).2 (meridianMap x) = _
    rw [hd1vr, meridianMap_apply_zero, meridianMap_apply_one]
  have hl0_eq : vr / Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = l0 := by
    change vr / cylRho x = quarticEig0 μ₁ μ₂ x; rw [hvr_eq, quarticEig0_def]; field_simp [hx.ne']
  have hsum_eq : d₀vr ^ 2 + d₁vr ^ 2 =
      (3 * x 0 ^ 2 - 3 * cylRho x ^ 2 + μ₂) ^ 2 + (6 * x 0 * cylRho x - μ₁) ^ 2 := by
    rw [hd0_eq, hd1_eq]; ring
  have hl1_eq : Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2) = l1 := by
    dsimp only [l1]; rw [hsum_eq, quarticEig1_def]
  have hcp_eq : (jacobianMatrix (quarticVel μ₁ μ₂) x).charpoly =
      (Polynomial.X - Polynomial.C l0) * (Polynomial.X - Polynomial.C l1) *
        (Polynomial.X - Polynomial.C l2) := by
    rw [hjac, (meridional1JacobianMatrix_charpoly (x₁ := x 1) (x₂ := x 2) (vr := vr)
      (d₀vr := d₀vr) (d₁vr := d₁vr) hx).2, hl0_eq, hl1_eq]; rfl
  have hroots_eq : (jacobianMatrix (quarticVel μ₁ μ₂) x).charpoly.roots = {l0, l1, l2} := by
    rw [hcp_eq, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero l0)
        (Polynomial.X_sub_C_ne_zero l1)) (Polynomial.X_sub_C_ne_zero l2)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero l0)
        (Polynomial.X_sub_C_ne_zero l1)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hdet_iff := (meridional1JacobianMatrix_det_eq_zero_iff (x₁ := x 1) (x₂ := x 2)
    (vr := vr) (d₀vr := d₀vr) (d₁vr := d₁vr) hx).2.1
  rw [← hjac, hvr_eq, hsum_eq] at hdet_iff; rw [hdet_iff]
  exact ⟨hjac, hcp_eq, hroots_eq, ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (by linarith)) Or.inr,
    fun h ↦ h.elim (fun _ ↦ Or.inl (by linarith)) Or.inr⟩⟩

/-- Non-vacuity witness for Section 5, Example 3 on $\Lambda = \{x \mid x_1 > 0 \land x_2 > 0\}$
with parameters $\mu_1 = 2$ and $\mu_2 = 0$, exhibiting a regular point and a degenerate
equilibrium. -/
theorem quartic_nonvacuity_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}; let pair := quarticPotPair 2 0
    let xNeq : Vec3 := vec3 1 (1 / 2) (1 / 2); let xEq : Vec3 := vec3 1 (3 / 5) (4 / 5)
    Λ.Nonempty ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧
      IsRadiallyHolomorphicOn pair.1 pair.2 Λ ∧ IsAlphaMeridionalSecondKind 1 (quarticVel 2 0) Λ ∧
      xNeq ∈ Λ ∧ quarticVel 2 0 xNeq ≠ 0 ∧ xEq ∈ Λ ∧ quarticVel 2 0 xEq = 0 ∧
      (jacobianMatrix (quarticVel 2 0) xEq).det = 0 := by
  intro Λ pair xNeq xEq
  have hne : Λ.Nonempty := ⟨xEq, by simp [Λ, xEq]⟩
  have hopen : IsOpen Λ := (isOpen_lt continuous_const (coord3CLM'' 1).continuous).inter
    (isOpen_lt continuous_const (coord3CLM'' 2).continuous)
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  obtain ⟨hhol, _, _, _, _, _, hmer2, _⟩ :=
    quartic_isRadiallyHolomorphic_and_potential 2 0 hopen hsc fun _ hx ↦ ⟨hx.1.ne', hx.2.ne'⟩
  have hρ_neq : 0 < cylRho xNeq := (cylRho_pos_iff xNeq).mpr (Or.inl (by simp [xNeq]))
  have hρ_eq : 0 < cylRho xEq := (cylRho_pos_iff xEq).mpr (Or.inl (by simp [xEq]))
  have hxNeq_nz : quarticVel 2 0 xNeq ≠ 0 := fun h0 ↦ by
    have hsq := ((quarticVel_eq_zero_iff_mu2_zero (μ₁ := 2) (by norm_num) hρ_neq).mp h0).2.1
    rw [cylRho_sq] at hsq
    simp only [xNeq, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at hsq; norm_num at hsq
  have hxEq_rho : cylRho xEq = 1 := by rw [cylRho_vec3]; norm_num
  have hxEq_zero : quarticVel 2 0 xEq = 0 := by
    rw [quarticVel_eq_zero_iff_mu2_zero (μ₁ := 2) (by norm_num) hρ_eq]
    exact ⟨by simp [xEq], by rw [hxEq_rho]; simp [xEq], by simp [xEq]⟩
  have hxEq_det : (jacobianMatrix (quarticVel 2 0) xEq).det = 0 := by
    rw [(quarticVel_jacobian_eigenvalues_and_degenerate_iff 2 0 hρ_eq).2.2.2]
    left; rw [hxEq_rho]; simp [xEq]; norm_num
  exact ⟨hne, hopen, hsc, hhol, hmer2, by simp [Λ, xNeq], hxNeq_nz, by simp [Λ, xEq],
    hxEq_zero, hxEq_det⟩

end Papers.arxiv_2412_19536
