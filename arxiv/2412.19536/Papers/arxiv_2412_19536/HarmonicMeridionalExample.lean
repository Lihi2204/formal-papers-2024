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

public import PaperLib.Analysis.CylinderFunction.Hankel
public import Papers.arxiv_2412_19536.MeridionalMappings
public import Papers.arxiv_2412_19536.StokesBeltrami

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Harmonic Meridional Bessel Model (Section 4, Example 1)

This module formalizes Section 4, Example 1 (and the preceding $\alpha = 0$ separated mode and
level-hypersurface discussion) of Dmitry Bryukhov, *"Potential Vector Fields in $\mathbb{R}^3$ and
$\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb{R})$"*
(`arXiv:2412.19536v2`, `Bryukhov-arXiv-15Sep26-3D.tex` lines 1572–1664), under standard Lean
axioms.

## Main declarations

* `hasDerivAt_besselJ_zero`, `hasDerivAt_besselJ_one_sub_div`, `hasDerivAt_besselJ_one`,
  `besselJ_zero_one_no_common_zero`: derivative identities for `Real.besselJ 0` and `Real.besselJ 1`
  across $\mathbb{R}$ and Lommel-Wronskian separation of their zeros for $z \ne 0$.
* `harmBesselPot`, `harmBesselVelPair`, `harmBesselVel`, `harmBesselPot_eq_epdMode`,
  `harmBesselPot_levelSurface_iff`: the $\alpha = 0$ separated potential
  $g(x_0, \rho) = e^{\beta x_0} J_0(\beta \rho)$, meridian velocity pair $(V_0, V_\rho)$, and
  3D harmonic meridional velocity field $\vec V$.
* `harmBesselPot_partials`, `harmBesselVelPair_partials`, `harmBesselPot_isEllipticEPDOn_zero`,
  `harmBesselPot_pullback_gradient_and_harmonic`, `harmBesselVel_isHarmonicMeridionalSecondKind`:
  exact partial derivatives, verification of `EPD equation-0`, 3D harmonicity of the pullback
  potential, and harmonic meridional classification of the first and second kinds.
* `harmBesselVel_streamline_reduced_dx0`, `exists_harmBesselVel_streamline_reduced_dx0_local`,
  `harmBesselVel_eq_zero_iff`, `harmBesselVel_zeroSet_empty_iff`: reduced streamline ODEs for
  $\beta \ne 0$ and $J_0(\beta \rho) \ne 0$, and empty zero-set equivalence iff $\beta \ne 0$.
* `harmBesselEig0`, `harmBesselEig1`, `harmBesselEig2`, `harmBesselVel_jacobian_eq`,
  `harmBesselVel_jacobian_roots_and_trace`, `harmBesselVel_jacobian_det_eq_zero_iff`: explicit
  $\alpha = 0$ meridional Jacobian, characteristic roots, and degenerate-point equivalence.
* `harmBesselPrintedPot`, `not_harmBessel_printed_cos_div_rho_epd`,
  `not_harmBessel_printed_dx0_Vrho`, `not_harmBesselVel_zeroSet_always_empty`,
  `not_harmBessel_printed_eig_sign`, `harmBessel_nonvacuity_witness`: explicit counterexample
  witnesses and universal-negation refutations of printed formulas in
  `Bryukhov-arXiv-15Sep26-3D.tex` lines 1598, 1621–1628, 1631–1632, and 1643, and a non-vacuity
  witness on the open quadrant $\{x_1, x_2 > 0\}$.
-/

public section
noncomputable section

open Laplacian Matrix Polynomial Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2412_19536

private def coord2CLM (i : Fin 2) : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj i
private def coord3CLM (i : Fin 3) : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma partialDeriv_exp_mul_coord3_0 (beta : ℝ) (x : Vec3) :
    partialDeriv 0 (fun y : Vec3 ↦ Real.exp (beta * y 0)) x = beta * Real.exp (beta * x 0) ∧
      partialDeriv 1 (fun y : Vec3 ↦ Real.exp (beta * y 0)) x = 0 ∧
      partialDeriv 2 (fun y : Vec3 ↦ Real.exp (beta * y 0)) x = 0 := by
  have hc0 : DifferentiableAt ℝ (coord3CLM 0) x := (coord3CLM 0).differentiableAt
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (beta * t))
      (Real.exp (beta * x 0) * beta) (x 0) :=
    (Real.hasDerivAt_exp (beta * x 0)).comp (x 0)
      (((hasDerivAt_id' (x 0)).const_mul beta).congr_deriv (by ring))
  refine ⟨?_, ?_, ?_⟩
  · have hp := partialDeriv_comp_real 0 hd.differentiableAt hc0
    change partialDeriv 0 (fun y : Vec3 ↦ Real.exp (beta * coord3CLM 0 y)) x = _
    rw [hp]
    change deriv (fun t ↦ Real.exp (beta * t)) (x 0) *
      partialDeriv 0 (fun y : Vec3 ↦ y 0) x = _
    rw [hd.deriv, partialDeriv_coord_same]; ring
  · have hp := partialDeriv_comp_real 1 hd.differentiableAt hc0
    change partialDeriv 1 (fun y : Vec3 ↦ Real.exp (beta * coord3CLM 0 y)) x = 0
    rw [hp]
    change _ * partialDeriv 1 (fun y : Vec3 ↦ y 0) x = 0
    rw [partialDeriv_coord_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero]
  · have hp := partialDeriv_comp_real 2 hd.differentiableAt hc0
    change partialDeriv 2 (fun y : Vec3 ↦ Real.exp (beta * coord3CLM 0 y)) x = 0
    rw [hp]
    change _ * partialDeriv 2 (fun y : Vec3 ↦ y 0) x = 0
    rw [partialDeriv_coord_ne (by decide : (0 : Fin 3) ≠ 2), mul_zero]

private lemma contDiff_besselJ_nat_mul_coord1 (n : ℕ) (beta : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec2 ↦ Real.besselJ (n : ℝ) (beta * q 1)) := by
  rw [show (fun q : Vec2 ↦ Real.besselJ (n : ℝ) (beta * q 1)) =
      Real.besselJ (n : ℝ) ∘ fun q : Vec2 ↦ beta * coord2CLM 1 q from
    funext fun q ↦ by simp [coord2CLM, EuclideanSpace.proj]]
  exact (Real.contDiff_besselJ_natCast n).comp (contDiff_const.mul (coord2CLM 1).contDiff)

private lemma contDiff_besselJ_zero_mul_coord1 (beta : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec2 ↦ Real.besselJ 0 (beta * q 1)) := by
  have h := contDiff_besselJ_nat_mul_coord1 0 beta
  rwa [Nat.cast_zero] at h

private lemma contDiff_besselJ_one_mul_coord1 (beta : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec2 ↦ Real.besselJ 1 (beta * q 1)) := by
  have h := contDiff_besselJ_nat_mul_coord1 1 beta
  rwa [Nat.cast_one] at h

private lemma partialDeriv_const_exp_besselJ (c beta : ℝ) (n : ℕ) (i : Fin 2) (q : Vec2) :
    partialDeriv i
      (fun p : Vec2 ↦ c * (Real.exp (beta * p 0) * Real.besselJ (n : ℝ) (beta * p 1))) q =
      c * (partialDeriv i (fun p : Vec2 ↦ Real.exp (beta * p 0)) q *
          Real.besselJ (n : ℝ) (beta * q 1) +
        Real.exp (beta * q 0) *
          partialDeriv i (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * p 1)) q) := by
  have hde : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.exp (beta * p 0)) q :=
    (Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)).differentiable
      (n := 1) one_ne_zero q
  have hdj : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * p 1)) q :=
    (contDiff_besselJ_nat_mul_coord1 n beta).differentiable (by simp) q
  have h1 := partialDeriv_const_mul i c (hde.mul hdj)
  have h2 := partialDeriv_mul i hde hdj
  change partialDeriv i
    (fun p : Vec2 ↦ c * (Real.exp (beta * p 0) * Real.besselJ (n : ℝ) (beta * p 1))) q =
    c * partialDeriv i
      (fun p : Vec2 ↦ Real.exp (beta * p 0) * Real.besselJ (n : ℝ) (beta * p 1)) q at h1
  change partialDeriv i
    (fun p : Vec2 ↦ Real.exp (beta * p 0) * Real.besselJ (n : ℝ) (beta * p 1)) q = _ at h2
  rw [h1, h2]

private lemma partialDeriv_const_exp_besselJ0 (c beta : ℝ) (i : Fin 2) (q : Vec2) :
    partialDeriv i
      (fun p : Vec2 ↦ c * (Real.exp (beta * p 0) * Real.besselJ 0 (beta * p 1))) q =
      c * (partialDeriv i (fun p : Vec2 ↦ Real.exp (beta * p 0)) q *
          Real.besselJ 0 (beta * q 1) +
        Real.exp (beta * q 0) *
          partialDeriv i (fun p : Vec2 ↦ Real.besselJ 0 (beta * p 1)) q) := by
  simpa only [Nat.cast_zero] using partialDeriv_const_exp_besselJ c beta 0 i q

private lemma partialDeriv_const_exp_besselJ1 (c beta : ℝ) (i : Fin 2) (q : Vec2) :
    partialDeriv i
      (fun p : Vec2 ↦ c * (Real.exp (beta * p 0) * Real.besselJ 1 (beta * p 1))) q =
      c * (partialDeriv i (fun p : Vec2 ↦ Real.exp (beta * p 0)) q *
          Real.besselJ 1 (beta * q 1) +
        Real.exp (beta * q 0) *
          partialDeriv i (fun p : Vec2 ↦ Real.besselJ 1 (beta * p 1)) q) := by
  simpa only [Nat.cast_one] using partialDeriv_const_exp_besselJ c beta 1 i q

/-! ### 1. Bessel $J_0, J_1$ Derivatives and Zero Separation -/

/-- Global derivative identity $J_0'(x) = -J_1(x)$ for all $x \in \mathbb{R}$. -/
theorem hasDerivAt_besselJ_zero (x : ℝ) :
    HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 x) x := by
  simpa using Real.hasDerivAt_besselJ_int 0 x |>.congr_deriv <| by
    have hneg : Real.besselJ (-1 : ℤ) x = -Real.besselJ 1 x := by
      simpa using Real.besselJ_neg_int 1 x
    rw [show ((0 : ℤ) : ℝ) - 1 = ((-1 : ℤ) : ℝ) by norm_num, hneg]
    ring

/-- Global derivative identity $J_1'(x) = \frac{1}{2}(J_0(x) - J_2(x))$ for all
$x \in \mathbb{R}$. -/
theorem hasDerivAt_besselJ_one_sub_div (x : ℝ) :
    HasDerivAt (Real.besselJ 1) ((Real.besselJ 0 x - Real.besselJ 2 x) / 2) x := by
  have h := Real.hasDerivAt_besselJ_int 1 x
  norm_num at h
  exact h

/-- Derivative identity $J_1'(x) = J_0(x) - J_1(x)/x$ for all $x \ne 0$. -/
theorem hasDerivAt_besselJ_one {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (Real.besselJ 1) (Real.besselJ 0 x - Real.besselJ 1 x / x) x := by
  refine (hasDerivAt_besselJ_one_sub_div x).congr_deriv ?_
  have hrec := Real.two_mul_self_mul_besselJ 1 x
  norm_num at hrec
  field_simp [hx]
  linarith

private lemma besselJ_zero_one_no_common_zero_pos {w : ℝ} (hw : 0 < w) :
    ¬ (Real.besselJ 0 w = 0 ∧ Real.besselJ 1 w = 0) := by
  rintro ⟨h0, h1⟩
  have hwr := Complex.besselJ_mul_besselY_sub 0 (Complex.ofReal_mem_slitPlane.mpr hw)
  have hj0 : Complex.besselJ 0 (w : ℂ) = 0 := by
    have h0c : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    rw [← h0c, ← Real.ofReal_besselJ_of_pos 0 hw, h0, Complex.ofReal_zero]
  have hj1 : Complex.besselJ 1 (w : ℂ) = 0 := by
    have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
    rw [← h1c, ← Real.ofReal_besselJ_of_pos 1 hw, h1, Complex.ofReal_zero]
  rw [zero_add, hj0, hj1, zero_mul, zero_mul, sub_zero] at hwr
  have hrhs : (-2 : ℂ) / ((Real.pi : ℂ) * (w : ℂ)) ≠ 0 :=
    div_ne_zero (by norm_num)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr hw.ne'))
  exact hrhs hwr.symm

/-- Non-coincidence of zeros of $J_0$ and $J_1$ for all $z \ne 0$ (Lommel Wronskian). -/
theorem besselJ_zero_one_no_common_zero {z : ℝ} (hz : z ≠ 0) :
    ¬ (Real.besselJ 0 z = 0 ∧ Real.besselJ 1 z = 0) := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · rintro ⟨h0, h1⟩
    have hw : 0 < -z := neg_pos.mpr hz_neg
    have h0w : Real.besselJ 0 (-z) = 0 := by
      have hp := Real.besselJ_int_neg (0 : ℤ) (-z)
      simp only [Int.cast_zero, neg_neg, zpow_zero, one_mul] at hp
      exact hp.symm.trans h0
    have h1w : Real.besselJ 1 (-z) = 0 := by
      have hp := Real.besselJ_int_neg (1 : ℤ) (-z)
      simp only [Int.cast_one, neg_neg, zpow_one, neg_one_mul] at hp
      linarith [hp.symm.trans h1]
    exact besselJ_zero_one_no_common_zero_pos hw ⟨h0w, h1w⟩
  · exact absurd rfl hz
  · exact besselJ_zero_one_no_common_zero_pos hz_pos

/-- Unconditional non-coincidence of zeros of $J_0$ and $J_1$ across all $z \in \mathbb{R}$. -/
theorem besselJ_zero_one_no_common_zero_univ (z : ℝ) :
    ¬ (Real.besselJ 0 z = 0 ∧ Real.besselJ 1 z = 0) := by
  by_cases hz : z = 0
  · subst hz; simp
  · exact besselJ_zero_one_no_common_zero hz

/-! ### 2. Potential, Velocity Pair, and 3D Meridional Field Definitions -/

/-- $\alpha = 0$ separated Bessel-exponential potential
$g(x_0, \rho) = e^{\beta x_0} J_0(\beta \rho)$. -/
def harmBesselPot (beta x₀ rho : ℝ) : ℝ :=
  Real.exp (beta * x₀) * Real.besselJ 0 (beta * rho)

/-- Unfolding lemma for `harmBesselPot`. -/
theorem harmBesselPot_def (beta x₀ rho : ℝ) :
    harmBesselPot beta x₀ rho = Real.exp (beta * x₀) * Real.besselJ 0 (beta * rho) := by rfl

/-- Identification of `harmBesselPot` with the $\alpha = 0$ separated mode
`epdMode 0 beta 1 1 1 0` from `StokesBeltrami` for $\rho > 0$. -/
theorem harmBesselPot_eq_epdMode (beta x₀ : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    harmBesselPot beta x₀ rho = epdMode 0 beta 1 1 1 0 (vec2 x₀ rho) := by
  rw [epdMode_def, vec2_apply_zero, vec2_apply_one, epdModeX0_def, epdModeRho_def,
    besselPowerModeℂ_def]
  have hx0 : 1 * Real.cosh (beta * x₀) + 1 * Real.sinh (beta * x₀) = Real.exp (beta * x₀) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hord : (((0 - 1 + 1) / 2 : ℝ) : ℂ) = 0 := by norm_num
  have hpow : (rho : ℂ) ^ (0 : ℂ) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hrho.ne'), mul_zero,
      Complex.exp_zero]
  have hJ : (Complex.besselJ 0 ((beta : ℂ) * (rho : ℂ))).re = Real.besselJ 0 (beta * rho) := by
    have h0z : ((0 : ℤ) : ℂ) = 0 := Int.cast_zero
    rw [← Complex.ofReal_mul, ← h0z, ← Real.ofReal_besselJ_intCast 0 (beta * rho),
      Int.cast_zero, Complex.ofReal_re]
  rw [hx0, hord, hpow, Complex.ofReal_one, Complex.ofReal_zero, one_mul, one_mul, zero_mul,
    add_zero, hJ, harmBesselPot_def]

/-- Meridian velocity pair $(V_0, V_\rho)$ associated with `harmBesselPot beta`:
$V_0(x_0, \rho) = \beta e^{\beta x_0} J_0(\beta \rho)$ and
$V_\rho(x_0, \rho) = -\beta e^{\beta x_0} J_1(\beta \rho)$. -/
def harmBesselVelPair (beta : ℝ) : (Vec2 → ℝ) × (Vec2 → ℝ) :=
  (fun q ↦ beta * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1),
   fun q ↦ -beta * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1))

/-- Unfolding lemma for `harmBesselVelPair`. -/
theorem harmBesselVelPair_def (beta : ℝ) :
    harmBesselVelPair beta =
      (fun q ↦ beta * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1),
       fun q ↦ -beta * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1)) := by rfl

@[simp, grind =]
theorem harmBesselVelPair_fst_apply (beta : ℝ) (q : Vec2) :
    (harmBesselVelPair beta).1 q = beta * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) :=
  by rfl

@[simp, grind =]
theorem harmBesselVelPair_snd_apply (beta : ℝ) (q : Vec2) :
    (harmBesselVelPair beta).2 q = -beta * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) :=
  by rfl

/-- Three-dimensional harmonic meridional velocity field
$\vec V = \beta e^{\beta x_0}\bigl(J_0(\beta \rho), -\frac{x_1}{\rho} J_1(\beta \rho),
-\frac{x_2}{\rho} J_1(\beta \rho)\bigr)$. -/
def harmBesselVel (beta : ℝ) (x : Vec3) : Vec3 :=
  meridionalField3 (harmBesselVelPair beta).1 (harmBesselVelPair beta).2 x

/-- Unfolding lemma for `harmBesselVel`. -/
theorem harmBesselVel_def (beta : ℝ) (x : Vec3) :
    harmBesselVel beta x =
      meridionalField3 (harmBesselVelPair beta).1 (harmBesselVelPair beta).2 x := by rfl

@[simp, grind =]
theorem harmBesselVel_apply_zero (beta : ℝ) (x : Vec3) :
    harmBesselVel beta x 0 =
      beta * Real.exp (beta * x 0) * Real.besselJ 0 (beta * cylRho x) := by rfl

@[simp, grind =]
theorem harmBesselVel_apply_one (beta : ℝ) (x : Vec3) :
    harmBesselVel beta x 1 =
      x 1 / cylRho x * (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) := by rfl

@[simp, grind =]
theorem harmBesselVel_apply_two (beta : ℝ) (x : Vec3) :
    harmBesselVel beta x 2 =
      x 2 / cylRho x * (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) := by rfl

/-- Level-hypersurface characterization (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1587–1591):
where $J_0(\beta \rho) \ne 0$, $g(x_0, \rho) = C$ iff $e^{\beta x_0} = C / J_0(\beta \rho)$. -/
theorem harmBesselPot_levelSurface_iff (beta C : ℝ) (D : Set Vec2) {q : Vec2}
    (hqJ : Real.besselJ 0 (beta * q 1) ≠ 0) :
    q ∈ axisymLevelSurface (fun p ↦ harmBesselPot beta (p 0) (p 1)) D C ↔
      q ∈ D ∧ Real.exp (beta * q 0) = C / Real.besselJ 0 (beta * q 1) := by
  rw [mem_axisymLevelSurface_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [harmBesselPot_def, eq_div_iff hqJ]

/-! ### 3. Smoothness, Exact Derivatives, EPD-0, and Harmonic Meridional Field -/

/-- Global $C^\infty$ smoothness of the meridian potential `(x₀, ρ) ↦ harmBesselPot beta x₀ ρ`. -/
theorem harmBesselPot_contDiff (beta : ℝ) :
    ContDiff ℝ ∞ (fun q : Vec2 ↦ harmBesselPot beta (q 0) (q 1)) := by
  have he : ContDiff ℝ ∞ (fun q : Vec2 ↦ Real.exp (beta * q 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)
  exact he.mul (contDiff_besselJ_zero_mul_coord1 beta)

/-- Global $C^\infty$ smoothness of both components of `harmBesselVelPair beta`. -/
theorem harmBesselVelPair_contDiff (beta : ℝ) :
    ContDiff ℝ ∞ (harmBesselVelPair beta).1 ∧ ContDiff ℝ ∞ (harmBesselVelPair beta).2 := by
  have he : ContDiff ℝ ∞ (fun q : Vec2 ↦ Real.exp (beta * q 0)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)
  exact ⟨(contDiff_const.mul he).mul (contDiff_besselJ_zero_mul_coord1 beta),
    (contDiff_const.mul he).mul (contDiff_besselJ_one_mul_coord1 beta)⟩

private lemma partialDeriv_exp_mul_coord0 (beta : ℝ) (q : Vec2) :
    partialDeriv 0 (fun p : Vec2 ↦ Real.exp (beta * p 0)) q = beta * Real.exp (beta * q 0) ∧
      partialDeriv 1 (fun p : Vec2 ↦ Real.exp (beta * p 0)) q = 0 := by
  have hc0 : DifferentiableAt ℝ (coord2CLM 0) q := (coord2CLM 0).differentiableAt
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (beta * t))
      (Real.exp (beta * q 0) * beta) (q 0) :=
    (Real.hasDerivAt_exp (beta * q 0)).comp (q 0)
      (((hasDerivAt_id' (q 0)).const_mul beta).congr_deriv (by ring))
  refine ⟨?_, ?_⟩
  · have hp := partialDeriv_comp_real 0 hd.differentiableAt hc0
    change partialDeriv 0 (fun p : Vec2 ↦ Real.exp (beta * coord2CLM 0 p)) q = _
    rw [hp]
    change deriv (fun t ↦ Real.exp (beta * t)) (q 0) * partialDeriv 0 (fun p : Vec2 ↦ p 0) q = _
    rw [hd.deriv, partialDeriv_coord_same]; ring
  · have hp := partialDeriv_comp_real 1 hd.differentiableAt hc0
    change partialDeriv 1 (fun p : Vec2 ↦ Real.exp (beta * coord2CLM 0 p)) q = 0
    rw [hp]
    change _ * partialDeriv 1 (fun p : Vec2 ↦ p 0) q = 0
    rw [partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]

private lemma partialDeriv_besselJ_nat_mul_coord1 (n : ℕ) (beta : ℝ) (q : Vec2) :
    partialDeriv 0 (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * p 1)) q = 0 ∧
      partialDeriv 1 (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * p 1)) q =
        beta * deriv (Real.besselJ (n : ℝ)) (beta * q 1) := by
  have hc1 : DifferentiableAt ℝ (coord2CLM 1) q := (coord2CLM 1).differentiableAt
  have hb : DifferentiableAt ℝ (Real.besselJ (n : ℝ)) (beta * q 1) :=
    ((Real.contDiff_besselJ_natCast n).differentiable (by simp)).differentiableAt
  have hd : HasDerivAt (fun t : ℝ ↦ Real.besselJ (n : ℝ) (beta * t))
      (deriv (Real.besselJ (n : ℝ)) (beta * q 1) * beta) (q 1) :=
    hb.hasDerivAt.comp (q 1) (((hasDerivAt_id' (q 1)).const_mul beta).congr_deriv (by ring))
  refine ⟨?_, ?_⟩
  · have hp := partialDeriv_comp_real 0 hd.differentiableAt hc1
    change partialDeriv 0 (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * coord2CLM 1 p)) q = 0
    rw [hp]
    change _ * partialDeriv 0 (fun p : Vec2 ↦ p 1) q = 0
    rw [partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
  · have hp := partialDeriv_comp_real 1 hd.differentiableAt hc1
    change partialDeriv 1 (fun p : Vec2 ↦ Real.besselJ (n : ℝ) (beta * coord2CLM 1 p)) q = _
    rw [hp]
    change deriv (fun t ↦ Real.besselJ (n : ℝ) (beta * t)) (q 1) *
      partialDeriv 1 (fun p : Vec2 ↦ p 1) q = _
    rw [hd.deriv, partialDeriv_coord_same]; ring

/-- Exact first and second partial derivatives of `harmBesselPot beta` in meridian coordinates. -/
theorem harmBesselPot_partials (beta : ℝ) (q : Vec2) :
    let g : Vec2 → ℝ := fun p ↦ harmBesselPot beta (p 0) (p 1)
    partialDeriv 0 g q = (harmBesselVelPair beta).1 q ∧
      partialDeriv 1 g q = (harmBesselVelPair beta).2 q ∧
      partialDeriv 0 (partialDeriv 0 g) q =
        beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) ∧
      partialDeriv 1 (partialDeriv 1 g) q =
        -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1)) := by
  intro g
  have hpe := partialDeriv_exp_mul_coord0 beta q
  have hpj0 := partialDeriv_besselJ_nat_mul_coord1 0 beta q
  have hpj1 := partialDeriv_besselJ_nat_mul_coord1 1 beta q
  simp only [Nat.cast_zero, (hasDerivAt_besselJ_zero (beta * q 1)).deriv] at hpj0
  simp only [Nat.cast_one, (hasDerivAt_besselJ_one_sub_div (beta * q 1)).deriv] at hpj1
  have hp0_fn : partialDeriv 0 g = (harmBesselVelPair beta).1 := funext fun p ↦ by
    have hde' : DifferentiableAt ℝ (fun r : Vec2 ↦ Real.exp (beta * r 0)) p :=
      (Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)).differentiable
        (n := 1) one_ne_zero p
    have hdj0' : DifferentiableAt ℝ (fun r : Vec2 ↦ Real.besselJ 0 (beta * r 1)) p :=
      (contDiff_besselJ_zero_mul_coord1 beta).differentiable (by simp) p
    have hpe' := partialDeriv_exp_mul_coord0 beta p
    have hpj0' := partialDeriv_besselJ_nat_mul_coord1 0 beta p
    simp only [Nat.cast_zero, (hasDerivAt_besselJ_zero (beta * p 1)).deriv] at hpj0'
    change partialDeriv 0 (fun r : Vec2 ↦ Real.exp (beta * r 0) * Real.besselJ 0 (beta * r 1)) p = _
    rw [partialDeriv_mul 0 hde' hdj0', hpe'.1, hpj0'.1]
    simp [harmBesselVelPair]
  have hp1_fn : partialDeriv 1 g = (harmBesselVelPair beta).2 := funext fun p ↦ by
    have hde' : DifferentiableAt ℝ (fun r : Vec2 ↦ Real.exp (beta * r 0)) p :=
      (Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)).differentiable
        (n := 1) one_ne_zero p
    have hdj0' : DifferentiableAt ℝ (fun r : Vec2 ↦ Real.besselJ 0 (beta * r 1)) p :=
      (contDiff_besselJ_zero_mul_coord1 beta).differentiable (by simp) p
    have hpe' := partialDeriv_exp_mul_coord0 beta p
    have hpj0' := partialDeriv_besselJ_nat_mul_coord1 0 beta p
    simp only [Nat.cast_zero, (hasDerivAt_besselJ_zero (beta * p 1)).deriv] at hpj0'
    change partialDeriv 1 (fun r : Vec2 ↦ Real.exp (beta * r 0) * Real.besselJ 0 (beta * r 1)) p = _
    rw [partialDeriv_mul 1 hde' hdj0', hpe'.2, hpj0'.2]
    simp [harmBesselVelPair]; ring
  refine ⟨congrFun hp0_fn q, congrFun hp1_fn q, ?_, ?_⟩
  · rw [hp0_fn]
    have hce : (harmBesselVelPair beta).1 =
        fun p : Vec2 ↦ beta * (Real.exp (beta * p 0) * Real.besselJ 0 (beta * p 1)) :=
      funext fun p ↦ by simp [harmBesselVelPair]; ring
    rw [hce, partialDeriv_const_exp_besselJ0 beta beta 0 q, hpe.1, hpj0.1]; ring
  · rw [hp1_fn]
    have hce : (harmBesselVelPair beta).2 =
        fun p : Vec2 ↦ (-beta) * (Real.exp (beta * p 0) * Real.besselJ 1 (beta * p 1)) :=
      funext fun p ↦ by simp [harmBesselVelPair]; ring
    rw [hce, partialDeriv_const_exp_besselJ1 (-beta) beta 1 q, hpe.2, hpj1.2]; ring

/-- Exact first partial derivatives of $(V_0, V_\rho)$ (`Bryukhov-arXiv-15Sep26-3D.tex` lines
1631–1636, with the true $\partial_{x_0} V_\rho = -\beta^2 e^{\beta x_0} J_1(\beta\rho)$ and
all equivalent forms of $\partial_\rho V_\rho$). -/
theorem harmBesselVelPair_partials (beta : ℝ) (q : Vec2) :
    let V₀ := (harmBesselVelPair beta).1
    let VRho := (harmBesselVelPair beta).2
    partialDeriv 0 V₀ q = beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) ∧
      partialDeriv 1 V₀ q = -beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) ∧
      partialDeriv 0 VRho q = -beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) ∧
      partialDeriv 1 VRho q =
        -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1)) ∧
      (q 1 ≠ 0 → partialDeriv 1 VRho q =
        -beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) +
          beta * Real.exp (beta * q 0) * (Real.besselJ 1 (beta * q 1) / q 1)) ∧
      (beta ≠ 0 → q 1 ≠ 0 → partialDeriv 1 VRho q =
        -beta ^ 2 * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 1 (beta * q 1) / (beta * q 1))) := by
  intro V₀ VRho
  have hpe := partialDeriv_exp_mul_coord0 beta q
  have hpj0 := partialDeriv_besselJ_nat_mul_coord1 0 beta q
  have hpj1 := partialDeriv_besselJ_nat_mul_coord1 1 beta q
  simp only [Nat.cast_zero, (hasDerivAt_besselJ_zero (beta * q 1)).deriv] at hpj0
  simp only [Nat.cast_one, (hasDerivAt_besselJ_one_sub_div (beta * q 1)).deriv] at hpj1
  have hV0_eq : V₀ = fun p : Vec2 ↦ beta * (Real.exp (beta * p 0) * Real.besselJ 0 (beta * p 1)) :=
    funext fun p ↦ by simp [V₀, harmBesselVelPair]; ring
  have hVR_eq : VRho = fun p : Vec2 ↦
      (-beta) * (Real.exp (beta * p 0) * Real.besselJ 1 (beta * p 1)) :=
    funext fun p ↦ by simp [VRho, harmBesselVelPair]; ring
  have hd0_V0 : partialDeriv 0 V₀ q =
      beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) := by
    rw [hV0_eq, partialDeriv_const_exp_besselJ0 beta beta 0 q, hpe.1, hpj0.1]; ring
  have hd1_V0 : partialDeriv 1 V₀ q =
      -beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) := by
    rw [hV0_eq, partialDeriv_const_exp_besselJ0 beta beta 1 q, hpe.2, hpj0.2]; ring
  have hd0_VR : partialDeriv 0 VRho q =
      -beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) := by
    rw [hVR_eq, partialDeriv_const_exp_besselJ1 (-beta) beta 0 q, hpe.1, hpj1.1]; ring
  have hd1_VR : partialDeriv 1 VRho q =
      -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
        (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1)) := by
    rw [hVR_eq, partialDeriv_const_exp_besselJ1 (-beta) beta 1 q, hpe.2, hpj1.2]; ring
  have hrec := Real.two_mul_self_mul_besselJ 1 (beta * q 1)
  norm_num at hrec
  refine ⟨hd0_V0, hd1_V0, hd0_VR, hd1_VR, fun hq1 ↦ ?_, fun hbeta hq1 ↦ ?_⟩
  · rw [hd1_VR]
    have hdiff : Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1) =
        2 * Real.besselJ 0 (beta * q 1) -
          (beta * q 1 * Real.besselJ 0 (beta * q 1) +
            beta * q 1 * Real.besselJ 2 (beta * q 1)) / (beta * q 1) +
          (beta * q 1 * Real.besselJ 0 (beta * q 1) +
            beta * q 1 * Real.besselJ 2 (beta * q 1)) / (beta * q 1) -
          2 * Real.besselJ 0 (beta * q 1) + Real.besselJ 0 (beta * q 1) -
          Real.besselJ 2 (beta * q 1) := by ring
    by_cases hbeta : beta = 0
    · subst hbeta; simp
    · have hbz : beta * q 1 ≠ 0 := mul_ne_zero hbeta hq1
      have hj2 : Real.besselJ 2 (beta * q 1) =
          2 * Real.besselJ 1 (beta * q 1) / (beta * q 1) - Real.besselJ 0 (beta * q 1) := by
        field_simp [hbz]; linarith
      rw [hj2]; field_simp [hq1]; ring
  · have hbz : beta * q 1 ≠ 0 := mul_ne_zero hbeta hq1
    have hj2 : Real.besselJ 2 (beta * q 1) =
        2 * Real.besselJ 1 (beta * q 1) / (beta * q 1) - Real.besselJ 0 (beta * q 1) := by
      field_simp [hbz]; linarith
    rw [hd1_VR, hj2]; field_simp [hbz]; ring

/-- For any $\beta \in \mathbb{R}$ and any domain $D \subset \mathbb{R}^2$,
`(q ↦ harmBesselPot beta (q 0) (q 1))` solves the $\alpha = 0$ elliptic EPD equation
(`EPD equation-0`, `Bryukhov-arXiv-15Sep26-3D.tex` line 1485). -/
theorem harmBesselPot_isEllipticEPDOn_zero (beta : ℝ) (D : Set Vec2) :
    IsEllipticEPDOn 0 (fun q : Vec2 ↦ harmBesselPot beta (q 0) (q 1)) D := by
  intro q _
  obtain ⟨_, hp1, hp00, hp11⟩ := harmBesselPot_partials beta q
  have hrec := Real.two_mul_self_mul_besselJ 1 (beta * q 1)
  norm_num at hrec
  rw [hp00, hp11, hp1, harmBesselVelPair_snd_apply]
  have hfactor : q 1 * (beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) +
        -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1))) -
      (0 - 1) * (-beta * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1)) =
      Real.exp (beta * q 0) * (beta / 2) *
        (beta * q 1 * Real.besselJ 0 (beta * q 1) + beta * q 1 * Real.besselJ 2 (beta * q 1) -
          2 * Real.besselJ 1 (beta * q 1)) := by ring
  rw [hfactor, ← hrec, sub_self, mul_zero]

/-- Off the $x_0$-axis (`0 < cylRho x`), the 3D pullback `pullbackCyl (fun q ↦ harmBesselPot
beta (q 0) (q 1))` is $C^2$, has gradient `harmBesselVel beta x`, and is harmonic ($\Delta h = 0$).
-/
theorem harmBesselPot_pullback_gradient_and_harmonic (beta : ℝ) {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hρ : ∀ x ∈ Λ, 0 < cylRho x) :
    let h := pullbackCyl (fun q : Vec2 ↦ harmBesselPot beta (q 0) (q 1))
    ContDiffOn ℝ 2 h Λ ∧
      (∀ x ∈ Λ, gradient h x = harmBesselVel beta x) ∧
      (∀ x ∈ Λ, (Laplacian.laplacian h) x = 0) := by
  intro h
  let g : Vec2 → ℝ := fun q ↦ harmBesselPot beta (q 0) (q 1)
  let meridianMap : Vec3 → Vec2 := fun x ↦ vec2 (x 0) (cylRho x)
  have hg_cd : ContDiffOn ℝ 2 g (meridianMap '' Λ) :=
    ((harmBesselPot_contDiff beta).of_le (by simp)).contDiffOn
  have hepd : IsEllipticEPDOn 0 g (meridianMap '' Λ) :=
    harmBesselPot_isEllipticEPDOn_zero beta _
  have hax := (isAxialHyperbolicPotentialOn_pullback_iff_isEllipticEPDOn
    (D := meridianMap '' Λ) hΛ hρ (fun x hx ↦ ⟨x, hx, rfl⟩) (fun _ hq ↦ hq) hg_cd).mpr hepd
  have hpb_cd : ContDiffOn ℝ 2 h Λ := fun x hx ↦ by
    have hD : IsOpen (meridianMap '' Λ) := isOpen_image_vec2_cylRho hΛ hρ
    have hsq : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
      rw [← cylRho_sq]; exact (sq_pos_of_pos (hρ x hx)).ne'
    have hρ_cd : ContDiffAt ℝ 2 cylRho x :=
      (Real.contDiffAt_sqrt hsq).comp x
        ((((coord3CLM 1).contDiff.pow 2).add
          ((coord3CLM 2).contDiff.pow 2)).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))
    have hm_cd : ContDiffAt ℝ 2 (fun y : Vec3 ↦ vec2 (y 0) (cylRho y)) x := by
      have hc0 : ContDiffAt ℝ 2 (fun y : Vec3 ↦
          y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x :=
        (coord3CLM 0).contDiff.contDiffAt.smul contDiffAt_const
      have hc1 : ContDiffAt ℝ 2 (fun y : Vec3 ↦
          cylRho y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := hρ_cd.smul contDiffAt_const
      refine (hc0.add hc1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      apply ext_vec2 <;> simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
    exact (((harmBesselPot_contDiff beta).of_le (by simp)).contDiffAt.comp x hm_cd).contDiffWithinAt
  have hgrad : ∀ x ∈ Λ, gradient h x = harmBesselVel beta x := fun x hx ↦ by
    have hρx := hρ x hx
    have hsq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hρx
    have hρ_da : DifferentiableAt ℝ cylRho x :=
      ((Real.contDiffAt_sqrt hsq_pos.ne').comp x
        ((((coord3CLM 1).contDiff.pow 2).add
          ((coord3CLM 2).contDiff.pow 2)).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))).differentiableAt two_ne_zero
    have he_da : DifferentiableAt ℝ (fun y : Vec3 ↦ Real.exp (beta * y 0)) x :=
      (Real.contDiff_exp.comp (contDiff_const.mul (coord3CLM 0).contDiff)).differentiable
        (n := 1) one_ne_zero x
    have hj_da : DifferentiableAt ℝ (fun y : Vec3 ↦ Real.besselJ 0 (beta * cylRho y)) x := by
      have hcd : ContDiff ℝ ∞ (Real.besselJ 0) := by
        simpa [Nat.cast_zero] using Real.contDiff_besselJ_natCast 0
      exact (hcd.differentiable (by simp) _).comp x (hρ_da.const_mul beta)
    obtain ⟨hpe0, hpe1, hpe2⟩ := partialDeriv_exp_mul_coord3_0 beta x
    have hρ_p : ∀ i : Fin 3, partialDeriv i cylRho x =
        (if i = 0 then 0 else x i / cylRho x) := fun i ↦ by
      have hpoly_fd : HasFDerivAt (fun y : Vec3 ↦ y 1 ^ 2 + y 2 ^ 2)
          ((coord3CLM 1 x • coord3CLM 1 + coord3CLM 1 x • coord3CLM 1) +
            (coord3CLM 2 x • coord3CLM 2 + coord3CLM 2 x • coord3CLM 2)) x := by
        simp only [sq]
        exact ((coord3CLM 1).hasFDerivAt.mul (coord3CLM 1).hasFDerivAt).add
          ((coord3CLM 2).hasFDerivAt.mul (coord3CLM 2).hasFDerivAt)
      have hs := Real.hasDerivAt_sqrt hsq_pos.ne'
      change partialDeriv i (fun y : Vec3 ↦ Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) x = _
      rw [partialDeriv_comp_real i hs.differentiableAt hpoly_fd.differentiableAt, hs.deriv,
        ← cylRho_def, partialDeriv_def, hpoly_fd.fderiv]
      fin_cases i <;> simp [coord3CLM, EuclideanSpace.proj]
      · field_simp [hρx.ne']; ring
      · field_simp [hρx.ne']; ring
    have hpj : ∀ i : Fin 3, partialDeriv i (fun y : Vec3 ↦ Real.besselJ 0 (beta * cylRho y)) x =
        -beta * Real.besselJ 1 (beta * cylRho x) * partialDeriv i cylRho x := fun i ↦ by
      have hb : HasDerivAt (fun t : ℝ ↦ Real.besselJ 0 (beta * t))
          (-Real.besselJ 1 (beta * cylRho x) * beta) (cylRho x) :=
        (hasDerivAt_besselJ_zero (beta * cylRho x)).comp (cylRho x)
          (((hasDerivAt_id' (cylRho x)).const_mul beta).congr_deriv (by ring))
      rw [partialDeriv_comp_real i hb.differentiableAt hρ_da, hb.deriv]; ring
    apply ext_vec3
    · rw [gradient_apply_eq_partialDeriv]
      change partialDeriv 0 (fun y : Vec3 ↦
        Real.exp (beta * y 0) * Real.besselJ 0 (beta * cylRho y)) x = _
      rw [partialDeriv_mul 0 he_da hj_da, hpe0, hpj 0, hρ_p 0]
      simp
    · rw [gradient_apply_eq_partialDeriv]
      change partialDeriv 1 (fun y : Vec3 ↦
        Real.exp (beta * y 0) * Real.besselJ 0 (beta * cylRho y)) x = _
      rw [partialDeriv_mul 1 he_da hj_da, hpe1, hpj 1, hρ_p 1]
      simp; ring
    · rw [gradient_apply_eq_partialDeriv]
      change partialDeriv 2 (fun y : Vec3 ↦
        Real.exp (beta * y 0) * Real.besselJ 0 (beta * cylRho y)) x = _
      rw [partialDeriv_mul 2 he_da hj_da, hpe2, hpj 2, hρ_p 2]
      simp; ring
  have hlap : ∀ x ∈ Λ, (Laplacian.laplacian h) x = 0 := fun x hx ↦ by
    have h0 := hax x hx
    simp only [zero_mul, sub_zero, ← cylRho_sq] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hρ x hx).ne')
  exact ⟨hpb_cd, hgrad, hlap⟩

/-- `harmBesselVelPair beta` solves the $\alpha = 0$ meridional velocity system
`IsMeridionalVelocityPairOn 0` on any set $U \subset \mathbb{R}^2$. -/
theorem harmBesselVelPair_isMeridionalVelocityPairOn (beta : ℝ) (U : Set Vec2) :
    IsMeridionalVelocityPairOn 0 (harmBesselVelPair beta).1 (harmBesselVelPair beta).2 U := by
  rw [isMeridionalVelocityPairOn_zero_iff]
  intro q _
  obtain ⟨hd0_V0, hd1_V0, hd0_VR, hd1_VR, _, _⟩ := harmBesselVelPair_partials beta q
  have hrec := Real.two_mul_self_mul_besselJ 1 (beta * q 1)
  norm_num at hrec
  refine ⟨?_, by rw [hd1_V0, hd0_VR]⟩
  rw [hd0_V0, hd1_VR, harmBesselVelPair_snd_apply]
  have hfactor : q 1 * (beta ^ 2 * Real.exp (beta * q 0) * Real.besselJ 0 (beta * q 1) +
        -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1))) +
      -beta * Real.exp (beta * q 0) * Real.besselJ 1 (beta * q 1) =
      Real.exp (beta * q 0) * (beta / 2) *
        (beta * q 1 * Real.besselJ 0 (beta * q 1) + beta * q 1 * Real.besselJ 2 (beta * q 1) -
          2 * Real.besselJ 1 (beta * q 1)) := by ring
  rw [hfactor, ← hrec, sub_self, mul_zero]

/-- For every $\beta \in \mathbb{R}$, on any simply connected open domain
$\Lambda \subset \{x \in \mathbb{R}^3 \mid x_1 \ne 0 \land x_2 \ne 0\}$, `harmBesselVel beta` is
a harmonic meridional mapping of the second kind (and `conjField3 (harmBesselVel beta)` is a
harmonic meridional mapping of the first kind). -/
theorem harmBesselVel_isHarmonicMeridionalSecondKind (beta : ℝ) {Λ : Set Vec3}
    (hopen : IsOpen Λ) (hsc : IsSimplyConnected Λ) (hnz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) :
    IsHarmonicMeridionalSecondKind (harmBesselVel beta) Λ ∧
      IsHarmonicMeridionalFirstKind (conjField3 (harmBesselVel beta)) Λ := by
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl (hnz x hx).1)
  let U : Set Vec2 := {q : Vec2 | 0 < q 1}
  have hU : IsOpen U := isOpen_lt continuous_const (coord2CLM 1).continuous
  have hcd_pair := harmBesselVelPair_contDiff beta
  have hV0 : ContDiffOn ℝ 1 (harmBesselVelPair beta).1 U :=
    (hcd_pair.1.of_le (by simp)).contDiffOn
  have hVR : ContDiffOn ℝ 1 (harmBesselVelPair beta).2 U :=
    (hcd_pair.2.of_le (by simp)).contDiffOn
  have hcd_V : ContDiffOn ℝ 1 (harmBesselVel beta) Λ :=
    contDiffOn_meridionalField3 hρ hU (fun x hx ↦ hρ x hx) hV0 hVR
  have hCyl_all := (meridionalField3_isCylLayered_and_jacobian (α := 0) hU (fun _ h ↦ h) hV0
    hVR).1.mpr (harmBesselVelPair_isMeridionalVelocityPairOn beta U)
  have hRiesz : IsRieszFieldOn (harmBesselVel beta) Λ := fun x hx ↦ by
    obtain ⟨hdiv, hcurl⟩ := hCyl_all x (hρ x hx)
    change div3 (meridionalField3 (harmBesselVelPair beta).1 (harmBesselVelPair beta).2) x = 0 ∧
      curl3 (meridionalField3 (harmBesselVelPair beta).1 (harmBesselVelPair beta).2) x = 0
    simpa only [zero_mul, sub_zero] using And.intro hdiv hcurl
  have hm2 : IsHarmonicMeridionalSecondKind (harmBesselVel beta) Λ :=
    (isHarmonicMeridionalSecondKind_iff_isRieszFieldOn _ _).mpr
      ⟨hopen, hsc, hnz, hcd_V, hRiesz, fun x _ ↦ by simp; ring⟩
  exact ⟨hm2, (isHarmonicMeridionalSecondKind_iff_firstKind_conjField3 _ _).mp hm2⟩

/-! ### 4. Reduced Streamline ODEs and Empty Zero Set -/

/-- Exact condition for $V_0(x) \ne 0$: `harmBesselVel beta x 0 ≠ 0` iff $\beta \ne 0$ and
$J_0(\beta \rho(x)) \ne 0$. -/
theorem harmBesselVel_zero_ne_zero_iff (beta : ℝ) (x : Vec3) :
    harmBesselVel beta x 0 ≠ 0 ↔ beta ≠ 0 ∧ Real.besselJ 0 (beta * cylRho x) ≠ 0 := by
  rw [harmBesselVel_apply_zero, ne_eq, mul_eq_zero, mul_eq_zero, not_or, not_or,
    and_iff_left (Real.exp_pos _).ne']

/-- Explicit ratios $V_1/V_0$ and $V_2/V_0$ when $\beta \ne 0$ and $J_0(\beta \rho(x)) \ne 0$. -/
theorem harmBesselVel_ratio_eq {beta : ℝ} (hbeta : beta ≠ 0) {x : Vec3}
    (hJ0 : Real.besselJ 0 (beta * cylRho x) ≠ 0) :
    harmBesselVel beta x 1 / harmBesselVel beta x 0 =
        -(x 1 * Real.besselJ 1 (beta * cylRho x)) /
          (cylRho x * Real.besselJ 0 (beta * cylRho x)) ∧
      harmBesselVel beta x 2 / harmBesselVel beta x 0 =
        -(x 2 * Real.besselJ 1 (beta * cylRho x)) /
          (cylRho x * Real.besselJ 0 (beta * cylRho x)) := by
  have hV0_ne : harmBesselVel beta x 0 ≠ 0 :=
    (harmBesselVel_zero_ne_zero_iff beta x).mpr ⟨hbeta, hJ0⟩
  have hcancel : ∀ a : ℝ,
      (-(a * Real.besselJ 1 (beta * cylRho x)) /
          (cylRho x * Real.besselJ 0 (beta * cylRho x))) *
        (beta * Real.exp (beta * x 0) * Real.besselJ 0 (beta * cylRho x)) =
      a / cylRho x * (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) := by
    intro a
    calc (-(a * Real.besselJ 1 (beta * cylRho x)) /
            (cylRho x * Real.besselJ 0 (beta * cylRho x))) *
          (beta * Real.exp (beta * x 0) * Real.besselJ 0 (beta * cylRho x))
        = (-(a * Real.besselJ 1 (beta * cylRho x)) * (beta * Real.exp (beta * x 0)) *
            Real.besselJ 0 (beta * cylRho x)) /
            (cylRho x * Real.besselJ 0 (beta * cylRho x)) := by ring
      _ = -(a * Real.besselJ 1 (beta * cylRho x)) * (beta * Real.exp (beta * x 0)) /
            cylRho x := mul_div_mul_right _ _ hJ0
      _ = a / cylRho x * (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) := by
            ring
  refine ⟨(div_eq_iff hV0_ne).mpr ?_, (div_eq_iff hV0_ne).mpr ?_⟩
  · simp only [harmBesselVel_apply_zero, harmBesselVel_apply_one]; exact (hcancel (x 1)).symm
  · simp only [harmBesselVel_apply_zero, harmBesselVel_apply_two]; exact (hcancel (x 2)).symm

/-- Reduced streamline ODEs (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1613–1619): along any
integral curve of `harmBesselVel beta` where $\beta \ne 0$ and $J_0(\beta \rho) \ne 0$,
$\frac{dx_1}{dx_0} = -\frac{x_1 J_1(\beta \rho)}{\rho J_0(\beta \rho)}$ and
$\frac{dx_2}{dx_0} = -\frac{x_2 J_1(\beta \rho)}{\rho J_0(\beta \rho)}$. -/
theorem harmBesselVel_streamline_reduced_dx0 {beta : ℝ} (hbeta : beta ≠ 0)
    {γ : ℝ → Vec3} {I : Set ℝ} {x₁ x₂ : ℝ → ℝ} (hI : IsOpen I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (harmBesselVel beta (γ t)) t)
    (hJ0 : ∀ t ∈ I, Real.besselJ 0 (beta * cylRho (γ t)) ≠ 0)
    (hx₁ : ∀ t ∈ I, x₁ (γ t 0) = γ t 1) (hx₂ : ∀ t ∈ I, x₂ (γ t 0) = γ t 2)
    (hx₁_diff : ∀ t ∈ I, DifferentiableAt ℝ x₁ (γ t 0))
    (hx₂_diff : ∀ t ∈ I, DifferentiableAt ℝ x₂ (γ t 0)) :
    ∀ t ∈ I,
      deriv x₁ (γ t 0) =
        -(γ t 1 * Real.besselJ 1 (beta * cylRho (γ t))) /
          (cylRho (γ t) * Real.besselJ 0 (beta * cylRho (γ t))) ∧
      deriv x₂ (γ t 0) =
        -(γ t 2 * Real.besselJ 1 (beta * cylRho (γ t))) /
          (cylRho (γ t) * Real.besselJ 0 (beta * cylRho (γ t))) := by
  have hV0 : ∀ t ∈ I, harmBesselVel beta (γ t) 0 ≠ 0 := fun t ht ↦
    (harmBesselVel_zero_ne_zero_iff beta (γ t)).mpr ⟨hbeta, hJ0 t ht⟩
  have hred := streamline_reduced_dx0 (V := fun _ ↦ harmBesselVel beta) (μ := 0) hI hγ hV0
    hx₁ hx₂ hx₁_diff hx₂_diff
  intro t ht
  obtain ⟨hd1, hd2⟩ := hred t ht
  obtain ⟨hr1, hr2⟩ := harmBesselVel_ratio_eq hbeta (hJ0 t ht)
  exact ⟨hd1.trans hr1, hd2.trans hr2⟩

/-- Local inverse-function-theorem existence for the reduced streamline ODEs of
`harmBesselVel beta` when $\beta \ne 0$, $\rho(\gamma(t)) > 0$ on open $I$, and
$J_0(\beta \rho(\gamma(t_0))) \ne 0$. -/
theorem exists_harmBesselVel_streamline_reduced_dx0_local {beta : ℝ} (hbeta : beta ≠ 0)
    {γ : ℝ → Vec3} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (harmBesselVel beta (γ t)) t)
    (hρ : ∀ t ∈ I, 0 < cylRho (γ t))
    (hJ0 : Real.besselJ 0 (beta * cylRho (γ t₀)) ≠ 0) :
    ∃ (U J : Set ℝ) (x₁ x₂ : ℝ → ℝ),
      IsOpen U ∧ γ t₀ 0 ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ J ⊆ I ∧
      (∀ t ∈ J, γ t 0 ∈ U ∧ x₁ (γ t 0) = γ t 1 ∧ x₂ (γ t 0) = γ t 2) ∧
      ContDiffOn ℝ 1 x₁ U ∧ ContDiffOn ℝ 1 x₂ U ∧
      (∀ t ∈ J,
        deriv x₁ (γ t 0) =
          -(γ t 1 * Real.besselJ 1 (beta * cylRho (γ t))) /
            (cylRho (γ t) * Real.besselJ 0 (beta * cylRho (γ t))) ∧
        deriv x₂ (γ t 0) =
          -(γ t 2 * Real.besselJ 1 (beta * cylRho (γ t))) /
            (cylRho (γ t) * Real.besselJ 0 (beta * cylRho (γ t)))) := by
  have hγ_cont : ContinuousOn γ I := fun t ht ↦ (hγ t ht).continuousAt.continuousWithinAt
  have hV_open : IsOpen {x : Vec3 | 0 < cylRho x} :=
    isOpen_lt continuous_const
      (Real.continuous_sqrt.comp
        (((coord3CLM 1).continuous.pow 2).add ((coord3CLM 2).continuous.pow 2)))
  have hV_cont_on : ContinuousOn (harmBesselVel beta) {x : Vec3 | 0 < cylRho x} := by
    let U2 : Set Vec2 := {q : Vec2 | 0 < q 1}
    have hU2 : IsOpen U2 := isOpen_lt continuous_const (coord2CLM 1).continuous
    have hcd := harmBesselVelPair_contDiff beta
    exact (contDiffOn_meridionalField3 (fun _ h ↦ h) hU2 (fun _ h ↦ h)
      (hcd.1.of_le (by simp)).contDiffOn
      (hcd.2.of_le (by simp)).contDiffOn).continuousOn
  have hV_comp : ContinuousOn (fun t ↦ harmBesselVel beta (γ t)) I :=
    hV_cont_on.comp hγ_cont fun t ht ↦ hρ t ht
  have hV0 : harmBesselVel beta (γ t₀) 0 ≠ 0 :=
    (harmBesselVel_zero_ne_zero_iff beta (γ t₀)).mpr ⟨hbeta, hJ0⟩
  obtain ⟨U, J, x₁, x₂, hU, hx0U, hJ, ht0J, hJI, hgraph, hV0_U, hx1_cd, hx2_cd, hred, _⟩ :=
    exists_streamline_reduced_dx0_local (V := fun _ ↦ harmBesselVel beta) (μ := 0)
      hI ht₀ hγ hV_comp hV0
  refine ⟨U, J, x₁, x₂, hU, hx0U, hJ, ht0J, hJI, hgraph, hx1_cd, hx2_cd, fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hred t ht
  have hJ0_t : Real.besselJ 0 (beta * cylRho (γ t)) ≠ 0 := by
    have hne : harmBesselVel beta (γ t) 0 ≠ 0 := by
      have hV0U : harmBesselVel beta (vec3 (γ t 0) (x₁ (γ t 0)) (x₂ (γ t 0))) 0 ≠ 0 :=
        hV0_U (γ t 0) (hgraph t ht).1
      have heq : vec3 (γ t 0) (x₁ (γ t 0)) (x₂ (γ t 0)) = γ t := by
        rw [(hgraph t ht).2.1, (hgraph t ht).2.2, vec3_eta]
      rwa [heq] at hV0U
    exact ((harmBesselVel_zero_ne_zero_iff beta (γ t)).mp hne).2
  obtain ⟨hr1, hr2⟩ := harmBesselVel_ratio_eq hbeta hJ0_t
  exact ⟨hd1.trans hr1, hd2.trans hr2⟩

/-- Sharp characterization of zeros of `harmBesselVel beta x` off the $x_0$-axis: for
`0 < cylRho x`, `harmBesselVel beta x = 0` iff $\beta = 0$. -/
theorem harmBesselVel_eq_zero_iff {beta : ℝ} {x : Vec3} (hx : 0 < cylRho x) :
    harmBesselVel beta x = 0 ↔ beta = 0 := by
  constructor
  · intro h0
    by_contra hbeta
    have hc0 : harmBesselVel beta x 0 = 0 := by rw [h0]; rfl
    have hc1 : harmBesselVel beta x 1 = 0 := by rw [h0]; rfl
    have hc2 : harmBesselVel beta x 2 = 0 := by rw [h0]; rfl
    simp only [harmBesselVel_apply_zero, harmBesselVel_apply_one,
      harmBesselVel_apply_two] at hc0 hc1 hc2
    have hexp : Real.exp (beta * x 0) ≠ 0 := (Real.exp_pos _).ne'
    have hJ0 : Real.besselJ 0 (beta * cylRho x) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left (mul_ne_zero hbeta hexp)
    have hvr : -beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x) = 0 := by
      rcases (cylRho_pos_iff x).mp hx with hx1 | hx2
      · exact (mul_eq_zero.mp hc1).resolve_left (div_ne_zero hx1 hx.ne')
      · exact (mul_eq_zero.mp hc2).resolve_left (div_ne_zero hx2 hx.ne')
    have hJ1 : Real.besselJ 1 (beta * cylRho x) = 0 :=
      (mul_eq_zero.mp hvr).resolve_left (mul_ne_zero (neg_ne_zero.mpr hbeta) hexp)
    exact besselJ_zero_one_no_common_zero (mul_ne_zero hbeta hx.ne') ⟨hJ0, hJ1⟩
  · rintro rfl
    apply ext_vec3 <;> simp

/-- On any nonempty subset $\Lambda \subset \{\rho > 0\}$, the zero set of `harmBesselVel beta`
in $\Lambda$ is empty if and only if $\beta \ne 0$. -/
theorem harmBesselVel_zeroSet_empty_iff (beta : ℝ) {Λ : Set Vec3} (hΛ_ne : Λ.Nonempty)
    (hΛ_pos : ∀ x ∈ Λ, 0 < cylRho x) :
    {x ∈ Λ | harmBesselVel beta x = 0} = ∅ ↔ beta ≠ 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h hbeta ↦ ?_, fun hbeta x ⟨hxΛ, hx0⟩ ↦
    hbeta ((harmBesselVel_eq_zero_iff (hΛ_pos x hxΛ)).mp hx0)⟩
  obtain ⟨x, hx⟩ := hΛ_ne
  exact h x ⟨hx, (harmBesselVel_eq_zero_iff (hΛ_pos x hx)).mpr hbeta⟩

/-! ### 5. Jacobian Matrix, Characteristic Roots, and Degenerate Points -/

/-- Exact eigenvalue $\lambda_0 = -\beta e^{\beta x_0} J_1(\beta \rho) / \rho$ of
$\mathbf{J}(\vec V)(x)$. -/
def harmBesselEig0 (beta : ℝ) (x : Vec3) : ℝ :=
  -beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / cylRho x)

/-- Unfolding lemma for `harmBesselEig0`. -/
theorem harmBesselEig0_def (beta : ℝ) (x : Vec3) :
    harmBesselEig0 beta x =
      -beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / cylRho x) :=
  by rfl

/-- Exact discriminant radicand inside $\lambda_{1,2}$ (written with $\beta^2$ inside the
radicand so the formula holds for all $\beta \in \mathbb{R}$). -/
def harmBesselEigRad (beta : ℝ) (x : Vec3) : ℝ :=
  let ρ := cylRho x
  let j₀ := Real.besselJ 0 (beta * ρ)
  let j₁ := Real.besselJ 1 (beta * ρ)
  let j₂ := Real.besselJ 2 (beta * ρ)
  beta ^ 2 * ((beta ^ 2 + 1 / (4 * ρ ^ 2)) * j₁ ^ 2 +
    beta * j₁ / (2 * ρ) * (j₀ - j₂) + beta ^ 2 / 4 * (j₀ - j₂) ^ 2)

/-- Unfolding lemma for `harmBesselEigRad`. -/
theorem harmBesselEigRad_def (beta : ℝ) (x : Vec3) :
    harmBesselEigRad beta x =
      let ρ := cylRho x
      let j₀ := Real.besselJ 0 (beta * ρ)
      let j₁ := Real.besselJ 1 (beta * ρ)
      let j₂ := Real.besselJ 2 (beta * ρ)
      beta ^ 2 * ((beta ^ 2 + 1 / (4 * ρ ^ 2)) * j₁ ^ 2 +
        beta * j₁ / (2 * ρ) * (j₀ - j₂) + beta ^ 2 / 4 * (j₀ - j₂) ^ 2) :=
  by rfl

/-- True eigenvalue $\lambda_1$ (plus branch) of $\mathbf{J}(\vec V)(x)$:
$\lambda_1 = +\beta e^{\beta x_0} \frac{J_1(\beta \rho)}{2\rho} + e^{\beta x_0} \sqrt{\dots}$
(correcting the sign error on the leading term in `Bryukhov-arXiv-15Sep26-3D.tex` line 1643). -/
def harmBesselEig1 (beta : ℝ) (x : Vec3) : ℝ :=
  beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) +
    Real.exp (beta * x 0) * Real.sqrt (harmBesselEigRad beta x)

/-- Unfolding lemma for `harmBesselEig1`. -/
theorem harmBesselEig1_def (beta : ℝ) (x : Vec3) :
    harmBesselEig1 beta x =
      beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) +
        Real.exp (beta * x 0) * Real.sqrt (harmBesselEigRad beta x) :=
  by rfl

/-- True eigenvalue $\lambda_2$ (minus branch) of $\mathbf{J}(\vec V)(x)$:
$\lambda_2 = +\beta e^{\beta x_0} \frac{J_1(\beta \rho)}{2\rho} - e^{\beta x_0} \sqrt{\dots}$. -/
def harmBesselEig2 (beta : ℝ) (x : Vec3) : ℝ :=
  beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) -
    Real.exp (beta * x 0) * Real.sqrt (harmBesselEigRad beta x)

/-- Unfolding lemma for `harmBesselEig2`. -/
theorem harmBesselEig2_def (beta : ℝ) (x : Vec3) :
    harmBesselEig2 beta x =
      beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) -
        Real.exp (beta * x 0) * Real.sqrt (harmBesselEigRad beta x) :=
  by rfl

/-- Exact identification of $\mathbf{J}(\mathrm{harmBesselVel}\;\beta)(x)$ with
`meridionalJacobianMatrix 0` off the $x_0$-axis. -/
theorem harmBesselVel_jacobian_eq (beta : ℝ) {x : Vec3} (hx : 0 < cylRho x) :
    let vr := -beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)
    let d₀vr := -beta ^ 2 * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)
    let d₁vr := -(beta ^ 2 / 2) * Real.exp (beta * x 0) *
      (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))
    jacobianMatrix (harmBesselVel beta) x =
      meridionalJacobianMatrix 0 (x 1) (x 2) vr d₀vr d₁vr := by
  let U : Set Vec2 := {q : Vec2 | 0 < q 1}
  have hU : IsOpen U := isOpen_lt continuous_const (coord2CLM 1).continuous
  have hcd := harmBesselVelPair_contDiff beta
  have hjac := (meridionalField3_isCylLayered_and_jacobian (α := 0) hU (fun _ h ↦ h)
    (hcd.1.of_le (by simp)).contDiffOn (hcd.2.of_le (by simp)).contDiffOn).2 x hx
    (harmBesselVelPair_isMeridionalVelocityPairOn beta U)
  obtain ⟨_, _, hd0_VR, hd1_VR, _, _⟩ :=
    harmBesselVelPair_partials beta (vec2 (x 0) (cylRho x))
  change jacobianMatrix (harmBesselVel beta) x = _ at hjac
  rw [hjac, hd0_VR, hd1_VR]
  rfl

/-- Exact characteristic roots `harmBesselEig0, harmBesselEig1, harmBesselEig2`, nonnegative-$\beta$
radical factorization, and trace-zero identity $\lambda_0 + \lambda_1 + \lambda_2 = 0$ for
$\mathbf{J}(\mathrm{harmBesselVel}\;\beta)(x)$ when $\rho(x) > 0$. -/
theorem harmBesselVel_jacobian_roots_and_trace (beta : ℝ) {x : Vec3} (hx : 0 < cylRho x) :
    (jacobianMatrix (harmBesselVel beta) x).charpoly.roots =
        {harmBesselEig0 beta x, harmBesselEig1 beta x, harmBesselEig2 beta x} ∧
      harmBesselEig0 beta x + harmBesselEig1 beta x + harmBesselEig2 beta x = 0 ∧
      (0 ≤ beta →
        harmBesselEig1 beta x =
          beta * Real.exp (beta * x 0) * (Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) +
            beta * Real.exp (beta * x 0) * Real.sqrt
              ((beta ^ 2 + 1 / (4 * cylRho x ^ 2)) * Real.besselJ 1 (beta * cylRho x) ^ 2 +
                beta * Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x) *
                  (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) +
                beta ^ 2 / 4 *
                  (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) ^ 2)) := by
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hroots := meridionalJacobianMatrix_zero_roots_and_det
    (vr := -beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x))
    (d₀vr := -beta ^ 2 * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x))
    (d₁vr := -(beta ^ 2 / 2) * Real.exp (beta * x 0) *
      (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) hρ_sq_pos
  have hρ_eq : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = cylRho x := rfl
  have hrad_eq :
      (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x)) ^ 2 +
        (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x) / cylRho x) *
          (-(beta ^ 2 / 2) * Real.exp (beta * x 0) *
            (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) +
        (-beta ^ 2 * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) ^ 2 +
        (-(beta ^ 2 / 2) * Real.exp (beta * x 0) *
          (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) ^ 2 =
      Real.exp (beta * x 0) ^ 2 * harmBesselEigRad beta x := by
    dsimp only [harmBesselEigRad]; ring
  have hsqrt_exp :
      Real.sqrt (Real.exp (beta * x 0) ^ 2 * harmBesselEigRad beta x) =
        Real.exp (beta * x 0) * Real.sqrt (harmBesselEigRad beta x) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have heig0 :
      (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) / cylRho x =
        harmBesselEig0 beta x := by
    dsimp only [harmBesselEig0]; ring
  have heig1 :
      -((-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) / (2 * cylRho x)) +
          Real.sqrt (Real.exp (beta * x 0) ^ 2 * harmBesselEigRad beta x) =
        harmBesselEig1 beta x := by
    rw [hsqrt_exp]; dsimp only [harmBesselEig1]; ring
  have heig2 :
      -((-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) / (2 * cylRho x)) -
          Real.sqrt (Real.exp (beta * x 0) ^ 2 * harmBesselEigRad beta x) =
        harmBesselEig2 beta x := by
    rw [hsqrt_exp]; dsimp only [harmBesselEig2]; ring
  refine ⟨?_, ?_, fun hbeta ↦ ?_⟩
  · rw [harmBesselVel_jacobian_eq beta hx, hroots.1, hρ_eq, hrad_eq, heig0, heig1, heig2]
  · dsimp only [harmBesselEig0, harmBesselEig1, harmBesselEig2]; ring
  · dsimp only [harmBesselEig1, harmBesselEigRad]
    rw [Real.sqrt_mul (sq_nonneg beta), Real.sqrt_sq hbeta]
    ring

/-- Degenerate-point equivalence (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1651–1658) for
`harmBesselVel beta` when $\rho(x) > 0$: $\det \mathbf{J}(\vec V)(x) = 0$ if and only if
$J_1(\beta \rho) = 0$ or
$\beta J_1^2(\beta \rho) + \frac{J_1(\beta\rho)}{2\rho}[J_0(\beta\rho) - J_2(\beta\rho)] +
\frac{\beta}{4}[J_0(\beta\rho) - J_2(\beta\rho)]^2 = 0$. -/
theorem harmBesselVel_jacobian_det_eq_zero_iff (beta : ℝ) {x : Vec3} (hx : 0 < cylRho x) :
    (jacobianMatrix (harmBesselVel beta) x).det = 0 ↔
      Real.besselJ 1 (beta * cylRho x) = 0 ∨
        beta * Real.besselJ 1 (beta * cylRho x) ^ 2 +
          Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x) *
            (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) +
          beta / 4 *
            (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) ^ 2 = 0 := by
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    rw [← cylRho_sq]; exact sq_pos_of_pos hx
  have hdet := (meridionalJacobianMatrix_zero_roots_and_det
    (vr := -beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x))
    (d₀vr := -beta ^ 2 * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x))
    (d₁vr := -(beta ^ 2 / 2) * Real.exp (beta * x 0) *
      (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) hρ_sq_pos).2
  rw [harmBesselVel_jacobian_eq beta hx, hdet]
  have hρ_eq : Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = cylRho x := rfl
  rw [hρ_eq]
  have hexp : Real.exp (beta * x 0) ≠ 0 := (Real.exp_pos _).ne'
  by_cases hbeta : beta = 0
  · subst hbeta
    simp [Real.besselJ_zero]
  · have hfac1 : -beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x) = 0 ↔
        Real.besselJ 1 (beta * cylRho x) = 0 := by
      rw [mul_eq_zero, or_iff_right (mul_ne_zero (neg_ne_zero.mpr hbeta) hexp)]
    have hfac2 :
        (-beta ^ 2 * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x)) ^ 2 +
            (-(beta ^ 2 / 2) * Real.exp (beta * x 0) *
              (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) ^ 2 +
            (-beta * Real.exp (beta * x 0) * Real.besselJ 1 (beta * cylRho x) / cylRho x) *
              (-(beta ^ 2 / 2) * Real.exp (beta * x 0) *
                (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x))) =
          beta ^ 3 * Real.exp (beta * x 0) ^ 2 *
            (beta * Real.besselJ 1 (beta * cylRho x) ^ 2 +
              Real.besselJ 1 (beta * cylRho x) / (2 * cylRho x) *
                (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) +
              beta / 4 *
                (Real.besselJ 0 (beta * cylRho x) - Real.besselJ 2 (beta * cylRho x)) ^ 2) := by
      ring
    rw [hfac1, hfac2, mul_eq_zero,
      or_iff_right (mul_ne_zero (pow_ne_zero 3 hbeta) (pow_ne_zero 2 hexp))]

/-! ### 6. Disproofs of Printed Formulas and Non-Vacuity Witness -/

/-- The erroneous potential formula $g_{\mathrm{print}}(x_0, \rho) = e^{\beta x_0}
\frac{\cos(\beta \rho)}{\rho}$ printed in `Bryukhov-arXiv-15Sep26-3D.tex` line 1598. -/
def harmBesselPrintedPot (beta : ℝ) (q : Vec2) : ℝ :=
  Real.exp (beta * q 0) * (Real.cos (beta * q 1) / q 1)

/-- Unfolding lemma for `harmBesselPrintedPot`. -/
theorem harmBesselPrintedPot_def (beta : ℝ) (q : Vec2) :
    harmBesselPrintedPot beta q = Real.exp (beta * q 0) * (Real.cos (beta * q 1) / q 1) := by rfl

private lemma besselJ_zero_ge_one_sub_sq_div_four {x : ℝ} (hx : |x| ≤ 2) :
    1 - x ^ 2 / 4 ≤ Real.besselJ 0 x := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j) / (j.factorial * j.factorial)
  have hsum : HasSum f (Real.besselJ 0 x) := by
    simpa [f, add_zero] using Real.hasSum_besselJ_natCast 0 x
  have hs := hsum.summable
  have he : Summable fun k : ℕ ↦ f (2 * k) :=
    hs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hpair_eq : Real.besselJ 0 x = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [← hsum.tsum_eq, ← tsum_even_add_odd he ho, he.tsum_add ho]
  have hx2 : (x / 2) ^ 2 ≤ 1 := by
    have : |x / 2| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    nlinarith [abs_nonneg (x / 2), sq_abs (x / 2)]
  have hnonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := fun k ↦ by
    have hm1_e : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hm1_o : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hm1_e]; norm_num
    have hpow_o : (x / 2) ^ (2 * (2 * k + 1)) = (x / 2) ^ (2 * (2 * k)) * (x / 2) ^ 2 := by
      rw [show 2 * (2 * k + 1) = 2 * (2 * k) + 2 by omega, pow_add]
    have hfac_le : ((2 * k).factorial : ℝ) ^ 2 ≤ ((2 * k + 1).factorial : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.factorial_le (by omega))) 2
    have hpos_e : 0 ≤ (x / 2) ^ (2 * (2 * k)) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hterm :
        (x / 2) ^ (2 * (2 * k)) * (x / 2) ^ 2 /
            (((2 * k + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) ≤
          (x / 2) ^ (2 * (2 * k)) / (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := by
      calc (x / 2) ^ (2 * (2 * k)) * (x / 2) ^ 2 /
            (((2 * k + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))
          ≤ (x / 2) ^ (2 * (2 * k)) * 1 /
              (((2 * k).factorial : ℝ) ^ 2) := by
            gcongr; simpa [sq] using hfac_le
        _ = (x / 2) ^ (2 * (2 * k)) / (((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) := by
            ring
    dsimp only [f]
    rw [hm1_e, hm1_o, hpow_o, one_mul, neg_one_mul, neg_div]
    linarith
  have hle := (he.add ho).le_tsum 0 fun k _ ↦ hnonneg k
  rw [← hpair_eq] at hle
  have hf01 : f 0 + f 1 = 1 - x ^ 2 / 4 := by
    simp only [f, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_one, Nat.factorial_one]
    ring
  linarith

private lemma besselJ_one_pos_half : 0 < Real.besselJ 1 (1 / 2) := by
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (1 / 4 : ℝ) ^ (2 * j + 1) /
    (j.factorial * (j + 1).factorial)
  have hsum : HasSum f (Real.besselJ 1 (1 / 2)) := by
    simpa [f, show (2⁻¹ / 2 : ℝ) = 4⁻¹ by norm_num] using Real.hasSum_besselJ_natCast 1 (1 / 2)
  have hs := hsum.summable
  have he : Summable fun k : ℕ ↦ f (2 * k) :=
    hs.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hs.comp_injective fun _ _ h ↦ by omega
  have hpair_eq : Real.besselJ 1 (1 / 2) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [← hsum.tsum_eq, ← tsum_even_add_odd he ho, he.tsum_add ho]
  have hnonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := fun k ↦ by
    have hm1_e : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hm1_o : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hm1_e]; norm_num
    have hpow_o : (1 / 4 : ℝ) ^ (2 * (2 * k + 1) + 1) =
        (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) * (1 / 16 : ℝ) := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, ← pow_add,
        show 2 * (2 * k + 1) + 1 = 2 * (2 * k) + 1 + 2 by omega]
    have hfac1 : ((2 * k).factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hfac2 : ((2 * k + 1).factorial : ℝ) ≤ ((2 * k + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    have hterm :
        (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) * (1 / 16 : ℝ) /
            (((2 * k + 1).factorial : ℝ) * ((2 * k + 1 + 1).factorial : ℝ)) ≤
          (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) /
            (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
      calc (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) * (1 / 16 : ℝ) /
            (((2 * k + 1).factorial : ℝ) * ((2 * k + 1 + 1).factorial : ℝ))
          ≤ (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) * 1 /
              (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
            gcongr; norm_num
        _ = (1 / 4 : ℝ) ^ (2 * (2 * k) + 1) /
              (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ)) := by ring
    dsimp only [f]
    rw [hm1_e, hm1_o, hpow_o, one_mul, neg_one_mul, neg_div]
    linarith
  have hle := (he.add ho).le_tsum 0 fun k _ ↦ hnonneg k
  rw [← hpair_eq] at hle
  have hf01 : f 0 + f 1 = 31 / 128 := by
    simp only [f, mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, Nat.factorial_one,
      one_mul, mul_one, div_one]
    norm_num
  linarith

/-- Explicit counterexample and universal-negation disproof of the printed potential formula
$g_{\mathrm{print}}(x_0, \rho) = e^{\beta x_0} \cos(\beta \rho)/\rho$
(`Bryukhov-arXiv-15Sep26-3D.tex` line 1598):
1. At $\beta = 1$ and $q = (0, 1)$, the `EPD equation-0` residual evaluates to
   $\sin 1 + \cos 1 > 0 \ne 0$.
2. Universally, $g_{\mathrm{print}}$ fails `IsEllipticEPDOn 0` on $\{q \mid 0 < q_1\}$ even for
   $\beta > 0$.
3. $\cos(1)/1 \ne J_0(1)$ (indeed $\cos 1 < 3/4 \le J_0(1)$), so $g_{\mathrm{print}}$ does not
   coincide with `harmBesselPot`. -/
theorem not_harmBessel_printed_cos_div_rho_epd :
    (let q : Vec2 := vec2 0 1
     q 1 * (partialDeriv 0 (partialDeriv 0 (harmBesselPrintedPot 1)) q +
         partialDeriv 1 (partialDeriv 1 (harmBesselPrintedPot 1)) q) +
       partialDeriv 1 (harmBesselPrintedPot 1) q = Real.sin 1 + Real.cos 1 ∧
     0 < Real.sin 1 + Real.cos 1) ∧
    (¬ ∀ (beta : ℝ) (D : Set Vec2), 0 < beta → IsOpen D → D.Nonempty → (∀ q ∈ D, 0 < q 1) →
      IsEllipticEPDOn 0 (harmBesselPrintedPot beta) D) ∧
    Real.cos 1 / 1 ≠ Real.besselJ 0 1 ∧
    (¬ ∀ (beta x₀ rho : ℝ), 0 < beta → 0 < rho →
      harmBesselPot beta x₀ rho = harmBesselPrintedPot beta (vec2 x₀ rho)) := by
  let q₀ : Vec2 := vec2 0 1
  have hc1 : ∀ q : Vec2, DifferentiableAt ℝ (fun p : Vec2 ↦ p 1) q :=
    fun _ ↦ (coord2CLM 1).differentiableAt
  have hU : IsOpen {q : Vec2 | 0 < q 1} := isOpen_lt continuous_const (coord2CLM 1).continuous
  have hcos_d : ∀ q : Vec2,
      partialDeriv 0 (fun p : Vec2 ↦ Real.cos (p 1)) q = 0 ∧
        partialDeriv 1 (fun p : Vec2 ↦ Real.cos (p 1)) q = -Real.sin (q 1) := fun q ↦ by
    have hd := Real.hasDerivAt_cos (q 1)
    refine ⟨?_, ?_⟩
    · rw [partialDeriv_comp_real 0 hd.differentiableAt (hc1 q),
        partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
    · rw [partialDeriv_comp_real 1 hd.differentiableAt (hc1 q), hd.deriv,
        partialDeriv_coord_same, mul_one]
  have hsin_d : ∀ q : Vec2,
      partialDeriv 0 (fun p : Vec2 ↦ Real.sin (p 1)) q = 0 ∧
        partialDeriv 1 (fun p : Vec2 ↦ Real.sin (p 1)) q = Real.cos (q 1) := fun q ↦ by
    have hd := Real.hasDerivAt_sin (q 1)
    refine ⟨?_, ?_⟩
    · rw [partialDeriv_comp_real 0 hd.differentiableAt (hc1 q),
        partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
    · rw [partialDeriv_comp_real 1 hd.differentiableAt (hc1 q), hd.deriv,
        partialDeriv_coord_same, mul_one]
  have hmem : {q : Vec2 | 0 < q 1} ∈ 𝓝 q₀ := hU.mem_nhds (by simp [q₀])
  have hp0_ev : partialDeriv 0 (harmBesselPrintedPot 1) =ᶠ[𝓝 q₀] harmBesselPrintedPot 1 := by
    filter_upwards [hmem] with q (hq : 0 < q 1)
    have hde : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.exp (1 * p 0)) q :=
      (Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)).differentiable
        (n := 1) one_ne_zero q
    have hdc : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.cos (1 * p 1)) q :=
      (Real.contDiff_cos.comp (contDiff_const.mul (coord2CLM 1).contDiff)).differentiable
        (n := 1) one_ne_zero q
    have hdr : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.cos (1 * p 1) / p 1) q :=
      (hdc.mul ((hc1 q).inv hq.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
    have hpe := partialDeriv_exp_mul_coord0 1 q
    change partialDeriv 0 (fun p : Vec2 ↦
      Real.exp (1 * p 0) * (Real.cos (1 * p 1) / p 1)) q = _
    have hcos0 : partialDeriv 0 (fun p : Vec2 ↦ Real.cos (1 * p 1)) q = 0 := by
      simpa using (hcos_d q).1
    rw [partialDeriv_mul 0 hde hdr, hpe.1, partialDeriv_div 0 hdc (hc1 q) hq.ne',
      hcos0, partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [harmBesselPrintedPot]
  have hp1_ev : partialDeriv 1 (harmBesselPrintedPot 1) =ᶠ[𝓝 q₀]
      fun q : Vec2 ↦ Real.exp (q 0) *
        (-(Real.sin (q 1) * q 1 + Real.cos (q 1)) / q 1 ^ 2) := by
    filter_upwards [hmem] with q (hq : 0 < q 1)
    have hde : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.exp (1 * p 0)) q :=
      (Real.contDiff_exp.comp (contDiff_const.mul (coord2CLM 0).contDiff)).differentiable
        (n := 1) one_ne_zero q
    have hdc : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.cos (1 * p 1)) q :=
      (Real.contDiff_cos.comp (contDiff_const.mul (coord2CLM 1).contDiff)).differentiable
        (n := 1) one_ne_zero q
    have hdr : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.cos (1 * p 1) / p 1) q :=
      (hdc.mul ((hc1 q).inv hq.ne')).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
    have hpe := partialDeriv_exp_mul_coord0 1 q
    change partialDeriv 1 (fun p : Vec2 ↦
      Real.exp (1 * p 0) * (Real.cos (1 * p 1) / p 1)) q = _
    have hcos1 : partialDeriv 1 (fun p : Vec2 ↦ Real.cos (1 * p 1)) q = -Real.sin (q 1) := by
      simpa using (hcos_d q).2
    rw [partialDeriv_mul 1 hde hdr, hpe.2, partialDeriv_div 1 hdc (hc1 q) hq.ne',
      hcos1, partialDeriv_coord_same]
    ring
  have hp00 : partialDeriv 0 (partialDeriv 0 (harmBesselPrintedPot 1)) q₀ = Real.cos 1 := by
    rw [partialDeriv_congr_nhds 0 hp0_ev, hp0_ev.self_of_nhds]
    simp [harmBesselPrintedPot, q₀]
  have hp1 : partialDeriv 1 (harmBesselPrintedPot 1) q₀ = -(Real.sin 1 + Real.cos 1) := by
    rw [hp1_ev.self_of_nhds]
    simp [q₀]
  have hp11 : partialDeriv 1 (partialDeriv 1 (harmBesselPrintedPot 1)) q₀ =
      2 * Real.sin 1 + Real.cos 1 := by
    rw [partialDeriv_congr_nhds 1 hp1_ev]
    have hde : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.exp (p 0)) q₀ :=
      (Real.contDiff_exp.comp (coord2CLM 0).contDiff).differentiable (n := 1) one_ne_zero q₀
    have hnum_d : DifferentiableAt ℝ (fun p : Vec2 ↦ -(Real.sin (p 1) * p 1 + Real.cos (p 1)))
        q₀ := by
      have hs := (Real.contDiff_sin.comp (coord2CLM 1).contDiff).differentiable
        (n := 1) one_ne_zero q₀
      have hc := (Real.contDiff_cos.comp (coord2CLM 1).contDiff).differentiable
        (n := 1) one_ne_zero q₀
      exact ((hs.mul (hc1 q₀)).add hc).neg
    have hden_d : DifferentiableAt ℝ (fun p : Vec2 ↦ p 1 ^ 2) q₀ := (hc1 q₀).pow 2
    have hden_ne : q₀ 1 ^ 2 ≠ 0 := by simp [q₀]
    have hquo_d : DifferentiableAt ℝ (fun p : Vec2 ↦
        -(Real.sin (p 1) * p 1 + Real.cos (p 1)) / p 1 ^ 2) q₀ :=
      (hnum_d.mul (hden_d.inv hden_ne)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ div_eq_mul_inv _ _)
    have hpe1 : partialDeriv 1 (fun p : Vec2 ↦ Real.exp (p 0)) q₀ = 0 := by
      have h := (partialDeriv_exp_mul_coord0 1 q₀).2
      simpa using h
    have hnum_p : partialDeriv 1
        (fun p : Vec2 ↦ -(Real.sin (p 1) * p 1 + Real.cos (p 1))) q₀ =
        -(Real.cos 1 * 1) := by
      have hs : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.sin (p 1)) q₀ :=
        ((Real.contDiff_sin.comp (coord2CLM 1).contDiff).differentiable
          (n := 1) one_ne_zero q₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hc : DifferentiableAt ℝ (fun p : Vec2 ↦ Real.cos (p 1)) q₀ :=
        ((Real.contDiff_cos.comp (coord2CLM 1).contDiff).differentiable
          (n := 1) one_ne_zero q₀).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hadd := partialDeriv_add 1 (hs.mul (hc1 q₀)) hc
      change partialDeriv 1 (fun p : Vec2 ↦ Real.sin (p 1) * p 1 + Real.cos (p 1)) q₀ =
        partialDeriv 1 (fun p : Vec2 ↦ Real.sin (p 1) * p 1) q₀ +
          partialDeriv 1 (fun p : Vec2 ↦ Real.cos (p 1)) q₀ at hadd
      rw [partialDeriv_neg, hadd, partialDeriv_mul 1 hs (hc1 q₀), (hsin_d q₀).2, (hcos_d q₀).2,
        partialDeriv_coord_same]
      simp [q₀]
    have hden_p : partialDeriv 1 (fun p : Vec2 ↦ p 1 ^ 2) q₀ = 2 := by
      rw [show (fun p : Vec2 ↦ p 1 ^ 2) = fun p ↦ p 1 * p 1 from funext fun p ↦ sq _,
        partialDeriv_mul 1 (hc1 q₀) (hc1 q₀), partialDeriv_coord_same]
      simp [q₀]; ring
    rw [partialDeriv_mul 1 hde hquo_d, hpe1,
      partialDeriv_div 1 hnum_d hden_d hden_ne, hnum_p, hden_p]
    simp [q₀]; ring
  have hres : q₀ 1 * (partialDeriv 0 (partialDeriv 0 (harmBesselPrintedPot 1)) q₀ +
      partialDeriv 1 (partialDeriv 1 (harmBesselPrintedPot 1)) q₀) +
      partialDeriv 1 (harmBesselPrintedPot 1) q₀ = Real.sin 1 + Real.cos 1 := by
    rw [hp00, hp11, hp1]
    simp [q₀]; ring
  have hpos_sc : 0 < Real.sin 1 + Real.cos 1 :=
    add_pos (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hcos_lt : Real.cos 1 / 1 ≠ Real.besselJ 0 1 := by
    have hpi4 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_d2]
    have hcos_mono : Real.cos 1 < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ hpi4
    rw [Real.cos_pi_div_four] at hcos_mono
    have hsq2 : Real.sqrt 2 / 2 < 3 / 4 := by
      have : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hj0 : 3 / 4 ≤ Real.besselJ 0 1 := by
      have h := besselJ_zero_ge_one_sub_sq_div_four (x := 1) (by norm_num)
      linarith
    linarith [div_one (Real.cos 1)]
  refine ⟨⟨hres, hpos_sc⟩, ?_, hcos_lt, ?_⟩
  · intro hall
    have hepd := hall 1 {q : Vec2 | 0 < q 1} one_pos hU ⟨q₀, by simp [q₀]⟩ (fun _ h ↦ h)
    have hzero := ((isEllipticEPDOn_zero_iff (harmBesselPrintedPot 1) (harmBesselPrintedPot 1)
      {q : Vec2 | 0 < q 1}).1.mp hepd) q₀ (by simp [q₀])
    linarith
  · intro hall
    have h1 := hall 1 0 1 one_pos one_pos
    simp only [harmBesselPot, harmBesselPrintedPot, mul_zero, Real.exp_zero, one_mul, mul_one,
      vec2_apply_zero, vec2_apply_one] at h1
    exact hcos_lt h1.symm

/-- Explicit counterexample and universal-negation disproof of the printed formula for
$\partial_{x_0} V_\rho$
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1631–1632):
the true derivative is $\partial_{x_0} V_\rho = -\beta^2 e^{\beta x_0} J_1(\beta\rho)$,
whereas the printed formula $-\frac{\beta^2}{2} e^{\beta x_0}[J_0(\beta\rho) - J_2(\beta\rho)]$
fails at $\beta = 1$, $x_0 = 0$, $\rho = 1/2$ (since $J_1(1/2) \le 1/4 < 29/64 \le
\frac{1}{2}(J_0(1/2) - J_2(1/2))$) and universally for $\beta > 0, \rho > 0$. -/
theorem not_harmBessel_printed_dx0_Vrho :
    (partialDeriv 0 (harmBesselVelPair 1).2 (vec2 0 (1 / 2)) = -Real.besselJ 1 (1 / 2) ∧
      Real.besselJ 1 (1 / 2) ≠ (Real.besselJ 0 (1 / 2) - Real.besselJ 2 (1 / 2)) / 2 ∧
      partialDeriv 0 (harmBesselVelPair 1).2 (vec2 0 (1 / 2)) ≠
        -(1 ^ 2 / 2) * Real.exp (1 * 0) *
          (Real.besselJ 0 (1 * (1 / 2)) - Real.besselJ 2 (1 * (1 / 2)))) ∧
    ¬ ∀ (beta : ℝ) (q : Vec2), 0 < beta → 0 < q 1 →
      partialDeriv 0 (harmBesselVelPair beta).2 q =
        -(beta ^ 2 / 2) * Real.exp (beta * q 0) *
          (Real.besselJ 0 (beta * q 1) - Real.besselJ 2 (beta * q 1)) := by
  have hj1_le : Real.besselJ 1 (1 / 2) ≤ 1 / 4 := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := 1 / 2) (by norm_num) (by norm_num)
    have hg : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
    rw [hg, div_one] at h
    norm_num at h
    exact (le_abs_self _).trans h
  have hj2_le : Real.besselJ 2 (1 / 2) ≤ 1 / 32 := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := 2) (x := 1 / 2) (by norm_num) (by norm_num)
    have hg : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hg] at h
    norm_num at h
    exact (le_abs_self _).trans h
  have hj0_ge : 15 / 16 ≤ Real.besselJ 0 (1 / 2) := by
    have h := besselJ_zero_ge_one_sub_sq_div_four (x := 1 / 2) (by norm_num)
    linarith
  have hne : Real.besselJ 1 (1 / 2) ≠ (Real.besselJ 0 (1 / 2) - Real.besselJ 2 (1 / 2)) / 2 := by
    linarith
  have hd0 : partialDeriv 0 (harmBesselVelPair 1).2 (vec2 0 (1 / 2)) = -Real.besselJ 1 (1 / 2) := by
    have hp := (harmBesselVelPair_partials 1 (vec2 0 (1 / 2))).2.2.1
    simpa using hp
  have hneq : partialDeriv 0 (harmBesselVelPair 1).2 (vec2 0 (1 / 2)) ≠
      -(1 ^ 2 / 2) * Real.exp (1 * 0) *
        (Real.besselJ 0 (1 * (1 / 2)) - Real.besselJ 2 (1 * (1 / 2))) := by
    rw [hd0]
    simp only [one_pow, mul_zero, Real.exp_zero, mul_one]
    intro heq
    apply hne
    linarith
  refine ⟨⟨hd0, hne, hneq⟩, fun hall ↦ hneq ?_⟩
  exact hall 1 (vec2 0 (1 / 2)) one_pos (by simp)

/-- Witness and universal-negation disproof for the unguarded zero-set emptiness claim
(`Bryukhov-arXiv-15Sep26-3D.tex` lines 1583–1628): since $\beta \in \mathbb{R}$ is not guarded
against $\beta = 0$, at $\beta = 0$ the velocity field vanishes identically
(`harmBesselVel 0 x = 0`),
so its zero set in any nonempty domain $\Lambda$ is $\Lambda \ne \emptyset$. -/
theorem not_harmBesselVel_zeroSet_always_empty :
    (∀ x : Vec3, harmBesselVel 0 x = 0) ∧
    ¬ ∀ (beta : ℝ) (Λ : Set Vec3),
      IsOpen Λ → IsSimplyConnected Λ → Λ.Nonempty → (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) →
      {x ∈ Λ | harmBesselVel beta x = 0} = ∅ := by
  have hzero : ∀ x : Vec3, harmBesselVel 0 x = 0 := fun x ↦ by
    apply ext_vec3 <;> simp
  refine ⟨hzero, fun hall ↦ ?_⟩
  let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
  have hopen : IsOpen Λ :=
    (isOpen_lt continuous_const (coord3CLM 1).continuous).inter
      (isOpen_lt continuous_const (coord3CLM 2).continuous)
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hne : Λ.Nonempty := ⟨vec3 0 1 1, by simp [Λ]⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  have hempty := hall 0 Λ hopen hsc hne (fun _ hx ↦ ⟨hx.1.ne', hx.2.ne'⟩)
  have hmem : vec3 0 1 1 ∈ {x ∈ Λ | harmBesselVel 0 x = 0} :=
    ⟨by simp [Λ], hzero (vec3 0 1 1)⟩
  rw [hempty] at hmem
  exact hmem

/-- Disproof of the printed leading-term sign in $\lambda_{1,2}$
(`Bryukhov-arXiv-15Sep26-3D.tex` line 1643): the printed formula
$-\beta e^{\beta x_0}\frac{J_1(\beta\rho)}{2\rho} \pm \beta e^{\beta x_0}\sqrt{\dots}$
would give $\lambda_0 + \lambda_1 + \lambda_2 = -2\beta e^{\beta x_0}\frac{J_1(\beta\rho)}{\rho}
\ne 0$ whenever $\beta \ne 0$ and $J_1(\beta\rho) \ne 0$ (witnessed at $\beta = 1$,
$x = (0, 3/10, 4/10)$ where $\rho = 1/2$ and $J_1(1/2) > 0$), violating the divergence-free
trace-zero identity $\mathrm{tr}\,\mathbf{J}(\vec V) = 0$. -/
theorem not_harmBessel_printed_eig_sign :
    let x : Vec3 := vec3 0 (3 / 10) (4 / 10)
    x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ cylRho x = 1 / 2 ∧
      (∀ s : ℝ,
        harmBesselEig0 1 x +
          (-1 * Real.exp (1 * x 0) * (Real.besselJ 1 (1 * cylRho x) / (2 * cylRho x)) + s) +
          (-1 * Real.exp (1 * x 0) * (Real.besselJ 1 (1 * cylRho x) / (2 * cylRho x)) - s) ≠
          (jacobianMatrix (harmBesselVel 1) x).trace) := by
  intro x
  have hρ : cylRho x = 1 / 2 := by
    rw [cylRho_vec3]
    have hsq : (3 / 10 : ℝ) ^ 2 + (4 / 10 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hpos : 0 < Real.besselJ 1 (1 / 2) := besselJ_one_pos_half
  have htr : (jacobianMatrix (harmBesselVel 1) x).trace = 0 := by
    have hx_pos : 0 < cylRho x := by rw [hρ]; norm_num
    have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by rw [← cylRho_sq]; exact sq_pos_of_pos hx_pos
    have hjac := harmBesselVel_jacobian_eq 1 hx_pos
    dsimp only at hjac
    rw [hjac, ← invariantI_def]
    exact (meridionalJacobianMatrix_zero_invariants hρ_sq_pos).1
  refine ⟨by simp [x], by simp [x], hρ, fun s ↦ ?_⟩
  rw [htr]
  dsimp only [harmBesselEig0]
  simp only [x, vec3_apply_zero, mul_zero, Real.exp_zero, hρ, mul_one, one_mul, neg_mul]
  linarith

/-- Non-vacuity witness for Section 4, Example 1 on the convex open quadrant
$\Lambda = \{x \in \mathbb{R}^3 \mid x_1 > 0 \land x_2 > 0\}$ and meridian half-plane
$D = \{q \in \mathbb{R}^2 \mid q_1 > 0\}$ with $\beta = 1$: the field `harmBesselVel 1` is
nontrivial, its potential solves `EPD equation-0` on $D$, its 3D pullback is harmonic with
gradient `harmBesselVel 1`, it defines a harmonic meridional mapping of the second kind (and
conjugated first kind), and its zero set in $\Lambda$ is empty. -/
theorem harmBessel_nonvacuity_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
    let D : Set Vec2 := {q : Vec2 | 0 < q 1}
    let h := pullbackCyl (fun q : Vec2 ↦ harmBesselPot 1 (q 0) (q 1))
    Λ.Nonempty ∧ IsOpen Λ ∧ IsSimplyConnected Λ ∧ (∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
      harmBesselVel 1 (vec3 0 (3 / 10) (4 / 10)) ≠ 0 ∧
      IsEllipticEPDOn 0 (fun q : Vec2 ↦ harmBesselPot 1 (q 0) (q 1)) D ∧
      IsHarmonicMeridionalSecondKind (harmBesselVel 1) Λ ∧
      IsHarmonicMeridionalFirstKind (conjField3 (harmBesselVel 1)) Λ ∧
      {x ∈ Λ | harmBesselVel 1 x = 0} = ∅ ∧
      (∀ x ∈ Λ, gradient h x = harmBesselVel 1 x ∧ (Laplacian.laplacian h) x = 0) := by
  intro Λ D h
  have hopen : IsOpen Λ :=
    (isOpen_lt continuous_const (coord3CLM 1).continuous).inter
      (isOpen_lt continuous_const (coord3CLM 2).continuous)
  have hconv : Convex ℝ Λ := fun x hx y hy a b ha hb _ ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hne : Λ.Nonempty := ⟨vec3 0 (3 / 10) (4 / 10), by simp [Λ]⟩
  have hsc : IsSimplyConnected Λ := by
    let : ContractibleSpace Λ := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible Λ
  have hnz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0 := fun _ hx ↦ ⟨hx.1.ne', hx.2.ne'⟩
  have hρ : ∀ x ∈ Λ, 0 < cylRho x := fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl hx.1.ne')
  have hne0 : harmBesselVel 1 (vec3 0 (3 / 10) (4 / 10)) ≠ 0 := by
    have hx_ρ : 0 < cylRho (vec3 0 (3 / 10) (4 / 10)) :=
      (cylRho_pos_iff _).mpr (Or.inl (by norm_num))
    rw [ne_eq, harmBesselVel_eq_zero_iff hx_ρ]
    exact one_ne_zero
  obtain ⟨hm2, hm1⟩ := harmBesselVel_isHarmonicMeridionalSecondKind 1 hopen hsc hnz
  obtain ⟨_, hgrad, hlap⟩ := harmBesselPot_pullback_gradient_and_harmonic 1 hopen hρ
  exact ⟨hne, hopen, hsc, hnz, hne0, harmBesselPot_isEllipticEPDOn_zero 1 D, hm2, hm1,
    (harmBesselVel_zeroSet_empty_iff 1 hne hρ).mpr one_ne_zero,
    fun x hx ↦ ⟨hgrad x hx, hlap x hx⟩⟩

end Papers.arxiv_2412_19536
