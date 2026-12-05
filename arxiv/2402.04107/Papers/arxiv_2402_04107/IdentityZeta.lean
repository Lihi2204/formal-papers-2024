module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Casimir Energy and Identity Spectral Zeta Contribution

This module formalizes the Casimir energy functional and the identity contribution to the
conformal spectral zeta function on hyperbolic quotients from J. S. Dowker, *"Casimir energy of
hyperbolic elements"*, `arXiv:2402.04107v1` (§§2–3 and §5), under standard Lean axioms.

## Main declarations

- `casimirEnergy`: the static space-time Casimir energy $E_0 = \frac{1}{2}\zeta(-1/2)$ (§2,
  eq. `(cas)`).
- `zetaId`: the per-unit-area identity spectral zeta density
  $\zeta_{\mathrm{id}}(s) = \frac{\Gamma(3/2 - s)\Gamma(2s - 1)}{\pi^{3/2}\Gamma(s)}
  (1 - 2^{1 - 2s})\zeta_R(2s - 1)$ (§3, eq. `(zetid)`).
- `zetaS2`, `zetaIdAlt`: the conformal two-sphere spectral zeta function
  $\zeta_{S^2}(s) = 2\zeta_H(2s - 1, 1/2)$ and the rewritten identity density
  $-\frac{1}{4\pi}\sec(\pi s)\zeta_{S^2}(s)$ (§3, eq. `(hidzet)`).
- `hurwitzZeta_one_half_eq`, `zetaS2_eq_mul_riemannZeta`, `zetaId_eq_zetaIdAlt`: the exact
  Hurwitz zeta relation at shift $1/2$ and the main Gamma duplication/reflection identity proving
  $\zeta_{\mathrm{id}}(s) = \zeta_{\mathrm{id,alt}}(s)$ away from poles.
- `zetaIdHolomorphic`, `tendsto_zetaId_neg_one_half`, `tendsto_zetaIdAlt_neg_one_half`: the
  reflected analytic continuation across negative half-integers and the removable-singularity
  limit $-\frac{3}{16\pi^4}\zeta_R(3)$ at the Casimir point $s = -1/2$.
- `compactSurfaceIdZeta`, `compactSurfaceIdZeta_eq_candv_first_term`,
  `covolume_mul_zetaId_eq_candv_first_term`: the total identity contribution on a compact genus-$g$
  hyperbolic surface $\Gamma_g \backslash \mathbb{H}$ via the Gauss–Bonnet covolume $4\pi(g - 1)$,
  matching the first term $\frac{1 - g}{\cos(\pi s)}\zeta_{S^2}(s)$ of the Cartier–Voros formula
  (§5, eq. `(candv)`).
- `trace_rpow_neg_eq_sqrt_rpow_neg_two_mul`, `posDef_trace_rpow_neg_eq_sqrt_rpow_neg_two_mul`,
  `exists_pos_eigenvalues_trace_rpow_neg_ne_sqrt_rpow_two_mul`: the repaired operator trace-power
  identity $\mathrm{Tr}\,A^{-s} = \mathrm{Tr}\,(A^{1/2})^{-2s}$ and concrete positive-definite
  diagonal counterexample $A = \mathrm{diag}(4, 9)$ at $s = 1$ refuting the literal $+2s$
  exponent in §3.
-/

public section

namespace Papers.arxiv_2402_04107

open Complex Filter MeasureTheory Real Topology UpperHalfPlane
open scoped Matrix

/-! ### Casimir energy functional -/

/-- The scalar-field Casimir energy $E_0(\zeta) = \frac{1}{2}\zeta(-1/2)$ associated with a
spectral zeta function $\zeta : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def casimirEnergy (ζ : ℂ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ζ (-1 / 2)

theorem casimirEnergy_def :
    casimirEnergy = fun ζ : ℂ → ℂ ↦ (1 / 2 : ℂ) * ζ (-1 / 2) := by
  unfold casimirEnergy; rfl

/-- Evaluation formula for `casimirEnergy`. -/
@[simp]
theorem casimirEnergy_apply (ζ : ℂ → ℂ) :
    casimirEnergy ζ = (1 / 2 : ℂ) * ζ (-1 / 2) := by
  unfold casimirEnergy; rfl

/-- The Casimir energy of the identically zero spectral zeta function is zero. -/
theorem casimirEnergy_zero : casimirEnergy 0 = 0 := by
  simp

/-- Linearity of `casimirEnergy` under pointwise addition of spectral zeta functions. -/
theorem casimirEnergy_add (ζ₁ ζ₂ : ℂ → ℂ) :
    casimirEnergy (fun s ↦ ζ₁ s + ζ₂ s) = casimirEnergy ζ₁ + casimirEnergy ζ₂ := by
  simp [mul_add]

/-- Linearity of `casimirEnergy` under constant scalar multiplication. -/
theorem casimirEnergy_const_mul (c : ℂ) (ζ : ℂ → ℂ) :
    casimirEnergy (fun s ↦ c * ζ s) = c * casimirEnergy ζ := by
  simp [mul_left_comm]

/-! ### Identity spectral zeta density and two-sphere Hurwitz representation -/

/-- The per-unit-area identity contribution to the conformal spectral zeta function on the
hyperbolic plane,
$$\zeta_{\mathrm{id}}(s) =
  \frac{\Gamma(3/2 - s)\,\Gamma(2s - 1)}{\pi^{3/2}\,\Gamma(s)}
  \,(1 - 2^{1 - 2s})\,\zeta_R(2s - 1).$$ -/
noncomputable def zetaId (s : ℂ) : ℂ :=
  (Complex.Gamma (3 / 2 - s) * Complex.Gamma (2 * s - 1) /
      ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s)) *
    (1 - (2 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1)

theorem zetaId_def :
    zetaId = fun s : ℂ ↦
      (Complex.Gamma (3 / 2 - s) * Complex.Gamma (2 * s - 1) /
          ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s)) *
        (1 - (2 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1) := by
  unfold zetaId; rfl

/-- Evaluation formula for `zetaId`. -/
@[simp]
theorem zetaId_apply (s : ℂ) :
    zetaId s =
      (Complex.Gamma (3 / 2 - s) * Complex.Gamma (2 * s - 1) /
          ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s)) *
        (1 - (2 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1) := by
  unfold zetaId; rfl

/-- The conformal scalar spectral zeta function on the unit two-sphere,
$\zeta_{S^2}(s) = 2\,\zeta_H(2s - 1, 1/2)$. -/
noncomputable def zetaS2 (s : ℂ) : ℂ :=
  2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (2 * s - 1)

theorem zetaS2_def :
    zetaS2 = fun s : ℂ ↦
      2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (2 * s - 1) := by
  unfold zetaS2; rfl

/-- Evaluation formula for `zetaS2`. -/
@[simp]
theorem zetaS2_apply (s : ℂ) :
    zetaS2 s = 2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (2 * s - 1) := by
  unfold zetaS2; rfl

/-- Rewritten form of the per-unit-area hyperbolic identity spectral zeta density in terms of the
conformal two-sphere zeta function,
$$\zeta_{\mathrm{id,alt}}(s) = -\frac{1}{4\pi}\,\sec(\pi s)\,\zeta_{S^2}(s).$$ -/
noncomputable def zetaIdAlt (s : ℂ) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ))) * (Complex.cos ((Real.pi : ℂ) * s))⁻¹ * zetaS2 s

theorem zetaIdAlt_def :
    zetaIdAlt = fun s : ℂ ↦
      -(1 / (4 * (Real.pi : ℂ))) * (Complex.cos ((Real.pi : ℂ) * s))⁻¹ * zetaS2 s := by
  unfold zetaIdAlt; rfl

/-- Evaluation formula for `zetaIdAlt`. -/
@[simp]
theorem zetaIdAlt_apply (s : ℂ) :
    zetaIdAlt s =
      -(1 / (4 * (Real.pi : ℂ))) * (Complex.cos ((Real.pi : ℂ) * s))⁻¹ * zetaS2 s := by
  unfold zetaIdAlt; rfl

/-- For every $w \ne 1$, the Hurwitz zeta function at shift $1/2$ satisfies
$\zeta_H(w, 1/2) = (2^w - 1)\,\zeta_R(w)$. -/
theorem hurwitzZeta_one_half_eq {w : ℂ} (hw : w ≠ 1) :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w =
      ((2 : ℂ) ^ w - 1) * riemannZeta w := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hL : (1 : DirichletCharacter ℂ 2).LFunction w =
      (2 : ℂ) ^ (-w) * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction, huniv, Finset.sum_insert (by decide),
      Finset.sum_singleton, (1 : DirichletCharacter ℂ 2).map_zero' (by decide), zero_mul, zero_add,
      map_one, one_mul, show ZMod.toAddCircle (1 : ZMod 2) = ((1 / 2 : ℝ) : UnitAddCircle) by
        rw [show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by norm_num, ZMod.toAddCircle_natCast]; norm_num]
    norm_num
  have htriv : (1 : DirichletCharacter ℂ 2).LFunction w =
      (1 - (2 : ℂ) ^ (-w)) * riemannZeta w := by
    simpa [Nat.prime_two.primeFactors] using
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2) hw
  have hpow : (2 : ℂ) ^ w * (2 : ℂ) ^ (-w) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), add_neg_cancel, Complex.cpow_zero]
  have hmul := congrArg ((2 : ℂ) ^ w * ·) (hL.symm.trans htriv)
  calc
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w
        = (2 : ℂ) ^ w * ((2 : ℂ) ^ (-w) *
            HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) w) := by
          rw [← mul_assoc, hpow, one_mul]
    _ = (2 : ℂ) ^ w * ((1 - (2 : ℂ) ^ (-w)) * riemannZeta w) := hmul
    _ = ((2 : ℂ) ^ w - 1) * riemannZeta w := by
          rw [← mul_assoc, mul_sub, mul_one, hpow]

/-- Away from $s = 1$, the conformal two-sphere spectral zeta function satisfies
$\zeta_{S^2}(s) = 2(2^{2s - 1} - 1)\,\zeta_R(2s - 1)$. -/
theorem zetaS2_eq_mul_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    zetaS2 s = 2 * ((2 : ℂ) ^ (2 * s - 1) - 1) * riemannZeta (2 * s - 1) := by
  have hw : 2 * s - 1 ≠ 1 := by
    intro h
    apply hs
    linear_combination (1 / 2 : ℂ) * h
  rw [zetaS2_apply, hurwitzZeta_one_half_eq hw, mul_assoc]

/-! ### Main Gamma duplication-reflection identity for `zetaId` -/

private lemma cpow_pi_three_halves_mul_sqrt_pi :
    (Real.pi : ℂ) ^ (3 / 2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hreal : Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  have hcpow : (Real.pi : ℂ) ^ (3 / 2 : ℂ) = ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hpi]
  calc
    (Real.pi : ℂ) ^ (3 / 2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)
        = ((Real.pi ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
          rw [hcpow]
    _ = (((Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi : ℝ)) : ℂ) := by
          rw [Complex.ofReal_mul]
    _ = (Real.pi : ℂ) ^ 2 := by
          rw [hreal, Complex.ofReal_pow]

private lemma sin_pi_mul_sub_half (s : ℂ) :
    Complex.sin ((Real.pi : ℂ) * (s - 1 / 2)) = -Complex.cos ((Real.pi : ℂ) * s) := by
  have harg : (Real.pi : ℂ) * (s - 1 / 2) = (Real.pi : ℂ) * s - (Real.pi : ℂ) / 2 := by ring
  rw [harg, Complex.sin_sub]
  have hsin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hcos : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
    rw [show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [hsin, hcos]
  ring

private lemma gamma_ratio_identity {s : ℂ}
    (hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ))
    (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0) :
    Complex.Gamma (3 / 2 - s) * Complex.Gamma (2 * s - 1) /
        ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s) =
      -((2 : ℂ) ^ (2 * s - 2)) / ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s)) := by
  have hΓs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hno_neg
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hpow2_ne : (2 : ℂ) ^ (2 - 2 * s) ≠ 0 := by
    intro h0
    have h1 : (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (2 - 2 * s) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num), show (2 * s - 2) + (2 - 2 * s) = 0 by ring,
        Complex.cpow_zero]
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  have hdup : Complex.Gamma (s - 1 / 2) * Complex.Gamma s =
      Complex.Gamma (2 * s - 1) * (2 : ℂ) ^ (2 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (s - 1 / 2)
    have h1 : s - 1 / 2 + 1 / 2 = s := by ring
    have h2 : 2 * (s - 1 / 2) = 2 * s - 1 := by ring
    have h3 : 1 - (2 * s - 1) = 2 - 2 * s := by ring
    rw [h1, h2, h3] at h
    exact h
  have hrefl : Complex.Gamma (s - 1 / 2) * Complex.Gamma (3 / 2 - s) =
      -(Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (s - 1 / 2)
    have h1 : 1 - (s - 1 / 2) = 3 / 2 - s := by ring
    rw [h1, sin_pi_mul_sub_half, div_neg, ← neg_div] at h
    exact h
  have hpow_inv : (2 : ℂ) ^ (2 - 2 * s) * (2 : ℂ) ^ (2 * s - 2) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num), show (2 - 2 * s) + (2 * s - 2) = 0 by ring,
      Complex.cpow_zero]
  have hpi32_ne : (Real.pi : ℂ) ^ (3 / 2 : ℂ) ≠ 0 := by
    intro h0
    have hsq := cpow_pi_three_halves_mul_sqrt_pi
    rw [h0, zero_mul] at hsq
    exact pow_ne_zero 2 hpi_ne hsq.symm
  rw [div_eq_div_iff (mul_ne_zero hpi32_ne hΓs) (mul_ne_zero hpi_ne hcos)]
  apply mul_right_cancel₀ (mul_ne_zero hpow2_ne hsqrt_ne)
  calc
    Complex.Gamma (3 / 2 - s) * Complex.Gamma (2 * s - 1) *
          ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s)) *
          ((2 : ℂ) ^ (2 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ))
        = Complex.Gamma (3 / 2 - s) *
            (Complex.Gamma (2 * s - 1) * (2 : ℂ) ^ (2 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
            ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s)) := by ring
    _ = (Complex.Gamma (s - 1 / 2) * Complex.Gamma (3 / 2 - s)) * Complex.Gamma s *
            ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s)) := by
          rw [← hdup]; ring
    _ = (-(Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s)) * Complex.Gamma s *
            ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s)) := by
          rw [hrefl]
    _ = -((Real.pi : ℂ) ^ 2 * Complex.Gamma s) := by
          field_simp [hcos]
    _ = -((2 : ℂ) ^ (2 * s - 2)) * ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s) *
            ((2 : ℂ) ^ (2 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
          have hrearr :
              -((2 : ℂ) ^ (2 * s - 2)) * ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma s) *
                ((2 : ℂ) ^ (2 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) =
              -(((2 : ℂ) ^ (2 - 2 * s) * (2 : ℂ) ^ (2 * s - 2)) *
                ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                Complex.Gamma s) := by ring
          rw [hrearr, hpow_inv, cpow_pi_three_halves_mul_sqrt_pi, one_mul]

/-- **Main Identity**: away from the nonpositive integer poles of $\Gamma(s)$, the half-integer
zeros of $\cos(\pi s)$, and $s = 1$, the Gamma-ratio formula `zetaId` coincides with the
two-sphere Hurwitz formula `zetaIdAlt`. -/
theorem zetaId_eq_zetaIdAlt {s : ℂ}
    (hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ))
    (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0)
    (hs1 : s ≠ 1) :
    zetaId s = zetaIdAlt s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htwo_factor : (2 : ℂ) ^ (2 * s - 2) * (1 - (2 : ℂ) ^ (1 - 2 * s)) =
      (1 / 2 : ℂ) * ((2 : ℂ) ^ (2 * s - 1) - 1) := by
    have hmul1 : (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (1 : ℂ) = (2 : ℂ) ^ (2 * s - 1) := by
      rw [← Complex.cpow_add _ _ (by norm_num), show (2 * s - 2) + 1 = 2 * s - 1 by ring]
    have hmul2 : (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (1 - 2 * s) = (2 : ℂ) ^ (-1 : ℂ) := by
      rw [← Complex.cpow_add _ _ (by norm_num), show (2 * s - 2) + (1 - 2 * s) = -1 by ring]
    rw [Complex.cpow_one] at hmul1
    have hinv : (2 : ℂ) ^ (-1 : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.cpow_neg_one]; norm_num
    have h2s2 : (2 : ℂ) ^ (2 * s - 2) = (1 / 2 : ℂ) * (2 : ℂ) ^ (2 * s - 1) := by
      linear_combination (1 / 2 : ℂ) * hmul1
    rw [mul_sub, mul_one, hmul2, hinv, h2s2]
    ring
  rw [zetaId_apply, gamma_ratio_identity hno_neg hcos, zetaIdAlt_apply,
    zetaS2_eq_mul_riemannZeta hs1]
  have lhs_eq :
      (-((2 : ℂ) ^ (2 * s - 2)) / ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s))) *
          (1 - (2 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s - 1) =
        -(((2 : ℂ) ^ (2 * s - 2) * (1 - (2 : ℂ) ^ (1 - 2 * s))) /
          ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s))) * riemannZeta (2 * s - 1) := by
    ring
  rw [lhs_eq, htwo_factor]
  field_simp [hpi_ne, hcos]
  ring

/-! ### Non-vacuity at regular points and removable singularity at $s = -1/2$ -/

/-- Exact evaluation of `zetaId` and `zetaIdAlt` at the regular point $s = 2$, witnessing joint
satisfiability of all hypotheses of `zetaId_eq_zetaIdAlt`. -/
theorem zetaId_two_eq_zetaIdAlt_two :
    (∀ n : ℕ, (2 : ℂ) ≠ -(n : ℂ)) ∧
      Complex.cos ((Real.pi : ℂ) * 2) ≠ 0 ∧
      (2 : ℂ) ≠ 1 ∧
      zetaId 2 = zetaIdAlt 2 ∧
      zetaId 2 = -(7 / (2 * (Real.pi : ℂ))) * riemannZeta 3 := by
  have hno_neg : ∀ n : ℕ, (2 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hcos_val : Complex.cos ((Real.pi : ℂ) * 2) = 1 := by
    have hp : (Real.pi : ℂ) * 2 = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [hp, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hcos : Complex.cos ((Real.pi : ℂ) * 2) ≠ 0 := by rw [hcos_val]; exact one_ne_zero
  have hs1 : (2 : ℂ) ≠ 1 := by norm_num
  have heq : zetaId 2 = zetaIdAlt 2 := zetaId_eq_zetaIdAlt hno_neg hcos hs1
  have hval : zetaIdAlt 2 = -(7 / (2 * (Real.pi : ℂ))) * riemannZeta 3 := by
    rw [zetaIdAlt_apply, hcos_val, inv_one, mul_one, zetaS2_eq_mul_riemannZeta hs1]
    have h2 : (2 : ℂ) * 2 - 1 = (3 : ℂ) := by norm_num
    rw [h2, show (2 : ℂ) ^ (3 : ℂ) = 8 by norm_num]
    ring
  exact ⟨hno_neg, hcos, hs1, heq, heq.trans hval⟩

/-- Exact evaluation of `zetaId` and `zetaIdAlt` at the regular point $s = 1/4$ (with
$\mathrm{Re}(s) < 1/2$), witnessing joint satisfiability of `zetaId_eq_zetaIdAlt` in the
negative-argument regime of the Mellin transform. -/
theorem zetaId_one_fourth_eq_zetaIdAlt_one_fourth :
    (∀ n : ℕ, (1 / 4 : ℂ) ≠ -(n : ℂ)) ∧
      Complex.cos ((Real.pi : ℂ) * (1 / 4)) ≠ 0 ∧
      (1 / 4 : ℂ) ≠ 1 ∧
      zetaId (1 / 4) = zetaIdAlt (1 / 4) := by
  have hno_neg : ∀ n : ℕ, (1 / 4 : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    rw [show (1 / 4 : ℂ).re = 1 / 4 by norm_num, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 / 4)) ≠ 0 := by
    have harg : (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, ← Complex.ofReal_cos, Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hs1 : (1 / 4 : ℂ) ≠ 1 := by norm_num
  exact ⟨hno_neg, hcos, hs1, zetaId_eq_zetaIdAlt hno_neg hcos hs1⟩

/-- Holomorphic reflection expression for the identity spectral zeta density across the half-plane
$\mathrm{Re}(s) < 1/2$, obtained by cancelling the $\cos(\pi s)$ denominator against the cosine
factor in Riemann's functional equation for $\zeta_R(2s - 1)$. -/
noncomputable def zetaIdHolomorphic (s : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ((2 : ℂ) ^ (2 * s - 1) - 1) *
    (2 * (Real.pi : ℂ)) ^ (2 * s - 2) * Complex.Gamma (2 - 2 * s) * riemannZeta (2 - 2 * s)

theorem zetaIdHolomorphic_def :
    zetaIdHolomorphic = fun s : ℂ ↦
      (1 / (Real.pi : ℂ)) * ((2 : ℂ) ^ (2 * s - 1) - 1) *
        (2 * (Real.pi : ℂ)) ^ (2 * s - 2) *
        Complex.Gamma (2 - 2 * s) * riemannZeta (2 - 2 * s) := by
  unfold zetaIdHolomorphic; rfl

/-- Evaluation formula for `zetaIdHolomorphic`. -/
@[simp]
theorem zetaIdHolomorphic_apply (s : ℂ) :
    zetaIdHolomorphic s =
      (1 / (Real.pi : ℂ)) * ((2 : ℂ) ^ (2 * s - 1) - 1) *
        (2 * (Real.pi : ℂ)) ^ (2 * s - 2) *
        Complex.Gamma (2 - 2 * s) * riemannZeta (2 - 2 * s) := by
  unfold zetaIdHolomorphic; rfl

/-- Whenever $\cos(\pi s) \ne 0$, $s \ne 1$, $s \ne 1/2$, and $2 - 2s$ avoids nonpositive
integers, `zetaIdAlt s` equals the nonsingular reflected expression `zetaIdHolomorphic s`. -/
theorem zetaIdAlt_eq_zetaIdHolomorphic {s : ℂ}
    (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0)
    (hs1 : s ≠ 1)
    (hs_half : s ≠ 1 / 2)
    (hu_neg : ∀ n : ℕ, 2 - 2 * s ≠ -(n : ℂ)) :
    zetaIdAlt s = zetaIdHolomorphic s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu1 : 2 - 2 * s ≠ 1 := by
    intro h
    apply hs_half
    linear_combination -(1 / 2 : ℂ) * h
  have hfe := riemannZeta_one_sub hu_neg hu1
  have h1sub : 1 - (2 - 2 * s) = 2 * s - 1 := by ring
  have hneg_u : -(2 - 2 * s) = 2 * s - 2 := by ring
  have hcos_u : Complex.cos ((Real.pi : ℂ) * (2 - 2 * s) / 2) =
      -Complex.cos ((Real.pi : ℂ) * s) := by
    have harg : (Real.pi : ℂ) * (2 - 2 * s) / 2 = (Real.pi : ℂ) - (Real.pi : ℂ) * s := by ring
    rw [harg, Complex.cos_sub]
    have hc : Complex.cos (Real.pi : ℂ) = -1 := by
      rw [← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
    have hs : Complex.sin (Real.pi : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero]
    rw [hc, hs]
    ring
  rw [h1sub, hneg_u, hcos_u] at hfe
  rw [zetaIdAlt_apply, zetaS2_eq_mul_riemannZeta hs1, hfe, zetaIdHolomorphic_apply]
  field_simp [hpi_ne, hcos]
  ring

/-- Exact value of the reflected identity zeta function at the Casimir point $s = -1/2$. -/
theorem zetaIdHolomorphic_neg_one_half :
    zetaIdHolomorphic (-1 / 2) = -(3 / (16 * (Real.pi : ℂ) ^ 4)) * riemannZeta 3 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [zetaIdHolomorphic_apply]
  have h1 : (2 : ℂ) * (-1 / 2) - 1 = (-2 : ℂ) := by norm_num
  have h2 : (2 : ℂ) * (-1 / 2) - 2 = (-3 : ℂ) := by norm_num
  have h3 : (2 : ℂ) - 2 * (-1 / 2) = (3 : ℂ) := by norm_num
  rw [h1, h2, h3]
  have h2pow : (2 : ℂ) ^ (-2 : ℂ) = (1 / 4 : ℂ) := by
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]
    norm_num
  have h2pipow : (2 * (Real.pi : ℂ)) ^ (-3 : ℂ) = (8 * (Real.pi : ℂ) ^ 3)⁻¹ := by
    rw [show (-3 : ℂ) = ((-3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    congr 1
    ring
  have hΓ3 : Complex.Gamma 3 = 2 := by simp
  rw [h2pow, h2pipow, hΓ3]
  field_simp [hpi_ne]
  ring

/-- The Casimir energy of the analytically continued per-unit-area identity spectral zeta density
is $-\frac{3}{32\pi^4}\,\zeta_R(3)$. -/
theorem casimirEnergy_zetaIdHolomorphic :
    casimirEnergy zetaIdHolomorphic = -(3 / (32 * (Real.pi : ℂ) ^ 4)) * riemannZeta 3 := by
  rw [casimirEnergy_apply, zetaIdHolomorphic_neg_one_half]
  ring

private lemma ball_punctured_re_bounds {s : ℂ} (hs_ball : s ∈ Metric.ball (-1 / 2 : ℂ) (1 / 2)) :
    -1 < s.re ∧ s.re < 0 := by
  rw [Metric.mem_ball, Complex.dist_eq] at hs_ball
  have h := (Complex.abs_re_le_norm (s - (-1 / 2))).trans_lt hs_ball
  have hre : (s - (-1 / 2)).re = s.re + 1 / 2 := by
    rw [Complex.sub_re, show (-1 / 2 : ℂ).re = -1 / 2 by norm_num]
    ring
  rw [hre, abs_lt] at h
  exact ⟨by linarith, by linarith⟩

private lemma punctured_ball_conditions {s : ℂ}
    (hs_ball : s ∈ Metric.ball (-1 / 2 : ℂ) (1 / 2)) (hs_ne : s ≠ -1 / 2) :
    (∀ n : ℕ, s ≠ -(n : ℂ)) ∧
      Complex.cos ((Real.pi : ℂ) * s) ≠ 0 ∧
      s ≠ 1 ∧
      s ≠ 1 / 2 ∧
      (∀ n : ℕ, 2 - 2 * s ≠ -(n : ℂ)) := by
  obtain ⟨hs_re_gt, hs_re_lt⟩ := ball_punctured_re_bounds hs_ball
  have hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    rw [Complex.neg_re, Complex.natCast_re] at hre
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, neg_zero] at hre
      linarith
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      linarith
  have hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h0
    rw [mul_comm, Complex.cos_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs_eq : s = (1 / 2 : ℂ) + (k : ℂ) := by
      apply mul_right_cancel₀ hpi_ne
      linear_combination hk
    have hre := congrArg Complex.re hs_eq
    rw [Complex.add_re, Complex.intCast_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hre
    have hk_lt : k < 0 := by exact_mod_cast (by linarith : (k : ℝ) < 0)
    have hk_gt : -2 < k := by exact_mod_cast (by linarith : (-2 : ℝ) < (k : ℝ))
    have hk_eq : k = -1 := by omega
    subst hk_eq
    apply hs_ne
    rw [hs_eq]
    norm_num
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    linarith
  have hs_half : s ≠ 1 / 2 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    linarith
  have hu_neg : ∀ n : ℕ, 2 - 2 * s ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    have hre_lhs : (2 - 2 * s).re = 2 - 2 * s.re := by
      rw [Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_lhs, Complex.neg_re, Complex.natCast_re] at hre
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact ⟨hno_neg, hcos, hs1, hs_half, hu_neg⟩

private lemma eventuallyEq_zetaId_nhdsWithin_neg_one_half :
    zetaId =ᶠ[𝓝[≠] (-1 / 2)] zetaIdHolomorphic := by
  have hmem : Metric.ball (-1 / 2 : ℂ) (1 / 2) \ {-1 / 2} ∈ 𝓝[≠] (-1 / 2 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ (by norm_num)) _
  filter_upwards [hmem] with s ⟨hs_ball, hs_ne⟩
  rw [Set.mem_singleton_iff] at hs_ne
  obtain ⟨hno_neg, hcos, hs1, hs_half, hu_neg⟩ := punctured_ball_conditions hs_ball hs_ne
  exact (zetaId_eq_zetaIdAlt hno_neg hcos hs1).trans
    (zetaIdAlt_eq_zetaIdHolomorphic hcos hs1 hs_half hu_neg)

private lemma eventuallyEq_zetaIdAlt_nhdsWithin_neg_one_half :
    zetaIdAlt =ᶠ[𝓝[≠] (-1 / 2)] zetaIdHolomorphic := by
  have hmem : Metric.ball (-1 / 2 : ℂ) (1 / 2) \ {-1 / 2} ∈ 𝓝[≠] (-1 / 2 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds _ (by norm_num)) _
  filter_upwards [hmem] with s ⟨hs_ball, hs_ne⟩
  rw [Set.mem_singleton_iff] at hs_ne
  obtain ⟨_, hcos, hs1, hs_half, hu_neg⟩ := punctured_ball_conditions hs_ball hs_ne
  exact zetaIdAlt_eq_zetaIdHolomorphic hcos hs1 hs_half hu_neg

private lemma continuousAt_zetaIdHolomorphic_neg_one_half :
    ContinuousAt zetaIdHolomorphic (-1 / 2) := by
  rw [zetaIdHolomorphic_def]
  have h2_re : (0 : ℝ) < (2 : ℂ).re := by norm_num
  have h2pi_re : (0 : ℝ) < (2 * (Real.pi : ℂ)).re := by
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact mul_pos two_pos Real.pi_pos
  have hc1 : ContinuousAt (fun s : ℂ ↦ (1 / (Real.pi : ℂ)) * ((2 : ℂ) ^ (2 * s - 1) - 1))
      (-1 / 2) := by
    refine continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)
    exact ContinuousAt.cpow continuousAt_const
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt (Or.inl h2_re)
  have hc2 : ContinuousAt (fun s : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (2 * s - 2)) (-1 / 2) :=
    ContinuousAt.cpow continuousAt_const
      ((continuous_const.mul continuous_id).sub continuous_const).continuousAt (Or.inl h2pi_re)
  have h3_neg : ∀ m : ℕ, (2 - 2 * (-1 / 2 : ℂ)) ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    rw [show (2 - 2 * (-1 / 2 : ℂ)).re = 3 by norm_num, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlin : ContinuousAt (fun s : ℂ ↦ 2 - 2 * s) (-1 / 2) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  have hc3 : ContinuousAt (fun s : ℂ ↦ Complex.Gamma (2 - 2 * s)) (-1 / 2) :=
    (Complex.differentiableAt_Gamma _ h3_neg).continuousAt.comp (f := fun s : ℂ ↦ 2 - 2 * s) hlin
  have hc4 : ContinuousAt (fun s : ℂ ↦ riemannZeta (2 - 2 * s)) (-1 / 2) :=
    (differentiableAt_riemannZeta (by norm_num : (2 - 2 * (-1 / 2 : ℂ)) ≠ 1)).continuousAt.comp
      (f := fun s : ℂ ↦ 2 - 2 * s) hlin
  exact ((hc1.mul hc2).mul hc3).mul hc4

/-- Removable singularity of `zetaId` at the Casimir point $s = -1/2$: as $s \to -1/2$ with
$s \ne -1/2$, $\zeta_{\mathrm{id}}(s) \to -\frac{3}{16\pi^4}\zeta_R(3)$. -/
theorem tendsto_zetaId_neg_one_half :
    Tendsto zetaId (𝓝[≠] (-1 / 2)) (𝓝 (-(3 / (16 * (Real.pi : ℂ) ^ 4)) * riemannZeta 3)) := by
  rw [← zetaIdHolomorphic_neg_one_half]
  exact (continuousAt_zetaIdHolomorphic_neg_one_half.tendsto.mono_left nhdsWithin_le_nhds).congr'
    eventuallyEq_zetaId_nhdsWithin_neg_one_half.symm

/-- Removable singularity of `zetaIdAlt` at the Casimir point $s = -1/2$: as $s \to -1/2$ with
$s \ne -1/2$, $\zeta_{\mathrm{id,alt}}(s) \to -\frac{3}{16\pi^4}\zeta_R(3)$. -/
theorem tendsto_zetaIdAlt_neg_one_half :
    Tendsto zetaIdAlt (𝓝[≠] (-1 / 2)) (𝓝 (-(3 / (16 * (Real.pi : ℂ) ^ 4)) * riemannZeta 3)) := by
  rw [← zetaIdHolomorphic_neg_one_half]
  exact (continuousAt_zetaIdHolomorphic_neg_one_half.tendsto.mono_left nhdsWithin_le_nhds).congr'
    eventuallyEq_zetaIdAlt_nhdsWithin_neg_one_half.symm

/-! ### Compact genus-$g$ surface identity contribution -/

/-- Total identity spectral zeta contribution on a compact hyperbolic surface of genus $g$,
obtained by multiplying the per-unit-area density `zetaId s` by the Gauss–Bonnet area
$4\pi(g - 1)$. -/
noncomputable def compactSurfaceIdZeta (g : ℕ) (s : ℂ) : ℂ :=
  (4 * (Real.pi : ℂ) * ((g : ℂ) - 1)) * zetaId s

theorem compactSurfaceIdZeta_def :
    compactSurfaceIdZeta = fun (g : ℕ) (s : ℂ) ↦
      (4 * (Real.pi : ℂ) * ((g : ℂ) - 1)) * zetaId s := by
  unfold compactSurfaceIdZeta; rfl

/-- Evaluation formula for `compactSurfaceIdZeta`. -/
@[simp]
theorem compactSurfaceIdZeta_apply (g : ℕ) (s : ℂ) :
    compactSurfaceIdZeta g s = (4 * (Real.pi : ℂ) * ((g : ℂ) - 1)) * zetaId s := by
  unfold compactSurfaceIdZeta; rfl

/-- Multiplying the per-unit-area identity spectral zeta density by $4\pi(g - 1)$ yields
$\frac{1 - g}{\cos(\pi s)}\,\zeta_{S^2}(s)$, matching the identity term in the Cartier–Voros trace
formula for a compact surface of genus $g$. -/
theorem compactSurfaceIdZeta_eq_candv_first_term (g : ℕ) {s : ℂ}
    (hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ))
    (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0)
    (hs1 : s ≠ 1) :
    compactSurfaceIdZeta g s =
      ((1 - (g : ℂ)) / Complex.cos ((Real.pi : ℂ) * s)) * zetaS2 s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [compactSurfaceIdZeta_apply, zetaId_eq_zetaIdAlt hno_neg hcos hs1, zetaIdAlt_apply]
  field_simp [hpi_ne, hcos]
  ring

/-- For every genus $g \ge 2$, the real hyperbolic covolume of the canonical cocompact Fuchsian
surface group `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg` on $\mathbb{H}$ equals
$4\pi(g - 1)$. -/
theorem toReal_covolume_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    (covolume (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) ℍ).toReal =
      4 * Real.pi * ((g : ℝ) - 1) := by
  rw [TauCeti.UpperHalfPlane.covolume_hyperbolicSurfaceGroup hg, ENNReal.toReal_ofReal]
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := Nat.ofNat_le_cast.mpr hg
    linarith
  positivity

/-- Geometric realization of `compactSurfaceIdZeta` on the explicit genus-$g$ hyperbolic surface
quotient $\Gamma_g \backslash \mathbb{H}$ ($g \ge 2$): multiplying `zetaId s` by the hyperbolic
covolume of `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg` equals `compactSurfaceIdZeta g s`
and therefore reproduces $\frac{1 - g}{\cos(\pi s)}\,\zeta_{S^2}(s)$. -/
theorem covolume_mul_zetaId_eq_candv_first_term {g : ℕ} (hg : 2 ≤ g) {s : ℂ}
    (hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ))
    (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0)
    (hs1 : s ≠ 1) :
    (((covolume (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg) ℍ).toReal : ℝ) : ℂ) *
        zetaId s =
      ((1 - (g : ℂ)) / Complex.cos ((Real.pi : ℂ) * s)) * zetaS2 s := by
  rw [toReal_covolume_hyperbolicSurfaceGroup hg]
  have hcast : (((4 * Real.pi * ((g : ℝ) - 1) : ℝ)) : ℂ) = 4 * (Real.pi : ℂ) * ((g : ℂ) - 1) := by
    push_cast; ring
  rw [hcast, ← compactSurfaceIdZeta_apply]
  exact compactSurfaceIdZeta_eq_candv_first_term g hno_neg hcos hs1

/-- Limiting Casimir-point value of `compactSurfaceIdZeta g s` as $s \to -1/2$:
multiplying the per-unit-area limit $-\frac{3}{16\pi^4}\zeta_R(3)$ by $4\pi(g - 1)$ yields
$\frac{3(1 - g)}{4\pi^3}\zeta_R(3)$. -/
theorem tendsto_compactSurfaceIdZeta_neg_one_half (g : ℕ) :
    Tendsto (compactSurfaceIdZeta g) (𝓝[≠] (-1 / 2))
      (𝓝 ((3 * (1 - (g : ℂ)) / (4 * (Real.pi : ℂ) ^ 3)) * riemannZeta 3)) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlim : (4 * (Real.pi : ℂ) * ((g : ℂ) - 1)) *
      (-(3 / (16 * (Real.pi : ℂ) ^ 4)) * riemannZeta 3) =
      (3 * (1 - (g : ℂ)) / (4 * (Real.pi : ℂ) ^ 3)) * riemannZeta 3 := by
    field_simp [hpi_ne]
    ring
  rw [← hlim]
  exact (tendsto_const_nhds.mul tendsto_zetaId_neg_one_half).congr
    (fun s ↦ (compactSurfaceIdZeta_apply g s).symm)

/-! ### Operator trace-power identity and counterexample to the $+2s$ sign typo -/

/-- Repaired complex spectral trace-power identity on strictly positive real eigenvalues:
for $\lambda_i > 0$ and any $s \in \mathbb{C}$,
$\sum_i \lambda_i^{-s} = \sum_i (\sqrt{\lambda_i})^{-2s}$. -/
theorem trace_rpow_neg_eq_sqrt_rpow_neg_two_mul {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, 0 < lam i) (s : ℂ) :
    ∑ i : Fin n, (lam i : ℂ) ^ (-s) =
      ∑ i : Fin n, (((Real.sqrt (lam i) : ℝ) : ℂ)) ^ (-2 * s) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : 0 ≤ lam i := (hlam i).le
  have hexp : (-s : ℂ) = ((1 / 2 : ℝ) : ℂ) * (-2 * s) := by push_cast; ring
  rw [hexp, Complex.cpow_mul_ofReal_nonneg h0 (1 / 2) (-2 * s), ← Real.sqrt_eq_rpow]

/-- Repaired real spectral trace-power identity on strictly positive real eigenvalues:
for $\lambda_i > 0$ and any $s \in \mathbb{R}$,
$\sum_i \lambda_i^{-s} = \sum_i (\sqrt{\lambda_i})^{-2s}$. -/
theorem trace_rpow_neg_eq_sqrt_rpow_neg_two_mul_real {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i : Fin n, 0 < lam i) (s : ℝ) :
    ∑ i : Fin n, lam i ^ (-s) = ∑ i : Fin n, Real.sqrt (lam i) ^ (-2 * s) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hlam i).le]
  ring_nf

section MatrixRpow

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Repaired operator trace-power identity for genuine positive-definite real matrices via the
continuous functional calculus: for every positive-definite $A \in M_n(\mathbb{R})$ and every
$s \in \mathbb{R}$, $\mathrm{Tr}(A^{-s}) = \mathrm{Tr}((A^{1/2})^{-2s})$. -/
theorem posDef_trace_rpow_neg_eq_sqrt_rpow_neg_two_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (s : ℝ) :
    (A ^ (-s)).trace = ((A ^ (1 / 2 : ℝ)) ^ (-2 * s)).trace := by
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.l2OpNormedAlgebraReal
  congr 1
  have hlog : (cfc Real.log A).IsHermitian := cfc_predicate Real.log A
  have hhalf_herm : ((1 / 2 : ℝ) • cfc Real.log A).IsHermitian :=
    hlog.smul (IsSelfAdjoint.all (1 / 2 : ℝ))
  have hA_half : A ^ (1 / 2 : ℝ) = NormedSpace.exp ((1 / 2 : ℝ) • cfc Real.log A) :=
    hA.rpow_eq_exp_smul_cfc_log (1 / 2 : ℝ)
  have hpos_half : (A ^ (1 / 2 : ℝ)).PosDef := by
    rw [hA_half]
    exact hhalf_herm.posDef_exp
  rw [hA.rpow_eq_exp_smul_cfc_log (-s), hpos_half.rpow_eq_exp_smul_cfc_log (-2 * s),
    hA_half, hhalf_herm.cfc_log_exp, smul_smul]
  congr 2
  ring

private lemma diagonal_rpow_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (Matrix.diagonal d) ^ t = Matrix.diagonal (fun i ↦ d i ^ t) := by
  have hD : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  have hdiag : ∀ (f : Fin n → ℝ) (j : Fin n),
      (Matrix.diagonal f).toEuclideanLin ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis j) =
        ((f j : ℝ) : ℝ) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j := fun f j ↦ by
    apply WithLp.ofLp_injective 2
    ext i
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, WithLp.ofLp_smul,
      Pi.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  rw [CFC.rpow_eq_cfc_real hD.nonneg]
  apply Matrix.toEuclideanLin.injective
  refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j ↦ ?_
  have hact := hD.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun x : ℝ ↦ x ^ t) (hdiag d j)
  rw [hact, hdiag (fun i ↦ d i ^ t) j]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Concrete positive-definite $2 \times 2$ diagonal counterexample $A = \mathrm{diag}(4, 9)$ at
$s = 1$ refuting the literal exponent $+2s$ in $\mathrm{Tr}\,A^{-s} = \mathrm{Tr}\,(A^{1/2})^{2s}$:
here $4^{-1} + 9^{-1} = 13/36 \ne 13 = (\sqrt{4})^2 + (\sqrt{9})^2$. -/
theorem exists_pos_eigenvalues_trace_rpow_neg_ne_sqrt_rpow_two_mul :
    ∃ (lam : Fin 2 → ℝ) (s : ℂ),
      (Matrix.diagonal lam).PosDef ∧
      (∀ i : Fin 2, 0 < lam i) ∧
      (∑ i : Fin 2, (lam i : ℂ) ^ (-s)) ≠
        ∑ i : Fin 2, (((Real.sqrt (lam i) : ℝ) : ℂ)) ^ (2 * s) := by
  refine ⟨![4, 9], 1, ?_, ?_, ?_⟩
  · exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4, hsqrt9, Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.cpow_two,
      Complex.cpow_two]
    norm_num

/-- Operator-level positive-definite $2 \times 2$ matrix counterexample $A = \mathrm{diag}(4, 9)$
at $s = 1$ refuting $\mathrm{Tr}(A^{-s}) = \mathrm{Tr}((A^{1/2})^{2s})$ directly on
`Matrix (Fin 2) (Fin 2) ℝ`: `Tr(A⁻¹) = 13/36 ≠ 13 = Tr((A^(1/2))^2)`. -/
theorem exists_posDef_trace_rpow_neg_ne_sqrt_rpow_two_mul :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
      A.PosDef ∧
      (A ^ (-s)).trace ≠ ((A ^ (1 / 2 : ℝ)) ^ (2 * s)).trace := by
  refine ⟨Matrix.diagonal ![4, 9], 1, ?_, ?_⟩
  · exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · have h0 : ∀ i : Fin 2, (0 : ℝ) ≤ ![4, 9] i := fun i ↦ by fin_cases i <;> norm_num
    have h1 := diagonal_rpow_of_nonneg h0 (-1)
    have h2 := diagonal_rpow_of_nonneg h0 (1 / 2)
    have h0_half : ∀ i : Fin 2, (0 : ℝ) ≤ (![4, 9] i ^ (1 / 2 : ℝ)) :=
      fun i ↦ Real.rpow_nonneg (h0 i) _
    have h3 := diagonal_rpow_of_nonneg h0_half 2
    rw [show (-(1 : ℝ)) = -1 by ring, show (2 : ℝ) * 1 = 2 by ring, h1, h2, h3,
      Matrix.trace_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4m1 : (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have h9m1 : (9 : ℝ) ^ (-1 : ℝ) = 1 / 9 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have h4h : ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 4 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have h9h : ((9 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = 9 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4m1, h9m1, h4h, h9h]
    norm_num

end MatrixRpow

end Papers.arxiv_2402_04107
