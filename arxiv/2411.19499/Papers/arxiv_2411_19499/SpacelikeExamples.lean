module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2411_19499.WeierstrassSpacelike

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Laurent.Basic
import TauCeti.Analysis.Meromorphic.Order

/-!
# Spacelike Weierstrass Data and Explicit Family `ℰ_s(n, m)` (Section 4.1)

Formalization of the explicit spacelike Weierstrass data, logarithmic change of variable, exact
period computation, Enneper and elliptic catenoid identifications, meromorphic end orders, and
worked examples of Section 4.1 in Seher Kaya and Rafael López, *On intrinsic rotational surfaces in
the Lorentz-Minkowski space* (`arXiv:2411.19499v1`).

## Main declarations

- **Björling-to-Weierstrass match and change of variable**: `thm33DataG`, `thm33DataF`,
  `thm33BaseCurveDeriv`, `thm33BaseNormal`, `thm33BjorlingPhi`, `thm33Map`, `thm33HolPrimitive`,
  `thm33BjorlingPhi_half_eq_spacelikeWeierstrassPhi`, `thm33_weierstrass_match`,
  `wr_factor_two_discrepancy`, `thm33_change_of_var_to_enneper`.
- **Spacelike family `ℰ_s(n, m)`, periods, and identifications**: `enneperSpacelikePhi`,
  `enneperSpacelikePhi_laurent`, `erratum_line1004_phi2_sign`, `enneperSpacelikePhi_circleIntegral`,
  `enneperSpacelikePhi_realPeriod`, `enneperSpacelikePhi_realPeriod_ne_zero_iff`,
  `enneperSpacelikePhi_realPeriod_zero_zero`, `spacelikeEnneperFormula`, `enneper12Hol`,
  `enneperSpacelike_one_two_eq_spacelikeEnneper`, `ellipticCatenoidFormula`, `ecatHol`,
  `enneperSpacelike_one_zero_eq_ellipticCatenoid`.
- **End orders and explicit examples**: `meromorphicOrderAt_es_ends`, `es2neg1Hol`,
  `example_Es_two_neg_one`, `example_Es_two_two`, `example_Es_one_neg_one`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 4.1 (lines 985–1034), referencing `\label{t33}`, and `\label{untwisted}`.

## Formalization Notes

- Missing factor `2` in equation `(wr)` at line 986 (`wr_factor_two_discrepancy`).
- Sign `+` instead of `-` in `\phi_2 dz` at line 1004 (`erratum_line1004_phi2_sign`).
- Vanishing real periods of `\mathcal{E}_s(0, 0)` despite `0 ± 0 = 0`
  (`enneperSpacelikePhi_realPeriod_zero_zero`).
- `\mathcal{E}_s(2, -1)` at line 1012 has `n + m = 1 ≠ 0` (`example_Es_two_neg_one`).
- `\mathcal{E}_s(2, 2)` at line 1017 has `g(z) = z²` and period along the `x₂`-axis
  (`example_Es_two_two`).
- `\mathcal{E}_s(1, -1)` at line 1018 has its nonzero real period in `\phi_2 dz` rather than
  `\phi_1 dz` (`example_Es_one_neg_one`).
-/

public section

open Complex Matrix PseudoEuclidean
open scoped Real ComplexConjugate Topology

namespace Papers.arxiv_2411_19499

/-! ### 1. Exponential Spacelike Weierstrass Data and Factor-2 Discrepancy -/

section ExponentialSpacelikeData

/-- Holomorphic Gauss map `g(z) = exp(-B z) / A` of the exponential spacelike ZMC family. -/
noncomputable def thm33DataG (A B : ℝ) (z : ℂ) : ℂ := Complex.exp (-(B : ℂ) * z) / (A : ℂ)

/-- Definitional unfolding of `thm33DataG`. -/
theorem thm33DataG_def (A B : ℝ) (z : ℂ) :
    thm33DataG A B z = Complex.exp (-(B : ℂ) * z) / (A : ℂ) := by rfl

/-- Holomorphic differential factor `f(z) = A exp((2a + B) z) / (2B)` of the exponential family. -/
noncomputable def thm33DataF (A B a : ℝ) (z : ℂ) : ℂ :=
  (A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (B : ℂ))

/-- Definitional unfolding of `thm33DataF`. -/
theorem thm33DataF_def (A B a : ℝ) (z : ℂ) :
    thm33DataF A B a z =
      (A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (B : ℂ)) := by rfl

/-- Analytic extension of the base curve derivative `c'(z) = ρ(z) E₁(z)`. -/
noncomputable def thm33BaseCurveDeriv (A B a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (B : ℂ)) +
      Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) / (2 * (A : ℂ) * (B : ℂ)),
    0, Complex.exp (2 * (a : ℂ) * z) / (B : ℂ)]

/-- Definitional unfolding of `thm33BaseCurveDeriv`. -/
theorem thm33BaseCurveDeriv_def (A B a : ℝ) (z : ℂ) :
    thm33BaseCurveDeriv A B a z =
      ![(A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (B : ℂ)) +
          Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) / (2 * (A : ℂ) * (B : ℂ)),
        0, Complex.exp (2 * (a : ℂ) * z) / (B : ℂ)] := by rfl

/-- Analytic extension of the base timelike unit normal `E₃(z)`. -/
noncomputable def thm33BaseNormal (A B : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  -(1 - (A : ℂ) ^ 2 * Complex.exp (2 * (B : ℂ) * z))⁻¹ •
    ![2 * (A : ℂ) * Complex.exp ((B : ℂ) * z), 0,
      1 + (A : ℂ) ^ 2 * Complex.exp (2 * (B : ℂ) * z)]

/-- Definitional unfolding of `thm33BaseNormal`. -/
theorem thm33BaseNormal_def (A B : ℝ) (z : ℂ) :
    thm33BaseNormal A B z =
      -(1 - (A : ℂ) ^ 2 * Complex.exp (2 * (B : ℂ) * z))⁻¹ •
        ![2 * (A : ℂ) * Complex.exp ((B : ℂ) * z), 0,
          1 + (A : ℂ) ^ 2 * Complex.exp (2 * (B : ℂ) * z)] := by rfl

/-- Björling holomorphic vector `c'(z) + i (E₃(z) ×_L c'(z))`. -/
noncomputable def thm33BjorlingPhi (A B a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  thm33BaseCurveDeriv A B a z +
    I • lorentzCrossComplex (thm33BaseNormal A B z) (thm33BaseCurveDeriv A B a z)

/-- Definitional unfolding of `thm33BjorlingPhi`. -/
theorem thm33BjorlingPhi_def (A B a : ℝ) (z : ℂ) :
    thm33BjorlingPhi A B a z =
      thm33BaseCurveDeriv A B a z +
        I • lorentzCrossComplex (thm33BaseNormal A B z) (thm33BaseCurveDeriv A B a z) := by rfl

/-- Explicit generic parametrization (`B ≠ ± 2a`) of the twisted spacelike ZMC family. -/
noncomputable def thm33Map (A B a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp ((2 * a - B) * p 0) *
      (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cos ((2 * a + B) * p 1) +
        (2 * a + B) * Real.cos ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2)),
    Real.exp ((2 * a - B) * p 0) *
      ((2 * a + B) * Real.sin ((2 * a - B) * p 1) -
        A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sin ((2 * a + B) * p 1)) /
      (2 * A * B * (4 * a ^ 2 - B ^ 2)),
    Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (2 * a * B)]

/-- Definitional unfolding of `thm33Map`. -/
theorem thm33Map_def (A B a : ℝ) (p : Fin 2 → ℝ) :
    thm33Map A B a p =
      ![Real.exp ((2 * a - B) * p 0) *
          (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cos ((2 * a + B) * p 1) +
            (2 * a + B) * Real.cos ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2)),
        Real.exp ((2 * a - B) * p 0) *
          ((2 * a + B) * Real.sin ((2 * a - B) * p 1) -
            A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sin ((2 * a + B) * p 1)) /
          (2 * A * B * (4 * a ^ 2 - B ^ 2)),
        Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (2 * a * B)] := by rfl

/-- Holomorphic primitive `F` (`B ≠ ± 2a`) whose complex derivative is `spacelikeWeierstrassPhi`. -/
noncomputable def thm33HolPrimitive (A B a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) /
      (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ))) + Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) /
      (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ))),
    I * ((A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) /
      (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ))) - Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) /
      (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ)))),
    Complex.exp (2 * (a : ℂ) * z) / (4 * (a : ℂ) * (B : ℂ))]

/-- Definitional unfolding of `thm33HolPrimitive`. -/
theorem thm33HolPrimitive_def (A B a : ℝ) (z : ℂ) :
    thm33HolPrimitive A B a z =
      ![(A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) /
          (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ))) + Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) /
          (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ))),
        I * ((A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) /
          (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ))) - Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) /
          (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ)))),
        Complex.exp (2 * (a : ℂ) * z) / (4 * (a : ℂ) * (B : ℂ))] := by rfl

private lemma exp_real_mul_re_im (c u v : ℝ) :
    (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * I))).re =
        Real.exp (c * u) * Real.cos (c * v) ∧
      (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * I))).im =
        Real.exp (c * u) * Real.sin (c * v) := by
  have hid : (c : ℂ) * ((u : ℂ) + (v : ℂ) * I) =
      ((c * u : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hid, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by ring, by ring⟩

/-- Half of the Björling vector `c' + i(E₃ ×_L c')` equals `spacelikeWeierstrassPhi` for the
exponential Weierstrass data `(thm33DataG A B, thm33DataF A B a)`. -/
theorem thm33BjorlingPhi_half_eq_spacelikeWeierstrassPhi {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    {z : ℂ} (hden : 1 - (A : ℂ) ^ 2 * Complex.exp (2 * (B : ℂ) * z) ≠ 0) :
    (1 / 2 : ℂ) • thm33BjorlingPhi A B a z =
      spacelikeWeierstrassPhi (thm33DataG A B) (thm33DataF A B a) z := by
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  set ea := Complex.exp (2 * (a : ℂ) * z); set eb := Complex.exp ((B : ℂ) * z)
  have heb : eb ≠ 0 := Complex.exp_ne_zero _
  have hm : Complex.exp (-(B : ℂ) * z) = eb⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
  have h2b : Complex.exp (2 * (B : ℂ) * z) = eb ^ 2 := by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hp : Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) = ea * eb := by
    rw [← Complex.exp_add]; congr 1; ring
  have hq : Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) = ea * eb⁻¹ := by
    rw [← hm, ← Complex.exp_add]; congr 1; ring
  have h_ea : Complex.exp (2 * (a : ℂ) * z) = ea := by rfl
  have h_eb : Complex.exp ((B : ℂ) * z) = eb := by rfl
  rw [h2b] at hden
  ext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · simp only [Pi.smul_apply, smul_eq_mul, thm33BjorlingPhi_def, thm33BaseCurveDeriv_def,
      thm33BaseNormal_def, lorentzCrossComplex_zero, spacelikeWeierstrassPhi_zero, thm33DataG_def,
      thm33DataF_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hm, h2b, hp, hq, h_ea]; field_simp [hAc, hBc, heb, hden]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, thm33BjorlingPhi_def, thm33BaseCurveDeriv_def,
      thm33BaseNormal_def, lorentzCrossComplex_one, spacelikeWeierstrassPhi_one, thm33DataG_def,
      thm33DataF_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hm, h2b, hp, hq, h_eb]; field_simp [hAc, hBc, heb, hden]; ring
  · simp only [Pi.smul_apply, smul_eq_mul, thm33BjorlingPhi_def, thm33BaseCurveDeriv_def,
      thm33BaseNormal_def, lorentzCrossComplex_two, spacelikeWeierstrassPhi_two, thm33DataG_def,
      thm33DataF_def, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hm, h2b, hp, h_ea, h_eb]; field_simp [hAc, hBc, heb, hden]; ring

/-- `2 Re (thm33HolPrimitive)` recovers `thm33Map` and has complex derivative
`spacelikeWeierstrassPhi (thm33DataG A B) (thm33DataF A B a)`. -/
theorem thm33_weierstrass_match {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0)
    (hpm : B ^ 2 ≠ 4 * a ^ 2) :
    (∀ z k, HasDerivAt (fun w ↦ thm33HolPrimitive A B a w k)
      (spacelikeWeierstrassPhi (thm33DataG A B) (thm33DataF A B a) z k) z) ∧
      (∀ p, spacelikeWeierstrassMap (thm33HolPrimitive A B a) p = thm33Map A B a p) := by
  have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hBc : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h4 : 4 * a ^ 2 - B ^ 2 ≠ 0 := sub_ne_zero.mpr hpm.symm
  have hpR : 2 * a + B ≠ 0 := fun h0 ↦ h4 (by linear_combination (2 * a - B) * h0)
  have hqR : 2 * a - B ≠ 0 := fun h0 ↦ h4 (by linear_combination (2 * a + B) * h0)
  have hpC : 2 * (a : ℂ) + (B : ℂ) ≠ 0 := by exact_mod_cast hpR
  have hqC : 2 * (a : ℂ) - (B : ℂ) ≠ 0 := by exact_mod_cast hqR
  constructor
  · intro z k
    have hexp (c : ℂ) : HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (c * Complex.exp (c * z)) z :=
      ((Complex.hasDerivAt_exp (c * z)).scomp z ((hasDerivAt_id z).const_mul c)).congr_deriv
        (by simp [mul_comm])
    have h1 := ((hexp (2 * (a : ℂ) + (B : ℂ))).const_mul (A : ℂ)).div_const
      (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ)))
    have h2 := (hexp (2 * (a : ℂ) - (B : ℂ))).div_const
      (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ)))
    have h3 := (hexp (2 * (a : ℂ))).div_const (4 * (a : ℂ) * (B : ℂ))
    set ea := Complex.exp (2 * (a : ℂ) * z); set eb := Complex.exp ((B : ℂ) * z)
    have heb : eb ≠ 0 := Complex.exp_ne_zero _
    have hm : Complex.exp (-(B : ℂ) * z) = eb⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
    have hpp : Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) = ea * eb := by
      rw [← Complex.exp_add]; congr 1; ring
    have hqq : Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) = ea * eb⁻¹ := by
      rw [← hm, ← Complex.exp_add]; congr 1; ring
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine (h1.add h2).congr_deriv ?_
      simp only [spacelikeWeierstrassPhi_zero, thm33DataG_def, thm33DataF_def]
      rw [hm, hpp, hqq]; field_simp [hAc, hBc, hpC, hqC, heb]; ring
    · refine ((h1.sub h2).const_mul I).congr_deriv ?_
      simp only [spacelikeWeierstrassPhi_one, thm33DataG_def, thm33DataF_def]
      rw [hm, hpp, hqq]; field_simp [hAc, hBc, hpC, hqC, heb]; ring
    · refine h3.congr_deriv ?_
      simp only [spacelikeWeierstrassPhi_two, thm33DataG_def, thm33DataF_def]
      rw [hm, hpp]; field_simp [hAc, hBc, hac, heb]; ring
  · intro p
    have h4eq : (4 * a ^ 2 - B ^ 2 : ℝ) = (2 * a + B) * (2 * a - B) := by ring
    have hexp_plus : Real.exp ((2 * a + B) * p 0) =
        Real.exp ((2 * a - B) * p 0) * Real.exp (2 * B * p 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have hre1 (r c : ℝ) (w : ℂ) (hw : w = ((r : ℝ) : ℂ) *
        Complex.exp ((c : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * I))) :
        w.re = r * (Real.exp (c * p 0) * Real.cos (c * p 1)) ∧
          w.im = r * (Real.exp (c * p 0) * Real.sin (c * p 1)) := by
      rw [hw, Complex.re_ofReal_mul, Complex.im_ofReal_mul, (exp_real_mul_re_im c (p 0) (p 1)).1,
        (exp_real_mul_re_im c (p 0) (p 1)).2]; exact ⟨rfl, rfl⟩
    have hc1 := hre1 (A / (4 * B * (2 * a + B))) (2 * a + B)
      ((A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * ((p 0 : ℂ) + (p 1 : ℂ) * I)) /
        (4 * (B : ℂ) * (2 * (a : ℂ) + (B : ℂ)))) (by
        rw [show (2 * (a : ℂ) + (B : ℂ)) = ((2 * a + B : ℝ) : ℂ) by push_cast; ring]
        push_cast; ring)
    have hc2 := hre1 (1 / (4 * A * B * (2 * a - B))) (2 * a - B)
      (Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * ((p 0 : ℂ) + (p 1 : ℂ) * I)) /
        (4 * (A : ℂ) * (B : ℂ) * (2 * (a : ℂ) - (B : ℂ)))) (by
        rw [show (2 * (a : ℂ) - (B : ℂ)) = ((2 * a - B : ℝ) : ℂ) by push_cast; ring]
        push_cast; ring)
    have hc3 := hre1 (1 / (4 * a * B)) (2 * a)
      (Complex.exp (2 * (a : ℂ) * ((p 0 : ℂ) + (p 1 : ℂ) * I)) / (4 * (a : ℂ) * (B : ℂ))) (by
        rw [show (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) by push_cast; ring]; push_cast; ring)
    ext k
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [spacelikeWeierstrassMap_apply, thm33HolPrimitive_def, thm33Map_def,
        Matrix.cons_val_zero, Complex.add_re]
      rw [hc1.1, hc2.1, h4eq, hexp_plus]; field_simp [hA, hB, hpR, hqR]; ring
    · simp only [spacelikeWeierstrassMap_apply, thm33HolPrimitive_def, thm33Map_def,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show ∀ z w : ℂ, (I * (z - w)).re = -(z.im - w.im) by intro z w; simp,
        hc1.2, hc2.2, h4eq, hexp_plus]; field_simp [hA, hB, hpR, hqR]; ring
    · simp only [spacelikeWeierstrassMap_apply, thm33HolPrimitive_def, thm33Map_def,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hc3.1]; ring

/-- Witness that omitting the factor `2` from `X = 2 Re ∫ φ` disagrees with `thm33Map` at the
origin `(0, 0)` for `(A, B, a) = (1, 1, 1)`. -/
theorem wr_factor_two_discrepancy :
    (thm33HolPrimitive 1 1 1 0 2).re = (1 / 4 : ℝ) ∧
      thm33Map 1 1 1 (uvVec 0 0) 2 = (1 / 2 : ℝ) ∧
      (thm33HolPrimitive 1 1 1 0 2).re ≠ thm33Map 1 1 1 (uvVec 0 0) 2 := by
  simp [thm33HolPrimitive_def, thm33Map_def]

/-- Logarithmic change of variable `z = -log w` (`n = B ≠ 0`, `m = 2a`) transforming the
exponential Weierstrass data `(thm33DataG, thm33DataF)` into `(w^n, -(2n)⁻¹ w^{-(n+m+1)} dw)`,
which rescales by the nonzero dilation factor `-2n` to `w^{-(n+m+1)} dw`. -/
theorem thm33_change_of_var_to_enneper (n m : ℤ) (hn : n ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    thm33DataG 1 (n : ℝ) (-Complex.log w) = w ^ n ∧
      thm33DataF 1 (n : ℝ) ((m : ℝ) / 2) (-Complex.log w) * (-w⁻¹) =
        -((2 * (n : ℂ))⁻¹) * w ^ (-(n + m + 1)) ∧
      (-2 * (n : ℂ)) * (thm33DataF 1 (n : ℝ) ((m : ℝ) / 2) (-Complex.log w) * (-w⁻¹)) =
        w ^ (-(n + m + 1)) := by
  have hlog : Complex.exp (Complex.log w) = w := Complex.exp_log hw
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hF : thm33DataF 1 (n : ℝ) ((m : ℝ) / 2) (-Complex.log w) * (-w⁻¹) =
      -((2 * (n : ℂ))⁻¹) * w ^ (-(n + m + 1)) := by
    simp only [thm33DataF_def, Complex.ofReal_one, one_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    have hpow : Complex.exp ((2 * ((m : ℂ) / 2) + (n : ℂ)) * (-Complex.log w)) =
        w ^ (-(n + m)) := by
      rw [show (2 * ((m : ℂ) / 2) + (n : ℂ)) * (-Complex.log w) =
        (-(n + m) : ℤ) * Complex.log w by push_cast; ring, Complex.exp_int_mul, hlog]
    rw [hpow]
    have hexp : w ^ (-(n + m)) * w⁻¹ = w ^ (-(n + m + 1)) := by
      rw [← _root_.zpow_neg_one, ← zpow_add₀ hw]; congr 1; ring
    linear_combination -((2 * (n : ℂ))⁻¹ * hexp)
  refine ⟨?_, hF, ?_⟩
  · simp only [thm33DataG_def, Complex.ofReal_one, div_one, neg_mul, mul_neg, neg_neg]
    rw [show ((n : ℝ) : ℂ) * Complex.log w = (n : ℂ) * Complex.log w by norm_cast,
      Complex.exp_int_mul, hlog]
  · rw [hF]
    have h2n : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hnC
    field_simp [h2n]

end ExponentialSpacelikeData

/-! ### 2. Spacelike Family `ℰ_s(n, m)`, Periods, Identifications, and Examples -/

section SpacelikeEnneperFamily

/-- Weierstrass 1-form `φ` of the spacelike family `ℰ_s(n, m)` with `g(z) = z^n` and
`ω = z^{-(n + m + 1)} dz`. -/
noncomputable def enneperSpacelikePhi (n m : ℤ) (z : ℂ) : Fin 3 → ℂ :=
  spacelikeWeierstrassPhi (fun w ↦ w ^ n) (fun w ↦ w ^ (-(n + m + 1))) z

/-- Definitional unfolding of `enneperSpacelikePhi`. -/
theorem enneperSpacelikePhi_def (n m : ℤ) (z : ℂ) :
    enneperSpacelikePhi n m z =
      spacelikeWeierstrassPhi (fun w ↦ w ^ n) (fun w ↦ w ^ (-(n + m + 1))) z := by rfl

/-- Explicit Laurent expansion of `enneperSpacelikePhi n m` on `ℂˣ`. -/
theorem enneperSpacelikePhi_laurent (n m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    enneperSpacelikePhi n m z 0 = (1 / 2 : ℂ) * (z ^ (-(n + m + 1)) + z ^ (n - m - 1)) ∧
      enneperSpacelikePhi n m z 1 = (I / 2) * (z ^ (-(n + m + 1)) - z ^ (n - m - 1)) ∧
      enneperSpacelikePhi n m z 2 = z ^ (-m - 1) := by
  have h1 : (z ^ n) ^ 2 * z ^ (-(n + m + 1)) = z ^ (n - m - 1) := by
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hz]; congr 1; push_cast; ring
  have h2 : z ^ n * z ^ (-(n + m + 1)) = z ^ (-m - 1) := by rw [← zpow_add₀ hz]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [enneperSpacelikePhi_def, spacelikeWeierstrassPhi_zero]
    linear_combination (1 / 2 : ℂ) * h1
  · simp only [enneperSpacelikePhi_def, spacelikeWeierstrassPhi_one]
    linear_combination -(I / 2) * h1
  · simp only [enneperSpacelikePhi_def, spacelikeWeierstrassPhi_two, h2]

/-- Witness that `φ₂` for `ℰ_s(1, 0)` at `z = 2` has a minus sign rather than a plus sign between
the two Laurent terms. -/
theorem erratum_line1004_phi2_sign :
    enneperSpacelikePhi 1 0 2 1 ≠
      (I / 2) * ((2 : ℂ) ^ (-(1 + 0 + 1 : ℤ)) + (2 : ℂ) ^ (-(-(1 : ℤ) + 0 + 1))) := by
  rw [(enneperSpacelikePhi_laurent 1 0 (by norm_num)).2.1]
  intro h; have h1 := congrArg Complex.im h; norm_num [_root_.zpow_neg] at h1

private lemma circleIntegral_zpow (k : ℤ) :
    (∮ z in C(0, 1), z ^ k) = if k = -1 then 2 * π * I else 0 := by
  split_ifs with hk
  · subst hk; simpa [_root_.zpow_neg_one] using
      circleIntegral.integral_sub_center_inv (0 : ℂ) one_ne_zero
  · simpa using circleIntegral.integral_sub_zpow_of_ne hk (0 : ℂ) 0 1

private lemma circleIntegrable_zpow (k : ℤ) : CircleIntegrable (fun z : ℂ ↦ z ^ k) 0 1 :=
  (continuousOn_id.zpow₀ k fun z hz ↦ Or.inl fun h0 ↦ by
    change z = 0 at h0; rw [h0, Metric.mem_sphere, dist_self] at hz
    norm_num at hz).circleIntegrable zero_le_one

private lemma sphere_ne_zero {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := fun h0 ↦ by
  rw [h0, Metric.mem_sphere, dist_self] at hz; norm_num at hz

/-- Exact complex circle integrals `∮_{|z|=1} φ_k(z) dz` for `ℰ_s(n, m)`. -/
theorem enneperSpacelikePhi_circleIntegral (n m : ℤ) :
    (∮ z in C(0, 1), enneperSpacelikePhi n m z 0) =
        π * I * ((if n + m = 0 then (1 : ℂ) else 0) + (if n - m = 0 then 1 else 0)) ∧
      (∮ z in C(0, 1), enneperSpacelikePhi n m z 1) =
        -(π : ℂ) * ((if n + m = 0 then (1 : ℂ) else 0) - (if n - m = 0 then 1 else 0)) ∧
      (∮ z in C(0, 1), enneperSpacelikePhi n m z 2) =
        (2 * π * I : ℂ) * (if m = 0 then (1 : ℂ) else 0) := by
  have heq0 : (∮ z in C(0, 1), enneperSpacelikePhi n m z 0) =
      (1 / 2 : ℂ) * ((∮ z in C(0, 1), z ^ (-(n + m + 1))) +
        (∮ z in C(0, 1), z ^ (n - m - 1))) := by
    rw [← circleIntegral.integral_add (circleIntegrable_zpow _) (circleIntegrable_zpow _),
      ← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr zero_le_one fun z hz ↦
      (enneperSpacelikePhi_laurent n m (sphere_ne_zero hz)).1
  have heq1 : (∮ z in C(0, 1), enneperSpacelikePhi n m z 1) =
      (I / 2) * ((∮ z in C(0, 1), z ^ (-(n + m + 1))) -
        (∮ z in C(0, 1), z ^ (n - m - 1))) := by
    rw [← circleIntegral.integral_sub (circleIntegrable_zpow _) (circleIntegrable_zpow _),
      ← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr zero_le_one fun z hz ↦
      (enneperSpacelikePhi_laurent n m (sphere_ne_zero hz)).2.1
  have heq2 : (∮ z in C(0, 1), enneperSpacelikePhi n m z 2) = (∮ z in C(0, 1), z ^ (-m - 1)) :=
    circleIntegral.integral_congr zero_le_one fun z hz ↦
      (enneperSpacelikePhi_laurent n m (sphere_ne_zero hz)).2.2
  have hk1 : (-(n + m + 1) = -1) ↔ n + m = 0 := by omega
  have hk2 : (n - m - 1 = -1) ↔ n - m = 0 := by omega
  have hk3 : (-m - 1 = -1) ↔ m = 0 := by omega
  rw [heq0, heq1, heq2, circleIntegral_zpow, circleIntegral_zpow, circleIntegral_zpow]
  simp only [hk1, hk2, hk3]
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> ring
  · by_cases h1 : n + m = 0 <;> by_cases h2 : n - m = 0 <;> simp only [h1, h2, ↓reduceIte]
    · ring
    · linear_combination ↑π * Complex.I_sq
    · linear_combination -↑π * Complex.I_sq
    · ring
  · split_ifs <;> simp

/-- Exact real periods `Re ∮_{|z|=1} φ_k(z) dz` of `ℰ_s(n, m)`. -/
theorem enneperSpacelikePhi_realPeriod (n m : ℤ) :
    (∮ z in C(0, 1), enneperSpacelikePhi n m z 0).re = 0 ∧
      (∮ z in C(0, 1), enneperSpacelikePhi n m z 1).re =
        Real.pi * ((if n - m = 0 then (1 : ℝ) else 0) - (if n + m = 0 then 1 else 0)) ∧
      (∮ z in C(0, 1), enneperSpacelikePhi n m z 2).re = 0 := by
  obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_circleIntegral n m
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; split_ifs <;> simp
  · rw [h1]; split_ifs <;> simp
  · rw [h2]; split_ifs <;> simp

/-- For `(n, m) ≠ (0, 0)`, `ℰ_s(n, m)` has a nonzero real period in `φ₂` iff `n + m = 0` or
`n - m = 0`. -/
theorem enneperSpacelikePhi_realPeriod_ne_zero_iff {n m : ℤ} (hnm : n ≠ 0 ∨ m ≠ 0) :
    (∮ z in C(0, 1), enneperSpacelikePhi n m z 1).re ≠ 0 ↔ n + m = 0 ∨ n - m = 0 := by
  rw [(enneperSpacelikePhi_realPeriod n m).2.1]
  have hnot : ¬ (n + m = 0 ∧ n - m = 0) := fun ⟨h1, h2⟩ ↦ by
    rcases hnm with hn | hm <;> [exact hn (by omega); exact hm (by omega)]
  by_cases h1 : n - m = 0 <;> by_cases h2 : n + m = 0
  · exact absurd ⟨h2, h1⟩ hnot
  · simp [h1, h2, Real.pi_ne_zero]
  · simp [h1, h2, Real.pi_ne_zero]
  · simp [h1, h2]

/-- At `(n, m) = (0, 0)`, `φ₂` vanishes identically and all real periods are zero. -/
theorem enneperSpacelikePhi_realPeriod_zero_zero :
    (∀ z : ℂ, enneperSpacelikePhi 0 0 z 1 = 0) ∧
      (∮ z in C(0, 1), enneperSpacelikePhi 0 0 z 1).re = 0 :=
  ⟨fun _ ↦ by simp [enneperSpacelikePhi_def],
    by rw [(enneperSpacelikePhi_realPeriod 0 0).2.1]; norm_num⟩

/-- Standard parametrization of the spacelike Enneper surface in isothermal coordinates `(u, v)`. -/
noncomputable def spacelikeEnneperFormula (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.exp u * ((Real.exp (2 * u) * Real.cos (3 * v) + 3 * Real.cos v) / 3),
    Real.exp u * ((Real.exp (2 * u) * Real.sin (3 * v) - 3 * Real.sin v) / 3),
    -Real.exp (2 * u) * Real.cos (2 * v)]

/-- Definitional unfolding of `spacelikeEnneperFormula`. -/
theorem spacelikeEnneperFormula_def (u v : ℝ) :
    spacelikeEnneperFormula u v =
      ![Real.exp u * ((Real.exp (2 * u) * Real.cos (3 * v) + 3 * Real.cos v) / 3),
        Real.exp u * ((Real.exp (2 * u) * Real.sin (3 * v) - 3 * Real.sin v) / 3),
        -Real.exp (2 * u) * Real.cos (2 * v)] := by rfl

/-- Holomorphic primitive on `ℂˣ` for `ℰ_s(1, 2)`. -/
noncomputable def enneper12Hol (z : ℂ) : Fin 3 → ℂ :=
  ![-(1 / 6 : ℂ) * (z ^ (-3 : ℤ) + 3 * z ^ (-1 : ℤ)),
    -(I / 6) * (z ^ (-3 : ℤ) - 3 * z ^ (-1 : ℤ)), -(1 / 2 : ℂ) * z ^ (-2 : ℤ)]

/-- Definitional unfolding of `enneper12Hol`. -/
theorem enneper12Hol_def (z : ℂ) :
    enneper12Hol z =
      ![-(1 / 6 : ℂ) * (z ^ (-3 : ℤ) + 3 * z ^ (-1 : ℤ)),
        -(I / 6) * (z ^ (-3 : ℤ) - 3 * z ^ (-1 : ℤ)), -(1 / 2 : ℂ) * z ^ (-2 : ℤ)] := by rfl

private lemma enneper12Hol_sign_re {s : ℝ} (hs : s ^ 2 = 1) (u v : ℝ) (k : Fin 3) :
    2 * (enneper12Hol ((s : ℂ) * Complex.exp (-(u : ℂ) + (-(s : ℂ) * (v : ℂ)) * I)) k).re =
      ![-s, (1 : ℝ), 1] k * spacelikeEnneperFormula u v k := by
  set w := (s : ℂ) * Complex.exp (-(u : ℂ) + (-(s : ℂ) * (v : ℂ)) * I)
  have hpow (j : ℕ) : w ^ (-(j : ℤ)) = (s : ℂ) ^ j *
      Complex.exp (((j : ℝ) : ℂ) * ((u : ℂ) + ((s * v : ℝ) : ℂ) * I)) := by
    rw [_root_.zpow_neg, _root_.zpow_natCast, mul_pow, _root_.mul_inv_rev, mul_comm (_⁻¹) _]
    have hsj : ((s : ℂ) ^ j)⁻¹ = (s : ℂ) ^ j := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← mul_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one]
      exact congrArg ((↑) : ℝ → ℂ) (by rw [← sq, hs, one_pow])
    rw [hsj, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 2; push_cast; ring
  have hre (j : ℕ) : (w ^ (-(j : ℤ))).re =
      s ^ j * Real.exp ((j : ℝ) * u) * Real.cos ((j : ℝ) * v) := by
    rw [hpow j, ← Complex.ofReal_pow, Complex.re_ofReal_mul, (exp_real_mul_re_im j u (s * v)).1]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> [simp; simp [mul_neg, Real.cos_neg]]; ring
  have him (j : ℕ) : (w ^ (-(j : ℤ))).im =
      s * (s ^ j * Real.exp ((j : ℝ) * u) * Real.sin ((j : ℝ) * v)) := by
    rw [hpow j, ← Complex.ofReal_pow, Complex.im_ofReal_mul, (exp_real_mul_re_im j u (s * v)).2]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> [simp; simp [mul_neg, Real.sin_neg]]; ring
  have he2 : Real.exp (2 * u) * Real.exp u = Real.exp (3 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs3 : s ^ 3 = s := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hs, one_mul]
  have hr_of (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := Complex.re_ofReal_mul r z
  have hi_of (r : ℝ) (z : ℂ) : (-(I * (r : ℂ)) * z).re = r * z.im := by simp [mul_assoc]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [enneper12Hol_def, Matrix.cons_val_zero]
    rw [show (-(1 / 6 : ℂ) * (w ^ (-3 : ℤ) + 3 * w ^ (-1 : ℤ))) = ((-(1 / 6 : ℝ) : ℝ) : ℂ) *
      (w ^ (-((3 : ℕ) : ℤ)) + ((3 : ℝ) : ℂ) * w ^ (-((1 : ℕ) : ℤ))) by push_cast; rfl,
      hr_of, Complex.add_re, hr_of, hre 3, hre 1, hs3, pow_one]
    simp [spacelikeEnneperFormula_def, ← he2]; ring
  · rw [enneper12Hol_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (-(I / 6) * (w ^ (-3 : ℤ) - 3 * w ^ (-1 : ℤ))) = -(I * ((1 / 6 : ℝ) : ℂ)) *
      (w ^ (-((3 : ℕ) : ℤ)) - ((3 : ℝ) : ℂ) * w ^ (-((1 : ℕ) : ℤ))) by push_cast; ring,
      hi_of, Complex.sub_im, Complex.im_ofReal_mul, him 3, him 1, hs3, pow_one]
    simp only [spacelikeEnneperFormula_def, Matrix.cons_val_one, Matrix.cons_val_zero,
      Nat.cast_ofNat, Nat.cast_one, one_mul]
    rw [show s * (s * Real.exp (3 * u) * Real.sin (3 * v)) =
      s ^ 2 * Real.exp (3 * u) * Real.sin (3 * v) by ring,
      show s * (s * Real.exp u * Real.sin v) = s ^ 2 * Real.exp u * Real.sin v by ring,
      hs, ← he2]; ring
  · rw [enneper12Hol_def, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show (-(1 / 2 : ℂ) * w ^ (-2 : ℤ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) * w ^ (-((2 : ℕ) : ℤ)) by
      push_cast; rfl, hr_of, hre 2, hs]
    simp [spacelikeEnneperFormula_def]

/-- `ℰ_s(1, 2)` recovers `spacelikeEnneperFormula` under `z = -exp(-u + i v)` (`2 Re`), and up to
`x₁`-reflection under `z = exp(-u - i v)`. -/
theorem enneperSpacelike_one_two_eq_spacelikeEnneper :
    (∀ {z : ℂ}, z ≠ 0 → ∀ k,
      HasDerivAt (fun w ↦ enneper12Hol w k) (enneperSpacelikePhi 1 2 z k) z) ∧
      (∀ (u v : ℝ) (k : Fin 3),
        2 * (enneper12Hol (-Complex.exp (-(u : ℂ) + (v : ℂ) * I)) k).re =
          spacelikeEnneperFormula u v k) ∧
      (∀ (u v : ℝ) (k : Fin 3),
        2 * (enneper12Hol (Complex.exp (-(u : ℂ) - (v : ℂ) * I)) k).re =
          ![(-1 : ℝ), 1, 1] k * spacelikeEnneperFormula u v k) := by
  refine ⟨?_, fun u v k ↦ ?_, fun u v k ↦ ?_⟩
  · intro z hz k
    have hz1 : HasDerivAt (fun w : ℂ ↦ w ^ (-1 : ℤ)) ((-1 : ℤ) * z ^ (-2 : ℤ)) z := by
      simpa using hasDerivAt_zpow (-1 : ℤ) z (Or.inl hz)
    have hz2 : HasDerivAt (fun w : ℂ ↦ w ^ (-2 : ℤ)) ((-2 : ℤ) * z ^ (-3 : ℤ)) z := by
      simpa using hasDerivAt_zpow (-2 : ℤ) z (Or.inl hz)
    have hz3 : HasDerivAt (fun w : ℂ ↦ w ^ (-3 : ℤ)) ((-3 : ℤ) * z ^ (-4 : ℤ)) z := by
      simpa using hasDerivAt_zpow (-3 : ℤ) z (Or.inl hz)
    obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_laurent 1 2 hz
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine ((hz3.add (hz1.const_mul 3)).const_mul (-(1 / 6 : ℂ))).congr_deriv ?_
      rw [h0]; norm_num; ring
    · refine ((hz3.sub (hz1.const_mul 3)).const_mul (-(I / 6))).congr_deriv ?_
      rw [h1]; norm_num; ring
    · refine (hz2.const_mul (-(1 / 2 : ℂ))).congr_deriv ?_; rw [h2]; norm_num; ring
  · have h := enneper12Hol_sign_re (s := -1) (by norm_num) u v k
    rw [show ((-1 : ℝ) : ℂ) * Complex.exp (-(u : ℂ) + (-((-1 : ℝ) : ℂ) * (v : ℂ)) * I) =
      -Complex.exp (-(u : ℂ) + (v : ℂ) * I) by push_cast; ring] at h
    rw [h]; fin_cases k <;> simp
  · have h := enneper12Hol_sign_re (s := 1) (by norm_num) u v k
    rw [show ((1 : ℝ) : ℂ) * Complex.exp (-(u : ℂ) + (-((1 : ℝ) : ℂ) * (v : ℂ)) * I) =
      Complex.exp (-(u : ℂ) - (v : ℂ) * I) by push_cast; ring] at h
    exact h

/-- Standard parametrization of the elliptic catenoid `(sinh u cos v, sinh u sin v, u)`. -/
noncomputable def ellipticCatenoidFormula (u v : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh u * Real.cos v, Real.sinh u * Real.sin v, u]

/-- Definitional unfolding of `ellipticCatenoidFormula`. -/
theorem ellipticCatenoidFormula_def (u v : ℝ) :
    ellipticCatenoidFormula u v = ![Real.sinh u * Real.cos v, Real.sinh u * Real.sin v, u] := by rfl

/-- Holomorphic primitive `F(w)` pulled back by `w = log z` (`z = exp w`) for `ℰ_s(1, 0)`. -/
noncomputable def ecatHol (w : ℂ) : Fin 3 → ℂ :=
  ![(1 / 2 : ℂ) * (Complex.exp w - Complex.exp (-w)),
    -(I / 2) * (Complex.exp w + Complex.exp (-w)), w]

/-- Definitional unfolding of `ecatHol`. -/
theorem ecatHol_def (w : ℂ) :
    ecatHol w =
      ![(1 / 2 : ℂ) * (Complex.exp w - Complex.exp (-w)),
        -(I / 2) * (Complex.exp w + Complex.exp (-w)), w] := by rfl

/-- `ℰ_s(1, 0)` pulls back along `z = exp w` to a holomorphic primitive whose real part is the
elliptic catenoid `ellipticCatenoidFormula`. -/
theorem enneperSpacelike_one_zero_eq_ellipticCatenoid :
    (∀ z k, HasDerivAt (fun w ↦ ecatHol w k)
        (Complex.exp z * enneperSpacelikePhi 1 0 (Complex.exp z) k) z) ∧
      (∀ (u v : ℝ) (k : Fin 3),
        (ecatHol ((u : ℂ) + (v : ℂ) * I) k).re = ellipticCatenoidFormula u v k) := by
  constructor
  · intro z k
    obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_laurent 1 0 (Complex.exp_ne_zero z)
    rw [show (-(1 + 0 + 1 : ℤ)) = -2 by rfl, show (1 - 0 - 1 : ℤ) = 0 by rfl] at h0 h1
    rw [show (-0 - 1 : ℤ) = -1 by rfl] at h2
    have hpe : HasDerivAt Complex.exp (Complex.exp z) z := Complex.hasDerivAt_exp z
    have hne : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w)) (-Complex.exp (-z)) z :=
      ((Complex.hasDerivAt_exp (-z)).scomp z (hasDerivAt_id z).neg).congr_deriv (by simp)
    have ha : Complex.exp z * (Complex.exp z) ^ (-2 : ℤ) = Complex.exp (-z) := by
      rw [← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
    have hb : Complex.exp z * (Complex.exp z) ^ (0 : ℤ) = Complex.exp z := by simp
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine ((hpe.sub hne).const_mul (1 / 2 : ℂ)).congr_deriv ?_
      rw [h0, mul_left_comm _ (1 / 2 : ℂ), mul_add, ha, hb]; ring
    · refine ((hpe.add hne).const_mul (-(I / 2))).congr_deriv ?_
      rw [h1, mul_left_comm _ (I / 2), mul_sub, ha, hb]; ring
    · refine (hasDerivAt_id z).congr_deriv ?_; rw [h2]; simp [Complex.exp_ne_zero z]
  · intro u v k
    have hpos := exp_real_mul_re_im 1 u v; have hneg := exp_real_mul_re_im (-1) u v
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul, Real.cos_neg,
      Real.sin_neg] at hpos hneg
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · simp only [ecatHol_def, ellipticCatenoidFormula_def, Matrix.cons_val_zero]
      rw [Real.sinh_eq, show ((1 / 2 : ℂ) * (Complex.exp ((u : ℂ) + (v : ℂ) * I) -
        Complex.exp (-((u : ℂ) + (v : ℂ) * I)))).re = (1 / 2 : ℝ) *
          ((Complex.exp ((u : ℂ) + (v : ℂ) * I)).re - (Complex.exp (-((u : ℂ) + (v : ℂ) * I))).re)
        by simp, hpos.1, hneg.1]; ring
    · simp only [ecatHol_def, ellipticCatenoidFormula_def, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [Real.sinh_eq, show (-(I / 2) * (Complex.exp ((u : ℂ) + (v : ℂ) * I) +
        Complex.exp (-((u : ℂ) + (v : ℂ) * I)))).re = (1 / 2 : ℝ) *
          ((Complex.exp ((u : ℂ) + (v : ℂ) * I)).im + (Complex.exp (-((u : ℂ) + (v : ℂ) * I))).im)
        by simp, hpos.2, hneg.2]; ring
    · simp [ecatHol_def, ellipticCatenoidFormula_def]

private lemma meromorphicOrderAt_two_zpow_add {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) {k₁ k₂ : ℤ}
    (hk : k₁ < k₂) :
    meromorphicOrderAt (fun z : ℂ ↦ c₁ * z ^ k₁ + c₂ * z ^ k₂) 0 = (k₁ : WithTop ℤ) := by
  have hm : MeromorphicAt (fun z : ℂ ↦ c₁ * z ^ k₁ + c₂ * z ^ k₂) 0 := by fun_prop
  refine (meromorphicOrderAt_eq_int_iff hm).2 ?_
  let d : ℕ := (k₂ - k₁).toNat; have hd : 0 < d := by omega
  have hkd : (d : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨fun z ↦ c₁ + c₂ * z ^ d, by fun_prop, by simpa [zero_pow hd.ne'] using hc₁, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzd : z ^ k₂ = z ^ k₁ * z ^ d := by
    rw [← _root_.zpow_natCast, ← zpow_add₀ hz, hkd]; congr 1; ring
  simp [sub_zero, smul_eq_mul, hzd]; ring

private lemma meromorphicOrderAt_const_zpow {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    meromorphicOrderAt (fun z : ℂ ↦ c * z ^ k) 0 = (k : WithTop ℤ) := by
  have hm : MeromorphicAt (fun z : ℂ ↦ c * z ^ k) 0 := by fun_prop
  refine (meromorphicOrderAt_eq_int_iff hm).2 ⟨fun _ ↦ c, by fun_prop, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z _; simp [sub_zero, smul_eq_mul, mul_comm]

/-- Meromorphic orders of `ℰ_s(n, m)` (`n > 0`) at `z = 0` and at `z = ∞` (via `-φ(1/w) / w²`). -/
theorem meromorphicOrderAt_es_ends {n m : ℤ} (hn : 0 < n) :
    (meromorphicOrderAt (fun z ↦ enneperSpacelikePhi n m z 0) 0 = (-(n + m + 1) : ℤ) ∧
      meromorphicOrderAt (fun z ↦ enneperSpacelikePhi n m z 1) 0 = (-(n + m + 1) : ℤ) ∧
      meromorphicOrderAt (fun z ↦ enneperSpacelikePhi n m z 2) 0 = (-m - 1 : ℤ)) ∧
    (meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi n m w⁻¹ 0 / w ^ 2) 0 = (m - n - 1 : ℤ) ∧
      meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi n m w⁻¹ 1 / w ^ 2) 0 = (m - n - 1 : ℤ) ∧
      meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi n m w⁻¹ 2 / w ^ 2) 0 = (m - 1 : ℤ)) := by
  have hinv (k : ℤ) {w : ℂ} (hw : w ≠ 0) : (w⁻¹) ^ k / w ^ 2 = w ^ (-k - 2) := by
    rw [_root_.inv_zpow', ← _root_.zpow_natCast w 2, div_eq_mul_inv, ← _root_.zpow_neg,
      ← zpow_add₀ hw]; congr 1
  have hc0 : (fun z : ℂ ↦ enneperSpacelikePhi n m z 0) =ᶠ[𝓝[≠] 0]
      fun z ↦ (1 / 2 : ℂ) * z ^ (-(n + m + 1)) + (1 / 2 : ℂ) * z ^ (n - m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(enneperSpacelikePhi_laurent n m hz).1]; ring
  have hc1 : (fun z : ℂ ↦ enneperSpacelikePhi n m z 1) =ᶠ[𝓝[≠] 0]
      fun z ↦ (I / 2) * z ^ (-(n + m + 1)) + (-(I / 2)) * z ^ (n - m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(enneperSpacelikePhi_laurent n m hz).2.1]; ring
  have hc2 : (fun z : ℂ ↦ enneperSpacelikePhi n m z 2) =ᶠ[𝓝[≠] 0]
      fun z ↦ (1 : ℂ) * z ^ (-m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [(enneperSpacelikePhi_laurent n m hz).2.2, one_mul]
  have hi0 : (fun w : ℂ ↦ -enneperSpacelikePhi n m w⁻¹ 0 / w ^ 2) =ᶠ[𝓝[≠] 0]
      fun w ↦ (-(1 / 2 : ℂ)) * w ^ (m - n - 1) + (-(1 / 2 : ℂ)) * w ^ (n + m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(enneperSpacelikePhi_laurent n m (inv_ne_zero hw)).1]
    have ha := hinv (-(n + m + 1)) hw; have hb := hinv (n - m - 1) hw
    rw [show -(-(n + m + 1)) - 2 = n + m - 1 by ring] at ha
    rw [show -(n - m - 1) - 2 = m - n - 1 by ring] at hb
    linear_combination -(1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb
  have hi1 : (fun w : ℂ ↦ -enneperSpacelikePhi n m w⁻¹ 1 / w ^ 2) =ᶠ[𝓝[≠] 0]
      fun w ↦ (I / 2) * w ^ (m - n - 1) + (-(I / 2)) * w ^ (n + m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(enneperSpacelikePhi_laurent n m (inv_ne_zero hw)).2.1]
    have ha := hinv (-(n + m + 1)) hw; have hb := hinv (n - m - 1) hw
    rw [show -(-(n + m + 1)) - 2 = n + m - 1 by ring] at ha
    rw [show -(n - m - 1) - 2 = m - n - 1 by ring] at hb
    linear_combination -(I / 2) * ha + (I / 2) * hb
  have hi2 : (fun w : ℂ ↦ -enneperSpacelikePhi n m w⁻¹ 2 / w ^ 2) =ᶠ[𝓝[≠] 0]
      fun w ↦ (-1 : ℂ) * w ^ (m - 1) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(enneperSpacelikePhi_laurent n m (inv_ne_zero hw)).2.2, neg_div, hinv (-m - 1) hw,
      show -(-m - 1) - 2 = m - 1 by ring]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    [rw [meromorphicOrderAt_congr hc0]; rw [meromorphicOrderAt_congr hc1];
      rw [meromorphicOrderAt_congr hc2]; rw [meromorphicOrderAt_congr hi0];
      rw [meromorphicOrderAt_congr hi1]; rw [meromorphicOrderAt_congr hi2]] <;>
    first | exact meromorphicOrderAt_two_zpow_add (by norm_num) (by omega)
          | exact meromorphicOrderAt_const_zpow one_ne_zero _
          | exact meromorphicOrderAt_const_zpow (by norm_num) _

/-- Holomorphic primitive on `ℂˣ` for `ℰ_s(2, -1)`. -/
noncomputable def es2neg1Hol (z : ℂ) : Fin 3 → ℂ :=
  ![(1 / 2 : ℂ) * (-z ^ (-1 : ℤ) + z ^ (3 : ℤ) / 3),
    (I / 2) * (-z ^ (-1 : ℤ) - z ^ (3 : ℤ) / 3), z]

/-- Definitional unfolding of `es2neg1Hol`. -/
theorem es2neg1Hol_def (z : ℂ) :
    es2neg1Hol z =
      ![(1 / 2 : ℂ) * (-z ^ (-1 : ℤ) + z ^ (3 : ℤ) / 3),
        (I / 2) * (-z ^ (-1 : ℤ) - z ^ (3 : ℤ) / 3), z] := by rfl

/-- End orders, vanishing real periods, holomorphic primitive on `ℂˣ`, and local non-injectivity
of `g(z) = z²` near `0` for `ℰ_s(2, -1)`. -/
theorem example_Es_two_neg_one :
    ((2 : ℤ) + (-1) ≠ 0 ∧ (2 : ℤ) - (-1) ≠ 0) ∧
      (∀ k, (∮ z in C(0, 1), enneperSpacelikePhi 2 (-1) z k).re = 0) ∧
      (∀ {z : ℂ}, z ≠ 0 → ∀ k,
        HasDerivAt (fun w ↦ es2neg1Hol w k) (enneperSpacelikePhi 2 (-1) z k) z) ∧
      (meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 2 (-1) z 0) 0 = (-2 : ℤ) ∧
        meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 2 (-1) z 1) 0 = (-2 : ℤ) ∧
        meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 2 (-1) z 2) 0 = (0 : ℤ)) ∧
      (meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 2 (-1) w⁻¹ 0 / w ^ 2) 0 = (-4 : ℤ) ∧
        meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 2 (-1) w⁻¹ 1 / w ^ 2) 0 = (-4 : ℤ) ∧
        meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 2 (-1) w⁻¹ 2 / w ^ 2) 0 = (-2 : ℤ)) ∧
      (∀ {r : ℝ}, 0 < r → ∃ z₁ ∈ Metric.ball (0 : ℂ) r \ {0},
        ∃ z₂ ∈ Metric.ball (0 : ℂ) r \ {0}, z₁ ≠ z₂ ∧ z₁ ^ (2 : ℤ) = z₂ ^ (2 : ℤ)) := by
  have hm := meromorphicOrderAt_es_ends (n := 2) (m := -1) (by omega)
  refine ⟨by norm_num, fun k ↦ ?_, ?_, by simpa using hm.1, by simpa using hm.2, ?_⟩
  · obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_realPeriod 2 (-1); fin_cases k <;> simp [h0, h1, h2]
  · intro z hz k
    have hz1 : HasDerivAt (fun w : ℂ ↦ w ^ (-1 : ℤ)) ((-1 : ℤ) * z ^ (-2 : ℤ)) z := by
      simpa using hasDerivAt_zpow (-1 : ℤ) z (Or.inl hz)
    have hz3 : HasDerivAt (fun w : ℂ ↦ w ^ (3 : ℤ)) ((3 : ℤ) * z ^ (2 : ℤ)) z := by
      simpa using hasDerivAt_zpow (3 : ℤ) z (Or.inl hz)
    obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_laurent 2 (-1) hz
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · refine (((hz1.neg).add (hz3.div_const 3)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
      rw [h0]; norm_num
    · refine (((hz1.neg).sub (hz3.div_const 3)).const_mul (I / 2)).congr_deriv ?_
      rw [h1]; norm_num
    · refine (hasDerivAt_id z).congr_deriv ?_; rw [h2]; simp
  · intro r hr
    refine ⟨((r / 2 : ℝ) : ℂ), ?_, -((r / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos hr, Nat.abs_ofNat]; linarith
      · simp [hr.ne']
    · refine ⟨?_, ?_⟩
      · simp only [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos hr, Nat.abs_ofNat]; linarith
      · simp [hr.ne']
    · intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    · simp

/-- Exact real period vector `![0, π, 0]` (along the `x₂`-axis) and `g(2) = 2² ≠ 2` for
`ℰ_s(2, 2)`. -/
theorem example_Es_two_two :
    (2 : ℂ) ^ (2 : ℤ) ≠ 2 ∧
      (fun k ↦ (∮ z in C(0, 1), enneperSpacelikePhi 2 2 z k).re) = ![0, Real.pi, 0] ∧
      (∮ z in C(0, 1), enneperSpacelikePhi 2 2 z 0).re = 0 ∧
      (∮ z in C(0, 1), enneperSpacelikePhi 2 2 z 1).re ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_realPeriod 2 2
  have hp1 : (∮ z in C(0, 1), enneperSpacelikePhi 2 2 z 1).re = Real.pi := by rw [h1]; norm_num
  refine ⟨by norm_num, ?_, h0, by rw [hp1]; exact Real.pi_ne_zero⟩
  ext k; fin_cases k <;> simp [h0, hp1, h2]

/-- End orders `(-1, -1, 0)` at `0` and `(-3, -3, -2)` at `∞`, together with exact real period
vector `![0, -π, 0]` (nonzero in `φ₂`, zero in `φ₁`), for `ℰ_s(1, -1)`. -/
theorem example_Es_one_neg_one :
    (meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 1 (-1) z 0) 0 = (-1 : ℤ) ∧
      meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 1 (-1) z 1) 0 = (-1 : ℤ) ∧
      meromorphicOrderAt (fun z ↦ enneperSpacelikePhi 1 (-1) z 2) 0 = (0 : ℤ)) ∧
      (meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 1 (-1) w⁻¹ 0 / w ^ 2) 0 = (-3 : ℤ) ∧
        meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 1 (-1) w⁻¹ 1 / w ^ 2) 0 = (-3 : ℤ) ∧
        meromorphicOrderAt (fun w ↦ -enneperSpacelikePhi 1 (-1) w⁻¹ 2 / w ^ 2) 0 = (-2 : ℤ)) ∧
      (fun k ↦ (∮ z in C(0, 1), enneperSpacelikePhi 1 (-1) z k).re) = ![0, -Real.pi, 0] ∧
      (∮ z in C(0, 1), enneperSpacelikePhi 1 (-1) z 0).re = 0 ∧
      (∮ z in C(0, 1), enneperSpacelikePhi 1 (-1) z 1).re ≠ 0 := by
  obtain ⟨h0, h1, h2⟩ := enneperSpacelikePhi_realPeriod 1 (-1)
  have hp1 : (∮ z in C(0, 1), enneperSpacelikePhi 1 (-1) z 1).re = -Real.pi := by rw [h1]; norm_num
  have hm := meromorphicOrderAt_es_ends (n := 1) (m := -1) (by omega)
  refine ⟨by simpa using hm.1, by simpa using hm.2, ?_, h0, by rw [hp1]; simp [Real.pi_ne_zero]⟩
  ext k; fin_cases k <;> simp [h0, hp1, h2]

end SpacelikeEnneperFamily

end Papers.arxiv_2411_19499
