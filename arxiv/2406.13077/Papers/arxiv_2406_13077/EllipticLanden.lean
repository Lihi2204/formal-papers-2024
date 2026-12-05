module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "An extension of Gauss's
   arithmetic-geometric mean (AGM) to three variables iteration scheme", arXiv:2406.13077,
   https://arxiv.org/abs/2406.13077v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2406_13077.Defs
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

/-!
# Elliptic Integral Reduction, Angle Parametrization, and Landen Invariance

This module formalizes the trigonometric integral representations, complete elliptic integral
reduction, Landen transformation identities, angular `(α, ε)` parametrization, and iteration
invariance of the extended Gauss integral in Sogo's three-variable AGM scheme under standard Lean
axioms.

## Main definitions and results

* `sogo_trig_quadratic_eq`, `sogoTrigIntegral`, `sogoTrigIntegral_eq_extendedGaussIntegral`,
  `gauss_trig_integral_eq_gaussHypergeomIntegral`: the trigonometric substitution `u = sin θ ^ 2`
  linking Sogo's three-parameter trigonometric integral to `extendedGaussIntegral` and recovering
  Gauss's trigonometric integral at `c₀ = 0`.
* `legendreK_trig_and_algebraic`, `sogoEllipticModulus`, `extendedGaussIntegral_eq_legendreK`:
  trigonometric and algebraic integral representations of `TauCeti.Real.legendreK` and reduction
  of `extendedGaussIntegral κ lam` to `TauCeti.Real.legendreK (sogoEllipticModulus κ lam)`.
* `landenModulus`, `one_add_landenModulus`, `legendreK_eq_one_add_landenModulus_mul`,
  `legendreK_landenModulus`: Landen's descending modulus transformation for `legendreK`.
* `sogoAlpha`, `sogoEps`: angular parametrization `κ = sin α ^ 2`, `λ = sin ε ^ 2`, half-angle
  tangent identities, next-step `(α₁, ε₁)` trigonometric recurrence formulas, Landen modulus
  matching `sogoEllipticModulus_sogoNext_eq_landenModulus`, and invariance theorems
  `extendedGaussIntegral_sogoStep_invariant`, `extendedGaussIntegral_sogoIter_invariant`, and
  `legendreK_sogoIter_invariant`.

## Source correspondence

* Trigonometric integral and quadratic factorization: `sogo_trig_quadratic_eq`,
  `sogoTrigIntegral`, `sogoTrigIntegral_eq_extendedGaussIntegral`,
  `gauss_trig_integral_eq_gaussHypergeomIntegral`.
* `\label{GaussAppell}`: `sogoEllipticModulus`, `legendreK_trig_and_algebraic`,
  `extendedGaussIntegral_eq_legendreK`.
* `\label{k0k1}` and Landen transformation: `landenModulus`, `one_add_landenModulus`,
  `legendreK_eq_one_add_landenModulus_mul`, `legendreK_landenModulus`,
  `sogoEllipticModulus_sogoNext_eq_landenModulus`,
  `extendedGaussIntegral_sogoStep_invariant`, `extendedGaussIntegral_sogoIter_invariant`,
  `legendreK_sogoIter_invariant`.
* Angular `(α, ε)` derivation of the next-step moduli: `sogoAlpha`, `sogoEps`,
  `cos_sogoAlpha_mul_cos_sogoEps`, `sin_sogoAlpha_mul_sin_sogoEps`,
  `cos_sogoAlpha_sub_sogoEps`, `cos_sogoAlpha_add_sogoEps`,
  `tan_half_sogoAlpha_sub_sogoEps_sq`, `tan_half_sogoAlpha_add_sogoEps_sq`,
  `sin_sogoAlpha_sogoStep_eq_half_tan_sq`, `sin_sogoAlpha_sogoStep_eq_xi_eta`,
  `tan_sogoEps_sogoStep_sq_eq_tan_sogoAlpha`, `tan_sogoEps_sogoStep_sq_eq_xi_eta`,
  `tan_half_sogoAlpha_add_sogoEps_sq_eq_sogoStep`,
  `tan_half_sogoAlpha_sub_sogoEps_sq_eq_sogoStep`.
-/

public section

namespace Papers.arxiv_2406_13077

open MeasureTheory Real Set

private lemma intervalIntegral_substitution_of_deriv_nonneg {a b : ℝ} (hab : a ≤ b)
    {f f' g h : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x)
    (hfa_le : f a ≤ f b)
    (heq : ∀ x ∈ Ioo a b, f' x * g (f x) = h x) :
    ∫ u in (f a)..(f b), g u = ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_of_le hfa_le, integral_Ioc_eq_integral_Ioo,
    ← integral_Icc_eq_integral_Ioo,
    ← integral_Icc_deriv_smul_of_deriv_nonneg hf hff' hf' hab,
    integral_Icc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
    simpa only [smul_eq_mul] using heq x hx

/-! ### Trigonometric substitution `u = sin θ ^ 2` -/

/-- Quadratic identity factoring `a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 *
sin θ ^ 2` into `a₀ ^ 2 * (1 - κ * sin θ ^ 2) * (1 - λ * sin θ ^ 2)`. -/
theorem sogo_trig_quadratic_eq {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hb : 0 < b₀) (hsum : b₀ + c₀ ≤ a₀) (θ : ℝ) :
    a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2 =
        a₀ ^ 2 - (a₀ ^ 2 - b₀ ^ 2 + c₀ ^ 2) * sin θ ^ 2 + c₀ ^ 2 * (sin θ ^ 2) ^ 2 ∧
      a₀ ^ 2 - (a₀ ^ 2 - b₀ ^ 2 + c₀ ^ 2) * sin θ ^ 2 + c₀ ^ 2 * (sin θ ^ 2) ^ 2 =
        a₀ ^ 2 * (1 - sogoKappa a₀ b₀ c₀ * sin θ ^ 2) *
          (1 - sogoLambda a₀ b₀ c₀ * sin θ ^ 2) := by
  refine ⟨by rw [Real.cos_sq' θ]; ring, ?_⟩
  have ha : 0 < a₀ := by linarith
  have hadd : a₀ ^ 2 * (sogoKappa a₀ b₀ c₀ + sogoLambda a₀ b₀ c₀) = a₀ ^ 2 - b₀ ^ 2 + c₀ ^ 2 := by
    rw [sogoKappa_add_sogoLambda, sogoXi_apply, sogoEta_apply]
    field_simp [ha.ne']
    ring
  have hmul : a₀ ^ 2 * (sogoKappa a₀ b₀ c₀ * sogoLambda a₀ b₀ c₀) = c₀ ^ 2 := by
    rw [sogoKappa_mul_sogoLambda hc hb hsum]
    field_simp [ha.ne']
  calc
    a₀ ^ 2 - (a₀ ^ 2 - b₀ ^ 2 + c₀ ^ 2) * sin θ ^ 2 + c₀ ^ 2 * (sin θ ^ 2) ^ 2
        = a₀ ^ 2 - a₀ ^ 2 * (sogoKappa a₀ b₀ c₀ + sogoLambda a₀ b₀ c₀) * sin θ ^ 2 +
            a₀ ^ 2 * (sogoKappa a₀ b₀ c₀ * sogoLambda a₀ b₀ c₀) * (sin θ ^ 2) ^ 2 := by
          rw [hadd, hmul]
    _ = a₀ ^ 2 * (1 - sogoKappa a₀ b₀ c₀ * sin θ ^ 2) *
          (1 - sogoLambda a₀ b₀ c₀ * sin θ ^ 2) := by ring

/-- Sogo's three-parameter trigonometric integral on `[0, π / 2]`. -/
noncomputable def sogoTrigIntegral (a₀ b₀ c₀ : ℝ) : ℝ :=
  (2 * a₀ / π) *
    ∫ θ in (0 : ℝ)..(π / 2),
      (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2))⁻¹

/-- Unapplied function equation for `sogoTrigIntegral`. -/
theorem sogoTrigIntegral_def :
    sogoTrigIntegral = fun a₀ b₀ c₀ ↦
      (2 * a₀ / π) *
        ∫ θ in (0 : ℝ)..(π / 2),
          (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2))⁻¹ := by
  rfl

/-- Applied evaluation formula for `sogoTrigIntegral`. -/
@[simp] theorem sogoTrigIntegral_apply (a₀ b₀ c₀ : ℝ) :
    sogoTrigIntegral a₀ b₀ c₀ =
      (2 * a₀ / π) *
        ∫ θ in (0 : ℝ)..(π / 2),
          (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2))⁻¹ := by
  rfl

private lemma sogoLambda_nonneg_and_sogoKappa_lt_one {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hb : 0 < b₀) (hsum : b₀ + c₀ < a₀) :
    0 ≤ sogoLambda a₀ b₀ c₀ ∧
      sogoLambda a₀ b₀ c₀ < sogoKappa a₀ b₀ c₀ ∧
      sogoKappa a₀ b₀ c₀ < 1 := by
  have ha : 0 < a₀ := by linarith
  have hxi0 : 0 < sogoXi a₀ b₀ c₀ := by
    rw [sogoXi_apply]
    exact div_pos (by linarith) ha
  have hxi1 : sogoXi a₀ b₀ c₀ < 1 := by
    rw [sogoXi_apply]
    exact (div_lt_one ha).mpr hsum
  have heta_lo : -1 < sogoEta a₀ b₀ c₀ := by
    rw [sogoEta_apply, lt_div_iff₀ ha]
    linarith
  have heta_hi : sogoEta a₀ b₀ c₀ < 1 := by
    rw [sogoEta_apply, div_lt_one ha]
    linarith
  have h1xi2 : 0 < 1 - sogoXi a₀ b₀ c₀ ^ 2 := by
    have hp : 0 < (1 - sogoXi a₀ b₀ c₀) * (1 + sogoXi a₀ b₀ c₀) :=
      mul_pos (by linarith) (by linarith)
    linarith [show 1 - sogoXi a₀ b₀ c₀ ^ 2 =
      (1 - sogoXi a₀ b₀ c₀) * (1 + sogoXi a₀ b₀ c₀) by ring]
  have h1eta2 : 0 < 1 - sogoEta a₀ b₀ c₀ ^ 2 := by
    have hp : 0 < (1 - sogoEta a₀ b₀ c₀) * (1 + sogoEta a₀ b₀ c₀) :=
      mul_pos (by linarith) (by linarith)
    linarith [show 1 - sogoEta a₀ b₀ c₀ ^ 2 =
      (1 - sogoEta a₀ b₀ c₀) * (1 + sogoEta a₀ b₀ c₀) by ring]
  have hlt : sogoLambda a₀ b₀ c₀ < sogoKappa a₀ b₀ c₀ := by
    have hpos : 0 < √((1 - sogoXi a₀ b₀ c₀ ^ 2) * (1 - sogoEta a₀ b₀ c₀ ^ 2)) :=
      Real.sqrt_pos_of_pos (mul_pos h1xi2 h1eta2)
    linarith [sogoKappa_sub_sogoLambda a₀ b₀ c₀]
  have h1p : 0 < (1 - sogoKappa a₀ b₀ c₀) + (1 - sogoLambda a₀ b₀ c₀) := by
    have hsos :
        2 * (1 + sogoXi a₀ b₀ c₀ * sogoEta a₀ b₀ c₀) =
          (1 - sogoXi a₀ b₀ c₀ ^ 2) + (1 - sogoEta a₀ b₀ c₀ ^ 2) +
            (sogoXi a₀ b₀ c₀ + sogoEta a₀ b₀ c₀) ^ 2 := by ring
    linarith [sogoKappa_add_sogoLambda a₀ b₀ c₀,
      sq_nonneg (sogoXi a₀ b₀ c₀ + sogoEta a₀ b₀ c₀)]
  have h1prod : 0 < (1 - sogoKappa a₀ b₀ c₀) * (1 - sogoLambda a₀ b₀ c₀) := by
    rw [one_sub_sogoKappa_mul_one_sub_sogoLambda hc hb hsum.le]
    exact sq_pos_of_pos (div_pos hb ha)
  have hκ1 : sogoKappa a₀ b₀ c₀ < 1 := by
    by_contra hge
    push Not at hge
    have h1κ_le : 1 - sogoKappa a₀ b₀ c₀ ≤ 0 := by linarith
    have h1l_pos : 0 < 1 - sogoLambda a₀ b₀ c₀ := by linarith
    have hle : (1 - sogoKappa a₀ b₀ c₀) * (1 - sogoLambda a₀ b₀ c₀) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1κ_le h1l_pos.le
    linarith
  have hsum_pos : 0 < sogoKappa a₀ b₀ c₀ + sogoLambda a₀ b₀ c₀ := by
    have hsos :
        2 * (1 - sogoXi a₀ b₀ c₀ * sogoEta a₀ b₀ c₀) =
          (1 - sogoXi a₀ b₀ c₀ ^ 2) + (1 - sogoEta a₀ b₀ c₀ ^ 2) +
            (sogoXi a₀ b₀ c₀ - sogoEta a₀ b₀ c₀) ^ 2 := by ring
    linarith [sogoKappa_add_sogoLambda a₀ b₀ c₀,
      sq_nonneg (sogoXi a₀ b₀ c₀ - sogoEta a₀ b₀ c₀)]
  have hprod_nonneg : 0 ≤ sogoKappa a₀ b₀ c₀ * sogoLambda a₀ b₀ c₀ := by
    rw [sogoKappa_mul_sogoLambda hc hb hsum.le]
    exact sq_nonneg _
  have hlam0 : 0 ≤ sogoLambda a₀ b₀ c₀ := by
    by_contra hneg
    push Not at hneg
    have hκ_pos : 0 < sogoKappa a₀ b₀ c₀ := by linarith
    have hmul_neg : sogoKappa a₀ b₀ c₀ * sogoLambda a₀ b₀ c₀ < 0 :=
      mul_neg_of_pos_of_neg hκ_pos hneg
    linarith
  exact ⟨hlam0, hlt, hκ1⟩

/-- Trigonometric-to-algebraic integral identity equating `sogoTrigIntegral a₀ b₀ c₀` to
`extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀)` via `u = sin θ ^ 2`. -/
theorem sogoTrigIntegral_eq_extendedGaussIntegral {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hb : 0 < b₀) (hsum : b₀ + c₀ < a₀) :
    sogoTrigIntegral a₀ b₀ c₀ =
      extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  have ha : 0 < a₀ := by linarith
  obtain ⟨hlam0, hlamκ, hκ1⟩ := sogoLambda_nonneg_and_sogoKappa_lt_one hc hb hsum
  let κ := sogoKappa a₀ b₀ c₀
  let lam := sogoLambda a₀ b₀ c₀
  have hpi2_nonneg : (0 : ℝ) ≤ π / 2 := div_nonneg Real.pi_nonneg zero_le_two
  let φ : ℝ → ℝ := fun θ ↦ sin θ ^ 2
  let φ' : ℝ → ℝ := fun θ ↦ 2 * sin θ * cos θ
  have hφ_cont : ContinuousOn φ (Icc 0 (π / 2)) :=
    (Real.continuous_sin.pow 2).continuousOn
  have hφ_deriv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), HasDerivAt φ (φ' θ) θ := fun θ _ ↦ by
    dsimp only [φ, φ']
    exact ((Real.hasDerivAt_sin θ).pow 2).congr_deriv (by ring)
  have hφ'_nonneg : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 ≤ φ' θ := fun θ hθ ↦ by
    obtain ⟨hθ0, hθpi⟩ := hθ
    have hs : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hcos : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    dsimp only [φ']
    positivity
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ (π / 2) = 1 := by simp [φ]
  have hsub := intervalIntegral_substitution_of_deriv_nonneg hpi2_nonneg hφ_cont hφ_deriv
    hφ'_nonneg (by rw [hφ0, hφ1]; exact zero_le_one)
    (g := fun u ↦ (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹)
    (h := fun θ ↦ 2 * a₀ *
      (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2))⁻¹)
    fun θ hθ ↦ by
      obtain ⟨hθ0, hθpi⟩ := hθ
      have hs : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
      have hcos : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
      have hu_lt : sin θ ^ 2 < 1 := by
        have hlt1 : sin θ < 1 := by
          rw [← Real.sin_pi_div_two]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith [Real.pi_pos]) le_rfl hθpi
        exact (sq_lt_one_iff₀ hs.le).mpr hlt1
      have h1κu : 0 < 1 - κ * sin θ ^ 2 := by
        have hle : κ * sin θ ^ 2 ≤ κ := mul_le_of_le_one_right (hlam0.trans hlamκ.le) hu_lt.le
        linarith
      have h1lu : 0 < 1 - lam * sin θ ^ 2 := by
        have hle : lam * sin θ ^ 2 ≤ lam := mul_le_of_le_one_right hlam0 hu_lt.le
        linarith [hlamκ.trans hκ1]
      have hquad :=
        (sogo_trig_quadratic_eq hc hb hsum.le θ).1.trans
          (sogo_trig_quadratic_eq hc hb hsum.le θ).2
      have h1u : 1 - sin θ ^ 2 = cos θ ^ 2 := (Real.cos_sq' θ).symm
      have hsqrt_u : √(sin θ ^ 2 * (1 - sin θ ^ 2)) = sin θ * cos θ := by
        rw [h1u, ← mul_pow, Real.sqrt_sq (mul_nonneg hs.le hcos.le)]
      have hsqrt_q :
          √(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2) =
            a₀ * √((1 - κ * sin θ ^ 2) * (1 - lam * sin θ ^ 2)) := by
        rw [hquad, mul_assoc, Real.sqrt_mul (sq_nonneg a₀), Real.sqrt_sq ha.le]
      dsimp only [φ, φ']
      have hprod :
          sin θ ^ 2 * (1 - sin θ ^ 2) * (1 - κ * sin θ ^ 2) * (1 - lam * sin θ ^ 2) =
            (sin θ ^ 2 * (1 - sin θ ^ 2)) *
              ((1 - κ * sin θ ^ 2) * (1 - lam * sin θ ^ 2)) := by ring
      rw [hprod, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by rw [h1u]; exact sq_nonneg _)),
        hsqrt_u, hsqrt_q]
      have hsc_ne : sin θ * cos θ ≠ 0 := mul_ne_zero hs.ne' hcos.ne'
      have hrad_ne : √((1 - κ * sin θ ^ 2) * (1 - lam * sin θ ^ 2)) ≠ 0 :=
        (Real.sqrt_pos_of_pos (mul_pos h1κu h1lu)).ne'
      field_simp [hsc_ne, hrad_ne, ha.ne']
  rw [hφ0, hφ1, intervalIntegral.integral_const_mul] at hsub
  rw [extendedGaussIntegral_apply, sogoTrigIntegral_apply, hsub]
  ring

/-- Two-variable Gauss trigonometric integral identity for `0 < b₀ < a₀`. -/
theorem gauss_trig_integral_eq_gaussHypergeomIntegral {a₀ b₀ : ℝ}
    (hb : 0 < b₀) (hba : b₀ < a₀) :
    (2 * a₀ / π) * ∫ θ in (0 : ℝ)..(π / 2), (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2))⁻¹ =
      gaussHypergeomIntegral (1 - (b₀ / a₀) ^ 2) := by
  have ha : 0 < a₀ := hb.trans hba
  have hx_pos : 0 < b₀ / a₀ := div_pos hb ha
  have hx_lt : b₀ / a₀ < 1 := (div_lt_one ha).mpr hba
  have h1x2 : 0 ≤ 1 - (b₀ / a₀) ^ 2 :=
    sub_nonneg.mpr ((sq_le_one_iff₀ hx_pos.le).mpr hx_lt.le)
  have hκ0 : sogoKappa a₀ b₀ 0 = 1 - (b₀ / a₀) ^ 2 := by
    rw [sogoKappa_eq_xi_eta]
    simp only [sogoXi_apply, sogoEta_apply, add_zero, sub_zero, Real.sqrt_mul_self h1x2]
    ring
  have hlam0 : sogoLambda a₀ b₀ 0 = 0 := by
    rw [sogoLambda_eq_xi_eta]
    simp only [sogoXi_apply, sogoEta_apply, add_zero, sub_zero, Real.sqrt_mul_self h1x2]
    ring
  have htrig :=
    sogoTrigIntegral_eq_extendedGaussIntegral (a₀ := a₀) (b₀ := b₀) (c₀ := 0) le_rfl hb
      (by linarith)
  rw [hκ0, hlam0, extendedGaussIntegral_zero_right] at htrig
  rw [← htrig, sogoTrigIntegral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp

/-! ### Complete elliptic integral `legendreK` and Landen transformation -/

/-- Trigonometric and algebraic integral representations of `TauCeti.Real.legendreK` for
`k ^ 2 < 1`. -/
theorem legendreK_trig_and_algebraic {k : ℝ} (hk : k ^ 2 < 1) :
    TauCeti.Real.legendreK k = ∫ φ in (0 : ℝ)..(π / 2), (√(1 - k ^ 2 * sin φ ^ 2))⁻¹ ∧
      TauCeti.Real.legendreK k =
        2⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - k ^ 2 * u)))⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
    exact intervalIntegral.integral_congr fun φ _ ↦
      TauCeti.Real.legendreF_integrand_eq_inv_sqrt k φ
  · have habs : |k ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg k)]
      exact hk
    rw [TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk,
      ← gaussHypergeomIntegral_eq_ordinaryHypergeometric habs, gaussHypergeomIntegral_apply,
      ← mul_assoc]
    congr 1
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]

/-- Elliptic modulus `k₀ = √(1 - (1 - κ) / (1 - lam))` reducing Sogo's two-parameter integral to
`TauCeti.Real.legendreK`. -/
noncomputable def sogoEllipticModulus (κ lam : ℝ) : ℝ :=
  √(1 - (1 - κ) / (1 - lam))

/-- Unapplied function equation for `sogoEllipticModulus`. -/
theorem sogoEllipticModulus_def :
    sogoEllipticModulus = fun κ lam ↦ √(1 - (1 - κ) / (1 - lam)) := by
  rfl

/-- Applied evaluation formula for `sogoEllipticModulus`. -/
@[simp] theorem sogoEllipticModulus_apply (κ lam : ℝ) :
    sogoEllipticModulus κ lam = √(1 - (1 - κ) / (1 - lam)) := by
  rfl

/-- Nonnegativity of `sogoEllipticModulus`. -/
theorem sogoEllipticModulus_nonneg (κ lam : ℝ) : 0 ≤ sogoEllipticModulus κ lam := by
  rw [sogoEllipticModulus_apply]
  exact Real.sqrt_nonneg _

/-- Square of `sogoEllipticModulus` when `lam ≤ κ < 1`. -/
theorem sogoEllipticModulus_sq {κ lam : ℝ} (hlamκ : lam ≤ κ) (hκ1 : κ < 1) :
    sogoEllipticModulus κ lam ^ 2 = 1 - (1 - κ) / (1 - lam) := by
  rw [sogoEllipticModulus_apply]
  have h1lam : 0 < 1 - lam := by linarith
  have hdiv : (1 - κ) / (1 - lam) ≤ 1 := (div_le_one h1lam).mpr (by linarith)
  exact Real.sq_sqrt (sub_nonneg.mpr hdiv)

/-- Strict bound `sogoEllipticModulus κ lam ^ 2 < 1` when `lam ≤ κ < 1`. -/
theorem sogoEllipticModulus_sq_lt_one {κ lam : ℝ} (hlamκ : lam ≤ κ) (hκ1 : κ < 1) :
    sogoEllipticModulus κ lam ^ 2 < 1 := by
  rw [sogoEllipticModulus_sq hlamκ hκ1]
  have hpos : 0 < (1 - κ) / (1 - lam) := div_pos (by linarith) (by linarith)
  linarith

/-- Reduction of `extendedGaussIntegral κ lam` to `TauCeti.Real.legendreK` evaluated at
`sogoEllipticModulus κ lam` for `0 ≤ lam ≤ κ < 1`. -/
theorem extendedGaussIntegral_eq_legendreK {κ lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamκ : lam ≤ κ) (hκ1 : κ < 1) :
    extendedGaussIntegral κ lam =
      2 / (π * √(1 - lam)) * TauCeti.Real.legendreK (sogoEllipticModulus κ lam) := by
  have h1lam : 0 < 1 - lam := by linarith
  have hk0_lt : sogoEllipticModulus κ lam ^ 2 < 1 := sogoEllipticModulus_sq_lt_one hlamκ hκ1
  have hk0_sq : sogoEllipticModulus κ lam ^ 2 = (κ - lam) / (1 - lam) := by
    rw [sogoEllipticModulus_sq hlamκ hκ1]
    field_simp [h1lam.ne']
    ring
  let k₀ := sogoEllipticModulus κ lam
  let ψ : ℝ → ℝ := fun u ↦ (1 - lam) * u / (1 - lam * u)
  let ψ' : ℝ → ℝ := fun u ↦ (1 - lam) / (1 - lam * u) ^ 2
  have hden_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - lam * u := fun u hu ↦ by
    have hle : lam * u ≤ lam := mul_le_of_le_one_right hlam0 hu.2
    linarith
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    refine ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    exact fun u hu ↦ (hden_pos u hu).ne'
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u := fun u hu ↦ by
    have hden_ne : 1 - lam * u ≠ 0 := (hden_pos u ⟨hu.1.le, hu.2.le⟩).ne'
    have hnum : HasDerivAt (fun x ↦ (1 - lam) * x) (1 - lam) u :=
      ((hasDerivAt_id' u).const_mul (1 - lam)).congr_deriv (mul_one _)
    have hden : HasDerivAt (fun x ↦ 1 - lam * x) (-lam) u :=
      (((hasDerivAt_id' u).const_mul lam).const_sub 1).congr_deriv (by ring)
    refine (hnum.div hden hden_ne).congr_deriv ?_
    dsimp only [ψ']
    congr 1
    ring
  have hψ'_nonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ ψ' u := fun u hu ↦ by
    have hpos : 0 < 1 - lam * u := hden_pos u ⟨hu.1.le, hu.2.le⟩
    dsimp only [ψ']
    positivity
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 1 := by
    dsimp only [ψ]
    rw [mul_one, mul_one, div_self h1lam.ne']
  have hsub := intervalIntegral_substitution_of_deriv_nonneg zero_le_one hψ_cont hψ_deriv
    hψ'_nonneg (by rw [hψ0, hψ1]; exact zero_le_one)
    (g := fun v ↦ (√(v * (1 - v) * (1 - k₀ ^ 2 * v)))⁻¹)
    (h := fun u ↦ √(1 - lam) * (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹)
    fun u hu ↦ by
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have h1lu : 0 < 1 - lam * u := hden_pos u ⟨hu.1.le, hu.2.le⟩
      have h1κu : 0 < 1 - κ * u := by
        by_cases hκ0 : 0 ≤ κ
        · have hle : κ * u ≤ κ := mul_le_of_le_one_right hκ0 hu.2.le
          linarith
        · push Not at hκ0
          have hneg : κ * u < 0 := mul_neg_of_neg_of_pos hκ0 hu0
          linarith
      have hrad_factor :
          ψ u * (1 - ψ u) * (1 - k₀ ^ 2 * ψ u) =
            (√(1 - lam) / (1 - lam * u) ^ 2) ^ 2 *
              (u * (1 - u) * (1 - κ * u) * (1 - lam * u)) := by
        dsimp only [ψ, k₀]
        rw [hk0_sq, div_pow, Real.sq_sqrt h1lam.le]
        field_simp [h1lam.ne', h1lu.ne']
        ring
      have hfac_pos : 0 < √(1 - lam) / (1 - lam * u) ^ 2 := by positivity
      have hu_prod_pos : 0 < u * (1 - u) * (1 - κ * u) * (1 - lam * u) := by positivity
      rw [hrad_factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_pos.le]
      dsimp only [ψ']
      have hs1_ne : √(1 - lam) ≠ 0 := (Real.sqrt_pos_of_pos h1lam).ne'
      have hs2_ne : √(u * (1 - u) * (1 - κ * u) * (1 - lam * u)) ≠ 0 :=
        (Real.sqrt_pos_of_pos hu_prod_pos).ne'
      field_simp [hs1_ne, hs2_ne, h1lu.ne']
      rw [Real.sq_sqrt h1lam.le]
  rw [hψ0, hψ1, intervalIntegral.integral_const_mul] at hsub
  rw [(legendreK_trig_and_algebraic hk0_lt).2, extendedGaussIntegral_apply]
  dsimp only [k₀] at hsub
  rw [hsub]
  let I := ∫ x in (0 : ℝ)..1, (√(x * (1 - x) * (1 - κ * x) * (1 - lam * x)))⁻¹
  change π⁻¹ * I = 2 / (π * √(1 - lam)) * (2⁻¹ * (√(1 - lam) * I))
  have hs1_ne : √(1 - lam) ≠ 0 := (Real.sqrt_pos_of_pos h1lam).ne'
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hs1_ne, hpi_ne]

/-- Descending Landen modulus `k₁ = (1 - √(1 - k₀ ^ 2)) / (1 + √(1 - k₀ ^ 2))`. -/
noncomputable def landenModulus (k₀ : ℝ) : ℝ :=
  (1 - √(1 - k₀ ^ 2)) / (1 + √(1 - k₀ ^ 2))

/-- Unapplied function equation for `landenModulus`. -/
theorem landenModulus_def :
    landenModulus = fun k₀ ↦ (1 - √(1 - k₀ ^ 2)) / (1 + √(1 - k₀ ^ 2)) := by
  rfl

/-- Applied evaluation formula for `landenModulus`. -/
@[simp] theorem landenModulus_apply (k₀ : ℝ) :
    landenModulus k₀ = (1 - √(1 - k₀ ^ 2)) / (1 + √(1 - k₀ ^ 2)) := by
  rfl

/-- Rational identity `1 + landenModulus k₀ = 2 / (1 + √(1 - k₀ ^ 2))`. -/
theorem one_add_landenModulus (k₀ : ℝ) :
    1 + landenModulus k₀ = 2 / (1 + √(1 - k₀ ^ 2)) := by
  rw [landenModulus_apply]
  have hpos : 0 < 1 + √(1 - k₀ ^ 2) := by linarith [Real.sqrt_nonneg (1 - k₀ ^ 2)]
  field_simp [hpos.ne']
  ring

/-- Landen transformation `K(k₀) = (1 + k₁) * K(k₁)` for `k₀ ^ 2 < 1`. -/
theorem legendreK_eq_one_add_landenModulus_mul {k₀ : ℝ} (hk₀ : k₀ ^ 2 < 1) :
    TauCeti.Real.legendreK k₀ =
      (1 + landenModulus k₀) * TauCeti.Real.legendreK (landenModulus k₀) := by
  rw [landenModulus_apply]
  exact TauCeti.Real.legendreK_eq_one_add_mul_legendreK hk₀

/-- Inverted Landen transformation `K(k₁) = (1 + √(1 - k₀ ^ 2)) / 2 * K(k₀)` for `k₀ ^ 2 < 1`. -/
theorem legendreK_landenModulus {k₀ : ℝ} (hk₀ : k₀ ^ 2 < 1) :
    TauCeti.Real.legendreK (landenModulus k₀) =
      (1 + √(1 - k₀ ^ 2)) / 2 * TauCeti.Real.legendreK k₀ := by
  have h := legendreK_eq_one_add_landenModulus_mul hk₀
  rw [one_add_landenModulus] at h
  have hpos : 0 < 1 + √(1 - k₀ ^ 2) := by linarith [Real.sqrt_nonneg (1 - k₀ ^ 2)]
  rw [h]
  field_simp [hpos.ne']

/-! ### Angle parametrization `(α, ε)`, Landen modulus step, and integral invariance -/

/-- Larger angle parameter `α = arcsin √κ`. -/
noncomputable def sogoAlpha (a b c : ℝ) : ℝ :=
  arcsin √(sogoKappa a b c)

/-- Unapplied function equation for `sogoAlpha`. -/
theorem sogoAlpha_def : sogoAlpha = fun a b c ↦ arcsin √(sogoKappa a b c) := by
  rfl

/-- Applied evaluation formula for `sogoAlpha`. -/
@[simp] theorem sogoAlpha_apply (a b c : ℝ) : sogoAlpha a b c = arcsin √(sogoKappa a b c) := by
  rfl

/-- Smaller angle parameter `ε = arcsin √λ`. -/
noncomputable def sogoEps (a b c : ℝ) : ℝ :=
  arcsin √(sogoLambda a b c)

/-- Unapplied function equation for `sogoEps`. -/
theorem sogoEps_def : sogoEps = fun a b c ↦ arcsin √(sogoLambda a b c) := by
  rfl

/-- Applied evaluation formula for `sogoEps`. -/
@[simp] theorem sogoEps_apply (a b c : ℝ) : sogoEps a b c = arcsin √(sogoLambda a b c) := by
  rfl

/-- Strict positivity `0 < sogoEps a b c` on `0 < c < b` and `b + c < a`. -/
theorem sogoEps_pos {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < sogoEps a b c := by
  rw [sogoEps_apply, ← Real.arcsin_zero]
  have hlam0 : 0 < sogoLambda a b c := sogoLambda_pos hc hcb hsum
  have hlam1 : sogoLambda a b c < 1 :=
    (sogoLambda_lt_sogoKappa hc hcb hsum).trans (sogoKappa_lt_one hc hcb hsum)
  have hle1 : √(sogoLambda a b c) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlam1.le
  exact Real.arcsin_lt_arcsin (by norm_num) (Real.sqrt_pos_of_pos hlam0) hle1

/-- Strict ordering `sogoEps a b c < sogoAlpha a b c` on `0 < c < b` and `b + c < a`. -/
theorem sogoEps_lt_sogoAlpha {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoEps a b c < sogoAlpha a b c := by
  rw [sogoEps_apply, sogoAlpha_apply]
  have hlam0 : 0 < sogoLambda a b c := sogoLambda_pos hc hcb hsum
  have hlt : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  refine Real.arcsin_lt_arcsin ?_ (Real.sqrt_lt_sqrt hlam0.le hlt) ?_
  · linarith [Real.sqrt_nonneg (sogoLambda a b c)]
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ1.le

/-- Strict upper bound `sogoAlpha a b c < π / 2` on `0 < c < b` and `b + c < a`. -/
theorem sogoAlpha_lt_pi_div_two {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoAlpha a b c < π / 2 := by
  rw [sogoAlpha_apply, ← Real.arcsin_one]
  have hκ0 : 0 < sogoKappa a b c :=
    (sogoLambda_pos hc hcb hsum).trans (sogoLambda_lt_sogoKappa hc hcb hsum)
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlt1 : √(sogoKappa a b c) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hκ0.le hκ1
  exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (sogoKappa a b c)]) hlt1 le_rfl

private lemma sin_and_cos_sogoAlpha {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sin (sogoAlpha a b c) = √(sogoKappa a b c) ∧
      cos (sogoAlpha a b c) = √(1 - sogoKappa a b c) := by
  have hκ0 : 0 < sogoKappa a b c :=
    (sogoLambda_pos hc hcb hsum).trans (sogoLambda_lt_sogoKappa hc hcb hsum)
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hle1 : √(sogoKappa a b c) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hκ1.le
  rw [sogoAlpha_apply]
  refine ⟨Real.sin_arcsin (by linarith [Real.sqrt_nonneg (sogoKappa a b c)]) hle1, ?_⟩
  rw [Real.cos_arcsin, Real.sq_sqrt hκ0.le]

private lemma sin_and_cos_sogoEps {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sin (sogoEps a b c) = √(sogoLambda a b c) ∧
      cos (sogoEps a b c) = √(1 - sogoLambda a b c) := by
  have hlam0 : 0 < sogoLambda a b c := sogoLambda_pos hc hcb hsum
  have hlam1 : sogoLambda a b c < 1 :=
    (sogoLambda_lt_sogoKappa hc hcb hsum).trans (sogoKappa_lt_one hc hcb hsum)
  have hle1 : √(sogoLambda a b c) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlam1.le
  rw [sogoEps_apply]
  refine ⟨Real.sin_arcsin (by linarith [Real.sqrt_nonneg (sogoLambda a b c)]) hle1, ?_⟩
  rw [Real.cos_arcsin, Real.sq_sqrt hlam0.le]

/-- Identity `sin (sogoAlpha a b c) ^ 2 = sogoKappa a b c`. -/
theorem sin_sogoAlpha_sq {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sin (sogoAlpha a b c) ^ 2 = sogoKappa a b c := by
  have hκ0 : 0 < sogoKappa a b c :=
    (sogoLambda_pos hc hcb hsum).trans (sogoLambda_lt_sogoKappa hc hcb hsum)
  rw [(sin_and_cos_sogoAlpha hc hcb hsum).1, Real.sq_sqrt hκ0.le]

/-- Identity `sin (sogoEps a b c) ^ 2 = sogoLambda a b c`. -/
theorem sin_sogoEps_sq {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sin (sogoEps a b c) ^ 2 = sogoLambda a b c := by
  have hlam0 : 0 < sogoLambda a b c := sogoLambda_pos hc hcb hsum
  rw [(sin_and_cos_sogoEps hc hcb hsum).1, Real.sq_sqrt hlam0.le]

/-- Product identity `cos α * cos ε = b / a`. -/
theorem cos_sogoAlpha_mul_cos_sogoEps {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    cos (sogoAlpha a b c) * cos (sogoEps a b c) = b / a := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  rw [(sin_and_cos_sogoAlpha hc hcb hsum).2, (sin_and_cos_sogoEps hc hcb hsum).2,
    ← Real.sqrt_mul (sub_nonneg.mpr hκ1.le),
    one_sub_sogoKappa_mul_one_sub_sogoLambda hc.le hb hsum.le,
    Real.sqrt_sq (div_nonneg hb.le ha.le)]

/-- Product identity `sin α * sin ε = c / a`. -/
theorem sin_sogoAlpha_mul_sin_sogoEps {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sin (sogoAlpha a b c) * sin (sogoEps a b c) = c / a := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have hκ0 : 0 < sogoKappa a b c :=
    (sogoLambda_pos hc hcb hsum).trans (sogoLambda_lt_sogoKappa hc hcb hsum)
  rw [(sin_and_cos_sogoAlpha hc hcb hsum).1, (sin_and_cos_sogoEps hc hcb hsum).1,
    ← Real.sqrt_mul hκ0.le, sogoKappa_mul_sogoLambda hc.le hb hsum.le,
    Real.sqrt_sq (div_nonneg hc.le ha.le)]

/-- Difference cosine identity `cos (α - ε) = sogoXi a b c`. -/
theorem cos_sogoAlpha_sub_sogoEps {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    cos (sogoAlpha a b c - sogoEps a b c) = sogoXi a b c := by
  rw [Real.cos_sub, cos_sogoAlpha_mul_cos_sogoEps hc hcb hsum,
    sin_sogoAlpha_mul_sin_sogoEps hc hcb hsum, sogoXi_apply]
  ring

/-- Sum cosine identity `cos (α + ε) = sogoEta a b c`. -/
theorem cos_sogoAlpha_add_sogoEps {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    cos (sogoAlpha a b c + sogoEps a b c) = sogoEta a b c := by
  rw [Real.cos_add, cos_sogoAlpha_mul_cos_sogoEps hc hcb hsum,
    sin_sogoAlpha_mul_sin_sogoEps hc hcb hsum, sogoEta_apply]
  ring

/-- Angle-sum bound `sogoAlpha a b c + sogoEps a b c < π / 2` on `0 < c < b` and `b + c < a`. -/
theorem sogoAlpha_add_sogoEps_lt_pi_div_two {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoAlpha a b c + sogoEps a b c < π / 2 := by
  have heps0 : 0 < sogoEps a b c := sogoEps_pos hc hcb hsum
  have heps_lt : sogoEps a b c < sogoAlpha a b c := sogoEps_lt_sogoAlpha hc hcb hsum
  have halpha_lt : sogoAlpha a b c < π / 2 := sogoAlpha_lt_pi_div_two hc hcb hsum
  have hcos_pos : 0 < cos (sogoAlpha a b c + sogoEps a b c) := by
    rw [cos_sogoAlpha_add_sogoEps hc hcb hsum]
    exact sogoEta_pos hc hcb hsum
  by_contra hge
  push Not at hge
  have hmem1 : π / 2 ∈ Icc (0 : ℝ) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem2 : sogoAlpha a b c + sogoEps a b c ∈ Icc (0 : ℝ) π :=
    ⟨by linarith, by linarith⟩
  have hcos_le : cos (sogoAlpha a b c + sogoEps a b c) ≤ cos (π / 2) :=
    Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hge
  rw [Real.cos_pi_div_two] at hcos_le
  linarith

/-- Trigonometric expression `k₀ ^ 2 = sin (α + ε) * sin (α - ε) / cos ε ^ 2` for
`sogoEllipticModulus`. -/
theorem sogoEllipticModulus_sq_eq_sin_div_cos_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2 =
      sin (sogoAlpha a b c + sogoEps a b c) * sin (sogoAlpha a b c - sogoEps a b c) /
        cos (sogoEps a b c) ^ 2 := by
  have hlt : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hcos_a : cos (sogoAlpha a b c) ^ 2 = 1 - sogoKappa a b c := by
    rw [Real.cos_sq', sin_sogoAlpha_sq hc hcb hsum]
  have hcos_e : cos (sogoEps a b c) ^ 2 = 1 - sogoLambda a b c := by
    rw [Real.cos_sq', sin_sogoEps_sq hc hcb hsum]
  have h1l_pos : 0 < 1 - sogoLambda a b c := by linarith
  rw [sogoEllipticModulus_sq hlt.le hκ1, ← hcos_a, ← hcos_e, Real.sin_add, Real.sin_sub]
  have hsa : sin (sogoAlpha a b c) ^ 2 = 1 - cos (sogoAlpha a b c) ^ 2 := Real.sin_sq _
  have hse : sin (sogoEps a b c) ^ 2 = 1 - cos (sogoEps a b c) ^ 2 := Real.sin_sq _
  have hce0 : cos (sogoEps a b c) ≠ 0 := by
    intro h
    apply h1l_pos.ne'
    rw [← hcos_e, h, sq, zero_mul]
  field_simp [hce0]
  linear_combination -(cos (sogoEps a b c) ^ 2) * hsa + (cos (sogoAlpha a b c) ^ 2) * hse

private lemma tan_half_sq_eq_one_sub_cos_div_one_add_cos {θ : ℝ}
    (h0 : 0 < θ) (hpi : θ < π / 2) :
    tan (θ / 2) ^ 2 = (1 - cos θ) / (1 + cos θ) := by
  have hhalf_mem : θ / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hcos_half_pos : 0 < cos (θ / 2) := Real.cos_pos_of_mem_Ioo hhalf_mem
  have hcos_double : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
    exact Real.cos_two_mul' (θ / 2)
  have hpyth : sin (θ / 2) ^ 2 + cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  have h1p : 1 + cos θ = 2 * cos (θ / 2) ^ 2 := by linarith
  have h1m : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by linarith
  have h1p_ne : 1 + cos θ ≠ 0 := by rw [h1p]; positivity
  rw [Real.tan_eq_sin_div_cos, div_pow, h1m, h1p]
  field_simp [hcos_half_pos.ne']

/-- Half-angle tangent identity `tan ((α - ε) / 2) ^ 2 = (1 - ξ) / (1 + ξ)`. -/
theorem tan_half_sogoAlpha_sub_sogoEps_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    tan ((sogoAlpha a b c - sogoEps a b c) / 2) ^ 2 =
      (1 - sogoXi a b c) / (1 + sogoXi a b c) := by
  have heps0 : 0 < sogoEps a b c := sogoEps_pos hc hcb hsum
  have hlt : sogoEps a b c < sogoAlpha a b c := sogoEps_lt_sogoAlpha hc hcb hsum
  have halpha : sogoAlpha a b c < π / 2 := sogoAlpha_lt_pi_div_two hc hcb hsum
  rw [tan_half_sq_eq_one_sub_cos_div_one_add_cos (by linarith) (by linarith),
    cos_sogoAlpha_sub_sogoEps hc hcb hsum]

/-- Half-angle tangent identity `tan ((α + ε) / 2) ^ 2 = (1 - η) / (1 + η)`. -/
theorem tan_half_sogoAlpha_add_sogoEps_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    tan ((sogoAlpha a b c + sogoEps a b c) / 2) ^ 2 =
      (1 - sogoEta a b c) / (1 + sogoEta a b c) := by
  have heps0 : 0 < sogoEps a b c := sogoEps_pos hc hcb hsum
  have hlt : sogoEps a b c < sogoAlpha a b c := sogoEps_lt_sogoAlpha hc hcb hsum
  have hadd : sogoAlpha a b c + sogoEps a b c < π / 2 :=
    sogoAlpha_add_sogoEps_lt_pi_div_two hc hcb hsum
  rw [tan_half_sq_eq_one_sub_cos_div_one_add_cos (by linarith) hadd,
    cos_sogoAlpha_add_sogoEps hc hcb hsum]

/-- Next-step sine formula `sin α₁ = (1 - ξ * η) / ((1 + ξ) * (1 + η))`. -/
theorem sin_sogoAlpha_sogoStep_eq_xi_eta {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    sin (sogoAlpha s.1 s.2.1 s.2.2) =
      (1 - sogoXi a b c * sogoEta a b c) / ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  rw [(sin_and_cos_sogoAlpha hc₁ hcb₁ hsum₁).1, sogoKappa_sogoStep hc hcb hsum,
    sogoNextKappa_apply]
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  have hmul_lt : sogoXi a b c * sogoEta a b c < 1 := by
    calc
      sogoXi a b c * sogoEta a b c < 1 * sogoEta a b c :=
        mul_lt_mul_of_pos_right hxi1 heta0
      _ = sogoEta a b c := one_mul _
      _ < 1 := hetaxi.trans hxi1
  have hnum : 0 < 1 - sogoXi a b c * sogoEta a b c := by linarith
  have hden : 0 < (1 + sogoXi a b c) * (1 + sogoEta a b c) :=
    mul_pos (by linarith) (by linarith)
  exact Real.sqrt_sq (div_nonneg hnum.le hden.le)

private lemma one_add_sogoXi_and_sogoEta_ne_zero {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    1 + sogoXi a b c ≠ 0 ∧ 1 + sogoEta a b c ≠ 0 := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  exact ⟨by linarith, by linarith⟩

private lemma cos_sogoEps_ne_zero {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    cos (sogoEps a b c) ≠ 0 := by
  have heps_lt : sogoEps a b c < π / 2 :=
    (sogoEps_lt_sogoAlpha hc hcb hsum).trans (sogoAlpha_lt_pi_div_two hc hcb hsum)
  have heps_pos : 0 < sogoEps a b c := sogoEps_pos hc hcb hsum
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], heps_lt⟩).ne'

/-- Next-step sine recurrence `sin α₁ = 2⁻¹ * (tan ((α₀ + ε₀) / 2) ^ 2 + tan ((α₀ - ε₀) / 2) ^ 2)`.
-/
theorem sin_sogoAlpha_sogoStep_eq_half_tan_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    sin (sogoAlpha s.1 s.2.1 s.2.2) =
      2⁻¹ *
        (tan ((sogoAlpha a b c + sogoEps a b c) / 2) ^ 2 +
          tan ((sogoAlpha a b c - sogoEps a b c) / 2) ^ 2) := by
  dsimp only
  rw [sin_sogoAlpha_sogoStep_eq_xi_eta hc hcb hsum,
    tan_half_sogoAlpha_add_sogoEps_sq hc hcb hsum,
    tan_half_sogoAlpha_sub_sogoEps_sq hc hcb hsum]
  obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
  field_simp [h1xi, h1eta]
  ring

/-- Rational expression for `tan ε₁ ^ 2` in terms of `sogoXi` and `sogoEta`. -/
theorem tan_sogoEps_sogoStep_sq_eq_xi_eta {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    tan (sogoEps s.1 s.2.1 s.2.2) ^ 2 =
      (sogoXi a b c - sogoEta a b c) ^ 2 /
        ((2 + sogoXi a b c + sogoEta a b c) *
          (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c)) := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  rw [Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq', sin_sogoEps_sq hc₁ hcb₁ hsum₁,
    sogoLambda_sogoStep hc hcb hsum, one_sub_sogoNextLambda hc hcb hsum, sogoNextLambda_apply]
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  have hden1 : 2 * (1 + sogoXi a b c) * (1 + sogoEta a b c) * (sogoXi a b c + sogoEta a b c) ≠ 0 :=
    by positivity
  have hden2 :
      (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) ≠ 0 := by positivity
  field_simp [hden1, hden2]

/-- Trigonometric recurrence
`tan ε₁ ^ 2 = tan α₁ ^ 2 - (cos α₁ ^ 2)⁻¹ * tan ((α₀ + ε₀) / 2) ^ 2 * tan ((α₀ - ε₀) / 2) ^ 2`. -/
theorem tan_sogoEps_sogoStep_sq_eq_tan_sogoAlpha {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    let α₁ := sogoAlpha s.1 s.2.1 s.2.2
    let ε₁ := sogoEps s.1 s.2.1 s.2.2
    tan ε₁ ^ 2 =
      tan α₁ ^ 2 -
        (cos α₁ ^ 2)⁻¹ *
          tan ((sogoAlpha a b c + sogoEps a b c) / 2) ^ 2 *
          tan ((sogoAlpha a b c - sogoEps a b c) / 2) ^ 2 := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  rw [tan_sogoEps_sogoStep_sq_eq_xi_eta hc hcb hsum,
    tan_half_sogoAlpha_add_sogoEps_sq hc hcb hsum,
    tan_half_sogoAlpha_sub_sogoEps_sq hc hcb hsum,
    Real.tan_eq_sin_div_cos, div_pow, Real.cos_sq', sin_sogoAlpha_sq hc₁ hcb₁ hsum₁,
    sogoKappa_sogoStep hc hcb hsum, one_sub_sogoNextKappa hc hcb hsum, sogoNextKappa_apply]
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
  have hden2 :
      (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) ≠ 0 := by positivity
  field_simp [h1xi, h1eta, hden2]
  ring

private lemma cos_sogoAlpha_mul_tan_sogoEps_sogoStep {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    cos (sogoAlpha s.1 s.2.1 s.2.2) * tan (sogoEps s.1 s.2.1 s.2.2) =
      (sogoXi a b c - sogoEta a b c) / ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  let s := sogoStep a b c
  let α₁ := sogoAlpha s.1 s.2.1 s.2.2
  let ε₁ := sogoEps s.1 s.2.1 s.2.2
  have heps₁_pos : 0 < ε₁ := sogoEps_pos hc₁ hcb₁ hsum₁
  have halpha₁_pos : 0 < α₁ := heps₁_pos.trans (sogoEps_lt_sogoAlpha hc₁ hcb₁ hsum₁)
  have halpha₁_lt : α₁ < π / 2 := sogoAlpha_lt_pi_div_two hc₁ hcb₁ hsum₁
  have hcos_a₁ : 0 < cos α₁ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], halpha₁_lt⟩
  have htan_e₁ : 0 < tan ε₁ := by
    rw [Real.tan_eq_sin_div_cos]
    have heps₁_lt : ε₁ < π / 2 := (sogoEps_lt_sogoAlpha hc₁ hcb₁ hsum₁).trans halpha₁_lt
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi heps₁_pos (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], heps₁_lt⟩)
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  have hrhs_nonneg : 0 ≤ (sogoXi a b c - sogoEta a b c) /
      ((1 + sogoXi a b c) * (1 + sogoEta a b c)) :=
    div_nonneg (sub_nonneg.mpr hetaxi.le) (mul_nonneg (by linarith) (by linarith))
  have hsq :
      (cos α₁ * tan ε₁) ^ 2 =
        ((sogoXi a b c - sogoEta a b c) / ((1 + sogoXi a b c) * (1 + sogoEta a b c))) ^ 2 := by
    rw [mul_pow, Real.cos_sq', sin_sogoAlpha_sq hc₁ hcb₁ hsum₁,
      sogoKappa_sogoStep hc hcb hsum, one_sub_sogoNextKappa hc hcb hsum,
      tan_sogoEps_sogoStep_sq_eq_xi_eta hc hcb hsum]
    obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
    have hden2 :
        (2 + sogoXi a b c + sogoEta a b c) *
          (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) ≠ 0 := by positivity
    field_simp [h1xi, h1eta, hden2]
  rw [← Real.sqrt_sq (mul_nonneg hcos_a₁.le htan_e₁.le), hsq, Real.sqrt_sq hrhs_nonneg]

/-- Angular step relation
`tan ((α₀ + ε₀) / 2) ^ 2 = sin (α₁ + ε₁) / cos ε₁ = sin α₁ + cos α₁ * tan ε₁`. -/
theorem tan_half_sogoAlpha_add_sogoEps_sq_eq_sogoStep {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    let α₁ := sogoAlpha s.1 s.2.1 s.2.2
    let ε₁ := sogoEps s.1 s.2.1 s.2.2
    tan ((sogoAlpha a b c + sogoEps a b c) / 2) ^ 2 = sin (α₁ + ε₁) / cos ε₁ ∧
      sin (α₁ + ε₁) / cos ε₁ = sin α₁ + cos α₁ * tan ε₁ := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  let s := sogoStep a b c
  let α₁ := sogoAlpha s.1 s.2.1 s.2.2
  let ε₁ := sogoEps s.1 s.2.1 s.2.2
  have hcos_e₁ : cos ε₁ ≠ 0 := cos_sogoEps_ne_zero hc₁ hcb₁ hsum₁
  have htrig : sin (α₁ + ε₁) / cos ε₁ = sin α₁ + cos α₁ * tan ε₁ := by
    rw [Real.sin_add, Real.tan_eq_sin_div_cos]
    field_simp [hcos_e₁]
  refine ⟨?_, htrig⟩
  rw [htrig, tan_half_sogoAlpha_add_sogoEps_sq hc hcb hsum,
    sin_sogoAlpha_sogoStep_eq_xi_eta hc hcb hsum,
    cos_sogoAlpha_mul_tan_sogoEps_sogoStep hc hcb hsum]
  obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
  field_simp [h1xi, h1eta]
  ring

/-- Angular step relation
`tan ((α₀ - ε₀) / 2) ^ 2 = sin (α₁ - ε₁) / cos ε₁ = sin α₁ - cos α₁ * tan ε₁`. -/
theorem tan_half_sogoAlpha_sub_sogoEps_sq_eq_sogoStep {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let s := sogoStep a b c
    let α₁ := sogoAlpha s.1 s.2.1 s.2.2
    let ε₁ := sogoEps s.1 s.2.1 s.2.2
    tan ((sogoAlpha a b c - sogoEps a b c) / 2) ^ 2 = sin (α₁ - ε₁) / cos ε₁ ∧
      sin (α₁ - ε₁) / cos ε₁ = sin α₁ - cos α₁ * tan ε₁ := by
  dsimp only
  obtain ⟨hc₁, hcb₁, _, hsum₁⟩ := sogoStep_domain hc hcb hsum
  let s := sogoStep a b c
  let α₁ := sogoAlpha s.1 s.2.1 s.2.2
  let ε₁ := sogoEps s.1 s.2.1 s.2.2
  have hcos_e₁ : cos ε₁ ≠ 0 := cos_sogoEps_ne_zero hc₁ hcb₁ hsum₁
  have htrig : sin (α₁ - ε₁) / cos ε₁ = sin α₁ - cos α₁ * tan ε₁ := by
    rw [Real.sin_sub, Real.tan_eq_sin_div_cos]
    field_simp [hcos_e₁]
  refine ⟨?_, htrig⟩
  rw [htrig, tan_half_sogoAlpha_sub_sogoEps_sq hc hcb hsum,
    sin_sogoAlpha_sogoStep_eq_xi_eta hc hcb hsum,
    cos_sogoAlpha_mul_tan_sogoEps_sogoStep hc hcb hsum]
  obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
  field_simp [h1xi, h1eta]
  ring

/-- Next-step elliptic modulus equals the descending Landen modulus:
`sogoEllipticModulus (sogoNextKappa a b c) (sogoNextLambda a b c) =
landenModulus (sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c))`. -/
theorem sogoEllipticModulus_sogoNext_eq_landenModulus {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoEllipticModulus (sogoNextKappa a b c) (sogoNextLambda a b c) =
      landenModulus (sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c)) := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  have hlam₀_lt_κ₀ : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ₀_lt_1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlam₁_lt_κ₁ : sogoNextLambda a b c < sogoNextKappa a b c :=
    sogoNextLambda_lt_sogoNextKappa hc hcb hsum
  have hκ₁_lt_1 : sogoNextKappa a b c < 1 := sogoNextKappa_lt_one hc hcb hsum
  let k₀ := sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c)
  let k₁ := sogoEllipticModulus (sogoNextKappa a b c) (sogoNextLambda a b c)
  have hk₁_nonneg : 0 ≤ k₁ := sogoEllipticModulus_nonneg _ _
  have h1k₀_sq : 1 - k₀ ^ 2 = (1 - sogoKappa a b c) / (1 - sogoLambda a b c) := by
    dsimp only [k₀]
    rw [sogoEllipticModulus_sq hlam₀_lt_κ₀.le hκ₀_lt_1]
    ring
  have h1κ₀ : 0 < 1 - sogoKappa a b c := sub_pos.mpr hκ₀_lt_1
  have h1lam₀ : 0 < 1 - sogoLambda a b c := sub_pos.mpr (hlam₀_lt_κ₀.trans hκ₀_lt_1)
  have hsqrt_1k₀ : √(1 - k₀ ^ 2) = √(1 - sogoKappa a b c) / √(1 - sogoLambda a b c) := by
    rw [h1k₀_sq, Real.sqrt_div h1κ₀.le]
  have hsqrt_le_1 : √(1 - k₀ ^ 2) ≤ 1 := by
    rw [hsqrt_1k₀]
    exact (div_le_one (Real.sqrt_pos_of_pos h1lam₀)).mpr
      (Real.sqrt_le_sqrt (by linarith))
  have hlanden_nonneg : 0 ≤ landenModulus k₀ := by
    rw [landenModulus_apply]
    exact div_nonneg (by linarith) (by linarith [Real.sqrt_nonneg (1 - k₀ ^ 2)])
  have hlanden_ratio :
      landenModulus k₀ =
        (√(1 - sogoLambda a b c) - √(1 - sogoKappa a b c)) /
          (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) := by
    rw [landenModulus_apply, hsqrt_1k₀]
    have hsl_ne : √(1 - sogoLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₀).ne'
    have hsum_ne : √(1 - sogoLambda a b c) + √(1 - sogoKappa a b c) ≠ 0 :=
      (add_pos (Real.sqrt_pos_of_pos h1lam₀) (Real.sqrt_pos_of_pos h1κ₀)).ne'
    have h1add_ne : 1 + √(1 - sogoKappa a b c) / √(1 - sogoLambda a b c) ≠ 0 := by
      have hp : 0 ≤ √(1 - sogoKappa a b c) / √(1 - sogoLambda a b c) := by positivity
      linarith
    field_simp [hsl_ne, hsum_ne, h1add_ne]
  have hk₁_sq :
      k₁ ^ 2 = (1 - sogoXi a b c) * (1 - sogoEta a b c) /
        ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    dsimp only [k₁]
    rw [sogoEllipticModulus_sq hlam₁_lt_κ₁.le hκ₁_lt_1,
      one_sub_sogoNextKappa hc hcb hsum, one_sub_sogoNextLambda hc hcb hsum]
    obtain ⟨h1xi, h1eta⟩ := one_add_sogoXi_and_sogoEta_ne_zero hc hcb hsum
    have hxieta : sogoXi a b c + sogoEta a b c ≠ 0 := by linarith
    have hnum_ne :
        (2 + sogoXi a b c + sogoEta a b c) *
          (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) ≠ 0 := by positivity
    field_simp [h1xi, h1eta, hxieta, hnum_ne]
    ring
  have hlanden_sq :
      landenModulus k₀ ^ 2 =
        (1 - sogoXi a b c) * (1 - sogoEta a b c) /
          ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    rw [hlanden_ratio, div_pow, sqrt_one_sub_sogoLambda_add_sqrt_one_sub_sogoKappa hc.le hb hsum.le,
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
    congr 1
    have hprod_sqrt :
        √(1 - sogoLambda a b c) * √(1 - sogoKappa a b c) = b / a := by
      rw [← Real.sqrt_mul h1lam₀.le, mul_comm,
        one_sub_sogoKappa_mul_one_sub_sogoLambda hc.le hb hsum.le,
        Real.sqrt_sq (div_nonneg hb.le ha.le)]
    have hadd_1 : (1 - sogoLambda a b c) + (1 - sogoKappa a b c) =
        1 + sogoXi a b c * sogoEta a b c := by
      linarith [sogoKappa_add_sogoLambda a b c]
    have hsum_xi_eta : sogoXi a b c + sogoEta a b c = 2 * (b / a) := by
      rw [sogoXi_apply, sogoEta_apply]
      ring
    calc
      (√(1 - sogoLambda a b c) - √(1 - sogoKappa a b c)) ^ 2
          = (1 - sogoLambda a b c) + (1 - sogoKappa a b c) -
              2 * (√(1 - sogoLambda a b c) * √(1 - sogoKappa a b c)) := by
            rw [sub_sq, Real.sq_sqrt h1lam₀.le, Real.sq_sqrt h1κ₀.le]
            ring
      _ = 1 + sogoXi a b c * sogoEta a b c - 2 * (b / a) := by rw [hadd_1, hprod_sqrt]
      _ = (1 - sogoXi a b c) * (1 - sogoEta a b c) := by rw [← hsum_xi_eta]; ring
  change k₁ = landenModulus k₀
  rw [← Real.sqrt_sq hk₁_nonneg, hk₁_sq, ← hlanden_sq, Real.sqrt_sq hlanden_nonneg]

/-- Ratio `a₁ / a₀` in terms of `sogoEllipticModulus`, `sogoLambda`, `sogoKappa`, and
`sogoNextLambda`. -/
theorem sogoStep_fst_div_eq_ellipticModulus {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    let k₀ := sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c)
    (sogoStep a b c).1 / a =
        (1 + √(1 - k₀ ^ 2)) / 2 * √((1 - sogoLambda a b c) / (1 - sogoNextLambda a b c)) ∧
      (1 + √(1 - k₀ ^ 2)) / 2 * √((1 - sogoLambda a b c) / (1 - sogoNextLambda a b c)) =
        (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) /
          (2 * √(1 - sogoNextLambda a b c)) := by
  dsimp only
  have ha : 0 < a := by linarith
  have hlt : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have h1κ : 0 < 1 - sogoKappa a b c := sub_pos.mpr hκ1
  have h1lam : 0 < 1 - sogoLambda a b c := sub_pos.mpr (hlt.trans hκ1)
  have h1lam₁ : 0 < 1 - sogoNextLambda a b c :=
    sub_pos.mpr ((sogoNextLambda_lt_sogoNextKappa hc hcb hsum).trans
      (sogoNextKappa_lt_one hc hcb hsum))
  have h1k₀_sq :
      1 - sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2 =
        (1 - sogoKappa a b c) / (1 - sogoLambda a b c) := by
    rw [sogoEllipticModulus_sq hlt.le hκ1]
    ring
  have h2 :
      (1 + √(1 - sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2)) / 2 *
          √((1 - sogoLambda a b c) / (1 - sogoNextLambda a b c)) =
        (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) /
          (2 * √(1 - sogoNextLambda a b c)) := by
    rw [h1k₀_sq, Real.sqrt_div h1κ.le, Real.sqrt_div h1lam.le]
    have hsl_ne : √(1 - sogoLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam).ne'
    have hsl₁_ne : √(1 - sogoNextLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₁).ne'
    field_simp [hsl_ne, hsl₁_ne]
  refine ⟨?_, h2⟩
  rw [h2, sogoStep_fst]
  have hsl₁_ne : √(1 - sogoNextLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₁).ne'
  field_simp [ha.ne', hsl₁_ne]

/-- Single-step Landen invariance of `a⁻¹ * extendedGaussIntegral κ lam` under `sogoStep`. -/
theorem extendedGaussIntegral_sogoStep_invariant {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    ((sogoStep a b c).1)⁻¹ *
        extendedGaussIntegral (sogoNextKappa a b c) (sogoNextLambda a b c) =
      a⁻¹ * extendedGaussIntegral (sogoKappa a b c) (sogoLambda a b c) := by
  have ha : 0 < a := by linarith
  have hlam₀_pos : 0 < sogoLambda a b c := sogoLambda_pos hc hcb hsum
  have hlam₀_lt_κ₀ : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ₀_lt_1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlam₁_pos : 0 < sogoNextLambda a b c := sogoNextLambda_pos hc hcb hsum
  have hlam₁_lt_κ₁ : sogoNextLambda a b c < sogoNextKappa a b c :=
    sogoNextLambda_lt_sogoNextKappa hc hcb hsum
  have hκ₁_lt_1 : sogoNextKappa a b c < 1 := sogoNextKappa_lt_one hc hcb hsum
  have hk₀_lt_1 : sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2 < 1 :=
    sogoEllipticModulus_sq_lt_one hlam₀_lt_κ₀.le hκ₀_lt_1
  have h1κ₀ : 0 < 1 - sogoKappa a b c := sub_pos.mpr hκ₀_lt_1
  have h1lam₀ : 0 < 1 - sogoLambda a b c := sub_pos.mpr (hlam₀_lt_κ₀.trans hκ₀_lt_1)
  have h1lam₁ : 0 < 1 - sogoNextLambda a b c := sub_pos.mpr (hlam₁_lt_κ₁.trans hκ₁_lt_1)
  have h1_add_sqrt :
      1 + √(1 - sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2) =
        (√(1 - sogoLambda a b c) + √(1 - sogoKappa a b c)) / √(1 - sogoLambda a b c) := by
    have h1k₀_sq :
        1 - sogoEllipticModulus (sogoKappa a b c) (sogoLambda a b c) ^ 2 =
          (1 - sogoKappa a b c) / (1 - sogoLambda a b c) := by
      rw [sogoEllipticModulus_sq hlam₀_lt_κ₀.le hκ₀_lt_1]
      ring
    rw [h1k₀_sq, Real.sqrt_div h1κ₀.le]
    have hsl_ne : √(1 - sogoLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₀).ne'
    field_simp [hsl_ne]
  rw [extendedGaussIntegral_eq_legendreK hlam₁_pos.le hlam₁_lt_κ₁.le hκ₁_lt_1,
    extendedGaussIntegral_eq_legendreK hlam₀_pos.le hlam₀_lt_κ₀.le hκ₀_lt_1,
    sogoEllipticModulus_sogoNext_eq_landenModulus hc hcb hsum,
    legendreK_landenModulus hk₀_lt_1, h1_add_sqrt, sogoStep_fst]
  have hsl₀_ne : √(1 - sogoLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₀).ne'
  have hsl₁_ne : √(1 - sogoNextLambda a b c) ≠ 0 := (Real.sqrt_pos_of_pos h1lam₁).ne'
  have hsum_ne : √(1 - sogoLambda a b c) + √(1 - sogoKappa a b c) ≠ 0 :=
    (add_pos (Real.sqrt_pos_of_pos h1lam₀) (Real.sqrt_pos_of_pos h1κ₀)).ne'
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [ha.ne', hsl₀_ne, hsl₁_ne, hsum_ne, hpi_ne]

/-- Multi-step invariance of `aₙ⁻¹ * extendedGaussIntegral κₙ lamₙ` across all iterates of
`sogoIter`. -/
theorem extendedGaussIntegral_sogoIter_invariant {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) (n : ℕ) :
    let p := sogoIter a₀ b₀ c₀ n
    p.1⁻¹ * extendedGaussIntegral (sogoKappa p.1 p.2.1 p.2.2) (sogoLambda p.1 p.2.1 p.2.2) =
      a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
    rw [sogoIter_succ]
    dsimp only
    rw [sogoKappa_sogoStep hcₙ hcbₙ hsumₙ, sogoLambda_sogoStep hcₙ hcbₙ hsumₙ,
      extendedGaussIntegral_sogoStep_invariant hcₙ hcbₙ hsumₙ, ih]

/-- Multi-step elliptic invariance expressing `2 / (π * aₙ * √(1 - lamₙ)) * K(kₙ)` as the
initial normalized integral `a₀⁻¹ * extendedGaussIntegral κ₀ lam₀`. -/
theorem legendreK_sogoIter_invariant {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) (n : ℕ) :
    let p := sogoIter a₀ b₀ c₀ n
    let κ := sogoKappa p.1 p.2.1 p.2.2
    let lam := sogoLambda p.1 p.2.1 p.2.2
    2 / (π * p.1 * √(1 - lam)) * TauCeti.Real.legendreK (sogoEllipticModulus κ lam) =
      a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  dsimp only
  obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
  let p := sogoIter a₀ b₀ c₀ n
  have hlam_pos : 0 < sogoLambda p.1 p.2.1 p.2.2 := sogoLambda_pos hcₙ hcbₙ hsumₙ
  have hlam_lt_κ : sogoLambda p.1 p.2.1 p.2.2 < sogoKappa p.1 p.2.1 p.2.2 :=
    sogoLambda_lt_sogoKappa hcₙ hcbₙ hsumₙ
  have hκ_lt_1 : sogoKappa p.1 p.2.1 p.2.2 < 1 := sogoKappa_lt_one hcₙ hcbₙ hsumₙ
  have hinv := extendedGaussIntegral_sogoIter_invariant hc hcb hsum n
  dsimp only at hinv
  rw [← hinv, extendedGaussIntegral_eq_legendreK hlam_pos.le hlam_lt_κ.le hκ_lt_1]
  ring

end Papers.arxiv_2406_13077

end
