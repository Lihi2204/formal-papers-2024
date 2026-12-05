module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, Arjen Doelman, Peter van
   Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung, "Deformations of acid-mediated
   invasive tumors in a model with Allee effect", arXiv:2408.16172,
   https://arxiv.org/abs/2408.16172. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16172.FastAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leading-Order Transverse Eigenvalue Asymptotics and Regime Stability Criteria

This module formalizes the second half of Section 3.2 and the analytical stability criteria of
Section 4 in `arXiv:2408.16172` under standard Lean axioms:

- `slowWaveDerivNormSq`, `fastWaveAdjointNorm`, `lambdaC2SignIntegral`, and `lambdaC2Asymp`:
  leading-order slow-field and fast-layer integrals and the asymptotic curvature coefficient
  `\lambda_{c,2}` (`\eqref{eq:lambda2cfinal}`--`\eqref{eq:lambda2c_sgn}`, lines 909--951).
- `lambdaC2Asymp_eq_alphaRatio`, `lambdaC2Asymp_eq_neg_reactionFw_Gw`,
  `tendsto_quotient_sub_lambdaC2Asymp`, and `lambdaC2Asymp_eq_leading_lambdaC2Formula`:
  algebraic and singular-limit (`\varepsilon \to 0^+`) derivations from `lambdaC2Formula`.
- `slowWaveDerivNormSq_pos`, `fastWaveAdjointNorm_pos`, `lambdaC2Asymp_pos_iff`,
  `lambdaC2Asymp_neg_iff`, `lambdaC2Asymp_eq_zero_iff`, `lambdaC2SignIntegral_gap_eq`, and
  `lambdaC2SignIntegral_nogap_eq`: prefactor positivity, sign equivalence, and gap/no-gap forms.
- `lambdaC2Asymp_pos_of_malignantGap`, `cStar_zero_acid`, `strictAntiOn_cStar_zero_acid`,
  `lambdaC2Asymp_neg_of_nogap_zero_acid`, `lambdaC2Asymp_pos_of_nogap_zero_acid_of_half_lt`,
  `lambdaC2Asymp_pos_of_small_delta1`, and `lambdaC2Asymp_neg_of_small_delta2`: regime stability
  and instability theorems and Allee-threshold sign flip (Section 1 line 161; Section 4,
  lines 1005--1070).
- `malignantGap_unstable_witness`, `malignantNoGap_zero_acid_stable_witness`,
  `benign_pos_acid_unstable_witness`, `benign_pos_acid_stable_witness`, and
  `all_regimes_stability_witnesses`: concrete intended-domain parameter witnesses for all regimes.
-/

namespace Papers.arxiv_2408_16172

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-! ### 1. Leading-Order Expressions and Sign Formula -/
section LeadingOrderLambdaC2

/-- Combined slow-field squared-derivative integral across `\mathcal{M}^0` and `\mathcal{M}^+`. -/
noncomputable def slowWaveDerivNormSq (a δ₂ δ₃ ρ : ℝ) : ℝ :=
  (∫ ζ in Set.Iic 0, deriv (slowOrbitZero (wStar a δ₂ ρ) δ₃) ζ ^ 2) +
    ∫ ζ in Set.Ioi 0, deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ ^ 2
theorem slowWaveDerivNormSq_def (a δ₂ δ₃ ρ : ℝ) : slowWaveDerivNormSq a δ₂ δ₃ ρ =
    (∫ ζ in Set.Iic 0, deriv (slowOrbitZero (wStar a δ₂ ρ) δ₃) ζ ^ 2) +
      ∫ ζ in Set.Ioi 0, deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ ^ 2 := rfl
@[simp, grind =] theorem slowWaveDerivNormSq_apply (a δ₂ δ₃ ρ : ℝ) :
    slowWaveDerivNormSq a δ₂ δ₃ ρ =
      (∫ ζ in Set.Iic 0, deriv (slowOrbitZero (wStar a δ₂ ρ) δ₃) ζ ^ 2) +
        ∫ ζ in Set.Ioi 0, deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ ^ 2 := rfl

/-- Evaluation of the left slow-field contribution in `slowWaveDerivNormSq`. -/
theorem slowWaveDerivNormSq_eq {a δ₂ δ₃ ρ : ℝ} (hδ₃ : 0 < δ₃) : slowWaveDerivNormSq a δ₂ δ₃ ρ =
    (Real.sqrt δ₃ / 2) * wStar a δ₂ ρ ^ 2 + ∫ ζ in Set.Ioi 0, wPlusOrbitP a δ₂ δ₃ ρ ζ ^ 2 := by
  rw [slowWaveDerivNormSq_apply, integral_deriv_slowOrbitZero_sq hδ₃]; rfl

/-- Strict positivity of `slowWaveDerivNormSq` under standing model bounds. -/
theorem slowWaveDerivNormSq_pos {a δ₂ δ₃ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hδ₃ : 0 < δ₃) :
    0 < slowWaveDerivNormSq a δ₂ δ₃ ρ := by
  rw [slowWaveDerivNormSq_eq hδ₃]
  exact add_pos (mul_pos (half_pos (Real.sqrt_pos.mpr hδ₃))
    (sq_pos_of_pos (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1))
    (integral_wPlusOrbitP_sq_pos ha ha1 hρ hδ₂0 hδ₂ hδ₃)

/-- Fast-to-slow coordinate rescaling `\zeta = \varepsilon \xi` of the outer slow-field squared
derivative integrals. -/
theorem slow_fast_integral_rescaling {a δ₂ δ₃ ρ ε αBar : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hδ₃ : 0 < δ₃) (hε : 0 < ε) :
    αBar * ((∫ ξ in Set.Iic 0, deriv (fun x ↦ slowOrbitZero (wStar a δ₂ ρ) δ₃ (ε * x)) ξ ^ 2) +
        ∫ ξ in Set.Ioi 0, deriv (fun x ↦ wPlusOrbit a δ₂ δ₃ ρ (ε * x)) ξ ^ 2) =
      ε * αBar * slowWaveDerivNormSq a δ₂ δ₃ ρ := by
  set w₀ := wStar a δ₂ ρ
  have hL_pt : ∀ ξ : ℝ, deriv (fun x ↦ slowOrbitZero w₀ δ₃ (ε * x)) ξ ^ 2 =
      (ε ^ 2 * δ₃ * w₀ ^ 2) * Real.exp ((2 * ε * Real.sqrt δ₃) * ξ) := fun ξ ↦ by
    have hd : HasDerivAt (fun x ↦ slowOrbitZero w₀ δ₃ (ε * x))
        (ε * slowOrbitZeroP w₀ δ₃ (ε * ξ)) ξ :=
      ((hasDerivAt_slowOrbitZero w₀ δ₃ (ε * ξ)).comp ξ
        ((hasDerivAt_id ξ).const_mul ε)).congr_deriv (by simp [mul_comm])
    rw [hd.deriv, slowOrbitZeroP_apply, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hδ₃.le,
      show Real.exp (Real.sqrt δ₃ * (ε * ξ)) ^ 2 = Real.exp ((2 * ε * Real.sqrt δ₃) * ξ) by
        rw [sq, ← Real.exp_add]; congr 1; ring]; ring
  have hL : (∫ ξ in Set.Iic 0, deriv (fun x ↦ slowOrbitZero w₀ δ₃ (ε * x)) ξ ^ 2) =
      ε * ∫ ζ in Set.Iic 0, deriv (slowOrbitZero w₀ δ₃) ζ ^ 2 := by
    simp_rw [hL_pt]; rw [integral_const_mul,
      integral_exp_mul_Iic (mul_pos (mul_pos two_pos hε) (Real.sqrt_pos.mpr hδ₃)) 0,
      mul_zero, Real.exp_zero, integral_deriv_slowOrbitZero_sq hδ₃]
    field_simp [hε.ne', (Real.sqrt_pos.mpr hδ₃).ne']; rw [Real.sq_sqrt hδ₃.le]; ring
  obtain ⟨η, hη, hODE, _⟩ :=
    exists_neg_nhd_wPlusOrbit_satisfiesReducedMPlusOn ha ha1 hρ hδ₂0 hδ₂ hδ₃
  rw [satisfiesReducedMPlusOn_iff] at hODE
  have hR_ae : ∀ ξ ∈ Set.Ioi (0 : ℝ), deriv (fun x ↦ wPlusOrbit a δ₂ δ₃ ρ (ε * x)) ξ ^ 2 =
      ε ^ 2 * deriv (wPlusOrbit a δ₂ δ₃ ρ) (ε * ξ) ^ 2 := fun ξ hξ ↦ by
    have hd : HasDerivAt (fun x ↦ wPlusOrbit a δ₂ δ₃ ρ (ε * x))
        (ε * deriv (wPlusOrbit a δ₂ δ₃ ρ) (ε * ξ)) ξ :=
      (((hODE.2.2 (ε * ξ) (lt_trans (neg_lt_zero.mpr hη) (mul_pos hε hξ))).1.congr_deriv
        (wPlusOrbitP_apply a δ₂ δ₃ ρ (ε * ξ))).comp ξ
        ((hasDerivAt_id ξ).const_mul ε)).congr_deriv (by simp [mul_comm])
    rw [hd.deriv, mul_pow]
  have hR : (∫ ξ in Set.Ioi 0, deriv (fun x ↦ wPlusOrbit a δ₂ δ₃ ρ (ε * x)) ξ ^ 2) =
      ε * ∫ ζ in Set.Ioi 0, deriv (wPlusOrbit a δ₂ δ₃ ρ) ζ ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hR_ae, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (fun z ↦ deriv (wPlusOrbit a δ₂ δ₃ ρ) z ^ 2) 0 hε,
      mul_zero, smul_eq_mul]; field_simp [hε.ne']
  rw [hL, hR, slowWaveDerivNormSq_apply]; ring

/-- Fast-layer weighted derivative norm `∫_ℝ v_{*,ξ}(ξ) \bar{v}_*(ξ) dξ`. -/
noncomputable def fastWaveAdjointNorm (a κ δ₁ δ₂ ρ w : ℝ) : ℝ :=
  ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ
theorem fastWaveAdjointNorm_def (a κ δ₁ δ₂ ρ : ℝ) : fastWaveAdjointNorm a κ δ₁ δ₂ ρ =
    fun w ↦ ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := rfl
@[simp, grind =] theorem fastWaveAdjointNorm_apply (a κ δ₁ δ₂ ρ w : ℝ) :
    fastWaveAdjointNorm a κ δ₁ δ₂ ρ w =
      ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := rfl

/-- Exponentially weighted squared-derivative representation of `fastWaveAdjointNorm`. -/
theorem fastWaveAdjointNorm_eq_integral_sq_mul_exp (a κ δ₁ δ₂ ρ w : ℝ) :
    fastWaveAdjointNorm a κ δ₁ δ₂ ρ w = ∫ ξ : ℝ, deriv (vStar a κ δ₁ δ₂ ρ w) ξ ^ 2 *
      Real.exp (-(cStar a κ δ₁ δ₂ ρ w / diffusivityStar κ δ₁ w) * ξ) := by
  rw [fastWaveAdjointNorm_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [vBarStar_apply]; ring)

/-- Strict positivity of `fastWaveAdjointNorm` away from the fast-layer fold curve. -/
theorem fastWaveAdjointNorm_pos {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂)
    (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w) :
    0 < fastWaveAdjointNorm a κ δ₁ δ₂ ρ w := by
  rw [fastWaveAdjointNorm_apply]
  exact integral_deriv_vStar_mul_vBarStar_pos ha hρ hδ₂ hw hfold hD

private lemma fold_lt_at_wStar {a δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    4 * δ₂ * wStar a δ₂ ρ < ρ * (1 - a) ^ 2 := by
  have hld := layerDisc_pos_of_le_vEquilPlus ha ha1 hρ hδ₂0 hδ₂
    (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).2.le
  rw [layerDisc_apply, sub_pos, div_lt_iff₀ hρ] at hld; linarith

/-- Strict positivity of `fastWaveAdjointNorm` at `w = w_*` under standing model bounds. -/
theorem fastWaveAdjointNorm_wStar_pos {a κ δ₁ δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a)))
    (hw : 0 ≤ δ₁ * wStar a δ₂ ρ) : 0 < fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) :=
  fastWaveAdjointNorm_pos ha hρ hδ₂0 (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1.le
    (fold_lt_at_wStar ha ha1 hρ hδ₂0 hδ₂) (diffusivityStar_pos hκ hw)

/-- Fast-layer sign-determining integral
`∫_ℝ (δ₁ u_*(w) \bar{u}_*(ξ) + δ₂ v_*(ξ) \bar{v}_*(ξ)) dξ`. -/
noncomputable def lambdaC2SignIntegral (a κ δ₁ δ₂ ρ w : ℝ) : ℝ :=
  ∫ ξ : ℝ, (δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
    δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ)
theorem lambdaC2SignIntegral_def (a κ δ₁ δ₂ ρ : ℝ) : lambdaC2SignIntegral a κ δ₁ δ₂ ρ = fun w ↦
    ∫ ξ : ℝ, (δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := rfl
@[simp, grind =] theorem lambdaC2SignIntegral_apply (a κ δ₁ δ₂ ρ w : ℝ) :
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ w =
      ∫ ξ : ℝ, (δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
        δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := rfl

/-- For `0 < c_*`, `lambdaC2SignIntegral` uses the forward-ray profile `uBarStar`. -/
theorem lambdaC2SignIntegral_of_cStar_pos {a κ δ₁ δ₂ ρ w : ℝ} (hc : 0 < cStar a κ δ₁ δ₂ ρ w) :
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ w = ∫ ξ : ℝ, (δ₁ * uStar δ₁ w * uBarStar a κ δ₁ δ₂ ρ w ξ +
      δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := by
  rw [lambdaC2SignIntegral_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
    dsimp only; rw [uBarStarGeneral_of_pos hc ξ])

/-- Leading-order asymptotic expression for the transverse curvature coefficient
`\lambda_{c,2}`. -/
noncomputable def lambdaC2Asymp (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) : ℝ :=
  (1 / (ε * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ))) *
    (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) *
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)
theorem lambdaC2Asymp_def (a κ δ₁ δ₂ δ₃ ρ : ℝ) : lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ = fun ε ↦
    (1 / (ε * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ))) *
      (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) *
      lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) := rfl
@[simp, grind =] theorem lambdaC2Asymp_apply (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) :
    lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε = (1 / (ε * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ))) *
      (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) *
      lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) := rfl

/-- Exact algebraic equivalence between the `alphaRatio` quotient form and `lambdaC2Asymp`. -/
theorem lambdaC2Asymp_eq_alphaRatio (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) :
    -(alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ) / ε) *
        (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) =
      lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε := by
  rw [alphaRatio_eq_neg_integral_div, ← lambdaC2SignIntegral_apply, lambdaC2Asymp_apply,
    neg_div, neg_div, neg_neg, div_div]; ring

/-- Partial-derivative form of `lambdaC2Asymp` in terms of `reactionFw` and `reactionGw`. -/
theorem lambdaC2Asymp_eq_neg_reactionFw_Gw (a κ δ₁ δ₂ δ₃ ρ ε : ℝ) :
    -(1 / (ε * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ))) *
        (∫ ξ : ℝ, (reactionFw δ₁ (uStar δ₁ (wStar a δ₂ ρ)) *
            uBarStarGeneral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ξ +
          reactionGw δ₂ (vStar a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ξ) *
            vBarStar a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ξ)) *
        (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) =
      lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε := by
  rw [← lambdaC2Asymp_eq_alphaRatio, alphaRatio_apply, div_div]; ring

/-- Singular-limit asymptotic convergence showing that if `N_v(ε)`, `ε⁻¹ I_w(ε)`, and `D(ε)`
converge to their matched singular-perturbation limits as `ε → 0⁺`, then the rescaled quotient
`ε * (-(N_v(ε) + ε⁻² I_w(ε)) / D(ε))` converges to `-alphaRatio * (slowWaveDerivNormSq /
fastWaveAdjointNorm)`, so the exact quotient agrees with `lambdaC2Asymp` up to `o(ε⁻¹)`. -/
theorem tendsto_quotient_sub_lambdaC2Asymp {a κ δ₁ δ₂ δ₃ ρ αStar αBar : ℝ} {N_v I_w D : ℝ → ℝ}
    (hα : αStar ≠ 0) (hF : fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ≠ 0)
    (hαBar : αBar = alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ) * αStar)
    (hNv : Tendsto N_v (𝓝[>] 0) (𝓝 (αStar * (1 + κ - uStar δ₁ (wStar a δ₂ ρ)) *
      fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ))))
    (hIw : Tendsto (fun ε : ℝ ↦ ε⁻¹ * I_w ε) (𝓝[>] 0) (𝓝 (αBar * slowWaveDerivNormSq a δ₂ δ₃ ρ)))
    (hD : Tendsto D (𝓝[>] 0) (𝓝 (αStar * fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)))) :
    Tendsto (fun ε : ℝ ↦ ε * (-(N_v ε + (1 / ε ^ 2) * I_w ε) / D ε)) (𝓝[>] 0)
      (𝓝 (-alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ) *
        (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)))) ∧
    Tendsto (fun ε : ℝ ↦
      ε * (-(N_v ε + (1 / ε ^ 2) * I_w ε) / D ε - lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε))
      (𝓝[>] 0) (𝓝 0) := by
  set R := alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ); set S := slowWaveDerivNormSq a δ₂ δ₃ ρ
  set F := fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)
  have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun ε : ℝ ↦ -(ε * N_v ε + ε⁻¹ * I_w ε)) (𝓝[>] 0) (𝓝 (-(αBar * S))) := by
    simpa only [zero_mul, zero_add] using ((hε0.mul hNv).add hIw).neg
  have hlim_eq : -(αBar * S) / (αStar * F) = -R * (S / F) := by rw [hαBar]; field_simp [hα, hF]
  have hmain : Tendsto (fun ε : ℝ ↦ ε * (-(N_v ε + (1 / ε ^ 2) * I_w ε) / D ε)) (𝓝[>] 0)
      (𝓝 (-R * (S / F))) := by
    rw [← hlim_eq]; refine (hnum.div hD (mul_ne_zero hα hF)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Pi.div_apply]; field_simp [hε.ne']
  have hsub : Tendsto (fun ε : ℝ ↦
      ε * (-(N_v ε + (1 / ε ^ 2) * I_w ε) / D ε) - (-R * (S / F))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using hmain.sub (tendsto_const_nhds (x := -R * (S / F)))
  refine ⟨hmain, hsub.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hasymp : ε * lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε = -R * (S / F) := by
    rw [← lambdaC2Asymp_eq_alphaRatio]; change ε * (-(R / ε) * (S / F)) = -R * (S / F)
    field_simp [hε.ne']
  rw [mul_sub, hasymp]

/-- Direct singular-limit bridge from `lambdaC2Formula` on an `ε`-family of traveling fronts and
adjoint eigenfunctions to `lambdaC2Asymp`. -/
theorem lambdaC2Asymp_eq_leading_lambdaC2Formula {a κ δ₁ δ₂ δ₃ ρ αStar αBar : ℝ}
    {u_h v_h w_h uA vA wA : ℝ → ℝ → ℝ} (hα : αStar ≠ 0)
    (hF : fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ≠ 0)
    (hαBar : αBar = alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ) * αStar)
    (hint_v : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun ξ ↦ (1 + κ - u_h ε ξ) * deriv (v_h ε) ξ * vA ε ξ))
    (hint_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun ξ ↦ deriv (w_h ε) ξ * wA ε ξ))
    (hNv : Tendsto (fun ε ↦ ∫ ξ : ℝ, (1 + κ - u_h ε ξ) * deriv (v_h ε) ξ * vA ε ξ) (𝓝[>] 0)
      (𝓝 (αStar * (1 + κ - uStar δ₁ (wStar a δ₂ ρ)) *
        fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ))))
    (hIw : Tendsto (fun ε ↦ ε⁻¹ * ∫ ξ : ℝ, deriv (w_h ε) ξ * wA ε ξ) (𝓝[>] 0)
      (𝓝 (αBar * slowWaveDerivNormSq a δ₂ δ₃ ρ)))
    (hD : Tendsto (fun ε ↦ ∫ ξ : ℝ, (deriv (u_h ε) ξ * uA ε ξ + deriv (v_h ε) ξ * vA ε ξ +
      deriv (w_h ε) ξ * wA ε ξ)) (𝓝[>] 0)
      (𝓝 (αStar * fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)))) :
    Tendsto (fun ε ↦ ε * lambdaC2Formula κ ε (u_h ε) (v_h ε) (w_h ε) (uA ε) (vA ε) (wA ε))
      (𝓝[>] 0) (𝓝 (-alphaRatio a κ δ₁ δ₂ δ₃ ρ (wStar a δ₂ ρ) *
        (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)))) ∧
    Tendsto (fun ε ↦ ε * (lambdaC2Formula κ ε (u_h ε) (v_h ε) (w_h ε) (uA ε) (vA ε) (wA ε) -
      lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_quotient_sub_lambdaC2Asymp hα hF hαBar hNv hIw hD
  have hform : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      lambdaC2Formula κ ε (u_h ε) (v_h ε) (w_h ε) (uA ε) (vA ε) (wA ε) =
        -((∫ ξ : ℝ, (1 + κ - u_h ε ξ) * deriv (v_h ε) ξ * vA ε ξ) +
            (1 / ε ^ 2) * ∫ ξ : ℝ, deriv (w_h ε) ξ * wA ε ξ) /
          ∫ ξ : ℝ, (deriv (u_h ε) ξ * uA ε ξ + deriv (v_h ε) ξ * vA ε ξ +
            deriv (w_h ε) ξ * wA ε ξ) := by
    filter_upwards [hint_v, hint_w] with ε hv hw
    have hfn : (fun ξ ↦ (1 + κ - u_h ε ξ) * deriv (v_h ε) ξ * vA ε ξ +
        (1 / ε ^ 2) * deriv (w_h ε) ξ * wA ε ξ) = fun ξ ↦
        (1 + κ - u_h ε ξ) * deriv (v_h ε) ξ * vA ε ξ +
          (1 / ε ^ 2) * (deriv (w_h ε) ξ * wA ε ξ) := funext fun _ ↦ by ring
    rw [lambdaC2Formula_apply, hfn, integral_add hv (hw.const_mul (1 / ε ^ 2)),
      integral_const_mul]
  exact ⟨h1.congr' (hform.mono fun ε hε ↦ by dsimp only; rw [hε]),
    h2.congr' (hform.mono fun ε hε ↦ by dsimp only; rw [hε])⟩

private lemma pos_mul_neg_iff {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 :=
  ⟨fun h ↦ by nlinarith, mul_neg_of_pos_of_neg hx⟩

private lemma lambdaC2Prefactor_pos {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    0 < (1 / (ε * δ₃ * vPlusBranch a δ₂ ρ (wStar a δ₂ ρ))) *
      (slowWaveDerivNormSq a δ₂ δ₃ ρ / fastWaveAdjointNorm a κ δ₁ δ₂ ρ (wStar a δ₂ ρ)) := by
  have hV : 0 < vPlusBranch a δ₂ ρ (wStar a δ₂ ρ) := vPlusBranch_pos (by linarith)
  have hS := slowWaveDerivNormSq_pos ha ha1 hρ hδ₂0 hδ₂ hδ₃
  have hF := fastWaveAdjointNorm_wStar_pos ha ha1 hκ hρ hδ₂0 hδ₂
    (mul_nonneg hδ₁ (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1.le)
  positivity

/-- Positivity of `lambdaC2Asymp` is equivalent to positivity of `lambdaC2SignIntegral`. -/
theorem lambdaC2Asymp_pos_iff {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1) (hκ : 0 < κ)
    (hδ₁ : 0 ≤ δ₁) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    0 < lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε ↔
      0 < lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) := by
  rw [lambdaC2Asymp_apply]; exact mul_pos_iff_of_pos_left
    (lambdaC2Prefactor_pos ha ha1 hκ hδ₁ hε hρ hδ₃ hδ₂0 hδ₂)

/-- Negativity of `lambdaC2Asymp` is equivalent to negativity of `lambdaC2SignIntegral`. -/
theorem lambdaC2Asymp_neg_iff {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1) (hκ : 0 < κ)
    (hδ₁ : 0 ≤ δ₁) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε < 0 ↔
      lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) < 0 := by
  rw [lambdaC2Asymp_apply]; exact pos_mul_neg_iff
    (lambdaC2Prefactor_pos ha ha1 hκ hδ₁ hε hρ hδ₃ hδ₂0 hδ₂)

/-- Vanishing of `lambdaC2Asymp` is equivalent to vanishing of `lambdaC2SignIntegral`. -/
theorem lambdaC2Asymp_eq_zero_iff {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1) (hκ : 0 < κ)
    (hδ₁ : 0 ≤ δ₁) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) :
    lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε = 0 ↔
      lambdaC2SignIntegral a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) = 0 := by
  rw [lambdaC2Asymp_apply]; exact mul_eq_zero_iff_left
    (lambdaC2Prefactor_pos ha ha1 hκ hδ₁ hε hρ hδ₃ hδ₂0 hδ₂).ne'

/-- In the gap regime (`1 ≤ δ₁ w`), `u_*(w) = 0` eliminates the `\bar{u}_*` term in
`lambdaC2SignIntegral`. -/
theorem lambdaC2SignIntegral_gap_eq {a κ δ₁ δ₂ ρ w : ℝ} (hgap : 1 ≤ δ₁ * w) :
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ w =
      δ₂ * ∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  rw [lambdaC2SignIntegral_apply, uStar_of_ge hgap]
  have hfn : (fun ξ : ℝ ↦ δ₁ * 0 * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) =
      fun ξ ↦ δ₂ * (vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := funext fun _ ↦ by ring
  rw [hfn, integral_const_mul]

/-- In the no-gap regime (`δ₁ w < 1`) with `c_* ≠ 0`, `lambdaC2SignIntegral` simplifies via
integration by parts to a linear combination of `fastWaveAdjointNorm` and `∫ v_* \bar{v}_*`. -/
theorem lambdaC2SignIntegral_nogap_eq {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w < 1) (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) :
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ w =
      -(δ₁ * cStar a κ δ₁ δ₂ ρ w / (2 * diffusivityStar κ δ₁ w)) *
          fastWaveAdjointNorm a κ δ₁ δ₂ ρ w +
        δ₂ * ∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  have hint1 := (integrable_uBarStarGeneral ha hρ hδ₂ hw hfold hD hwu.ne hc).const_mul
    (δ₁ * uStar δ₁ w)
  have hint2 := (integrable_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD).const_mul δ₂
  have hfn : (fun ξ : ℝ ↦ δ₁ * uStar δ₁ w * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
      δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) =
      fun ξ ↦ (δ₁ * uStar δ₁ w) * uBarStarGeneral a κ δ₁ δ₂ ρ w ξ +
        δ₂ * (vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) := funext fun _ ↦ by ring
  rw [lambdaC2SignIntegral_apply, hfn, integral_add hint1 hint2, integral_const_mul,
    integral_const_mul, mul_uStar_integral_uBarStarGeneral_of_lt ha hρ hδ₂ hw hfold hD hwu hc,
    fastWaveAdjointNorm_apply]

/-- Explicit integral representation of `lambdaC2SignIntegral` in the no-gap regime with
`0 < c_*`, substituting `u_*(w) = 1 - δ₁ w` and `D_* = κ + δ₁ w`. -/
theorem lambdaC2SignIntegral_nogap_explicit {a κ δ₁ δ₂ ρ w : ℝ} (hwu : δ₁ * w < 1)
    (hc : 0 < cStar a κ δ₁ δ₂ ρ w) :
    lambdaC2SignIntegral a κ δ₁ δ₂ ρ w =
      ∫ ξ : ℝ, ((δ₁ * (1 - δ₁ * w) / cStar a κ δ₁ δ₂ ρ w) *
          (∫ s in Set.Ioi ξ, Real.exp (-((-1 + δ₁ * w) / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) *
            deriv (vStar a κ δ₁ δ₂ ρ w) s * deriv (vBarStar a κ δ₁ δ₂ ρ w) s) +
        δ₂ * vStar a κ δ₁ δ₂ ρ w ξ * deriv (vStar a κ δ₁ δ₂ ρ w) ξ *
          Real.exp (-(cStar a κ δ₁ δ₂ ρ w / (κ + δ₁ * w)) * ξ)) := by
  rw [lambdaC2SignIntegral_of_cStar_pos hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [uStar_of_lt hwu, uBarStar_apply, reactionFu_apply, uStar_of_lt hwu,
    vBarStar_apply, diffusivityStar_of_lt hwu]
  have hexp : ∀ s : ℝ,
      Real.exp (-((1 - 2 * (1 - δ₁ * w) - δ₁ * w) / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) =
        Real.exp (-((-1 + δ₁ * w) / cStar a κ δ₁ δ₂ ρ w) * (ξ - s)) := fun s ↦ by congr 1; ring
  simp_rw [hexp]; ring

end LeadingOrderLambdaC2

/-! ### 2. Transverse Instability and Stability Theorems Across Regimes -/
section StabilityAndInstabilityCriteria

private lemma integral_vStar_mul_vBarStar_pos {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    0 < ∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos (by linarith)
  have hpos : ∀ ξ : ℝ, 0 < vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := fun ξ ↦
    mul_pos (by rw [vStar_apply]; exact (fastFrontProfile_mem_Ioo hV ξ).1)
      (vBarStar_pos hρ hD hV ξ)
  have hsupp : Function.support
      (fun ξ ↦ vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) = Set.univ :=
    Set.eq_univ_of_forall fun ξ ↦ (hpos ξ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun ξ ↦ (hpos ξ).le)
    (integrable_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD), hsupp]; simp

/-- Every traveling front in the malignant acellular-gap regime with `δ₂ > 0` has strictly
positive leading-order transverse curvature `0 < lambdaC2Asymp` (transverse instability). -/
theorem lambdaC2Asymp_pos_of_malignantGap {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₂0 : 0 < δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hmg : IsMalignantGapRegime a δ₁ δ₂ ρ) :
    0 < lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε := by
  have hw_pos : 0 < wStar a δ₂ ρ := (wStar_mem_Ioo ha ha1 hρ hδ₂0.le hδ₂.le).1
  have hgap : 1 < δ₁ * wStar a δ₂ ρ := (isMalignantGapRegime_iff a δ₁ δ₂ ρ).mp hmg |>.2
  have hδ₁ : 0 < δ₁ := pos_of_mul_pos_left (by linarith) hw_pos.le
  rw [lambdaC2Asymp_pos_iff ha ha1 hκ hδ₁.le hε hρ hδ₃ hδ₂0.le hδ₂,
    lambdaC2SignIntegral_gap_eq hgap.le]
  exact mul_pos hδ₂0 (integral_vStar_mul_vBarStar_pos ha hρ hδ₂0.le hw_pos.le
    (fold_lt_at_wStar ha ha1 hρ hδ₂0.le hδ₂) (diffusivityStar_pos hκ (by linarith)))

/-- Closed-form wave speed `c_*(w) = √(2 ρ D_*(w)) (1/2 - a)` when `δ₂ = 0` and `a ≤ 1`. -/
theorem cStar_zero_acid {a κ δ₁ ρ w : ℝ} (ha1 : a ≤ 1) :
    cStar a κ δ₁ 0 ρ w = Real.sqrt (2 * ρ * diffusivityStar κ δ₁ w) * (1 / 2 - a) := by
  rw [cStar_apply, fastFrontSpeed_apply, vPlusBranch_zero_acid ha1 (zero_mul w),
    vMinusBranch_zero_acid ha1 (zero_mul w)]

/-- At `δ₂ = 0`, `w_* = 1/2` and `c_*(w_*) = √(2 ρ D_*(1/2)) (1/2 - a)`. -/
theorem cStar_wStar_zero_acid {a κ δ₁ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ) :
    cStar a κ δ₁ 0 ρ (wStar a 0 ρ) =
      Real.sqrt (2 * ρ * diffusivityStar κ δ₁ (1 / 2)) * (1 / 2 - a) := by
  rw [wStar_eq_half_zero_acid ha ha1 hρ, cStar_zero_acid ha1.le]

/-- At `δ₂ = 0`, the leading-order front speed `c_*(1/2)` strictly decreases in the Allee
threshold `a ∈ (0, 1)`. -/
theorem strictAntiOn_cStar_zero_acid {κ δ₁ ρ : ℝ} (hκ : 0 < κ) (hδ₁ : 0 ≤ δ₁) (hρ : 0 < ρ) :
    StrictAntiOn (fun a ↦ cStar a κ δ₁ 0 ρ (1 / 2)) (Set.Ioo 0 1) ∧
    StrictAntiOn (fun a ↦ cStar a κ δ₁ 0 ρ (wStar a 0 ρ)) (Set.Ioo 0 1) := by
  have hD : 0 < diffusivityStar κ δ₁ (1 / 2) := diffusivityStar_pos hκ (by linarith)
  have hfac := Real.sqrt_pos.mpr (by positivity : 0 < 2 * ρ * diffusivityStar κ δ₁ (1 / 2))
  have h1 : StrictAntiOn (fun a ↦ cStar a κ δ₁ 0 ρ (1 / 2)) (Set.Ioo 0 1) := fun a₁ ha₁ a₂ ha₂ h ↦
    by dsimp only; rw [cStar_zero_acid ha₁.2.le, cStar_zero_acid ha₂.2.le]
       exact mul_lt_mul_of_pos_left (by linarith) hfac
  refine ⟨h1, fun a₁ ha₁ a₂ ha₂ hlt ↦ ?_⟩
  dsimp only; rw [wStar_eq_half_zero_acid ha₁.1 ha₁.2 hρ, wStar_eq_half_zero_acid ha₂.1 ha₂.2 hρ]
  exact h1 ha₁ ha₂ hlt

/-- Sign characterization of `c_*(w_*)` at `δ₂ = 0` across the symmetric Allee value `a = 1/2`. -/
theorem cStar_wStar_zero_acid_sign_iff {a κ δ₁ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hκ : 0 < κ)
    (hδ₁ : 0 ≤ δ₁) (hρ : 0 < ρ) :
    (0 < cStar a κ δ₁ 0 ρ (wStar a 0 ρ) ↔ a < 1 / 2) ∧
    (cStar a κ δ₁ 0 ρ (wStar a 0 ρ) = 0 ↔ a = 1 / 2) ∧
    (cStar a κ δ₁ 0 ρ (wStar a 0 ρ) < 0 ↔ 1 / 2 < a) := by
  have hD : 0 < diffusivityStar κ δ₁ (1 / 2) := diffusivityStar_pos hκ (by linarith)
  have hfac := Real.sqrt_pos.mpr (by positivity : 0 < 2 * ρ * diffusivityStar κ δ₁ (1 / 2))
  rw [cStar_wStar_zero_acid ha ha1 hρ, mul_pos_iff_of_pos_left hfac,
    mul_eq_zero_iff_left hfac.ne', pos_mul_neg_iff hfac]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- In the no-gap regime (`δ₁ w_* < 1`, covering both benign `δ₁ < 1` and malignant no-gap
`1 < δ₁ < 2`) with `δ₂ = 0` and positive front speed `0 < c_*` (`a < 1/2`), the front is
transversely stable at leading order (`lambdaC2Asymp < 0`). -/
theorem lambdaC2Asymp_neg_of_nogap_zero_acid {a κ δ₁ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₁ : 0 < δ₁)
    (hnogap : δ₁ * wStar a 0 ρ < 1) (hc : 0 < cStar a κ δ₁ 0 ρ (wStar a 0 ρ)) :
    lambdaC2Asymp a κ δ₁ 0 δ₃ ρ ε < 0 := by
  have hsharp0 := div_pos (mul_pos hρ (sq_pos_of_pos (sub_pos.mpr ha1)))
    (by positivity : 0 < 2 * (1 + a))
  have hw_pos : 0 < wStar a 0 ρ := (wStar_mem_Ioo ha ha1 hρ le_rfl hsharp0.le).1
  have hD := diffusivityStar_pos hκ (mul_nonneg hδ₁.le hw_pos.le)
  have hfold := fold_lt_at_wStar ha ha1 hρ le_rfl hsharp0
  rw [lambdaC2Asymp_neg_iff ha ha1 hκ hδ₁.le hε hρ hδ₃ le_rfl hsharp0,
    lambdaC2SignIntegral_nogap_eq ha hρ le_rfl hw_pos.le hfold hD hnogap hc.ne', zero_mul,
    add_zero]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (mul_pos hδ₁ hc) (by positivity)))
    (fastWaveAdjointNorm_pos ha hρ le_rfl hw_pos.le hfold hD)

/-- Increasing the Allee threshold past `a = 1/2` at `δ₂ = 0` in the no-gap regime reverses `c_*`
and flips `lambdaC2Asymp` from `< 0` to `> 0` (onset of long-wavelength instability). -/
theorem lambdaC2Asymp_pos_of_nogap_zero_acid_of_half_lt {a κ δ₁ δ₃ ρ ε : ℝ} (ha : 1 / 2 < a)
    (ha1 : a < 1) (hκ : 0 < κ) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₁ : 0 < δ₁)
    (hnogap : δ₁ * wStar a 0 ρ < 1) : 0 < lambdaC2Asymp a κ δ₁ 0 δ₃ ρ ε := by
  have ha0 : 0 < a := by linarith
  have hc := (cStar_wStar_zero_acid_sign_iff ha0 ha1 hκ hδ₁.le hρ).2.2.mpr ha
  have hsharp0 := div_pos (mul_pos hρ (sq_pos_of_pos (sub_pos.mpr ha1)))
    (by positivity : 0 < 2 * (1 + a))
  have hw_pos : 0 < wStar a 0 ρ := (wStar_mem_Ioo ha0 ha1 hρ le_rfl hsharp0.le).1
  have hD := diffusivityStar_pos hκ (mul_nonneg hδ₁.le hw_pos.le)
  have hfold := fold_lt_at_wStar ha0 ha1 hρ le_rfl hsharp0
  rw [lambdaC2Asymp_pos_iff ha0 ha1 hκ hδ₁.le hε hρ hδ₃ le_rfl hsharp0,
    lambdaC2SignIntegral_nogap_eq ha0 hρ le_rfl hw_pos.le hfold hD hnogap hc.ne, zero_mul,
    add_zero]
  exact mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ₁ hc)
    (by positivity))) (fastWaveAdjointNorm_pos ha0 hρ le_rfl hw_pos.le hfold hD)

private lemma fastWaveAdjointNorm_le_mul_integral_vStar {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    fastWaveAdjointNorm a κ δ₁ δ₂ ρ w ≤ Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) *
      vPlusBranch a δ₂ ρ w * ∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D)); have hV : 0 < V := vPlusBranch_pos (by linarith)
  rw [fastWaveAdjointNorm_apply, ← integral_const_mul]
  refine integral_mono (integrable_deriv_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD)
    ((integrable_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD).const_mul (r * V)) fun ξ ↦ ?_
  have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ) (D := D) (w := w) hV ξ
  have hdv : deriv (vStar a κ δ₁ δ₂ ρ w) ξ ≤ r * V * vStar a κ δ₁ δ₂ ρ w ξ := by
    rw [vStar_def, deriv_fastFrontProfile]
    change r * fastFrontProfile a δ₂ ρ D w ξ * (V - fastFrontProfile a δ₂ ρ D w ξ) ≤
      r * V * fastFrontProfile a δ₂ ρ D w ξ
    exact (mul_le_mul_of_nonneg_left (by linarith [hm.1] : V - fastFrontProfile a δ₂ ρ D w ξ ≤ V)
      (mul_nonneg (by positivity : 0 ≤ r) hm.1.le)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hdv
    (vBarStar_pos (a := a) (κ := κ) (δ₁ := δ₁) (δ₂ := δ₂) hρ hD hV ξ).le).trans_eq (by ring)

/-- Sufficient small-`δ₁` condition for `0 < lambdaC2SignIntegral` in the no-gap regime:
whenever `δ₁ * ρ / (4 * D_*(w)) < δ₂` and `c_*(w) ≠ 0`, `0 < lambdaC2SignIntegral`. -/
theorem lambdaC2SignIntegral_pos_of_small_delta1 {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hρ : 0 < ρ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w)
    (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2) (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w < 1)
    (hc : cStar a κ δ₁ δ₂ ρ w ≠ 0) (hsmall : δ₁ * ρ / (4 * diffusivityStar κ δ₁ w) < δ₂) :
    0 < lambdaC2SignIntegral a κ δ₁ δ₂ ρ w := by
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w; set Vm := vMinusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D)); set c := cStar a κ δ₁ δ₂ ρ w
  set Iv := ∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ
  have hIv : 0 < Iv := integral_vStar_mul_vBarStar_pos ha hρ hδ₂ hw hfold hD
  have hF := fastWaveAdjointNorm_pos ha hρ hδ₂ hw hfold hD
  have hδ₂_pos : 0 < δ₂ := lt_of_le_of_lt (by positivity) hsmall
  rw [lambdaC2SignIntegral_nogap_eq ha hρ hδ₂ hw hfold hD hwu hc]
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · have h1 := mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hδ₁ hc_neg.le) (by positivity : 0 ≤ 2 * D))) hF.le
    linarith [mul_pos hδ₂_pos hIv]
  · exact absurd hc_zero hc
  · have hVm : 0 < Vm := vMinusBranch_pos ha hρ hδ₂ hw (layerDisc_pos_of_lt hρ hfold).le
    have hV_pos : 0 < V := vPlusBranch_pos (by linarith)
    have hV_le_one : V ≤ 1 := by
      have hld_le : layerDisc a δ₂ ρ w ≤ (1 - a) ^ 2 := by
        rw [layerDisc_apply]; linarith [div_nonneg (by positivity : 0 ≤ 4 * δ₂ * w) hρ.le]
      have hsq_le := (Real.sqrt_le_sqrt hld_le).trans_eq (Real.sqrt_sq (by linarith))
      rw [show V = (1 + a + Real.sqrt (layerDisc a δ₂ ρ w)) / 2 from vPlusBranch_apply a δ₂ ρ w]
      linarith
    have hc_le : c ≤ Real.sqrt (2 * ρ * D) * (V / 2) := by
      rw [show c = Real.sqrt (2 * ρ * D) * (V / 2 - Vm) by
        simp only [c, cStar_apply, fastFrontSpeed_apply, D, V, Vm]]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have hprod_sqrt : Real.sqrt (2 * ρ * D) * r = ρ := by
      rw [← Real.sqrt_mul (by positivity),
        show (2 * ρ * D) * (ρ / (2 * D)) = ρ ^ 2 by field_simp [hD.ne'], Real.sqrt_sq hρ.le]
    have hcoef_le : (δ₁ * c / (2 * D)) * (r * V) ≤ δ₁ * ρ / (4 * D) := by
      calc (δ₁ * c / (2 * D)) * (r * V)
          ≤ (δ₁ * (Real.sqrt (2 * ρ * D) * (V / 2)) / (2 * D)) * (r * V) := by gcongr
        _ = (δ₁ * (Real.sqrt (2 * ρ * D) * r) / (4 * D)) * V ^ 2 := by field_simp [hD.ne']; ring
        _ = (δ₁ * ρ / (4 * D)) * V ^ 2 := by rw [hprod_sqrt]
        _ ≤ δ₁ * ρ / (4 * D) := mul_le_of_le_one_right (by positivity) (by nlinarith)
    have hF_le := fastWaveAdjointNorm_le_mul_integral_vStar ha hρ hδ₂ hw hfold hD
    have hterm_le : (δ₁ * c / (2 * D)) * fastWaveAdjointNorm a κ δ₁ δ₂ ρ w ≤
        (δ₁ * ρ / (4 * D)) * Iv :=
      (mul_le_mul_of_nonneg_left hF_le (by positivity)).trans
        ((by ring : (δ₁ * c / (2 * D)) * (r * V * Iv) =
          ((δ₁ * c / (2 * D)) * (r * V)) * Iv).le.trans
          (mul_le_mul_of_nonneg_right hcoef_le hIv.le))
    linarith [mul_lt_mul_of_pos_right hsmall hIv]

/-- In the no-gap regime (`δ₁ w_* < 1`) with `c_*(w_*) ≠ 0`, whenever
`δ₁ * ρ / (4 * D_*(w_*)) < δ₂`, the front is transversely unstable at leading order
(`0 < lambdaC2Asymp`). -/
theorem lambdaC2Asymp_pos_of_small_delta1 {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₁ : 0 ≤ δ₁) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hnogap : δ₁ * wStar a δ₂ ρ < 1)
    (hc : cStar a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) ≠ 0)
    (hsmall : δ₁ * ρ / (4 * diffusivityStar κ δ₁ (wStar a δ₂ ρ)) < δ₂) :
    0 < lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε := by
  have hw_pos : 0 < wStar a δ₂ ρ := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1
  rw [lambdaC2Asymp_pos_iff ha ha1 hκ hδ₁ hε hρ hδ₃ hδ₂0 hδ₂]
  exact lambdaC2SignIntegral_pos_of_small_delta1 ha ha1 hρ hδ₁ hδ₂0 hw_pos.le
    (fold_lt_at_wStar ha ha1 hρ hδ₂0 hδ₂)
    (diffusivityStar_pos hκ (mul_nonneg hδ₁ hw_pos.le)) hnogap hc hsmall

private lemma integral_vStar_mul_vBarStar_le {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) :
    (∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) ≤
      2 * Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 3 /
        vBarDecayRate a κ δ₁ δ₂ ρ w := by
  have ha' : -1 < a := by linarith
  have hV : 0 < vPlusBranch a δ₂ ρ w := vPlusBranch_pos ha'
  set r := Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w))
  set V := vPlusBranch a δ₂ ρ w; set β := vBarDecayRate a κ δ₁ δ₂ ρ w
  have hβ : 0 < β := vBarDecayRate_pos ha hρ hδ₂ hw hfold hD
  have hle : (∫ ξ : ℝ, vStar a κ δ₁ δ₂ ρ w ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) ≤
      ∫ ξ : ℝ, r * V ^ 3 * Real.exp (-(β * |ξ|)) := by
    refine integral_mono (integrable_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD)
      ((TauCeti.integrable_exp_neg_mul_abs hβ).const_mul (r * V ^ 3)) fun ξ ↦ ?_
    have hm := fastFrontProfile_mem_Ioo (a := a) (δ₂ := δ₂) (ρ := ρ)
      (D := diffusivityStar κ δ₁ w) (w := w) hV ξ
    exact (mul_le_mul (by rw [vStar_apply]; exact hm.2.le)
      (vBarStar_le_exp_neg_abs ha' hρ hD ξ) (vBarStar_pos hρ hD hV ξ).le hV.le).trans_eq
      (by rw [neg_mul]; ring)
  refine hle.trans_eq ?_
  rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs hβ]; field_simp [hβ.ne']

private lemma fastWaveAdjointNorm_ge_of_cStar_nonneg {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hc : 0 ≤ cStar a κ δ₁ δ₂ ρ w) :
    Real.sqrt (ρ / (2 * diffusivityStar κ δ₁ w)) * vPlusBranch a δ₂ ρ w ^ 3 / 162 ≤
      fastWaveAdjointNorm a κ δ₁ δ₂ ρ w := by
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D)); set c := cStar a κ δ₁ δ₂ ρ w
  have hV : 0 < V := vPlusBranch_pos (by linarith)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set L := 1 / (2 * V * r); have hL : 0 < L := by positivity
  have hexp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (-1 / 2 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
  have hpt_Ioc : ∀ ξ ∈ Set.Ioc (-L) 0,
      (r * V ^ 2 / 9) ^ 2 ≤ deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ := by
    intro ξ hξ; set s := (V / 2) * r * ξ
    have htanh : (1 + Real.tanh s) / 2 = (1 + Real.exp (-2 * s))⁻¹ := by
      rw [Real.one_add_tanh s, Real.cosh_eq s]
      have hsum : Real.exp s + Real.exp (-s) = Real.exp s * (1 + Real.exp (-2 * s)) := by
        rw [mul_add, mul_one, ← Real.exp_add]; congr 1; ring_nf
      rw [hsum]; field_simp [(Real.exp_pos s).ne']
    have hv_eq : vStar a κ δ₁ δ₂ ρ w ξ = V / (1 + Real.exp (-2 * s)) := by
      rw [vStar_apply, fastFrontProfile_apply,
        show (V / 2) * (1 + Real.tanh s) = V * ((1 + Real.tanh s) / 2) by ring, htanh,
        div_eq_mul_inv]
    have h2s_eq : -2 * s = V * r * (-ξ) := by simp only [s]; ring
    have h2s_nn : 0 ≤ -2 * s := h2s_eq ▸ mul_nonneg (mul_nonneg hV.le hr.le) (neg_nonneg.mpr hξ.2)
    have h2s_le : -2 * s ≤ 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_left (by linarith [hξ.1] : -ξ < L) (mul_pos hV hr)
      have hVrL : V * r * L = 1 / 2 := by simp only [L]; field_simp [hV.ne', hr.ne']
      linarith
    have hexp_ge : 1 ≤ Real.exp (-2 * s) := Real.one_le_exp h2s_nn
    have hexp_le := (Real.exp_le_exp.mpr h2s_le).trans hexp_half_le_two
    have hden_pos : 0 < 1 + Real.exp (-2 * s) := by linarith
    have hdv_eq : deriv (vStar a κ δ₁ δ₂ ρ w) ξ =
        r * V ^ 2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2 := by
      rw [vStar_def, deriv_fastFrontProfile, ← vStar_apply, hv_eq]
      field_simp [hden_pos.ne']; ring
    have hdv_ge : r * V ^ 2 / 9 ≤ deriv (vStar a κ δ₁ δ₂ ρ w) ξ := by
      rw [hdv_eq, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hden_pos)]
      nlinarith [mul_pos hr (sq_pos_of_pos hV),
        (by nlinarith : (1 + Real.exp (-2 * s)) ^ 2 ≤ 9 * Real.exp (-2 * s))]
    have hexp_wt : 1 ≤ Real.exp (-(c / D) * ξ) := Real.one_le_exp (by
      rw [show -(c / D) * ξ = (c / D) * (-ξ) by ring]
      exact mul_nonneg (div_nonneg hc hD.le) (neg_nonneg.mpr hξ.2))
    rw [vBarStar_apply]
    exact (pow_le_pow_left₀ (by positivity) hdv_ge 2).trans
      ((le_mul_of_one_le_right (sq_nonneg _) hexp_wt).trans_eq (by ring))
  have hint := integrable_deriv_vStar_mul_vBarStar ha hρ hδ₂ hw hfold hD
  have hsub_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    hint.integrableOn measurableSet_Ioc hpt_Ioc
  have hall_le : (∫ ξ in Set.Ioc (-L) 0,
        deriv (vStar a κ δ₁ δ₂ ρ w) ξ * vBarStar a κ δ₁ δ₂ ρ w ξ) ≤
      fastWaveAdjointNorm a κ δ₁ δ₂ ρ w := by
    rw [fastWaveAdjointNorm_apply]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun ξ ↦
      mul_nonneg (by rw [vStar_def]; exact (deriv_fastFrontProfile_pos hρ hD hV ξ).le)
        (vBarStar_pos hρ hD hV ξ).le)
  simp only [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_neg_eq_add, zero_add,
    ENNReal.toReal_ofReal hL.le, smul_eq_mul] at hsub_le
  have hval : L * (r * V ^ 2 / 9) ^ 2 = r * V ^ 3 / 162 := by
    simp only [L]; field_simp [hV.ne', hr.ne']; ring
  linarith

/-- Quantitative small-`δ₂` stability criterion in the no-gap regime: when `δ₁ w < 1`,
`0 < c_*(w)`, `0 < δ₁`, and `δ₂ < δ₁ c_*(w) β(w) / (648 D_*(w))`, `lambdaC2SignIntegral < 0`. -/
theorem lambdaC2SignIntegral_neg_of_small_delta2 {a κ δ₁ δ₂ ρ w : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 ≤ δ₂) (hw : 0 ≤ w) (hfold : 4 * δ₂ * w < ρ * (1 - a) ^ 2)
    (hD : 0 < diffusivityStar κ δ₁ w) (hwu : δ₁ * w < 1) (hc : 0 < cStar a κ δ₁ δ₂ ρ w)
    (hsmall : δ₂ < δ₁ * cStar a κ δ₁ δ₂ ρ w * vBarDecayRate a κ δ₁ δ₂ ρ w /
      (648 * diffusivityStar κ δ₁ w)) : lambdaC2SignIntegral a κ δ₁ δ₂ ρ w < 0 := by
  set D := diffusivityStar κ δ₁ w; set V := vPlusBranch a δ₂ ρ w
  set r := Real.sqrt (ρ / (2 * D)); set c := cStar a κ δ₁ δ₂ ρ w
  set β := vBarDecayRate a κ δ₁ δ₂ ρ w
  have hV : 0 < V := vPlusBranch_pos (by linarith)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hβ : 0 < β := vBarDecayRate_pos ha hρ hδ₂ hw hfold hD
  have ht1 := mul_le_mul_of_nonneg_left
    (fastWaveAdjointNorm_ge_of_cStar_nonneg ha hρ hδ₂ hw hfold hD hc.le)
    (by positivity : 0 ≤ δ₁ * c / (2 * D))
  have ht2 := mul_le_mul_of_nonneg_left (integral_vStar_mul_vBarStar_le ha hρ hδ₂ hw hfold hD) hδ₂
  rw [lambdaC2SignIntegral_nogap_eq ha hρ hδ₂ hw hfold hD hwu hc.ne']
  have hsmall' : 2 * δ₂ / β < δ₁ * c / (324 * D) := by
    rw [div_lt_div_iff₀ hβ (by positivity)]; rw [lt_div_iff₀ (by positivity)] at hsmall; linarith
  have hlt : δ₂ * (2 * r * V ^ 3 / β) < (δ₁ * c / (2 * D)) * (r * V ^ 3 / 162) := by
    calc δ₂ * (2 * r * V ^ 3 / β) = (2 * δ₂ / β) * (r * V ^ 3) := by ring
      _ < (δ₁ * c / (324 * D)) * (r * V ^ 3) := mul_lt_mul_of_pos_right hsmall' (by positivity)
      _ = (δ₁ * c / (2 * D)) * (r * V ^ 3 / 162) := by field_simp [hD.ne']; ring
  linarith

/-- Quantitative small-`δ₂` stability theorem at `w = w_*`: in the no-gap regime (`δ₁ w_* < 1`)
with `0 < c_*(w_*)` and `0 < δ₁`, whenever
`δ₂ < δ₁ c_*(w_*) vBarDecayRate(w_*) / (648 D_*(w_*))`, the front is transversely stable at
leading order (`lambdaC2Asymp < 0`). -/
theorem lambdaC2Asymp_neg_of_small_delta2 {a κ δ₁ δ₂ δ₃ ρ ε : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hκ : 0 < κ) (hε : 0 < ε) (hρ : 0 < ρ) (hδ₃ : 0 < δ₃) (hδ₁ : 0 < δ₁) (hδ₂0 : 0 ≤ δ₂)
    (hδ₂ : δ₂ < ρ * (1 - a) ^ 2 / (2 * (1 + a))) (hnogap : δ₁ * wStar a δ₂ ρ < 1)
    (hc : 0 < cStar a κ δ₁ δ₂ ρ (wStar a δ₂ ρ))
    (hsmall : δ₂ < δ₁ * cStar a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) *
      vBarDecayRate a κ δ₁ δ₂ ρ (wStar a δ₂ ρ) / (648 * diffusivityStar κ δ₁ (wStar a δ₂ ρ))) :
    lambdaC2Asymp a κ δ₁ δ₂ δ₃ ρ ε < 0 := by
  have hw_pos : 0 < wStar a δ₂ ρ := (wStar_mem_Ioo ha ha1 hρ hδ₂0 hδ₂.le).1
  rw [lambdaC2Asymp_neg_iff ha ha1 hκ hδ₁.le hε hρ hδ₃ hδ₂0 hδ₂]
  exact lambdaC2SignIntegral_neg_of_small_delta2 ha hρ hδ₁ hδ₂0 hw_pos.le
    (fold_lt_at_wStar ha ha1 hρ hδ₂0 hδ₂)
    (diffusivityStar_pos hκ (mul_nonneg hδ₁.le hw_pos.le)) hnogap hc hsmall

end StabilityAndInstabilityCriteria

/-! ### 3. Concrete Intended-Domain Stability and Instability Witnesses -/
section ConcreteRegimeWitnesses

private lemma wStar_le_half {a δ₂ ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂ : δ₂ ≤ ρ * (1 - a) ^ 2 / (2 * (1 + a))) : wStar a δ₂ ρ ≤ 1 / 2 := by
  nlinarith [wStar_le_vEquilPlus_sub_sq_div_two ha ha1 hρ hδ₂0 hδ₂,
    sq_nonneg (1 - vEquilPlus a δ₂ ρ)]

private lemma vEquilPlus_quarter_le_one {δ₂ : ℝ} (h0 : 0 ≤ δ₂) (h1 : δ₂ ≤ 1 / 4) :
    vEquilPlus (1 / 4) δ₂ 1 ≤ 1 :=
  vEquilPlus_le_one (by norm_num) (by norm_num) one_pos h0 (by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; linarith)

private lemma cStar_pos_at_quarter_tenth (δ₁ : ℝ) (hδ₁ : 0 ≤ δ₁) :
    0 < cStar (1 / 4) (1 / 10) δ₁ (1 / 10) 1 (wStar (1 / 4) (1 / 10) 1) := by
  set w := wStar (1 / 4) (1 / 10) 1
  have hsharp : (1 / 10 : ℝ) < 1 * (1 - 1 / 4) ^ 2 / (2 * (1 + 1 / 4)) := by norm_num
  have hw_pos := (wStar_mem_Ioo (by norm_num) (by norm_num) one_pos (by norm_num) hsharp.le).1
  have hw_le := wStar_le_half (by norm_num) (by norm_num) one_pos (by norm_num) hsharp.le
  have hD := diffusivityStar_pos (κ := 1 / 10) (by norm_num) (mul_nonneg hδ₁ hw_pos.le)
  have hsq : (3 / 5 : ℝ) < Real.sqrt (layerDisc (1 / 4) (1 / 10) 1 w) :=
    Real.lt_sqrt_of_sq_lt (by rw [layerDisc_apply]; linarith)
  rw [cStar_apply, fastFrontSpeed_apply]
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
  simp only [vPlusBranch_apply, vMinusBranch_apply]; linarith

/-- Concrete malignant acellular-gap unstable witness at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε) = (1/4, 1/10, 5, 1/10, 70, 1, 1/100)`. -/
theorem malignantGap_unstable_witness :
    IsMalignantGapRegime (1 / 4) 5 (1 / 10) 1 ∧
    0 < cStar (1 / 4) (1 / 10) 5 (1 / 10) 1 (wStar (1 / 4) (1 / 10) 1) ∧
    0 < lambdaC2Asymp (1 / 4) (1 / 10) 5 (1 / 10) 70 1 (1 / 100) :=
  let hgap := regime_nonvacuity_witnesses.2.2.2.1
  ⟨hgap, cStar_pos_at_quarter_tenth 5 (by norm_num),
    lambdaC2Asymp_pos_of_malignantGap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) hgap⟩

/-- Concrete malignant no-gap stable witness (`δ₂ = 0`) at
`(a, κ, δ₁, δ₂, δ₃, ρ, ε) = (1/4, 1/10, 3/2, 0, 70, 1, 1/100)`. -/
theorem malignantNoGap_zero_acid_stable_witness :
    IsMalignantNoGapRegime (1 / 4) (3 / 2) 0 1 ∧
    0 < cStar (1 / 4) (1 / 10) (3 / 2) 0 1 (wStar (1 / 4) 0 1) ∧
    lambdaC2Asymp (1 / 4) (1 / 10) (3 / 2) 0 70 1 (1 / 100) < 0 := by
  have hmn := regime_nonvacuity_witnesses.2.1.1
  have hc := (cStar_wStar_zero_acid_sign_iff (a := 1 / 4) (κ := 1 / 10) (δ₁ := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos).1.mpr (by norm_num)
  exact ⟨hmn, hc, lambdaC2Asymp_neg_of_nogap_zero_acid (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) hmn.2 hc⟩

/-- Concrete benign unstable witness with strictly positive tumor acid sensitivity `0 < δ₂` and
positive speed `0 < c_*` at `(1/4, 1/10, 1/100, 1/10, 70, 1, 1/100)`. -/
theorem benign_pos_acid_unstable_witness :
    IsBenignRegime (1 / 4) (1 / 100) (1 / 10) 1 ∧ (0 : ℝ) < 1 / 10 ∧
    0 < cStar (1 / 4) (1 / 10) (1 / 100) (1 / 10) 1 (wStar (1 / 4) (1 / 10) 1) ∧
    0 < lambdaC2Asymp (1 / 4) (1 / 10) (1 / 100) (1 / 10) 70 1 (1 / 100) := by
  set w := wStar (1 / 4) (1 / 10) 1
  have hvp_le := vEquilPlus_quarter_le_one (δ₂ := 1 / 10) (by norm_num) (by norm_num)
  have hben : IsBenignRegime (1 / 4) (1 / 100) (1 / 10) 1 := by rw [isBenignRegime_iff]; linarith
  have hsharp : (1 / 10 : ℝ) < 1 * (1 - 1 / 4) ^ 2 / (2 * (1 + 1 / 4)) := by norm_num
  have hnogap : (1 / 100 : ℝ) * w < 1 := delta1_mul_wStar_lt_one_of_benign (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num) hsharp.le hben
  have hc := cStar_pos_at_quarter_tenth (1 / 100) (by norm_num)
  have hw_pos : 0 < w :=
    (wStar_mem_Ioo (by norm_num) (by norm_num) one_pos (by norm_num) hsharp.le).1
  have hD_gt : (1 / 10 : ℝ) < diffusivityStar (1 / 10) (1 / 100) w := by
    rw [diffusivityStar_of_lt hnogap]; linarith
  have hsmall : (1 / 100 : ℝ) * 1 / (4 * diffusivityStar (1 / 10) (1 / 100) w) < 1 / 10 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  exact ⟨hben, by norm_num, hc,
    lambdaC2Asymp_pos_of_small_delta1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num) hsharp hnogap hc.ne' hsmall⟩

/-- Concrete benign stable witness with strictly positive tumor acid sensitivity `0 < δ₂` and
positive speed `0 < c_*` at `(1/4, 1/10, 1/2, 1/10000, 70, 1, 1/100)`. -/
theorem benign_pos_acid_stable_witness :
    IsBenignRegime (1 / 4) (1 / 2) (1 / 10000) 1 ∧ (0 : ℝ) < 1 / 10000 ∧
    0 < cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10000) 1 (wStar (1 / 4) (1 / 10000) 1) ∧
    lambdaC2Asymp (1 / 4) (1 / 10) (1 / 2) (1 / 10000) 70 1 (1 / 100) < 0 := by
  set δ₂ : ℝ := 1 / 10000; set w := wStar (1 / 4) δ₂ 1
  have hsharp : δ₂ < 1 * (1 - 1 / 4) ^ 2 / (2 * (1 + 1 / 4)) := by norm_num [δ₂]
  have hvp_le := vEquilPlus_quarter_le_one (δ₂ := δ₂) (by norm_num [δ₂]) (by norm_num [δ₂])
  have hben : IsBenignRegime (1 / 4) (1 / 2) δ₂ 1 := by rw [isBenignRegime_iff]; linarith
  have hnogap : (1 / 2 : ℝ) * w < 1 := delta1_mul_wStar_lt_one_of_benign (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num [δ₂]) hsharp.le hben
  have hs_disc : (74 / 100 : ℝ) < Real.sqrt (steadyDisc (1 / 4) δ₂ 1) :=
    Real.lt_sqrt_of_sq_lt (by simp only [steadyDisc_apply, δ₂]; norm_num)
  have hvp_gt : (9 / 10 : ℝ) < vEquilPlus (1 / 4) δ₂ 1 := by
    simp only [vEquilPlus_apply, δ₂]; linarith
  have hw_ge := wStar_ge_half_vEquilPlus (a := 1 / 4) (δ₂ := δ₂) (ρ := 1)
    (by norm_num) (by norm_num) one_pos (by norm_num [δ₂]) hsharp.le
  have hw_gt : (9 / 20 : ℝ) < w := by change _ < wStar (1 / 4) δ₂ 1; linarith
  have hw_le := wStar_le_half (by norm_num) (by norm_num) one_pos (by norm_num [δ₂]) hsharp.le
  set D := diffusivityStar (1 / 10) (1 / 2) w
  have hD_eq : D = 1 / 10 + (1 / 2) * w := diffusivityStar_of_lt hnogap
  have hld_gt : (37 / 50 : ℝ) < Real.sqrt (layerDisc (1 / 4) δ₂ 1 w) :=
    Real.lt_sqrt_of_sq_lt (by rw [layerDisc_apply]; norm_num [δ₂]; linarith)
  have hld_le : Real.sqrt (layerDisc (1 / 4) δ₂ 1 w) ≤ 3 / 4 :=
    (Real.sqrt_le_sqrt (by rw [layerDisc_apply]; norm_num [δ₂]; linarith)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hV_sub_Vm : (37 / 50 : ℝ) < vPlusBranch (1 / 4) δ₂ 1 w - vMinusBranch (1 / 4) δ₂ 1 w := by
    simp only [vPlusBranch_apply, vMinusBranch_apply]; linarith
  have hVm_ge : (1 / 4 : ℝ) ≤ vMinusBranch (1 / 4) δ₂ 1 w := by
    simp only [vMinusBranch_apply]; linarith
  have hv_diff : (1 / 5 : ℝ) < vPlusBranch (1 / 4) δ₂ 1 w / 2 - vMinusBranch (1 / 4) δ₂ 1 w := by
    simp only [vPlusBranch_apply, vMinusBranch_apply]; linarith
  have hc_gt : (3 / 20 : ℝ) < cStar (1 / 4) (1 / 10) (1 / 2) δ₂ 1 w := by
    rw [cStar_apply, fastFrontSpeed_apply]
    exact (by norm_num : (3 / 20 : ℝ) = (3 / 4) * (1 / 5)).trans_lt
      (mul_lt_mul'' (Real.lt_sqrt_of_sq_lt (by linarith)) hv_diff (by norm_num) (by norm_num))
  have hr_gt : (11 / 10 : ℝ) < Real.sqrt (1 / (2 * D)) :=
    Real.lt_sqrt_of_sq_lt (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hβ_gt : (1 / 2 : ℝ) < vBarDecayRate (1 / 4) (1 / 10) (1 / 2) δ₂ 1 w := by
    rw [vBarDecayRate_apply, lt_min_iff]; exact ⟨by nlinarith, by nlinarith⟩
  have hsmall : δ₂ < (1 / 2) * cStar (1 / 4) (1 / 10) (1 / 2) δ₂ 1 w *
      vBarDecayRate (1 / 4) (1 / 10) (1 / 2) δ₂ 1 w / (648 * D) := by
    rw [lt_div_iff₀ (by linarith)]
    have hprod := (by norm_num : (3 / 40 : ℝ) = (3 / 20) * (1 / 2)).trans_lt
      (mul_lt_mul'' hc_gt hβ_gt (by norm_num) (by norm_num))
    norm_num [δ₂] at *; linarith
  exact ⟨hben, by norm_num [δ₂], by linarith,
    lambdaC2Asymp_neg_of_small_delta2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      one_pos (by norm_num) (by norm_num) (by norm_num [δ₂]) hsharp hnogap (by linarith) hsmall⟩

/-- Bundled witness theorem exhibiting concrete intended-domain parameter realizations across
all four stability/instability scenarios: malignant gap unstable, malignant no-gap (`δ₂ = 0`)
stable, benign (`δ₂ > 0, c_* > 0`) unstable, and benign (`δ₂ > 0, c_* > 0`) stable. -/
theorem all_regimes_stability_witnesses :
    (IsMalignantGapRegime (1 / 4) 5 (1 / 10) 1 ∧
      0 < lambdaC2Asymp (1 / 4) (1 / 10) 5 (1 / 10) 70 1 (1 / 100)) ∧
    (IsMalignantNoGapRegime (1 / 4) (3 / 2) 0 1 ∧
      lambdaC2Asymp (1 / 4) (1 / 10) (3 / 2) 0 70 1 (1 / 100) < 0) ∧
    (IsBenignRegime (1 / 4) (1 / 100) (1 / 10) 1 ∧ (0 : ℝ) < 1 / 10 ∧
      0 < cStar (1 / 4) (1 / 10) (1 / 100) (1 / 10) 1 (wStar (1 / 4) (1 / 10) 1) ∧
      0 < lambdaC2Asymp (1 / 4) (1 / 10) (1 / 100) (1 / 10) 70 1 (1 / 100)) ∧
    (IsBenignRegime (1 / 4) (1 / 2) (1 / 10000) 1 ∧ (0 : ℝ) < 1 / 10000 ∧
      0 < cStar (1 / 4) (1 / 10) (1 / 2) (1 / 10000) 1 (wStar (1 / 4) (1 / 10000) 1) ∧
      lambdaC2Asymp (1 / 4) (1 / 10) (1 / 2) (1 / 10000) 70 1 (1 / 100) < 0) :=
  ⟨⟨malignantGap_unstable_witness.1, malignantGap_unstable_witness.2.2⟩,
   ⟨malignantNoGap_zero_acid_stable_witness.1, malignantNoGap_zero_acid_stable_witness.2.2⟩,
   benign_pos_acid_unstable_witness, benign_pos_acid_stable_witness⟩

end ConcreteRegimeWitnesses

end
end Papers.arxiv_2408_16172
