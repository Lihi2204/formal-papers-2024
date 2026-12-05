module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07842.Wavefunctions

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Formalization Notes 1–3: Uncertainty Bounds, Coupling Domain, and Envelope ODE

This module formalizes compiling counterexamples on canonical carriers (`SchwartzL2`,
$\mathcal{S}(\mathbb{R}, \mathbb{C})$, and $\mathbb{C}$/$\mathbb{R}$) together with sharp
repaired theorems for Errata 1–3 of `main.tex`
(`arXiv:2402.07842v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Uncertainty lower bound and forbidden interval**: refutation of the claimed universal bound
   $\Delta x\,\Delta p \ge \frac{\hbar\omega}{2\Omega}$ and forbidden interval
   $(\frac{\hbar}{2}, \frac{\hbar\omega}{2\Omega})$ via `realStdGaussian` and
   `chirpedStdGaussian c`, plus the sharp Heisenberg and conditional Robertson–Schrödinger repair.
2. **Standing condition $\mu < \omega$ vs. $|\mu| < \omega$**: counterexamples at $\mu = -\omega$
   and $\mu < -\omega$, with the sharp necessity-and-sufficiency repair $|\mu| < \omega$ using
   `charParam` from `Wavefunctions`.
3. **Envelope differential identity**: missing factor $2$ in the $\xi'$ coefficient and missing
   $\mu$ in $i\hbar m\mu(4\rho x^2 - 1)\xi$, with exact differential and Schwartz-state repair
   via `repairedEnvelopeODE_general`.

## Main declarations

- `Papers.arxiv_2402_07842.chirpedStdGaussian`, `Papers.arxiv_2402_07842.realStdGaussian`:
  normalized chirped and real standard Gaussian Schwartz states.
- `Papers.arxiv_2402_07842.erratum1_counterexample_realStdGaussian`,
  `Papers.arxiv_2402_07842.erratum1_counterexample_chirped_forbidden_interval`,
  `Papers.arxiv_2402_07842.erratum1_repair_heisenberg_and_conditional_bound`: refutations and
  sharp repair for Erratum 1.
- `Papers.arxiv_2402_07842.charPolyEq6`, `Papers.arxiv_2402_07842.erratum2_counterexamples`,
  `Papers.arxiv_2402_07842.erratum2_repair_abs_lt`: refutations and sharp $|\mu| < \omega$
  repair for Erratum 2.
- `Papers.arxiv_2402_07842.paperEq5LHS`, `Papers.arxiv_2402_07842.trueEq5LHS`,
  `Papers.arxiv_2402_07842.erratum3_repair_identity`,
  `Papers.arxiv_2402_07842.erratum3_counterexample`: refutation and exact repair for Erratum 3.

## Source correspondence

- `main.tex` (`arXiv:2402.07842v1`):
  - Abstract L16 & Eqs. (30)–(31) / prose (`main.tex` L147–153):
    `erratum1_counterexample_realStdGaussian`, `erratum1_counterexample_chirped_forbidden_interval`
  - Standing condition $\mu < \omega$ (`main.tex` L16, L56, L58) & Eq. (6) (`main.tex` L48):
    `charPolyEq6`, `erratum2_counterexamples`, `erratum2_repair_abs_lt`
  - Eq. (5) (`\label{shro2}`, `main.tex` L43–44):
    `paperEq5LHS`, `trueEq5LHS`, `erratum3_repair_identity`, `erratum3_counterexample`

## Formalization Notes

- Refutes the claimed universal bound $\Delta x\,\Delta p \ge \frac{\hbar\omega}{2\Omega}$ and
  forbidden interval $(\frac{\hbar}{2}, \frac{\hbar\omega}{2\Omega})$ (`main.tex` L16, L147–153),
  the one-sided condition $\mu < \omega$ (`main.tex` L16, L56, L58), and the missing factors $2$
  and $\mu$ in Eq. (5) (`\label{shro2}`, `main.tex` L43–44), with sharp repairs in each case.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### Common Calculus and Parameter Helpers -/

private lemma hasDerivAt_cexp_neg_mul_sq (ρ : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-ρ * (y : ℂ) ^ 2))
      (-2 * ρ * (x : ℂ) * Complex.exp (-ρ * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ -ρ * (y : ℂ) ^ 2) (-2 * ρ * (x : ℂ)) x := by
    convert ((h1.pow 2).const_mul (-ρ)) using 1; ring
  convert h2.cexp using 1; ring

private lemma effFreq_lt_omega {ω μ : ℝ} (hμ : |μ| < ω) (hμ0 : μ ≠ 0) :
    effFreq ω μ < ω := by
  rw [effFreq_def, Real.sqrt_lt' (omega_pos_of_abs_lt hμ)]
  nlinarith [sq_pos_iff.mpr hμ0]

/-! ### Erratum 1: Universal Lower Bound and Forbidden Interval -/

/-- Normalized chirped standard Gaussian Schwartz state
$g_c(x) = \pi^{-1/4} \exp\bigl(-(\tfrac{1}{2} - ic) x^2\bigr)$. -/
def chirpedStdGaussian (c : ℝ) : 𝓢(ℝ, ℂ) :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ) - (c : ℂ) * Complex.I) (by simp)

/-- Definitional expansion of `chirpedStdGaussian`. -/
lemma chirpedStdGaussian_def (c : ℝ) :
    chirpedStdGaussian c =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
        SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ) - (c : ℂ) * Complex.I) (by simp) :=
  chirpedStdGaussian.eq_1 c

/-- Pointwise evaluation of `chirpedStdGaussian c`. -/
@[simp]
lemma chirpedStdGaussian_apply (c : ℝ) (x : ℝ) :
    chirpedStdGaussian c x =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((1 / 2 : ℂ) - (c : ℂ) * Complex.I) * (x : ℂ) ^ 2) := by
  rw [chirpedStdGaussian_def, smul_apply, SchwartzMap.gaussian_apply, smul_eq_mul,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]

/-- Standard real normalized Gaussian Schwartz state $g(x) = \pi^{-1/4} e^{-x^2/2}$. -/
def realStdGaussian : 𝓢(ℝ, ℂ) := chirpedStdGaussian 0

/-- Definitional expansion of `realStdGaussian`. -/
lemma realStdGaussian_def : realStdGaussian = chirpedStdGaussian 0 :=
  realStdGaussian.eq_1

/-- Pointwise evaluation of `realStdGaussian`. -/
@[simp]
lemma realStdGaussian_apply (x : ℝ) :
    realStdGaussian x =
      ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) := by
  rw [realStdGaussian_def, chirpedStdGaussian_apply]; simp

private lemma norm_chirpedStdGaussian_apply (c x : ℝ) :
    ‖chirpedStdGaussian c x‖ ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2)) := by
  rw [chirpedStdGaussian_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), Complex.norm_exp, mul_pow]
  have hre : (-((1 / 2 : ℂ) - (c : ℂ) * Complex.I) * (x : ℂ) ^ 2).re = -(x ^ 2 / 2) := by
    simp [← Complex.ofReal_pow]; ring
  have hp : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  rw [hre, sq (Real.exp _), ← Real.exp_add, hp,
    show -(x ^ 2 / 2) + -(x ^ 2 / 2) = -(x ^ 2) by ring]

/-- Every chirped Gaussian `chirpedStdGaussian c` has unit $L^2$-norm and is normalized. -/
lemma isNormalizedState_chirpedStdGaussian (c : ℝ) :
    ‖toSchwartzL2 (chirpedStdGaussian c)‖ ^ 2 = 1 ∧
      QuantumInformation.IsNormalizedState (toSchwartzL2 (chirpedStdGaussian c)) := by
  have hsq : ‖toSchwartzL2 (chirpedStdGaussian c)‖ ^ 2 = 1 := by
    rw [norm_sq_toSchwartzL2]
    simp_rw [norm_chirpedStdGaussian_apply, integral_const_mul,
      show (fun x : ℝ ↦ Real.exp (-(x ^ 2))) = fun x : ℝ ↦ Real.exp (-1 * x ^ 2) by
        ext x; congr 1; ring, integral_gaussian]
    rw [div_one, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  refine ⟨hsq, ?_⟩
  rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

/-- Momentum action on `chirpedStdGaussian c`:
$\hat{p}\,g_c = (2\hbar c + i\hbar)\,\hat{x}\,g_c$. -/
lemma pOp_chirpedStdGaussian (ħ c : ℝ) :
    pOp ħ (chirpedStdGaussian c) =
      (((2 * ħ * c : ℝ) : ℂ) + Complex.I * (ħ : ℂ)) • xOp (chirpedStdGaussian c) := by
  ext x
  have hfn : ⇑(chirpedStdGaussian c) = fun y : ℝ ↦ ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (-((1 / 2 : ℂ) - (c : ℂ) * Complex.I) * (y : ℂ) ^ 2) :=
    funext (chirpedStdGaussian_apply c)
  have hd : deriv (chirpedStdGaussian c) x =
      (-2 * ((1 / 2 : ℂ) - (c : ℂ) * Complex.I)) *
        ((x : ℂ) * ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((1 / 2 : ℂ) - (c : ℂ) * Complex.I) * (x : ℂ) ^ 2)) := by
    rw [hfn, deriv_const_mul_field']
    dsimp only
    rw [(hasDerivAt_cexp_neg_mul_sq ((1 / 2 : ℂ) - (c : ℂ) * Complex.I) x).deriv]
    ring
  rw [pOp_apply_apply, smul_apply, xOp_apply_apply, smul_eq_mul, hd, chirpedStdGaussian_apply]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma inner_chirpedStdGaussian_xOp (c : ℝ) :
    ⟪toSchwartzL2 (chirpedStdGaussian c), toSchwartzL2 (xOp (chirpedStdGaussian c))⟫_ℂ = 0 := by
  rw [inner_toSchwartzL2]
  have hpt : ∀ x : ℝ,
      starRingEnd ℂ (chirpedStdGaussian c x) * xOp (chirpedStdGaussian c) x =
        ((x * ‖chirpedStdGaussian c x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [xOp_apply_apply, ← mul_assoc, mul_comm (starRingEnd ℂ (chirpedStdGaussian c x)) (x : ℂ),
      mul_assoc, mul_comm (starRingEnd ℂ (chirpedStdGaussian c x)) (chirpedStdGaussian c x),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hint : ∫ x : ℝ, ((x * ‖chirpedStdGaussian c x‖ ^ 2 : ℝ) : ℂ) =
      ((∫ x : ℝ, x * ‖chirpedStdGaussian c x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  simp_rw [hpt]
  rw [hint]
  have hodd : ∀ x : ℝ, (-1 * x) * ‖chirpedStdGaussian c (-1 * x)‖ ^ 2 =
      -(x * ‖chirpedStdGaussian c x‖ ^ 2) := fun x ↦ by
    rw [norm_chirpedStdGaussian_apply, norm_chirpedStdGaussian_apply,
      show (-1 * x) ^ 2 = x ^ 2 by ring]
    ring
  have hneg := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ y * ‖chirpedStdGaussian c y‖ ^ 2) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  simp_rw [hodd, integral_neg] at hneg
  rw [show ∫ x : ℝ, x * ‖chirpedStdGaussian c x‖ ^ 2 = 0 by linarith, Complex.ofReal_zero]

private lemma norm_sq_xOp_chirpedStdGaussian (c : ℝ) :
    ‖toSchwartzL2 (xOp (chirpedStdGaussian c))‖ ^ 2 = 1 / 2 := by
  have h0 : ‖toSchwartzL2 (xOp realStdGaussian)‖ ^ 2 = 1 / 2 := by
    have hp : pOp 1 realStdGaussian = Complex.I • xOp realStdGaussian := by
      rw [realStdGaussian_def, pOp_chirpedStdGaussian]; simp
    have hcomm := congrArg (⟪toSchwartzL2 realStdGaussian, ·⟫_ℂ)
      (commutatorOp_xOp_pOp 1 realStdGaussian)
    simp only [QuantumInformation.commutatorOp_apply, schwartzEnd_apply,
      ContinuousLinearMap.coe_coe, inner_sub_right] at hcomm
    have hA := inner_xOp_toSchwartzL2 realStdGaussian (pOp 1 realStdGaussian)
    have hB := inner_pOp_toSchwartzL2 1 realStdGaussian (xOp realStdGaussian)
    have hnorm0 : ‖toSchwartzL2 realStdGaussian‖ ^ 2 = 1 := by
      rw [realStdGaussian_def]; exact (isNormalizedState_chirpedStdGaussian 0).1
    rw [hA, hB, hp, toSchwartzL2_smul, inner_smul_right, inner_smul_left, Complex.conj_I,
      inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, hnorm0] at hcomm
    simp only [RCLike.ofReal_one, Complex.ofReal_one, one_mul, mul_one] at hcomm
    rw [← RCLike.ofReal_inj (K := ℂ)]
    have hc : RCLike.ofReal (K := ℂ) (1 / 2 : ℝ) = (1 / 2 : ℂ) := by simp
    rw [hc]
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hcomm / 2
  rw [norm_sq_toSchwartzL2]
  have hpt : ∀ x : ℝ, ‖xOp (chirpedStdGaussian c) x‖ ^ 2 = ‖xOp realStdGaussian x‖ ^ 2 :=
    fun x ↦ by
      rw [xOp_apply_apply, xOp_apply_apply, norm_mul, norm_mul, mul_pow, mul_pow,
        norm_chirpedStdGaussian_apply, realStdGaussian_def, norm_chirpedStdGaussian_apply]
  simp_rw [hpt, ← norm_sq_toSchwartzL2]
  exact h0

/-- Moments and uncertainty product of `chirpedStdGaussian c` for any $c \in \mathbb{R}$ and
$0 \le \hbar$: $\langle \hat{x} \rangle = 0$, $\langle \hat{p} \rangle = 0$,
$\mathrm{Var}(\hat{x}) = \frac{1}{2}$, $\mathrm{Var}(\hat{p}) = \hbar^2(\frac{1}{2} + 2c^2)$,
$\mathrm{Cov}(\hat{x}, \hat{p}) = \hbar c$, and
$\Delta x\,\Delta p = \frac{\hbar}{2}\sqrt{1 + 4c^2}$. -/
lemma chirpedStdGaussian_moments {ħ : ℝ} (hħ : 0 ≤ ħ) (c : ℝ) :
    QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (chirpedStdGaussian c)) = 0 ∧
      QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 (chirpedStdGaussian c)) = 0 ∧
        QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
            (toSchwartzL2 (chirpedStdGaussian c)) = 1 / 2 ∧
          QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
              (toSchwartzL2 (chirpedStdGaussian c)) = ħ ^ 2 * (1 / 2 + 2 * c ^ 2) ∧
            QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
                (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 (chirpedStdGaussian c)) = ħ * c ∧
              QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
                  (toSchwartzL2 (chirpedStdGaussian c)) *
                QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
                  (toSchwartzL2 (chirpedStdGaussian c)) =
                (ħ / 2) * Real.sqrt (1 + 4 * c ^ 2) := by
  have hex : QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
      (toSchwartzL2 (chirpedStdGaussian c)) = 0 := by
    rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
      inner_chirpedStdGaussian_xOp, Complex.zero_re]
  have hep : QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
      (toSchwartzL2 (chirpedStdGaussian c)) = 0 := by
    rw [QuantumInformation.expectationValue_apply, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
      pOp_chirpedStdGaussian, toSchwartzL2_smul, inner_smul_right,
      inner_chirpedStdGaussian_xOp, mul_zero, Complex.zero_re]
  have hvx : QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
      (toSchwartzL2 (chirpedStdGaussian c)) = 1 / 2 := by
    rw [QuantumInformation.variance_apply, QuantumInformation.deviationOp_apply, hex,
      Complex.ofReal_zero, zero_smul, sub_zero, schwartzEnd_apply, ContinuousLinearMap.coe_coe]
    exact norm_sq_xOp_chirpedStdGaussian c
  have hvp : QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
      (toSchwartzL2 (chirpedStdGaussian c)) = ħ ^ 2 * (1 / 2 + 2 * c ^ 2) := by
    rw [QuantumInformation.variance_apply, QuantumInformation.deviationOp_apply, hep,
      Complex.ofReal_zero, zero_smul, sub_zero, schwartzEnd_apply, ContinuousLinearMap.coe_coe,
      pOp_chirpedStdGaussian, toSchwartzL2_smul, norm_smul, mul_pow,
      norm_sq_xOp_chirpedStdGaussian]
    have hnorm : ‖(((2 * ħ * c : ℝ) : ℂ) + Complex.I * (ħ : ℂ))‖ ^ 2 =
        (2 * ħ * c) ^ 2 + ħ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    rw [hnorm]; ring
  have hcov : QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
      (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 (chirpedStdGaussian c)) = ħ * c := by
    rw [QuantumInformation.covariance_apply, hex, hep, mul_zero, sub_zero,
      QuantumInformation.expectationValue_apply, QuantumInformation.anticommutatorOp_apply,
      schwartzEnd_apply, schwartzEnd_apply, schwartzEnd_apply, schwartzEnd_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, inner_add_right]
    have hA := inner_xOp_toSchwartzL2 (chirpedStdGaussian c) (pOp ħ (chirpedStdGaussian c))
    have hB := inner_pOp_toSchwartzL2 ħ (chirpedStdGaussian c) (xOp (chirpedStdGaussian c))
    rw [hA, hB, pOp_chirpedStdGaussian, toSchwartzL2_smul, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, norm_sq_xOp_chirpedStdGaussian]
    simp; ring
  have hstd : QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 (chirpedStdGaussian c)) *
      QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 (chirpedStdGaussian c)) = (ħ / 2) * Real.sqrt (1 + 4 * c ^ 2) := by
    rw [← QuantumInformation.sqrt_variance, ← QuantumInformation.sqrt_variance, hvx, hvp,
      ← Real.sqrt_mul (by norm_num),
      show (1 / 2 : ℝ) * (ħ ^ 2 * (1 / 2 + 2 * c ^ 2)) = (ħ / 2) ^ 2 * (1 + 4 * c ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  exact ⟨hex, hep, hvx, hvp, hcov, hstd⟩

/-- **Erratum 1 counterexample**: for $\hbar > 0$, $|\mu| < \omega$, $\mu \ne 0$,
`realStdGaussian` is normalized with $\mathrm{Var}(\hat{x}) = \frac{1}{2}$,
$\mathrm{Var}(\hat{p}) = \frac{\hbar^2}{2}$, $\mathrm{Cov}(\hat{x}, \hat{p}) = 0$, and
$\Delta x\,\Delta p = \frac{\hbar}{2} < \frac{\hbar\omega}{2\Omega}$; at
$(\omega=2, \mu=1, \hbar=1)$ this refutes the claimed universal lower bound. -/
theorem erratum1_counterexample_realStdGaussian {ω μ ħ : ℝ}
    (hħ : 0 < ħ) (hμ : |μ| < ω) (hμ0 : μ ≠ 0) :
    QuantumInformation.IsNormalizedState (toSchwartzL2 realStdGaussian) ∧
      QuantumInformation.expectationValue (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 realStdGaussian) = 0 ∧
      QuantumInformation.expectationValue (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 realStdGaussian) = 0 ∧
      QuantumInformation.variance (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 realStdGaussian) = 1 / 2 ∧
      QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 realStdGaussian) = ħ ^ 2 / 2 ∧
      QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
          (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 realStdGaussian) = 0 ∧
      QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 realStdGaussian) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 realStdGaussian) = ħ / 2 ∧
      QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 realStdGaussian) *
        QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
          (toSchwartzL2 realStdGaussian) < ħ * ω / (2 * effFreq ω μ) ∧
      ¬ (∀ f : 𝓢(ℝ, ℂ), QuantumInformation.IsNormalizedState (toSchwartzL2 f) →
          (1 : ℝ) * 2 / (2 * effFreq 2 1) ≤
            QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
              QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 f)) := by
  have hm := chirpedStdGaussian_moments hħ.le 0
  have hn := (isNormalizedState_chirpedStdGaussian 0).2
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hlt : effFreq ω μ < ω := effFreq_lt_omega hμ hμ0
  have hprod : QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
        (toSchwartzL2 realStdGaussian) *
      QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap)
        (toSchwartzL2 realStdGaussian) = ħ / 2 := by
    rw [realStdGaussian_def, hm.2.2.2.2.2]; norm_num
  have hnot : ¬ (∀ f : 𝓢(ℝ, ℂ), QuantumInformation.IsNormalizedState (toSchwartzL2 f) →
      (1 : ℝ) * 2 / (2 * effFreq 2 1) ≤
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
          QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 f)) := by
    intro h
    have h1 := (chirpedStdGaussian_moments (ħ := 1) zero_le_one 0).2.2.2.2.2
    have h2 : effFreq 2 1 < 2 := effFreq_lt_omega (by norm_num) one_ne_zero
    have hΩ2 : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
    have hspec := h realStdGaussian (by rwa [realStdGaussian_def])
    rw [realStdGaussian_def, h1] at hspec
    norm_num at hspec
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at hspec
    nlinarith
  rw [realStdGaussian_def]
  refine ⟨hn, hm.1, hm.2.1, hm.2.2.1, by rw [hm.2.2.2.1]; ring, by rw [hm.2.2.2.2.1]; ring,
    by simpa [realStdGaussian_def] using hprod, ?_, hnot⟩
  rw [hm.2.2.2.2.2, show (ħ / 2 : ℝ) * Real.sqrt (1 + 4 * (0 : ℝ) ^ 2) = ħ / 2 by norm_num,
    div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- **Erratum 1 forbidden-interval counterexample**: `chirpedStdGaussian (1 / 8)` lies strictly
inside $(\frac{1}{2}, \frac{1}{\sqrt{3}})$ for $(\omega=2,\mu=1,\hbar=1)$, and more generally
every $r \in (\frac{\hbar}{2}, \frac{\hbar\omega}{2\Omega})$ is realized by a normalized
Schwartz state. -/
theorem erratum1_counterexample_chirped_forbidden_interval :
    (QuantumInformation.IsNormalizedState (toSchwartzL2 (chirpedStdGaussian (1 / 8))) ∧
      (1 : ℝ) / 2 <
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
            (toSchwartzL2 (chirpedStdGaussian (1 / 8))) *
          QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap)
            (toSchwartzL2 (chirpedStdGaussian (1 / 8))) ∧
      QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap)
          (toSchwartzL2 (chirpedStdGaussian (1 / 8))) *
        QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap)
          (toSchwartzL2 (chirpedStdGaussian (1 / 8))) <
        (1 : ℝ) * 2 / (2 * effFreq 2 1)) ∧
    (∀ {ω μ ħ r : ℝ}, 0 < ħ → |μ| < ω → ħ / 2 < r → r < ħ * ω / (2 * effFreq ω μ) →
      ∃ f : 𝓢(ℝ, ℂ), QuantumInformation.IsNormalizedState (toSchwartzL2 f) ∧
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
          QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) = r) := by
  constructor
  · have hprod := (chirpedStdGaussian_moments (ħ := 1) zero_le_one (1 / 8)).2.2.2.2.2
    have hlow : (1 : ℝ) / 2 < (1 / 2) * Real.sqrt (1 + 4 * (1 / 8 : ℝ) ^ 2) := by
      have h1 : (1 : ℝ) < Real.sqrt (1 + 4 * (1 / 8 : ℝ) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hup : (1 / 2 : ℝ) * Real.sqrt (1 + 4 * (1 / 8 : ℝ) ^ 2) <
        (1 : ℝ) * 2 / (2 * effFreq 2 1) := by
      have hΩ : 0 < effFreq 2 1 := effFreq_pos (by norm_num)
      have hΩsq : effFreq 2 1 ^ 2 = 3 := by rw [effFreq_sq (by norm_num)]; norm_num
      have hsqrt_sq : Real.sqrt (1 + 4 * (1 / 8 : ℝ) ^ 2) ^ 2 = 17 / 16 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hsq : ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * (1 / 8 : ℝ) ^ 2)) ^ 2 <
          ((1 : ℝ) * 2 / (2 * effFreq 2 1)) ^ 2 := by
        rw [mul_pow, hsqrt_sq]
        simp only [div_pow, mul_pow, hΩsq]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    refine ⟨(isNormalizedState_chirpedStdGaussian (1 / 8)).2, ?_, ?_⟩ <;> rwa [hprod]
  · intro ω μ ħ r hħ _ hlow _
    have hratio : 1 < 2 * r / ħ := by rw [one_lt_div hħ]; linarith
    let c : ℝ := Real.sqrt (((2 * r / ħ) ^ 2 - 1) / 4)
    refine ⟨chirpedStdGaussian c, (isNormalizedState_chirpedStdGaussian c).2, ?_⟩
    rw [(chirpedStdGaussian_moments hħ.le c).2.2.2.2.2,
      show c ^ 2 = ((2 * r / ħ) ^ 2 - 1) / 4 from Real.sq_sqrt (by nlinarith),
      show 1 + 4 * (((2 * r / ħ) ^ 2 - 1) / 4) = (2 * r / ħ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have hħne : ħ ≠ 0 := hħ.ne'
    field_simp [hħne]

/-- **Erratum 1 sharp repair**: unconditionally $\Delta x\,\Delta p \ge \hbar / 2$ for
$0 \le \hbar$, while $\Delta x\,\Delta p \ge \frac{\hbar\omega}{2\Omega}$ holds conditionally
when $\frac{\hbar|\mu|}{2\Omega} \le |\mathrm{Cov}_\psi(\hat{x}, \hat{p})|$. -/
theorem erratum1_repair_heisenberg_and_conditional_bound {ω μ ħ : ℝ}
    (hħ : 0 ≤ ħ) (hμ : |μ| < ω) {f : 𝓢(ℝ, ℂ)}
    (hf : QuantumInformation.IsNormalizedState (toSchwartzL2 f)) :
    ħ / 2 ≤
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
          QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) ∧
      (ħ * |μ| / (2 * effFreq ω μ) ≤
          |QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
            (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f)| →
        ħ * ω / (2 * effFreq ω μ) ≤
          QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
            QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f)) := by
  constructor
  · have h := heisenberg_xOp_pOp (ħ := ħ) hf
    rwa [abs_of_nonneg hħ] at h
  · intro hcov
    have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
    have hΩsq : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := effFreq_sq hμ
    have hrs := robertson_schrodinger_xOp_pOp (ħ := ħ) hf
    have hcov_sq : (ħ * |μ| / (2 * effFreq ω μ)) ^ 2 ≤
        QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
          (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) ^ 2 := by
      rw [← sq_abs (QuantumInformation.covariance _ _ _)]
      exact pow_le_pow_left₀ (by positivity) hcov 2
    have hlhs : (ħ * ω / (2 * effFreq ω μ)) ^ 2 =
        (ħ * |μ| / (2 * effFreq ω μ)) ^ 2 + ħ ^ 2 / 4 := by
      have hΩne : effFreq ω μ ≠ 0 := hΩ.ne'
      have hμsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
      field_simp [hΩne]; rw [hμsq, hΩsq]; ring
    have hvar : (ħ * ω / (2 * effFreq ω μ)) ^ 2 ≤
        (QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
          QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f)) ^ 2 := by
      rw [mul_pow, QuantumInformation.stdDev_sq, QuantumInformation.stdDev_sq]; linarith
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num)
      (mul_nonneg (QuantumInformation.stdDev_nonneg _ _) (QuantumInformation.stdDev_nonneg _ _))
      hvar

/-! ### Erratum 2: Standing Condition $\mu < \omega$ vs. $|\mu| < \omega$ -/

/-- Characteristic quadratic condition $4\hbar^2\rho^2 - 4i\hbar\mu m\rho - m^2\omega^2 = 0$ for
the Gaussian ansatz exponent $\rho$. -/
def charPolyEq6 (m ω μ ħ : ℝ) (ρ : ℂ) : Prop :=
  4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
    (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0

/-- Definitional expansion of `charPolyEq6`. -/
lemma charPolyEq6_def (m ω μ ħ : ℝ) (ρ : ℂ) :
    charPolyEq6 m ω μ ħ ρ ↔
      4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
        (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 = 0 :=
  Iff.rfl

private lemma charPolyEq6_iff_sq (m ω μ ħ : ℝ) (ρ : ℂ) :
    charPolyEq6 m ω μ ħ ρ ↔
      (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 =
        (m : ℂ) ^ 2 * ((ω : ℂ) ^ 2 - (μ : ℂ) ^ 2) := by
  rw [charPolyEq6_def]
  have hid : 4 * (ħ : ℂ) ^ 2 * ρ ^ 2 - 4 * Complex.I * (ħ : ℂ) * (μ : ℂ) * (m : ℂ) * ρ -
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 =
      (2 * (ħ : ℂ) * ρ - Complex.I * (m : ℂ) * (μ : ℂ)) ^ 2 -
        (m : ℂ) ^ 2 * ((ω : ℂ) ^ 2 - (μ : ℂ) ^ 2) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hid, sub_eq_zero]

private lemma not_integrable_exp_neg_of_re_nonpos {ρ : ℂ} (hρ : ρ.re ≤ 0) :
    ¬ Integrable (fun x : ℝ ↦ ‖Complex.exp (-ρ * (x : ℂ) ^ 2)‖ ^ 2) := by
  have hpt : (fun x : ℝ ↦ ‖Complex.exp (-ρ * (x : ℂ) ^ 2)‖ ^ 2) =
      fun x : ℝ ↦ Real.exp (-(2 * ρ.re) * x ^ 2) := by
    ext x
    rw [norm_cexp_neg_mul_sq, sq (Real.exp _), ← Real.exp_add]
    congr 1; ring
  rw [hpt, integrable_exp_neg_mul_sq_iff]; linarith

/-- **Erratum 2 counterexamples**: at $(m=1, \omega=2, \mu=-2, \hbar=1)$ and
$(m=1, \omega=2, \mu=-3, \hbar=1)$ (both satisfying $\mu < \omega$), every root $\rho$ of
`charPolyEq6` has $\mathrm{Re}\,\rho = 0$ and fails $L^2$-integrability of $e^{-\rho x^2}$. -/
theorem erratum2_counterexamples :
    ((-2 : ℝ) < 2 ∧ ∀ ρ : ℂ, charPolyEq6 1 2 (-2) 1 ρ →
      ρ = -Complex.I ∧ ¬ 0 < ρ.re ∧
        ¬ Integrable (fun x : ℝ ↦ ‖Complex.exp (-ρ * (x : ℂ) ^ 2)‖ ^ 2)) ∧
    ((-3 : ℝ) < 2 ∧ ∀ ρ : ℂ, charPolyEq6 1 2 (-3) 1 ρ →
      ρ.re = 0 ∧ ¬ 0 < ρ.re ∧
        ¬ Integrable (fun x : ℝ ↦ ‖Complex.exp (-ρ * (x : ℂ) ^ 2)‖ ^ 2)) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · intro ρ hρ
    rw [charPolyEq6_iff_sq] at hρ
    have hsq : (2 * ρ + Complex.I * 2) ^ 2 = 0 := by
      convert hρ using 1 <;> norm_num
    have hval : ρ = -Complex.I := by
      linear_combination (sq_eq_zero_iff.mp hsq) / 2
    have hre : ρ.re = 0 := by rw [hval]; simp
    exact ⟨hval, by linarith, not_integrable_exp_neg_of_re_nonpos hre.le⟩
  · intro ρ hρ
    rw [charPolyEq6_def] at hρ
    have hre : ρ.re = 0 :=
      re_eq_zero_of_quadratic_of_omega_sq_le (m := 1) (ω := 2) (μ := -3) (ħ := 1)
        one_ne_zero (by norm_num) hρ
    exact ⟨hre, by linarith, not_integrable_exp_neg_of_re_nonpos hre.le⟩

/-- **Erratum 2 sharp repair**: for $m > 0$, $\hbar > 0$, and $0 \le \omega$, `charPolyEq6`
admits a root with $\mathrm{Re}\,\rho > 0$ iff $|\mu| < \omega$, witnessed by
`charParam m ω μ ħ` with square-integrable $e^{-\rho x^2}$. -/
theorem erratum2_repair_abs_lt {m ω μ ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hω : 0 ≤ ω) :
    ((∃ ρ : ℂ, charPolyEq6 m ω μ ħ ρ ∧ 0 < ρ.re) ↔ |μ| < ω) ∧
      (|μ| < ω →
        Integrable (fun x : ℝ ↦ ‖Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2)‖ ^ 2)) := by
  have hiff : (∃ ρ : ℂ, charPolyEq6 m ω μ ħ ρ ∧ 0 < ρ.re) ↔ |μ| < ω := by
    constructor
    · rintro ⟨ρ, hρ, hre⟩
      rw [charPolyEq6_def] at hρ
      by_contra hnot
      have hab : ω ≤ |μ| := le_of_not_gt hnot
      have hωμ : ω ^ 2 ≤ μ ^ 2 := by nlinarith [sq_abs μ, abs_nonneg μ]
      have hzero : ρ.re = 0 :=
        re_eq_zero_of_quadratic_of_omega_sq_le hħ.ne' hωμ hρ
      linarith
    · intro hμ
      refine ⟨charParam m ω μ ħ, ?_, charParam_re_pos hm hħ hμ⟩
      rw [charPolyEq6_def]
      exact charParam_quadratic hħ.ne' hμ.le
  refine ⟨hiff, fun hμ ↦ ?_⟩
  have hpt : (fun x : ℝ ↦ ‖Complex.exp (-charParam m ω μ ħ * (x : ℂ) ^ 2)‖ ^ 2) =
      fun x : ℝ ↦ Real.exp (-(2 * (charParam m ω μ ħ).re) * x ^ 2) := by
    ext x
    rw [norm_cexp_neg_mul_sq, sq (Real.exp _), ← Real.exp_add]
    congr 1; ring
  rw [hpt, integrable_exp_neg_mul_sq_iff]
  exact mul_pos two_pos (charParam_re_pos hm hħ hμ)

/-! ### Erratum 3: Missing Factor `2` and Missing `μ` in the Envelope Identity -/

/-- Unrepaired envelope differential operator from the paper's ansatz reduction, omitting a factor
of `2` in the $\xi'$ coefficient and omitting `μ` in the linear $\xi$ term. -/
def paperEq5LHS (m ω μ ħ : ℝ) (ρ : ℂ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2) * deriv (deriv ξ) x +
    (2 * (ħ : ℂ) ^ 2 * ρ - Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ)) * (x : ℂ) * deriv ξ x +
    (2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
      Complex.I * (ħ : ℂ) * (m : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * ξ x

/-- Definitional expansion of `paperEq5LHS`. -/
lemma paperEq5LHS_def (m ω μ ħ : ℝ) (ρ : ℂ) (ξ : ℝ → ℂ) (x : ℝ) :
    paperEq5LHS m ω μ ħ ρ ξ x =
      -((ħ : ℂ) ^ 2) * deriv (deriv ξ) x +
        (2 * (ħ : ℂ) ^ 2 * ρ - Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ)) * (x : ℂ) *
          deriv ξ x +
        (2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
          Complex.I * (ħ : ℂ) * (m : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
          (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * ξ x :=
  paperEq5LHS.eq_1 m ω μ ħ ρ ξ x

/-- Repaired envelope differential operator for $2m\hat{H}(e^{-\rho x^2}\xi(x))$. -/
def trueEq5LHS (m ω μ ħ : ℝ) (ρ : ℂ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -((ħ : ℂ) ^ 2) * deriv (deriv ξ) x +
    (4 * (ħ : ℂ) ^ 2 * ρ - 2 * Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ)) * (x : ℂ) * deriv ξ x +
    (2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
      Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
      (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * ξ x

/-- Definitional expansion of `trueEq5LHS`. -/
lemma trueEq5LHS_def (m ω μ ħ : ℝ) (ρ : ℂ) (ξ : ℝ → ℂ) (x : ℝ) :
    trueEq5LHS m ω μ ħ ρ ξ x =
      -((ħ : ℂ) ^ 2) * deriv (deriv ξ) x +
        (4 * (ħ : ℂ) ^ 2 * ρ - 2 * Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ)) * (x : ℂ) *
          deriv ξ x +
        (2 * (ħ : ℂ) ^ 2 * ρ * (1 - 2 * ρ * (x : ℂ) ^ 2) +
          Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (4 * ρ * (x : ℂ) ^ 2 - 1) +
          (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2) * ξ x :=
  trueEq5LHS.eq_1 m ω μ ħ ρ ξ x

/-- **Erratum 3 sharp repair**: exact differential identity for $\psi(y) = e^{-\rho y^2}\xi(y)$. -/
theorem erratum3_repair_identity {m : ℝ} (hm : m ≠ 0) (ω μ ħ : ℝ) (ρ : ℂ)
    {ξ : ℝ → ℂ} (hξ : Differentiable ℝ ξ) {x : ℝ} (hξ' : DifferentiableAt ℝ (deriv ξ) x) :
    let ψ : ℝ → ℂ := fun y ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y
    2 * (m : ℂ) * (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv ψ) x +
        ((1 / 2 : ℂ) * (m : ℂ) * (ω : ℂ) ^ 2) * (x : ℂ) ^ 2 * ψ x -
        (Complex.I * (ħ : ℂ) * (μ : ℂ) / 2) * (2 * (x : ℂ) * deriv ψ x + ψ x)) =
      Complex.exp (-ρ * (x : ℂ) ^ 2) * trueEq5LHS m ω μ ħ ρ ξ x := by
  intro ψ
  have hgen := repairedEnvelopeODE_general m ω μ ħ ρ hξ hξ'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [trueEq5LHS_def]
  calc
    2 * (m : ℂ) * (-((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv ψ) x +
        ((1 / 2 : ℂ) * (m : ℂ) * (ω : ℂ) ^ 2) * (x : ℂ) ^ 2 * ψ x -
        (Complex.I * (ħ : ℂ) * (μ : ℂ) / 2) * (2 * (x : ℂ) * deriv ψ x + ψ x))
      = -(ħ : ℂ) ^ 2 * deriv (deriv ψ) x + (m : ℂ) ^ 2 * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * ψ x -
          Complex.I * (ħ : ℂ) * (m : ℂ) * (μ : ℂ) * (2 * (x : ℂ) * deriv ψ x + ψ x) := by
        field_simp [hm_ne]
    _ = _ := by rw [hgen]; ring

/-- **Erratum 3 counterexample**: at $(m=1,\omega=3,\mu=2,\hbar=1)$,
$\rho = \mathrm{charParam}\,1\,3\,2\,1$, $f(y) = y\,e^{-\rho y^2}$, and $x = 1$,
`hamiltonianOp` matches `trueEq5LHS` while `paperEq5LHS` disagrees. -/
theorem erratum3_counterexample :
    let ρ : ℂ := charParam 1 3 2 1
    let hρ : 0 < ρ.re := charParam_re_pos (by norm_num) (by norm_num) (by norm_num)
    let f : 𝓢(ℝ, ℂ) := xOp (SchwartzMap.gaussian (V := ℝ) (b := ρ) hρ)
    let ξ : ℝ → ℂ := fun y : ℝ ↦ (y : ℂ)
    2 * (1 : ℂ) * hamiltonianOp 1 3 2 1 f 1 =
        Complex.exp (-ρ * (1 : ℂ) ^ 2) * trueEq5LHS 1 3 2 1 ρ ξ 1 ∧
      trueEq5LHS 1 3 2 1 ρ ξ 1 = 3 * (effFreq 3 2 : ℂ) ∧
      paperEq5LHS 1 3 2 1 ρ ξ 1 ≠ trueEq5LHS 1 3 2 1 ρ ξ 1 ∧
      2 * (1 : ℂ) * hamiltonianOp 1 3 2 1 f 1 ≠
        Complex.exp (-ρ * (1 : ℂ) ^ 2) * paperEq5LHS 1 3 2 1 ρ ξ 1 := by
  intro ρ hρ f ξ
  have hf_eq : ⇑f = fun y : ℝ ↦ Complex.exp (-ρ * (y : ℂ) ^ 2) * ξ y := by
    ext y
    simp only [f, xOp_apply_apply, SchwartzMap.gaussian_apply, Real.norm_eq_abs, ξ]
    rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    ring
  have hξ_diff : Differentiable ℝ ξ := Complex.ofRealCLM.differentiable
  have hderiv_ξ : deriv ξ = fun _ : ℝ ↦ (1 : ℂ) :=
    funext fun _ ↦ Complex.ofRealCLM.hasDerivAt.deriv
  have hid := erratum3_repair_identity (m := 1) one_ne_zero 3 2 1 ρ
    hξ_diff (x := 1) (by rw [hderiv_ξ]; exact differentiableAt_const _)
  have hham : 2 * (1 : ℂ) * hamiltonianOp 1 3 2 1 f 1 =
      Complex.exp (-ρ * (1 : ℂ) ^ 2) * trueEq5LHS 1 3 2 1 ρ ξ 1 := by
    dsimp only at hid
    rw [hamiltonianOp_apply_apply, hf_eq]
    exact hid
  have hderiv2_ξ : deriv (deriv ξ) 1 = 0 := by rw [hderiv_ξ]; simp
  have hρ_def : ρ = (1 / 2 : ℂ) * (Complex.I * 2 + (effFreq 3 2 : ℂ)) := by
    simp only [ρ, charParam_def]; norm_num
  have hΩsq : (effFreq 3 2 : ℂ) ^ 2 = 5 := by
    exact_mod_cast (show effFreq 3 2 ^ 2 = 5 by rw [effFreq_sq (by norm_num)]; norm_num)
  have htrue : trueEq5LHS 1 3 2 1 ρ ξ 1 = 3 * (effFreq 3 2 : ℂ) := by
    rw [trueEq5LHS_def, hderiv2_ξ, hderiv_ξ, hρ_def]
    dsimp only [ξ]; push_cast
    ring_nf; rw [hΩsq, Complex.I_sq]; ring
  have hneq : paperEq5LHS 1 3 2 1 ρ ξ 1 ≠ trueEq5LHS 1 3 2 1 ρ ξ 1 := by
    intro heq
    have hdiff : trueEq5LHS 1 3 2 1 ρ ξ 1 - paperEq5LHS 1 3 2 1 ρ ξ 1 = 0 := by
      rw [heq, sub_self]
    rw [trueEq5LHS_def, paperEq5LHS_def, hderiv2_ξ, hderiv_ξ, hρ_def] at hdiff
    dsimp only [ξ] at hdiff
    have him := congrArg Complex.im hdiff
    simp only [Complex.zero_im, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_im, Complex.neg_re] at him
    norm_num at him
    have hΩgt : 1 < effFreq 3 2 := by
      rw [effFreq_def]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  refine ⟨hham, htrue, hneq, ?_⟩
  rw [hham]
  intro heq
  exact hneq ((mul_left_cancel₀ (Complex.exp_ne_zero _) heq).symm)

end Papers.arxiv_2402_07842
