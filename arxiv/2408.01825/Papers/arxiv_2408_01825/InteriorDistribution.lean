module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.PoissonThinningLaw
public import Papers.arxiv_2408_01825.Process
public import Papers.arxiv_2408_01825.TelegraphLaw
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.Real

/-!
# Section 2 Interior Characteristic Function, Diagonal Decomposition, and Exact Joint Density

Formalization of the main distributional theorems of Section 2 of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* **Theorem 1 (`\label{thm:interiorchf}`, Eq. `\label{interiorchf}`)**: exact joint characteristic
  function `E[exp(i α X(t) + i β Y(t))]` of the planar random motion `(X(t), Y(t))` under
  `motionMeasure lam p t`, both in removable-singularity form `interiorChfFormula` and in explicit
  square-root quotient form when `A(α, β) ≠ 0` and `B(α, β) ≠ 0`.
* **Theorem 2 (`\label{thm:decomp}`, Eq. `\label{UVdecomposition}`)**: characteristic functions of
  `U(t)` and `V(t)` at frequencies `α + β` and `α - β`, factorization of the joint characteristic
  function, and the bundled representation `(X(t), Y(t)) = (U(t) + V(t), U(t) - V(t))` into
  independent telegraph processes with intensities `λ(1 - p)` and `λ p` and velocity `c / 2`.
* **Theorem 3**: exact interior probability density `interiorJointDensity` on
  `interiorDiamond (c * t)` (`|x| + |y| < c t`), its factorization into one-dimensional telegraph
  Bessel kernels, and the restricted pushforward law of `(X(t), Y(t))` on `|x| + |y| < c t`.
* **Hydrodynamic limit**: convergence of `interiorJointDensity` as
  `λ, c → +∞` with `λ / c² → 1` to the correlated bivariate Gaussian transition density
  `hydroGaussianDensity`, and decoupling into independent Brownian densities at `p = 1 / 2`.

## Main declarations

* `Papers.arxiv_2408_01825.integral_cexp_posX_posY`,
  `Papers.arxiv_2408_01825.integral_cexp_posX_posY_eq_div`: Theorem 1.
* `Papers.arxiv_2408_01825.charFun_telegraphU`,
  `Papers.arxiv_2408_01825.charFun_telegraphU_eq_div`,
  `Papers.arxiv_2408_01825.charFun_telegraphV`,
  `Papers.arxiv_2408_01825.charFun_telegraphV_eq_div`,
  `Papers.arxiv_2408_01825.charFun_pos_eq_mul_charFun_uv`,
  `Papers.arxiv_2408_01825.planarMotion_uv_decomposition`: Theorem 2.
* `Papers.arxiv_2408_01825.interiorJointDensity`,
  `Papers.arxiv_2408_01825.interiorJointDensity_def`,
  `Papers.arxiv_2408_01825.interiorJointDensity_eq_half_mul_telegraphKernel`,
  `Papers.arxiv_2408_01825.map_pos_restrict_interiorDiamond`: Theorem 3.
* `Papers.arxiv_2408_01825.tendsto_interiorJointDensity_hydrodynamic`,
  `Papers.arxiv_2408_01825.hydroGaussianDensity_eq_prod_at_half`: hydrodynamic transition
  density limit.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 2):
  - Theorem 1 (`\label{thm:interiorchf}`, Eq. `\label{interiorchf}`): `integral_cexp_posX_posY`,
    `integral_cexp_posX_posY_eq_div`.
  - Theorem 2 (`\label{thm:decomp}`, Eq. `\label{UVdecomposition}`): `charFun_telegraphU`,
    `charFun_telegraphV`, `charFun_pos_eq_mul_charFun_uv`, `planarMotion_uv_decomposition`.
  - Theorem 3: `interiorJointDensity`,
    `interiorJointDensity_eq_half_mul_telegraphKernel`, `map_pos_restrict_interiorDiamond`.
  - Hydrodynamic limit (`\label{hydrotransition}`, lines 221–222):
    `tendsto_interiorJointDensity_hydrodynamic`, `hydroGaussianDensity_eq_prod_at_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Auxiliary frequency-factor invariance and Theorem 1 -/

private lemma telegraphChfFactor_neg_second (mu z : ℂ) (t : ℝ) :
    telegraphChfFactor mu (-z) t = telegraphChfFactor mu z t := by
  simp only [telegraphChfFactor_def, neg_eq_zero, neg_mul, Complex.cosh_neg, Complex.sinh_neg,
    neg_div_neg_eq]

private lemma telegraphChfFactor_congr_sq (mu z₁ z₂ : ℂ) (hsq : z₁ ^ 2 = z₂ ^ 2) (t : ℝ) :
    telegraphChfFactor mu z₁ t = telegraphChfFactor mu z₂ t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · exact telegraphChfFactor_neg_second mu z₂ t

private lemma telegraphChfFactor_telegraphU_eq_charFreqB (lam p c alpha beta t : ℝ) :
    telegraphChfFactor ((lam * (1 - p) : ℝ) : ℂ)
        (Complex.sqrt (((lam * (1 - p) : ℝ) : ℂ) ^ 2 -
          (((alpha + beta : ℝ) : ℂ) * ((c / 2 : ℝ) : ℂ)) ^ 2)) t =
      telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t := by
  have hmu : ((lam * (1 - p) : ℝ) : ℂ) = (lam : ℂ) * (1 - p) := by push_cast; ring
  rw [hmu]
  refine telegraphChfFactor_congr_sq _ _ _ ?_ t
  rw [Complex.sq_sqrt, charFreqB_sq]
  push_cast
  ring

private lemma telegraphChfFactor_telegraphV_eq_charFreqA (lam p c alpha beta t : ℝ) :
    telegraphChfFactor ((lam * p : ℝ) : ℂ)
        (Complex.sqrt (((lam * p : ℝ) : ℂ) ^ 2 -
          (((alpha - beta : ℝ) : ℂ) * ((c / 2 : ℝ) : ℂ)) ^ 2)) t =
      telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t := by
  have hmu : ((lam * p : ℝ) : ℂ) = (lam : ℂ) * p := by push_cast; ring
  rw [hmu]
  refine telegraphChfFactor_congr_sq _ _ _ ?_ t
  rw [Complex.sq_sqrt, charFreqA_sq]
  push_cast
  ring

private lemma integral_cexp_eq_charFun (μ : Measure ℝ) (θ : ℝ) :
    (∫ u : ℝ, Complex.exp (Complex.I * (θ : ℂ) * u) ∂μ) = charFun μ θ := by
  rw [charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  congr 1
  push_cast
  ring

/-- **Theorem 1**: explicit characteristic function of `(X(t), Y(t))`
under `motionMeasure lam p t` in terms of `interiorChfFormula`. -/
theorem integral_cexp_posX_posY {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) (alpha beta : ℝ) :
    ∫ ω, Complex.exp (Complex.I * alpha * posX c t ω + Complex.I * beta * posY c t ω)
      ∂(motionMeasure lam p t) =
      interiorChfFormula lam p c alpha beta t := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamU : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  have _ : IsProbabilityMeasure (telegraphLaw (lam * (1 - p)) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlamU hc2 ht
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * ((alpha + beta : ℝ) : ℂ) * u)
  let f₂ : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * ((alpha - beta : ℝ) : ℂ) * v)
  have hf_prod_meas : Measurable fun q : ℝ × ℝ ↦ f₁ q.1 * f₂ q.2 := by
    dsimp only [f₁, f₂]
    fun_prop
  have hcomp :
      (fun ω : MotionSampleSpace ↦
        Complex.exp (Complex.I * alpha * posX c t ω + Complex.I * beta * posY c t ω)) =
      (fun q : ℝ × ℝ ↦ f₁ q.1 * f₂ q.2) ∘
        (fun ω : MotionSampleSpace ↦ (telegraphU c t ω, telegraphV c t ω)) := by
    ext ω
    dsimp only [f₁, f₂, Function.comp_apply]
    rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcomp]
  change ∫ ω, (fun q : ℝ × ℝ ↦ f₁ q.1 * f₂ q.2) (telegraphU c t ω, telegraphV c t ω)
      ∂(motionMeasure lam p t) =
    Complex.exp (-(lam : ℂ) * t) *
      telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
      telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t
  rw [← integral_map (measurable_telegraphU_and_V c t).aemeasurable
    hf_prod_meas.aestronglyMeasurable,
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht,
    MeasureTheory.integral_prod_mul f₁ f₂,
    integral_cexp_eq_charFun _ (alpha + beta),
    integral_cexp_eq_charFun _ (alpha - beta),
    charFun_telegraphLaw hlamU hc2 ht (alpha + beta),
    charFun_telegraphLaw hlamV hc2 ht (alpha - beta),
    telegraphChfFactor_telegraphU_eq_charFreqB,
    telegraphChfFactor_telegraphV_eq_charFreqA]
  have hexp :
      Complex.exp (-((lam * (1 - p) : ℝ) : ℂ) * t) * Complex.exp (-((lam * p : ℝ) : ℂ) * t) =
        Complex.exp (-(lam : ℂ) * t) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Complex.exp (-((lam * (1 - p) : ℝ) : ℂ) * t) *
        telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t) *
      (Complex.exp (-((lam * p : ℝ) : ℂ) * t) *
        telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t)
      = (Complex.exp (-((lam * (1 - p) : ℝ) : ℂ) * t) *
          Complex.exp (-((lam * p : ℝ) : ℂ) * t)) *
        telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
        telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t := by ring
    _ = Complex.exp (-(lam : ℂ) * t) *
        telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
        telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t := by
      rw [hexp]

/-- **Theorem 1 (`\label{interiorchf}`, quotient form)**: when `A(α, β) ≠ 0` and `B(α, β) ≠ 0`,
`E[exp(i α X(t) + i β Y(t))]` equals the explicit square-root quotient formula of Theorem 1. -/
theorem integral_cexp_posX_posY_eq_div {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) {alpha beta : ℝ}
    (hA : charFreqA lam p c alpha beta ≠ 0) (hB : charFreqB lam p c alpha beta ≠ 0) :
    ∫ ω, Complex.exp (Complex.I * alpha * posX c t ω + Complex.I * beta * posY c t ω)
      ∂(motionMeasure lam p t) =
      (Complex.exp (-(lam : ℂ) * t) / 4) *
        ((1 + (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (charFreqA lam p c alpha beta * t) +
          (1 - (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (-charFreqA lam p c alpha beta * t)) *
        ((1 + (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (charFreqB lam p c alpha beta * t) +
          (1 - (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (-charFreqB lam p c alpha beta * t)) :=
  (integral_cexp_posX_posY hlam hp0 hp1 hc ht alpha beta).trans
    (interiorChfFormula_eq_div hA hB t)

/-! ### 2. Characteristic functions of `U(t)` and `V(t)` and Theorem 2 -/

/-- Characteristic function of `U(t)` evaluated at `α + β` (Section 2, proof of
`\label{thm:decomp}`). -/
theorem charFun_telegraphU {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) (alpha beta : ℝ) :
    charFun ((motionMeasure lam p t).map (telegraphU c t)) (alpha + beta) =
      Complex.exp (-(lam : ℂ) * (1 - p) * t) *
        telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamU : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  rw [map_telegraphU_eq_telegraphLaw hlam hp0 hp1 hc ht,
    charFun_telegraphLaw hlamU hc2 ht (alpha + beta),
    telegraphChfFactor_telegraphU_eq_charFreqB]
  congr 2
  push_cast
  ring

/-- Quotient form of `charFun_telegraphU` when `B(α, β) ≠ 0` (Section 2, line 211). -/
theorem charFun_telegraphU_eq_div {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) {alpha beta : ℝ}
    (hB : charFreqB lam p c alpha beta ≠ 0) :
    charFun ((motionMeasure lam p t).map (telegraphU c t)) (alpha + beta) =
      (Complex.exp (-(lam : ℂ) * (1 - p) * t) / 2) *
        ((1 + (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (charFreqB lam p c alpha beta * t) +
          (1 - (lam : ℂ) * (1 - p) / charFreqB lam p c alpha beta) *
            Complex.exp (-charFreqB lam p c alpha beta * t)) := by
  rw [charFun_telegraphU hlam hp0 hp1 hc ht alpha beta, telegraphChfFactor_eq_div hB t]
  ring

/-- Characteristic function of `V(t)` evaluated at `α - β` (Section 2, proof of
`\label{thm:decomp}`). -/
theorem charFun_telegraphV {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) (alpha beta : ℝ) :
    charFun ((motionMeasure lam p t).map (telegraphV c t)) (alpha - beta) =
      Complex.exp (-(lam : ℂ) * p * t) *
        telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  rw [map_telegraphV_eq_telegraphLaw hlam hp0 hp1 hc ht,
    charFun_telegraphLaw hlamV hc2 ht (alpha - beta),
    telegraphChfFactor_telegraphV_eq_charFreqA]
  congr 2
  push_cast
  ring

/-- Quotient form of `charFun_telegraphV` when `A(α, β) ≠ 0` (Section 2, line 212). -/
theorem charFun_telegraphV_eq_div {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) {alpha beta : ℝ}
    (hA : charFreqA lam p c alpha beta ≠ 0) :
    charFun ((motionMeasure lam p t).map (telegraphV c t)) (alpha - beta) =
      (Complex.exp (-(lam : ℂ) * p * t) / 2) *
        ((1 + (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (charFreqA lam p c alpha beta * t) +
          (1 - (lam : ℂ) * p / charFreqA lam p c alpha beta) *
            Complex.exp (-charFreqA lam p c alpha beta * t)) := by
  rw [charFun_telegraphV hlam hp0 hp1 hc ht alpha beta, telegraphChfFactor_eq_div hA t]
  ring

/-- Factorization of the joint characteristic function of `(X(t), Y(t))` as the product of the
marginal characteristic functions of `U(t)` at `α + β` and `V(t)` at `α - β` (Section 2,
line 214). -/
theorem charFun_pos_eq_mul_charFun_uv {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) (alpha beta : ℝ) :
    ∫ ω, Complex.exp (Complex.I * alpha * posX c t ω + Complex.I * beta * posY c t ω)
      ∂(motionMeasure lam p t) =
      charFun ((motionMeasure lam p t).map (telegraphU c t)) (alpha + beta) *
        charFun ((motionMeasure lam p t).map (telegraphV c t)) (alpha - beta) := by
  rw [integral_cexp_posX_posY hlam hp0 hp1 hc ht alpha beta,
    charFun_telegraphU hlam hp0 hp1 hc ht alpha beta,
    charFun_telegraphV hlam hp0 hp1 hc ht alpha beta]
  change Complex.exp (-(lam : ℂ) * t) *
      telegraphChfFactor ((lam : ℂ) * p) (charFreqA lam p c alpha beta) t *
      telegraphChfFactor ((lam : ℂ) * (1 - p)) (charFreqB lam p c alpha beta) t = _
  have hexp :
      Complex.exp (-(lam : ℂ) * t) =
        Complex.exp (-(lam : ℂ) * (1 - p) * t) * Complex.exp (-(lam : ℂ) * p * t) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- **Theorem 2 (`\label{thm:decomp}`, Eq. `\label{UVdecomposition}`)**: the planar random motion
`(X(t), Y(t))` decomposes pathwise as `X(t) = U(t) + V(t)` and `Y(t) = U(t) - V(t)`, where `U(t)`
and `V(t)` are independent one-dimensional telegraph processes with switching intensities
`λ(1 - p)` and `λ p` and speed `c / 2`. -/
theorem planarMotion_uv_decomposition {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    (∀ ω, posX c t ω = telegraphU c t ω + telegraphV c t ω) ∧
      (∀ ω, posY c t ω = telegraphU c t ω - telegraphV c t ω) ∧
      IndepFun (telegraphU c t) (telegraphV c t) (motionMeasure lam p t) ∧
      (motionMeasure lam p t).map (telegraphU c t) = telegraphLaw (lam * (1 - p)) (c / 2) t ∧
      (motionMeasure lam p t).map (telegraphV c t) = telegraphLaw (lam * p) (c / 2) t :=
  ⟨posX_eq_telegraphU_add_telegraphV c t,
   posY_eq_telegraphU_sub_telegraphV c t,
   indepFun_telegraphU_telegraphV hlam hp0 hp1 hc ht,
   map_telegraphU_eq_telegraphLaw hlam hp0 hp1 hc ht,
   map_telegraphV_eq_telegraphLaw hlam hp0 hp1 hc ht⟩

/-! ### 3. Theorem 3: exact interior probability density -/

/-- Exact interior joint probability density `f(x, y, t)` of `(X(t), Y(t))` on `|x| + |y| < c t`
(Section 2, Theorem 3, Eq. `\label{fexact}`). -/
@[expose] def interiorJointDensity (lam p c x y t : ℝ) : ℝ :=
  (Real.exp (-(lam * t)) / (2 * c ^ 2)) *
    (lam * (1 - p) *
        Real.besselI 0 ((lam * (1 - p) / c) * Real.sqrt (c ^ 2 * t ^ 2 - (x + y) ^ 2)) +
      deriv (fun τ ↦
        Real.besselI 0 ((lam * (1 - p) / c) * Real.sqrt (c ^ 2 * τ ^ 2 - (x + y) ^ 2))) t) *
    (lam * p *
        Real.besselI 0 ((lam * p / c) * Real.sqrt (c ^ 2 * t ^ 2 - (x - y) ^ 2)) +
      deriv (fun τ ↦
        Real.besselI 0 ((lam * p / c) * Real.sqrt (c ^ 2 * τ ^ 2 - (x - y) ^ 2))) t)

/-- Definitional unfolding of `interiorJointDensity`. -/
theorem interiorJointDensity_def (lam p c x y t : ℝ) :
    interiorJointDensity lam p c x y t =
      (Real.exp (-(lam * t)) / (2 * c ^ 2)) *
        (lam * (1 - p) *
            Real.besselI 0 ((lam * (1 - p) / c) * Real.sqrt (c ^ 2 * t ^ 2 - (x + y) ^ 2)) +
          deriv (fun τ ↦
            Real.besselI 0 ((lam * (1 - p) / c) * Real.sqrt (c ^ 2 * τ ^ 2 - (x + y) ^ 2))) t) *
        (lam * p *
            Real.besselI 0 ((lam * p / c) * Real.sqrt (c ^ 2 * t ^ 2 - (x - y) ^ 2)) +
          deriv (fun τ ↦
            Real.besselI 0 ((lam * p / c) * Real.sqrt (c ^ 2 * τ ^ 2 - (x - y) ^ 2))) t) := rfl

private lemma besselFactor_eq_exp_mul_telegraphKernel {mu c t w : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hw : |w| < c * t) :
    mu * Real.besselI 0 ((mu / c) * Real.sqrt (c ^ 2 * t ^ 2 - w ^ 2)) +
        deriv (fun τ ↦ Real.besselI 0 ((mu / c) * Real.sqrt (c ^ 2 * τ ^ 2 - w ^ 2))) t =
      c * Real.exp (mu * t) * Real.telegraphKernel mu (c / 2) t (w / 2) := by
  have hw_abs : |w| < |c| * t := by rwa [abs_of_pos hc]
  have hfun_eq :
      (fun τ ↦ Real.besselI 0 ((mu / c) * Real.sqrt (c ^ 2 * τ ^ 2 - w ^ 2))) =
      fun τ ↦ Real.besselI 0 ((mu / c) * Real.sqrt ((c * τ) ^ 2 - w ^ 2)) := by
    ext τ
    ring_nf
  have hderiv :
      deriv (fun τ ↦ Real.besselI 0 ((mu / c) * Real.sqrt (c ^ 2 * τ ^ 2 - w ^ 2))) t =
        ((mu / c) * c ^ 2 * t / Real.sqrt ((c * t) ^ 2 - w ^ 2)) *
          Real.besselI 1 ((mu / c) * Real.sqrt ((c * t) ^ 2 - w ^ 2)) := by
    rw [hfun_eq]
    exact (Real.hasDerivAt_besselI_zero_sqrt_cone (mu / c) hc.ne' ht hw_abs).deriv
  have hsq_pos : 0 < c ^ 2 * t ^ 2 - w ^ 2 := by
    nlinarith [sq_abs w, abs_nonneg w, hw, mul_pos hc ht]
  have hs_ne : Real.sqrt (c ^ 2 * t ^ 2 - w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  have hrad_half :
      Real.sqrt (((c / 2) * t) ^ 2 - (w / 2) ^ 2) = Real.sqrt (c ^ 2 * t ^ 2 - w ^ 2) / 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [show ((c / 2) * t) ^ 2 - (w / 2) ^ 2 = (c ^ 2 * t ^ 2 - w ^ 2) / 4 by ring,
      Real.sqrt_div hsq_pos.le, h4, Real.sqrt_sq (by norm_num)]
  have harg_eq :
      (mu / (c / 2)) * Real.sqrt (((c / 2) * t) ^ 2 - (w / 2) ^ 2) =
        (mu / c) * Real.sqrt (c ^ 2 * t ^ 2 - w ^ 2) := by
    rw [hrad_half]
    field_simp [hc.ne']
  rw [hderiv, Real.telegraphKernel_def, harg_eq, hrad_half,
    show (c * t) ^ 2 - w ^ 2 = c ^ 2 * t ^ 2 - w ^ 2 by ring, Real.exp_neg]
  field_simp [hc.ne', hs_ne, (Real.exp_pos (mu * t)).ne']

/-- **Theorem 3 (`\label{fexact}`, product factorization)**: inside the open diamond
`|x| + |y| < c t`, `interiorJointDensity lam p c x y t` equals
`(1 / 2) * telegraphKernel (lam * (1 - p)) (c / 2) t ((x + y) / 2) *`
`telegraphKernel (lam * p) (c / 2) t ((x - y) / 2)`. -/
theorem interiorJointDensity_eq_half_mul_telegraphKernel {lam p c x y t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hxy : (x, y) ∈ interiorDiamond (c * t)) :
    interiorJointDensity lam p c x y t =
      (1 / 2 : ℝ) *
        Real.telegraphKernel (lam * (1 - p)) (c / 2) t ((x + y) / 2) *
        Real.telegraphKernel (lam * p) (c / 2) t ((x - y) / 2) := by
  rcases mem_interiorDiamond_iff.mp hxy with ⟨hsum, hdiff⟩
  dsimp only at hsum hdiff
  rw [interiorJointDensity_def,
    besselFactor_eq_exp_mul_telegraphKernel hc ht hsum,
    besselFactor_eq_exp_mul_telegraphKernel hc ht hdiff]
  have hexp_split :
      Real.exp (-(lam * t)) =
        Real.exp (-(lam * (1 - p) * t)) * Real.exp (-(lam * p * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split, Real.exp_neg, Real.exp_neg]
  field_simp [hc.ne', (Real.exp_pos (lam * (1 - p) * t)).ne',
    (Real.exp_pos (lam * p * t)).ne']

private lemma measurable_telegraphDensityENNReal' (mu v t : ℝ) :
    Measurable fun u : ℝ ↦
      if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0 := by
  have hmeas_set : MeasurableSet {u : ℝ | |u| < v * t} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hb0 : Measurable (Real.besselI 0) := by
    simpa using (Real.continuous_besselI_natCast 0).measurable
  have hb1 : Measurable (Real.besselI 1) := by
    simpa using (Real.continuous_besselI_natCast 1).measurable
  have hrad : Measurable fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2)).measurable
  have harg : Measurable fun u : ℝ ↦ mu / v * Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    measurable_const.mul hrad
  have hk_meas : Measurable fun u : ℝ ↦ Real.telegraphKernel mu v t u := by
    simp_rw [Real.telegraphKernel_def]
    exact measurable_const.mul
      ((measurable_const.mul (hb0.comp harg)).add
        ((measurable_const.div hrad).mul (hb1.comp harg)))
  exact (ENNReal.measurable_ofReal.comp hk_meas).ite hmeas_set measurable_const

private lemma lintegral_rotation_change_of_vars (dU dV : ℝ → ℝ≥0∞)
    (hdU : Measurable dU) (hdV : Measurable dV) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (∫⁻ u : ℝ, ∫⁻ v : ℝ,
        dU u * dV v * ((fun uv : ℝ × ℝ ↦ (uv.1 + uv.2, uv.1 - uv.2)) ⁻¹' E).indicator 1 (u, v)
      ∂volume ∂volume) =
      ∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (1 / 2) * dU ((q.1 + q.2) / 2) * dV ((q.1 - q.2) / 2) * E.indicator 1 q
      ∂volume := by
  let T : ℝ × ℝ → ℝ × ℝ := fun uv ↦ (uv.1 + uv.2, uv.1 - uv.2)
  have hT_meas : Measurable T :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  have hstep1 :
      (∫⁻ u : ℝ, ∫⁻ v : ℝ, dU u * dV v * (T ⁻¹' E).indicator 1 (u, v) ∂volume ∂volume) =
      ∫⁻ u : ℝ, ∫⁻ y : ℝ, dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y)
        ∂volume ∂volume := by
    refine lintegral_congr fun u ↦ ?_
    let G : ℝ → ℝ≥0∞ := fun y ↦ dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y)
    have hG_meas : Measurable G := by
      have hm1 : Measurable fun y : ℝ ↦ u - y := measurable_const.sub measurable_id
      have hm2 : Measurable fun y : ℝ ↦ (u, u - y) := measurable_const.prodMk hm1
      exact (measurable_const.mul (hdV.comp hm1)).mul
        ((measurable_const.indicator (hE.preimage hT_meas)).comp hm2)
    have hmap_sub : (volume : Measure ℝ).map (fun v : ℝ ↦ u - v) = volume := by
      have h := TauCeti.map_volume_mul_add (c := -1) (by norm_num) u
      have hfn : (fun v : ℝ ↦ (-1 : ℝ) * v + u) = fun v : ℝ ↦ u - v := by ext v; ring
      rw [hfn] at h
      simpa using h
    calc
      (∫⁻ v : ℝ, dU u * dV v * (T ⁻¹' E).indicator 1 (u, v) ∂volume)
        = ∫⁻ v : ℝ, G (u - v) ∂volume := by
          refine lintegral_congr fun v ↦ ?_
          dsimp only [G]
          rw [sub_sub_cancel]
      _ = ∫⁻ y : ℝ, G y ∂((volume : Measure ℝ).map (fun v : ℝ ↦ u - v)) :=
          (lintegral_map hG_meas (measurable_const.sub measurable_id)).symm
      _ = ∫⁻ y : ℝ, G y ∂volume := by rw [hmap_sub]
  have hF_meas : Measurable fun p : ℝ × ℝ ↦
      dU p.1 * dV (p.1 - p.2) * (T ⁻¹' E).indicator 1 (p.1, p.1 - p.2) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
    have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1, p.1 - p.2) := measurable_fst.prodMk hm1
    exact ((hdU.comp measurable_fst).mul (hdV.comp hm1)).mul
      ((measurable_const.indicator (hE.preimage hT_meas)).comp hm2)
  have hstep2 :
      (∫⁻ u : ℝ, ∫⁻ y : ℝ, dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y) ∂volume ∂volume) =
      ∫⁻ y : ℝ, ∫⁻ u : ℝ, dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y)
        ∂volume ∂volume := by
    rw [← MeasureTheory.lintegral_prod _ hF_meas.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hF_meas.aemeasurable]
  have hstep3 :
      (∫⁻ y : ℝ, ∫⁻ u : ℝ, dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y) ∂volume ∂volume) =
      ∫⁻ y : ℝ, ∫⁻ x : ℝ,
        ENNReal.ofReal (1 / 2) * dU ((x + y) / 2) * dV ((x - y) / 2) * E.indicator 1 (x, y)
        ∂volume ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    let H : ℝ → ℝ≥0∞ := fun x ↦
      dU ((x + y) / 2) * dV ((x - y) / 2) * E.indicator 1 (x, y)
    have hH_meas : Measurable H := by
      have hm1 : Measurable fun x : ℝ ↦ (x + y) / 2 :=
        (measurable_id.add measurable_const).div_const 2
      have hm2 : Measurable fun x : ℝ ↦ (x - y) / 2 :=
        (measurable_id.sub measurable_const).div_const 2
      have hm3 : Measurable fun x : ℝ ↦ (x, y) := measurable_id.prodMk measurable_const
      exact ((hdU.comp hm1).mul (hdV.comp hm2)).mul ((measurable_const.indicator hE).comp hm3)
    have hm_aff : Measurable fun u : ℝ ↦ 2 * u + (-y) :=
      (measurable_const.mul measurable_id).add measurable_const
    have hmap_aff : (volume : Measure ℝ).map (fun u : ℝ ↦ 2 * u + (-y)) =
        ENNReal.ofReal (1 / 2) • volume := by
      have h := TauCeti.map_volume_mul_add (c := 2) (by norm_num) (-y)
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using h
    have hH_comp : (fun u : ℝ ↦ H (2 * u + (-y))) =
        fun u : ℝ ↦ dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y) := by
      ext u
      dsimp only [H]
      have hu1 : (2 * u + (-y) + y) / 2 = u := by ring
      have hu2 : (2 * u + (-y) - y) / 2 = u - y := by ring
      have hmem : (2 * u + (-y), y) ∈ E ↔ (u, u - y) ∈ T ⁻¹' E := by
        simp only [T, mem_preimage]
        have hpt : (2 * u + (-y), y) = (u + (u - y), u - (u - y)) := by ext <;> ring
        rw [hpt]
      rw [hu1, hu2]
      by_cases h : (u, u - y) ∈ T ⁻¹' E
      · have h' : (2 * u + (-y), y) ∈ E := hmem.mpr h
        simp [h, h']
      · have h' : (2 * u + (-y), y) ∉ E := fun hc ↦ h (hmem.mp hc)
        simp [h, h']
    have hlin : (∫⁻ u : ℝ, dU u * dV (u - y) * (T ⁻¹' E).indicator 1 (u, u - y) ∂volume) =
        ENNReal.ofReal (1 / 2) * ∫⁻ x : ℝ, H x ∂volume := by
      rw [← hH_comp, ← lintegral_map hH_meas hm_aff, hmap_aff, lintegral_smul_measure, smul_eq_mul]
    rw [hlin, ← lintegral_const_mul _ hH_meas]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [H]
    ring
  have hR_meas : Measurable fun q : ℝ × ℝ ↦
      ENNReal.ofReal (1 / 2) * dU ((q.1 + q.2) / 2) * dV ((q.1 - q.2) / 2) * E.indicator 1 q := by
    have hm1 : Measurable fun q : ℝ × ℝ ↦ (q.1 + q.2) / 2 :=
      (measurable_fst.add measurable_snd).div_const 2
    have hm2 : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) / 2 :=
      (measurable_fst.sub measurable_snd).div_const 2
    exact ((measurable_const.mul (hdU.comp hm1)).mul (hdV.comp hm2)).mul
      (measurable_const.indicator hE)
  rw [hstep1, hstep2, hstep3, ← MeasureTheory.lintegral_prod_symm _ hR_meas.aemeasurable]
  rfl

/-- **Theorem 3 (`\label{fexact}`, restricted distribution on the interior diamond)**: for
`0 ≤ lam`, `0 ≤ p ≤ 1`, `0 < c`, and `0 < t`, the restriction of the joint law of `(X(t), Y(t))`
to the open interior diamond `|x| + |y| < c t` is absolutely continuous with respect to planar
Lebesgue measure with density `interiorJointDensity lam p c x y t`. -/
theorem map_pos_restrict_interiorDiamond {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) :
    ((motionMeasure lam p t).map (fun ω ↦ (posX c t ω, posY c t ω))).restrict
        (interiorDiamond (c * t)) =
      (volume.restrict (interiorDiamond (c * t))).withDensity
        (fun q ↦ ENNReal.ofReal (interiorJointDensity lam p c q.1 q.2 t)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamU : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  let a : ℝ := (c / 2) * t
  let D : Set (ℝ × ℝ) := interiorDiamond (c * t)
  have hD_open : IsOpen D :=
    isOpen_lt ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
      continuous_const
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  let T : ℝ × ℝ → ℝ × ℝ := fun uv ↦ (uv.1 + uv.2, uv.1 - uv.2)
  have hT_meas : Measurable T :=
    (measurable_fst.add measurable_snd).prodMk (measurable_fst.sub measurable_snd)
  have hpos_comp : (fun ω : MotionSampleSpace ↦ (posX c t ω, posY c t ω)) =
      T ∘ (fun ω : MotionSampleSpace ↦ (telegraphU c t ω, telegraphV c t ω)) :=
    funext fun ω ↦ Prod.ext
      (posX_eq_telegraphU_add_telegraphV c t ω)
      (posY_eq_telegraphU_sub_telegraphV c t ω)
  let μU : Measure ℝ := telegraphLaw (lam * (1 - p)) (c / 2) t
  let μV : Measure ℝ := telegraphLaw (lam * p) (c / 2) t
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_telegraphLaw hlamU hc2 ht
  have _ : IsProbabilityMeasure μV := isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  let dU : ℝ → ℝ≥0∞ := fun u ↦
    if |u| < a then ENNReal.ofReal (Real.telegraphKernel (lam * (1 - p)) (c / 2) t u) else 0
  let dV : ℝ → ℝ≥0∞ := fun v ↦
    if |v| < a then ENNReal.ofReal (Real.telegraphKernel (lam * p) (c / 2) t v) else 0
  have hdU_meas : Measurable dU := measurable_telegraphDensityENNReal' (lam * (1 - p)) (c / 2) t
  have hdV_meas : Measurable dV := measurable_telegraphDensityENNReal' (lam * p) (c / 2) t
  have hμU_res : μU.restrict (Ioo (-a) a) = volume.withDensity dU :=
    telegraphLaw_restrict_Ioo hc2 ht
  have hμV_res : μV.restrict (Ioo (-a) a) = volume.withDensity dV :=
    telegraphLaw_restrict_Ioo hc2 ht
  have hT_pre_D : T ⁻¹' D = Ioo (-a) a ×ˢ Ioo (-a) a := by
    ext ⟨u, v⟩
    simp only [T, D, a, mem_preimage, mem_interiorDiamond_iff, mem_prod, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [hpos_comp, ← Measure.map_map hT_meas (measurable_telegraphU_and_V c t),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht]
  change ((μU.prod μV).map T).restrict D = _
  ext S hS
  let S' : Set (ℝ × ℝ) := S ∩ D
  have hS'_meas : MeasurableSet S' := hS.inter hD_meas
  have hS'_sub_D : S' ⊆ D := inter_subset_right
  have hpre_sub : T ⁻¹' S' ⊆ Ioo (-a) a ×ˢ Ioo (-a) a :=
    hT_pre_D ▸ preimage_mono hS'_sub_D
  have hm_slice : Measurable fun u : ℝ ↦ (volume.withDensity dV) (Prod.mk u ⁻¹' (T ⁻¹' S')) := by
    have h1 : (fun u : ℝ ↦ (volume.withDensity dV) (Prod.mk u ⁻¹' (T ⁻¹' S'))) =
        fun u ↦ ∫⁻ v : ℝ, (T ⁻¹' S').indicator (fun q : ℝ × ℝ ↦ dV q.2) (u, v) ∂volume := by
      ext u
      rw [withDensity_apply _ ((hS'_meas.preimage hT_meas).preimage measurable_prodMk_left),
        ← lintegral_indicator ((hS'_meas.preimage hT_meas).preimage measurable_prodMk_left)]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv : (u, v) ∈ T ⁻¹' S'
      · have hv' : v ∈ Prod.mk u ⁻¹' (T ⁻¹' S') := hv
        simp [hv, hv']
      · have hv' : v ∉ Prod.mk u ⁻¹' (T ⁻¹' S') := hv
        simp [hv, hv']
    rw [h1]
    exact Measurable.lintegral_prod_right'
      ((hdV_meas.comp measurable_snd).indicator (hS'_meas.preimage hT_meas))
  have hres_eq : ((μU.prod μV).restrict (Ioo (-a) a ×ˢ Ioo (-a) a)) (T ⁻¹' S') =
      (μU.prod μV) (T ⁻¹' S') := by
    rw [Measure.restrict_apply (hS'_meas.preimage hT_meas), inter_eq_left.mpr hpre_sub]
  have hLHS : (((μU.prod μV).map T).restrict D) S =
      ∫⁻ u : ℝ, ∫⁻ v : ℝ, dU u * dV v * (T ⁻¹' S').indicator 1 (u, v) ∂volume ∂volume := by
    rw [Measure.restrict_apply hS, Measure.map_apply hT_meas hS'_meas,
      ← hres_eq,
      ← Measure.prod_restrict, hμU_res, hμV_res,
      Measure.prod_apply (hS'_meas.preimage hT_meas),
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hdU_meas hm_slice]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [withDensity_apply _ ((hS'_meas.preimage hT_meas).preimage measurable_prodMk_left),
      ← lintegral_indicator ((hS'_meas.preimage hT_meas).preimage measurable_prodMk_left),
      ← lintegral_const_mul _ (hdV_meas.indicator
        ((hS'_meas.preimage hT_meas).preimage measurable_prodMk_left))]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : (u, v) ∈ T ⁻¹' S'
    · have hv' : v ∈ Prod.mk u ⁻¹' (T ⁻¹' S') := hv
      simp [hv, hv']
    · have hv' : v ∉ Prod.mk u ⁻¹' (T ⁻¹' S') := hv
      simp [hv, hv']
  have hRHS : ((volume.restrict D).withDensity
      (fun q ↦ ENNReal.ofReal (interiorJointDensity lam p c q.1 q.2 t))) S =
      ∫⁻ q : ℝ × ℝ, S'.indicator
        (fun q ↦ ENNReal.ofReal (interiorJointDensity lam p c q.1 q.2 t)) q ∂volume := by
    rw [withDensity_apply _ hS, Measure.restrict_restrict hS,
      ← lintegral_indicator hS'_meas]
  rw [hLHS, hRHS, lintegral_rotation_change_of_vars dU dV hdU_meas hdV_meas hS'_meas]
  refine lintegral_congr fun q ↦ ?_
  by_cases hq : q ∈ S'
  · have hqD : q ∈ D := hS'_sub_D hq
    rcases mem_interiorDiamond_iff.mp hqD with ⟨hsum, hdiff⟩
    have hu_lt : |(q.1 + q.2) / 2| < a := by
      dsimp only [a]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hv_lt : |(q.1 - q.2) / 2| < a := by
      dsimp only [a]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hkU_nn : 0 ≤ Real.telegraphKernel (lam * (1 - p)) (c / 2) t ((q.1 + q.2) / 2) :=
      Real.telegraphKernel_nonneg hlamU hc2 ht hu_lt
    have hkV_nn : 0 ≤ Real.telegraphKernel (lam * p) (c / 2) t ((q.1 - q.2) / 2) :=
      Real.telegraphKernel_nonneg hlamV hc2 ht hv_lt
    simp only [hq, indicator_of_mem, Pi.one_apply, mul_one, dU, dV, hu_lt, hv_lt, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hkU_nn),
      interiorJointDensity_eq_half_mul_telegraphKernel hc ht hqD]
  · simp [hq]

/-! ### 4. Hydrodynamic transition density limit -/

/-- **Hydrodynamic transition density limit**: for `0 < p < 1`,
`0 < t`, and `(x, y) ∈ ℝ²`, as `λ, c → +∞` with `λ / c² → 1`, the interior probability density
`interiorJointDensity (lam i) p (c i) x y t` converges to the correlated bivariate Brownian
transition density `hydroGaussianDensity p x y t`. -/
theorem tendsto_interiorJointDensity_hydrodynamic {ι : Type*} {l : Filter ι}
    {lam c : ι → ℝ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 < t) (x y : ℝ)
    (hc : Tendsto c l atTop) (hlim : Tendsto (fun i ↦ lam i / c i ^ 2) l (𝓝 1)) :
    Tendsto (fun i ↦ interiorJointDensity (lam i) p (c i) x y t) l
      (𝓝 (hydroGaussianDensity p x y t)) := by
  have hct : Tendsto (fun i ↦ c i * t) l atTop := hc.atTop_mul_const ht
  have hev : ∀ᶠ i in l,
      interiorJointDensity (lam i) p (c i) x y t =
        (1 / 2 : ℝ) *
          Real.telegraphKernel (lam i * (1 - p)) (c i / 2) t ((x + y) / 2) *
          Real.telegraphKernel (lam i * p) (c i / 2) t ((x - y) / 2) := by
    filter_upwards [hc.eventually_gt_atTop 0, hct.eventually_gt_atTop (|x| + |y|)]
      with i hci hcti
    exact interiorJointDensity_eq_half_mul_telegraphKernel hci ht hcti
  have htarget :
      (Real.sqrt (p * (1 - p)) / (Real.pi * t) *
        Real.exp (-((x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t)))) =
      (Real.sqrt (p * (1 - p)) / (Real.pi * t)) *
        Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t)) := by
    congr 2
    ring
  change Tendsto (fun i ↦ interiorJointDensity (lam i) p (c i) x y t) l
    (𝓝 ((Real.sqrt (p * (1 - p)) / (Real.pi * t)) *
      Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * p)) / (2 * t))))
  rw [← htarget]
  exact (PaperLib.Real.tendsto_bivariate_telegraphKernel_hydrodynamic
    hp0 hp1 ht x y hc hlim).congr' (hev.mono fun _ h ↦ h.symm)

/-- At `p = 1 / 2`, the hydrodynamic limiting density `hydroGaussianDensity (1 / 2) x y t`
decouples into the product of two independent one-dimensional standard Brownian transition
densities (Section 2, line 222). -/
theorem hydroGaussianDensity_eq_prod_at_half (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    hydroGaussianDensity (1 / 2) x y t =
      ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(x ^ 2 / (2 * t)))) *
        ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(y ^ 2 / (2 * t)))) := by
  change (Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) / (Real.pi * t)) *
      Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * (1 / 2 : ℝ))) / (2 * t)) = _
  have hquarter : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
  have hsqrt_quarter : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [hquarter, Real.sqrt_sq (by norm_num)]
  have hsqrt_sq : Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * t) = 2 * Real.pi * t :=
    Real.mul_self_sqrt (by positivity)
  have hexp_split :
      Real.exp (-(x ^ 2 + y ^ 2 + 2 * x * y * (1 - 2 * (1 / 2 : ℝ))) / (2 * t)) =
        Real.exp (-(x ^ 2 / (2 * t))) * Real.exp (-(y ^ 2 / (2 * t))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsqrt_quarter, hexp_split]
  calc
    ((1 / 2 : ℝ) / (Real.pi * t)) *
        (Real.exp (-(x ^ 2 / (2 * t))) * Real.exp (-(y ^ 2 / (2 * t))))
      = (1 / (2 * Real.pi * t)) *
          (Real.exp (-(x ^ 2 / (2 * t))) * Real.exp (-(y ^ 2 / (2 * t)))) := by ring
    _ = (1 / (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * Real.pi * t))) *
          (Real.exp (-(x ^ 2 / (2 * t))) * Real.exp (-(y ^ 2 / (2 * t)))) := by
      rw [hsqrt_sq]
    _ = ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(x ^ 2 / (2 * t)))) *
          ((1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(y ^ 2 / (2 * t)))) := by ring

end Papers.arxiv_2408_01825

end
