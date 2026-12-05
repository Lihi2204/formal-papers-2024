module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.FourierTransform
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Papers.arxiv_2404_04288.FiniteDifferenceDefs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Fourier Transform Integral Formulas and Finite Difference Asymptotics

Formalizes the Fourier transform integral formulas for central and forward finite differences,
the tempered-distribution bridge for linear combinations of $L^1$ functions and distributional
derivatives of Dirac deltas, the $o(2^n)$ finite-difference and binomial-sum asymptotics, and the
sharpness identities and counterexamples.

## Main declarations

- `Papers.arxiv_2404_04288.fourierComplex`: complex-argument Fourier integral.
- `Papers.arxiv_2404_04288.lemma2_centralDiff_fourier`,
  `Papers.arxiv_2404_04288.lemma2_forwardDiff_fourier`: Fourier integral representations of
  central and forward finite differences.
- `Papers.arxiv_2404_04288.temperedDiracDeriv`,
  `Papers.arxiv_2404_04288.integrableToTempered`,
  `Papers.arxiv_2404_04288.IsFourierMeasurableDiracDecomp`,
  `Papers.arxiv_2404_04288.HasFourierInverse`: tempered-distribution decomposition and
  inverse-Fourier relation on `𝓢'(ℝ, ℂ)`.
- `Papers.arxiv_2404_04288.theorem3_fourier_diffs`,
  `Papers.arxiv_2404_04288.theorem4_fourier_binom_sums`,
  `Papers.arxiv_2404_04288.prop3_binom_sum_isLittleO`: $o(2^n)$ asymptotics for finite
  differences and general binomial sums.
- `Papers.arxiv_2404_04288.sum_choose_div_add_one`,
  `Papers.arxiv_2404_04288.not_isLittleO_sum_choose_div_add_one`,
  `Papers.arxiv_2404_04288.not_ae_eq_fourierDecomp_inv_add_one`,
  `Papers.arxiv_2404_04288.not_hasFourierInverse_inv_add_one`,
  `Papers.arxiv_2404_04288.not_isLittleO_inv_one_add_sq_binom_sum`,
  `Papers.arxiv_2404_04288.not_isLittleO_sum_choose_one`,
  `Papers.arxiv_2404_04288.theorem3_theorem4_nonvacuity_witness`: sharpness identities,
  counterexamples, and joint non-vacuity witness.

## Source correspondence

In `manuscript.tex`:
- Proposition 3 (`manuscript.tex:152-157`): `prop3_binom_sum_isLittleO`.
- Definition 4 (`manuscript.tex:392-397`): `fourierComplex`.
- Lemma 2 (`manuscript.tex:400-433`): `lemma2_centralDiff_fourier`, `lemma2_forwardDiff_fourier`.
- Theorem 3 (`manuscript.tex:452-600`): `theorem3_fourier_diffs`.
- Theorem 4 (`manuscript.tex:606-635`): `theorem4_fourier_binom_sums`
  (joint non-vacuity witness: `theorem3_theorem4_nonvacuity_witness`).
- Sharpness examples (`manuscript.tex:637-651`): `sum_choose_div_add_one`,
  `not_isLittleO_sum_choose_div_add_one`, `not_ae_eq_fourierDecomp_inv_add_one`,
  `not_hasFourierInverse_inv_add_one`, `not_isLittleO_inv_one_add_sq_binom_sum`,
  `hasFourierInverse_delta_zero`, `zero_not_mem_not_addZCoset_one`,
  `sum_choose_mul_one_eq`, `not_isLittleO_sum_choose_one`.

## Formalization Notes

- `manuscript.tex:637` (`f(y) = (y + 1)⁻¹`): the sharpness example claims that
  $f(y) = (y + 1)^{-1}$ has a Lebesgue-measurable inverse Fourier transform, whereas its pole at
  $y = -1$ prevents any `T : 𝓢'(ℝ, ℂ)` with `IsFourierMeasurableDiracDecomp Set.univ T` from
  having `HasFourierInverse T f` or even agreeing with `(y + 1)⁻¹` almost everywhere on
  `[-2, 0]` (`not_ae_eq_fourierDecomp_inv_add_one`, `not_hasFourierInverse_inv_add_one`). The
  sharpness conclusion ($\neq o(\alpha^n)$ for $0 < \alpha < 2$) is supplied by the genuine
  $L^1$ witness $g(x) = \pi e^{-2\pi|x|}$ with $\mathcal{F} g(y) = (1 + y^2)^{-1}$
  (`hasFourierInverse_pi_mul_exp_neg_two_pi_abs`, `not_isLittleO_inv_one_add_sq_binom_sum`), while
  the binomial identity `sum_choose_div_add_one` (`manuscript.tex:639`) holds unconditionally.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset Asymptotics MeasureTheory TopologicalSpace
open scoped SchwartzMap FourierTransform LineDeriv Distributions Topology

/-! ### Complex-argument Fourier integral and Lemma 2 -/

/-- Complex-argument Fourier transform
$\mathcal{F} g(z) = \int_{\mathbb{R}} g(x) e^{-2\pi i z x}\,dx$. -/
noncomputable def fourierComplex (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ))

/-- Unfolding lemma for `fourierComplex`. -/
lemma fourierComplex_def (g : ℝ → ℂ) :
    fourierComplex g = fun z ↦
      ∫ x : ℝ, g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) := (rfl)

/-- Pointwise evaluation of `fourierComplex`. -/
@[simp, grind =] lemma fourierComplex_apply (g : ℝ → ℂ) (z : ℂ) :
    fourierComplex g z =
      ∫ x : ℝ, g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) := (rfl)

/-- On the real line, `fourierComplex g (y : ℂ)` agrees with Mathlib's `𝓕 g y`. -/
theorem fourierComplex_ofReal (g : ℝ → ℂ) (y : ℝ) :
    fourierComplex g (y : ℂ) = 𝓕 g y := by
  rw [fourierComplex_apply, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private lemma norm_cexp_ofReal_mul_I' {z : ℂ} (r : ℝ) (hz : z = (r : ℂ) * Complex.I) :
    ‖Complex.exp z‖ = 1 :=
  hz ▸ Complex.norm_exp_ofReal_mul_I r

private lemma integrable_mul_cexp_ofReal {g : ℝ → ℂ} (hg : Integrable g) (y : ℝ) :
    Integrable (fun x : ℝ ↦
      g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ))) := by
  have h1 : Integrable (fun x : ℝ ↦
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) * g x) :=
    hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun x ↦
        (norm_cexp_ofReal_mul_I' (-2 * Real.pi * y * x) (by push_cast; ring)).le)
  exact h1.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)

/-- Integral representation of the central finite difference
$\delta_h^n[\mathcal{F}g](z)$ for a complex-argument Fourier integral. -/
theorem lemma2_centralDiff_fourier (g : ℝ → ℂ) (n : ℕ) (h : ℝ) (z : ℂ)
    (hg : ∀ k ≤ n, Integrable (fun x : ℝ ↦
      g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (x : ℂ)))) :
    centralDiff h n (fourierComplex g) z = ∫ x : ℝ,
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ))) ^ n *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ) * (x : ℂ) * (n : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x := by
  rw [centralDiff_apply]
  simp_rw [fourierComplex_apply]
  have hint : ∀ k ∈ Finset.range (n + 1), Integrable (fun x : ℝ ↦
      (n.choose k : ℂ) * (g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (x : ℂ))) * (-1 : ℂ) ^ k) :=
    fun k hk ↦ ((hg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _).mul_const _
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow : (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ))) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ)) := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Complex.exp_nat_mul,
      show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ) by ring]
    ring
  dsimp only
  rw [hpow, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (z + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) * (x : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ) * (x : ℂ) * (n : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]
  ring

/-- Integral representation of the forward finite difference
$\Delta_h^n[\mathcal{F}g](z)$ for a complex-argument Fourier integral. -/
theorem lemma2_forwardDiff_fourier (g : ℝ → ℂ) (n : ℕ) (h : ℝ) (z : ℂ)
    (hg : ∀ k ≤ n, Integrable (fun x : ℝ ↦
      g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (z + (k : ℂ) * (h : ℂ)) * (x : ℂ)))) :
    forwardDiff h n (fourierComplex g) z = ∫ x : ℝ,
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) - 1) ^ n *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) * g x := by
  rw [forwardDiff_eq_sum]
  simp_rw [fourierComplex_apply]
  have hint : ∀ k ∈ Finset.range (n + 1), Integrable (fun x : ℝ ↦
      (n.choose k : ℂ) * (g x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
        (z + (k : ℂ) * (h : ℂ)) * (x : ℂ))) * (-1 : ℂ) ^ (n - k)) :=
    fun k hk ↦ ((hg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _).mul_const _
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpow : (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) - 1) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ)) *
        (-1 : ℂ) ^ (n - k) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul,
      show (k : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ) by ring]
    ring
  dsimp only
  rw [hpow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z + (k : ℂ) * (h : ℂ)) * (x : ℂ)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) * (k : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z * (x : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
  ring

/-- Integral representation of the central finite difference $\delta_h^n[\mathcal{F}g](y)$ on
$\mathbb{R}$ for $g \in L^1(\mathbb{R})$. -/
theorem lemma2_centralDiff_fourier_real {g : ℝ → ℂ} (hg : Integrable g) (n : ℕ) (h y : ℝ) :
    centralDiff h n (fun w ↦ 𝓕 g w.re) (y : ℂ) = ∫ x : ℝ,
      (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ))) ^ n *
        Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ) * (x : ℂ) * (n : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) * g x := by
  have hre (k : ℕ) : ((y : ℂ) + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)) =
      ((y + ((n : ℝ) / 2 - (k : ℝ)) * h : ℝ) : ℂ) := by push_cast; ring
  have hcongr : centralDiff h n (fun w ↦ 𝓕 g w.re) (y : ℂ) =
      centralDiff h n (fourierComplex g) (y : ℂ) :=
    centralDiff_congr fun k _ ↦ by rw [hre k, Complex.ofReal_re, fourierComplex_ofReal]
  rw [hcongr]
  exact lemma2_centralDiff_fourier g n h (y : ℂ) fun k _ ↦ by
    rw [hre k]; exact integrable_mul_cexp_ofReal hg _

/-- Integral representation of the forward finite difference $\Delta_h^n[\mathcal{F}g](y)$ on
$\mathbb{R}$ for $g \in L^1(\mathbb{R})$. -/
theorem lemma2_forwardDiff_fourier_real {g : ℝ → ℂ} (hg : Integrable g) (n : ℕ) (h y : ℝ) :
    forwardDiff h n (fun w ↦ 𝓕 g w.re) (y : ℂ) = ∫ x : ℝ,
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) - 1) ^ n *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ)) * g x := by
  have hre (k : ℕ) : ((y : ℂ) + (k : ℂ) * (h : ℂ)) =
      ((y + (k : ℝ) * h : ℝ) : ℂ) := by push_cast; ring
  have hcongr : forwardDiff h n (fun w ↦ 𝓕 g w.re) (y : ℂ) =
      forwardDiff h n (fourierComplex g) (y : ℂ) :=
    forwardDiff_congr fun k _ ↦ by rw [hre k, Complex.ofReal_re, fourierComplex_ofReal]
  rw [hcongr]
  exact lemma2_forwardDiff_fourier g n h (y : ℂ) fun k _ ↦ by
    rw [hre k]; exact integrable_mul_cexp_ofReal hg _

/-! ### Tempered distribution Fourier bridge -/

/-- The `k`-th distributional derivative $\delta^{(k)}(\cdot - a)$ in `𝓢'(ℝ, ℂ)`. -/
noncomputable def temperedDiracDeriv (k : ℕ) (a : ℝ) : 𝓢'(ℝ, ℂ) :=
  (LineDeriv.lineDerivOp (1 : ℝ))^[k] (TemperedDistribution.delta a)

/-- Unfolding lemma for `temperedDiracDeriv`. -/
lemma temperedDiracDeriv_def (k : ℕ) (a : ℝ) :
    temperedDiracDeriv k a =
      (LineDeriv.lineDerivOp (1 : ℝ))^[k] (TemperedDistribution.delta a) := (rfl)

@[simp] lemma temperedDiracDeriv_zero (a : ℝ) :
    temperedDiracDeriv 0 a = TemperedDistribution.delta a := (rfl)

@[simp] lemma temperedDiracDeriv_succ (k : ℕ) (a : ℝ) :
    temperedDiracDeriv (k + 1) a = ∂_{(1 : ℝ)} (temperedDiracDeriv k a) :=
  Function.iterate_succ_apply' _ k _

/-- Canonical embedding of an integrable function `m : ℝ → ℂ` into `𝓢'(ℝ, ℂ)`. -/
noncomputable def integrableToTempered (m : ℝ → ℂ) (hm : Integrable m) : 𝓢'(ℝ, ℂ) :=
  ((MeasureTheory.memLp_one_iff_integrable.mpr hm).toLp m : 𝓢'(ℝ, ℂ))

/-- Unfolding lemma for `integrableToTempered`. -/
lemma integrableToTempered_def (m : ℝ → ℂ) (hm : Integrable m) :
    integrableToTempered m hm =
      ((MeasureTheory.memLp_one_iff_integrable.mpr hm).toLp m : 𝓢'(ℝ, ℂ)) := (rfl)

/-- Pairing `integrableToTempered m hm` against a Schwartz function `φ`. -/
@[simp] theorem integrableToTempered_apply (m : ℝ → ℂ) (hm : Integrable m) (φ : 𝓢(ℝ, ℂ)) :
    integrableToTempered m hm φ = ∫ x : ℝ, φ x * m x := by
  rw [integrableToTempered_def, MeasureTheory.Lp.toTemperedDistribution_apply (μ := volume)]
  refine integral_congr_ae ?_
  filter_upwards [(MeasureTheory.memLp_one_iff_integrable.mpr hm).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- Fourier transform of an integrable tempered distribution acts by integration against `𝓕 m`. -/
theorem fourier_integrableToTempered_apply (m : ℝ → ℂ) (hm : Integrable m) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (integrableToTempered m hm)) φ = ∫ y : ℝ, φ y * 𝓕 m y := by
  rw [TemperedDistribution.fourier_apply, integrableToTempered_apply]
  have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hm
  have hLHS : ∫ ξ : ℝ, (𝓕 φ) ξ * m ξ =
      ∫ ξ : ℝ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) φ ξ • m ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, SchwartzMap.fourier_coe]
    rfl
  have hRHS : ∫ y : ℝ, φ y * 𝓕 m y =
      ∫ y : ℝ, φ y •
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ).flip m y := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 1
    simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
      innerₗ_apply_apply, real_inner_comm]
  rw [hLHS, hRHS]
  exact hfub

/-- Fourier transform of $\delta^{(k)}(\cdot - c)$ acts by integration against
$y \mapsto e^{-2\pi i c y} (2\pi i y)^k$. -/
theorem fourier_temperedDiracDeriv_apply (k : ℕ) (c : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (temperedDiracDeriv k c)) φ =
      ∫ y : ℝ, φ y * (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (y : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ k) := by
  induction k generalizing φ with
  | zero =>
    rw [temperedDiracDeriv_zero, TemperedDistribution.fourier_apply,
      TemperedDistribution.delta_apply, SchwartzMap.fourier_coe, ← fourierComplex_ofReal,
      fourierComplex_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [pow_zero, mul_one]
  | succ k ih =>
    rw [temperedDiracDeriv_succ, TemperedDistribution.fourier_lineDerivOp_eq]
    have hg : (fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)).HasTemperateGrowth := by
      rw [show (fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ)) = fun x : ℝ ↦ (x : ℂ) by ext x; simp]
      fun_prop
    change (2 * (Real.pi : ℂ) * Complex.I) *
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (inner ℝ x (1 : ℝ) : ℂ))
          (𝓕 (temperedDiracDeriv k c))) φ = _
    rw [TemperedDistribution.smulLeftCLM_apply_apply, ih, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [Real.inner_apply, mul_one, pow_succ]; ring

/-- A tempered distribution `T` decomposes as a finite linear combination of integrable functions
and Dirac delta derivatives with centers in `A`. -/
def IsFourierMeasurableDiracDecomp (A : Set ℝ) (T : 𝓢'(ℝ, ℂ)) : Prop :=
  ∃ (u : ℕ) (a : Fin u → ℂ) (g : Fin u → ℝ → ℂ) (hg : ∀ i, Integrable (g i))
    (j : ℕ) (b : Fin j → ℂ) (m : Fin j → ℕ) (c : Fin j → ℝ) (_ : ∀ k, c k ∈ A),
    T = (∑ i, a i • integrableToTempered (g i) (hg i)) +
      (∑ k, b k • temperedDiracDeriv (m k) (c k))

lemma isFourierMeasurableDiracDecomp_iff (A : Set ℝ) (T : 𝓢'(ℝ, ℂ)) :
    IsFourierMeasurableDiracDecomp A T ↔
      ∃ (u : ℕ) (a : Fin u → ℂ) (g : Fin u → ℝ → ℂ) (hg : ∀ i, Integrable (g i))
        (j : ℕ) (b : Fin j → ℂ) (m : Fin j → ℕ) (c : Fin j → ℝ) (_ : ∀ k, c k ∈ A),
        T = (∑ i, a i • integrableToTempered (g i) (hg i)) +
          (∑ k, b k • temperedDiracDeriv (m k) (c k)) := Iff.rfl

/-- Constructor for `IsFourierMeasurableDiracDecomp` from a single `L¹` term plus a Dirac sum. -/
lemma isFourierMeasurableDiracDecomp_of_integrable_add_sum {A : Set ℝ}
    {m : ℝ → ℂ} (hm : Integrable m) {j : ℕ} (b : Fin j → ℂ) (d : Fin j → ℕ)
    (c : Fin j → ℝ) (hc : ∀ k, c k ∈ A) :
    IsFourierMeasurableDiracDecomp A
      (integrableToTempered m hm + ∑ k, b k • temperedDiracDeriv (d k) (c k)) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ m, fun _ ↦ hm, j, b, d, c, hc, ?_⟩
  simp

/-- Continuous function `f : ℝ → ℂ` satisfies $\mathcal{F} T = f$ in `𝓢'(ℝ, ℂ)`. -/
def HasFourierInverse (T : 𝓢'(ℝ, ℂ)) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ ∀ φ : 𝓢(ℝ, ℂ), (𝓕 T) φ = ∫ y : ℝ, φ y * f y

lemma hasFourierInverse_iff (T : 𝓢'(ℝ, ℂ)) (f : ℝ → ℂ) :
    HasFourierInverse T f ↔ Continuous f ∧ ∀ φ : 𝓢(ℝ, ℂ), (𝓕 T) φ = ∫ y : ℝ, φ y * f y :=
  Iff.rfl

/-- Bridge from `HasFourierInverse` to `𝓓((⊤ : Opens ℝ), ℝ)` via `toDistributionLM`. -/
theorem hasFourierInverse_toDistributionLM {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hf : HasFourierInverse T f) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TemperedDistribution.toDistributionLM (𝓕 T) φ = ∫ y : ℝ, (φ y : ℂ) * f y := by
  rw [TemperedDistribution.toDistributionLM_apply, hf.2]
  simp_rw [TestFunction.toSchwartzCLM_apply]

private lemma integrable_schwartz_mul_of_integrable (φ : 𝓢(ℝ, ℂ))
    {m : ℝ → ℂ} (hm : Integrable m) : Integrable (fun x : ℝ ↦ φ x * m x) := by
  rcases φ.decay 0 0 with ⟨C, _, hC⟩
  exact hm.bdd_mul (c := C) φ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa using hC x)

private lemma integrable_schwartz_mul_cexp_pow (φ : 𝓢(ℝ, ℂ)) (c : ℝ) (d : ℕ) :
    Integrable (fun y : ℝ ↦ φ y *
      (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (y : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ d)) := by
  have h1 : Integrable (fun y : ℝ ↦ (‖y‖ ^ d * ‖φ y‖) * ((2 * Real.pi) ^ d : ℝ)) :=
    ((φ.integrable_pow_mul volume d).norm.congr
      (Filter.Eventually.of_forall fun y ↦ by simp)).mul_const _
  refine h1.mono' (φ.continuous.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop)))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hexp_norm : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (y : ℂ))‖ = 1 :=
    norm_cexp_ofReal_mul_I' (-2 * Real.pi * c * y) (by push_cast; ring)
  have hpow_norm : ‖(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ d‖ =
      ‖y‖ ^ d * (2 * Real.pi) ^ d := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, mul_pow, mul_comm ((2 * Real.pi) ^ d)]
  rw [norm_mul, norm_mul, hexp_norm, one_mul, hpow_norm]
  exact le_of_eq (by ring)

private lemma fourier_integrable_add_dirac_sum_apply {m : ℝ → ℂ} (hm : Integrable m)
    {j : ℕ} (b : Fin j → ℂ) (d : Fin j → ℕ) (c : Fin j → ℝ) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (integrableToTempered m hm + ∑ k, b k • temperedDiracDeriv (d k) (c k))) φ =
      ∫ y : ℝ, φ y * (𝓕 m y + ∑ k, b k *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)) := by
  rw [TemperedDistribution.fourier_apply, add_apply, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.univ,
      (b k • temperedDiracDeriv (d k) (c k)) (𝓕 φ) =
        ∫ y : ℝ, φ y * (b k *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)) := by
    intro k _
    change b k * (𝓕 (temperedDiracDeriv (d k) (c k))) φ = _
    rw [fourier_temperedDiracDeriv_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hint_k : ∀ k ∈ Finset.univ, Integrable (fun y : ℝ ↦ φ y * (b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k))) := fun k _ ↦
    ((integrable_schwartz_mul_cexp_pow φ (c k) (d k)).const_mul (b k)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  rw [← TemperedDistribution.fourier_apply (integrableToTempered m hm) φ,
    fourier_integrableToTempered_apply, Finset.sum_congr rfl hterm,
    ← integral_finsetSum Finset.univ hint_k]
  have hm_int : Integrable (fun y : ℝ ↦ φ y * 𝓕 m y) :=
    ((φ.integrable (μ := volume)).bdd_mul (c := ∫ x : ℝ, ‖m x‖)
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ Real.norm_fourier_le_integral_norm m y)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm]; rfl)
  rw [← integral_add hm_int (MeasureTheory.integrable_finsetSum Finset.univ hint_k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [mul_add, Finset.mul_sum]

private lemma fourier_decomp_apply {A : Set ℝ} {T : 𝓢'(ℝ, ℂ)}
    (hT : IsFourierMeasurableDiracDecomp A T) :
    ∃ (m : ℝ → ℂ) (_ : Integrable m) (j : ℕ) (b : Fin j → ℂ) (d : Fin j → ℕ)
      (c : Fin j → ℝ), (∀ k, c k ∈ A) ∧ ∀ φ : 𝓢(ℝ, ℂ),
        (𝓕 T) φ = ∫ y : ℝ, φ y * (𝓕 m y + ∑ k, b k *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)) := by
  rcases hT with ⟨u, a, g, hg, j, b, d, c, hc, rfl⟩
  let m : ℝ → ℂ := fun x ↦ ∑ i, a i * g i x
  have hm : Integrable m :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ (hg i).const_mul (a i)
  have hsum_eq : (∑ i, a i • integrableToTempered (g i) (hg i)) = integrableToTempered m hm := by
    ext ψ
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      integrableToTempered_apply]
    have hint_i : ∀ i ∈ Finset.univ, Integrable (fun x : ℝ ↦ a i * (ψ x * g i x)) :=
      fun i _ ↦ (integrable_schwartz_mul_of_integrable ψ (hg i)).const_mul (a i)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ hint_i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [m]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨m, hm, j, b, d, c, hc, fun φ ↦ ?_⟩
  rw [hsum_eq]
  exact fourier_integrable_add_dirac_sum_apply hm b d c φ

private lemma continuous_fourier_add_dirac_sum {m : ℝ → ℂ} (hm : Integrable m)
    {j : ℕ} (b : Fin j → ℂ) (d : Fin j → ℕ) (c : Fin j → ℝ) :
    Continuous (fun y : ℝ ↦ 𝓕 m y + ∑ k, b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)) :=
  (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hm).add (continuous_finsetSum _ fun k _ ↦ by fun_prop)

private lemma eq_of_integral_toSchwartzCLM_eq {f F : ℝ → ℂ}
    (hf : Continuous f) (hF : Continuous F)
    (h : ∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ∫ y : ℝ, (TestFunction.toSchwartzCLM ψ) y * f y =
        ∫ y : ℝ, (TestFunction.toSchwartzCLM ψ) y * F y) :
    f = F := by
  refine MeasureTheory.Measure.eq_of_ae_eq (ae_eq_of_integral_contDiff_smul_eq (μ := volume)
    hf.locallyIntegrable hF.locallyIntegrable fun g hg_smooth hg_supp ↦ ?_) hf hF
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg_smooth, hg_supp, fun _ _ ↦ trivial⟩
  calc ∫ y : ℝ, g y • f y
      = ∫ y : ℝ, (TestFunction.toSchwartzCLM ψ) y * f y :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Complex.real_smul, TestFunction.toSchwartzCLM_apply]; rfl)
    _ = ∫ y : ℝ, (TestFunction.toSchwartzCLM ψ) y * F y := h ψ
    _ = ∫ y : ℝ, g y • F y :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only; rw [Complex.real_smul, TestFunction.toSchwartzCLM_apply]; rfl)

/-- Pointwise identification of `f` from `IsFourierMeasurableDiracDecomp` and
`HasFourierInverse` via `ae_eq_of_integral_contDiff_smul_eq` and continuity. -/
theorem hasFourierInverse_eq_fourier_add_dirac_sum {A : Set ℝ} {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hT : IsFourierMeasurableDiracDecomp A T) (hf : HasFourierInverse T f) :
    ∃ (m : ℝ → ℂ) (_ : Integrable m) (j : ℕ) (b : Fin j → ℂ) (d : Fin j → ℕ)
      (c : Fin j → ℝ), (∀ k, c k ∈ A) ∧ ∀ y : ℝ, f y = 𝓕 m y + ∑ k, b k *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k) := by
  rcases fourier_decomp_apply hT with ⟨m, hm, j, b, d, c, hc, hFT⟩
  let F : ℝ → ℂ := fun y ↦ 𝓕 m y + ∑ k, b k *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
    (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)
  have heq : f = F := eq_of_integral_toSchwartzCLM_eq hf.1
    (continuous_fourier_add_dirac_sum hm b d c) fun ψ ↦ by
    rw [← hf.2 (TestFunction.toSchwartzCLM ψ), hFT]
  exact ⟨m, hm, j, b, d, c, hc, fun y ↦ congrFun heq y⟩

/-- Converse bridge from `𝓓((⊤ : Opens ℝ), ℝ)` to `HasFourierInverse` under
`IsFourierMeasurableDiracDecomp`. -/
theorem hasFourierInverse_of_toDistributionLM_of_decomp {A : Set ℝ} {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hT : IsFourierMeasurableDiracDecomp A T) (hf_cont : Continuous f)
    (hpair : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      TemperedDistribution.toDistributionLM (𝓕 T) φ = ∫ y : ℝ, (φ y : ℂ) * f y) :
    HasFourierInverse T f := by
  refine ⟨hf_cont, fun φ ↦ ?_⟩
  rcases fourier_decomp_apply hT with ⟨m, hm, j, b, d, c, _, hFT⟩
  let F : ℝ → ℂ := fun y ↦ 𝓕 m y + ∑ k, b k *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
    (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k)
  have heq : f = F := eq_of_integral_toSchwartzCLM_eq hf_cont
    (continuous_fourier_add_dirac_sum hm b d c) fun ψ ↦ by
    have h1 := hpair ψ
    rw [TemperedDistribution.toDistributionLM_apply] at h1
    simp_rw [TestFunction.toSchwartzCLM_apply]
    rw [← h1]
    simpa only [F, TestFunction.toSchwartzCLM_apply] using hFT (TestFunction.toSchwartzCLM ψ)
  rw [hFT φ, heq]

/-! ### Arithmetic cosets and Theorems 3, 4, and Proposition 3 -/

/-- Equivalence between complex coset membership $a \in h^{-1}/2 + h^{-1}\mathbb{Z}$ and the
real condition $\exists n \in \mathbb{Z}, a = h^{-1}/2 + h^{-1} n$. -/
theorem mem_addZCoset_half_iff (h a : ℝ) :
    (a : ℂ) ∈ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ) ↔
      ∃ n : ℤ, a = h⁻¹ / 2 + h⁻¹ * (n : ℝ) := by
  rw [mem_addZCoset_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, Complex.ofReal_inj.mp (by simpa using hn)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, mod_cast hn⟩⟩

/-- Equivalence between complex coset membership $a \in h^{-1}\mathbb{Z}$ and the real condition
$\exists n \in \mathbb{Z}, a = h^{-1} n$. -/
theorem mem_addZCoset_zero_iff (h a : ℝ) :
    (a : ℂ) ∈ addZCoset (0 : ℂ) ((h⁻¹ : ℝ) : ℂ) ↔ ∃ n : ℤ, a = h⁻¹ * (n : ℝ) := by
  rw [mem_addZCoset_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, Complex.ofReal_inj.mp (by simpa using hn)⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, by simpa using congrArg Complex.ofReal hn⟩⟩

/-- Characterization of real numbers outside $h^{-1}/2 + h^{-1}\mathbb{Z}$. -/
theorem set_not_mem_addZCoset_half_eq (h : ℝ) :
    {a : ℝ | (a : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)} =
      {a : ℝ | ∀ n : ℤ, a ≠ h⁻¹ / 2 + h⁻¹ * (n : ℝ)} := by
  ext a; simp only [Set.mem_ofPred_eq, mem_addZCoset_half_iff, not_exists]

/-- Characterization of real numbers outside $h^{-1}\mathbb{Z}$. -/
theorem set_not_mem_addZCoset_zero_eq (h : ℝ) :
    {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((h⁻¹ : ℝ) : ℂ)} =
      {a : ℝ | ∀ n : ℤ, a ≠ h⁻¹ * (n : ℝ)} := by
  ext a; simp only [Set.mem_ofPred_eq, mem_addZCoset_zero_iff, not_exists]

/-- Characterization of non-integer real numbers as the complement of $\mathbb{Z}$. -/
theorem set_not_mem_addZCoset_zero_one_eq :
    {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((1⁻¹ : ℝ) : ℂ)} =
      {a : ℝ | ∀ n : ℤ, a ≠ (n : ℝ)} := by
  ext a; simp only [Set.mem_ofPred_eq]; rw [mem_addZCoset_zero_iff]; simp

private lemma norm_cexp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have hsplit : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [hsplit, Complex.normSq_add_mul_I]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul_eq_one_sub]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith

private lemma norm_cexp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_cexp_mul_I_sub_one_sq, mul_pow, sq_abs]
  ring

private lemma abs_sin_pi_mul_lt_one {h c : ℝ} (hh : 0 < h)
    (hc : (c : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)) :
    |Real.sin (Real.pi * c * h)| < 1 := by
  rw [mem_addZCoset_half_iff, not_exists] at hc
  refine lt_of_le_of_ne (Real.abs_sin_le_one _) fun heq ↦ ?_
  rcases Real.cos_eq_zero_iff.mp
      (Real.cos_eq_zero_iff_sin_eq.mpr ((abs_eq zero_le_one).mp heq)) with ⟨k, hk⟩
  apply hc k
  have h2 : 2 * c * h = 2 * (k : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  field_simp [hh.ne']
  linarith

private lemma norm_cexp_neg_two_pi_mul_sub_one_lt_two {h c : ℝ} (hh : 0 < h)
    (hc : (c : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)) :
    ‖Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * (h : ℂ)) - 1‖ < 2 := by
  rw [show (-2 * (Real.pi : ℂ) * Complex.I * (c : ℂ)) * (h : ℂ) =
      ((-2 * Real.pi * c * h : ℝ) : ℂ) * Complex.I by push_cast; ring,
    norm_cexp_mul_I_sub_one, show -2 * Real.pi * c * h / 2 = -(Real.pi * c * h) by ring,
    Real.sin_neg, abs_neg]
  linarith [abs_sin_pi_mul_lt_one hh hc]

private lemma tendsto_integral_abs_sin_pow_mul_norm {h : ℝ} (hh : 0 < h)
    {m : ℝ → ℂ} (hm : Integrable m) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, |Real.sin (Real.pi * h * x)| ^ n * ‖m x‖) atTop (𝓝 0) := by
  let S : Set ℝ := Set.range fun k : ℤ ↦ (2 * (k : ℝ) + 1) / (2 * h)
  have hS : ∀ᵐ x ∂volume, x ∉ S := (Set.countable_range _).ae_notMem volume
  have hae_lim : ∀ᵐ x ∂volume,
      Tendsto (fun n : ℕ ↦ |Real.sin (Real.pi * h * x)| ^ n * ‖m x‖) atTop (𝓝 0) := by
    filter_upwards [hS] with x hx
    have hlt : |Real.sin (Real.pi * h * x)| < 1 := by
      refine lt_of_le_of_ne (Real.abs_sin_le_one _) fun heq ↦ hx ?_
      rcases Real.cos_eq_zero_iff.mp
          (Real.cos_eq_zero_iff_sin_eq.mpr ((abs_eq zero_le_one).mp heq)) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h2 : 2 * h * x = 2 * (k : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      dsimp only
      rw [← h2]
      field_simp [hh.ne']
    have hpow : Tendsto (fun n : ℕ ↦ |Real.sin (Real.pi * h * x)| ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
    simpa only [zero_mul] using hpow.mul_const ‖m x‖
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x : ℝ ↦ |Real.sin (Real.pi * h * x)| ^ n * ‖m x‖) volume := fun _ ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hm.norm.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖|Real.sin (Real.pi * h * x)| ^ n * ‖m x‖‖ ≤ ‖m x‖ :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  simpa only [integral_zero] using MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x ↦ ‖m x‖) hmeas hm.norm hbound hae_lim

private lemma isLittleO_two_pow_of_tendsto_div {F : ℕ → ℂ}
    (hF : Tendsto (fun n : ℕ ↦ ‖F n‖ / (2 : ℝ) ^ n) atTop (𝓝 0)) :
    F =o[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hF).2 ε hε] with n hn
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg h2pos.le]
  exact (div_lt_iff₀ h2pos).mp hn |>.le

private lemma isLittleO_of_norm_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {F : ℕ → E₁} {G : ℕ → E₂} {B : ℕ → ℝ}
    (hG : G =o[atTop] B) (heq : ∀ n : ℕ, ‖F n‖ = ‖G n‖) : F =o[atTop] B := by
  rw [← Asymptotics.isLittleO_norm_left] at hG ⊢
  exact hG.congr (fun n ↦ (heq n).symm) (fun _ ↦ rfl)

private lemma centralDiff_fourier_L1_isLittleO {h : ℝ} (hh : 0 < h)
    {m : ℝ → ℂ} (hm : Integrable m) (y : ℝ) :
    (fun n : ℕ ↦ centralDiff h n (fun w ↦ 𝓕 m w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine isLittleO_two_pow_of_tendsto_div ?_
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (tendsto_integral_abs_sin_pow_mul_norm hh hm)
  rw [lemma2_centralDiff_fourier_real hm n h y, div_le_iff₀ (by positivity)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  have h1 : ‖1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ))‖ =
      2 * |Real.sin (Real.pi * h * x)| := by
    rw [norm_sub_rev, show 2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) =
      ((2 * Real.pi * h * x : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_cexp_mul_I_sub_one,
      show 2 * Real.pi * h * x / 2 = Real.pi * h * x by ring]
  have h2 : ‖Complex.exp (-Complex.I * (Real.pi : ℂ) * (h : ℂ) * (x : ℂ) * (n : ℂ))‖ = 1 :=
    norm_cexp_ofReal_mul_I' (-Real.pi * h * x * (n : ℝ)) (by push_cast; ring)
  have h3 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ))‖ = 1 :=
    norm_cexp_ofReal_mul_I' (-2 * Real.pi * y * x) (by push_cast; ring)
  dsimp only
  rw [norm_mul, norm_mul, norm_mul, norm_pow, h1, h2, h3, mul_one, mul_one, mul_pow]
  ring

private lemma forwardDiff_fourier_L1_isLittleO {h : ℝ} (hh : 0 < h)
    {m : ℝ → ℂ} (hm : Integrable m) (y : ℝ) :
    (fun n : ℕ ↦ forwardDiff h n (fun w ↦ 𝓕 m w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine isLittleO_two_pow_of_tendsto_div ?_
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    (tendsto_integral_abs_sin_pow_mul_norm hh hm)
  rw [lemma2_forwardDiff_fourier_real hm n h y, div_le_iff₀ (by positivity)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  have h1 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * h * x)| := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (h : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * h * x : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_cexp_mul_I_sub_one,
      show -2 * Real.pi * h * x / 2 = -(Real.pi * h * x) by ring, Real.sin_neg, abs_neg]
  have h2 : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ))‖ = 1 :=
    norm_cexp_ofReal_mul_I' (-2 * Real.pi * y * x) (by push_cast; ring)
  dsimp only
  rw [norm_mul, norm_mul, norm_pow, h1, h2, mul_one, mul_pow]
  ring

private lemma add_ofReal_mul_re (y r h : ℝ) :
    ((y : ℂ) + (r : ℂ) * (h : ℂ)).re = y + r * h := by
  rw [show (y : ℂ) + (r : ℂ) * (h : ℂ) = ((y + r * h : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

private lemma forwardDiff_fourier_rep_isLittleO {h : ℝ} (hh : 0 < h) (y : ℝ)
    {f m : ℝ → ℂ} (hm : Integrable m) {j : ℕ} (b : Fin j → ℂ) (d : Fin j → ℕ)
    (c : Fin j → ℝ) (hc : ∀ k, (c k : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ))
    (hf : ∀ u : ℝ, f u = 𝓕 m u + ∑ k, b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (u : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k)) :
    (fun n : ℕ ↦ forwardDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  let P : Fin j → Polynomial ℂ := fun k ↦ (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) *
    Polynomial.X) ^ (d k)
  let lam : Fin j → ℂ := fun k ↦ -2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ)
  let G : Fin j → ℕ → ℂ := fun k n ↦
    b k * forwardDiff h n (fun w ↦ (P k).eval w * Complex.exp (lam k * w)) (y : ℂ)
  have hsplit : ∀ n : ℕ, forwardDiff h n (fun w ↦ f w.re) (y : ℂ) =
      forwardDiff h n (fun w ↦ 𝓕 m w.re) (y : ℂ) + ∑ k, G k n := by
    intro n
    have hcongr : forwardDiff h n (fun w ↦ f w.re) (y : ℂ) =
        forwardDiff h n (fun w ↦ 𝓕 m w.re + ∑ k, b k *
          ((P k).eval w * Complex.exp (lam k * w))) (y : ℂ) := by
      refine forwardDiff_congr fun r _ ↦ ?_
      have hre : (((y : ℂ) + (r : ℂ) * (h : ℂ)).re : ℂ) = (y : ℂ) + (r : ℂ) * (h : ℂ) := by
        rw [← Complex.ofReal_natCast r, add_ofReal_mul_re]; push_cast; rfl
      rw [hf]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [P, lam, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hre]; ring
    rw [hcongr]
    change forwardDiff h n ((fun w ↦ 𝓕 m w.re) +
      fun w ↦ ∑ k, b k * ((P k).eval w * Complex.exp (lam k * w))) (y : ℂ) = _
    rw [forwardDiff_add, forwardDiff_finset_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ forwardDiff_const_mul h n (b k) _ _
  simp_rw [hsplit]
  have hsum := Asymptotics.IsLittleO.sum (s := Finset.univ) (A := G) fun k _ ↦
    (forwardDiff_poly_mul_cexp_isLittleO h (P k) (lam k) (y : ℂ)
      (norm_cexp_neg_two_pi_mul_sub_one_lt_two hh (hc k))).const_mul_left (b k)
  have hG : (fun n : ℕ ↦ ∑ k, G k n) = ∑ k, G k := by ext n; simp
  exact (forwardDiff_fourier_L1_isLittleO hh hm y).add (hG ▸ hsum)

private lemma centralDiff_fourier_rep_isLittleO {h : ℝ} (hh : 0 < h) (y : ℝ)
    {f m : ℝ → ℂ} (hm : Integrable m) {j : ℕ} (b : Fin j → ℂ) (d : Fin j → ℕ)
    (c : Fin j → ℝ) (hc : ∀ k, (c k : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ))
    (hf : ∀ u : ℝ, f u = 𝓕 m u + ∑ k, b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (u : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k)) :
    (fun n : ℕ ↦ centralDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  let P : Fin j → Polynomial ℂ := fun k ↦ (Polynomial.C (2 * (Real.pi : ℂ) * Complex.I) *
    Polynomial.X) ^ (d k)
  let lam : Fin j → ℂ := fun k ↦ -2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ)
  let G : Fin j → ℕ → ℂ := fun k n ↦
    b k * centralDiff h n (fun w ↦ (P k).eval w * Complex.exp (lam k * w)) (y : ℂ)
  have hsplit : ∀ n : ℕ, centralDiff h n (fun w ↦ f w.re) (y : ℂ) =
      centralDiff h n (fun w ↦ 𝓕 m w.re) (y : ℂ) + ∑ k, G k n := by
    intro n
    have hcongr : centralDiff h n (fun w ↦ f w.re) (y : ℂ) =
        centralDiff h n (fun w ↦ 𝓕 m w.re + ∑ k, b k *
          ((P k).eval w * Complex.exp (lam k * w))) (y : ℂ) := by
      refine centralDiff_congr fun r _ ↦ ?_
      have hre : (((y : ℂ) + ((n : ℂ) / 2 - (r : ℂ)) * (h : ℂ)).re : ℂ) =
          (y : ℂ) + ((n : ℂ) / 2 - (r : ℂ)) * (h : ℂ) := by
        rw [show (n : ℂ) / 2 - (r : ℂ) = (((n : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ) by push_cast; ring,
          add_ofReal_mul_re]; push_cast; rfl
      rw [hf]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [P, lam, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hre]; ring
    rw [hcongr]
    change centralDiff h n ((fun w ↦ 𝓕 m w.re) +
      fun w ↦ ∑ k, b k * ((P k).eval w * Complex.exp (lam k * w))) (y : ℂ) = _
    rw [centralDiff_add]
    congr 1
    simp_rw [centralDiff_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [G]; rw [centralDiff_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hsplit]
  have hsum := Asymptotics.IsLittleO.sum (s := Finset.univ) (A := G) fun k _ ↦ by
    have hre_lam : (lam k).re = 0 := by
      rw [show lam k = ((-2 * Real.pi * c k : ℝ) : ℂ) * Complex.I by
        dsimp [lam]; push_cast; ring]
      simp
    exact (centralDiff_poly_mul_cexp_isLittleO h (P k) hre_lam (y : ℂ)
      (norm_cexp_neg_two_pi_mul_sub_one_lt_two hh (hc k))).const_mul_left (b k)
  have hG : (fun n : ℕ ↦ ∑ k, G k n) = ∑ k, G k := by ext n; simp
  exact (centralDiff_fourier_L1_isLittleO hh hm y).add (hG ▸ hsum)

/-- If $h > 0$ and $T \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ decomposes into integrable
functions and Dirac derivatives $\delta^{(m)}(x - a)$ with $a \notin h^{-1}/2 + h^{-1}\mathbb{Z}$
such that $\mathcal{F} T = f$ with $f$ continuous, then for every $y \in \mathbb{R}$,
$\Delta_h^n[f](y)$, $\nabla_h^n[f](y)$, and $\delta_h^n[f](y)$ are all $o(2^n)$. -/
theorem theorem3_fourier_diffs {h : ℝ} (hh : 0 < h) {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hT : IsFourierMeasurableDiracDecomp
      {a : ℝ | (a : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)} T)
    (hf : HasFourierInverse T f) (y : ℝ) :
    ((fun n : ℕ ↦ forwardDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
    ((fun n : ℕ ↦ backwardDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
    ((fun n : ℕ ↦ centralDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) := by
  rcases hasFourierInverse_eq_fourier_add_dirac_sum hT hf with
    ⟨m, hm, j, b, d, c, hc, hrep⟩
  have hfwd := forwardDiff_fourier_rep_isLittleO hh y hm b d c hc hrep
  have hcen := centralDiff_fourier_rep_isLittleO hh y hm b d c hc hrep
  have hbwd : (fun n : ℕ ↦ backwardDiff h n (fun w ↦ f w.re) (y : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
    let g : ℝ → ℂ := fun u ↦ f (-u)
    let m_neg : ℝ → ℂ := fun x ↦ m (-x)
    let b_neg : Fin j → ℂ := fun k ↦ b k * (-1 : ℂ) ^ (d k)
    let c_neg : Fin j → ℝ := fun k ↦ -c k
    have hc_neg : ∀ k, (c_neg k : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ) :=
      fun k hk ↦ by
        rcases (mem_addZCoset_half_iff h (c_neg k)).mp hk with ⟨n, hn⟩
        exact hc k ((mem_addZCoset_half_iff h (c k)).mpr
          ⟨-1 - n, by dsimp [c_neg] at hn; push_cast; linarith⟩)
    have hg_rep : ∀ u : ℝ, g u = 𝓕 m_neg u + ∑ k, b_neg k *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c_neg k : ℂ) * (u : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k) := by
      intro u
      dsimp [g, m_neg, b_neg, c_neg]
      rw [hrep (-u), ← Real.fourierInv_eq_fourier_comp_neg m, Real.fourierInv_eq_fourier_neg]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (2 * (Real.pi : ℂ) * Complex.I * ((-u : ℝ) : ℂ)) ^ (d k) =
            (-1 : ℂ) ^ (d k) * (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k) by
          rw [← mul_pow]; congr 1; push_cast; ring,
        show Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * ((-u : ℝ) : ℂ)) =
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((-c k : ℝ) : ℂ) * (u : ℂ)) by
          congr 1; push_cast; ring]
      ring
    have hfg := forwardDiff_fourier_rep_isLittleO hh (-y) hm.comp_neg b_neg d c_neg hc_neg hg_rep
    refine isLittleO_of_norm_eq hfg fun n ↦ ?_
    rw [backwardDiff_eq_forwardDiff, show forwardDiff h n (fun w ↦ f (-w).re) (-(y : ℂ)) =
      forwardDiff h n (fun w ↦ g w.re) ((-y : ℝ) : ℂ) by
      push_cast; exact forwardDiff_congr fun k _ ↦ by simp [g]]
    simp
  exact ⟨hfwd, hbwd, hcen⟩

private lemma norm_cexp_I_pi_div (h r : ℝ) :
    ‖Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ) / (h : ℂ))‖ = 1 :=
  norm_cexp_ofReal_mul_I' (Real.pi * r / h) (by push_cast; ring)

private lemma cexp_I_pi_div_shift {h : ℝ} (hh : h ≠ 0) (y r : ℝ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * ((y + r * h : ℝ) : ℂ) / (h : ℂ)) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (r : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hh]

private lemma cexp_I_pi_mul_nat (k : ℕ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (k : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show Complex.I * (Real.pi : ℂ) * (k : ℂ) = (k : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma forwardDiff_cexp_phase {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (y : ℝ) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y + (k : ℝ) * h)‖ =
      ‖forwardDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ)‖ := by
  have heq : forwardDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ) =
      (-1 : ℂ) ^ n * Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y + (k : ℝ) * h) := by
    rw [forwardDiff_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show ((y : ℂ) + (k : ℂ) * (h : ℂ)).re = y + (k : ℝ) * h by
        rw [← Complex.ofReal_natCast k]; exact add_ofReal_mul_re y k h,
      cexp_I_pi_div_shift hh y (k : ℝ)]
    have hexp_k : Complex.exp (Complex.I * (Real.pi : ℂ) * ((k : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [Complex.ofReal_natCast, cexp_I_pi_mul_nat]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    rw [hexp_k, ← mul_assoc, mul_assoc (n.choose k : ℂ), mul_comm _ ((-1 : ℂ) ^ (n - k))]
    linear_combination (n.choose k : ℂ) * f (y + (k : ℝ) * h) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) * hsign
  rw [heq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_cexp_I_pi_div h y, one_mul]

private lemma backwardDiff_cexp_phase {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (y : ℝ) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y - (k : ℝ) * h)‖ =
      ‖backwardDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ)‖ := by
  have heq : backwardDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y - (k : ℝ) * h) := by
    rw [backwardDiff_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((y : ℂ) - (k : ℂ) * (h : ℂ)).re = y + (-(k : ℝ)) * h by
        rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_natCast k, ← Complex.ofReal_neg]
        exact add_ofReal_mul_re y (-k) h,
      cexp_I_pi_div_shift hh y (-(k : ℝ))]
    have hexp_k : Complex.exp (Complex.I * (Real.pi : ℂ) * ((-(k : ℝ) : ℝ) : ℂ)) =
        (-1 : ℂ) ^ k := by
      rw [Complex.ofReal_neg, Complex.ofReal_natCast, mul_neg, Complex.exp_neg,
        cexp_I_pi_mul_nat, ← inv_pow, inv_neg, inv_one]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    rw [hexp_k, show y + -(k : ℝ) * h = y - (k : ℝ) * h by ring]
    linear_combination (n.choose k : ℂ) * f (y - (k : ℝ) * h) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) * hsign
  rw [heq, norm_mul, norm_cexp_I_pi_div h y, one_mul]

private lemma centralDiff_cexp_phase {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℂ) (y : ℝ) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y + ((n : ℝ) / 2 - (k : ℝ)) * h)‖ =
      ‖centralDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ)‖ := by
  have heq : centralDiff h n (fun w ↦
        Complex.exp (Complex.I * (Real.pi : ℂ) * (w.re : ℂ) / (h : ℂ)) * f w.re) (y : ℂ) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) / 2) *
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y + ((n : ℝ) / 2 - (k : ℝ)) * h) := by
    rw [centralDiff_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((y : ℂ) + ((n : ℂ) / 2 - (k : ℂ)) * (h : ℂ)).re =
        y + ((n : ℝ) / 2 - (k : ℝ)) * h by
        rw [show (n : ℂ) / 2 - (k : ℂ) = (((n : ℝ) / 2 - (k : ℝ) : ℝ) : ℂ) by push_cast; ring]
        exact add_ofReal_mul_re y ((n : ℝ) / 2 - (k : ℝ)) h,
      cexp_I_pi_div_shift hh y ((n : ℝ) / 2 - (k : ℝ))]
    have hexp_k : Complex.exp (Complex.I * (Real.pi : ℂ) * (((n : ℝ) / 2 - (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) / 2) * (-1 : ℂ) ^ k := by
      rw [show Complex.I * (Real.pi : ℂ) * (((n : ℝ) / 2 - (k : ℝ) : ℝ) : ℂ) =
          Complex.I * (Real.pi : ℂ) * (n : ℂ) / 2 - Complex.I * (Real.pi : ℂ) * (k : ℂ) by
          push_cast; ring,
        Complex.exp_sub, cexp_I_pi_mul_nat, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
    have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    rw [hexp_k]
    linear_combination (n.choose k : ℂ) * f (y + ((n : ℝ) / 2 - (k : ℝ)) * h) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (y : ℂ) / (h : ℂ)) *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) / 2) * hsign
  rw [heq, norm_mul, norm_mul, norm_cexp_I_pi_div h y, one_mul,
    norm_cexp_ofReal_mul_I' (Real.pi * (n : ℝ) / 2) (by push_cast; ring), one_mul]

/-- If $h > 0$ and $T \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ decomposes into integrable
functions and Dirac derivatives $\delta^{(m)}(x - a)$ with $a \notin h^{-1}\mathbb{Z}$ such
that $\mathcal{F} T = f$ with $f$ continuous, then for every $y \in \mathbb{R}$,
$\sum_{k=0}^n \binom{n}{k} f(y + kh)$, $\sum_{k=0}^n \binom{n}{k} f(y - kh)$, and
$\sum_{k=0}^n \binom{n}{k} f(y + (\frac{n}{2} - k)h)$ are all $o(2^n)$. -/
theorem theorem4_fourier_binom_sums {h : ℝ} (hh : 0 < h) {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hT : IsFourierMeasurableDiracDecomp
      {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((h⁻¹ : ℝ) : ℂ)} T)
    (hf : HasFourierInverse T f) (y : ℝ) :
    ((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y + (k : ℝ) * h)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
    ((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (y - (k : ℝ) * h)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
    ((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℂ) * f (y + ((n : ℝ) / 2 - (k : ℝ)) * h)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n)) := by
  rcases hasFourierInverse_eq_fourier_add_dirac_sum hT hf with
    ⟨m, hm, j, b, d, c, hc, hrep⟩
  let α : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ)) * f u
  let m' : ℝ → ℂ := fun x ↦ m (x + h⁻¹ / 2)
  have hm' : Integrable m' := hm.comp_add_right (h⁻¹ / 2)
  let c' : Fin j → ℝ := fun k ↦ c k - h⁻¹ / 2
  have hc' : ∀ k, (c' k : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ) := fun k hk ↦ by
    rcases (mem_addZCoset_half_iff h (c' k)).mp hk with ⟨n, hn⟩
    exact hc k ((mem_addZCoset_zero_iff h (c k)).mpr
      ⟨1 + n, by dsimp [c'] at hn; push_cast; linarith⟩)
  let T' : 𝓢'(ℝ, ℂ) := integrableToTempered m' hm' + ∑ k, b k • temperedDiracDeriv (d k) (c' k)
  have hT' : IsFourierMeasurableDiracDecomp
      {a : ℝ | (a : ℂ) ∉ addZCoset ((h⁻¹ / 2 : ℝ) : ℂ) ((h⁻¹ : ℝ) : ℂ)} T' :=
    isFourierMeasurableDiracDecomp_of_integrable_add_sum hm' b d c' hc'
  have hα_rep : ∀ u : ℝ, α u = 𝓕 m' u + ∑ k, b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c' k : ℂ) * (u : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k) := by
    intro u
    dsimp [α]
    rw [hrep u, mul_add, Finset.mul_sum]
    have hm'_eq : Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ)) * 𝓕 m u =
        𝓕 m' u := by
      change _ = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
          (m ∘ fun v ↦ v + h⁻¹ / 2) u
      rw [VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ)
        m (h⁻¹ / 2)]
      dsimp only
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, innerₗ_apply_apply,
        Real.inner_apply]
      congr 2; push_cast; field_simp [hh.ne']
    rw [hm'_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ)) *
        (b k * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (u : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k)) =
      b k * (Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (u : ℂ))) *
        (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)) ^ (d k) by ring,
      ← Complex.exp_add, show Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ) +
        -2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (u : ℂ) =
        -2 * (Real.pi : ℂ) * Complex.I * (c' k : ℂ) * (u : ℂ) by
        dsimp [c']; push_cast; field_simp [hh.ne']; ring]
  have hα_inv : HasFourierInverse T' α := by
    refine ⟨(by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (Complex.I * (Real.pi : ℂ) * (u : ℂ) / (h : ℂ))).mul hf.1, fun φ ↦ ?_⟩
    rw [fourier_integrable_add_dirac_sum_apply hm' b d c' φ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp only; rw [hα_rep u])
  obtain ⟨hfwd, hbwd, hcen⟩ := theorem3_fourier_diffs hh hT' hα_inv y
  exact ⟨isLittleO_of_norm_eq hfwd fun n ↦ forwardDiff_cexp_phase hh.ne' f y n,
    isLittleO_of_norm_eq hbwd fun n ↦ backwardDiff_cexp_phase hh.ne' f y n,
    isLittleO_of_norm_eq hcen fun n ↦ centralDiff_cexp_phase hh.ne' f y n⟩

/-- If $T \in \mathcal{S}'(\mathbb{R}, \mathbb{C})$ decomposes into integrable functions and Dirac
derivatives $\delta^{(m)}(x - a)$ with $a \in \mathbb{R} \setminus \mathbb{Z}$ and
$\mathcal{F} T = f$ with $f$ continuous, then $\sum_{k=0}^n \binom{n}{k} f(k) = o(2^n)$. -/
theorem prop3_binom_sum_isLittleO {T : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hT : IsFourierMeasurableDiracDecomp {a : ℝ | ∀ n : ℤ, a ≠ (n : ℝ)} T)
    (hf : HasFourierInverse T f) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (k : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  rw [← set_not_mem_addZCoset_zero_one_eq] at hT
  simpa using (theorem4_fourier_binom_sums one_pos hT hf 0).1

/-! ### Sharpness identities and counterexamples -/

/-- Exact binomial identity $\sum_{k=0}^n \binom{n}{k} \frac{1}{k+1} = \frac{2^{n+1}-1}{n+1}$. -/
theorem sum_choose_div_add_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (k + 1 : ℝ) =
      ((2 : ℝ) ^ (n + 1) - 1) / (n + 1 : ℝ) := by
  refine eq_div_of_mul_eq (by positivity) ?_
  rw [mul_comm, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n + 1 : ℝ) * ((n.choose k : ℝ) / (k + 1 : ℝ)) = ((n + 1).choose (k + 1) : ℝ) := by
    intro k _
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hk]
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hshift : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) =
      ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq]
    conv_rhs => rw [Finset.sum_range_succ']
    simp
  have hbin : ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℝ) = (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  rw [Finset.sum_congr rfl hterm, hshift, hbin]

private lemma not_isLittleO_of_lower_bound {F : ℕ → ℂ} {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2)
    (hlb : ∀ n : ℕ, (2 : ℝ) ^ n / ((n : ℝ) + 1) ^ d ≤ ‖F n‖) :
    ¬ F =o[atTop] (fun n : ℕ ↦ α ^ n) := by
  intro hlo
  rw [Asymptotics.isLittleO_iff] at hlo
  have h2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d * (α / 2) ^ n := by
    filter_upwards [hlo zero_lt_one] with n hn
    rw [one_mul, Real.norm_of_nonneg (pow_nonneg hα0.le n)] at hn
    have hpow2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow_n : (0 : ℝ) < ((n : ℝ) + 1) ^ d := by positivity
    have hmul : (1 : ℝ) * (2 : ℝ) ^ n ≤ α ^ n * ((n : ℝ) + 1) ^ d := by
      simpa only [one_mul] using (div_le_iff₀ hpow_n).mp ((hlb n).trans hn)
    have hdiv := (le_div_iff₀ hpow2).mpr hmul
    rwa [show α ^ n * ((n : ℝ) + 1) ^ d / (2 : ℝ) ^ n =
      ((n : ℝ) + 1) ^ d * (α / 2) ^ n by rw [div_pow]; ring] at hdiv
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * (α / 2) ^ n) atTop (𝓝 0) := by
    have hsum : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d * (α / 2) ^ n) = fun n : ℕ ↦
        ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * ((n : ℝ) ^ i * (α / 2) ^ n) := by
      ext n; rw [add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]; ring
    rw [hsum]
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range (d + 1)) (a := fun _ ↦ (0 : ℝ)) fun i _ ↦ by
        have hrate : ‖α / 2‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
        simpa only [mul_zero] using (tendsto_const_nhds (x := (d.choose i : ℝ))).mul
          (tendsto_pow_const_mul_const_pow_of_abs_lt_one i hrate))
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim h2]

/-- Sharpness of the $o(2^n)$ threshold for $\sum_{k=0}^n \binom{n}{k} \frac{1}{k+1}$. -/
theorem not_isLittleO_sum_choose_div_add_one {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ¬ (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (k + 1 : ℝ)) =o[atTop]
      (fun n : ℕ ↦ α ^ n) := by
  intro hlo
  let F : ℕ → ℂ := fun n ↦ ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) / (k + 1 : ℝ) : ℝ) : ℂ)
  have hF : F =o[atTop] (fun n : ℕ ↦ α ^ n) :=
    isLittleO_of_norm_eq hlo fun n ↦ by dsimp [F]; rw [Complex.norm_real, Real.norm_eq_abs]
  refine not_isLittleO_of_lower_bound hα0 hα2 (F := F) (d := 1) (fun n ↦ ?_) hF
  dsimp [F]
  rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    sum_choose_div_add_one n, pow_one]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [pow_succ]; linarith

/-- The exponential kernel $g(x) = \pi e^{-2\pi |x|}$ is integrable on $\mathbb{R}$. -/
theorem integrable_pi_mul_exp_neg_two_pi_abs :
    Integrable (fun x : ℝ ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ)) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(2 * Real.pi * |x|))) :=
    TauCeti.integrable_exp_neg_mul_abs (by positivity)
  exact ((hbase.const_mul Real.pi).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 2; ring)).ofReal

/-- Fourier transform of $g(x) = \pi e^{-2\pi |x|}$ equals $(1 + y^2)^{-1}$. -/
theorem fourierComplex_pi_mul_exp_neg_two_pi_abs (y : ℝ) :
    fourierComplex (fun x : ℝ ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ)) (y : ℂ) =
      (1 + (y : ℂ) ^ 2)⁻¹ := by
  rw [fourierComplex_apply]
  let F : ℝ → ℂ := fun x ↦
    ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (x : ℂ))
  have hsplit : (∫ x : ℝ, F x) =
      (∫ x in Set.Iic (0 : ℝ), F x) + (∫ x in Set.Ioi (0 : ℝ), F x) := by
    have hs := integral_add_compl (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ)))
      (integrable_mul_cexp_ofReal integrable_pi_mul_exp_neg_two_pi_abs y)
    simpa only [Set.compl_Iic] using hs.symm
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), F x) =
      (Real.pi : ℂ) * (-1 / (-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) := by
    have hcongr : Set.EqOn F (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp
        ((-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (x : ℂ)))
        (Set.Ioi (0 : ℝ)) := fun x hx ↦ by
      dsimp only [F]; rw [abs_of_pos (Set.mem_Ioi.mp hx)]; push_cast
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
    have hare : (-2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)).re < 0 := by
      simp [Real.pi_pos]
    simpa using integral_exp_mul_complex_Ioi hare 0
  have hIic : (∫ x in Set.Iic (0 : ℝ), F x) =
      (Real.pi : ℂ) * (1 / (2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))) := by
    have hcongr : Set.EqOn F (fun x : ℝ ↦ (Real.pi : ℂ) * Complex.exp
        ((2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) * (x : ℂ)))
        (Set.Iic (0 : ℝ)) := fun x hx ↦ by
      dsimp only [F]; rw [abs_of_nonpos (Set.mem_Iic.mp hx)]; push_cast
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul]
    have hare : 0 < (2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)).re := by
      simp [Real.pi_pos]
    simpa using integral_exp_mul_complex_Iic hare 0
  rw [hsplit, hIic, hIoi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : (1 - Complex.I * (y : ℂ)) ≠ 0 :=
    fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre
  have hd2 : (1 + Complex.I * (y : ℂ)) ≠ 0 :=
    fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre
  rw [show 2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      2 * (Real.pi : ℂ) * (1 - Complex.I * (y : ℂ)) by ring,
    show -2 * (Real.pi : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) =
      -2 * (Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)) by ring]
  calc (Real.pi : ℂ) * (1 / (2 * (Real.pi : ℂ) * (1 - Complex.I * (y : ℂ)))) +
      (Real.pi : ℂ) * (-1 / (-2 * (Real.pi : ℂ) * (1 + Complex.I * (y : ℂ))))
      = ((1 - Complex.I * (y : ℂ))⁻¹ + (1 + Complex.I * (y : ℂ))⁻¹) / 2 := by
          field_simp [hpi, hd1, hd2]
    _ = ((1 - Complex.I * (y : ℂ)) * (1 + Complex.I * (y : ℂ)))⁻¹ := by
          field_simp [hd1, hd2]; ring
    _ = (1 + (y : ℂ) ^ 2)⁻¹ := by
          congr 1
          rw [show (1 - Complex.I * (y : ℂ)) * (1 + Complex.I * (y : ℂ)) =
            1 - Complex.I ^ 2 * (y : ℂ) ^ 2 by ring, Complex.I_sq]; ring

/-- `f(y) = (1 + y^2)⁻¹` satisfies `HasFourierInverse` for the $L^1$ kernel $\pi e^{-2\pi|x|}$. -/
theorem hasFourierInverse_pi_mul_exp_neg_two_pi_abs :
    HasFourierInverse
      (integrableToTempered
        (fun x : ℝ ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ))
        integrable_pi_mul_exp_neg_two_pi_abs)
      (fun y : ℝ ↦ (1 + (y : ℂ) ^ 2)⁻¹) := by
  refine ⟨Continuous.inv₀ (by fun_prop) fun y ↦ ?_, fun φ ↦ ?_⟩
  · exact_mod_cast (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
  · rw [fourier_integrableToTempered_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← fourierComplex_ofReal, fourierComplex_pi_mul_exp_neg_two_pi_abs]

/-- The $L^1$ witness $\pi e^{-2\pi|x|}$ trivially satisfies `IsFourierMeasurableDiracDecomp`. -/
theorem isFourierMeasurableDiracDecomp_pi_mul_exp_neg_two_pi_abs (h : ℝ) :
    IsFourierMeasurableDiracDecomp
      {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((h⁻¹ : ℝ) : ℂ)}
      (integrableToTempered
        (fun x : ℝ ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ))
        integrable_pi_mul_exp_neg_two_pi_abs) := by
  let g : ℝ → ℂ := fun x ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ)
  rw [show integrableToTempered g integrable_pi_mul_exp_neg_two_pi_abs =
    integrableToTempered g integrable_pi_mul_exp_neg_two_pi_abs +
      ∑ _k : Fin 0, (0 : ℂ) • temperedDiracDeriv 0 0 by simp]
  exact isFourierMeasurableDiracDecomp_of_integrable_add_sum
    integrable_pi_mul_exp_neg_two_pi_abs (fun _ : Fin 0 ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    fun k ↦ k.elim0

/-- Genuine $L^1$ inverse-Fourier sharpness witness: for $f(y) = (1 + y^2)^{-1}$,
$\sum_{k=0}^n \binom{n}{k} f(k) \neq o(\alpha^n)$ whenever $0 < \alpha < 2$. -/
theorem not_isLittleO_inv_one_add_sq_binom_sum {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ¬ (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 + (k : ℂ) ^ 2)⁻¹)
      =o[atTop] (fun n : ℕ ↦ α ^ n) := by
  refine not_isLittleO_of_lower_bound hα0 hα2 (d := 2) fun n ↦ ?_
  have hreal_eq : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 + (k : ℂ) ^ 2)⁻¹ =
      ((∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_eq, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hsum_le : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (((n : ℝ) + 1) ^ 2)⁻¹ ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (1 + (k : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : (k : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hden : 1 + (k : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
  refine le_trans (le_of_eq ?_) hsum_le
  rw [← Finset.sum_mul, show ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n by
    exact_mod_cast Nat.sum_range_choose n, div_eq_mul_inv]

/-- Non-excluded Dirac witness: $\delta_0$ has Fourier transform $1$ on $\mathbb{R}$. -/
theorem hasFourierInverse_delta_zero :
    HasFourierInverse (TemperedDistribution.delta (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℂ)) := by
  refine ⟨continuous_const, fun φ ↦ ?_⟩
  rw [TemperedDistribution.fourier_delta_zero,
    MeasureTheory.Measure.toTemperedDistribution_apply (μ := volume)]; simp

/-- $0$ is not excluded from $1^{-1}\mathbb{Z}$. -/
theorem zero_not_mem_not_addZCoset_one :
    (0 : ℝ) ∉ {a : ℝ | ∀ n : ℤ, a ≠ (1 : ℝ)⁻¹ * (n : ℝ)} := by
  rw [← set_not_mem_addZCoset_zero_eq 1, Set.mem_ofPred_eq, not_not, mem_addZCoset_zero_iff]
  exact ⟨0, by simp⟩

/-- Binomial sum $\sum_{k=0}^n \binom{n}{k} \cdot 1 = 2^n$. -/
theorem sum_choose_mul_one_eq (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 : ℂ) = (2 : ℂ) ^ n := by
  simp only [mul_one]; exact_mod_cast Nat.sum_range_choose n

/-- The constant function $f(y) = 1 = \mathcal{F}\delta_0(y)$ violates the $o(2^n)$ conclusion. -/
theorem not_isLittleO_sum_choose_one :
    ¬ (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * (1 : ℂ)) =o[atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  simp_rw [sum_choose_mul_one_eq]
  intro hlo
  rcases (Filter.eventually_atTop.mp ((Asymptotics.isLittleO_iff.mp hlo)
    (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨N, hN⟩
  have h := hN N le_rfl
  rw [norm_pow, Complex.norm_ofNat, Real.norm_of_nonneg (by positivity)] at h
  linarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]

/-- Any distribution `T` satisfying `IsFourierMeasurableDiracDecomp Set.univ T` has a continuous
inverse-Fourier representative, so no such `T` can have `(y + 1)⁻¹` as its inverse Fourier
transform even almost everywhere on `[-2, 0]`. -/
theorem not_ae_eq_fourierDecomp_inv_add_one {T : 𝓢'(ℝ, ℂ)}
    (hT : IsFourierMeasurableDiracDecomp Set.univ T) {f : ℝ → ℂ} (hf : HasFourierInverse T f) :
    ¬ (f =ᵐ[volume.restrict (Set.Icc (-2 : ℝ) 0)] fun y : ℝ ↦ ((y : ℂ) + 1)⁻¹) := by
  intro hae
  rcases hasFourierInverse_eq_fourier_add_dirac_sum hT hf with
    ⟨m, hm, j, b, d, c, _, hrep⟩
  have hf_eq : f = fun y : ℝ ↦ 𝓕 m y + ∑ k, b k *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (c k : ℂ) * (y : ℂ)) *
      (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) ^ (d k) := funext hrep
  have hf_cont : Continuous f := hf_eq ▸ continuous_fourier_add_dirac_sum hm b d c
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hf_cont.norm.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hbound : ∀ y ∈ Set.Icc (-2 : ℝ) 0, ‖f y‖ ≤ M := fun y hy ↦
    (hM₀ (Set.mem_image_of_mem (fun x ↦ ‖f x‖) hy)).trans (le_max_left M₀ 0)
  let r : ℝ := min 1 (M + 1)⁻¹
  have hr_pos : 0 < r := lt_min zero_lt_one (inv_pos.mpr (by linarith))
  have hr_le_one : r ≤ 1 := min_le_left _ _
  have hr_le_inv : r ≤ (M + 1)⁻¹ := min_le_right _ _
  have hae_vol : ∀ᵐ y ∂volume, y ∈ Set.Icc (-2 : ℝ) 0 → f y = ((y : ℂ) + 1)⁻¹ :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hae
  have hex : ∃ y ∈ Set.Ioo (-1 : ℝ) (-1 + r),
      (y ∈ Set.Icc (-2 : ℝ) 0 → f y = ((y : ℂ) + 1)⁻¹) := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Ioo (-1 : ℝ) (-1 + r) ⊆
        {y : ℝ | ¬ (y ∈ Set.Icc (-2 : ℝ) 0 → f y = ((y : ℂ) + 1)⁻¹)} := fun y hy ↦
      not_imp.mpr (hnone y hy)
    have hvol0 : volume (Set.Ioo (-1 : ℝ) (-1 + r)) = 0 :=
      MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.mp hae_vol)
    have hvol_pos : 0 < volume (Set.Ioo (-1 : ℝ) (-1 + r)) := by
      rw [Real.volume_Ioo, show (-1 + r) - (-1 : ℝ) = r by ring]
      exact ENNReal.ofReal_pos.mpr hr_pos
    exact hvol_pos.ne' hvol0
  rcases hex with ⟨y, hy_mem, hy_eq⟩
  have hy_icc : y ∈ Set.Icc (-2 : ℝ) 0 :=
    ⟨by linarith [hy_mem.1], by linarith [hy_mem.2, hr_le_one]⟩
  have hy_eq' : f y = ((y : ℂ) + 1)⁻¹ := hy_eq hy_icc
  have hy1_pos : 0 < y + 1 := by linarith [hy_mem.1]
  have hy1_lt : y + 1 < (M + 1)⁻¹ := lt_of_lt_of_le (by linarith [hy_mem.2]) hr_le_inv
  have hnorm_inv : M + 1 < ‖((y : ℂ) + 1)⁻¹‖ := by
    rw [show ((y : ℂ) + 1) = ((y + 1 : ℝ) : ℂ) by push_cast; ring,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hy1_pos.le]
    exact lt_inv_of_lt_inv₀ hy1_pos hy1_lt
  linarith [hbound y hy_icc, hy_eq' ▸ hnorm_inv]

/-- No `T : 𝓢'(ℝ, ℂ)` with `IsFourierMeasurableDiracDecomp Set.univ T` has `f(y) = (y + 1)⁻¹`
as its inverse Fourier transform. -/
theorem not_hasFourierInverse_inv_add_one :
    ¬ ∃ T : 𝓢'(ℝ, ℂ),
      IsFourierMeasurableDiracDecomp Set.univ T ∧
        HasFourierInverse T (fun y : ℝ ↦ ((y : ℂ) + 1)⁻¹) := by
  rintro ⟨T, hT, hf⟩
  exact not_ae_eq_fourierDecomp_inv_add_one hT hf Filter.EventuallyEq.rfl

private lemma ne_zero_of_fourier_eq_integral {S : 𝓢'(ℝ, ℂ)} {F : ℝ → ℂ} (hF : Continuous F)
    (hFS : ∀ φ : 𝓢(ℝ, ℂ), (𝓕 S) φ = ∫ y : ℝ, φ y * F y) {y₀ : ℝ} (hy₀ : F y₀ ≠ 0) :
    S ≠ 0 := by
  intro hS
  have heq : F = (0 : ℝ → ℂ) := eq_of_integral_toSchwartzCLM_eq hF continuous_zero fun ψ ↦ by
    have h0 : (𝓕 S) (TestFunction.toSchwartzCLM ψ) = 0 := by
      rw [hS, TemperedDistribution.fourier_apply]; rfl
    rw [← hFS (TestFunction.toSchwartzCLM ψ), h0]
    simp
  exact hy₀ (congrFun heq y₀)

/-- Concrete joint non-vacuity witness at $h = 1$, $y = 0$:
$T = \pi e^{-2\pi|x|} + \delta'(x - 1/3)$ combines a nonzero $L^1$ term and a nonzero Dirac
derivative at $a = 1/3 \notin (\frac{1}{2} + \mathbb{Z}) \cup \mathbb{Z}$, with Fourier
transform $f(y) = (1 + y^2)^{-1} + e^{-2\pi i y / 3}(2\pi i y)$. -/
theorem theorem3_theorem4_nonvacuity_witness :
    let g : ℝ → ℂ := fun x ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ)
    let T : 𝓢'(ℝ, ℂ) :=
      integrableToTempered g integrable_pi_mul_exp_neg_two_pi_abs +
        temperedDiracDeriv 1 (1 / 3 : ℝ)
    let f : ℝ → ℂ := fun y ↦
      (1 + (y : ℂ) ^ 2)⁻¹ +
        Complex.exp (-2 * Real.pi * Complex.I * (1 / 3 : ℂ) * y) *
          (2 * Real.pi * Complex.I * y)
    integrableToTempered g integrable_pi_mul_exp_neg_two_pi_abs ≠ 0 ∧
      temperedDiracDeriv 1 (1 / 3 : ℝ) ≠ 0 ∧
      T ≠ 0 ∧
      IsFourierMeasurableDiracDecomp
        {a : ℝ | (a : ℂ) ∉ addZCoset ((1⁻¹ / 2 : ℝ) : ℂ) ((1⁻¹ : ℝ) : ℂ)} T ∧
      IsFourierMeasurableDiracDecomp
        {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((1⁻¹ : ℝ) : ℂ)} T ∧
      HasFourierInverse T f ∧
      (((fun n : ℕ ↦ forwardDiff 1 n (fun w ↦ f w.re) (0 : ℂ)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
        ((fun n : ℕ ↦ backwardDiff 1 n (fun w ↦ f w.re) (0 : ℂ)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
        ((fun n : ℕ ↦ centralDiff 1 n (fun w ↦ f w.re) (0 : ℂ)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n))) ∧
      (((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * f ((0 : ℝ) + (k : ℝ) * 1)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
        ((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * f ((0 : ℝ) - (k : ℝ) * 1)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n)) ∧
        ((fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℂ) * f ((0 : ℝ) + ((n : ℝ) / 2 - (k : ℝ)) * 1)) =o[atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n))) ∧
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * f (k : ℝ)) =o[atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  let g : ℝ → ℂ := fun x ↦ ((Real.pi * Real.exp (-2 * Real.pi * |x|) : ℝ) : ℂ)
  let T₁ : 𝓢'(ℝ, ℂ) := integrableToTempered g integrable_pi_mul_exp_neg_two_pi_abs
  let T₂ : 𝓢'(ℝ, ℂ) := temperedDiracDeriv 1 (1 / 3 : ℝ)
  let T : 𝓢'(ℝ, ℂ) := T₁ + T₂
  let F₂ : ℝ → ℂ := fun y ↦
    Complex.exp (-2 * Real.pi * Complex.I * (1 / 3 : ℂ) * y) * (2 * Real.pi * Complex.I * y)
  let f : ℝ → ℂ := fun y ↦ (1 + (y : ℂ) ^ 2)⁻¹ + F₂ y
  have hT₁_inv : HasFourierInverse T₁ (fun y : ℝ ↦ (1 + (y : ℂ) ^ 2)⁻¹) :=
    hasFourierInverse_pi_mul_exp_neg_two_pi_abs
  have hT₁_ne : T₁ ≠ 0 :=
    ne_zero_of_fourier_eq_integral hT₁_inv.1 hT₁_inv.2 (y₀ := 0) (by norm_num)
  have hF₂_cont : Continuous F₂ := by dsimp [F₂]; fun_prop
  have hFT₂ : ∀ φ : 𝓢(ℝ, ℂ), (𝓕 T₂) φ = ∫ y : ℝ, φ y * F₂ y := fun φ ↦ by
    rw [fourier_temperedDiracDeriv_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F₂]
    push_cast
    rw [pow_one]
  have hT₂_ne : T₂ ≠ 0 := by
    refine ne_zero_of_fourier_eq_integral hF₂_cont hFT₂ (y₀ := 1) ?_
    dsimp only [F₂]
    exact mul_ne_zero (Complex.exp_ne_zero _) (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hmem_half :
      (1 / 3 : ℝ) ∈ {a : ℝ | (a : ℂ) ∉ addZCoset ((1⁻¹ / 2 : ℝ) : ℂ) ((1⁻¹ : ℝ) : ℂ)} := by
    rw [Set.mem_ofPred_eq, mem_addZCoset_half_iff]
    rintro ⟨n, hn⟩
    have h6 : (6 : ℤ) * n = -1 := by exact_mod_cast (by linarith : (6 : ℝ) * (n : ℝ) = -1)
    omega
  have hmem_zero :
      (1 / 3 : ℝ) ∈ {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((1⁻¹ : ℝ) : ℂ)} := by
    rw [Set.mem_ofPred_eq, mem_addZCoset_zero_iff]
    rintro ⟨n, hn⟩
    have h3 : (3 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (n : ℝ) = 1)
    omega
  have hT_half :
      IsFourierMeasurableDiracDecomp
        {a : ℝ | (a : ℂ) ∉ addZCoset ((1⁻¹ / 2 : ℝ) : ℂ) ((1⁻¹ : ℝ) : ℂ)} T := by
    simpa [T, T₁, T₂, g] using isFourierMeasurableDiracDecomp_of_integrable_add_sum
      integrable_pi_mul_exp_neg_two_pi_abs (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ hmem_half)
  have hT_zero :
      IsFourierMeasurableDiracDecomp
        {a : ℝ | (a : ℂ) ∉ addZCoset (0 : ℂ) ((1⁻¹ : ℝ) : ℂ)} T := by
    simpa [T, T₁, T₂, g] using isFourierMeasurableDiracDecomp_of_integrable_add_sum
      integrable_pi_mul_exp_neg_two_pi_abs (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ hmem_zero)
  have hf : HasFourierInverse T f := by
    refine ⟨hT₁_inv.1.add hF₂_cont, fun φ ↦ ?_⟩
    rw [TemperedDistribution.fourier_apply]
    change T₁ (𝓕 φ) + T₂ (𝓕 φ) = _
    rw [← TemperedDistribution.fourier_apply T₁ φ, ← TemperedDistribution.fourier_apply T₂ φ,
      hT₁_inv.2 φ, hFT₂ φ]
    have hint₁ : Integrable (fun y : ℝ ↦ φ y * (1 + (y : ℂ) ^ 2)⁻¹) := by
      refine ((φ.integrable (μ := volume)).bdd_mul (c := 1) hT₁_inv.1.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
      rw [show (1 + (y : ℂ) ^ 2) = ((1 + y ^ 2 : ℝ) : ℂ) by push_cast; ring,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
    have hint₂ : Integrable (fun y : ℝ ↦ φ y * F₂ y) :=
      (integrable_schwartz_mul_cexp_pow φ (1 / 3 : ℝ) 1).congr
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [F₂]; push_cast; rw [pow_one])
    rw [← integral_add hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [f]
    ring
  have hT_ne : T ≠ 0 := ne_zero_of_fourier_eq_integral hf.1 hf.2 (y₀ := 0) (by simp [f, F₂])
  have h3 := theorem3_fourier_diffs one_pos hT_half hf 0
  have h4 := theorem4_fourier_binom_sums one_pos hT_zero hf 0
  have hprop3 := prop3_binom_sum_isLittleO (set_not_mem_addZCoset_zero_one_eq ▸ hT_zero) hf
  exact ⟨hT₁_ne, hT₂_ne, hT_ne, hT_half, hT_zero, hf, h3, h4, hprop3⟩

end Papers.arxiv_2404_04288
