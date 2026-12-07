module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v3),
   https://arxiv.org/abs/2406.04884v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2406_04884.BesselRatio
public import Papers.arxiv_2406_04884.Defs
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Phase Transition for the Generalized Kuramoto Model

Complete analysis of the generalized monochromatic Kuramoto model with interaction potential
`W_k(x) = -cos(k x)` (`k ≥ 1`), zero confining potential (`V = 0`), and coupling `κ = 1` on the
one-dimensional torus `AddCircle (2 * π)`:

- Exact classification of all interval-integrable (in particular `L²([0, 2π])`) stationary states
  up to translation: unique uniform state for `0 < β ≤ 2`, and exactly two translation orbits
  (the uniform state and the shifted nontrivial von Mises Gibbs density) for `β > 2`.
- Continuous phase transition at the critical inverse temperature `β_c = 2`, with uniform, `L²`,
  and narrow convergence of the nontrivial branch to the uniform measure as `β → 2⁺`.
- Global free-energy minimization of the nontrivial stationary state for every `β > 2`, via an
  exact Kullback–Leibler decomposition in terms of `InformationTheory.klFun` and the
  one-dimensional reduced free energy `kuramotoFreeEnergy1D`.
- Narrow convergence of the nontrivial stationary probability measure as `β → +∞` to the equally
  weighted sum of `k` Dirac measures at the minima `2π j / k` (`0 ≤ j < k`) of `W_k`.
- Explicit negative-free-energy counterexamples showing that neither the uniform state nor the
  nontrivial stationary state satisfies `freeEnergy β 1 0 (kuramotoPotential k) ρ = 0`.

## Main declarations

- `kuramotoPotential`, `kuramotoNontrivialDensity`, `kuramotoNontrivialDensity_eq_vonMisesPDFReal`,
  `kuramotoShiftedDensity`, `kuramotoNontrivialMeasure`, `kuramotoFreeEnergy1D`
- `isKirkwoodMonroe_kuramotoNontrivialDensity`, `isStationaryPDE_kuramotoNontrivialDensity`
- `periodicConv_kuramotoPotential`, `kuramoto_stationary_unique_of_le_two`,
  `kuramoto_stationary_classification_of_gt_two`, `kuramotoShiftedDensity_not_ae_eq_uniformDensity`
- `tendsto_kuramotoNontrivialDensity_nhdsGT_two`,
  `tendsto_kuramotoNontrivialDensity_l2_nhdsGT_two`,
  `tendsto_kuramotoNontrivialMeasure_nhdsGT_two`
- `freeEnergy_kuramoto_eq_klFun`, `hasDerivAt_kuramotoFreeEnergy1D`,
  `kuramotoFreeEnergy1D_min`, `kuramotoNontrivialDensity_minimizes_freeEnergy`,
  `freeEnergy_kuramotoNontrivialDensity_lt_uniformDensity`
- `tendsto_kuramotoNontrivialMeasure_atTop`
- `freeEnergy_uniformDensity`, `freeEnergy_uniformDensity_neg`,
  `freeEnergy_kuramotoNontrivialDensity_neg`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v3`):
  Section 2.1, `prop:kura` (generalized Kuramoto model `W(x) = -cos(k x)`), formalized under
  standard Lean axioms.

## Formalization Notes

In `arXiv:2406.04884v3` (`prop:kura`), the stationary-state equation is written as
`F(ρ, β, κ) = 0` (vanishing of the free energy functional itself rather than vanishing of its
first variation / the Kirkwood–Monroe fixed-point equation). For every `β > 0` and `k ≥ 1`, the
uniform stationary state has free energy `-log(2π) / β < 0` (`freeEnergy_uniformDensity_neg`),
and for `β > 2` the nontrivial stationary state has strictly smaller, hence also strictly
negative, free energy (`freeEnergy_kuramotoNontrivialDensity_neg`).
-/

public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

/-! ### Generalized Kuramoto potential and nontrivial stationary density -/

/-- Generalized Kuramoto interaction potential `W_k(x) = -cos(k x)`. -/
noncomputable def kuramotoPotential (k : ℕ) (x : ℝ) : ℝ :=
  -Real.cos ((k : ℝ) * x)

/-- Unfolding identity for `kuramotoPotential`. -/
theorem kuramotoPotential_def (k : ℕ) :
    kuramotoPotential k = fun x ↦ -Real.cos ((k : ℝ) * x) := by
  ext x; rw [kuramotoPotential]

@[simp]
theorem kuramotoPotential_apply (k : ℕ) (x : ℝ) :
    kuramotoPotential k x = -Real.cos ((k : ℝ) * x) := by
  rw [kuramotoPotential]

/-- `kuramotoPotential k` is `2π`-periodic. -/
theorem kuramotoPotential_periodic (k : ℕ) :
    Function.Periodic (kuramotoPotential k) (2 * π) := by
  intro x
  simp only [kuramotoPotential_apply]
  rw [show (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℝ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- `kuramotoPotential k` is smooth (`C^∞`). -/
theorem contDiff_kuramotoPotential (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoPotential k) := by
  rw [kuramotoPotential_def]
  exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg

/-- Nontrivial stationary Gibbs density for the generalized Kuramoto potential `W_k(x) = -cos(k x)`
at inverse temperature `β`, centered at `x = 0`, defined via the canonical von Mises density
`TauCeti.Probability.vonMisesPDFReal`. For `β ≤ 2` it reduces to `uniformDensity`. -/
noncomputable def kuramotoNontrivialDensity (k : ℕ) (β x : ℝ) : ℝ :=
  (2 * π)⁻¹ *
    TauCeti.Probability.vonMisesPDFReal 0 (β * kuramotoOrderParam β)
      (((k : ℝ) * x : ℝ) : AddCircle (2 * π))

/-- Representation of `kuramotoNontrivialDensity` in terms of
`TauCeti.Probability.vonMisesPDFReal`. -/
theorem kuramotoNontrivialDensity_eq_vonMisesPDFReal (k : ℕ) (β x : ℝ) :
    kuramotoNontrivialDensity k β x =
      (2 * π)⁻¹ *
        TauCeti.Probability.vonMisesPDFReal 0 (β * kuramotoOrderParam β)
          (((k : ℝ) * x : ℝ) : AddCircle (2 * π)) := by
  rw [kuramotoNontrivialDensity]

/-- Explicit exponential-cosine formula for `kuramotoNontrivialDensity`. -/
theorem kuramotoNontrivialDensity_def (k : ℕ) (β x : ℝ) :
    kuramotoNontrivialDensity k β x =
      Real.exp (β * kuramotoOrderParam β * Real.cos ((k : ℝ) * x)) /
        (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) := by
  rw [kuramotoNontrivialDensity_eq_vonMisesPDFReal, ← QuotientAddGroup.mk_zero,
    TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Translated nontrivial stationary density `x ↦ kuramotoNontrivialDensity k β (x - x₀)`. -/
noncomputable def kuramotoShiftedDensity (k : ℕ) (β x₀ x : ℝ) : ℝ :=
  kuramotoNontrivialDensity k β (x - x₀)

@[simp]
theorem kuramotoShiftedDensity_apply (k : ℕ) (β x₀ x : ℝ) :
    kuramotoShiftedDensity k β x₀ x = kuramotoNontrivialDensity k β (x - x₀) := by
  rw [kuramotoShiftedDensity]

/-- For `β ≤ 2`, `kuramotoNontrivialDensity k β` coincides with `uniformDensity`. -/
theorem kuramotoNontrivialDensity_of_le_two {k : ℕ} {β : ℝ} (hβ : β ≤ 2) (x : ℝ) :
    kuramotoNontrivialDensity k β x = uniformDensity x := by
  rw [kuramotoNontrivialDensity_def, kuramotoOrderParam_of_le_two hβ]
  simp [Real.besselI_zero, one_div]

private lemma besselIRatio_mul_kuramotoOrderParam_all (β : ℝ) :
    Real.besselIRatio 0 (β * kuramotoOrderParam β) = kuramotoOrderParam β := by
  by_cases hβ : 2 < β
  · exact besselIRatio_mul_kuramotoOrderParam hβ
  · rw [kuramotoOrderParam_of_le_two (not_lt.mp hβ), mul_zero, Real.besselIRatio_zero]

private lemma integral_periodic_sub {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (x₀ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), f (x - x₀) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [intervalIntegral.integral_comp_sub_right (f := f) x₀]
  have hshift := hf.intervalIntegral_add_eq (0 - x₀) 0
  rw [zero_add, show 0 - x₀ + 2 * π = 2 * π - x₀ by ring] at hshift
  exact hshift

private lemma integral_split_three {f : ℝ → ℝ} (hf : Continuous f) (a b c d : ℝ) :
    ∫ x in a..d, f x = (∫ x in a..b, f x) + (∫ x in b..c, f x) + (∫ x in c..d, f x) := by
  rw [intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a b) (hf.intervalIntegrable b c),
    intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable a c) (hf.intervalIntegrable c d)]

private lemma integral_exp_mul_cos_shift {k : ℕ} (hk : k ≠ 0) (z x₀ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.exp (z * Real.cos ((k : ℝ) * (x - x₀))) =
      2 * π * Real.besselI 0 z := by
  have hper : Function.Periodic (fun y ↦ Real.exp (z * Real.cos ((k : ℝ) * y))) (2 * π) := by
    intro y; dsimp only
    rw [show (k : ℝ) * (y + 2 * π) = (k : ℝ) * y + (k : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]
  rw [integral_periodic_sub hper x₀, integral_exp_mul_cos_nat_mul k hk z]

private lemma integral_cos_mul_exp_mul_cos_shift {k : ℕ} (hk : k ≠ 0) (z x₀ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π),
      Real.cos ((k : ℝ) * (x - x₀)) * Real.exp (z * Real.cos ((k : ℝ) * (x - x₀))) =
      2 * π * Real.besselI 1 z := by
  have hper :
      Function.Periodic
        (fun y ↦ Real.cos ((k : ℝ) * y) * Real.exp (z * Real.cos ((k : ℝ) * y))) (2 * π) := by
    intro y; dsimp only
    rw [show (k : ℝ) * (y + 2 * π) = (k : ℝ) * y + (k : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]
  rw [integral_periodic_sub hper x₀, integral_cos_mul_exp_mul_cos_nat_mul k hk z]

/-- `kuramotoNontrivialDensity k β` is `2π`-periodic. -/
theorem kuramotoNontrivialDensity_periodic (k : ℕ) (β : ℝ) :
    Function.Periodic (kuramotoNontrivialDensity k β) (2 * π) := by
  intro x
  rw [kuramotoNontrivialDensity_def, kuramotoNontrivialDensity_def,
    show (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℝ) * (2 * π) by ring,
    Real.cos_add_nat_mul_two_pi]

/-- For `k ≠ 0`, `kuramotoNontrivialDensity k β` is `(2π / k)`-periodic. -/
theorem kuramotoNontrivialDensity_periodic_div {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    Function.Periodic (kuramotoNontrivialDensity k β) (2 * π / (k : ℝ)) := by
  intro x
  rw [kuramotoNontrivialDensity_def, kuramotoNontrivialDensity_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [show (k : ℝ) * (x + 2 * π / (k : ℝ)) = (k : ℝ) * x + 2 * π by field_simp [hk_ne],
    Real.cos_add_two_pi]

/-- `kuramotoNontrivialDensity k β` is continuous. -/
theorem continuous_kuramotoNontrivialDensity (k : ℕ) (β : ℝ) :
    Continuous (kuramotoNontrivialDensity k β) := by
  have h : kuramotoNontrivialDensity k β = fun x ↦
      Real.exp (β * kuramotoOrderParam β * Real.cos ((k : ℝ) * x)) /
        (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) :=
    funext (kuramotoNontrivialDensity_def k β)
  rw [h]; fun_prop

/-- `kuramotoNontrivialDensity k β` is strictly positive everywhere. -/
theorem kuramotoNontrivialDensity_pos (k : ℕ) (β x : ℝ) :
    0 < kuramotoNontrivialDensity k β x := by
  rw [kuramotoNontrivialDensity_def]
  exact div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _))

/-- `kuramotoNontrivialDensity k β` is nonnegative everywhere. -/
theorem kuramotoNontrivialDensity_nonneg (k : ℕ) (β x : ℝ) :
    0 ≤ kuramotoNontrivialDensity k β x :=
  (kuramotoNontrivialDensity_pos k β x).le

/-- `kuramotoNontrivialDensity k β` integrates to `1` over `[0, 2π]` for `k ≠ 0`. -/
theorem integral_kuramotoNontrivialDensity {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), kuramotoNontrivialDensity k β x = 1 := by
  have hden : 2 * π * Real.besselI 0 (β * kuramotoOrderParam β) ≠ 0 :=
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)).ne'
  simp only [kuramotoNontrivialDensity_def, intervalIntegral.integral_div,
    integral_exp_mul_cos_nat_mul k hk, div_self hden]

/-- `kuramotoShiftedDensity k β x₀` is `2π`-periodic. -/
theorem kuramotoShiftedDensity_periodic (k : ℕ) (β x₀ : ℝ) :
    Function.Periodic (kuramotoShiftedDensity k β x₀) (2 * π) := by
  intro x
  simp only [kuramotoShiftedDensity_apply]
  rw [show x + 2 * π - x₀ = (x - x₀) + 2 * π by ring, kuramotoNontrivialDensity_periodic k β]

/-- `kuramotoShiftedDensity k β x₀` is continuous. -/
theorem continuous_kuramotoShiftedDensity (k : ℕ) (β x₀ : ℝ) :
    Continuous (kuramotoShiftedDensity k β x₀) :=
  (continuous_kuramotoNontrivialDensity k β).comp (continuous_id.sub continuous_const)

/-- `kuramotoShiftedDensity k β x₀` is strictly positive everywhere. -/
theorem kuramotoShiftedDensity_pos (k : ℕ) (β x₀ x : ℝ) :
    0 < kuramotoShiftedDensity k β x₀ x :=
  kuramotoNontrivialDensity_pos k β (x - x₀)

/-- `kuramotoShiftedDensity k β x₀` integrates to `1` over `[0, 2π]` for `k ≠ 0`. -/
theorem integral_kuramotoShiftedDensity {k : ℕ} (hk : k ≠ 0) (β x₀ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), kuramotoShiftedDensity k β x₀ x = 1 := by
  simp only [kuramotoShiftedDensity_apply]
  rw [integral_periodic_sub (kuramotoNontrivialDensity_periodic k β) x₀,
    integral_kuramotoNontrivialDensity hk β]

/-- Canonical probability measure on `AddCircle (2 * π)` associated to the nontrivial Kuramoto
stationary density `kuramotoNontrivialDensity k β`. -/
noncomputable def kuramotoNontrivialMeasure (k : ℕ) (hk : 0 < k) (β : ℝ) :
    ProbabilityMeasure (AddCircle (2 * π)) :=
  periodicDensityMeasure (kuramotoNontrivialDensity k β)
    (kuramotoNontrivialDensity_periodic k β)
    (continuous_kuramotoNontrivialDensity k β)
    (kuramotoNontrivialDensity_nonneg k β)
    (integral_kuramotoNontrivialDensity hk.ne' β)

/-- Convolution of `kuramotoPotential k` with any interval-integrable density `ρ` on `[0, 2π]`
reduces to its `k`-th cosine and sine Fourier moments. -/
theorem periodicConv_kuramotoPotential {k : ℕ} {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (x : ℝ) :
    periodicConv (kuramotoPotential k) ρ x =
      -(cosineMoment ρ k * Real.cos ((k : ℝ) * x) + sineMoment ρ k * Real.sin ((k : ℝ) * x)) := by
  rw [periodicConv_def]; dsimp only
  have h1 :
      (fun y : ℝ ↦ kuramotoPotential k (x - y) * ρ y) =
        fun y ↦ -(Real.cos ((k : ℝ) * x) * (Real.cos ((k : ℝ) * y) * ρ y) +
          Real.sin ((k : ℝ) * x) * (Real.sin ((k : ℝ) * y) * ρ y)) := by
    ext y; rw [kuramotoPotential_apply, mul_sub, Real.cos_sub]; ring
  have hcInt : IntervalIntegrable (fun y : ℝ ↦ Real.cos ((k : ℝ) * y) * ρ y) volume 0 (2 * π) :=
    hρ.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ Real.cos ((k : ℝ) * y)).continuousOn
  have hsInt : IntervalIntegrable (fun y : ℝ ↦ Real.sin ((k : ℝ) * y) * ρ y) volume 0 (2 * π) :=
    hρ.continuousOn_mul (by fun_prop : Continuous fun y : ℝ ↦ Real.sin ((k : ℝ) * y)).continuousOn
  rw [h1, intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hcInt.const_mul _) (hsInt.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change -(Real.cos ((k : ℝ) * x) * cosineMoment ρ k +
      Real.sin ((k : ℝ) * x) * sineMoment ρ k) = _
  ring

/-- The `k`-th cosine moment of `kuramotoNontrivialDensity k β` equals `kuramotoOrderParam β`. -/
theorem cosineMoment_kuramotoNontrivialDensity {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    cosineMoment (kuramotoNontrivialDensity k β) k = kuramotoOrderParam β := by
  change ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) * kuramotoNontrivialDensity k β x = _
  have hfn :
      (fun x : ℝ ↦ Real.cos ((k : ℝ) * x) * kuramotoNontrivialDensity k β x) =
        fun x ↦ (Real.cos ((k : ℝ) * x) *
            Real.exp (β * kuramotoOrderParam β * Real.cos ((k : ℝ) * x))) /
          (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) := by
    ext x; rw [kuramotoNontrivialDensity_def]; ring
  rw [hfn, intervalIntegral.integral_div, integral_cos_mul_exp_mul_cos_nat_mul k hk,
    mul_div_mul_left _ _ Real.two_pi_pos.ne', ← besselIRatio_zero_eq_div,
    besselIRatio_mul_kuramotoOrderParam_all]

/-- The `k`-th sine moment of `kuramotoNontrivialDensity k β` vanishes. -/
theorem sineMoment_kuramotoNontrivialDensity {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    sineMoment (kuramotoNontrivialDensity k β) k = 0 := by
  change ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) * kuramotoNontrivialDensity k β x = 0
  have hfn :
      (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) * kuramotoNontrivialDensity k β x) =
        fun x ↦ (Real.sin ((k : ℝ) * x) *
            Real.exp (β * kuramotoOrderParam β * Real.cos ((k : ℝ) * x))) /
          (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) := by
    ext x; rw [kuramotoNontrivialDensity_def]; ring
  rw [hfn, intervalIntegral.integral_div, integral_sin_mul_exp_mul_cos_nat_mul k hk, zero_div]

/-- `kuramotoShiftedDensity k β x₀` solves the Kirkwood–Monroe fixed-point equation for
`kuramotoPotential k`, `V = 0`, `κ = 1`. -/
theorem isKirkwoodMonroe_kuramotoShiftedDensity {k : ℕ} (hk : k ≠ 0) (β x₀ : ℝ) :
    IsKirkwoodMonroe β 1 0 (kuramotoPotential k) (kuramotoShiftedDensity k β x₀) := by
  have hconv : ∀ x, periodicConv (kuramotoPotential k) (kuramotoShiftedDensity k β x₀) x =
      -kuramotoOrderParam β * Real.cos ((k : ℝ) * (x - x₀)) := by
    intro x
    rw [periodicConv_def]; dsimp only
    have hper : Function.Periodic
        (fun y ↦ kuramotoPotential k (x - x₀ - y) * kuramotoNontrivialDensity k β y) (2 * π) := by
      intro y; dsimp only
      rw [show x - x₀ - (y + 2 * π) = (x - x₀ - y) - 2 * π by ring,
        (kuramotoPotential_periodic k).sub_eq, kuramotoNontrivialDensity_periodic k β]
    have hcongr :
        (∫ y in (0 : ℝ)..(2 * π),
          kuramotoPotential k (x - y) * kuramotoShiftedDensity k β x₀ y) =
        ∫ y in (0 : ℝ)..(2 * π),
          kuramotoPotential k (x - x₀ - (y - x₀)) * kuramotoNontrivialDensity k β (y - x₀) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        simp only [kuramotoShiftedDensity_apply]; congr 2; ring
    rw [hcongr, integral_periodic_sub hper x₀]
    change periodicConv (kuramotoPotential k) (kuramotoNontrivialDensity k β) (x - x₀) = _
    rw [periodicConv_kuramotoPotential
      ((continuous_kuramotoNontrivialDensity k β).intervalIntegrable _ _),
      cosineMoment_kuramotoNontrivialDensity hk β, sineMoment_kuramotoNontrivialDensity hk β]
    ring
  intro x
  change kuramotoShiftedDensity k β x₀ x =
    Real.exp (-β * (0 + 1 * periodicConv (kuramotoPotential k) (kuramotoShiftedDensity k β x₀) x)) /
      ∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β *
          (0 + 1 * periodicConv (kuramotoPotential k) (kuramotoShiftedDensity k β x₀) y))
  simp_rw [hconv,
    show ∀ t : ℝ, -β * (0 + 1 * (-kuramotoOrderParam β * Real.cos ((k : ℝ) * (t - x₀)))) =
      β * kuramotoOrderParam β * Real.cos ((k : ℝ) * (t - x₀)) from fun _ ↦ by ring]
  rw [integral_exp_mul_cos_shift hk _ x₀, kuramotoShiftedDensity_apply,
    kuramotoNontrivialDensity_def]

/-- `kuramotoNontrivialDensity k β` solves the Kirkwood–Monroe fixed-point equation. -/
theorem isKirkwoodMonroe_kuramotoNontrivialDensity {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    IsKirkwoodMonroe β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) := by
  have h := isKirkwoodMonroe_kuramotoShiftedDensity hk β 0
  rwa [show kuramotoShiftedDensity k β 0 = kuramotoNontrivialDensity k β from
    funext fun x ↦ by simp] at h

/-- For `β > 0` and `k ≠ 0`, `kuramotoShiftedDensity k β x₀` solves the stationary
McKean–Vlasov PDE. -/
theorem isStationaryPDE_kuramotoShiftedDensity {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 0 < β)
    (x₀ : ℝ) :
    IsStationaryPDE β 1 0 (kuramotoPotential k) (kuramotoShiftedDensity k β x₀) :=
  isStationaryPDE_of_isKirkwoodMonroe hβ.ne' contDiff_const
    ((contDiff_kuramotoPotential k).of_le (by norm_num))
    (continuous_kuramotoShiftedDensity k β x₀)
    (isKirkwoodMonroe_kuramotoShiftedDensity hk β x₀)

/-- For `β > 0` and `k ≠ 0`, `kuramotoNontrivialDensity k β` solves the stationary
McKean–Vlasov PDE. -/
theorem isStationaryPDE_kuramotoNontrivialDensity {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 0 < β) :
    IsStationaryPDE β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) :=
  isStationaryPDE_of_isKirkwoodMonroe hβ.ne' contDiff_const
    ((contDiff_kuramotoPotential k).of_le (by norm_num))
    (continuous_kuramotoNontrivialDensity k β)
    (isKirkwoodMonroe_kuramotoNontrivialDensity hk β)

/-! ### Exact classification of stationary states up to translation -/

/-- Polar representation: for any `k ≠ 0` and `c, s : ℝ`, there is a phase shift `x₀` such that
`c cos(k x) + s sin(k x) = √(c² + s²) cos(k (x - x₀))` for all `x`. -/
theorem exists_phase_shift_cos_sin {k : ℕ} (hk : k ≠ 0) (c s : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ,
      c * Real.cos ((k : ℝ) * x) + s * Real.sin ((k : ℝ) * x) =
        Real.sqrt (c ^ 2 + s ^ 2) * Real.cos ((k : ℝ) * (x - x₀)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  let z : ℂ := ⟨c, s⟩
  refine ⟨Complex.arg z / (k : ℝ), fun x ↦ ?_⟩
  by_cases hz : z = 0
  · have hc : c = 0 := congrArg Complex.re hz
    have hs : s = 0 := congrArg Complex.im hz
    simp [hc, hs]
  · have hnorm : ‖z‖ = Real.sqrt (c ^ 2 + s ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]
      dsimp only [z]; ring_nf
    have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [show (k : ℝ) * (x - Complex.arg z / (k : ℝ)) = (k : ℝ) * x - Complex.arg z by
        field_simp [hk_ne],
      Real.cos_sub, ← hnorm, Complex.cos_arg hz, Complex.sin_arg z]
    field_simp [hnorm_ne]; dsimp only [z]; ring

private lemma kuramoto_ae_gibbs_and_self_consistency {k : ℕ} (hk : k ≠ 0) {β : ℝ}
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroeAE β 1 0 (kuramotoPotential k) ρ) :
    let R := Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)
    ∃ x₀ : ℝ,
      (ρ =ᵐ[volume] fun x ↦
        Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R))) ∧
      R = Real.besselIRatio 0 (β * R) := by
  intro R
  obtain ⟨x₀, hx₀⟩ := exists_phase_shift_cos_sin hk (cosineMoment ρ k) (sineMoment ρ k)
  let q : ℝ → ℝ := fun x ↦
    Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R))
  have hconv : ∀ x, periodicConv (kuramotoPotential k) ρ x =
      -(R * Real.cos ((k : ℝ) * (x - x₀))) := fun x ↦ by
    rw [periodicConv_kuramotoPotential hρ x, hx₀ x]
  have hmap : kirkwoodMonroeMap β 1 0 (kuramotoPotential k) ρ = q := by
    ext x
    change Real.exp (-β * (0 + 1 * periodicConv (kuramotoPotential k) ρ x)) /
      (∫ y in (0 : ℝ)..(2 * π),
        Real.exp (-β * (0 + 1 * periodicConv (kuramotoPotential k) ρ y))) = q x
    simp_rw [hconv,
      show ∀ t : ℝ, -β * (0 + 1 * -(R * Real.cos ((k : ℝ) * (t - x₀)))) =
        β * R * Real.cos ((k : ℝ) * (t - x₀)) from fun _ ↦ by ring]
    rw [integral_exp_mul_cos_shift hk (β * R) x₀]
  have hρ_ae : ρ =ᵐ[volume] q := by
    change ρ =ᵐ[volume] kirkwoodMonroeMap β 1 0 (kuramotoPotential k) ρ at hKM
    rwa [hmap] at hKM
  refine ⟨x₀, hρ_ae, ?_⟩
  have hR_lhs : ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * (x - x₀)) * ρ x = R := by
    have hfn :
        (fun x : ℝ ↦ Real.cos ((k : ℝ) * (x - x₀)) * ρ x) =
          fun x ↦ Real.cos ((k : ℝ) * x₀) * (Real.cos ((k : ℝ) * x) * ρ x) +
            Real.sin ((k : ℝ) * x₀) * (Real.sin ((k : ℝ) * x) * ρ x) := by
      ext x; rw [mul_sub, Real.cos_sub]; ring
    have hcInt : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((k : ℝ) * x)).continuousOn
    have hsInt : IntervalIntegrable (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.sin ((k : ℝ) * x)).continuousOn
    rw [hfn, intervalIntegral.integral_add (hcInt.const_mul _) (hsInt.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h0 := hx₀ x₀
    rw [sub_self, mul_zero, Real.cos_zero, mul_one] at h0
    change Real.cos ((k : ℝ) * x₀) * cosineMoment ρ k +
        Real.sin ((k : ℝ) * x₀) * sineMoment ρ k = R
    linarith
  have hR_rhs :
      ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * (x - x₀)) * q x =
        Real.besselIRatio 0 (β * R) := by
    have hfn :
        (fun x : ℝ ↦ Real.cos ((k : ℝ) * (x - x₀)) * q x) =
          fun x ↦ (Real.cos ((k : ℝ) * (x - x₀)) *
              Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀)))) /
            (2 * π * Real.besselI 0 (β * R)) := by
      ext x; dsimp only [q]; ring
    rw [hfn, intervalIntegral.integral_div, integral_cos_mul_exp_mul_cos_shift hk (β * R) x₀,
      mul_div_mul_left _ _ Real.two_pi_pos.ne', besselIRatio_zero_eq_div]
  have hcongr :
      ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * (x - x₀)) * ρ x =
        ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * (x - x₀)) * q x :=
    intervalIntegral.integral_congr_ae (by filter_upwards [hρ_ae] with x hx _; rw [hx])
  exact hR_lhs.symm.trans (hcongr.trans hR_rhs)

/-- In the subcritical and critical regime `0 < β ≤ 2`, the uniform density is the unique
(almost everywhere) interval-integrable stationary state of the generalized Kuramoto model. -/
theorem kuramoto_stationary_unique_of_le_two {k : ℕ} (hk : k ≠ 0) {β : ℝ}
    (hβ : 0 < β) (hβ2 : β ≤ 2) {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroeAE β 1 0 (kuramotoPotential k) ρ) :
    ρ =ᵐ[volume] uniformDensity := by
  obtain ⟨x₀, hρ_ae, hR_eq⟩ := kuramoto_ae_gibbs_and_self_consistency hk hρ hKM
  set R := Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)
  have hR0 : R = 0 := kuramoto_root_eq_zero_of_le_two hβ hβ2 (Real.sqrt_nonneg _) hR_eq.symm
  filter_upwards [hρ_ae] with x hx
  rw [hx, hR0]
  simp [Real.besselI_zero, one_div]

/-- In the supercritical regime `β > 2`, every interval-integrable stationary state of the
generalized Kuramoto model is almost everywhere equal either to `uniformDensity` or to a
translation `kuramotoShiftedDensity k β x₀`. -/
theorem kuramoto_stationary_classification_of_gt_two {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 2 < β)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroeAE β 1 0 (kuramotoPotential k) ρ) :
    ρ =ᵐ[volume] uniformDensity ∨ ∃ x₀ : ℝ, ρ =ᵐ[volume] kuramotoShiftedDensity k β x₀ := by
  obtain ⟨x₀, hρ_ae, hR_eq⟩ := kuramoto_ae_gibbs_and_self_consistency hk hρ hKM
  set R := Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)) with
      hR0 | hR_pos
  · left
    have hR_zero : R = 0 := hR0.symm
    filter_upwards [hρ_ae] with x hx
    rw [hx, hR_zero]
    simp [Real.besselI_zero, one_div]
  · right
    have hR_val : R = kuramotoOrderParam β := kuramotoOrderParam_unique hβ hR_pos hR_eq.symm
    refine ⟨x₀, ?_⟩
    filter_upwards [hρ_ae] with x hx
    rw [hx, hR_val, kuramotoShiftedDensity_apply, kuramotoNontrivialDensity_def]

/-- For `β > 2` and `k ≠ 0`, every translated nontrivial stationary density is strictly
non-constant and therefore not almost everywhere equal to `uniformDensity`. -/
theorem kuramotoShiftedDensity_not_ae_eq_uniformDensity {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 2 < β)
    (x₀ : ℝ) :
    ¬ kuramotoShiftedDensity k β x₀ =ᵐ[volume] uniformDensity := by
  intro hae
  have heq : kuramotoShiftedDensity k β x₀ = uniformDensity :=
    ((continuous_kuramotoShiftedDensity k β x₀).ae_eq_iff_eq volume continuous_const).mp hae
  have hval : kuramotoShiftedDensity k β x₀ x₀ =
      kuramotoShiftedDensity k β x₀ (x₀ + π / (k : ℝ)) := by
    rw [congrFun heq x₀, congrFun heq (x₀ + π / (k : ℝ))]; rfl
  simp only [kuramotoShiftedDensity_apply, kuramotoNontrivialDensity_def] at hval
  have hden : 0 < 2 * π * Real.besselI 0 (β * kuramotoOrderParam β) :=
    mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)
  have hexp := (div_left_inj₀ hden.ne').mp hval
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [show (k : ℝ) * (x₀ - x₀) = 0 by ring,
    show (k : ℝ) * (x₀ + π / (k : ℝ) - x₀) = π by field_simp [hk_ne]; ring,
    Real.cos_zero, Real.cos_pi] at hexp
  have hlin := Real.exp_injective hexp
  have hpos : 0 < β * kuramotoOrderParam β := mul_pos (by linarith) (kuramotoOrderParam_pos hβ)
  linarith

/-- For `β > 2` and `k ≠ 0`, `kuramotoNontrivialDensity k β` is distinct from `uniformDensity`. -/
theorem kuramotoNontrivialDensity_ne_uniformDensity {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 2 < β) :
    kuramotoNontrivialDensity k β ≠ uniformDensity := by
  intro heq
  apply kuramotoShiftedDensity_not_ae_eq_uniformDensity hk hβ 0
  exact EventuallyEq.of_eq (funext fun x ↦ by simpa using congrFun heq x)

/-! ### Continuous phase transition at `β_c = 2` -/

/-- As `β → 2⁺`, `kuramotoNontrivialDensity k β` converges uniformly on `ℝ` to `uniformDensity`. -/
theorem tendsto_kuramotoNontrivialDensity_nhdsGT_two (k : ℕ) :
    TendstoUniformly (fun β ↦ kuramotoNontrivialDensity k β) uniformDensity (𝓝[>] 2) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let z : ℝ → ℝ := fun β ↦ β * kuramotoOrderParam β
  have hz : Tendsto z (𝓝[>] 2) (𝓝 0) := by
    have h1 : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 2) (𝓝 2) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [z] using h1.mul tendsto_kuramotoOrderParam_nhdsGT_two
  have hI0_cont : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  have hI0 : Tendsto (fun β ↦ 2 * π * Real.besselI 0 (z β)) (𝓝[>] 2) (𝓝 (2 * π)) := by
    have ht := (hI0_cont.tendsto 0).comp hz
    rw [Real.besselI_zero] at ht
    simpa [Function.comp_def] using ht.const_mul (2 * π)
  have hL :
      Tendsto (fun β ↦ Real.exp (-|z β|) / (2 * π * Real.besselI 0 (z β)))
        (𝓝[>] 2) (𝓝 (2 * π)⁻¹) := by
    have hnum : Tendsto (fun β ↦ Real.exp (-|z β|)) (𝓝[>] 2) (𝓝 1) := by
      have h0 : Tendsto (fun β ↦ -|z β|) (𝓝[>] 2) (𝓝 0) := by simpa using hz.abs.neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    have hd := hnum.div hI0 Real.two_pi_pos.ne'
    rw [one_div] at hd
    exact hd
  have hU :
      Tendsto (fun β ↦ Real.exp (|z β|) / (2 * π * Real.besselI 0 (z β)))
        (𝓝[>] 2) (𝓝 (2 * π)⁻¹) := by
    have hnum : Tendsto (fun β ↦ Real.exp (|z β|)) (𝓝[>] 2) (𝓝 1) := by
      have h0 : Tendsto (fun β ↦ |z β|) (𝓝[>] 2) (𝓝 0) := by simpa using hz.abs
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
    have hd := hnum.div hI0 Real.two_pi_pos.ne'
    rw [one_div] at hd
    exact hd
  filter_upwards [(Metric.tendsto_nhds.mp hL) ε hε, (Metric.tendsto_nhds.mp hU) ε hε] with
      β hLβ hUβ x
  have hden : 0 < 2 * π * Real.besselI 0 (z β) :=
    mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)
  have hcos_abs : |z β * Real.cos ((k : ℝ) * x)| ≤ |z β| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hlower :
      Real.exp (-|z β|) / (2 * π * Real.besselI 0 (z β)) ≤ kuramotoNontrivialDensity k β x := by
    rw [kuramotoNontrivialDensity_def]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_of_abs_le hcos_abs)) hden.le
  have hupper :
      kuramotoNontrivialDensity k β x ≤ Real.exp (|z β|) / (2 * π * Real.besselI 0 (z β)) := by
    rw [kuramotoNontrivialDensity_def]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (le_of_abs_le hcos_abs)) hden.le
  rw [Real.dist_eq, abs_lt] at hLβ hUβ ⊢
  simp only [uniformDensity_apply]
  constructor <;> linarith

/-- As `β → 2⁺`, the `L²([0, 2π])` squared distance between `kuramotoNontrivialDensity k β` and
`uniformDensity` converges to `0`. -/
theorem tendsto_kuramotoNontrivialDensity_l2_nhdsGT_two (k : ℕ) :
    Tendsto
      (fun β ↦ ∫ x in (0 : ℝ)..(2 * π), (kuramotoNontrivialDensity k β x - uniformDensity x) ^ 2)
      (𝓝[>] 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := Real.sqrt (ε / (4 * π))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  filter_upwards [(Metric.tendstoUniformly_iff.mp
      (tendsto_kuramotoNontrivialDensity_nhdsGT_two k)) η hη] with β hβ
  have hcont : Continuous (fun x ↦ (kuramotoNontrivialDensity k β x - uniformDensity x) ^ 2) :=
    ((continuous_kuramotoNontrivialDensity k β).sub continuous_const).pow 2
  have hnn :
      0 ≤ ∫ x in (0 : ℝ)..(2 * π), (kuramotoNontrivialDensity k β x - uniformDensity x) ^ 2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hle :
      (∫ x in (0 : ℝ)..(2 * π), (kuramotoNontrivialDensity k β x - uniformDensity x) ^ 2) ≤
        2 * π * η ^ 2 := by
    rw [show 2 * π * η ^ 2 = ∫ _ in (0 : ℝ)..(2 * π), η ^ 2 by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun x _ ↦ ?_
    have hx := hβ x
    rw [Real.dist_eq, abs_sub_comm] at hx
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx.le 2
  have hhalf : 2 * π * η ^ 2 = ε / 2 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ ε / (4 * π))]
    field_simp [Real.pi_pos.ne']; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- As `β → 2⁺`, `kuramotoNontrivialMeasure k hk β` converges narrowly to the normalized Haar
probability measure on `AddCircle (2 * π)`. -/
theorem tendsto_kuramotoNontrivialMeasure_nhdsGT_two (k : ℕ) (hk : 0 < k) :
    Tendsto (fun β ↦ kuramotoNontrivialMeasure k hk β) (𝓝[>] 2)
      (𝓝 (@AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩).toProbabilityMeasure) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim :
      ∫ θ, f θ ∂((@AddCircle.haarAddCircle (2 * π) ⟨Real.two_pi_pos⟩).toProbabilityMeasure :
          Measure (AddCircle (2 * π))) =
        ∫ x in (0 : ℝ)..(2 * π), f (x : AddCircle (2 * π)) * uniformDensity x := by
    rw [Measure.coe_toProbabilityMeasure, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := 2 * π) 0 f, zero_add, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [uniformDensity_apply, mul_comm]
  rw [hlim, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := ‖f‖ + 1
  have hM : 0 < M := by positivity
  let η : ℝ := ε / (4 * π * M)
  have hη : 0 < η := by positivity
  filter_upwards [(Metric.tendstoUniformly_iff.mp
      (tendsto_kuramotoNontrivialDensity_nhdsGT_two k)) η hη] with β hβ
  rw [kuramotoNontrivialMeasure, integral_periodicDensityMeasure, Real.dist_eq]
  have hf_cont : Continuous (fun x : ℝ ↦ f (x : AddCircle (2 * π))) :=
    f.continuous.comp continuous_quotient_mk'
  have hi1 : IntervalIntegrable
      (fun x ↦ f (x : AddCircle (2 * π)) * kuramotoNontrivialDensity k β x) volume 0 (2 * π) :=
    (hf_cont.mul (continuous_kuramotoNontrivialDensity k β)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun x ↦ f (x : AddCircle (2 * π)) * uniformDensity x) volume 0 (2 * π) :=
    (hf_cont.mul continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hbound :
      |∫ x in (0 : ℝ)..(2 * π),
        (f (x : AddCircle (2 * π)) * kuramotoNontrivialDensity k β x -
          f (x : AddCircle (2 * π)) * uniformDensity x)| ≤ 2 * π * (M * η) := by
    calc _ ≤ ∫ x in (0 : ℝ)..(2 * π),
            |f (x : AddCircle (2 * π)) * kuramotoNontrivialDensity k β x -
              f (x : AddCircle (2 * π)) * uniformDensity x| :=
          intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (M * η) := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (((hf_cont.mul (continuous_kuramotoNontrivialDensity k β)).sub
              (hf_cont.mul continuous_const)).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ ↦ ?_
          rw [← mul_sub, abs_mul]
          have hfn : |f (x : AddCircle (2 * π))| ≤ M := by
            have := f.norm_coe_le_norm (x : AddCircle (2 * π))
            rw [Real.norm_eq_abs] at this; linarith
          have hdx := hβ x; rw [Real.dist_eq, abs_sub_comm] at hdx
          exact mul_le_mul hfn hdx.le (abs_nonneg _) hM.le
      _ = 2 * π * (M * η) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hval : 2 * π * (M * η) = ε / 2 := by
    dsimp only [η]; field_simp [Real.pi_pos.ne', hM.ne']; ring
  linarith

/-! ### Global free-energy minimization for `β > 2` -/

/-- One-dimensional reduced free energy `R ↦ R² / 2 - β⁻¹ log(2π I₀(β R))` for the generalized
Kuramoto model. -/
noncomputable def kuramotoFreeEnergy1D (β R : ℝ) : ℝ :=
  R ^ 2 / 2 - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * R))

/-- Unfolding identity for `kuramotoFreeEnergy1D`. -/
theorem kuramotoFreeEnergy1D_def (β R : ℝ) :
    kuramotoFreeEnergy1D β R = R ^ 2 / 2 - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * R)) := by
  rw [kuramotoFreeEnergy1D]

/-- Exact Kullback–Leibler decomposition of the Kuramoto free energy for any probability density
`ρ` on `[0, 2π]` with finite entropy. -/
theorem freeEnergy_kuramoto_eq_klFun {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : β ≠ 0)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π))
    (x₀ : ℝ)
    (hx₀ : ∀ x : ℝ,
      cosineMoment ρ k * Real.cos ((k : ℝ) * x) + sineMoment ρ k * Real.sin ((k : ℝ) * x) =
        Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2) *
          Real.cos ((k : ℝ) * (x - x₀))) :
    let R := Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)
    let q : ℝ → ℝ := fun x ↦
      Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R))
    freeEnergy β 1 0 (kuramotoPotential k) ρ =
      β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x)) +
        kuramotoFreeEnergy1D β R := by
  intro R q
  have hden_pos : 0 < 2 * π * Real.besselI 0 (β * R) :=
    mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)
  have hq_pos : ∀ x, 0 < q x := fun x ↦ div_pos (Real.exp_pos _) hden_pos
  have hq_cont : Continuous q := by
    change Continuous (fun x ↦
      Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R)))
    fun_prop
  have hq_int : ∫ x in (0 : ℝ)..(2 * π), q x = 1 := by
    change ∫ x in (0 : ℝ)..(2 * π),
      Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R)) = 1
    rw [intervalIntegral.integral_div, integral_exp_mul_cos_shift hk (β * R) x₀,
      div_self hden_pos.ne']
  have hlogq : ∀ x, Real.log (q x) =
      β * R * Real.cos ((k : ℝ) * (x - x₀)) - Real.log (2 * π * Real.besselI 0 (β * R)) := by
    intro x
    dsimp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hden_pos.ne', Real.log_exp]
  have hcos_int :
      ∫ x in (0 : ℝ)..(2 * π), (R * Real.cos ((k : ℝ) * (x - x₀))) * ρ x = R ^ 2 := by
    have hfn : (fun x : ℝ ↦ (R * Real.cos ((k : ℝ) * (x - x₀))) * ρ x) =
        fun x ↦ cosineMoment ρ k * (Real.cos ((k : ℝ) * x) * ρ x) +
          sineMoment ρ k * (Real.sin ((k : ℝ) * x) * ρ x) := by
      ext x; rw [← hx₀ x]; ring
    have hcInt : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((k : ℝ) * x)).continuousOn
    have hsInt : IntervalIntegrable (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop : Continuous fun x : ℝ ↦ Real.sin ((k : ℝ) * x)).continuousOn
    rw [hfn, intervalIntegral.integral_add (hcInt.const_mul _) (hsInt.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change cosineMoment ρ k * cosineMoment ρ k + sineMoment ρ k * sineMoment ρ k = R ^ 2
    rw [Real.sq_sqrt (by positivity)]; ring
  have hdouble :
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        kuramotoPotential k (x - y) * ρ x * ρ y) = -(R ^ 2) := by
    have hinner :
        (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * π), kuramotoPotential k (x - y) * ρ x * ρ y) =
          fun x ↦ -((R * Real.cos ((k : ℝ) * (x - x₀))) * ρ x) := by
      ext x
      rw [show (fun y : ℝ ↦ kuramotoPotential k (x - y) * ρ x * ρ y) =
          fun y ↦ ρ x * (kuramotoPotential k (x - y) * ρ y) by ext y; ring,
        intervalIntegral.integral_const_mul]
      change ρ x * periodicConv (kuramotoPotential k) ρ x = _
      rw [periodicConv_kuramotoPotential hρ x, hx₀ x]; ring
    rw [hinner, intervalIntegral.integral_neg, hcos_int]
  have hlogq_cont : Continuous (fun x ↦ Real.log (q x)) := by simp_rw [hlogq]; fun_prop
  have hρ_logq_int : IntervalIntegrable (fun x ↦ ρ x * Real.log (q x)) volume 0 (2 * π) :=
    hρ.mul_continuousOn hlogq_cont.continuousOn
  have hρ_logq_val :
      ∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (q x) =
        β * R ^ 2 - Real.log (2 * π * Real.besselI 0 (β * R)) := by
    have h1 : IntervalIntegrable
        (fun x : ℝ ↦ (R * Real.cos ((k : ℝ) * (x - x₀))) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul
        (by fun_prop : Continuous fun x : ℝ ↦ R * Real.cos ((k : ℝ) * (x - x₀))).continuousOn
    rw [show (fun x : ℝ ↦ ρ x * Real.log (q x)) =
        fun x ↦ β * ((R * Real.cos ((k : ℝ) * (x - x₀))) * ρ x) -
          Real.log (2 * π * Real.besselI 0 (β * R)) * ρ x by ext x; rw [hlogq x]; ring,
      intervalIntegral.integral_sub (h1.const_mul _) (hρ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_int, hρ_int, mul_one]
  have hkl_int :
      ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
        (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) -
          (β * R ^ 2 - Real.log (2 * π * Real.besselI 0 (β * R))) := by
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
          ∫ x in (0 : ℝ)..(2 * π), (ρ x * Real.log (ρ x) - ρ x * Real.log (q x) + q x - ρ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx
      rw [InformationTheory.klFun_apply]
      rcases eq_or_lt_of_le (hρ_nn x hx) with h0 | hpos
      · rw [← h0]; simp
      · rw [Real.log_div hpos.ne' (hq_pos x).ne']; field_simp [(hq_pos x).ne']
    rw [hcongr,
      intervalIntegral.integral_sub ((hρ_log.sub hρ_logq_int).add (hq_cont.intervalIntegrable _ _))
        hρ,
      intervalIntegral.integral_add (hρ_log.sub hρ_logq_int) (hq_cont.intervalIntegrable _ _),
      intervalIntegral.integral_sub hρ_log hρ_logq_int, hρ_logq_val, hq_int, hρ_int]
    ring
  change β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) +
      (∫ x in (0 : ℝ)..(2 * π), (0 : ℝ → ℝ) x * ρ x) +
      (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        kuramotoPotential k (x - y) * ρ x * ρ y) = _
  rw [hkl_int, kuramotoFreeEnergy1D_def, hdouble]
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero]
  field_simp [hβ]; ring

/-- Derivative of the reduced Kuramoto free energy on `(0, ∞)`. -/
theorem hasDerivAt_kuramotoFreeEnergy1D {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    HasDerivAt (kuramotoFreeEnergy1D β)
      (R * (1 - β * Real.besselIRatioDiv 0 (β * R))) R := by
  have hbr_pos : 0 < β * R := mul_pos hβ hR
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) R R := by
    convert (hasDerivAt_pow 2 R).div_const 2 using 1; ring
  have hmul : HasDerivAt (fun r : ℝ ↦ β * r) β R := by simpa using (hasDerivAt_id R).const_mul β
  have hb0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 (β * R)) (β * R) := by
    simpa using Real.hasDerivAt_besselI 0 hbr_pos.ne'
  have hden_ne : 2 * π * Real.besselI 0 (β * R) ≠ 0 :=
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)).ne'
  have hlog :
      HasDerivAt (fun r : ℝ ↦ Real.log (2 * π * Real.besselI 0 (β * r)))
        (2 * π * (Real.besselI 1 (β * R) * β) / (2 * π * Real.besselI 0 (β * R))) R :=
    ((hb0.comp R hmul).const_mul (2 * π)).log hden_ne
  have hfull :
      HasDerivAt (kuramotoFreeEnergy1D β)
        (R - β⁻¹ * (2 * π * (Real.besselI 1 (β * R) * β) /
          (2 * π * Real.besselI 0 (β * R)))) R := by
    have heq : kuramotoFreeEnergy1D β =
        fun r ↦ r ^ 2 / 2 - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * r)) :=
      funext (kuramotoFreeEnergy1D_def β)
    rw [heq]; exact hsq.sub (hlog.const_mul β⁻¹)
  convert hfull using 1
  rw [Real.besselIRatioDiv_eq_div 0 hbr_pos.ne', besselIRatio_zero_eq_div]
  have hI0_ne : Real.besselI 0 (β * R) ≠ 0 := (Real.besselI_zero_left_pos _).ne'
  field_simp [hβ.ne', hR.ne', Real.two_pi_pos.ne', hI0_ne]

/-- For `β > 2`, `kuramotoOrderParam β` is the unique global minimizer of `kuramotoFreeEnergy1D β`
on `[0, ∞)` (strict inequality for `R ≠ kuramotoOrderParam β`). -/
theorem kuramotoFreeEnergy1D_strict_min {β R : ℝ} (hβ : 2 < β) (hR : 0 ≤ R)
    (hne : R ≠ kuramotoOrderParam β) :
    kuramotoFreeEnergy1D β (kuramotoOrderParam β) < kuramotoFreeEnergy1D β R := by
  have hβ_pos : 0 < β := by linarith
  have hRβ_pos : 0 < kuramotoOrderParam β := kuramotoOrderParam_pos hβ
  have hI0_cont : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  have hcont : Continuous (kuramotoFreeEnergy1D β) := by
    rw [show kuramotoFreeEnergy1D β =
        fun r ↦ r ^ 2 / 2 - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * r)) from
      funext (kuramotoFreeEnergy1D_def β)]
    refine ((continuous_pow 2).div_const 2).sub (continuous_const.mul ?_)
    exact (continuous_const.mul (hI0_cont.comp (continuous_const.mul continuous_id))).log
      fun _ ↦ (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)).ne'
  have hdiv_eq : Real.besselIRatioDiv 0 (β * kuramotoOrderParam β) = β⁻¹ := by
    rw [Real.besselIRatioDiv_eq_div 0 (mul_pos hβ_pos hRβ_pos).ne',
      besselIRatio_mul_kuramotoOrderParam hβ]
    field_simp [hβ_pos.ne', hRβ_pos.ne']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn (kuramotoFreeEnergy1D β) (Set.Icc 0 (kuramotoOrderParam β)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hasDerivAt_kuramotoFreeEnergy1D hβ_pos hr.1).deriv]
      have hdiv_gt : β⁻¹ < Real.besselIRatioDiv 0 (β * r) := by
        rw [← hdiv_eq]
        exact strictAntiOn_besselIRatioDiv_zero (mul_pos hβ_pos hr.1) (mul_pos hβ_pos hRβ_pos)
          (mul_lt_mul_of_pos_left hr.2 hβ_pos)
      have h1lt : 1 < β * Real.besselIRatioDiv 0 (β * r) := by
        have := mul_lt_mul_of_pos_left hdiv_gt hβ_pos
        rwa [mul_inv_cancel₀ hβ_pos.ne'] at this
      nlinarith [hr.1]
    exact hanti ⟨hR, hlt.le⟩ ⟨hRβ_pos.le, le_rfl⟩ hlt
  · have hmono : StrictMonoOn (kuramotoFreeEnergy1D β) (Set.Ici (kuramotoOrderParam β)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun r hr ↦ ?_
      rw [interior_Ici] at hr
      have hr_pos : 0 < r := lt_trans hRβ_pos hr
      rw [(hasDerivAt_kuramotoFreeEnergy1D hβ_pos hr_pos).deriv]
      have hdiv_lt : Real.besselIRatioDiv 0 (β * r) < β⁻¹ := by
        rw [← hdiv_eq]
        exact strictAntiOn_besselIRatioDiv_zero (mul_pos hβ_pos hRβ_pos) (mul_pos hβ_pos hr_pos)
          (mul_lt_mul_of_pos_left hr hβ_pos)
      have hlt1 : β * Real.besselIRatioDiv 0 (β * r) < 1 := by
        have := mul_lt_mul_of_pos_left hdiv_lt hβ_pos
        rwa [mul_inv_cancel₀ hβ_pos.ne'] at this
      nlinarith [hr_pos]
    exact hmono le_rfl hgt.le hgt

/-- For `β > 2` and every `R ≥ 0`, `kuramotoFreeEnergy1D β (kuramotoOrderParam β) ≤
kuramotoFreeEnergy1D β R`. -/
theorem kuramotoFreeEnergy1D_min {β R : ℝ} (hβ : 2 < β) (hR : 0 ≤ R) :
    kuramotoFreeEnergy1D β (kuramotoOrderParam β) ≤ kuramotoFreeEnergy1D β R := by
  by_cases hne : R = kuramotoOrderParam β
  · rw [hne]
  · exact (kuramotoFreeEnergy1D_strict_min hβ hR hne).le

/-- Exact value of the free energy at `kuramotoNontrivialDensity k β`. -/
theorem freeEnergy_kuramotoNontrivialDensity_eq {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : β ≠ 0) :
    freeEnergy β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) =
      kuramotoFreeEnergy1D β (kuramotoOrderParam β) := by
  have hcont := continuous_kuramotoNontrivialDensity k β
  have hlog_cont : Continuous (fun x ↦
      kuramotoNontrivialDensity k β x * Real.log (kuramotoNontrivialDensity k β x)) :=
    hcont.mul (hcont.log fun x ↦ (kuramotoNontrivialDensity_pos k β x).ne')
  have hR_nonneg : 0 ≤ kuramotoOrderParam β := by
    by_cases h : 2 < β
    · exact (kuramotoOrderParam_pos h).le
    · rw [kuramotoOrderParam_of_le_two (not_lt.mp h)]
  have hcos := cosineMoment_kuramotoNontrivialDensity hk β
  have hsin := sineMoment_kuramotoNontrivialDensity hk β
  have hR_eq :
      Real.sqrt (cosineMoment (kuramotoNontrivialDensity k β) k ^ 2 +
        sineMoment (kuramotoNontrivialDensity k β) k ^ 2) = kuramotoOrderParam β := by
    rw [hcos, hsin, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hR_nonneg]
  have hx₀ : ∀ x : ℝ,
      cosineMoment (kuramotoNontrivialDensity k β) k * Real.cos ((k : ℝ) * x) +
        sineMoment (kuramotoNontrivialDensity k β) k * Real.sin ((k : ℝ) * x) =
      Real.sqrt (cosineMoment (kuramotoNontrivialDensity k β) k ^ 2 +
        sineMoment (kuramotoNontrivialDensity k β) k ^ 2) * Real.cos ((k : ℝ) * (x - 0)) := by
    intro x; rw [hR_eq, hcos, hsin]; simp
  have hkl := freeEnergy_kuramoto_eq_klFun hk hβ (hcont.intervalIntegrable _ _)
    (fun x _ ↦ kuramotoNontrivialDensity_nonneg k β x)
    (integral_kuramotoNontrivialDensity hk β) (hlog_cont.intervalIntegrable _ _) 0 hx₀
  dsimp only at hkl
  rw [hR_eq] at hkl
  have hfun : ∀ x,
      Real.exp (β * kuramotoOrderParam β * Real.cos ((k : ℝ) * (x - 0))) /
          (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) =
        kuramotoNontrivialDensity k β x := fun x ↦ by
    rw [sub_zero, kuramotoNontrivialDensity_def]
  simp_rw [hfun] at hkl
  have hzero :
      (∫ x in (0 : ℝ)..(2 * π), kuramotoNontrivialDensity k β x *
        InformationTheory.klFun
          (kuramotoNontrivialDensity k β x / kuramotoNontrivialDensity k β x)) = 0 := by
    have : (fun x ↦ kuramotoNontrivialDensity k β x *
        InformationTheory.klFun
          (kuramotoNontrivialDensity k β x / kuramotoNontrivialDensity k β x)) = fun _ ↦ 0 := by
      ext x
      rw [div_self (kuramotoNontrivialDensity_pos k β x).ne', InformationTheory.klFun_one, mul_zero]
    rw [this, intervalIntegral.integral_zero]
  rw [hkl, hzero, mul_zero, zero_add]

/-- Global free-energy minimization: for `β > 2` and `k ≠ 0`, `kuramotoNontrivialDensity k β`
minimizes the Kuramoto free energy over all probability densities on `[0, 2π]` with finite
entropy. -/
theorem kuramotoNontrivialDensity_minimizes_freeEnergy {k : ℕ} (hk : k ≠ 0) {β : ℝ} (hβ : 2 < β)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π)) :
    freeEnergy β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) ≤
      freeEnergy β 1 0 (kuramotoPotential k) ρ := by
  have hβ_pos : 0 < β := by linarith
  obtain ⟨x₀, hx₀⟩ := exists_phase_shift_cos_sin hk (cosineMoment ρ k) (sineMoment ρ k)
  have hkl := freeEnergy_kuramoto_eq_klFun hk hβ_pos.ne' hρ hρ_nn hρ_int hρ_log x₀ hx₀
  dsimp only at hkl
  set R := Real.sqrt (cosineMoment ρ k ^ 2 + sineMoment ρ k ^ 2)
  let q : ℝ → ℝ := fun x ↦
    Real.exp (β * R * Real.cos ((k : ℝ) * (x - x₀))) / (2 * π * Real.besselI 0 (β * R))
  have hkl_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) := by
    refine intervalIntegral.integral_nonneg Real.two_pi_pos.le fun x hx ↦ ?_
    have hq_pos : 0 < q x :=
      div_pos (Real.exp_pos _) (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _))
    exact mul_nonneg hq_pos.le (InformationTheory.klFun_nonneg (div_nonneg (hρ_nn x hx) hq_pos.le))
  have hmin : kuramotoFreeEnergy1D β (kuramotoOrderParam β) ≤ kuramotoFreeEnergy1D β R :=
    kuramotoFreeEnergy1D_min hβ (Real.sqrt_nonneg _)
  rw [freeEnergy_kuramotoNontrivialDensity_eq hk hβ_pos.ne', hkl]
  have hterm : 0 ≤ β⁻¹ * ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) :=
    mul_nonneg (inv_nonneg.mpr hβ_pos.le) hkl_nn
  dsimp only [q] at hterm
  linarith

/-- Exact free energy of the uniform stationary density for `kuramotoPotential k` (`k ≠ 0`). -/
theorem freeEnergy_uniformDensity (β : ℝ) (k : ℕ) (hk : k ≠ 0) :
    freeEnergy β 1 0 (kuramotoPotential k) uniformDensity = -Real.log (2 * π) / β := by
  change β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), uniformDensity x * Real.log (uniformDensity x)) +
      (∫ x in (0 : ℝ)..(2 * π), (0 : ℝ → ℝ) x * uniformDensity x) +
      (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        kuramotoPotential k (x - y) * uniformDensity x * uniformDensity y) = _
  have hconv0 : ∀ x, periodicConv (kuramotoPotential k) uniformDensity x = 0 := by
    intro x
    have hunif : IntervalIntegrable uniformDensity volume 0 (2 * π) :=
      (continuous_const : Continuous uniformDensity).intervalIntegrable _ _
    rw [periodicConv_kuramotoPotential hunif]
    have hc : cosineMoment uniformDensity k = 0 := by
      change ∫ t in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * t) * (2 * π)⁻¹ = 0
      rw [intervalIntegral.integral_mul_const, integral_cos_nat_mul hk, zero_mul]
    have hs : sineMoment uniformDensity k = 0 := by
      change ∫ t in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * t) * (2 * π)⁻¹ = 0
      rw [intervalIntegral.integral_mul_const, integral_sin_nat_mul, zero_mul]
    rw [hc, hs]; ring
  have hdouble :
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        kuramotoPotential k (x - y) * uniformDensity x * uniformDensity y) = 0 := by
    have hinner :
        (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * π),
          kuramotoPotential k (x - y) * uniformDensity x * uniformDensity y) = fun _ ↦ 0 := by
      ext x
      rw [show (fun y : ℝ ↦ kuramotoPotential k (x - y) * uniformDensity x * uniformDensity y) =
          fun y ↦ uniformDensity x * (kuramotoPotential k (x - y) * uniformDensity y) by
            ext y; ring,
        intervalIntegral.integral_const_mul]
      change uniformDensity x * periodicConv (kuramotoPotential k) uniformDensity x = 0
      rw [hconv0 x, mul_zero]
    rw [hinner, intervalIntegral.integral_zero]
  rw [hdouble, mul_zero, add_zero]
  simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero,
    uniformDensity_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.log_inv]
  field_simp [Real.two_pi_pos.ne']

/-- For `β > 2` and `k ≠ 0`, `kuramotoNontrivialDensity k β` has strictly lower free energy than
`uniformDensity`. -/
theorem freeEnergy_kuramotoNontrivialDensity_lt_uniformDensity {k : ℕ} (hk : k ≠ 0) {β : ℝ}
    (hβ : 2 < β) :
    freeEnergy β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) <
      freeEnergy β 1 0 (kuramotoPotential k) uniformDensity := by
  have hβ_pos : 0 < β := by linarith
  rw [freeEnergy_kuramotoNontrivialDensity_eq hk hβ_pos.ne', freeEnergy_uniformDensity β k hk]
  have h0 : kuramotoFreeEnergy1D β 0 = -Real.log (2 * π) / β := by
    rw [kuramotoFreeEnergy1D_def, mul_zero, Real.besselI_zero]
    simp [div_eq_inv_mul]
  rw [← h0]
  exact kuramotoFreeEnergy1D_strict_min hβ le_rfl (kuramotoOrderParam_pos hβ).ne

/-! ### Narrow convergence as `β → +∞` -/

private lemma integral_kuramotoNontrivialDensity_symm_period {k : ℕ} (hk : k ≠ 0) (β : ℝ) :
    ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)), kuramotoNontrivialDensity k β y = (k : ℝ)⁻¹ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hden : 2 * π * Real.besselI 0 (β * kuramotoOrderParam β) ≠ 0 :=
    (mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)).ne'
  simp only [kuramotoNontrivialDensity_def, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_mul_left
      (f := fun θ ↦ Real.exp (β * kuramotoOrderParam β * Real.cos θ)) hk_ne,
    show (k : ℝ) * -(π / (k : ℝ)) = -π by field_simp [hk_ne],
    show (k : ℝ) * (π / (k : ℝ)) = π by field_simp [hk_ne], smul_eq_mul]
  have hI0 :
      ∫ θ in (-π)..π, Real.exp (β * kuramotoOrderParam β * Real.cos θ) =
        2 * π * Real.besselI 0 (β * kuramotoOrderParam β) := by
    simpa using Real.integral_exp_mul_cos_mul_cos (β * kuramotoOrderParam β) 0
  rw [hI0, mul_div_cancel_right₀ _ hden]

private lemma kuramoto_tail_mass_bound {z η : ℝ} (hz : 0 ≤ z) (hη0 : 0 < η) (hηpi : η < π) :
    ((∫ θ in (-π)..(-η), Real.exp (z * Real.cos θ)) +
        (∫ θ in η..π, Real.exp (z * Real.cos θ))) / (2 * π * Real.besselI 0 z) ≤
      (2 * π / η) * Real.exp (-(z * (Real.cos (η / 2) - Real.cos η))) := by
  set D : ℝ := ∫ θ in (-π)..π, Real.exp (z * Real.cos θ)
  have hD_eq : D = 2 * π * Real.besselI 0 z := by
    simpa using Real.integral_exp_mul_cos_mul_cos z 0
  have hD_pos : 0 < D := by
    rw [hD_eq]; exact mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos z)
  have hcont : Continuous (fun θ ↦ Real.exp (z * Real.cos θ)) := by fun_prop
  have htail_pt : ∀ {θ : ℝ}, η ≤ |θ| → |θ| ≤ π →
      Real.exp (z * Real.cos θ) ≤ Real.exp (z * Real.cos η) := by
    intro θ h1 h2
    have hcos : Real.cos θ ≤ Real.cos η := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hη0.le, hηpi.le⟩ ⟨abs_nonneg θ, h2⟩ h1
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos hz)
  have hleft :
      (∫ θ in (-π)..(-η), Real.exp (z * Real.cos θ)) ≤ (π - η) * Real.exp (z * Real.cos η) := by
    rw [show (π - η) * Real.exp (z * Real.cos η) =
        ∫ _ in (-π)..(-η), Real.exp (z * Real.cos η) by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ ↦ ?_
    have habs : |θ| = -θ := abs_of_neg (by linarith [hθ.2])
    exact htail_pt (by linarith [hθ.2]) (by linarith [hθ.1])
  have hright :
      (∫ θ in η..π, Real.exp (z * Real.cos θ)) ≤ (π - η) * Real.exp (z * Real.cos η) := by
    rw [show (π - η) * Real.exp (z * Real.cos η) =
        ∫ _ in η..π, Real.exp (z * Real.cos η) by rw [intervalIntegral.integral_const, smul_eq_mul]]
    refine intervalIntegral.integral_mono_on hηpi.le
      (hcont.intervalIntegrable _ _) intervalIntegrable_const fun θ hθ ↦ ?_
    have habs : |θ| = θ := abs_of_pos (by linarith [hθ.1])
    exact htail_pt (by linarith [hθ.1]) (by linarith [hθ.2])
  have hD_lower : η * Real.exp (z * Real.cos (η / 2)) ≤ D := by
    have hmid :
        η * Real.exp (z * Real.cos (η / 2)) ≤
          ∫ θ in (-(η / 2))..(η / 2), Real.exp (z * Real.cos θ) := by
      rw [show η * Real.exp (z * Real.cos (η / 2)) =
          ∫ _ in (-(η / 2))..(η / 2), Real.exp (z * Real.cos (η / 2)) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (hcont.intervalIntegrable _ _) fun θ hθ ↦ ?_
      have hcos : Real.cos (η / 2) ≤ Real.cos θ := by
        rw [← Real.cos_abs θ]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg θ, by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]⟩
          ⟨by linarith, by linarith⟩ (abs_le.mpr ⟨hθ.1, hθ.2⟩)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos hz)
    have hsplit := integral_split_three hcont (-π) (-(η / 2)) (η / 2) π
    have hn1 : 0 ≤ ∫ θ in (-π)..(-(η / 2)), Real.exp (z * Real.cos θ) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
    have hn2 : 0 ≤ ∫ θ in (η / 2)..π, Real.exp (z * Real.cos θ) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
    linarith
  have hnum_le :
      (∫ θ in (-π)..(-η), Real.exp (z * Real.cos θ)) +
          (∫ θ in η..π, Real.exp (z * Real.cos θ)) ≤ 2 * π * Real.exp (z * Real.cos η) := by
    have : 0 ≤ 2 * η * Real.exp (z * Real.cos η) := by positivity
    linarith
  rw [← hD_eq]
  calc _ ≤ (2 * π * Real.exp (z * Real.cos η)) / D :=
        div_le_div_of_nonneg_right hnum_le hD_pos.le
    _ ≤ (2 * π * Real.exp (z * Real.cos η)) / (η * Real.exp (z * Real.cos (η / 2))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lower
    _ = (2 * π / η) * (Real.exp (z * Real.cos η) / Real.exp (z * Real.cos (η / 2))) := by ring
    _ = (2 * π / η) * Real.exp (-(z * (Real.cos (η / 2) - Real.cos η))) := by
        rw [← Real.exp_sub]; congr 2; ring

private lemma kuramoto_integral_split {k : ℕ} (hk : 0 < k) (β : ℝ) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g (2 * π)) (hg_cont : Continuous g) :
    ∫ x in (0 : ℝ)..(2 * π), g x * kuramotoNontrivialDensity k β x =
      ∑ j ∈ Finset.range k,
        ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)),
          g (y + 2 * π * (j : ℝ) / (k : ℝ)) * kuramotoNontrivialDensity k β y := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let ρ := kuramotoNontrivialDensity k β
  have hprod_per : Function.Periodic (fun x ↦ g x * ρ x) (2 * π) := fun x ↦ by
    dsimp only [ρ]; rw [hg_per x, kuramotoNontrivialDensity_periodic k β x]
  have hprod_cont : Continuous (fun x ↦ g x * ρ x) :=
    hg_cont.mul (continuous_kuramotoNontrivialDensity k β)
  let a : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - 1) * π / (k : ℝ)
  have ha0 : a 0 = -(π / (k : ℝ)) := by simp only [a, Nat.cast_zero]; ring
  have hak : a k = -(π / (k : ℝ)) + 2 * π := by simp only [a]; field_simp [hk_ne]; ring
  have hshift := hprod_per.intervalIntegral_add_eq 0 (-(π / (k : ℝ)))
  rw [zero_add] at hshift
  rw [hshift, ← hak]
  nth_rw 1 [← ha0]
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun j _ ↦ hprod_cont.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let xj : ℝ := 2 * π * (j : ℝ) / (k : ℝ)
  have hsub := intervalIntegral.integral_comp_add_right
    (a := -(π / (k : ℝ))) (b := π / (k : ℝ)) (f := fun x ↦ g x * ρ x) xj
  rw [show -(π / (k : ℝ)) + xj = a j by dsimp only [a, xj]; ring,
    show π / (k : ℝ) + xj = a (j + 1) by dsimp only [a, xj]; push_cast; ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  congr 1
  dsimp only [ρ, xj]
  rw [kuramotoNontrivialDensity_def, kuramotoNontrivialDensity_def,
    show (k : ℝ) * (y + 2 * π * (j : ℝ) / (k : ℝ)) = (k : ℝ) * y + (j : ℝ) * (2 * π) by
      field_simp [hk_ne],
    Real.cos_add_nat_mul_two_pi]

private lemma kuramoto_narrow_term_bound {k : ℕ} (hk : 0 < k) (β : ℝ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) {M ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ_lt : δ < π / (k : ℝ)) (hg_bound : ∀ x, |g x| ≤ M)
    {xj : ℝ} (hosc : ∀ y, |y| ≤ δ → |g (y + xj) - g xj| ≤ ε / 2) :
    let ρ := kuramotoNontrivialDensity k β
    |∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)), (g (y + xj) - g xj) * ρ y| ≤
      (ε / 2) * (k : ℝ)⁻¹ +
        2 * M * ((∫ y in (-(π / (k : ℝ)))..(-δ), ρ y) + (∫ y in δ..(π / (k : ℝ)), ρ y)) := by
  intro ρ
  have hρ_cont : Continuous ρ := continuous_kuramotoNontrivialDensity k β
  have hρ_nn : ∀ x, 0 ≤ ρ x := kuramotoNontrivialDensity_nonneg k β
  have hρ_symm := integral_kuramotoNontrivialDensity_symm_period hk.ne' β
  have hφ_cont : Continuous (fun y : ℝ ↦ (g (y + xj) - g xj) * ρ y) :=
    ((hg_cont.comp (continuous_id.add continuous_const)).sub continuous_const).mul hρ_cont
  have hmid_le : |∫ y in (-δ)..δ, (g (y + xj) - g xj) * ρ y| ≤ (ε / 2) * (k : ℝ)⁻¹ := by
    have hmid1 :
        |∫ y in (-δ)..δ, (g (y + xj) - g xj) * ρ y| ≤ (ε / 2) * ∫ y in (-δ)..δ, ρ y := by
      rw [← intervalIntegral.integral_const_mul]
      calc _ ≤ ∫ y in (-δ)..δ, |(g (y + xj) - g xj) * ρ y| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ y in (-δ)..δ, (ε / 2) * ρ y := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (hφ_cont.abs.intervalIntegrable _ _)
              ((hρ_cont.const_mul _).intervalIntegrable _ _) fun y hy ↦ ?_
            rw [abs_mul, abs_of_nonneg (hρ_nn y)]
            exact mul_le_mul_of_nonneg_right (hosc y (abs_le.mpr hy)) (hρ_nn y)
    have hmid2 : (∫ y in (-δ)..δ, ρ y) ≤ (k : ℝ)⁻¹ := by
      have hs := integral_split_three hρ_cont (-(π / (k : ℝ))) (-δ) δ (π / (k : ℝ))
      have hn1 : 0 ≤ ∫ y in (-(π / (k : ℝ)))..(-δ), ρ y :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hρ_nn _
      have hn2 : 0 ≤ ∫ y in δ..(π / (k : ℝ)), ρ y :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ hρ_nn _
      linarith [hρ_symm]
    exact le_trans hmid1 (mul_le_mul_of_nonneg_left hmid2 (half_pos hε).le)
  have htail : ∀ a b : ℝ, a ≤ b →
      |∫ y in a..b, (g (y + xj) - g xj) * ρ y| ≤ 2 * M * ∫ y in a..b, ρ y := fun a b hab ↦ by
    calc _ ≤ ∫ y in a..b, |(g (y + xj) - g xj) * ρ y| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ y in a..b, (2 * M) * ρ y := by
          refine intervalIntegral.integral_mono_on hab
            (hφ_cont.abs.intervalIntegrable _ _)
            ((hρ_cont.const_mul _).intervalIntegrable _ _) fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          have hgb : |g (y + xj) - g xj| ≤ 2 * M := by
            calc |g (y + xj) - g xj| ≤ |g (y + xj)| + |g xj| := abs_sub _ _
              _ ≤ M + M := add_le_add (hg_bound _) (hg_bound _)
              _ = 2 * M := (two_mul M).symm
          exact mul_le_mul_of_nonneg_right hgb (hρ_nn y)
      _ = 2 * M * ∫ y in a..b, ρ y := intervalIntegral.integral_const_mul _ _
  have hsplit := integral_split_three hφ_cont (-(π / (k : ℝ))) (-δ) δ (π / (k : ℝ))
  have hleft := htail (-(π / (k : ℝ))) (-δ) (by linarith)
  have hright := htail δ (π / (k : ℝ)) hδ_lt.le
  rw [hsplit]
  have htri1 := abs_add_le
    ((∫ y in (-(π / (k : ℝ)))..(-δ), (g (y + xj) - g xj) * ρ y) +
      ∫ y in (-δ)..δ, (g (y + xj) - g xj) * ρ y)
    (∫ y in δ..(π / (k : ℝ)), (g (y + xj) - g xj) * ρ y)
  have htri2 := abs_add_le
    (∫ y in (-(π / (k : ℝ)))..(-δ), (g (y + xj) - g xj) * ρ y)
    (∫ y in (-δ)..δ, (g (y + xj) - g xj) * ρ y)
  linarith

/-- Narrow convergence as `β → +∞`: the nontrivial Kuramoto stationary probability measure on
`AddCircle (2 * π)` converges narrowly to the equally weighted sum of `k` Dirac measures at the
minima `2π j / k` (`0 ≤ j < k`) of `W_k(x) = -cos(k x)`. -/
theorem tendsto_kuramotoNontrivialMeasure_atTop (k : ℕ) (hk : 0 < k) :
    Tendsto (fun β ↦ kuramotoNontrivialMeasure k hk β) atTop
      (𝓝 (equidistributedDiracMeasure k hk)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let g : ℝ → ℝ := fun x ↦ f (x : AddCircle (2 * π))
  have hg_cont : Continuous g := f.continuous.comp continuous_quotient_mk'
  have hg_per : Function.Periodic g (2 * π) := fun x ↦ by
    dsimp only [g]; rw [AddCircle.coe_add_period]
  have hg_bound : ∀ x, |g x| ≤ ‖f‖ + 1 := fun x ↦ by
    have h := f.norm_coe_le_norm (x : AddCircle (2 * π))
    rw [Real.norm_eq_abs] at h; linarith
  rw [integral_equidistributedDiracMeasure k hk f f.continuous, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn :
      UniformContinuousOn g (Set.Icc (-π) (3 * π)))) (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ₀ / 2) (π / (2 * (k : ℝ)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hδ_lt_pk : δ < π / (k : ℝ) :=
    lt_of_le_of_lt (min_le_right _ _) (by
      have : 0 < π / (k : ℝ) := by positivity
      linarith [show π / (2 * (k : ℝ)) = (π / (k : ℝ)) / 2 by ring])
  let η : ℝ := (k : ℝ) * δ
  have hη_pos : 0 < η := mul_pos hk_pos hδ_pos
  have hη_lt_pi : η < π := by
    calc η < (k : ℝ) * (π / (k : ℝ)) := mul_lt_mul_of_pos_left hδ_lt_pk hk_pos
      _ = π := mul_div_cancel₀ π hk_ne
  have hc_pos : 0 < Real.cos (η / 2) - Real.cos η := by
    rw [sub_pos]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hη_pos.le, hη_lt_pi.le⟩ (by linarith)
  let C : ℝ := 2 * (‖f‖ + 1) * (2 * π / η)
  have hexp_tendsto :
      Tendsto (fun β ↦ C * Real.exp (-((β * kuramotoOrderParam β) *
        (Real.cos (η / 2) - Real.cos η)))) atTop (𝓝 0) := by
    have hlin : Tendsto
        (fun β ↦ -((β * kuramotoOrderParam β) * (Real.cos (η / 2) - Real.cos η))) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const hc_pos tendsto_mul_kuramotoOrderParam_atTop)
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hexp_ev : ∀ᶠ β in atTop,
      C * Real.exp (-((β * kuramotoOrderParam β) * (Real.cos (η / 2) - Real.cos η))) < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hexp_tendsto) (ε / 2) (half_pos hε)] with β hβ
    have hC_pos : 0 < C := by positivity
    rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC_pos (Real.exp_pos _))] at hβ
  filter_upwards [hexp_ev, Filter.eventually_gt_atTop (2 : ℝ)] with β hβ_exp hβ2
  rw [kuramotoNontrivialMeasure, integral_periodicDensityMeasure,
    kuramoto_integral_split hk β hg_per hg_cont, Real.dist_eq]
  let ρ := kuramotoNontrivialDensity k β
  have hρ_cont : Continuous ρ := continuous_kuramotoNontrivialDensity k β
  have hρ_symm := integral_kuramotoNontrivialDensity_symm_period hk.ne' β
  have hdiff_eq :
      (∑ j ∈ Finset.range k,
          ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)), g (y + 2 * π * (j : ℝ) / (k : ℝ)) * ρ y) -
        (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g (2 * π * (j : ℝ) / (k : ℝ)) =
      ∑ j ∈ Finset.range k, ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)),
          (g (y + 2 * π * (j : ℝ) / (k : ℝ)) - g (2 * π * (j : ℝ) / (k : ℝ))) * ρ y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : (k : ℝ)⁻¹ * g (2 * π * (j : ℝ) / (k : ℝ)) =
        ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)), g (2 * π * (j : ℝ) / (k : ℝ)) * ρ y := by
      rw [intervalIntegral.integral_const_mul, hρ_symm, mul_comm]
    have hi1 : IntervalIntegrable
        (fun y ↦ g (y + 2 * π * (j : ℝ) / (k : ℝ)) * ρ y) volume (-(π / (k : ℝ))) (π / (k : ℝ)) :=
      (show Continuous (fun y ↦ g (y + 2 * π * (j : ℝ) / (k : ℝ)) * ρ y) by fun_prop)
        |>.intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun y ↦ g (2 * π * (j : ℝ) / (k : ℝ)) * ρ y) volume (-(π / (k : ℝ))) (π / (k : ℝ)) :=
      (hρ_cont.const_mul _).intervalIntegrable _ _
    rw [hc, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hdiff_eq]
  let tail : ℝ := (∫ y in (-(π / (k : ℝ)))..(-δ), ρ y) + (∫ y in δ..(π / (k : ℝ)), ρ y)
  have hterm_le : ∀ j ∈ Finset.range k,
      |∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)),
          (g (y + 2 * π * (j : ℝ) / (k : ℝ)) - g (2 * π * (j : ℝ) / (k : ℝ))) * ρ y| ≤
        (ε / 2) * (k : ℝ)⁻¹ + 2 * (‖f‖ + 1) * tail := by
    intro j hj
    have hj_lt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
    let xj : ℝ := 2 * π * (j : ℝ) / (k : ℝ)
    have hxj0 : 0 ≤ xj := by dsimp only [xj]; positivity
    have hxj2pi : xj ≤ 2 * π := by
      dsimp only [xj]; rw [div_le_iff₀ hk_pos]; nlinarith [Real.pi_pos]
    refine kuramoto_narrow_term_bound hk β hg_cont hε hδ_pos hδ_lt_pk hg_bound ?_
    intro y hy
    have hy_pi : |y| ≤ π :=
      le_trans hy (le_trans hδ_lt_pk.le (div_le_self Real.pi_pos.le (by exact_mod_cast hk)))
    rw [abs_le] at hy_pi
    have hdist : dist (y + xj) xj < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_right]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
    have h := hδ₀ (y + xj) ⟨by linarith, by linarith⟩ xj
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hdist
    rw [Real.dist_eq] at h
    exact h.le
  have hsum_le :
      |∑ j ∈ Finset.range k, ∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)),
          (g (y + 2 * π * (j : ℝ) / (k : ℝ)) - g (2 * π * (j : ℝ) / (k : ℝ))) * ρ y| ≤
        ε / 2 + 2 * (‖f‖ + 1) * ((k : ℝ) * tail) := by
    calc _ ≤ ∑ j ∈ Finset.range k, |∫ y in (-(π / (k : ℝ)))..(π / (k : ℝ)),
              (g (y + 2 * π * (j : ℝ) / (k : ℝ)) - g (2 * π * (j : ℝ) / (k : ℝ))) * ρ y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, ((ε / 2) * (k : ℝ)⁻¹ + 2 * (‖f‖ + 1) * tail) :=
          Finset.sum_le_sum hterm_le
      _ = (k : ℝ) * ((ε / 2) * (k : ℝ)⁻¹ + 2 * (‖f‖ + 1) * tail) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 2 + 2 * (‖f‖ + 1) * ((k : ℝ) * tail) := by field_simp [hk_ne]
  have hktail :
      (k : ℝ) * tail =
        ((∫ θ in (-π)..(-η), Real.exp (β * kuramotoOrderParam β * Real.cos θ)) +
            (∫ θ in η..π, Real.exp (β * kuramotoOrderParam β * Real.cos θ))) /
          (2 * π * Real.besselI 0 (β * kuramotoOrderParam β)) := by
    dsimp only [tail, ρ]
    simp only [kuramotoNontrivialDensity_def, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_comp_mul_left
        (f := fun θ ↦ Real.exp (β * kuramotoOrderParam β * Real.cos θ)) hk_ne,
      intervalIntegral.integral_comp_mul_left
        (f := fun θ ↦ Real.exp (β * kuramotoOrderParam β * Real.cos θ)) hk_ne,
      show (k : ℝ) * -(π / (k : ℝ)) = -π by field_simp [hk_ne],
      show (k : ℝ) * -δ = -η by dsimp only [η]; ring,
      show (k : ℝ) * δ = η from rfl,
      show (k : ℝ) * (π / (k : ℝ)) = π by field_simp [hk_ne], smul_eq_mul, smul_eq_mul]
    field_simp [hk_ne]
  have hz_nn : 0 ≤ β * kuramotoOrderParam β :=
    mul_nonneg (by linarith) (kuramotoOrderParam_pos hβ2).le
  have hktail_le := kuramoto_tail_mass_bound hz_nn hη_pos hη_lt_pi
  rw [← hktail] at hktail_le
  have hprod_le : 2 * (‖f‖ + 1) * ((k : ℝ) * tail) ≤
      C * Real.exp (-((β * kuramotoOrderParam β) * (Real.cos (η / 2) - Real.cos η))) := by
    dsimp only [C]
    calc _ ≤ 2 * (‖f‖ + 1) * ((2 * π / η) *
            Real.exp (-((β * kuramotoOrderParam β) * (Real.cos (η / 2) - Real.cos η)))) :=
          mul_le_mul_of_nonneg_left hktail_le (by positivity)
      _ = _ := by ring
  linarith

/-! ### Erratum counterexamples: free energy of stationary states is strictly negative -/

/-- For every `β > 0` and `k ≠ 0`, the free energy of the uniform stationary state is strictly
negative (in particular nonzero). -/
theorem freeEnergy_uniformDensity_neg {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk : k ≠ 0) :
    freeEnergy β 1 0 (kuramotoPotential k) uniformDensity < 0 := by
  rw [freeEnergy_uniformDensity β k hk]
  have hlog : 0 < Real.log (2 * π) := Real.log_pos (by linarith [Real.two_le_pi])
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlog) hβ

/-- For every `β > 2` and `k ≠ 0`, the free energy of the nontrivial stationary state is strictly
negative (in particular nonzero). -/
theorem freeEnergy_kuramotoNontrivialDensity_neg {β : ℝ} (hβ : 2 < β) (k : ℕ) (hk : k ≠ 0) :
    freeEnergy β 1 0 (kuramotoPotential k) (kuramotoNontrivialDensity k β) < 0 :=
  lt_trans (freeEnergy_kuramotoNontrivialDensity_lt_uniformDensity hk hβ)
    (freeEnergy_uniformDensity_neg (by linarith) k hk)

end Papers.arxiv_2406_04884
