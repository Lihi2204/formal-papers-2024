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
public import Papers.arxiv_2406_04884.BesselRatio
public import Papers.arxiv_2406_04884.Defs
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Noisy Kuramoto Model in an External Magnetic Field

Formalization of the Brownian mean-field model in an external magnetic field from Section 2.2 of
Bertoli–Goddard–Pavliotis (`arXiv:2406.04884v3`, Eqs. `(e:BMF_magnetic)`, `(e:inv_meas_magnetic)`,
`(e:inv_meas_magnetic_beta)`, lines 276–290), with confining potential `V(x) = -η cos x` and
interaction potential `W(x) = -a cos x` (`η > 0`, `a > 0`, `κ = 1`).

## Main declarations

- `magneticConfining`, `magneticInteraction`, `magneticDensity`,
  `magneticDensity_eq_vonMisesPDFReal`, `continuous_magneticDensity`, `magneticMinParam`,
  `magneticMinDensity`, `magneticCriticalBeta`
- `isKirkwoodMonroe_magnetic_iff`: every Kirkwood–Monroe stationary state is necessarily even of the
  form `magneticDensity c` with `c - β a (Real.besselIRatio 0 c) = β η` (rotational symmetry is
  broken)
- `existsUnique_pos_magnetic_param`: unique positive root `c_min > 0` for all `β > 0`, `a > 0`,
  `η > 0`
- `magnetic_unique_stationary_of_lt_criticalBeta`, `magnetic_unique_stationary_of_ge`: uniqueness of
  the stationary state `magneticMinDensity β a η` below `β_c` (and for all `β > 0` when `η ≥ a`)
- `exists_neg_magnetic_stationary_of_gt_criticalBeta`: for `0 < η < a` and `β > β_c`, existence of
  a second stationary state `magneticDensity c_*` with `c_* < 0 < magneticMinParam β a η`
- `magneticMinDensity_minimizes_freeEnergy`, `magneticMinDensity_unique_minimizer`,
  `magneticMinDensity_unique_minimizer_continuous`, `freeEnergy_magneticMinDensity_lt_of_neg_param`:
  `magneticMinDensity β a η` is the unique global minimizer of the free energy and strictly lowers
  the free energy relative to every negative-branch stationary state `c_* < 0`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v3`): Section 2.2
  (Eqs. `(e:BMF_magnetic)`–`(e:inv_meas_magnetic_beta)`, lines 276–290).
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Filter Set
open scoped Topology

/-! ### Potentials, stationary ansatz, and scalar reduction -/

/-- Confining magnetic potential `V(x) = -η cos x`. -/
noncomputable def magneticConfining (η x : ℝ) : ℝ :=
  -η * Real.cos x

/-- Monochromatic interaction potential `W(x) = -a cos x`. -/
noncomputable def magneticInteraction (a x : ℝ) : ℝ :=
  -a * Real.cos x

/-- Normalized von Mises stationary density `(2 * π)⁻¹ * vonMisesPDFReal 0 c x`, equal to
`exp(c cos x) / (2π I₀(c))`. -/
noncomputable def magneticDensity (c x : ℝ) : ℝ :=
  (2 * π)⁻¹ * TauCeti.Probability.vonMisesPDFReal 0 c (x : AddCircle (2 * π))

/-- Pointwise formula for `magneticConfining`. -/
lemma magneticConfining_apply (η x : ℝ) : magneticConfining η x = -η * Real.cos x := rfl

/-- Pointwise formula for `magneticInteraction`. -/
lemma magneticInteraction_apply (a x : ℝ) : magneticInteraction a x = -a * Real.cos x := rfl

/-- Representation of `magneticDensity` in terms of `TauCeti.Probability.vonMisesPDFReal`. -/
theorem magneticDensity_eq_vonMisesPDFReal (c x : ℝ) :
    magneticDensity c x =
      (2 * π)⁻¹ * TauCeti.Probability.vonMisesPDFReal 0 c (x : AddCircle (2 * π)) :=
  rfl

/-- Explicit exponential-cosine formula for `magneticDensity`. -/
theorem magneticDensity_apply (c x : ℝ) :
    magneticDensity c x = Real.exp (c * Real.cos x) / (2 * π * Real.besselI 0 c) := by
  rw [magneticDensity_eq_vonMisesPDFReal, ← QuotientAddGroup.mk_zero,
    TauCeti.Probability.vonMisesPDFReal_coe_coe, sub_zero]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- `magneticDensity c` is continuous on `ℝ`. -/
theorem continuous_magneticDensity (c : ℝ) : Continuous (magneticDensity c) :=
  continuous_const.mul
    ((TauCeti.Probability.continuous_vonMisesPDFReal 0 c).comp continuous_quotient_mk')

private lemma exists_phase_shift_unit (u v : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, u * Real.cos x + v * Real.sin x =
      Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (x - x₀) := by
  set R := Real.sqrt (u ^ 2 + v ^ 2)
  by_cases hR : R = 0
  · have hsq : u ^ 2 + v ^ 2 = 0 := by
      have h0 : R ^ 2 = 0 := by rw [hR]; norm_num
      rwa [Real.sq_sqrt (by positivity)] at h0
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact ⟨0, fun x ↦ by rw [hu, hv, hR]; ring⟩
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    have hunit : (u / R) ^ 2 + (v / R) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self]
      have : 0 < u ^ 2 + v ^ 2 := by
        by_contra hle; push Not at hle
        have : u ^ 2 + v ^ 2 = 0 := le_antisymm hle (by positivity)
        exact hR (by simp [R, this])
      exact this.ne'
    have hmem : u / R ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [sq_nonneg (v / R)]
    refine ⟨if 0 ≤ v then Real.arccos (u / R) else -Real.arccos (u / R), fun x ↦ ?_⟩
    have hcos : Real.cos (if 0 ≤ v then Real.arccos (u / R) else -Real.arccos (u / R)) = u / R := by
      split_ifs <;> simp [Real.cos_arccos hmem.1 hmem.2]
    have hsin : Real.sin (if 0 ≤ v then Real.arccos (u / R) else -Real.arccos (u / R)) = v / R := by
      have hsq : Real.sqrt (1 - (u / R) ^ 2) = |v / R| := by
        rw [show 1 - (u / R) ^ 2 = (v / R) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
      split_ifs with hv
      · rw [Real.sin_arccos, hsq, abs_of_nonneg (div_nonneg hv hR_pos.le)]
      · push Not at hv
        rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (div_neg_of_neg_of_pos hv hR_pos),
          neg_neg]
    rw [Real.cos_sub, hcos, hsin]
    field_simp [hR_pos.ne']

private lemma integral_periodic_shift {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (x₀ : ℝ) : ∫ x in (0 : ℝ)..(2 * π), f (x - x₀) = ∫ x in (0 : ℝ)..(2 * π), f x := by
  rw [intervalIntegral.integral_comp_sub_right f x₀, zero_sub]
  have h := hf.intervalIntegral_add_eq (-x₀) 0
  simpa [sub_eq_add_neg, add_comm] using h

private lemma magneticInteraction_conv (a : ℝ) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π)) (x : ℝ) :
    periodicConv (magneticInteraction a) ρ x =
      -a * (cosineMoment ρ 1 * Real.cos x + sineMoment ρ 1 * Real.sin x) := by
  have hW : magneticInteraction a = cosPoly (fun k ↦ if k = 1 then -a else 0) 1 := by
    ext t; simp [magneticInteraction_apply, cosPoly_apply]
  rw [hW, periodicConv_cosPoly hρ x]
  simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, Nat.cast_one, one_mul]

/-- Normalization integral of `magneticDensity c` on `[0, 2π]` equals `1`. -/
theorem integral_magneticDensity (c : ℝ) :
    ∫ x in (0 : ℝ)..(2 * π), magneticDensity c x = 1 := by
  simp only [magneticDensity_apply, intervalIntegral.integral_div]
  have h := integral_exp_mul_cos_nat_mul 1 one_ne_zero c
  simp only [Nat.cast_one, one_mul] at h
  rw [h, div_self (mul_pos (by positivity) (Real.besselI_zero_left_pos c)).ne']

/-- First cosine moment of `magneticDensity c` equals `Real.besselIRatio 0 c`. -/
theorem cosineMoment_magneticDensity (c : ℝ) :
    cosineMoment (magneticDensity c) 1 = Real.besselIRatio 0 c := by
  rw [cosineMoment_def]
  have hEq : (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) * magneticDensity c x) =
      fun x ↦ (Real.cos (((1 : ℕ) : ℝ) * x) * Real.exp (c * Real.cos (((1 : ℕ) : ℝ) * x))) /
        (2 * π * Real.besselI 0 c) := by
    ext x; simp only [magneticDensity_apply, Nat.cast_one, one_mul]; ring
  rw [hEq, intervalIntegral.integral_div, integral_cos_mul_exp_mul_cos_nat_mul 1 one_ne_zero c,
    besselIRatio_zero_eq_div]
  exact mul_div_mul_left _ _ (by positivity)

/-- First sine moment of `magneticDensity c` vanishes. -/
theorem sineMoment_magneticDensity (c : ℝ) :
    sineMoment (magneticDensity c) 1 = 0 := by
  rw [sineMoment_def]
  have hEq : (fun x ↦ Real.sin (((1 : ℕ) : ℝ) * x) * magneticDensity c x) =
      fun x ↦ (Real.sin (((1 : ℕ) : ℝ) * x) * Real.exp (c * Real.cos (((1 : ℕ) : ℝ) * x))) /
        (2 * π * Real.besselI 0 c) := by
    ext x; simp only [magneticDensity_apply, Nat.cast_one, one_mul]; ring
  rw [hEq, intervalIntegral.integral_div, integral_sin_mul_exp_mul_cos_nat_mul 1 one_ne_zero c,
    zero_div]

/-- Exact characterization of Kirkwood–Monroe stationary states for the magnetic Kuramoto model
(`V(x) = -η cos x`, `W(x) = -a cos x`, `κ = 1`, `β > 0`, `η > 0`, `a > 0`): every stationary state
has zero sine moment and equals `magneticDensity c` where
`c - β * a * Real.besselIRatio 0 c = β * η`. -/
theorem isKirkwoodMonroe_magnetic_iff {β a η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π)) :
    IsKirkwoodMonroe β 1 (magneticConfining η) (magneticInteraction a) ρ ↔
      ∃ c : ℝ, c - β * a * Real.besselIRatio 0 c = β * η ∧ ∀ x, ρ x = magneticDensity c x := by
  constructor
  · intro hKM
    set u : ℝ := β * (η + a * cosineMoment ρ 1)
    set v : ℝ := β * (a * sineMoment ρ 1)
    set R : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    obtain ⟨x₀, hx₀⟩ := exists_phase_shift_unit u v
    have hexp_eq : ∀ y,
        -β * (magneticConfining η y + 1 * periodicConv (magneticInteraction a) ρ y) =
          R * Real.cos (y - x₀) := fun y ↦ by
      rw [magneticConfining_apply, one_mul, magneticInteraction_conv a hρ y, ← hx₀ y]
      simp only [u, v]; ring
    have hZ : kirkwoodMonroeZ β 1 (magneticConfining η) (magneticInteraction a) ρ =
        2 * π * Real.besselI 0 R := by
      rw [kirkwoodMonroeZ_def]
      simp_rw [hexp_eq]
      have hper : Function.Periodic (fun t ↦ Real.exp (R * Real.cos t)) (2 * π) := fun t ↦ by
        simp [Real.cos_add_two_pi]
      rw [integral_periodic_shift hper x₀]
      simpa using integral_exp_mul_cos_nat_mul 1 one_ne_zero R
    have hρ_form : ∀ x, ρ x = Real.exp (R * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 R) := by
      intro x
      have hx := hKM x
      rw [kirkwoodMonroeMap_apply, hexp_eq x, hZ] at hx
      exact hx
    have hcm : cosineMoment ρ 1 = Real.cos x₀ * Real.besselIRatio 0 R := by
      rw [cosineMoment_def]
      have hper : Function.Periodic
          (fun t ↦ Real.cos (t + x₀) * (Real.exp (R * Real.cos t) / (2 * π * Real.besselI 0 R)))
          (2 * π) := fun t ↦ by
        dsimp only
        rw [show t + 2 * π + x₀ = (t + x₀) + 2 * π by ring,
          Real.cos_add_two_pi, Real.cos_add_two_pi]
      have hEq : (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) =
          fun x ↦ Real.cos ((x - x₀) + x₀) *
            (Real.exp (R * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 R)) := by
        ext x; rw [hρ_form x]; simp
      rw [hEq, integral_periodic_shift hper x₀]
      have hsplit : (fun t ↦ Real.cos (t + x₀) *
            (Real.exp (R * Real.cos t) / (2 * π * Real.besselI 0 R))) =
          fun t ↦ Real.cos x₀ *
              (Real.cos (((1 : ℕ) : ℝ) * t) * Real.exp (R * Real.cos (((1 : ℕ) : ℝ) * t)) /
                (2 * π * Real.besselI 0 R)) -
            Real.sin x₀ *
              (Real.sin (((1 : ℕ) : ℝ) * t) * Real.exp (R * Real.cos (((1 : ℕ) : ℝ) * t)) /
                (2 * π * Real.besselI 0 R)) := by
        ext t; rw [Real.cos_add]; simp; ring
      rw [hsplit, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        integral_cos_mul_exp_mul_cos_nat_mul 1 one_ne_zero R,
        integral_sin_mul_exp_mul_cos_nat_mul 1 one_ne_zero R, zero_div, mul_zero, sub_zero,
        mul_div_mul_left _ _ (by positivity), besselIRatio_zero_eq_div]
    have hsm : sineMoment ρ 1 = Real.sin x₀ * Real.besselIRatio 0 R := by
      rw [sineMoment_def]
      have hper : Function.Periodic
          (fun t ↦ Real.sin (t + x₀) * (Real.exp (R * Real.cos t) / (2 * π * Real.besselI 0 R)))
          (2 * π) := fun t ↦ by
        dsimp only
        rw [show t + 2 * π + x₀ = (t + x₀) + 2 * π by ring,
          Real.sin_add_two_pi, Real.cos_add_two_pi]
      have hEq : (fun x ↦ Real.sin (((1 : ℕ) : ℝ) * x) * ρ x) =
          fun x ↦ Real.sin ((x - x₀) + x₀) *
            (Real.exp (R * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 R)) := by
        ext x; rw [hρ_form x]; simp
      rw [hEq, integral_periodic_shift hper x₀]
      have hsplit : (fun t ↦ Real.sin (t + x₀) *
            (Real.exp (R * Real.cos t) / (2 * π * Real.besselI 0 R))) =
          fun t ↦ Real.cos x₀ *
              (Real.sin (((1 : ℕ) : ℝ) * t) * Real.exp (R * Real.cos (((1 : ℕ) : ℝ) * t)) /
                (2 * π * Real.besselI 0 R)) +
            Real.sin x₀ *
              (Real.cos (((1 : ℕ) : ℝ) * t) * Real.exp (R * Real.cos (((1 : ℕ) : ℝ) * t)) /
                (2 * π * Real.besselI 0 R)) := by
        ext t; rw [Real.sin_add]; simp; ring
      rw [hsplit, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        integral_sin_mul_exp_mul_cos_nat_mul 1 one_ne_zero R,
        integral_cos_mul_exp_mul_cos_nat_mul 1 one_ne_zero R, zero_div, mul_zero, zero_add,
        mul_div_mul_left _ _ (by positivity), besselIRatio_zero_eq_div]
    have hu_eq : u = R * Real.cos x₀ := by
      have h0 := hx₀ 0
      simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, add_zero, zero_sub,
        Real.cos_neg] at h0
      exact h0
    have hv_eq : v = R * Real.sin x₀ := by
      have h1 := hx₀ (π / 2)
      simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_add,
        Real.cos_pi_div_two_sub] at h1
      exact h1
    have hsin0 : Real.sin x₀ = 0 := by
      by_contra hs0
      have hv_rel : R * Real.sin x₀ = (β * a * Real.besselIRatio 0 R) * Real.sin x₀ := by
        rw [← hv_eq]; simp only [v, hsm]; ring
      have hR_eq : R = β * a * Real.besselIRatio 0 R := mul_right_cancel₀ hs0 hv_rel
      have hu_rel : u = β * η + u := by
        calc u = β * η + (β * a * Real.besselIRatio 0 R) * Real.cos x₀ := by
              simp only [u, hcm]; ring
          _ = β * η + R * Real.cos x₀ := by rw [← hR_eq]
          _ = β * η + u := by rw [hu_eq]
      nlinarith [mul_pos hβ hη]
    have hcos_sq : Real.cos x₀ ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq x₀, hsin0]
    have hcos_pm : Real.cos x₀ = 1 ∨ Real.cos x₀ = -1 := by
      have hfac : (Real.cos x₀ - 1) * (Real.cos x₀ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine ⟨u, ?_, fun x ↦ ?_⟩
    · rcases hcos_pm with h1 | hm1
      · have huR : u = R := by rw [hu_eq, h1, mul_one]
        rw [huR]
        calc R - β * a * Real.besselIRatio 0 R
            = u - β * a * (1 * Real.besselIRatio 0 R) := by rw [huR, one_mul]
          _ = u - β * a * cosineMoment ρ 1 := by rw [hcm, h1]
          _ = β * η := by simp only [u]; ring
      · have huR : u = -R := by rw [hu_eq, hm1]; ring
        rw [huR, Real.besselIRatio_neg 0]
        calc -R - β * a * -Real.besselIRatio 0 R
            = u - β * a * (-1 * Real.besselIRatio 0 R) := by rw [huR]; ring
          _ = u - β * a * cosineMoment ρ 1 := by rw [hcm, hm1]
          _ = β * η := by simp only [u]; ring
    · rw [hρ_form x, magneticDensity_apply]
      have harg : R * Real.cos (x - x₀) = u * Real.cos x := by
        rw [← hx₀ x, hv_eq, hsin0, mul_zero, zero_mul, add_zero]
      have hI0 : Real.besselI 0 u = Real.besselI 0 R := by
        rcases hcos_pm with h1 | hm1
        · rw [hu_eq, h1, mul_one]
        · have huR : u = -R := by rw [hu_eq, hm1]; ring
          rw [huR]
          have h1 := Real.hasSum_besselI_natCast 0 (-R)
          have h2 := Real.hasSum_besselI_natCast 0 R
          have heq : (fun j : ℕ ↦ (-R / 2) ^ (2 * j + 0) /
                ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) =
              fun j : ℕ ↦ (R / 2) ^ (2 * j + 0) /
                ((j.factorial : ℝ) * ((j + 0).factorial : ℝ)) := by
            ext j; simp only [add_zero, pow_mul]
            rw [show (-R / 2) ^ 2 = (R / 2) ^ 2 by ring]
          rw [heq] at h1
          simpa using h1.unique h2
      rw [harg, hI0]
  · rintro ⟨c, hc, hρ_eq⟩
    have hρ_fun : ρ = magneticDensity c := funext hρ_eq
    subst hρ_fun
    have hexp : ∀ y, -β * (magneticConfining η y +
        1 * periodicConv (magneticInteraction a) (magneticDensity c) y) = c * Real.cos y := by
      intro y
      rw [magneticConfining_apply, one_mul,
        magneticInteraction_conv a ((continuous_magneticDensity c).intervalIntegrable _ _) y,
        cosineMoment_magneticDensity, sineMoment_magneticDensity]
      have hmul := congr_arg (· * Real.cos y) hc
      linarith
    have hZ : kirkwoodMonroeZ β 1 (magneticConfining η) (magneticInteraction a)
        (magneticDensity c) = 2 * π * Real.besselI 0 c := by
      rw [kirkwoodMonroeZ_def]
      simp_rw [hexp]
      simpa using integral_exp_mul_cos_nat_mul 1 one_ne_zero c
    intro x
    rw [kirkwoodMonroeMap_apply, hexp x, hZ, magneticDensity_apply]

/-! ### Positive minimizer root `a_min > 0` -/

/-- For all `β > 0`, `a > 0`, `η > 0`, there is a unique positive parameter `c > 0` solving
`c - β * a * Real.besselIRatio 0 c = β * η`. -/
theorem existsUnique_pos_magnetic_param {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) :
    ∃! c : ℝ, 0 < c ∧ c - β * a * Real.besselIRatio 0 c = β * η := by
  let φ : ℝ → ℝ := fun c ↦ 1 - β * a * Real.besselIRatioDiv 0 c - β * η / c
  have hiff : ∀ c, 0 < c → (c - β * a * Real.besselIRatio 0 c = β * η ↔ φ c = 0) :=
    fun c hc ↦ by
      simp only [φ, Real.besselIRatioDiv_eq_div 0 hc.ne']
      constructor
      · intro h; field_simp [hc.ne']; linarith
      · intro h
        have hmul : c * (1 - β * a * (Real.besselIRatio 0 c / c) - β * η / c) = 0 := by
          rw [h, mul_zero]
        have hsimp : c * (1 - β * a * (Real.besselIRatio 0 c / c) - β * η / c) =
            c - β * a * Real.besselIRatio 0 c - β * η := by field_simp [hc.ne']
        linarith
  have hmono : StrictMonoOn φ (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [φ]
    have h1 : Real.besselIRatioDiv 0 y < Real.besselIRatioDiv 0 x :=
      strictAntiOn_besselIRatioDiv_zero hx hy hxy
    have h2 : β * η / y < β * η / x := div_lt_div_of_pos_left (mul_pos hβ hη) hx hxy
    have hba : 0 < β * a := mul_pos hβ ha
    nlinarith
  set c₁ : ℝ := β * η / 2
  set c₂ : ℝ := β * (η + a)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_le_c₂ : c₁ ≤ c₂ := by simp only [c₁, c₂]; nlinarith [mul_pos hβ ha, mul_pos hβ hη]
  have hφ_neg : φ c₁ < 0 := by
    have hdiv : 0 < Real.besselIRatioDiv 0 c₁ :=
      Real.besselIRatioDiv_pos (by norm_num) c₁
    have hfrac : β * η / c₁ = 2 := by simp only [c₁]; field_simp [(mul_pos hβ hη).ne']
    simp only [φ, hfrac]
    nlinarith [mul_pos hβ ha]
  have hφ_pos : 0 < φ c₂ := by
    have hc₂_pos : 0 < c₂ := by positivity
    have hlt1 : Real.besselIRatio 0 c₂ < 1 := Real.besselIRatio_lt_one (by norm_num) c₂
    have hnum : 0 < c₂ - β * a * Real.besselIRatio 0 c₂ - β * η := by
      simp only [c₂]; nlinarith [mul_pos hβ ha]
    have hrew : φ c₂ = (c₂ - β * a * Real.besselIRatio 0 c₂ - β * η) / c₂ := by
      simp only [φ, Real.besselIRatioDiv_eq_div 0 hc₂_pos.ne']
      field_simp [hc₂_pos.ne']
    rw [hrew]; exact div_pos hnum hc₂_pos
  have hφ_cont : ContinuousOn φ (Set.Icc c₁ c₂) :=
    ((continuousOn_const.sub (continuousOn_const.mul
      (Real.continuous_besselIRatioDiv (by norm_num)).continuousOn)).sub
      (continuousOn_const.div continuousOn_id
        fun c (hc : c ∈ Set.Icc c₁ c₂) ↦ (lt_of_lt_of_le hc₁_pos hc.1).ne'))
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc hc₁_le_c₂ hφ_cont ⟨hφ_neg.le, hφ_pos.le⟩
  have hc_pos : 0 < c := lt_of_lt_of_le hc₁_pos hc_mem.1
  refine ⟨c, ⟨hc_pos, (hiff c hc_pos).mpr hc_zero⟩, ?_⟩
  intro c' ⟨hc'_pos, hc'_sol⟩
  exact hmono.injOn hc'_pos hc_pos (((hiff c' hc'_pos).mp hc'_sol).trans hc_zero.symm)

/-- The unique positive stationary parameter `a_min(β, a, η) > 0` for the magnetic Kuramoto
model. -/
noncomputable def magneticMinParam (β a η : ℝ) : ℝ :=
  if h : 0 < β ∧ 0 < a ∧ 0 < η then
    (existsUnique_pos_magnetic_param h.1 h.2.1 h.2.2).choose
  else 0

/-- The minimizing stationary density `ρ_min(x) = magneticDensity (magneticMinParam β a η) x`. -/
noncomputable def magneticMinDensity (β a η x : ℝ) : ℝ :=
  magneticDensity (magneticMinParam β a η) x

/-- Positivity of `magneticMinParam β a η`. -/
theorem magneticMinParam_pos {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) :
    0 < magneticMinParam β a η := by
  simp only [magneticMinParam, hβ, ha, hη, and_self, ↓reduceDIte]
  exact (existsUnique_pos_magnetic_param hβ ha hη).choose_spec.1.1

/-- `magneticMinParam β a η` solves the magnetic self-consistency equation. -/
theorem magneticMinParam_eq {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) :
    magneticMinParam β a η - β * a * Real.besselIRatio 0 (magneticMinParam β a η) = β * η := by
  simp only [magneticMinParam, hβ, ha, hη, and_self, ↓reduceDIte]
  exact (existsUnique_pos_magnetic_param hβ ha hη).choose_spec.1.2

/-- Uniqueness of the positive stationary parameter. -/
theorem magneticMinParam_unique {β a η c : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η)
    (hc : 0 < c) (hsol : c - β * a * Real.besselIRatio 0 c = β * η) :
    c = magneticMinParam β a η := by
  simp only [magneticMinParam, hβ, ha, hη, and_self, ↓reduceDIte]
  exact (existsUnique_pos_magnetic_param hβ ha hη).choose_spec.2 c ⟨hc, hsol⟩

/-- `magneticMinDensity β a η` is a Kirkwood–Monroe stationary state for all
`β > 0`, `a > 0`, `η > 0`. -/
theorem isKirkwoodMonroe_magneticMinDensity {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) :
    IsKirkwoodMonroe β 1 (magneticConfining η) (magneticInteraction a)
      (magneticMinDensity β a η) := by
  have hint : IntervalIntegrable (magneticMinDensity β a η) volume 0 (2 * π) :=
    (continuous_magneticDensity (magneticMinParam β a η)).intervalIntegrable _ _
  exact (isKirkwoodMonroe_magnetic_iff hβ hη hint).mpr
    ⟨magneticMinParam β a η, magneticMinParam_eq hβ ha hη, fun _ ↦ rfl⟩

/-! ### Critical threshold `β_c` and bifurcation of negative-branch stationary states -/

/-- Auxiliary ratio `z ↦ (Real.besselIRatio 0 z - η / a) / z` controlling negative-branch
solutions. -/
noncomputable def magneticNegRatio (a η z : ℝ) : ℝ :=
  (Real.besselIRatio 0 z - η / a) / z

/-- Critical inverse temperature
`β_c(a, η) = (a · sup_{z > 0} (Real.besselIRatio 0 z - η / a) / z)⁻¹` for the magnetic Kuramoto
model with `0 < η < a`. -/
noncomputable def magneticCriticalBeta (a η : ℝ) : ℝ :=
  (a * sSup (magneticNegRatio a η '' Set.Ioi 0))⁻¹

private lemma exists_magneticNegRatio_max {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hηa : η < a) :
    ∃ z₀ zmax : ℝ, 0 < z₀ ∧ z₀ < zmax ∧ Real.besselIRatio 0 z₀ = η / a ∧
      0 < magneticNegRatio a η zmax ∧
      sSup (magneticNegRatio a η '' Set.Ioi 0) = magneticNegRatio a η zmax ∧
      ∀ z : ℝ, 0 < z → magneticNegRatio a η z ≤ magneticNegRatio a η zmax := by
  have hq_pos : 0 < η / a := div_pos hη ha
  have hq_lt1 : η / a < 1 := (div_lt_one ha).mpr hηa
  have h_ev : ∀ᶠ z in atTop, η / a < Real.besselIRatio 0 z :=
    (Real.tendsto_besselIRatio_atTop 0).eventually (Ioi_mem_nhds hq_lt1)
  obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp h_ev
  set Z : ℝ := max Z₁ 1
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hZ_gt : η / a < Real.besselIRatio 0 Z := hZ₁ Z (le_max_left _ _)
  have h0_mem : η / a ∈ Set.Icc (Real.besselIRatio 0 0) (Real.besselIRatio 0 Z) := by
    rw [Real.besselIRatio_zero]; exact ⟨hq_pos.le, hZ_gt.le⟩
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ :=
    intermediate_value_Icc hZ_pos.le
      (Real.continuous_besselIRatio (by norm_num)).continuousOn h0_mem
  have hz₀_pos : 0 < z₀ := by
    rcases eq_or_lt_of_le hz₀_mem.1 with h0 | hpos
    · rw [← h0, Real.besselIRatio_zero] at hz₀_eq; linarith
    · exact hpos
  set z₁ : ℝ := z₀ + 1
  have hz₁_pos : 0 < z₁ := by linarith
  have hq₁_pos : 0 < magneticNegRatio a η z₁ := by
    simp only [magneticNegRatio]
    have hgt : η / a < Real.besselIRatio 0 z₁ := by
      rw [← hz₀_eq]; exact Real.strictMono_besselIRatio (by norm_num) (by linarith)
    exact div_pos (by linarith) hz₁_pos
  set R : ℝ := max z₁ (2 / magneticNegRatio a η z₁)
  have hz₀_le_R : z₀ ≤ R := le_trans (by linarith) (le_max_left _ _)
  have hcont : ContinuousOn (magneticNegRatio a η) (Set.Icc z₀ R) :=
    ((Real.continuous_besselIRatio (by norm_num)).continuousOn.sub continuousOn_const).div
      continuousOn_id fun z hz ↦ (lt_of_lt_of_le hz₀_pos hz.1).ne'
  obtain ⟨zmax, hzmax_mem, hzmax_ge⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨z₀, le_rfl, hz₀_le_R⟩ hcont
  have hz₁_mem : z₁ ∈ Set.Icc z₀ R := ⟨by linarith, le_max_left _ _⟩
  have hqmax_pos : 0 < magneticNegRatio a η zmax := lt_of_lt_of_le hq₁_pos (hzmax_ge hz₁_mem)
  have hz₀_lt_zmax : z₀ < zmax := by
    rcases eq_or_lt_of_le hzmax_mem.1 with h0 | hlt
    · exfalso
      have : magneticNegRatio a η zmax = 0 := by
        simp [magneticNegRatio, ← h0, hz₀_eq]
      linarith
    · exact hlt
  have hge_all : ∀ z : ℝ, 0 < z → magneticNegRatio a η z ≤ magneticNegRatio a η zmax := by
    intro z hz
    by_cases hle : z ≤ z₀
    · have hbr_le : Real.besselIRatio 0 z ≤ η / a := by
        rw [← hz₀_eq]
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (Real.strictMono_besselIRatio (by norm_num) hlt).le
      have hnonpos : magneticNegRatio a η z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hz.le
      linarith
    · push Not at hle
      by_cases hR : z ≤ R
      · exact hzmax_ge ⟨hle.le, hR⟩
      · push Not at hR
        have hlt_inv : magneticNegRatio a η z < 1 / z := by
          simp only [magneticNegRatio]
          exact div_lt_div_of_pos_right
            (by linarith [Real.besselIRatio_lt_one (by norm_num : (-1 / 2 : ℝ) ≤ 0) z]) hz
        have h2_le : 2 / magneticNegRatio a η z₁ < z := lt_of_le_of_lt (le_max_right _ _) hR
        have h1z_lt : 1 / z < magneticNegRatio a η z₁ := by
          rw [div_lt_iff₀ hz]
          have := (div_lt_iff₀ hq₁_pos).mp h2_le
          linarith
        exact (lt_trans hlt_inv h1z_lt).le.trans (hzmax_ge hz₁_mem)
  have hsup : sSup (magneticNegRatio a η '' Set.Ioi 0) = magneticNegRatio a η zmax :=
    IsGreatest.csSup_eq ⟨⟨zmax, lt_trans hz₀_pos hz₀_lt_zmax, rfl⟩, by
      rintro _ ⟨z, hz, rfl⟩; exact hge_all z hz⟩
  exact ⟨z₀, zmax, hz₀_pos, hz₀_lt_zmax, hz₀_eq, hqmax_pos, hsup, hge_all⟩

/-- For `0 < η < a`, `magneticCriticalBeta a η` is strictly greater than the zero-field Kuramoto
threshold `2 / a`. -/
theorem two_div_lt_magneticCriticalBeta {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hηa : η < a) :
    2 / a < magneticCriticalBeta a η := by
  obtain ⟨_, zmax, hz₀_pos, hz₀_lt, _, hqmax_pos, hsup, _⟩ :=
    exists_magneticNegRatio_max ha hη hηa
  have hzmax_pos : 0 < zmax := lt_trans hz₀_pos hz₀_lt
  have hlt_half : magneticNegRatio a η zmax < 1 / 2 := by
    have h1 : magneticNegRatio a η zmax < Real.besselIRatioDiv 0 zmax := by
      simp only [magneticNegRatio, Real.besselIRatioDiv_eq_div 0 hzmax_pos.ne']
      exact div_lt_div_of_pos_right (by linarith [div_pos hη ha]) hzmax_pos
    exact lt_trans h1 (besselIRatioDiv_zero_lt_half hzmax_pos)
  rw [magneticCriticalBeta, hsup]
  have hprod_pos : 0 < a * magneticNegRatio a η zmax := mul_pos ha hqmax_pos
  have hprod_lt : a * magneticNegRatio a η zmax < a / 2 := by nlinarith
  rw [div_lt_iff₀ ha, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hprod_pos]
  linarith

/-- Below `magneticCriticalBeta a η` (for `0 < η < a`), `magneticMinDensity β a η` is the unique
interval-integrable Kirkwood–Monroe stationary state. -/
theorem magnetic_unique_stationary_of_lt_criticalBeta {β a η : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) (hηa : η < a)
    (hβ_lt : β < magneticCriticalBeta a η)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroe β 1 (magneticConfining η) (magneticInteraction a) ρ) :
    ∀ x, ρ x = magneticMinDensity β a η x := by
  obtain ⟨c, hc_sol, hρ_eq⟩ := (isKirkwoodMonroe_magnetic_iff hβ hη hρ).mp hKM
  obtain ⟨_, zmax, _, _, _, hqmax_pos, hsup, hqmax_ge⟩ :=
    exists_magneticNegRatio_max ha hη hηa
  have hc_pos : 0 < c := by
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · exfalso
      set z := -c
      have hz_pos : 0 < z := neg_pos.mpr hc_neg
      have hsol_z : β * a * Real.besselIRatio 0 z - z = β * η := by
        have hbr : Real.besselIRatio 0 c = -Real.besselIRatio 0 z := by
          rw [show c = -z by simp [z], Real.besselIRatio_neg 0]
        rw [hbr] at hc_sol; linarith
      have hq_eq : magneticNegRatio a η z = (β * a)⁻¹ := by
        simp only [magneticNegRatio]
        field_simp [ha.ne', hβ.ne', hz_pos.ne']
        linarith
      have hle : (β * a)⁻¹ ≤ magneticNegRatio a η zmax := hq_eq ▸ hqmax_ge z hz_pos
      rw [magneticCriticalBeta, hsup] at hβ_lt
      have hinv : a * magneticNegRatio a η zmax < β⁻¹ := by
        rwa [lt_inv_comm₀ hβ (mul_pos ha hqmax_pos)] at hβ_lt
      have hmul : a * (β * a)⁻¹ ≤ a * magneticNegRatio a η zmax :=
        mul_le_mul_of_nonneg_left hle ha.le
      have hcancel : a * (β * a)⁻¹ = β⁻¹ := by field_simp [ha.ne', hβ.ne']
      linarith
    · rw [Real.besselIRatio_zero] at hc_sol; nlinarith [mul_pos hβ hη]
    · exact hc_pos
  have hc_min : c = magneticMinParam β a η := magneticMinParam_unique hβ ha hη hc_pos hc_sol
  intro x; rw [hρ_eq x, hc_min, magneticMinDensity]

/-- When the external field dominates the interaction (`a ≤ η`), `magneticMinDensity β a η` is the
unique interval-integrable Kirkwood–Monroe stationary state for every `β > 0`. -/
theorem magnetic_unique_stationary_of_ge {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : a ≤ η)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hKM : IsKirkwoodMonroe β 1 (magneticConfining η) (magneticInteraction a) ρ) :
    ∀ x, ρ x = magneticMinDensity β a η x := by
  have hη_pos : 0 < η := lt_of_lt_of_le ha hη
  obtain ⟨c, hc_sol, hρ_eq⟩ := (isKirkwoodMonroe_magnetic_iff hβ hη_pos hρ).mp hKM
  have hc_pos : 0 < c := by
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · exfalso
      set z := -c
      have hz_pos : 0 < z := neg_pos.mpr hc_neg
      have hbr : Real.besselIRatio 0 c = -Real.besselIRatio 0 z := by
        rw [show c = -z by simp [z], Real.besselIRatio_neg 0]
      rw [hbr] at hc_sol
      have hlt1 : Real.besselIRatio 0 z < 1 := Real.besselIRatio_lt_one (by norm_num) z
      nlinarith [mul_pos hβ ha]
    · rw [Real.besselIRatio_zero] at hc_sol; nlinarith [mul_pos hβ hη_pos]
    · exact hc_pos
  have hc_min : c = magneticMinParam β a η := magneticMinParam_unique hβ ha hη_pos hc_pos hc_sol
  intro x; rw [hρ_eq x, hc_min, magneticMinDensity]

/-- Above `magneticCriticalBeta a η` (for `0 < η < a`), there exists a second stationary state
`magneticDensity c_*` with `c_* < 0 < magneticMinParam β a η`. -/
theorem exists_neg_magnetic_stationary_of_gt_criticalBeta {β a η : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hηa : η < a) (hβ_gt : magneticCriticalBeta a η < β) :
    ∃ c_star : ℝ, c_star < 0 ∧
      IsKirkwoodMonroe β 1 (magneticConfining η) (magneticInteraction a)
        (magneticDensity c_star) := by
  obtain ⟨z₀, zmax, hz₀_pos, hz₀_lt, hz₀_eq, hqmax_pos, hsup, _⟩ :=
    exists_magneticNegRatio_max ha hη hηa
  have hβ_pos : 0 < β := lt_trans (lt_trans (div_pos two_pos ha)
    (two_div_lt_magneticCriticalBeta ha hη hηa)) hβ_gt
  rw [magneticCriticalBeta, hsup] at hβ_gt
  have hlt_max : (β * a)⁻¹ < magneticNegRatio a η zmax := by
    have h1 := (inv_lt_comm₀ (mul_pos ha hqmax_pos) hβ_pos).mp hβ_gt
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr ha)
    have hL : β⁻¹ * a⁻¹ = (β * a)⁻¹ := by field_simp [hβ_pos.ne', ha.ne']
    have hR : a * magneticNegRatio a η zmax * a⁻¹ = magneticNegRatio a η zmax := by
      field_simp [ha.ne']
    linarith
  have hcont : ContinuousOn (magneticNegRatio a η) (Set.Icc z₀ zmax) :=
    ((Real.continuous_besselIRatio (by norm_num)).continuousOn.sub continuousOn_const).div
      continuousOn_id fun z hz ↦ (lt_of_lt_of_le hz₀_pos hz.1).ne'
  have hmem : (β * a)⁻¹ ∈ Set.Icc (magneticNegRatio a η z₀) (magneticNegRatio a η zmax) := by
    have h0 : magneticNegRatio a η z₀ = 0 := by simp [magneticNegRatio, hz₀_eq]
    rw [h0]
    exact ⟨by positivity, hlt_max.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc hz₀_lt.le hcont hmem
  have hz_pos : 0 < z := lt_of_lt_of_le hz₀_pos hz_mem.1
  refine ⟨-z, neg_neg_of_pos hz_pos, ?_⟩
  have hint : IntervalIntegrable (magneticDensity (-z)) volume 0 (2 * π) :=
    (continuous_magneticDensity (-z)).intervalIntegrable _ _
  refine (isKirkwoodMonroe_magnetic_iff hβ_pos hη hint).mpr ⟨-z, ?_, fun _ ↦ rfl⟩
  rw [Real.besselIRatio_neg 0]
  simp only [magneticNegRatio] at hz_eq
  have hmul := congr_arg (fun t ↦ β * a * z * t) hz_eq
  have hL :
      β * a * z * ((Real.besselIRatio 0 z - η / a) / z) =
        β * a * Real.besselIRatio 0 z - β * η := by
    field_simp [ha.ne', hz_pos.ne']
  have hR : β * a * z * (β * a)⁻¹ = z := by field_simp [hβ_pos.ne', ha.ne']
  linarith

/-! ### Global free-energy minimization by `ρ_min` and strict non-minimality of `ρ_*` -/

/-- One-dimensional reduced magnetic free energy
`Φ(R) = (a / 2) R² - β⁻¹ log(2π I₀(β (η + a R)))`. -/
noncomputable def magneticFreeEnergy1D (β a η R : ℝ) : ℝ :=
  a / 2 * R ^ 2 - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * (η + a * R)))

private lemma strictMonoOn_besselI_zero : StrictMonoOn (Real.besselI 0) (Set.Ici 0) := by
  have hcont : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun z hz ↦ ?_
  rw [interior_Ici] at hz
  have hd : HasDerivAt (Real.besselI 0) (Real.besselI 1 z) z := by
    simpa using Real.hasDerivAt_besselI 0 hz.ne'
  rw [hd.deriv]
  exact Real.besselI_pos (by norm_num) hz

private lemma hasDerivAt_magneticFreeEnergy1D {β a η R : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) (hR : 0 ≤ R) :
    HasDerivAt (magneticFreeEnergy1D β a η)
      (a * (R - Real.besselIRatio 0 (β * (η + a * R)))) R := by
  set c := β * (η + a * R)
  have hc_pos : 0 < c := mul_pos hβ (by nlinarith)
  have hsq : HasDerivAt (fun r : ℝ ↦ a / 2 * r ^ 2) (a * R) R := by
    convert ((hasDerivAt_pow 2 R).const_mul (a / 2)) using 1; ring
  have hlin : HasDerivAt (fun r : ℝ ↦ β * (η + a * r)) (β * a) R := by
    have h1 : HasDerivAt (fun r : ℝ ↦ η + a * r) a R := by
      simpa using ((hasDerivAt_id R).const_mul a).const_add η
    simpa using h1.const_mul β
  have hb0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 c) c := by
    simpa using Real.hasDerivAt_besselI 0 hc_pos.ne'
  have hden_ne : 2 * π * Real.besselI 0 c ≠ 0 :=
    (mul_pos (by positivity) (Real.besselI_zero_left_pos _)).ne'
  have hlog :
      HasDerivAt (fun r : ℝ ↦ Real.log (2 * π * Real.besselI 0 (β * (η + a * r))))
        (2 * π * (Real.besselI 1 c * (β * a)) / (2 * π * Real.besselI 0 c)) R :=
    ((hb0.comp R hlin).const_mul (2 * π)).log hden_ne
  have htot : HasDerivAt (magneticFreeEnergy1D β a η)
      (a * R - β⁻¹ * (2 * π * (Real.besselI 1 c * (β * a)) / (2 * π * Real.besselI 0 c))) R :=
    hsq.sub (hlog.const_mul β⁻¹)
  convert htot using 1
  rw [besselIRatio_zero_eq_div]
  have hI0 : Real.besselI 0 c ≠ 0 := (Real.besselI_zero_left_pos c).ne'
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  field_simp [hβ.ne', h2pi, hI0]

private lemma magneticFreeEnergy1D_strict_min {β a η R : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) (hR : 0 ≤ R)
    (hR_ne : R ≠ Real.besselIRatio 0 (magneticMinParam β a η)) :
    magneticFreeEnergy1D β a η (Real.besselIRatio 0 (magneticMinParam β a η)) <
      magneticFreeEnergy1D β a η R := by
  set cmin := magneticMinParam β a η
  set rmin := Real.besselIRatio 0 cmin
  have hcmin_pos : 0 < cmin := magneticMinParam_pos hβ ha hη
  have hrmin_pos : 0 < rmin := Real.besselIRatio_pos (by norm_num) hcmin_pos
  have hcmin_eq : β * (η + a * rmin) = cmin := by
    have h := magneticMinParam_eq hβ ha hη
    linarith
  have hcont : ContinuousOn (magneticFreeEnergy1D β a η) (Set.Ici 0) := by
    have hI0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
    have harg : Continuous (fun r : ℝ ↦ 2 * π * Real.besselI 0 (β * (η + a * r))) :=
      continuous_const.mul (hI0.comp (by fun_prop))
    have hfull : Continuous (magneticFreeEnergy1D β a η) := by
      unfold magneticFreeEnergy1D
      exact (continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul (harg.log fun _ ↦
          (mul_pos (by positivity) (Real.besselI_zero_left_pos _)).ne'))
    exact hfull.continuousOn
  have hsign : ∀ r : ℝ, 0 ≤ r →
      (r < rmin → a * (r - Real.besselIRatio 0 (β * (η + a * r))) < 0) ∧
      (rmin < r → 0 < a * (r - Real.besselIRatio 0 (β * (η + a * r)))) := by
    intro r hr
    set c := β * (η + a * r)
    have hc_pos : 0 < c := mul_pos hβ (by nlinarith)
    have hrew : a * (r - Real.besselIRatio 0 c) =
        c / β * ((1 - β * a * Real.besselIRatioDiv 0 c - β * η / c) -
          (1 - β * a * Real.besselIRatioDiv 0 cmin - β * η / cmin)) := by
      have h0 : 1 - β * a * Real.besselIRatioDiv 0 cmin - β * η / cmin = 0 := by
        rw [Real.besselIRatioDiv_eq_div 0 hcmin_pos.ne']
        field_simp [hcmin_pos.ne']
        linarith [magneticMinParam_eq hβ ha hη]
      rw [h0, sub_zero, Real.besselIRatioDiv_eq_div 0 hc_pos.ne']
      field_simp [hβ.ne', hc_pos.ne']
      simp only [c]; ring
    constructor
    · intro hlt
      have hc_lt : c < cmin := by
        rw [← hcmin_eq]; exact mul_lt_mul_of_pos_left (by nlinarith) hβ
      have h1 : Real.besselIRatioDiv 0 cmin < Real.besselIRatioDiv 0 c :=
        strictAntiOn_besselIRatioDiv_zero hc_pos hcmin_pos hc_lt
      have h2 : β * η / cmin < β * η / c :=
        div_lt_div_of_pos_left (mul_pos hβ hη) hc_pos hc_lt
      rw [hrew]
      exact mul_neg_of_pos_of_neg (div_pos hc_pos hβ) (by nlinarith [mul_pos hβ ha])
    · intro hgt
      have hc_gt : cmin < c := by
        rw [← hcmin_eq]; exact mul_lt_mul_of_pos_left (by nlinarith) hβ
      have h1 : Real.besselIRatioDiv 0 c < Real.besselIRatioDiv 0 cmin :=
        strictAntiOn_besselIRatioDiv_zero hcmin_pos hc_pos hc_gt
      have h2 : β * η / c < β * η / cmin :=
        div_lt_div_of_pos_left (mul_pos hβ hη) hcmin_pos hc_gt
      rw [hrew]
      exact mul_pos (div_pos hc_pos hβ) (by nlinarith [mul_pos hβ ha])
  rcases lt_trichotomy R rmin with hlt | rfl | hgt
  · have hanti : StrictAntiOn (magneticFreeEnergy1D β a η) (Set.Icc 0 rmin) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 rmin) (hcont.mono Set.Icc_subset_Ici_self)
        fun r hr ↦ ?_
      rw [interior_Icc] at hr
      rw [(hasDerivAt_magneticFreeEnergy1D hβ ha hη hr.1.le).deriv]
      exact (hsign r hr.1.le).1 hr.2
    exact hanti ⟨hR, hlt.le⟩ ⟨hrmin_pos.le, le_rfl⟩ hlt
  · exact (hR_ne rfl).elim
  · have hmono : StrictMonoOn (magneticFreeEnergy1D β a η) (Set.Ici rmin) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici rmin)
        (hcont.mono (Set.Ici_subset_Ici.mpr hrmin_pos.le)) fun r hr ↦ ?_
      rw [interior_Ici] at hr
      rw [(hasDerivAt_magneticFreeEnergy1D hβ ha hη (lt_trans hrmin_pos hr).le).deriv]
      exact (hsign r (lt_trans hrmin_pos hr).le).2 hr
    exact hmono le_rfl hgt.le hgt

private lemma magneticFreeEnergy1D_min {β a η R : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) (hR : 0 ≤ R) :
    magneticFreeEnergy1D β a η (Real.besselIRatio 0 (magneticMinParam β a η)) ≤
      magneticFreeEnergy1D β a η R := by
  by_cases hEq : R = Real.besselIRatio 0 (magneticMinParam β a η)
  · rw [hEq]
  · exact (magneticFreeEnergy1D_strict_min hβ ha hη hR hEq).le

/-- Exact free-energy decomposition for the magnetic Kuramoto model in terms of the KL divergence
to the aligned von Mises density `q` and the effective field magnitude
`M = √((η + a r)² + (a s)²)`. -/
theorem freeEnergy_magnetic_eq_klFun {β a η : ℝ} (hβ : 0 < β) {ρ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π)) :
    let r := cosineMoment ρ 1
    let s := sineMoment ρ 1
    let M := Real.sqrt ((η + a * r) ^ 2 + (a * s) ^ 2)
    ∃ x₀ : ℝ,
      let q : ℝ → ℝ := fun x ↦
        Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M))
      freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ =
        β⁻¹ * (∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x)) +
          a / 2 * (r ^ 2 + s ^ 2) - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * M)) := by
  intro r s M
  obtain ⟨x₀, hx₀⟩ := exists_phase_shift_unit (η + a * r) (a * s)
  refine ⟨x₀, ?_⟩
  intro q
  have hq_pos : ∀ x, 0 < q x := fun x ↦
    div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
  have hq_cont : Continuous q := by unfold q; fun_prop
  have hq_int : ∫ x in (0 : ℝ)..(2 * π), q x = 1 := by
    have hper : Function.Periodic q (2 * π) := fun x ↦ by
      simp only [q, add_sub_right_comm, Real.cos_add_two_pi]
    have hEq : q = fun x ↦ magneticDensity (β * M) (x - x₀) := by
      ext x
      exact (magneticDensity_apply (β * M) (x - x₀)).symm
    rw [hEq]
    have hper' : Function.Periodic (magneticDensity (β * M)) (2 * π) := fun x ↦ by
      simp only [magneticDensity_apply, Real.cos_add_two_pi]
    rw [integral_periodic_shift hper' x₀, integral_magneticDensity]
  have hlogq : ∀ x, Real.log (q x) =
      β * ((η + a * r) * Real.cos x + (a * s) * Real.sin x) -
        Real.log (2 * π * Real.besselI 0 (β * M)) := fun x ↦ by
    simp only [q]
    rw [Real.log_div (Real.exp_pos _).ne'
      (mul_pos (by positivity) (Real.besselI_zero_left_pos _)).ne', Real.log_exp,
      mul_assoc, ← hx₀ x]
  have hρ_logq_int : IntervalIntegrable (fun x ↦ ρ x * Real.log (q x)) volume 0 (2 * π) := by
    have hc : Continuous (fun x ↦ Real.log (q x)) := hq_cont.log fun x ↦ (hq_pos x).ne'
    exact hρ.mul_continuousOn hc.continuousOn
  have hρ_logq_val :
      ∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (q x) =
        β * (η * r + a * (r ^ 2 + s ^ 2)) - Real.log (2 * π * Real.besselI 0 (β * M)) := by
    have hEq : (fun x ↦ ρ x * Real.log (q x)) =
        fun x ↦ (β * (η + a * r)) * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) +
          (β * (a * s)) * (Real.sin (((1 : ℕ) : ℝ) * x) * ρ x) -
          Real.log (2 * π * Real.besselI 0 (β * M)) * ρ x := by
      ext x; rw [hlogq x]; simp; ring
    have hc : IntervalIntegrable (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    have hs : IntervalIntegrable (fun x ↦ Real.sin (((1 : ℕ) : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    rw [hEq, intervalIntegral.integral_sub ((hc.const_mul _).add (hs.const_mul _)) (hρ.const_mul _),
      intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← cosineMoment_def, ← sineMoment_def, hρ_int]
    simp only [r, s]; ring
  have hkl_int :
      ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
        (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) -
          (β * (η * r + a * (r ^ 2 + s ^ 2)) - Real.log (2 * π * Real.besselI 0 (β * M))) := by
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
          ∫ x in (0 : ℝ)..(2 * π), (ρ x * Real.log (ρ x) - ρ x * Real.log (q x) + q x - ρ x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by positivity)] at hx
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
  have hV_int : ∫ x in (0 : ℝ)..(2 * π), magneticConfining η x * ρ x = -η * r := by
    have hEq : (fun x ↦ magneticConfining η x * ρ x) =
        fun x ↦ (-η) * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) := by
      ext x; simp only [magneticConfining_apply, Nat.cast_one, one_mul]; ring
    rw [hEq, intervalIntegral.integral_const_mul, ← cosineMoment_def]
  have hW_int :
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          magneticInteraction a (x - y) * ρ x * ρ y) = -a * (r ^ 2 + s ^ 2) := by
    have hinner : ∀ x,
        (∫ y in (0 : ℝ)..(2 * π), magneticInteraction a (x - y) * ρ x * ρ y) =
          ρ x * periodicConv (magneticInteraction a) ρ x := fun x ↦ by
      rw [periodicConv_apply, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    simp_rw [hinner, magneticInteraction_conv a hρ]
    have hEq : (fun x ↦ ρ x * (-a * (cosineMoment ρ 1 * Real.cos x +
          sineMoment ρ 1 * Real.sin x))) =
        fun x ↦ (-a * r) * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) +
          (-a * s) * (Real.sin (((1 : ℕ) : ℝ) * x) * ρ x) := by
      ext x; simp only [r, s, Nat.cast_one, one_mul]; ring
    have hc : IntervalIntegrable (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    have hs : IntervalIntegrable (fun x ↦ Real.sin (((1 : ℕ) : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    rw [hEq, intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← cosineMoment_def, ← sineMoment_def]
    simp only [r, s]; ring
  rw [freeEnergy_def, hV_int, hW_int, hkl_int]
  field_simp [hβ.ne']; ring

/-- Exact free energy of `magneticMinDensity β a η` equals `magneticFreeEnergy1D β a η r_min`. -/
theorem freeEnergy_magneticMinDensity_eq {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) :
    freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticMinDensity β a η) =
      magneticFreeEnergy1D β a η (Real.besselIRatio 0 (magneticMinParam β a η)) := by
  set cmin := magneticMinParam β a η
  set rmin := Real.besselIRatio 0 cmin
  have hcont : Continuous (magneticMinDensity β a η) := continuous_magneticDensity cmin
  have hpos : ∀ x, 0 < magneticMinDensity β a η x := fun x ↦ by
    rw [magneticMinDensity, magneticDensity_apply]
    exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
  have hlog : Continuous (fun x ↦ magneticMinDensity β a η x *
      Real.log (magneticMinDensity β a η x)) :=
    hcont.mul (hcont.log fun x ↦ (hpos x).ne')
  have hcm : cosineMoment (magneticMinDensity β a η) 1 = rmin :=
    cosineMoment_magneticDensity cmin
  have hsm : sineMoment (magneticMinDensity β a η) 1 = 0 :=
    sineMoment_magneticDensity cmin
  have hβc : β * (η + a * rmin) = cmin := by linarith [magneticMinParam_eq hβ ha hη]
  have hlog_ρ : ∀ x, Real.log (magneticMinDensity β a η x) =
      cmin * Real.cos x - Real.log (2 * π * Real.besselI 0 cmin) := fun x ↦ by
    rw [magneticMinDensity, magneticDensity_apply,
      Real.log_div (Real.exp_pos _).ne'
        (mul_pos (by positivity) (Real.besselI_zero_left_pos _)).ne', Real.log_exp]
  have hent :
      ∫ x in (0 : ℝ)..(2 * π),
          magneticMinDensity β a η x * Real.log (magneticMinDensity β a η x) =
        cmin * rmin - Real.log (2 * π * Real.besselI 0 cmin) := by
    have hEq : (fun x ↦ magneticMinDensity β a η x * Real.log (magneticMinDensity β a η x)) =
        fun x ↦ cmin * (Real.cos (((1 : ℕ) : ℝ) * x) * magneticMinDensity β a η x) -
          Real.log (2 * π * Real.besselI 0 cmin) * magneticMinDensity β a η x := by
      ext x; rw [hlog_ρ x]; simp; ring
    have hc : IntervalIntegrable (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) *
        magneticMinDensity β a η x) volume 0 (2 * π) :=
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (((1 : ℕ) : ℝ) * x)).mul hcont)
        |>.intervalIntegrable _ _
    have hint_min : ∫ x in (0 : ℝ)..(2 * π), magneticMinDensity β a η x = 1 :=
      integral_magneticDensity cmin
    rw [hEq, intervalIntegral.integral_sub (hc.const_mul _)
        ((hcont.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← cosineMoment_def, hcm, hint_min]
    ring
  have hV_int : ∫ x in (0 : ℝ)..(2 * π), magneticConfining η x * magneticMinDensity β a η x =
      -η * rmin := by
    have hEq : (fun x ↦ magneticConfining η x * magneticMinDensity β a η x) =
        fun x ↦ (-η) * (Real.cos (((1 : ℕ) : ℝ) * x) * magneticMinDensity β a η x) := by
      ext x; simp only [magneticConfining_apply, Nat.cast_one, one_mul]; ring
    rw [hEq, intervalIntegral.integral_const_mul, ← cosineMoment_def, hcm]
  have hW_int :
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          magneticInteraction a (x - y) * magneticMinDensity β a η x *
            magneticMinDensity β a η y) = -a * rmin ^ 2 := by
    have hinner : ∀ x,
        (∫ y in (0 : ℝ)..(2 * π), magneticInteraction a (x - y) * magneticMinDensity β a η x *
            magneticMinDensity β a η y) =
          magneticMinDensity β a η x *
            periodicConv (magneticInteraction a) (magneticMinDensity β a η) x := fun x ↦ by
      rw [periodicConv_apply, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    simp_rw [hinner, magneticInteraction_conv a (hcont.intervalIntegrable _ _), hcm, hsm]
    have hEq : (fun x ↦ magneticMinDensity β a η x *
          (-a * (rmin * Real.cos x + 0 * Real.sin x))) =
        fun x ↦ (-a * rmin) * (Real.cos (((1 : ℕ) : ℝ) * x) * magneticMinDensity β a η x) := by
      ext x; simp; ring
    rw [hEq, intervalIntegral.integral_const_mul, ← cosineMoment_def, hcm]
    ring
  rw [freeEnergy_def, magneticFreeEnergy1D, hent, hV_int, hW_int, hβc]
  have hlin : β⁻¹ * (cmin * rmin) - η * rmin = a * rmin ^ 2 := by
    rw [← hβc]; field_simp [hβ.ne']; ring
  linarith

/-- Global free-energy minimization: for all `β > 0, a > 0, η > 0`, `magneticMinDensity β a η`
minimizes the free energy over all probability densities on `[0, 2π]` with finite entropy. -/
theorem magneticMinDensity_minimizes_freeEnergy {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π)) :
    freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticMinDensity β a η) ≤
      freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ := by
  obtain ⟨x₀, hkl⟩ := freeEnergy_magnetic_eq_klFun (a := a) (η := η) hβ hρ hρ_nn hρ_int hρ_log
  dsimp only at hkl
  set r := cosineMoment ρ 1
  set s := sineMoment ρ 1
  set R := Real.sqrt (r ^ 2 + s ^ 2)
  set M := Real.sqrt ((η + a * r) ^ 2 + (a * s) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hr_le_R : r ≤ R := by
    have hsq : r ^ 2 ≤ R ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg s]
    nlinarith [sq_nonneg (R - r)]
  have hM_le : M ≤ η + a * R := by
    have hsq : M ^ 2 ≤ (η + a * R) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hR2 : R ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
      have hdiff : (η + a * R) ^ 2 - ((η + a * r) ^ 2 + (a * s) ^ 2) =
          2 * η * a * (R - r) + a ^ 2 * (R ^ 2 - (r ^ 2 + s ^ 2)) := by ring
      rw [hR2, sub_self, mul_zero, add_zero] at hdiff
      nlinarith [mul_pos hη ha, hr_le_R]
    have hrhs_pos : 0 ≤ η + a * R := by nlinarith
    nlinarith [sq_nonneg (η + a * R - M)]
  have hI0_le : Real.besselI 0 (β * M) ≤ Real.besselI 0 (β * (η + a * R)) :=
    strictMonoOn_besselI_zero.monotoneOn (mul_nonneg hβ.le hM_nn)
      (mul_nonneg hβ.le (by nlinarith)) (mul_le_mul_of_nonneg_left hM_le hβ.le)
  have hlog_le : Real.log (2 * π * Real.besselI 0 (β * M)) ≤
      Real.log (2 * π * Real.besselI 0 (β * (η + a * R))) :=
    Real.log_le_log (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
      (mul_le_mul_of_nonneg_left hI0_le (by positivity))
  have hkl_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π),
      (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M))) *
        InformationTheory.klFun (ρ x /
          (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M)))) :=
    intervalIntegral.integral_nonneg (by positivity) fun x hx ↦ by
      have hq_pos : 0 < Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M)) :=
        div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
      exact mul_nonneg hq_pos.le
        (InformationTheory.klFun_nonneg (div_nonneg (hρ_nn x hx) hq_pos.le))
  have hmin := magneticFreeEnergy1D_min hβ ha hη hR_nn
  rw [freeEnergy_magneticMinDensity_eq hβ ha hη, hkl]
  have hR2 : R ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : magneticFreeEnergy1D β a η R ≤
      a / 2 * (r ^ 2 + s ^ 2) - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * M)) := by
    rw [magneticFreeEnergy1D, hR2]
    nlinarith [inv_nonneg.mpr hβ.le]
  have h2 : 0 ≤ β⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
      (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M))) *
        InformationTheory.klFun (ρ x /
          (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M)))) :=
    mul_nonneg (inv_nonneg.mpr hβ.le) hkl_nn
  linarith

/-- Every negative-branch stationary state `magneticDensity c_*` (`c_* < 0`) is strictly
non-minimizing: its free energy is strictly greater than that of `magneticMinDensity β a η`. -/
theorem freeEnergy_magneticMinDensity_lt_of_neg_param {β a η c_star : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η) (hc : c_star < 0) :
    freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticMinDensity β a η) <
      freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticDensity c_star) := by
  have hcont : Continuous (magneticDensity c_star) := continuous_magneticDensity c_star
  have hpos : ∀ x, 0 < magneticDensity c_star x := fun x ↦ by
    rw [magneticDensity_apply]
    exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
  have hlog : Continuous (fun x ↦ magneticDensity c_star x *
      Real.log (magneticDensity c_star x)) :=
    hcont.mul (hcont.log fun x ↦ (hpos x).ne')
  obtain ⟨x₀, hkl⟩ := freeEnergy_magnetic_eq_klFun (a := a) (η := η) hβ
    (hcont.intervalIntegrable _ _) (fun x _ ↦ (hpos x).le) (integral_magneticDensity c_star)
    (hlog.intervalIntegrable _ _)
  dsimp only at hkl
  have hcm : cosineMoment (magneticDensity c_star) 1 = Real.besselIRatio 0 c_star :=
    cosineMoment_magneticDensity c_star
  have hsm : sineMoment (magneticDensity c_star) 1 = 0 :=
    sineMoment_magneticDensity c_star
  set r := Real.besselIRatio 0 c_star
  have hr_neg : r < 0 := by
    have hpos_neg : 0 < Real.besselIRatio 0 (-c_star) :=
      Real.besselIRatio_pos (by norm_num) (neg_pos.mpr hc)
    have hneg : Real.besselIRatio 0 c_star = -Real.besselIRatio 0 (-c_star) := calc
      Real.besselIRatio 0 c_star = Real.besselIRatio 0 (-(-c_star)) := by rw [neg_neg]
      _ = -Real.besselIRatio 0 (-c_star) := Real.besselIRatio_neg 0 (-c_star)
    linarith
  set R := -r
  have hR_pos : 0 < R := neg_pos.mpr hr_neg
  have hM_lt : Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) < η + a * R := by
    rw [mul_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    rw [abs_lt]
    constructor <;> nlinarith [mul_pos ha hR_pos]
  have hI0_lt : Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2)) <
      Real.besselI 0 (β * (η + a * R)) :=
    strictMonoOn_besselI_zero (mul_nonneg hβ.le (Real.sqrt_nonneg _))
      (mul_nonneg hβ.le (by nlinarith)) (mul_lt_mul_of_pos_left hM_lt hβ)
  have hlog_lt : Real.log (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2))) <
      Real.log (2 * π * Real.besselI 0 (β * (η + a * R))) :=
    Real.log_lt_log (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
      (mul_lt_mul_of_pos_left hI0_lt (by positivity))
  have hkl_nn : 0 ≤ ∫ x in (0 : ℝ)..(2 * π),
      (Real.exp (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) * Real.cos (x - x₀)) /
        (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2)))) *
        InformationTheory.klFun (magneticDensity c_star x /
          (Real.exp (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) * Real.cos (x - x₀)) /
            (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2))))) :=
    intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ by
      have hq_pos : 0 < Real.exp (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) *
          Real.cos (x - x₀)) /
          (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2))) :=
        div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
      exact mul_nonneg hq_pos.le
        (InformationTheory.klFun_nonneg (div_nonneg (hpos x).le hq_pos.le))
  have hmin := magneticFreeEnergy1D_min hβ ha hη hR_pos.le
  rw [freeEnergy_magneticMinDensity_eq hβ ha hη, hkl]
  rw [hcm, hsm]
  have hR2 : R ^ 2 = r ^ 2 + 0 ^ 2 := by simp only [R]; ring
  have h1 : magneticFreeEnergy1D β a η R <
      a / 2 * (r ^ 2 + 0 ^ 2) -
        β⁻¹ * Real.log (2 * π *
          Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2))) := by
    rw [magneticFreeEnergy1D, hR2]
    nlinarith [inv_pos.mpr hβ]
  have h2 : 0 ≤ β⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
      (Real.exp (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) * Real.cos (x - x₀)) /
        (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2)))) *
        InformationTheory.klFun (magneticDensity c_star x /
          (Real.exp (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2) * Real.cos (x - x₀)) /
            (2 * π * Real.besselI 0 (β * Real.sqrt ((η + a * r) ^ 2 + (a * 0) ^ 2))))) :=
    mul_nonneg (inv_nonneg.mpr hβ.le) hkl_nn
  linarith

/-- Uniqueness of the global free-energy minimizer: any admissible probability density `ρ` on
`[0, 2π]` whose free energy is at most that of `magneticMinDensity β a η` coincides with
`magneticMinDensity β a η` almost everywhere on `(0, 2π]`. -/
theorem magneticMinDensity_unique_minimizer {β a η : ℝ} (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η)
    {ρ : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hρ_log : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π))
    (hle : freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ ≤
      freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticMinDensity β a η)) :
    ρ =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * π))] magneticMinDensity β a η := by
  obtain ⟨x₀, hkl⟩ := freeEnergy_magnetic_eq_klFun (a := a) (η := η) hβ hρ hρ_nn hρ_int hρ_log
  dsimp only at hkl
  set r := cosineMoment ρ 1
  set s := sineMoment ρ 1
  set R := Real.sqrt (r ^ 2 + s ^ 2)
  set M := Real.sqrt ((η + a * r) ^ 2 + (a * s) ^ 2)
  set cmin := magneticMinParam β a η
  set rmin := Real.besselIRatio 0 cmin
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hr_le_R : r ≤ R := by
    have hsq : r ^ 2 ≤ R ^ 2 := by rw [hR2]; linarith [sq_nonneg s]
    nlinarith [sq_nonneg (R - r)]
  have hM_le : M ≤ η + a * R := by
    have hsq : M ^ 2 ≤ (η + a * R) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hdiff : (η + a * R) ^ 2 - ((η + a * r) ^ 2 + (a * s) ^ 2) =
          2 * η * a * (R - r) + a ^ 2 * (R ^ 2 - (r ^ 2 + s ^ 2)) := by ring
      rw [hR2, sub_self, mul_zero, add_zero] at hdiff
      nlinarith [mul_pos hη ha, hr_le_R]
    have hrhs_pos : 0 ≤ η + a * R := by nlinarith
    nlinarith [sq_nonneg (η + a * R - M)]
  have hkl_nn : 0 ≤ β⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
      (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M))) *
        InformationTheory.klFun (ρ x /
          (Real.exp (β * M * Real.cos (x - x₀)) / (2 * π * Real.besselI 0 (β * M)))) :=
    mul_nonneg (inv_nonneg.mpr hβ.le)
      (intervalIntegral.integral_nonneg (by positivity) fun x hx ↦ by
        have hq_pos : 0 < Real.exp (β * M * Real.cos (x - x₀)) /
            (2 * π * Real.besselI 0 (β * M)) :=
          div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
        exact mul_nonneg hq_pos.le
           (InformationTheory.klFun_nonneg (div_nonneg (hρ_nn x hx) hq_pos.le)))
  have hI0_le : Real.besselI 0 (β * M) ≤ Real.besselI 0 (β * (η + a * R)) :=
    strictMonoOn_besselI_zero.monotoneOn (mul_nonneg hβ.le hM_nn)
      (mul_nonneg hβ.le (by nlinarith)) (mul_le_mul_of_nonneg_left hM_le hβ.le)
  have hlog_le : Real.log (2 * π * Real.besselI 0 (β * M)) ≤
      Real.log (2 * π * Real.besselI 0 (β * (η + a * R))) :=
    Real.log_le_log (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
      (mul_le_mul_of_nonneg_left hI0_le (by positivity))
  have h1 : magneticFreeEnergy1D β a η R ≤
      a / 2 * (r ^ 2 + s ^ 2) - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * M)) := by
    rw [magneticFreeEnergy1D, hR2]
    nlinarith [inv_nonneg.mpr hβ.le]
  rw [freeEnergy_magneticMinDensity_eq hβ ha hη, hkl] at hle
  have hR_eq : R = rmin := by
    by_contra hne
    have hlt := magneticFreeEnergy1D_strict_min hβ ha hη hR_nn hne
    linarith
  have hr_eq : r = R := by
    rcases eq_or_lt_of_le hr_le_R with hEq | hlt
    · exact hEq
    · exfalso
      have hM_lt : M < η + a * R := by
        have hsq : M ^ 2 < (η + a * R) ^ 2 := by
           rw [Real.sq_sqrt (by positivity)]
           have hdiff : (η + a * R) ^ 2 - ((η + a * r) ^ 2 + (a * s) ^ 2) =
               2 * η * a * (R - r) + a ^ 2 * (R ^ 2 - (r ^ 2 + s ^ 2)) := by ring
           rw [hR2, sub_self, mul_zero, add_zero] at hdiff
           nlinarith [mul_pos hη ha, hlt]
        nlinarith [sq_nonneg (η + a * R - M)]
      have hI0_lt : Real.besselI 0 (β * M) < Real.besselI 0 (β * (η + a * R)) :=
        strictMonoOn_besselI_zero (mul_nonneg hβ.le hM_nn) (mul_nonneg hβ.le (by nlinarith))
          (mul_lt_mul_of_pos_left hM_lt hβ)
      have hlog_lt : Real.log (2 * π * Real.besselI 0 (β * M)) <
          Real.log (2 * π * Real.besselI 0 (β * (η + a * R))) :=
        Real.log_lt_log (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
          (mul_lt_mul_of_pos_left hI0_lt (by positivity))
      have h1_lt : magneticFreeEnergy1D β a η R <
          a / 2 * (r ^ 2 + s ^ 2) - β⁻¹ * Real.log (2 * π * Real.besselI 0 (β * M)) := by
        rw [magneticFreeEnergy1D, hR2]
        nlinarith [inv_pos.mpr hβ]
      have hmin := magneticFreeEnergy1D_min hβ ha hη hR_nn
      linarith
  have hs_eq : s = 0 := by
    have hs2 : s ^ 2 = 0 := by rw [← hr_eq] at hR2; linarith
    exact sq_eq_zero_iff.mp hs2
  have hβc : β * (η + a * rmin) = cmin := by linarith [magneticMinParam_eq hβ ha hη]
  set q : ℝ → ℝ := magneticMinDensity β a η
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    rw [show q x = magneticDensity cmin x from rfl, magneticDensity_apply]
    exact div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.besselI_zero_left_pos _))
  have hq_cont : Continuous q := continuous_magneticDensity cmin
  have hq_int : ∫ x in (0 : ℝ)..(2 * π), q x = 1 := integral_magneticDensity cmin
  have hlogq : ∀ x, Real.log (q x) = cmin * Real.cos x - Real.log (2 * π * Real.besselI 0 cmin) :=
    fun x ↦ by
      simp only [q, magneticMinDensity, magneticDensity_apply]
      rw [Real.log_div (Real.exp_pos _).ne'
        (mul_pos (by positivity) (Real.besselI_zero_left_pos _)).ne', Real.log_exp]
  have hρ_logq_int : IntervalIntegrable (fun x ↦ ρ x * Real.log (q x)) volume 0 (2 * π) :=
    hρ.mul_continuousOn (hq_cont.log fun x ↦ (hq_pos x).ne').continuousOn
  have hρ_logq_val :
      ∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (q x) =
        cmin * rmin - Real.log (2 * π * Real.besselI 0 cmin) := by
    have hEq : (fun x ↦ ρ x * Real.log (q x)) =
        fun x ↦ cmin * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) -
          Real.log (2 * π * Real.besselI 0 cmin) * ρ x := by
      ext x; rw [hlogq x]; simp; ring
    have hc : IntervalIntegrable (fun x ↦ Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) volume 0 (2 * π) :=
      hρ.continuousOn_mul (by fun_prop)
    rw [hEq, intervalIntegral.integral_sub (hc.const_mul _) (hρ.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← cosineMoment_def, hρ_int, show cosineMoment ρ 1 = rmin by rw [← hR_eq, ← hr_eq]]
    ring
  have hkl_congr : Set.EqOn
      (fun x ↦ q x * InformationTheory.klFun (ρ x / q x))
      (fun x ↦ ρ x * Real.log (ρ x) - ρ x * Real.log (q x) + q x - ρ x)
      (Set.Icc (0 : ℝ) (2 * π)) := by
    intro x hx
    dsimp only
    rw [InformationTheory.klFun_apply]
    rcases eq_or_lt_of_le (hρ_nn x hx) with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (hq_pos x).ne']; field_simp [(hq_pos x).ne']
  have hkl_int_val :
      ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
        (∫ x in (0 : ℝ)..(2 * π), ρ x * Real.log (ρ x)) -
          (cmin * rmin - Real.log (2 * π * Real.besselI 0 cmin)) := by
    have hcongr :
        ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) =
          ∫ x in (0 : ℝ)..(2 * π), (ρ x * Real.log (ρ x) - ρ x * Real.log (q x) + q x - ρ x) :=
      intervalIntegral.integral_congr fun x hx ↦
        hkl_congr (by rwa [Set.uIcc_of_le (by positivity)] at hx)
    rw [hcongr,
      intervalIntegral.integral_sub ((hρ_log.sub hρ_logq_int).add (hq_cont.intervalIntegrable _ _))
        hρ,
      intervalIntegral.integral_add (hρ_log.sub hρ_logq_int) (hq_cont.intervalIntegrable _ _),
      intervalIntegral.integral_sub hρ_log hρ_logq_int, hρ_logq_val, hq_int, hρ_int]
    ring
  have hV_int : ∫ x in (0 : ℝ)..(2 * π), magneticConfining η x * ρ x = -η * rmin := by
    have hEq : (fun x ↦ magneticConfining η x * ρ x) =
        fun x ↦ (-η) * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) := by
      ext x; simp only [magneticConfining_apply, Nat.cast_one, one_mul]; ring
    rw [hEq, intervalIntegral.integral_const_mul, ← cosineMoment_def,
      show cosineMoment ρ 1 = rmin by rw [← hR_eq, ← hr_eq]]
  have hW_int :
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          magneticInteraction a (x - y) * ρ x * ρ y) = -a * rmin ^ 2 := by
    have hinner : ∀ x,
        (∫ y in (0 : ℝ)..(2 * π), magneticInteraction a (x - y) * ρ x * ρ y) =
          ρ x * periodicConv (magneticInteraction a) ρ x := fun x ↦ by
      rw [periodicConv_apply, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    simp_rw [hinner, magneticInteraction_conv a hρ]
    have hr' : cosineMoment ρ 1 = rmin := by rw [← hR_eq, ← hr_eq]
    have hs' : sineMoment ρ 1 = 0 := hs_eq
    have hEq : (fun x ↦ ρ x * (-a * (cosineMoment ρ 1 * Real.cos x +
          sineMoment ρ 1 * Real.sin x))) =
        fun x ↦ (-a * rmin) * (Real.cos (((1 : ℕ) : ℝ) * x) * ρ x) := by
      ext x; rw [hr', hs']; simp; ring
    rw [hEq, intervalIntegral.integral_const_mul, ← cosineMoment_def, hr']; ring
  have hfe_eq : freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ =
      magneticFreeEnergy1D β a η rmin +
        β⁻¹ * ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) := by
    rw [freeEnergy_def, magneticFreeEnergy1D, hV_int, hW_int, hkl_int_val, hβc]
    have hlin : β⁻¹ * (cmin * rmin) - η * rmin = a * rmin ^ 2 := by
      rw [← hβc]; field_simp [hβ.ne']; ring
    linarith
  have hkl_le0 : ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) ≤ 0 := by
    have hle' : freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ ≤
        magneticFreeEnergy1D β a η rmin := by
      rw [hkl]
      exact hle
    rw [hfe_eq] at hle'
    have hprod_le : β⁻¹ * ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) ≤ 0 :=
      by linarith
    exact nonpos_of_mul_nonpos_right hprod_le (inv_pos.mpr hβ)
  have hkl_ge0 : 0 ≤ ∫ x in (0 : ℝ)..(2 * π), q x * InformationTheory.klFun (ρ x / q x) :=
    intervalIntegral.integral_nonneg (by positivity) fun x hx ↦
      mul_nonneg (hq_pos x).le
        (InformationTheory.klFun_nonneg (div_nonneg (hρ_nn x hx) (hq_pos x).le))
  have hkl_zero :
      ∫ x in Set.Ioc (0 : ℝ) (2 * π), q x * InformationTheory.klFun (ρ x / q x) = 0 := by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    exact le_antisymm hkl_le0 hkl_ge0
  have hkl_intble : IntegrableOn (fun x ↦ q x * InformationTheory.klFun (ρ x / q x))
      (Set.Ioc (0 : ℝ) (2 * π)) volume := by
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    have hint2 : IntegrableOn (fun x ↦ ρ x * Real.log (ρ x) - ρ x * Real.log (q x) + q x - ρ x)
        (Set.Ioc (0 : ℝ) (2 * π)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi).mp
        (((hρ_log.sub hρ_logq_int).add (hq_cont.intervalIntegrable _ _)).sub hρ)
    exact hint2.congr_fun
      (fun x hx ↦ (hkl_congr (Set.Ioc_subset_Icc_self hx)).symm) measurableSet_Ioc
  have hkl_nn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (2 * π))]
      fun x ↦ q x * InformationTheory.klFun (ρ x / q x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (hq_pos x).le (InformationTheory.klFun_nonneg
      (div_nonneg (hρ_nn x (Set.Ioc_subset_Icc_self hx)) (hq_pos x).le))
  have hzero_ae : (fun x ↦ q x * InformationTheory.klFun (ρ x / q x)) =ᵐ[
      volume.restrict (Set.Ioc (0 : ℝ) (2 * π))] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hkl_nn_ae hkl_intble).mp hkl_zero
  filter_upwards [hzero_ae, ae_restrict_mem measurableSet_Ioc] with x hx hmem
  have hklx : InformationTheory.klFun (ρ x / q x) = 0 := by
    have hmul : q x * InformationTheory.klFun (ρ x / q x) = 0 := hx
    exact (mul_eq_zero.mp hmul).resolve_left (hq_pos x).ne'
  have hdiv1 : ρ x / q x = 1 :=
    (InformationTheory.klFun_eq_zero_iff (div_nonneg (hρ_nn x (Set.Ioc_subset_Icc_self hmem))
      (hq_pos x).le)).mp hklx
  exact (div_eq_one_iff_eq (hq_pos x).ne').mp hdiv1

/-- Pointwise uniqueness of the global free-energy minimizer for continuous `2π`-periodic
probability densities: `magneticMinDensity β a η` is the unique continuous `2π`-periodic global
minimizer of the magnetic Kuramoto free energy. -/
theorem magneticMinDensity_unique_minimizer_continuous {β a η : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (hη : 0 < η)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ (2 * π))
    (hρ_nn : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), 0 ≤ ρ x)
    (hρ_int : ∫ x in (0 : ℝ)..(2 * π), ρ x = 1)
    (hle : freeEnergy β 1 (magneticConfining η) (magneticInteraction a) ρ ≤
      freeEnergy β 1 (magneticConfining η) (magneticInteraction a) (magneticMinDensity β a η)) :
    ∀ x, ρ x = magneticMinDensity β a η x := by
  have hlog_int : IntervalIntegrable (fun x ↦ ρ x * Real.log (ρ x)) volume 0 (2 * π) :=
    (Real.continuous_mul_log.comp hρ_cont).intervalIntegrable _ _
  have hae := magneticMinDensity_unique_minimizer hβ ha hη
    (hρ_cont.intervalIntegrable _ _) hρ_nn hρ_int hlog_int hle
  have hq_cont : Continuous (magneticMinDensity β a η) :=
    continuous_magneticDensity (magneticMinParam β a η)
  have hq_per : Function.Periodic (magneticMinDensity β a η) (2 * π) := fun x ↦ by
    simp only [magneticMinDensity, magneticDensity_apply, Real.cos_add_two_pi]
  have hsq_int : ∫ x in (0 : ℝ)..(2 * π), (ρ x - magneticMinDensity β a η x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    have hzero : (fun x ↦ (ρ x - magneticMinDensity β a η x) ^ 2) =ᵐ[
        volume.restrict (Set.Ioc (0 : ℝ) (2 * π))] 0 :=
      hae.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hzero]
    simp only [Pi.zero_apply, integral_zero]
  have hon : ∀ x ∈ Set.Icc (0 : ℝ) (2 * π), ρ x = magneticMinDensity β a η x := by
    intro x hx
    by_contra hne
    have hcont_sq : Continuous (fun y ↦ (ρ y - magneticMinDensity β a η y) ^ 2) :=
      (hρ_cont.sub hq_cont).pow 2
    have hpos := intervalIntegral.integral_pos (by positivity)
      hcont_sq.continuousOn (fun y _ ↦ sq_nonneg _)
      ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
    linarith
  intro x
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set m : ℤ := ⌊x / (2 * π)⌋
  set x₀ : ℝ := x - (m : ℝ) * (2 * π)
  have hx₀ : x₀ ∈ Set.Icc (0 : ℝ) (2 * π) :=
    ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))],
      by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩
  have hshift1 : ρ (x₀ + (m : ℝ) * (2 * π)) = ρ x₀ := by
    simpa [zsmul_eq_mul] using hρ_per.int_mul m x₀
  have hshift2 : magneticMinDensity β a η (x₀ + (m : ℝ) * (2 * π)) =
      magneticMinDensity β a η x₀ := by
    simpa [zsmul_eq_mul] using hq_per.int_mul m x₀
  rw [show x = x₀ + (m : ℝ) * (2 * π) by simp only [x₀]; ring, hshift1, hshift2]
  exact hon x₀ hx₀

end Papers.arxiv_2406_04884
