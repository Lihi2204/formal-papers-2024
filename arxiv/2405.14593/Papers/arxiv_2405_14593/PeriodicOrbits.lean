module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.CircularEigenvalues
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coplanar Circular Periodic Orbits (`\ref{thm:existence_periodic_orbits}`)

Dimensionless reduction, monotonicity (`\ref{lem:firstcondition_op}`), energy-level curves, and
existence and uniqueness of circular coplanar periodic orbits
(`\ref{thm:existence_periodic_orbits}`) from `arXiv:2405.14593v1` (compiled `Averaged.tex`,
Sections 3.2 and 5.1).

## Main declarations

* `hatHCPCirc`, `hatHAVCirc`, `hatHCP1Star`, `periodicA`, `periodicB`, `periodicC`, `periodicF`,
  `calHCPCirc_eq_hatHCPCirc`, `lem_firstcondition_op`: dimensionless coplanar Hamiltonian and
  Section 5.1 strict monotonicity on `\hat{\Gamma} \in [0, 0.49]`, `\delta \in [0, \delta_{\max}]`.
* `EMax`, `EMin`, `hatEMax`, `hatEMin`, `hatGammaLevel`, `gammaLevel`, `hatTimeOfH`, `hatHOfEnergy`,
  `hatGammaOfEnergy`, `hatPeriodOfEnergy`: energy bounds, real-analytic level curves via the
  implicit function theorem, and quadrature angle-time maps.
* `orbitPeriod`, `orbitH`, `orbitGamma`, `cylCircField`, `thm_existence_periodic_orbits`:
  existence, periodicity on `Real.Angle \times \mathbb{R}`, Hamiltonian ODE satisfaction
  (`ODE.IsNonautODESolOn`), energy preservation, smoothness, and uniqueness of periodic orbits on
  `[0, 0.49 L]` for `L \in (0, L_{\max}]` and `E \in [\mathbf{E}_{\min}(L), \mathbf{E}_{\max}(L)]`.
-/

@[expose] public section

namespace Papers.arxiv_2405_14593

open Real Filter Set
open scoped ContDiff Topology

/-! ### Section 1: Dimensionless Coplanar Hamiltonian and Section 5.1 (`lem:firstcondition_op`) -/

/-- Dimensionless circular coplanar Hamiltonian `\widehat{\mathcal{H}}_{\CP}(0, s, 0, h)`. -/
noncomputable def hatHCPCirc (s h d : ℝ) : ℝ :=
  (1 - 12 * s - 12 * s ^ 2) * (1 + d * U2_00 / 2) -
    d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h +
      (U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h))

/-- Dimensionless circular $h$-averaged Hamiltonian `\widehat{\mathcal{H}}_{\AV}(0, s, 0)`. -/
noncomputable def hatHAVCirc (s d : ℝ) : ℝ :=
  (1 - 12 * s - 12 * s ^ 2) * (1 + d * U2_00 / 2)

/-- Dimensionless circular resonant perturbation `\widehat{\mathcal{H}}_{\CP,1}^*(0, s, 0, h)`. -/
noncomputable def hatHCP1Star (s h : ℝ) : ℝ :=
  -2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h -
    (U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)

/-- Dimensionless frequency factor `A(\hat\Gamma; \delta)` from Section 5.1. -/
noncomputable def periodicA (s d : ℝ) : ℝ :=
  (1 + 2 * s) * (1 + d * U2_00 / 2)

/-- Dimensionless first harmonic coefficient `B(\hat\Gamma; \delta)` from Section 5.1. -/
noncomputable def periodicB (s d : ℝ) : ℝ :=
  (2 / 3 : ℝ) * d * U2_10 * (1 - 4 * s - 4 * s ^ 2) / Real.sqrt ((1 - 2 * s) * (3 + 2 * s))

/-- Dimensionless second harmonic coefficient `C(\hat\Gamma; \delta)` from Section 5.1. -/
noncomputable def periodicC (s d : ℝ) : ℝ :=
  -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * s)

/-- Dimensionless radial derivative factor `f(h; \hat\Gamma, \delta)` from Section 5.1. -/
noncomputable def periodicF (s h d : ℝ) : ℝ :=
  periodicA s d + periodicB s d * Real.cos h + periodicC s d * Real.cos (2 * h)

lemma hatHCPCirc_def (s h d : ℝ) :
    hatHCPCirc s h d =
      (1 - 12 * s - 12 * s ^ 2) * (1 + d * U2_00 / 2) -
        d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h +
          (U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h)) := rfl

lemma hatHAVCirc_def (s d : ℝ) :
    hatHAVCirc s d = (1 - 12 * s - 12 * s ^ 2) * (1 + d * U2_00 / 2) := rfl

lemma hatHCP1Star_def (s h : ℝ) :
    hatHCP1Star s h =
      -2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos h -
        (U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * h) := rfl

lemma periodicA_def (s d : ℝ) : periodicA s d = (1 + 2 * s) * (1 + d * U2_00 / 2) := rfl

lemma periodicB_def (s d : ℝ) :
    periodicB s d =
      (2 / 3 : ℝ) * d * U2_10 * (1 - 4 * s - 4 * s ^ 2) /
        Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := rfl

lemma periodicC_def (s d : ℝ) : periodicC s d = -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * s) := rfl

lemma periodicF_def (s h d : ℝ) :
    periodicF s h d = periodicA s d + periodicB s d * Real.cos h +
      periodicC s d * Real.cos (2 * h) := rfl

lemma hatHCPCirc_eq_add (s h d : ℝ) :
    hatHCPCirc s h d = hatHAVCirc s d + d * hatHCP1Star s h := by
  rw [hatHCPCirc_def, hatHAVCirc_def, hatHCP1Star_def]; ring

private lemma sqrt_scaling {L s : ℝ} (hL : 0 ≤ L) :
    Real.sqrt ((L - 2 * (L * s)) * (3 * L + 2 * (L * s))) =
      L * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := by
  rw [show (L - 2 * (L * s)) * (3 * L + 2 * (L * s)) =
      L ^ 2 * ((1 - 2 * s) * (3 + 2 * s)) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL]

/-- Scaling reduction of `\mathcal{H}_{\CP}(0, L s, 0, h)` to `hatHCPCirc s h (delta L)`. -/
theorem calHCPCirc_eq_hatHCPCirc {L s h : ℝ} (hL : 0 < L) :
    calHCP L 0 (L * s) 0 h = (rho0 / (16 * L ^ 6)) * hatHCPCirc s h (delta L) := by
  change calHCPCirc L (L * s) h = _
  rw [calHCPCirc_eq hL.ne', sqrt_scaling hL.le, rho1Model_def, delta_def, hatHCPCirc_def]
  field_simp [hL.ne']; ring

lemma calHAV_eq_hatHAVCirc {L s : ℝ} (hL : L ≠ 0) :
    calHAV L 0 (L * s) 0 = (rho0 / (16 * L ^ 6)) * hatHAVCirc s (delta L) := by
  have h2L : (2 * L : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hL
  rw [calHAV_def, calH0_def, calHAV1_def, calHAV1With_def, calDPoincare_def, hatHAVCirc_def,
    rho1Model_def, delta_def]
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, mul_zero]
  simp only [inv_eq_one_div]; field_simp [hL, h2L]; ring

lemma calHCP1_sub_calHAV1_eq {L s h : ℝ} (hL : 0 < L) :
    calHCP1 L 0 (L * s) 0 h - calHAV1 L 0 (L * s) 0 =
      (rho1Model / (16 * L ^ 2)) * hatHCP1Star s h := by
  have ha : (alpha L) ^ 3 ≠ 0 := pow_ne_zero 3 (alpha_pos hL).ne'
  have hdiff : (alpha L) ^ 3 * (calHCP1 L 0 (L * s) 0 h - calHAV1 L 0 (L * s) 0) =
      calHCP L 0 (L * s) 0 h - calHAV L 0 (L * s) 0 := by
    rw [calHCP_def, calHAV_def]; ring
  rw [calHCPCirc_eq_hatHCPCirc hL, calHAV_eq_hatHAVCirc hL.ne', hatHCPCirc_eq_add] at hdiff
  have hfac : (rho0 / (16 * L ^ 6)) * (hatHAVCirc s (delta L) + delta L * hatHCP1Star s h) -
      (rho0 / (16 * L ^ 6)) * hatHAVCirc s (delta L) =
      (alpha L) ^ 3 * ((rho1Model / (16 * L ^ 2)) * hatHCP1Star s h) := by
    rw [delta_def, rho1Model_def]; field_simp [hL.ne']; ring
  rw [hfac] at hdiff
  exact mul_left_cancel₀ ha hdiff

lemma hasDerivAt_hatHCPCirc {s h d : ℝ} (hs0 : -(3 / 2 : ℝ) < s) (hs1 : s < 1 / 2) :
    HasDerivAt (fun t ↦ hatHCPCirc t h d) (-12 * periodicF s h d) s := by
  have hrad : 0 < (1 - 2 * s) * (3 + 2 * s) := mul_pos (by linarith) (by linarith)
  have hs_ne : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hs_sq := Real.sq_sqrt hrad.le
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - 12 * t - 12 * t ^ 2) * (1 + d * U2_00 / 2))
      ((-12 - 24 * s) * (1 + d * U2_00 / 2)) s := by
    have hp := ((hasDerivAt_const s (1 : ℝ)).fun_sub
      ((hasDerivAt_id' s).const_mul 12)).fun_sub ((hasDerivAt_pow 2 s).const_mul 12)
    exact (hp.mul_const _).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hR : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) * (3 + 2 * t)) (-4 - 8 * s) s := by
    have ha := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul 2)
    have hb := (hasDerivAt_const s (3 : ℝ)).fun_add ((hasDerivAt_id' s).const_mul 2)
    exact (ha.fun_mul hb).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun t : ℝ ↦ 2 * U2_10 * Real.sqrt ((1 - 2 * t) * (3 + 2 * t)) * (2 * t + 1) * Real.cos h)
      ((2 * U2_10 * ((-4 - 8 * s) / (2 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)))) * (2 * s + 1) +
        2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * 2) * Real.cos h) s := by
    have hsq := (hR.sqrt hrad.ne').const_mul (2 * U2_10)
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).add_const 1
    exact ((hsq.fun_mul hlin).mul_const (Real.cos h)).congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (U2_20 / 2) * (1 - 2 * t) * (3 + 2 * t) * Real.cos (2 * h))
      ((U2_20 / 2) * (-4 - 8 * s) * Real.cos (2 * h)) s := by
    have heq : (fun t : ℝ ↦ (U2_20 / 2) * (1 - 2 * t) * (3 + 2 * t) * Real.cos (2 * h)) =
        fun t ↦ (U2_20 / 2) * ((1 - 2 * t) * (3 + 2 * t)) * Real.cos (2 * h) := by
      funext t; ring
    rw [heq]; exact ((hR.const_mul (U2_20 / 2)).mul_const (Real.cos (2 * h))).congr_deriv (by ring)
  simp_rw [hatHCPCirc_def]
  refine (h1.fun_sub ((h2.fun_add h3).const_mul d)).congr_deriv ?_
  rw [periodicF_def, periodicA_def, periodicB_def, periodicC_def]
  field_simp [hs_ne]
  have hsq' : Real.sqrt ((1 - s * 2) * (3 + s * 2)) ^ 2 = (1 - s * 2) * (3 + s * 2) := by
    convert hs_sq using 3 <;> ring
  rw [hsq']; ring

lemma calHCPCircDotH_eq_periodicF {L s h : ℝ} (hL : 0 < L) :
    calHCPCircDotH L (L * s) h = -(3 * rho0 / (4 * L ^ 7)) * periodicF s h (delta L) := by
  rw [calHCPCircDotH_def, sqrt_scaling hL.le, periodicF_def, periodicA_def, periodicB_def,
    periodicC_def, rho1Model_def, delta_def]
  by_cases hs0 : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) = 0
  · simp [hs0]; field_simp [hL.ne']; ring
  · field_simp [hL.ne', hs0]; ring

lemma calHCPCircDotGamma_eq {L s h : ℝ} (hL : 0 < L) :
    calHCPCircDotGamma L (L * s) h =
      -(3 * rho0 / (4 * L ^ 7)) * L * (delta L / 12) *
        (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.sin h +
          U2_20 * (1 - 2 * s) * (3 + 2 * s) * Real.sin (2 * h)) := by
  rw [calHCPCircDotGamma_def, sqrt_scaling hL.le, rho1Model_def, delta_def]
  field_simp [hL.ne']; ring

private lemma radicand_bounds_ext {s : ℝ} (hs : s ∈ Set.Icc (-0.01 : ℝ) 0.495) :
    0.0298 ≤ (1 - 2 * s) * (3 + 2 * s) ∧
      0.17 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ∧
      Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) < 2 := by
  have h1 : (0.01 : ℝ) ≤ 1 - 2 * s := by linarith [hs.2]
  have h2 : (2.98 : ℝ) ≤ 3 + 2 * s := by linarith [hs.1]
  have hrad : (0.0298 : ℝ) ≤ (1 - 2 * s) * (3 + 2 * s) := by nlinarith
  have hup : (1 - 2 * s) * (3 + 2 * s) < 4 := by nlinarith [hs.1, hs.2]
  exact ⟨hrad, Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

private lemma radicand_bounds_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49) :
    0.06 ≤ (1 - 2 * s) * (3 + 2 * s) ∧
      0.24 < Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ∧
      Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ Real.sqrt 3 := by
  have hrad : (0.06 : ℝ) ≤ (1 - 2 * s) * (3 + 2 * s) := by nlinarith [hs.1, hs.2]
  have h3 : (1 - 2 * s) * (3 + 2 * s) ≤ 3 := by nlinarith [hs.1, hs.2]
  exact ⟨hrad, Real.lt_sqrt_of_sq_lt (by norm_num at *; linarith), Real.sqrt_le_sqrt h3⟩

private lemma periodicB_abs_le_ext {s d : ℝ} (hs : s ∈ Set.Icc (-0.01 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) : |periodicB s d| ≤ 0.52 := by
  have ⟨_, hsq, _⟩ := radicand_bounds_ext hs
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hpoly : |1 - 4 * s - 4 * s ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  rw [periodicB_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
    abs_of_nonneg hd.1, abs_of_pos U2_10_pos, abs_of_pos (by linarith : 0 < Real.sqrt _)]
  rw [div_le_iff₀ (by linarith)]
  rw [U2_10_def] at *
  have hnum : (2 / 3 : ℝ) * d * 0.547442 * |1 - 4 * s - 4 * s ^ 2| ≤
      (2 / 3 : ℝ) * 0.12 * 0.55 * 2 := by
    refine mul_le_mul (by nlinarith [hd.1]) hpoly (abs_nonneg _) (by positivity)
  nlinarith [hnum]

private lemma periodicC_abs_lt {s d : ℝ} (hs : s ∈ Set.Icc (-0.01 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    5 * |periodicC s d| < (1 + 2 * s) * 0.03 ∧ |periodicC s d| < 0.01 := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have h12 : 0 < 1 + 2 * s := by linarith [hs.1]
  have h12_le : 1 + 2 * s ≤ 2 := by linarith [hs.2]
  rw [periodicC_def, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
    abs_of_nonneg hd.1, abs_of_pos U2_20_pos, abs_of_pos h12, U2_20_def]
  constructor
  · nlinarith [hd.1]
  · nlinarith [hd.1]

private lemma periodicF_bounds_ext {s h d : ℝ} (hs : s ∈ Set.Icc (-0.01 : ℝ) 0.495)
    (hd : d ∈ Set.Icc 0 deltaMax) : 0.4 ≤ periodicF s h d ∧ periodicF s h d ≤ 2.7 := by
  have hB := periodicB_abs_le_ext hs hd
  have ⟨_, hC⟩ := periodicC_abs_lt hs hd
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hA_ge : 0.98 ≤ periodicA s d := by
    rw [periodicA_def, U2_00_def]; nlinarith [hs.1, hd.1]
  have hA_le : periodicA s d ≤ 2.1 := by
    rw [periodicA_def, U2_00_def]; nlinarith [hs.1, hs.2, hd.1]
  have hBc : |periodicB s d * Real.cos h| ≤ 0.52 := by
    rw [abs_mul]
    exact (mul_le_mul hB (Real.abs_cos_le_one h) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hCc : |periodicC s d * Real.cos (2 * h)| ≤ 0.01 := by
    rw [abs_mul]
    exact (mul_le_mul hC.le (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  obtain ⟨hBl, hBu⟩ := abs_le.mp hBc
  obtain ⟨hCl, hCu⟩ := abs_le.mp hCc
  rw [periodicF_def]; constructor <;> linarith

/-- Section 5.1 Lemma (`\ref{lem:firstcondition_op}`) and uniform positivity of `periodicF`
on `\hat\Gamma \in [0, 0.49]`, `\delta \in [0, \delta_{\max}]`, and all `h : \mathbb{R}`. -/
theorem lem_firstcondition_op {s h d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 0.49)
    (hd : d ∈ Set.Icc 0 deltaMax) :
    5 / 4 * |periodicB s d| ≤ 1 / 2 ∧
      (1 : ℝ) ≤ periodicA s d ∧ (0 < d → (1 : ℝ) < periodicA s d) ∧
      5 * |periodicC s d| < periodicA s d ∧
      1 / 2 ≤ periodicF s h d ∧ periodicF s h d ≤ 2.7 ∧
      HasDerivAt (fun t ↦ hatHCPCirc t h d) (-12 * periodicF s h d) s ∧
      -12 * periodicF s h d < 0 := by
  have hs_ext : s ∈ Set.Icc (-0.01 : ℝ) 0.495 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ⟨_, hsq, _⟩ := radicand_bounds_Icc hs
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hpoly : |1 - 4 * s - 4 * s ^ 2| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  have hB54 : 5 / 4 * |periodicB s d| ≤ 1 / 2 := by
    rw [periodicB_def, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_nonneg hd.1, abs_of_pos U2_10_pos, abs_of_pos (by linarith : 0 < Real.sqrt _)]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith), U2_10_def]
    have hnum : (5 / 4 : ℝ) * ((2 / 3 : ℝ) * d * 0.547442 * |1 - 4 * s - 4 * s ^ 2|) ≤
        (5 / 4 : ℝ) * ((2 / 3 : ℝ) * 0.12 * 0.55 * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith [hd.1]) hpoly (abs_nonneg _)
        (by positivity)) (by norm_num)
    nlinarith [hnum]
  have hA1 : 1 ≤ periodicA s d := by rw [periodicA_def, U2_00_def]; nlinarith [hs.1, hd.1]
  have hA_gt : 0 < d → 1 < periodicA s d := fun hd0 ↦ by
    rw [periodicA_def, U2_00_def]; nlinarith [hs.1]
  have hC5 : 5 * |periodicC s d| < periodicA s d := by
    have hC := (periodicC_abs_lt hs_ext hd).1
    have hA_ge : 1 + 2 * s ≤ periodicA s d := by
      rw [periodicA_def, U2_00_def]; nlinarith [hs.1, hd.1]
    nlinarith [hs.1]
  have hF_ge : 1 / 2 ≤ periodicF s h d := by
    have hB_le : |periodicB s d| ≤ 0.4 := by linarith
    have hC_le : |periodicC s d| ≤ 0.01 := (periodicC_abs_lt hs_ext hd).2.le
    have hBc : |periodicB s d * Real.cos h| ≤ 0.4 := by
      rw [abs_mul]
      exact (mul_le_mul hB_le (Real.abs_cos_le_one h) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have hCc : |periodicC s d * Real.cos (2 * h)| ≤ 0.01 := by
      rw [abs_mul]
      exact (mul_le_mul hC_le (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    obtain ⟨hBl, _⟩ := abs_le.mp hBc
    obtain ⟨hCl, _⟩ := abs_le.mp hCc
    rw [periodicF_def]; linarith
  have hF_le := (periodicF_bounds_ext (h := h) hs_ext hd).2
  have hderiv := hasDerivAt_hatHCPCirc (s := s) (d := d) (h := h) (by linarith [hs.1])
    (by linarith [hs.2])
  exact ⟨hB54, hA1, hA_gt, hC5, hF_ge, hF_le, hderiv, by linarith⟩

/-! ### Section 2: Energy Range, Level Curves, and `thm:existence_periodic_orbits` -/

/-- Upper admissible energy threshold `\mathbf{E}_{\max}(L) = \mathcal{H}_{\CP}(0, 0, 0, 0)`. -/
noncomputable def EMax (L : ℝ) : ℝ := calHCP L 0 0 0 0

/-- Lower admissible energy threshold
`\mathbf{E}_{\min}(L) = \mathcal{H}_{\CP}(0, 0.49 L, 0, \pi)`. -/
noncomputable def EMin (L : ℝ) : ℝ := calHCP L 0 (0.49 * L) 0 Real.pi

/-- Dimensionless upper energy threshold `\widehat{\mathbf{E}}_{\max}(\delta)`. -/
noncomputable def hatEMax (d : ℝ) : ℝ := hatHCPCirc 0 0 d

/-- Dimensionless lower energy threshold `\widehat{\mathbf{E}}_{\min}(\delta)`. -/
noncomputable def hatEMin (d : ℝ) : ℝ := hatHCPCirc 0.49 Real.pi d

lemma EMax_def (L : ℝ) : EMax L = calHCP L 0 0 0 0 := rfl
lemma EMin_def (L : ℝ) : EMin L = calHCP L 0 (0.49 * L) 0 Real.pi := rfl
lemma hatEMax_def (d : ℝ) : hatEMax d = hatHCPCirc 0 0 d := rfl
lemma hatEMin_def (d : ℝ) : hatEMin d = hatHCPCirc 0.49 Real.pi d := rfl

lemma EMax_eq {L : ℝ} (hL : 0 < L) : EMax L = (rho0 / (16 * L ^ 6)) * hatEMax (delta L) := by
  have heq : EMax L = calHCP L 0 (L * 0) 0 0 := by rw [EMax_def, mul_zero]
  rw [heq, calHCPCirc_eq_hatHCPCirc hL, hatEMax_def]

lemma EMin_eq {L : ℝ} (hL : 0 < L) : EMin L = (rho0 / (16 * L ^ 6)) * hatEMin (delta L) := by
  rw [EMin_def, hatEMin_def, mul_comm (0.49 : ℝ) L, calHCPCirc_eq_hatHCPCirc hL]

lemma U2_10_div_gt_one : 1 < U2_10 / (U2_20 * Real.sqrt 3) := by
  have hsq3 : Real.sqrt 3 < 1.74 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [one_lt_div (mul_pos U2_20_pos (Real.sqrt_pos.mpr (by norm_num))), U2_10_def, U2_20_def]
  nlinarith

lemma hatEMin_lt_hatEMax {d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) : hatEMin d < hatEMax d := by
  have hd_lt : d < 0.12 := lt_of_le_of_lt hd.2 (deltaMax_bounds.2.trans (by norm_num))
  have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq49 : Real.sqrt ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49)) < 1 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmax : 0.6 < hatEMax d := by
    rw [hatEMax_def, hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_zero,
      show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero]
    have hsq0 : 0 ≤ Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) := Real.sqrt_nonneg _
    have hsq0' : Real.sqrt ((1 - 2 * (0 : ℝ)) * (3 + 2 * 0)) < 2 := by
      simpa using hsq3
    nlinarith [hd.1]
  have hmin : hatEMin d < -7 := by
    rw [hatEMin_def, hatHCPCirc_def, U2_00_def, U2_10_def, U2_20_def, Real.cos_pi,
      Real.cos_two_pi]
    have hsq49_nn := Real.sqrt_nonneg ((1 - 2 * (0.49 : ℝ)) * (3 + 2 * 0.49))
    nlinarith [hd.1]
  linarith

lemma EMin_lt_EMax {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) : EMin L < EMax L := by
  rw [EMin_eq hL.1, EMax_eq hL.1]
  have hr := rho0_pos
  have hl := hL.1
  exact mul_lt_mul_of_pos_left
    (hatEMin_lt_hatEMax ⟨delta_nonneg L, delta_le_deltaMax hL.1.le hL.2⟩) (by positivity)

lemma hatHCPCirc_zero_le {s h d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 0 ≤ d) :
    hatHCPCirc s 0 d ≤ hatHCPCirc s h d := by
  have h1c : 0 ≤ 1 - Real.cos h := sub_nonneg.mpr (Real.cos_le_one h)
  have h1pc : 0 ≤ 1 + Real.cos h := by linarith [Real.neg_one_le_cos h]
  have hsq : 0 ≤ Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := Real.sqrt_nonneg _
  have hrad : 0 ≤ (1 - 2 * s) * (3 + 2 * s) := mul_nonneg (by linarith [hs.2]) (by linarith [hs.1])
  have h2s : 0 ≤ 2 * s + 1 := by linarith [hs.1]
  have hcos2 : Real.cos (2 * h) = 2 * Real.cos h ^ 2 - 1 := Real.cos_two_mul h
  have hdiff : hatHCPCirc s h d - hatHCPCirc s 0 d =
      d * (1 - Real.cos h) *
        (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) +
          U2_20 * (1 - 2 * s) * (3 + 2 * s) * (1 + Real.cos h)) := by
    rw [hatHCPCirc_def, hatHCPCirc_def, Real.cos_zero, show (2 : ℝ) * 0 = 0 by ring, Real.cos_zero,
      hcos2]; ring
  have hge : 0 ≤ hatHCPCirc s h d - hatHCPCirc s 0 d := by
    rw [hdiff]
    have hU1 := U2_10_pos; have hU2 := U2_20_pos
    exact mul_nonneg (mul_nonneg hd h1c) (add_nonneg (mul_nonneg (by positivity) h2s)
      (mul_nonneg (by nlinarith) h1pc))
  linarith

lemma hatHCPCirc_le_pi {s h d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 0 ≤ d) :
    hatHCPCirc s h d ≤ hatHCPCirc s Real.pi d := by
  have h1c : 0 ≤ 1 - Real.cos h := sub_nonneg.mpr (Real.cos_le_one h)
  have h1mc : 1 - Real.cos h ≤ 2 := by linarith [Real.neg_one_le_cos h]
  have h1pc : 0 ≤ 1 + Real.cos h := by linarith [Real.neg_one_le_cos h]
  have hrad : 0 ≤ (1 - 2 * s) * (3 + 2 * s) := mul_nonneg (by linarith [hs.2]) (by linarith [hs.1])
  have hrad3 : (1 - 2 * s) * (3 + 2 * s) ≤ 3 := by nlinarith [hs.1, hs.2]
  have hsq_nn : 0 ≤ Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) := Real.sqrt_nonneg _
  have hsq_le : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hrad3
  have hsq_sq : Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ^ 2 = (1 - 2 * s) * (3 + 2 * s) :=
    Real.sq_sqrt hrad
  have hcos2 : Real.cos (2 * h) = 2 * Real.cos h ^ 2 - 1 := Real.cos_two_mul h
  have hdiff : hatHCPCirc s Real.pi d - hatHCPCirc s h d =
      d * (1 + Real.cos h) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) *
        (2 * U2_10 * (2 * s + 1) -
          U2_20 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (1 - Real.cos h)) := by
    rw [hatHCPCirc_def, hatHCPCirc_def, Real.cos_pi, Real.cos_two_pi, hcos2]
    have hlin : d * (1 + Real.cos h) * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) *
        (2 * U2_10 * (2 * s + 1) -
          U2_20 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (1 - Real.cos h)) =
        2 * d * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * (1 + Real.cos h) -
          d * U2_20 * (Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ^ 2) * (1 + Real.cos h) *
            (1 - Real.cos h) := by ring
    rw [hlin, hsq_sq]; ring
  have hcmp : U2_20 * Real.sqrt 3 < U2_10 := by
    have := U2_10_div_gt_one
    rwa [one_lt_div (mul_pos U2_20_pos (Real.sqrt_pos.mpr (by norm_num)))] at this
  have hpos : 0 ≤ 2 * U2_10 * (2 * s + 1) -
      U2_20 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (1 - Real.cos h) := by
    have hU1 := U2_10_pos; have hU2 := U2_20_pos
    have h2s : 1 ≤ 2 * s + 1 := by linarith [hs.1]
    have ht1 : U2_20 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) ≤ U2_20 * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_left hsq_le hU2.le
    have ht2 : U2_20 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (1 - Real.cos h) ≤
        2 * (U2_20 * Real.sqrt 3) :=
      (mul_le_mul ht1 h1mc h1c (mul_nonneg hU2.le (Real.sqrt_nonneg _))).trans (by linarith)
    nlinarith
  have hge : 0 ≤ hatHCPCirc s Real.pi d - hatHCPCirc s h d := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hd h1pc) hsq_nn) hpos
  linarith

private lemma hatHCPCirc_strictAntiOn {h d : ℝ} (hd : d ∈ Set.Icc 0 deltaMax) :
    StrictAntiOn (fun s ↦ hatHCPCirc s h d) (Set.Icc (-0.01 : ℝ) 0.495) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun s ↦ -12 * periodicF s h d)
    (convex_Icc (-0.01 : ℝ) 0.495)
    (fun s hs ↦ ((hasDerivAt_hatHCPCirc (d := d) (h := h) (by linarith [hs.1])
      (by linarith [hs.2])).continuousAt).continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hasDerivAt_hatHCPCirc (d := d) (h := h) (by linarith [hs.1])
        (by linarith [hs.2])).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Set.Icc (-0.01 : ℝ) 0.495 := ⟨hs.1.le, hs.2.le⟩
      have hF := (periodicF_bounds_ext (s := s) (h := h) hs_mem hd).1
      linarith)

/-- Dimensionless level-curve graph `\widetilde{\Gamma}(h)` solving `hatHCPCirc s h d = Ehat`. -/
noncomputable def hatGammaLevel (d Ehat h : ℝ) : ℝ :=
  Classical.epsilon fun s : ℝ ↦ s ∈ Set.Icc (-0.01 : ℝ) 0.495 ∧ hatHCPCirc s h d = Ehat

/-- Dimensional level-curve graph `\Gamma(h)` solving `calHCP L 0 \Gamma 0 h = E`. -/
noncomputable def gammaLevel (L E h : ℝ) : ℝ :=
  L * hatGammaLevel (delta L) ((16 * L ^ 6 / rho0) * E) h

lemma hatGammaLevel_def (d Ehat h : ℝ) :
    hatGammaLevel d Ehat h =
      Classical.epsilon fun s : ℝ ↦ s ∈ Set.Icc (-0.01 : ℝ) 0.495 ∧ hatHCPCirc s h d = Ehat :=
  rfl

lemma gammaLevel_def (L E h : ℝ) :
    gammaLevel L E h = L * hatGammaLevel (delta L) ((16 * L ^ 6 / rho0) * E) h := rfl

lemma hatGammaLevel_spec {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (h : ℝ) :
    hatGammaLevel d Ehat h ∈ Set.Icc (0 : ℝ) 0.49 ∧
      hatHCPCirc (hatGammaLevel d Ehat h) h d = Ehat := by
  have hlo : hatHCPCirc 0.49 h d ≤ Ehat :=
    (hatHCPCirc_le_pi (s := 0.49) ⟨by norm_num, by norm_num⟩ hd.1).trans
      (by simpa only [hatEMin_def] using hE.1)
  have hhi : Ehat ≤ hatHCPCirc 0 h d :=
    (by simpa only [hatEMax_def] using hE.2 : Ehat ≤ hatHCPCirc 0 0 d).trans
      (hatHCPCirc_zero_le (s := 0) ⟨by norm_num, by norm_num⟩ hd.1)
  have hcont : ContinuousOn (fun s : ℝ ↦ hatHCPCirc s h d) (Set.Icc 0 0.49) := fun s hs ↦
    ((hasDerivAt_hatHCPCirc (d := d) (h := h) (by linarith [hs.1])
      (by linarith [hs.2])).continuousAt).continuousWithinAt
  obtain ⟨s0, hs0, hs0_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 0.49) hcont ⟨hlo, hhi⟩
  have hex : ∃ s : ℝ, s ∈ Set.Icc (-0.01 : ℝ) 0.495 ∧ hatHCPCirc s h d = Ehat :=
    ⟨s0, ⟨by linarith [hs0.1], by linarith [hs0.2]⟩, hs0_eq⟩
  have hspec := Classical.epsilon_spec hex
  change hatGammaLevel d Ehat h ∈ Set.Icc (-0.01 : ℝ) 0.495 ∧
    hatHCPCirc (hatGammaLevel d Ehat h) h d = Ehat at hspec
  have heq : hatGammaLevel d Ehat h = s0 :=
    (hatHCPCirc_strictAntiOn (h := h) hd).injOn hspec.1
      ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ (hspec.2.trans hs0_eq.symm)
  exact ⟨heq ▸ hs0, hspec.2⟩

lemma hatGammaLevel_unique {d Ehat h s : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d))
    (hs : s ∈ Set.Icc (-0.01 : ℝ) 0.495) (hval : hatHCPCirc s h d = Ehat) :
    s = hatGammaLevel d Ehat h := by
  have hg := hatGammaLevel_spec hd hE h
  exact (hatHCPCirc_strictAntiOn (h := h) hd).injOn hs
    ⟨by linarith [hg.1.1], by linarith [hg.1.2]⟩ (hval.trans hg.2.symm)

lemma hatGammaLevel_periodic {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Function.Periodic (hatGammaLevel d Ehat) (2 * Real.pi) := fun h ↦ by
  have hg := hatGammaLevel_spec hd hE h
  have hper : hatHCPCirc (hatGammaLevel d Ehat h) (h + 2 * Real.pi) d = Ehat := by
    rw [hatHCPCirc_def, Real.cos_add_two_pi,
      show 2 * (h + 2 * Real.pi) = 2 * h + 2 * (2 * Real.pi) by ring,
      show Real.cos (2 * h + 2 * (2 * Real.pi)) = Real.cos (2 * h) by
        simpa using Real.cos_add_int_mul_two_pi (2 * h) 2]
    exact hg.2
  exact (hatGammaLevel_unique hd hE ⟨by linarith [hg.1.1], by linarith [hg.1.2]⟩ hper).symm

private lemma hatE_mem_Icc_aux {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    (16 * L ^ 6 / rho0) * E ∈ Set.Icc (hatEMin (delta L)) (hatEMax (delta L)) := by
  have hr := rho0_pos
  have hl := hL.1
  have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hE.1 hk
  have hhi := mul_le_mul_of_nonneg_left hE.2 hk
  rw [EMin_eq hL.1] at hlo
  rw [EMax_eq hL.1] at hhi
  have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
      hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
  have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
      hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
  exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩

lemma gammaLevel_spec {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (h : ℝ) :
    gammaLevel L E h ∈ Set.Icc (0 : ℝ) (0.49 * L) ∧
      calHCP L 0 (gammaLevel L E h) 0 h = E := by
  have hd := delta_pos_and_le_deltaMax hL
  have hEhat := hatE_mem_Icc_aux hL hE
  obtain ⟨hmem, heq⟩ := hatGammaLevel_spec ⟨hd.1.le, hd.2⟩ hEhat h
  rw [gammaLevel_def]
  refine ⟨⟨mul_nonneg hL.1.le hmem.1, by nlinarith [hmem.2, hL.1]⟩, ?_⟩
  rw [calHCPCirc_eq_hatHCPCirc hL.1, heq]
  field_simp [rho0_pos.ne', hL.1.ne']

lemma gammaLevel_periodic {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    Function.Periodic (gammaLevel L E) (2 * Real.pi) := fun h ↦ by
  have hd := delta_pos_and_le_deltaMax hL
  have hEhat := hatE_mem_Icc_aux hL hE
  rw [gammaLevel_def, gammaLevel_def, hatGammaLevel_periodic ⟨hd.1.le, hd.2⟩ hEhat h]

private lemma hatHCPCirc_contDiffOn (d : ℝ) :
    ContDiffOn ℝ ω (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d)
      (Set.univ ×ˢ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2)) := fun p hp ↦ by
  have hrad : 0 < (1 - 2 * p.2) * (3 + 2 * p.2) := mul_pos (by linarith [hp.2.2])
    (by linarith [hp.2.1])
  have hsq : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.sqrt ((1 - 2 * q.2) * (3 + 2 * q.2))) p :=
    ContDiffAt.sqrt
      (by fun_prop : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ (1 - 2 * q.2) * (3 + 2 * q.2)) p) hrad.ne'
  have hc1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.cos q.1) p := by fun_prop
  have hc2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ Real.cos (2 * q.1)) p := by fun_prop
  have ha : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      (1 - 12 * q.2 - 12 * q.2 ^ 2) * (1 + d * U2_00 / 2)) p := by fun_prop
  have hl : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ 2 * q.2 + 1) p := by fun_prop
  have hb1 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      2 * U2_10 * Real.sqrt ((1 - 2 * q.2) * (3 + 2 * q.2)) * (2 * q.2 + 1) * Real.cos q.1) p :=
    ContDiffAt.mul (ContDiffAt.mul (ContDiffAt.mul (contDiff_const.contDiffAt) hsq) hl) hc1
  have hb20 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      (U2_20 / 2) * (1 - 2 * q.2) * (3 + 2 * q.2)) p := by fun_prop
  have hb2 : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦
      (U2_20 / 2) * (1 - 2 * q.2) * (3 + 2 * q.2) * Real.cos (2 * q.1)) p :=
    ContDiffAt.mul hb20 hc2
  have hfull : ContDiffAt ℝ ω (fun q : ℝ × ℝ ↦ hatHCPCirc q.2 q.1 d) p := by
    have heq : (fun q : ℝ × ℝ ↦ hatHCPCirc q.2 q.1 d) = fun q : ℝ × ℝ ↦
        (1 - 12 * q.2 - 12 * q.2 ^ 2) * (1 + d * U2_00 / 2) -
          d * (2 * U2_10 * Real.sqrt ((1 - 2 * q.2) * (3 + 2 * q.2)) * (2 * q.2 + 1) *
              Real.cos q.1 +
            (U2_20 / 2) * (1 - 2 * q.2) * (3 + 2 * q.2) * Real.cos (2 * q.1)) :=
      funext fun q ↦ hatHCPCirc_def q.2 q.1 d
    rw [heq]
    exact ContDiffAt.sub ha (ContDiffAt.mul (contDiff_const.contDiffAt) (ContDiffAt.add hb1 hb2))
  exact hfull.contDiffWithinAt

/-- Real-analyticity (`ContDiff ℝ \omega`) of `hatGammaLevel d Ehat`. -/
theorem contDiff_hatGammaLevel {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    ContDiff ℝ ω (hatGammaLevel d Ehat) := by
  rw [contDiff_iff_contDiffAt]; intro h₀
  let F : ℝ × ℝ → ℝ := fun p ↦ hatHCPCirc p.2 p.1 d
  have hspec := hatGammaLevel_spec hd hE h₀
  let s₀ : ℝ := hatGammaLevel d Ehat h₀
  have hF_at : ContDiffAt ℝ ω F (h₀, s₀) := (hatHCPCirc_contDiffOn d).contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by linarith [hspec.1.1],
      by linarith [hspec.1.2]⟩)
  have hderiv := hasDerivAt_hatHCPCirc (d := d) (h := h₀) (s := s₀)
    (by linarith [hspec.1.1]) (by linarith [hspec.1.2])
  let D : ℝ := -12 * periodicF s₀ h₀ d
  have hD_ne : D ≠ 0 := by
    have hF := (periodicF_bounds_ext (s := s₀) (h := h₀)
      ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩ hd).1
    dsimp [D]; linarith
  have hcomp : HasFDerivAt (fun s : ℝ ↦ F (h₀, s))
      (fderiv ℝ F (h₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) s₀ :=
    ((hF_at.differentiableAt (by simp)).hasFDerivAt).comp s₀
      ((hasFDerivAt_const h₀ s₀).prodMk (hasFDerivAt_id s₀))
  have hslice : fderiv ℝ F (h₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ =
      D • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun t ↦ by
    have ht := DFunLike.congr_fun (hcomp.unique hderiv.hasFDerivAt) t
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at ht ⊢
    exact ht.trans (mul_comm _ _)
  have hi : (fderiv ℝ F (h₀, s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [hslice]
    refine ⟨ContinuousLinearEquiv.equivOfInverse (D • ContinuousLinearMap.id ℝ ℝ)
      (D⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hD_ne, one_mul])
      (fun x ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hD_ne, one_mul]), rfl⟩
  let ψ : ℝ → ℝ := hF_at.implicitFunction (by simp) hi
  have hψ_cd : ContDiffAt ℝ ω ψ h₀ := by
    simpa only using hF_at.contDiffAt_implicitFunction (by simp) hi
  have hψ_eq0 : ψ h₀ = s₀ := by
    simpa only using hF_at.implicitFunction_apply_self (by simp) hi
  have hψ_mem : ∀ᶠ h in 𝓝 h₀, ψ h ∈ Set.Ioo (-0.01 : ℝ) 0.495 :=
    hψ_cd.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (by rw [hψ_eq0]; exact ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩))
  have hev : ψ =ᶠ[𝓝 h₀] hatGammaLevel d Ehat := by
    filter_upwards [hF_at.eventually_apply_implicitFunction (by simp) hi, hψ_mem] with h hr hm
    dsimp [F] at hr; rw [hspec.2] at hr
    exact hatGammaLevel_unique hd hE ⟨hm.1.le, hm.2.le⟩ hr
  exact hψ_cd.congr_of_eventuallyEq hev.symm

lemma contDiff_gammaLevel {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : ContDiff ℝ ω (gammaLevel L E) := by
  have hd := delta_pos_and_le_deltaMax hL
  have hEhat := hatE_mem_Icc_aux hL hE
  have hcd := contDiff_hatGammaLevel ⟨hd.1.le, hd.2⟩ hEhat
  rw [show gammaLevel L E = fun h ↦ L * hatGammaLevel (delta L) ((16 * L ^ 6 / rho0) * E) h
    from funext (gammaLevel_def L E)]
  fun_prop

private lemma hasDerivAt_hatHCPCirc_h {s h d : ℝ} :
    HasDerivAt (fun t ↦ hatHCPCirc s t d)
      (d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.sin h +
        U2_20 * (1 - 2 * s) * (3 + 2 * s) * Real.sin (2 * h))) h := by
  have hc1 : HasDerivAt (fun t : ℝ ↦
      2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.cos t)
      (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * (-Real.sin h)) h :=
    (Real.hasDerivAt_cos h).const_mul _
  have hc2 : HasDerivAt (fun t : ℝ ↦
      (U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * Real.cos (2 * t))
      ((U2_20 / 2) * (1 - 2 * s) * (3 + 2 * s) * (-Real.sin (2 * h) * 2)) h := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 h := by
      simpa using (hasDerivAt_id' h).const_mul 2
    exact ((Real.hasDerivAt_cos (2 * h)).comp h h2).const_mul _
  simp_rw [hatHCPCirc_def]
  exact ((hasDerivAt_const h _).fun_sub ((hc1.fun_add hc2).const_mul d)).congr_deriv (by ring)

lemma hasDerivAt_hatGammaLevel {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (h : ℝ) :
    let s := hatGammaLevel d Ehat h
    HasDerivAt (hatGammaLevel d Ehat)
      (d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.sin h +
        U2_20 * (1 - 2 * s) * (3 + 2 * s) * Real.sin (2 * h)) /
        (12 * periodicF s h d)) h := by
  intro s
  have hspec := hatGammaLevel_spec hd hE h
  have hcd := (contDiff_hatGammaLevel hd hE).contDiffAt (x := h)
  have hda : HasDerivAt (hatGammaLevel d Ehat) (deriv (hatGammaLevel d Ehat) h) h :=
    (hcd.differentiableAt (by simp)).hasDerivAt
  have hF_at : ContDiffAt ℝ ω (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s) :=
    (hatHCPCirc_contDiffOn d).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by linarith [hspec.1.1], by linarith [hspec.1.2]⟩)
  have hF_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s)) (h, s) :=
    (hF_at.differentiableAt (by simp)).hasFDerivAt
  have hcomp := hF_fd.comp h ((hasFDerivAt_id h).prodMk hda.hasFDerivAt)
  have hconst : HasDerivAt (fun t ↦ hatHCPCirc (hatGammaLevel d Ehat t) t d) 0 h := by
    have heq : (fun t ↦ hatHCPCirc (hatGammaLevel d Ehat t) t d) = fun _ ↦ Ehat :=
      funext fun t ↦ (hatGammaLevel_spec hd hE t).2
    rw [heq]; exact hasDerivAt_const h Ehat
  have hdx := hF_fd.comp h ((hasFDerivAt_id (𝕜 := ℝ) h).prodMk (hasFDerivAt_const s h))
  have hdy := hF_fd.comp s ((hasFDerivAt_const h s).prodMk (hasFDerivAt_id s))
  have hx_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s) (1, 0) =
      d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.sin h +
        U2_20 * (1 - 2 * s) * (3 + 2 * s) * Real.sin (2 * h)) := by
    have ht := DFunLike.congr_fun (hdx.unique (hasDerivAt_hatHCPCirc_h (s := s) (h := h) (d := d)
      ).hasFDerivAt) 1
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ht
  have hy_eq : fderiv ℝ (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s) (0, 1) =
      -12 * periodicF s h d := by
    have ht := DFunLike.congr_fun (hdy.unique (hasDerivAt_hatHCPCirc (s := s) (h := h) (d := d)
      (by linarith [hspec.1.1]) (by linarith [hspec.1.2])).hasFDerivAt) 1
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ht
  have hzero : fderiv ℝ (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s) (1, 0) +
      deriv (hatGammaLevel d Ehat) h *
        fderiv ℝ (fun p : ℝ × ℝ ↦ hatHCPCirc p.2 p.1 d) (h, s) (0, 1) = 0 := by
    have h0 := DFunLike.congr_fun (hcomp.unique hconst.hasFDerivAt) 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      one_mul] at h0
    have hsplit : (1, deriv (hatGammaLevel d Ehat) h) =
        (1, 0) + deriv (hatGammaLevel d Ehat) h • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at h0
    exact h0
  rw [hx_eq, hy_eq] at hzero
  have hF_pos : 0 < 12 * periodicF s h d := by
    have hF := (periodicF_bounds_ext (s := s) (h := h)
      ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩ hd).1
    linarith
  have hderiv_eq : deriv (hatGammaLevel d Ehat) h =
      d * (2 * U2_10 * Real.sqrt ((1 - 2 * s) * (3 + 2 * s)) * (2 * s + 1) * Real.sin h +
        U2_20 * (1 - 2 * s) * (3 + 2 * s) * Real.sin (2 * h)) / (12 * periodicF s h d) := by
    rw [eq_div_iff hF_pos.ne']; linarith
  exact hderiv_eq ▸ hda

/-- Dimensionless time-as-function-of-angle map `S(h)` along energy level `Ehat`. -/
noncomputable def hatTimeOfH (d Ehat h : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..h, (-periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹

/-- Dimensionless angle `\hat{h}(s)` along the periodic orbit of dimensionless energy `Ehat`. -/
noncomputable def hatHOfEnergy (d Ehat s : ℝ) : ℝ :=
  Classical.epsilon fun h : ℝ ↦ hatTimeOfH d Ehat h = s

/-- Dimensionless action `\hat\Gamma(s)` along the periodic orbit of dimensionless energy `Ehat`. -/
noncomputable def hatGammaOfEnergy (d Ehat s : ℝ) : ℝ :=
  hatGammaLevel d Ehat (hatHOfEnergy d Ehat s)

/-- Dimensionless period `\widehat{\mathcal{T}}(Ehat, d) = -S(2\pi)`. -/
noncomputable def hatPeriodOfEnergy (d Ehat : ℝ) : ℝ :=
  -hatTimeOfH d Ehat (2 * Real.pi)

lemma hatTimeOfH_def (d Ehat h : ℝ) :
    hatTimeOfH d Ehat h = ∫ θ in (0 : ℝ)..h, (-periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹ := rfl

lemma hatHOfEnergy_def (d Ehat s : ℝ) :
    hatHOfEnergy d Ehat s = Classical.epsilon fun h : ℝ ↦ hatTimeOfH d Ehat h = s := rfl

lemma hatGammaOfEnergy_def (d Ehat s : ℝ) :
    hatGammaOfEnergy d Ehat s = hatGammaLevel d Ehat (hatHOfEnergy d Ehat s) := rfl

lemma hatPeriodOfEnergy_def (d Ehat : ℝ) :
    hatPeriodOfEnergy d Ehat = -hatTimeOfH d Ehat (2 * Real.pi) := rfl

private lemma periodicF_level_bounds {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (θ : ℝ) :
    1 / 2 ≤ periodicF (hatGammaLevel d Ehat θ) θ d ∧
      periodicF (hatGammaLevel d Ehat θ) θ d ≤ 2.7 := by
  have hs := (hatGammaLevel_spec hd hE θ).1
  have hL := lem_firstcondition_op (h := θ) hs hd
  exact ⟨hL.2.2.2.2.1, hL.2.2.2.2.2.1⟩

private lemma continuous_inv_periodicF {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Continuous fun θ ↦ (-periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹ := by
  have hg_cont : Continuous (hatGammaLevel d Ehat) := (contDiff_hatGammaLevel hd hE).continuous
  have hsq : Continuous fun θ ↦ Real.sqrt ((1 - 2 * hatGammaLevel d Ehat θ) *
      (3 + 2 * hatGammaLevel d Ehat θ)) := by fun_prop
  have hsq_ne : ∀ θ, Real.sqrt ((1 - 2 * hatGammaLevel d Ehat θ) *
      (3 + 2 * hatGammaLevel d Ehat θ)) ≠ 0 := fun θ ↦ by
    have hs := (hatGammaLevel_spec hd hE θ).1
    exact ((radicand_bounds_Icc hs).2.1.trans' (by norm_num)).ne'
  have hB_cont : Continuous fun θ ↦ (2 / 3 : ℝ) * d * U2_10 *
      (1 - 4 * hatGammaLevel d Ehat θ - 4 * (hatGammaLevel d Ehat θ) ^ 2) /
      Real.sqrt ((1 - 2 * hatGammaLevel d Ehat θ) * (3 + 2 * hatGammaLevel d Ehat θ)) :=
    Continuous.div (by fun_prop) hsq hsq_ne
  have hA_cont : Continuous fun θ ↦
      (1 + 2 * hatGammaLevel d Ehat θ) * (1 + d * U2_00 / 2) := by fun_prop
  have hC_cont : Continuous fun θ ↦
      -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * hatGammaLevel d Ehat θ) * Real.cos (2 * θ) := by
    fun_prop
  have hF_cont : Continuous fun θ ↦ periodicF (hatGammaLevel d Ehat θ) θ d := by
    simp_rw [periodicF_def, periodicA_def, periodicB_def, periodicC_def]
    exact (hA_cont.fun_add (hB_cont.fun_mul Real.continuous_cos)).fun_add hC_cont
  refine hF_cont.fun_neg.inv₀ fun θ ↦ ?_
  have hF := (periodicF_level_bounds hd hE θ).1
  linarith

private lemma hasDerivAt_hatTimeOfH {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (h : ℝ) :
    HasDerivAt (hatTimeOfH d Ehat) (-periodicF (hatGammaLevel d Ehat h) h d)⁻¹ h :=
  ((continuous_inv_periodicF hd hE).integral_hasStrictDerivAt 0 h).hasDerivAt

private lemma hatTimeOfH_strictAnti {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    StrictAnti (hatTimeOfH d Ehat) :=
  strictAnti_of_hasDerivAt_neg (fun h ↦ hasDerivAt_hatTimeOfH hd hE h) fun h ↦ by
    have hF := (periodicF_level_bounds hd hE h).1
    exact inv_neg''.mpr (by linarith)

private lemma hatTimeOfH_bijective {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Function.Bijective (hatTimeOfH d Ehat) := by
  have hanti := hatTimeOfH_strictAnti hd hE
  refine ⟨hanti.injective, fun s ↦ ?_⟩
  let R : ℝ := 3 * |s| + 1
  have hR_pos : 0 < R := by positivity
  have hint : Continuous (hatTimeOfH d Ehat) :=
    continuous_iff_continuousAt.mpr fun h ↦ (hasDerivAt_hatTimeOfH hd hE h).continuousAt
  have hderiv_lt : ∀ h : ℝ, (-periodicF (hatGammaLevel d Ehat h) h d)⁻¹ + (1 / 3 : ℝ) < 0 :=
    fun h ↦ by
      have hF := (periodicF_level_bounds hd hE h).2
      have hpos : 0 < periodicF (hatGammaLevel d Ehat h) h d := by
        linarith [(periodicF_level_bounds hd hE h).1]
      have h27 : (2.7 : ℝ)⁻¹ ≤ (periodicF (hatGammaLevel d Ehat h) h d)⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le hpos hF
      rw [inv_neg]
      linarith
  let g : ℝ → ℝ := fun h ↦ hatTimeOfH d Ehat h + (1 / 3 : ℝ) * h
  have hg_anti : StrictAnti g :=
    strictAnti_of_hasDerivAt_neg (fun h ↦
      ((hasDerivAt_hatTimeOfH hd hE h).fun_add
        ((hasDerivAt_id' h).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)) hderiv_lt
  have hS0 : hatTimeOfH d Ehat 0 = 0 := by rw [hatTimeOfH_def, intervalIntegral.integral_same]
  have hg0 : g 0 = 0 := by dsimp [g]; rw [hS0, mul_zero, add_zero]
  have hupper : hatTimeOfH d Ehat R ≤ s := by
    have hlt := (hg_anti hR_pos).le
    dsimp [g] at hlt
    linarith [neg_abs_le s]
  have hlower : s ≤ hatTimeOfH d Ehat (-R) := by
    have hlt := (hg_anti (by linarith : -R < 0)).le
    dsimp [g] at hlt
    linarith [le_abs_self s]
  obtain ⟨h, _, hh⟩ :=
    intermediate_value_Icc' (by linarith : -R ≤ R) hint.continuousOn ⟨hupper, hlower⟩
  exact ⟨h, hh⟩

lemma hatTimeOfH_hatHOfEnergy {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (s : ℝ) :
    hatTimeOfH d Ehat (hatHOfEnergy d Ehat s) = s :=
  Classical.epsilon_spec ((hatTimeOfH_bijective hd hE).surjective s)

lemma hatHOfEnergy_hatTimeOfH {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (h : ℝ) :
    hatHOfEnergy d Ehat (hatTimeOfH d Ehat h) = h :=
  (hatTimeOfH_bijective hd hE).injective
    (hatTimeOfH_hatHOfEnergy hd hE (hatTimeOfH d Ehat h))

lemma hatHOfEnergy_zero {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    hatHOfEnergy d Ehat 0 = 0 := by
  have hS0 : hatTimeOfH d Ehat 0 = 0 := by rw [hatTimeOfH_def, intervalIntegral.integral_same]
  exact (hatTimeOfH_bijective hd hE).injective
    ((hatTimeOfH_hatHOfEnergy hd hE 0).trans hS0.symm)

lemma hatGammaOfEnergy_zero {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    hatGammaOfEnergy d Ehat 0 = hatGammaLevel d Ehat 0 := by
  rw [hatGammaOfEnergy_def, hatHOfEnergy_zero hd hE]

private lemma inv_periodicF_periodic {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Function.Periodic (fun θ ↦ (-periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹) (2 * Real.pi) :=
  fun θ ↦ by
    have hper := hatGammaLevel_periodic hd hE θ
    have hc2 : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
      rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * (2 * Real.pi) by ring]
      simpa using Real.cos_add_int_mul_two_pi (2 * θ) 2
    dsimp only
    rw [periodicF_def, periodicF_def, hper, Real.cos_add_two_pi, hc2]

lemma hatTimeOfH_add_two_pi {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (h : ℝ) :
    hatTimeOfH d Ehat (h + 2 * Real.pi) =
      hatTimeOfH d Ehat h - hatPeriodOfEnergy d Ehat := by
  let g : ℝ → ℝ := fun θ ↦ (-periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹
  have hg_cont : Continuous g := continuous_inv_periodicF hd hE
  have hg_per : Function.Periodic g (2 * Real.pi) := inv_periodicF_periodic hd hE
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (2 * Real.pi) (h + 2 * Real.pi))
  have hshift : (∫ θ in (2 * Real.pi)..(h + 2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..h, g θ := by
    have hcomp := intervalIntegral.integral_comp_add_right g (2 * Real.pi) (a := (0 : ℝ)) (b := h)
    rw [zero_add] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ ↦ hg_per θ
  rw [hatTimeOfH_def, hatPeriodOfEnergy_def, hatTimeOfH_def, hatTimeOfH_def]
  change (∫ θ in (0 : ℝ)..(h + 2 * Real.pi), g θ) =
    (∫ θ in (0 : ℝ)..h, g θ) - -(∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)
  rw [← hsplit, hshift]
  ring

lemma hatPeriodOfEnergy_bounds {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    2 * Real.pi / 2.7 ≤ hatPeriodOfEnergy d Ehat ∧ hatPeriodOfEnergy d Ehat ≤ 4 * Real.pi := by
  have hg_cont : Continuous fun θ ↦ (periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹ := by
    simpa only [inv_neg, neg_neg] using (continuous_inv_periodicF hd hE).fun_neg
  have hper_eq : hatPeriodOfEnergy d Ehat =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (periodicF (hatGammaLevel d Ehat θ) θ d)⁻¹ := by
    rw [hatPeriodOfEnergy_def, hatTimeOfH_def, ← intervalIntegral.integral_neg]
    simp_rw [inv_neg, neg_neg]
  rw [hper_eq]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hlo : (2 * Real.pi / 2.7 : ℝ) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (2.7 : ℝ)⁻¹ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hhi : (4 * Real.pi : ℝ) = ∫ _ in (0 : ℝ)..(2 * Real.pi), (2 : ℝ) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  constructor
  · rw [hlo]
    refine intervalIntegral.integral_mono_on h2pi intervalIntegrable_const
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) fun θ _ ↦ ?_
    have hF := periodicF_level_bounds hd hE θ
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) hF.2
  · rw [hhi]
    refine intervalIntegral.integral_mono_on h2pi
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      intervalIntegrable_const fun θ _ ↦ ?_
    have hF := periodicF_level_bounds hd hE θ
    rw [← one_div, show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) hF.1

lemma hatPeriodOfEnergy_pos {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    0 < hatPeriodOfEnergy d Ehat :=
  lt_of_lt_of_le (by positivity) (hatPeriodOfEnergy_bounds hd hE).1

lemma hatHOfEnergy_add_period {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (s : ℝ) :
    hatHOfEnergy d Ehat (s + hatPeriodOfEnergy d Ehat) =
      hatHOfEnergy d Ehat s - 2 * Real.pi := by
  refine (hatTimeOfH_bijective hd hE).injective ?_
  rw [hatTimeOfH_hatHOfEnergy hd hE]
  have h1 := hatTimeOfH_add_two_pi hd hE (hatHOfEnergy d Ehat s - 2 * Real.pi)
  have h2 := hatTimeOfH_hatHOfEnergy hd hE s
  rw [sub_add_cancel] at h1
  linarith [h1, h2]

lemma hatGammaOfEnergy_periodic {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Function.Periodic (hatGammaOfEnergy d Ehat) (hatPeriodOfEnergy d Ehat) := fun s ↦ by
  rw [hatGammaOfEnergy_def, hatGammaOfEnergy_def, hatHOfEnergy_add_period hd hE s,
    ← hatGammaLevel_periodic hd hE (hatHOfEnergy d Ehat s - 2 * Real.pi),
    sub_add_cancel]

private lemma hatHOfEnergy_strictAnti {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    StrictAnti (hatHOfEnergy d Ehat) := by
  intro s₁ s₂ hlt
  by_contra hle
  push Not at hle
  have := (hatTimeOfH_strictAnti hd hE).antitone hle
  rw [hatTimeOfH_hatHOfEnergy hd hE, hatTimeOfH_hatHOfEnergy hd hE] at this
  linarith

private lemma hatHOfEnergy_continuous {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    Continuous (hatHOfEnergy d Ehat) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  let h₀ := hatHOfEnergy d Ehat s
  have h1 : hatTimeOfH d Ehat (h₀ + ε / 2) < s := by
    have h := hatTimeOfH_strictAnti hd hE (by linarith : h₀ < h₀ + ε / 2)
    simpa only [h₀, hatTimeOfH_hatHOfEnergy hd hE] using h
  have h2 : s < hatTimeOfH d Ehat (h₀ - ε / 2) := by
    have h := hatTimeOfH_strictAnti hd hE (by linarith : h₀ - ε / 2 < h₀)
    simpa only [h₀, hatTimeOfH_hatHOfEnergy hd hE] using h
  refine ⟨min (s - hatTimeOfH d Ehat (h₀ + ε / 2)) (hatTimeOfH d Ehat (h₀ - ε / 2) - s),
    lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
  have hlt_a : hatTimeOfH d Ehat (h₀ + ε / 2) < t := by
    have hmin := min_le_left (s - hatTimeOfH d Ehat (h₀ + ε / 2))
      (hatTimeOfH d Ehat (h₀ - ε / 2) - s)
    linarith
  have hlt_b : t < hatTimeOfH d Ehat (h₀ - ε / 2) := by
    have hmin := min_le_right (s - hatTimeOfH d Ehat (h₀ + ε / 2))
      (hatTimeOfH d Ehat (h₀ - ε / 2) - s)
    linarith
  have hg1 := hatHOfEnergy_strictAnti hd hE hlt_b
  have hg2 := hatHOfEnergy_strictAnti hd hE hlt_a
  rw [hatHOfEnergy_hatTimeOfH hd hE] at hg1 hg2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma hasDerivAt_hatHOfEnergy {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (s : ℝ) :
    HasDerivAt (hatHOfEnergy d Ehat)
      (-periodicF (hatGammaOfEnergy d Ehat s) (hatHOfEnergy d Ehat s) d) s := by
  have hF_pos : 0 < periodicF (hatGammaOfEnergy d Ehat s) (hatHOfEnergy d Ehat s) d := by
    rw [hatGammaOfEnergy_def]
    exact lt_of_lt_of_le (by norm_num) (periodicF_level_bounds hd hE _).1
  have hne : (-periodicF (hatGammaOfEnergy d Ehat s) (hatHOfEnergy d Ehat s) d)⁻¹ ≠ 0 := by
    rw [inv_neg]; exact neg_ne_zero.mpr (inv_ne_zero hF_pos.ne')
  have hd_inv := (hasDerivAt_hatTimeOfH hd hE (hatHOfEnergy d Ehat s)).of_local_left_inverse
    (hatHOfEnergy_continuous hd hE).continuousAt hne
    (Filter.Eventually.of_forall (hatTimeOfH_hatHOfEnergy hd hE))
  simpa only [hatGammaOfEnergy_def, inv_inv] using hd_inv

lemma hasDerivAt_hatGammaOfEnergy {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) (s : ℝ) :
    let g := hatGammaOfEnergy d Ehat s
    let h := hatHOfEnergy d Ehat s
    HasDerivAt (hatGammaOfEnergy d Ehat)
      (-(d / 12) * (2 * U2_10 * Real.sqrt ((1 - 2 * g) * (3 + 2 * g)) * (2 * g + 1) *
          Real.sin h +
        U2_20 * (1 - 2 * g) * (3 + 2 * g) * Real.sin (2 * h))) s := by
  intro g h
  have hF_pos : 0 < periodicF g h d := by
    dsimp [g, h]
    rw [hatGammaOfEnergy_def]
    exact lt_of_lt_of_le (by norm_num) (periodicF_level_bounds hd hE _).1
  have hcomp := (hasDerivAt_hatGammaLevel hd hE h).comp s (hasDerivAt_hatHOfEnergy hd hE s)
  change HasDerivAt (hatGammaOfEnergy d Ehat) _ s at hcomp
  refine hcomp.congr_deriv ?_
  dsimp [g, h] at hF_pos ⊢
  rw [hatGammaOfEnergy_def] at hF_pos ⊢
  field_simp [hF_pos.ne']

/-- Dimensional period `\mathcal{T}(E; L)` of the coplanar periodic orbit on energy level `E`. -/
noncomputable def orbitPeriod (L E : ℝ) : ℝ :=
  (4 * L ^ 7 / (3 * rho0)) * hatPeriodOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E)

/-- Dimensional angle coordinate `h(t; L)` along the coplanar periodic orbit on level `E`. -/
noncomputable def orbitH (L E t : ℝ) : ℝ :=
  hatHOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) ((3 * rho0 / (4 * L ^ 7)) * t)

/-- Dimensional action coordinate `\Gamma(t; L)` on the periodic orbit at energy level `E`. -/
noncomputable def orbitGamma (L E t : ℝ) : ℝ :=
  L * hatGammaOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) ((3 * rho0 / (4 * L ^ 7)) * t)

/-- Cylindrical circular coplanar Hamiltonian vector field `(h, \Gamma) \mapsto (\dot h, \dot Γ)`.
-/
noncomputable def cylCircField (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (calHCPCircDotH L p.2 p.1, calHCPCircDotGamma L p.2 p.1)

lemma orbitPeriod_def (L E : ℝ) :
    orbitPeriod L E =
      (4 * L ^ 7 / (3 * rho0)) * hatPeriodOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) := rfl

lemma orbitH_def (L E t : ℝ) :
    orbitH L E t =
      hatHOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) ((3 * rho0 / (4 * L ^ 7)) * t) := rfl

lemma orbitGamma_def (L E t : ℝ) :
    orbitGamma L E t =
      L * hatGammaOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) ((3 * rho0 / (4 * L ^ 7)) * t) :=
  rfl

lemma cylCircField_def (L : ℝ) (p : ℝ × ℝ) :
    cylCircField L p = (calHCPCircDotH L p.2 p.1, calHCPCircDotGamma L p.2 p.1) := rfl

private lemma hatE_mem_Icc {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    (16 * L ^ 6 / rho0) * E ∈ Set.Icc (hatEMin (delta L)) (hatEMax (delta L)) := by
  have hr := rho0_pos
  have hl := hL.1
  have hk : 0 ≤ 16 * L ^ 6 / rho0 := by positivity
  have hlo := mul_le_mul_of_nonneg_left hE.1 hk
  have hhi := mul_le_mul_of_nonneg_left hE.2 hk
  rw [EMin_eq hL.1] at hlo
  rw [EMax_eq hL.1] at hhi
  have h1 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMin (delta L)) =
      hatEMin (delta L) := by field_simp [hr.ne', hl.ne']
  have h2 : (16 * L ^ 6 / rho0) * ((rho0 / (16 * L ^ 6)) * hatEMax (delta L)) =
      hatEMax (delta L) := by field_simp [hr.ne', hl.ne']
  exact ⟨h1 ▸ hlo, h2 ▸ hhi⟩

lemma contDiff_hatGammaOfEnergy {d Ehat : ℝ} (hd : d ∈ Set.Icc 0 deltaMax)
    (hE : Ehat ∈ Set.Icc (hatEMin d) (hatEMax d)) :
    ContDiff ℝ ∞ (hatHOfEnergy d Ehat) ∧ ContDiff ℝ ∞ (hatGammaOfEnergy d Ehat) := by
  have hlev : ContDiff ℝ ω (hatGammaLevel d Ehat) := contDiff_hatGammaLevel hd hE
  have hF_cd : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ n f →
      ContDiff ℝ n fun s ↦ -periodicF (hatGammaLevel d Ehat (f s)) (f s) d := by
    intro n f hf
    have hlev_n : ContDiff ℝ n (hatGammaLevel d Ehat) := hlev.of_le le_top
    have hcomp : ContDiff ℝ n (hatGammaLevel d Ehat ∘ f) := hlev_n.comp hf
    have hrad_ne : ∀ s, (1 - 2 * hatGammaLevel d Ehat (f s)) *
        (3 + 2 * hatGammaLevel d Ehat (f s)) ≠ 0 := fun s ↦ by
      have hs := (hatGammaLevel_spec hd hE (f s)).1
      exact (radicand_bounds_Icc hs).1.trans_lt' (by norm_num) |>.ne'
    have hsq : ContDiff ℝ n fun s ↦ Real.sqrt ((1 - 2 * hatGammaLevel d Ehat (f s)) *
        (3 + 2 * hatGammaLevel d Ehat (f s))) :=
      ContDiff.sqrt (ContDiff.mul
        (ContDiff.sub contDiff_const (ContDiff.mul contDiff_const hcomp))
        (ContDiff.add contDiff_const (ContDiff.mul contDiff_const hcomp))) hrad_ne
    have hB : ContDiff ℝ n fun s ↦ (2 / 3 : ℝ) * d * U2_10 *
        (1 - 4 * hatGammaLevel d Ehat (f s) - 4 * (hatGammaLevel d Ehat (f s)) ^ 2) /
        Real.sqrt ((1 - 2 * hatGammaLevel d Ehat (f s)) *
          (3 + 2 * hatGammaLevel d Ehat (f s))) :=
      show ContDiff ℝ n ((fun s ↦ (2 / 3 : ℝ) * d * U2_10 *
          (1 - 4 * hatGammaLevel d Ehat (f s) - 4 * (hatGammaLevel d Ehat (f s)) ^ 2)) /
          (fun s ↦ Real.sqrt ((1 - 2 * hatGammaLevel d Ehat (f s)) *
            (3 + 2 * hatGammaLevel d Ehat (f s))))) from
        ContDiff.div
          (ContDiff.mul contDiff_const
            (ContDiff.sub (ContDiff.sub contDiff_const (ContDiff.mul contDiff_const hcomp))
              (ContDiff.mul contDiff_const (ContDiff.pow hcomp 2))))
          hsq
          fun s ↦ by
            have hs := (hatGammaLevel_spec hd hE (f s)).1
            exact ((radicand_bounds_Icc hs).2.1.trans' (by norm_num)).ne'
    have hA : ContDiff ℝ n fun s ↦ (1 + 2 * hatGammaLevel d Ehat (f s)) *
        (1 + d * U2_00 / 2) :=
      ContDiff.mul (ContDiff.add contDiff_const (ContDiff.mul contDiff_const hcomp)) contDiff_const
    have hcos_n : ContDiff ℝ n Real.cos := Real.contDiff_cos.of_le le_top
    have hC : ContDiff ℝ n fun s ↦ -(1 / 6 : ℝ) * d * U2_20 *
        (1 + 2 * hatGammaLevel d Ehat (f s)) * Real.cos (2 * f s) :=
      ContDiff.mul
        (ContDiff.mul contDiff_const
          (ContDiff.add contDiff_const (ContDiff.mul contDiff_const hcomp)))
        (hcos_n.comp (ContDiff.mul contDiff_const hf))
    have hF : ContDiff ℝ n fun s ↦ periodicF (hatGammaLevel d Ehat (f s)) (f s) d := by
      have heq : (fun s ↦ periodicF (hatGammaLevel d Ehat (f s)) (f s) d) =
          fun s ↦ ((1 + 2 * hatGammaLevel d Ehat (f s)) * (1 + d * U2_00 / 2) +
            ((2 / 3 : ℝ) * d * U2_10 *
                (1 - 4 * hatGammaLevel d Ehat (f s) - 4 * (hatGammaLevel d Ehat (f s)) ^ 2) /
                Real.sqrt ((1 - 2 * hatGammaLevel d Ehat (f s)) *
                  (3 + 2 * hatGammaLevel d Ehat (f s)))) * Real.cos (f s)) +
              -(1 / 6 : ℝ) * d * U2_20 * (1 + 2 * hatGammaLevel d Ehat (f s)) *
                Real.cos (2 * f s) := funext fun s ↦ by
        rw [periodicF_def, periodicA_def, periodicB_def, periodicC_def]
      rw [heq]
      exact ContDiff.add (ContDiff.add hA (ContDiff.mul hB (hcos_n.comp hf))) hC
    exact ContDiff.neg hF
  have hH_n : ∀ n : ℕ, ContDiff ℝ n (hatHOfEnergy d Ehat) := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr (hatHOfEnergy_continuous hd hE)
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hasDerivAt_hatHOfEnergy hd hE s).differentiableAt, ?_, ?_⟩
      · intro h_eq; simp at h_eq
      · have hderiv_eq : deriv (hatHOfEnergy d Ehat) =
            fun s ↦ -periodicF (hatGammaLevel d Ehat (hatHOfEnergy d Ehat s))
              (hatHOfEnergy d Ehat s) d :=
          funext fun s ↦ (hasDerivAt_hatHOfEnergy hd hE s).deriv
        rw [hderiv_eq]
        exact hF_cd k _ ih
  have hH_inf : ContDiff ℝ ∞ (hatHOfEnergy d Ehat) := contDiff_infty.mpr hH_n
  have hG_inf : ContDiff ℝ ∞ (hatGammaOfEnergy d Ehat) :=
    (hlev.of_le le_top).comp hH_inf
  exact ⟨hH_inf, hG_inf⟩

lemma orbitPeriod_pos {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : 0 < orbitPeriod L E := by
  have hd := delta_pos_and_le_deltaMax hL
  have hper := hatPeriodOfEnergy_pos ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
  have hr := rho0_pos
  have hl := hL.1
  rw [orbitPeriod_def]
  exact mul_pos (by positivity) hper

lemma orbitPeriod_bounds {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    (4 * L ^ 7 / (3 * rho0)) * (2 * Real.pi / 2.7) ≤ orbitPeriod L E ∧
      orbitPeriod L E ≤ (4 * L ^ 7 / (3 * rho0)) * (4 * Real.pi) := by
  have hd := delta_pos_and_le_deltaMax hL
  have hb := hatPeriodOfEnergy_bounds ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
  have hr := rho0_pos
  have hl := hL.1
  have hfac : 0 ≤ 4 * L ^ 7 / (3 * rho0) := by positivity
  rw [orbitPeriod_def]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hfac, mul_le_mul_of_nonneg_left hb.2 hfac⟩

lemma orbitH_zero {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) : orbitH L E 0 = 0 := by
  have hd := delta_pos_and_le_deltaMax hL
  rw [orbitH_def, mul_zero]
  exact hatHOfEnergy_zero ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)

lemma orbitGamma_mem_Icc {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (t : ℝ) :
    orbitGamma L E t ∈ Set.Icc 0 (0.49 * L) := by
  have hd := delta_pos_and_le_deltaMax hL
  have hspec := (hatGammaLevel_spec ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
    (hatHOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) ((3 * rho0 / (4 * L ^ 7)) * t))).1
  rw [orbitGamma_def, hatGammaOfEnergy_def]
  exact ⟨mul_nonneg hL.1.le hspec.1, by nlinarith [hspec.2, hL.1]⟩

lemma orbit_energy {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (t : ℝ) :
    calHCP L 0 (orbitGamma L E t) 0 (orbitH L E t) = E := by
  have hd := delta_pos_and_le_deltaMax hL
  have heq := (hatGammaLevel_spec ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE) (orbitH L E t)).2
  rw [orbitGamma_def, orbitH_def, hatGammaOfEnergy_def]
  rw [orbitH_def] at heq
  rw [calHCPCirc_eq_hatHCPCirc hL.1, heq]
  field_simp [rho0_pos.ne', hL.1.ne']

lemma orbitGamma_periodic {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    Function.Periodic (orbitGamma L E) (orbitPeriod L E) := fun t ↦ by
  have hd := delta_pos_and_le_deltaMax hL
  have hscale : (3 * rho0 / (4 * L ^ 7)) * orbitPeriod L E =
      hatPeriodOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) := by
    rw [orbitPeriod_def]; field_simp [rho0_pos.ne', hL.1.ne']
  rw [orbitGamma_def, orbitGamma_def, mul_add, hscale,
    hatGammaOfEnergy_periodic ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)]

lemma orbitH_add_period {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (t : ℝ) :
    orbitH L E (t + orbitPeriod L E) = orbitH L E t - 2 * Real.pi := by
  have hd := delta_pos_and_le_deltaMax hL
  have hscale : (3 * rho0 / (4 * L ^ 7)) * orbitPeriod L E =
      hatPeriodOfEnergy (delta L) ((16 * L ^ 6 / rho0) * E) := by
    rw [orbitPeriod_def]; field_simp [rho0_pos.ne', hL.1.ne']
  rw [orbitH_def, orbitH_def, mul_add, hscale,
    hatHOfEnergy_add_period ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)]

lemma orbit_angle_periodic {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    Function.Periodic (fun t ↦ ((orbitH L E t : Real.Angle), orbitGamma L E t))
      (orbitPeriod L E) := fun t ↦ by
  dsimp only
  ext
  · rw [orbitH_add_period hL hE, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  · exact orbitGamma_periodic hL hE t

lemma hasDerivAt_orbitH {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (t : ℝ) :
    HasDerivAt (orbitH L E) (calHCPCircDotH L (orbitGamma L E t) (orbitH L E t)) t := by
  have hd := delta_pos_and_le_deltaMax hL
  have hc : HasDerivAt (fun τ ↦ (3 * rho0 / (4 * L ^ 7)) * τ) (3 * rho0 / (4 * L ^ 7)) t := by
    simpa using (hasDerivAt_id' t).const_mul (3 * rho0 / (4 * L ^ 7))
  have hcomp := (hasDerivAt_hatHOfEnergy ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
    ((3 * rho0 / (4 * L ^ 7)) * t)).comp t hc
  change HasDerivAt (orbitH L E) _ t at hcomp
  refine hcomp.congr_deriv ?_
  rw [orbitGamma_def, orbitH_def, calHCPCircDotH_eq_periodicF hL.1]
  ring

lemma hasDerivAt_orbitGamma {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) (t : ℝ) :
    HasDerivAt (orbitGamma L E) (calHCPCircDotGamma L (orbitGamma L E t) (orbitH L E t)) t := by
  have hd := delta_pos_and_le_deltaMax hL
  have hc : HasDerivAt (fun τ ↦ (3 * rho0 / (4 * L ^ 7)) * τ) (3 * rho0 / (4 * L ^ 7)) t := by
    simpa using (hasDerivAt_id' t).const_mul (3 * rho0 / (4 * L ^ 7))
  have hcomp := ((hasDerivAt_hatGammaOfEnergy ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
    ((3 * rho0 / (4 * L ^ 7)) * t)).comp t hc).const_mul L
  change HasDerivAt (orbitGamma L E) _ t at hcomp
  refine hcomp.congr_deriv ?_
  rw [orbitGamma_def, orbitH_def, calHCPCircDotGamma_eq hL.1]
  ring

lemma contDiff_orbit {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) :
    ContDiff ℝ ∞ (orbitH L E) ∧ ContDiff ℝ ∞ (orbitGamma L E) := by
  have hd := delta_pos_and_le_deltaMax hL
  obtain ⟨hH, hG⟩ := contDiff_hatGammaOfEnergy ⟨hd.1.le, hd.2⟩ (hatE_mem_Icc hL hE)
  have hlin : ContDiff ℝ ∞ fun t : ℝ ↦ (3 * rho0 / (4 * L ^ 7)) * t :=
    ContDiff.mul contDiff_const contDiff_id
  exact ⟨hH.comp hlin, ContDiff.mul contDiff_const (hG.comp hlin)⟩

lemma cylCircField_periodic_h (L Γ h : ℝ) :
    cylCircField L (h + 2 * Real.pi, Γ) = cylCircField L (h, Γ) := by
  have hc2 : Real.cos (2 * (h + 2 * Real.pi)) = Real.cos (2 * h) := by
    rw [show 2 * (h + 2 * Real.pi) = 2 * h + 2 * (2 * Real.pi) by ring]
    simpa using Real.cos_add_int_mul_two_pi (2 * h) 2
  have hs2 : Real.sin (2 * (h + 2 * Real.pi)) = Real.sin (2 * h) := by
    rw [show 2 * (h + 2 * Real.pi) = 2 * h + 2 * (2 * Real.pi) by ring]
    simpa using Real.sin_add_int_mul_two_pi (2 * h) 2
  rw [cylCircField_def, cylCircField_def]
  congr 1
  · rw [calHCPCircDotH_def, calHCPCircDotH_def, Real.cos_add_two_pi, hc2]
  · rw [calHCPCircDotGamma_def, calHCPCircDotGamma_def, Real.sin_add_two_pi, hs2]

private lemma orbit_energy_const_of_sol {L : ℝ} {h₁ Γ₁ : ℝ → ℝ} (hL : 0 < L)
    (hmem : ∀ t, Γ₁ t ∈ Set.Icc 0 (0.49 * L))
    (hhd : ∀ t, HasDerivAt h₁ (calHCPCircDotH L (Γ₁ t) (h₁ t)) t)
    (hGd : ∀ t, HasDerivAt Γ₁ (calHCPCircDotGamma L (Γ₁ t) (h₁ t)) t) (t : ℝ) :
    calHCP L 0 (Γ₁ t) 0 (h₁ t) = calHCP L 0 (Γ₁ 0) 0 (h₁ 0) := by
  have hc : ∀ τ, HasDerivAt (fun u ↦ calHCP L 0 (Γ₁ u) 0 (h₁ u)) 0 τ := fun τ ↦ by
    have hs_mem : Γ₁ τ / L ∈ Set.Ioo (-(3 / 2 : ℝ)) (1 / 2) := by
      have hG := hmem τ
      refine ⟨?_, ?_⟩
      · have : 0 ≤ Γ₁ τ / L := div_nonneg hG.1 hL.le; linarith
      · exact (div_lt_iff₀ hL).mpr (by nlinarith [hG.2, hL])
    let F : ℝ × ℝ → ℝ := fun p ↦ hatHCPCirc p.2 p.1 (delta L)
    have hF_at : ContDiffAt ℝ ω F (h₁ τ, Γ₁ τ / L) :=
      (hatHCPCirc_contDiffOn (delta L)).contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hs_mem⟩)
    have hF_fd := (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun u : ℝ ↦ (h₁ u, Γ₁ u / L))
        (calHCPCircDotH L (Γ₁ τ) (h₁ τ), calHCPCircDotGamma L (Γ₁ τ) (h₁ τ) / L) τ :=
      (hhd τ).prodMk ((hGd τ).div_const L)
    have hcomp := (hF_fd.comp_hasDerivAt τ hpath).const_mul (rho0 / (16 * L ^ 6))
    change HasDerivAt (fun u ↦ (rho0 / (16 * L ^ 6)) * F (h₁ u, Γ₁ u / L)) _ τ at hcomp
    have heq : (fun u ↦ (rho0 / (16 * L ^ 6)) * F (h₁ u, Γ₁ u / L)) =
        fun u ↦ calHCP L 0 (Γ₁ u) 0 (h₁ u) := funext fun u ↦ by
      dsimp [F]
      rw [← calHCPCirc_eq_hatHCPCirc hL, mul_div_cancel₀ _ hL.ne']
    rw [heq] at hcomp
    have hdx := hF_fd.comp (h₁ τ)
      ((hasFDerivAt_id (𝕜 := ℝ) (h₁ τ)).prodMk (hasFDerivAt_const (Γ₁ τ / L) (h₁ τ)))
    have hdy := hF_fd.comp (Γ₁ τ / L)
      ((hasFDerivAt_const (h₁ τ) (Γ₁ τ / L)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (Γ₁ τ / L)))
    have hx_val : fderiv ℝ F (h₁ τ, Γ₁ τ / L) (1, 0) =
        delta L * (2 * U2_10 * Real.sqrt ((1 - 2 * (Γ₁ τ / L)) * (3 + 2 * (Γ₁ τ / L))) *
            (2 * (Γ₁ τ / L) + 1) * Real.sin (h₁ τ) +
          U2_20 * (1 - 2 * (Γ₁ τ / L)) * (3 + 2 * (Γ₁ τ / L)) * Real.sin (2 * h₁ τ)) := by
      have ht := DFunLike.congr_fun
        (hdx.unique
          (hasDerivAt_hatHCPCirc_h (s := Γ₁ τ / L) (h := h₁ τ) (d := delta L)).hasFDerivAt) 1
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ht
    have hy_val : fderiv ℝ F (h₁ τ, Γ₁ τ / L) (0, 1) =
        -12 * periodicF (Γ₁ τ / L) (h₁ τ) (delta L) := by
      have ht := DFunLike.congr_fun
        (hdy.unique (hasDerivAt_hatHCPCirc (s := Γ₁ τ / L) (h := h₁ τ) (d := delta L)
          hs_mem.1 hs_mem.2).hasFDerivAt) 1
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using ht
    refine hcomp.congr_deriv ?_
    have hv : (calHCPCircDotH L (Γ₁ τ) (h₁ τ), calHCPCircDotGamma L (Γ₁ τ) (h₁ τ) / L) =
        calHCPCircDotH L (Γ₁ τ) (h₁ τ) • ((1 : ℝ), (0 : ℝ)) +
          (calHCPCircDotGamma L (Γ₁ τ) (h₁ τ) / L) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx_val, hy_val]
    have hdotH : calHCPCircDotH L (Γ₁ τ) (h₁ τ) =
        -(3 * rho0 / (4 * L ^ 7)) * periodicF (Γ₁ τ / L) (h₁ τ) (delta L) := by
      simpa only [mul_div_cancel₀ _ hL.ne'] using calHCPCircDotH_eq_periodicF hL (s := Γ₁ τ / L)
        (h := h₁ τ)
    have hdotG : calHCPCircDotGamma L (Γ₁ τ) (h₁ τ) =
        -(3 * rho0 / (4 * L ^ 7)) * L * (delta L / 12) *
          (2 * U2_10 * Real.sqrt ((1 - 2 * (Γ₁ τ / L)) * (3 + 2 * (Γ₁ τ / L))) *
              (2 * (Γ₁ τ / L) + 1) * Real.sin (h₁ τ) +
            U2_20 * (1 - 2 * (Γ₁ τ / L)) * (3 + 2 * (Γ₁ τ / L)) * Real.sin (2 * h₁ τ)) := by
      simpa only [mul_div_cancel₀ _ hL.ne'] using calHCPCircDotGamma_eq hL (s := Γ₁ τ / L)
        (h := h₁ τ)
    rw [hdotH, hdotG]
    field_simp [hL.ne']
    ring
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hc τ).differentiableAt)
    (fun τ ↦ (hc τ).deriv) t 0

lemma orbit_unique {L E : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hE : E ∈ Set.Icc (EMin L) (EMax L)) {h₁ Γ₁ : ℝ → ℝ} (hh0 : h₁ 0 = 0)
    (hmem : ∀ t, Γ₁ t ∈ Set.Icc 0 (0.49 * L)) (hE0 : calHCP L 0 (Γ₁ 0) 0 0 = E)
    (hhd : ∀ t, HasDerivAt h₁ (calHCPCircDotH L (Γ₁ t) (h₁ t)) t)
    (hGd : ∀ t, HasDerivAt Γ₁ (calHCPCircDotGamma L (Γ₁ t) (h₁ t)) t) (t : ℝ) :
    h₁ t = orbitH L E t ∧ Γ₁ t = orbitGamma L E t := by
  have hd := delta_pos_and_le_deltaMax hL
  have hEhat := hatE_mem_Icc hL hE
  have hG_level : ∀ τ, Γ₁ τ / L = hatGammaLevel (delta L) ((16 * L ^ 6 / rho0) * E) (h₁ τ) :=
    fun τ ↦ by
      have hc := orbit_energy_const_of_sol hL.1 hmem hhd hGd τ
      rw [hh0, hE0] at hc
      have hhat : hatHCPCirc (Γ₁ τ / L) (h₁ τ) (delta L) = (16 * L ^ 6 / rho0) * E := by
        have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := Γ₁ τ / L) (h := h₁ τ) hL.1
        rw [mul_div_cancel₀ _ hL.1.ne'] at h1
        change calHCP L 0 (Γ₁ τ) 0 (h₁ τ) = _ at h1
        rw [hc] at h1
        rw [h1]
        field_simp [rho0_pos.ne', hL.1.ne']
      have hs : Γ₁ τ / L ∈ Set.Icc (-0.01 : ℝ) 0.495 :=
        ⟨by have : 0 ≤ Γ₁ τ / L := div_nonneg (hmem τ).1 hL.1.le; linarith,
         (div_le_iff₀ hL.1).mpr (by nlinarith [(hmem τ).2, hL.1])⟩
      exact hatGammaLevel_unique ⟨hd.1.le, hd.2⟩ hEhat hs hhat
  have hS_deriv : ∀ τ, HasDerivAt (fun u ↦ hatTimeOfH (delta L) ((16 * L ^ 6 / rho0) * E) (h₁ u))
      (3 * rho0 / (4 * L ^ 7)) τ := fun τ ↦ by
    have hcomp := (hasDerivAt_hatTimeOfH ⟨hd.1.le, hd.2⟩ hEhat (h₁ τ)).comp τ (hhd τ)
    refine hcomp.congr_deriv ?_
    have hdotH : calHCPCircDotH L (Γ₁ τ) (h₁ τ) =
        -(3 * rho0 / (4 * L ^ 7)) * periodicF (Γ₁ τ / L) (h₁ τ) (delta L) := by
      simpa only [mul_div_cancel₀ _ hL.1.ne'] using calHCPCircDotH_eq_periodicF hL.1 (s := Γ₁ τ / L)
        (h := h₁ τ)
    rw [hdotH, ← hG_level τ]
    have hF_pos : 0 < periodicF (Γ₁ τ / L) (h₁ τ) (delta L) := by
      rw [hG_level τ]
      exact lt_of_lt_of_le (by norm_num) (periodicF_level_bounds ⟨hd.1.le, hd.2⟩ hEhat _).1
    field_simp [hF_pos.ne']
  have hS_eq : hatTimeOfH (delta L) ((16 * L ^ 6 / rho0) * E) (h₁ t) =
      (3 * rho0 / (4 * L ^ 7)) * t := by
    have hc : ∀ τ, HasDerivAt (fun u ↦ hatTimeOfH (delta L) ((16 * L ^ 6 / rho0) * E) (h₁ u) -
        (3 * rho0 / (4 * L ^ 7)) * u) 0 τ := fun τ ↦ by
      have hl : HasDerivAt (fun u ↦ (3 * rho0 / (4 * L ^ 7)) * u) (3 * rho0 / (4 * L ^ 7)) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (3 * rho0 / (4 * L ^ 7))
      exact ((hS_deriv τ).fun_sub hl).congr_deriv (sub_self _)
    have h0 := is_const_of_deriv_eq_zero (fun τ ↦ (hc τ).differentiableAt)
      (fun τ ↦ (hc τ).deriv) t 0
    have hS0 : hatTimeOfH (delta L) ((16 * L ^ 6 / rho0) * E) (h₁ 0) = 0 := by
      rw [hh0, hatTimeOfH_def, intervalIntegral.integral_same]
    linarith [h0, hS0]
  have hh_eq : h₁ t = orbitH L E t := by
    rw [orbitH_def, ← hS_eq, hatHOfEnergy_hatTimeOfH ⟨hd.1.le, hd.2⟩ hEhat]
  have hG_eq : Γ₁ t = orbitGamma L E t := by
    have hg := hG_level t
    rw [hh_eq] at hg
    rw [orbitGamma_def, hatGammaOfEnergy_def, ← orbitH_def, ← hg, mul_div_cancel₀ _ hL.1.ne']
  exact ⟨hh_eq, hG_eq⟩

lemma orbit_initial_cond_of_mem {L Γ₀ : ℝ} (hL : L ∈ Set.Ioc 0 LMax)
    (hG0 : Γ₀ ∈ Set.Icc 0 (0.49 * L))
    (hE : calHCP L 0 Γ₀ 0 0 ∈ Set.Icc (EMin L) (EMax L)) :
    orbitGamma L (calHCP L 0 Γ₀ 0 0) 0 = Γ₀ := by
  have hd := delta_pos_and_le_deltaMax hL
  have hEhat := hatE_mem_Icc hL hE
  have hhat : hatHCPCirc (Γ₀ / L) 0 (delta L) =
      (16 * L ^ 6 / rho0) * calHCP L 0 Γ₀ 0 0 := by
    have h1 := calHCPCirc_eq_hatHCPCirc (L := L) (s := Γ₀ / L) (h := 0) hL.1
    rw [mul_div_cancel₀ _ hL.1.ne'] at h1
    change calHCP L 0 Γ₀ 0 0 = _ at h1
    rw [h1]; field_simp [rho0_pos.ne', hL.1.ne']
  have hs : Γ₀ / L ∈ Set.Icc (-0.01 : ℝ) 0.495 :=
    ⟨by have : 0 ≤ Γ₀ / L := div_nonneg hG0.1 hL.1.le; linarith,
     (div_le_iff₀ hL.1).mpr (by nlinarith [hG0.2, hL.1])⟩
  have hu := hatGammaLevel_unique ⟨hd.1.le, hd.2⟩ hEhat hs hhat
  rw [orbitGamma_def, mul_zero, hatGammaOfEnergy_zero ⟨hd.1.le, hd.2⟩ hEhat, ← hu,
    mul_div_cancel₀ _ hL.1.ne']

/-- Theorem `\ref{thm:existence_periodic_orbits}`: Energy parametrization, existence, periodicity,
smoothness, Hamiltonian ODE satisfaction, energy conservation, and uniqueness of circular coplanar
periodic orbits on `[0, 0.49 L]` for `L ∈ (0, L_{\max}]`. -/
theorem thm_existence_periodic_orbits {L : ℝ} (hL : L ∈ Set.Ioc 0 LMax) :
    EMax L = (rho0 / (16 * L ^ 6)) * hatEMax (delta L) ∧
      EMin L = (rho0 / (16 * L ^ 6)) * hatEMin (delta L) ∧
      EMin L < EMax L ∧
      ∀ E ∈ Set.Icc (EMin L) (EMax L),
        let T := orbitPeriod L E
        let h := orbitH L E
        let Γ := orbitGamma L E
        0 < T ∧ h 0 = 0 ∧ (∀ t : ℝ, Γ t ∈ Set.Icc 0 (0.49 * L)) ∧
          (∀ t : ℝ, calHCP L 0 (Γ t) 0 (h t) = E) ∧
          Function.Periodic Γ T ∧ (∀ t : ℝ, h (t + T) = h t - 2 * Real.pi) ∧
          Function.Periodic (fun t : ℝ ↦ ((h t : Real.Angle), Γ t)) T ∧
          (∀ t : ℝ, HasDerivAt h (calHCPCircDotH L (Γ t) (h t)) t) ∧
          (∀ t : ℝ, HasDerivAt Γ (calHCPCircDotGamma L (Γ t) (h t)) t) ∧
          ODE.IsNonautODESolOn (fun _ p ↦ cylCircField L p) (fun t ↦ (h t, Γ t)) Set.univ ∧
          ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ Γ ∧
          ∀ h₁ Γ₁ : ℝ → ℝ, h₁ 0 = 0 → (∀ t : ℝ, Γ₁ t ∈ Set.Icc 0 (0.49 * L)) →
            calHCP L 0 (Γ₁ 0) 0 0 = E →
            (∀ t : ℝ, HasDerivAt h₁ (calHCPCircDotH L (Γ₁ t) (h₁ t)) t) →
            (∀ t : ℝ, HasDerivAt Γ₁ (calHCPCircDotGamma L (Γ₁ t) (h₁ t)) t) →
            ∀ t : ℝ, h₁ t = h t ∧ Γ₁ t = Γ t := by
  refine ⟨EMax_eq hL.1, EMin_eq hL.1, EMin_lt_EMax hL, fun E hE ↦ ?_⟩
  have hhd := hasDerivAt_orbitH hL hE
  have hGd := hasDerivAt_orbitGamma hL hE
  have hcd := contDiff_orbit hL hE
  refine ⟨orbitPeriod_pos hL hE, orbitH_zero hL hE, orbitGamma_mem_Icc hL hE,
    orbit_energy hL hE, orbitGamma_periodic hL hE, orbitH_add_period hL hE,
    orbit_angle_periodic hL hE, hhd, hGd,
    fun t _ ↦ HasDerivAt.hasDerivWithinAt ((hhd t).prodMk (hGd t)),
    hcd.1, hcd.2, fun h₁ Γ₁ hh0 hmem hE0 h1d G1d t ↦
      orbit_unique hL hE hh0 hmem hE0 h1d G1d t⟩

end Papers.arxiv_2405_14593

end

