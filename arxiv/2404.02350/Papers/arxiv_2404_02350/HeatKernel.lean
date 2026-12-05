module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André LeClair, "Thermodynamic formulation
   of vacuum energy density in flat spacetime and potential implications for the cosmological
   constant", arXiv:2404.02350 (v1), https://arxiv.org/abs/2404.02350. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2404_02350.ThermalChannel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Schwinger Heat-Kernel Representation, `K_0` Small-Argument Bounds, and Zeta/Eta Regularization

This module formalizes the heat-kernel machinery and analytic continuation formulas from Section
IV.B of André LeClair, *Thermodynamic formulation of vacuum energy density in flat spacetime and
potential implications for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024):

- Integrability and exact evaluation of the Schwinger heat-kernel integral
  `∫_0^∞ t^(ν - 1) exp(-A / t - B t) dt = 2 (A / B)^(ν / 2) K_ν(2 √(A B))`.
- Schwinger heat-kernel representation of `K_ν(n r) / n^ν`, `cBessel D s r`, and
  `freeEnergyThermal d s m β`.
- Exact small-argument comparison `0 ≤ E_1(x / 2) - K_0(x) ≤ x / 2` and the `O(x)` asymptotic
  `K_0(x) = -(log(x / 2) + γ_E) + O(x)` (eq. `Koasym`).
- Analytic continuation values at `z = 0` for `riemannZeta` and `dirichletEta`
  (eqs. `sumn`, `sumn3`, `sumn4`).

## Main declarations

* `integrableOn_rpow_mul_exp_neg_div_sub_mul`, `integral_rpow_mul_exp_neg_div_sub_mul`.
* `besselK_div_rpow_eq_heatKernel`, `cBessel_eq_heatKernel`, `freeEnergyThermal_eq_heatKernel`.
* `besselK_zero_sub_expIntegralE1_bounds`, `besselK_zero_small_isBigO`.
* `zeta_zero_eq`, `deriv_zeta_zero_eq`, `dirichletEta`, `dirichletEta_def`, `dirichletEta_apply`,
  `dirichletEta_zero`, `deriv_dirichletEta_zero`.

## Source correspondence

* `CCDefined.tex`, Section IV.B (lines 811–848):
  eqs. `Koasym`, `sumn`, `sumn3`, `sumn4`.

## Formalization Notes

1. In `arXiv:2404.02350v1` eq. `sumn4` (line 845), the formal zeta-regularized sum
   `∑_{n=1}^∞ s^{n+1} log n` is assigned `-s ζ'(0) = (s / 2) log(2 π)` for both `s = ±1`; for
   fermions (`s = -1`), Dirichlet eta regularization instead gives `-η'(0) = (1 / 2) log(2 / π)`.
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Section 1: General-`D` Schwinger heat-kernel integral representation -/

private lemma sqrt_mul_div_identities {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    √(A * B) * √(A / B) = A ∧ √(A * B) / √(A / B) = B := by
  have hc2 : √(A / B) ^ 2 = A / B := Real.sq_sqrt (div_pos hA hB).le
  refine ⟨(sq_eq_sq₀ (by positivity) hA.le).mp ?_, (sq_eq_sq₀ (by positivity) hB.le).mp ?_⟩
  · rw [mul_pow, Real.sq_sqrt (mul_pos hA hB).le, hc2]; field_simp [hB.ne']
  · rw [div_pow, Real.sq_sqrt (mul_pos hA hB).le, hc2]; field_simp [hB.ne']

/-- Integrability on `(0, ∞)` of the Schwinger heat-kernel integrand
`t ↦ t^(ν - 1) * exp(-A / t - B * t)` for `A > 0` and `B > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_div_sub_mul (ν : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-A / t - B * t)) (Set.Ioi 0) := by
  let c : ℝ := √(A / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hA hB)
  have hbass : IntegrableOn (fun u : ℝ ↦ c ^ (ν - 1) *
      (u ^ (ν - 1) * Real.exp (-(2 * √(A * B) / 2) * (u + u⁻¹)))) (Set.Ioi 0) :=
    (Real.integrableOn_bassetMacdonald ν (by positivity)).const_mul _
  rw [← mul_zero c⁻¹] at hbass
  have hcomp : IntegrableOn (fun t : ℝ ↦ c ^ (ν - 1) * ((c⁻¹ * t) ^ (ν - 1) *
      Real.exp (-(2 * √(A * B) / 2) * (c⁻¹ * t + (c⁻¹ * t)⁻¹)))) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ 0 (inv_pos.mpr hc)).mpr hbass
  refine hcomp.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  obtain ⟨hab, hab'⟩ := sqrt_mul_div_identities hA hB
  have hpow : c ^ (ν - 1) * (c⁻¹ * t) ^ (ν - 1) = t ^ (ν - 1) := by
    rw [Real.mul_rpow (inv_pos.mpr hc).le ht.le, ← mul_assoc,
      ← Real.mul_rpow hc.le (inv_pos.mpr hc).le, mul_inv_cancel₀ hc.ne', Real.one_rpow, one_mul]
  have harg : -(2 * √(A * B) / 2) * (c⁻¹ * t + (c⁻¹ * t)⁻¹) = -A / t - B * t := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, inv_mul_eq_div, inv_div]
    calc -√(A * B) * (t / c + c / t)
        = -(√(A * B) * √(A / B)) / t - (√(A * B) / √(A / B)) * t := by
          dsimp [c]; field_simp [hc.ne', ht.ne']; ring
      _ = -A / t - B * t := by rw [hab, hab']
  dsimp only; rw [← mul_assoc, hpow, harg]

/-- Exact evaluation of the Schwinger heat-kernel integral:
`∫_0^∞ t^(ν - 1) exp(-A / t - B t) dt = 2 (A / B)^(ν / 2) K_ν(2 √(A B))` for `A, B > 0`. -/
theorem integral_rpow_mul_exp_neg_div_sub_mul (ν : ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-A / t - B * t) =
      2 * (A / B) ^ (ν / 2) * Real.besselK ν (2 * √(A * B)) := by
  let c : ℝ := √(A / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hA hB)
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-A / t - B * t)) 0 hc
  rw [mul_zero, smul_eq_mul] at hcomp
  obtain ⟨hab, hab'⟩ := sqrt_mul_div_identities hA hB
  have hcongr : (∫ u in Set.Ioi (0 : ℝ),
        (c * u) ^ (ν - 1) * Real.exp (-A / (c * u) - B * (c * u))) =
      c ^ (ν - 1) * ∫ u in Set.Ioi (0 : ℝ),
        u ^ (ν - 1) * Real.exp (-(2 * √(A * B) / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hdiv1 : A / (c * u) = √(A * B) * u⁻¹ := by
      conv_lhs => rw [← hab]
      dsimp [c]; field_simp [hc.ne', hu.ne']
    have hmul2 : B * (c * u) = √(A * B) * u := by
      conv_lhs => rw [← hab']
      dsimp [c]; field_simp [hc.ne']
    rw [Real.mul_rpow hc.le hu.le, mul_assoc]; congr 2
    rw [mul_div_cancel_left₀ _ two_ne_zero]; congr 1
    rw [show -A / (c * u) - B * (c * u) = -(A / (c * u)) - B * (c * u) by ring, hdiv1, hmul2]; ring
  have hK := Real.besselK_eq_basset_integral ν (by positivity : 0 < 2 * √(A * B))
  rw [hcongr, show ∫ u in Set.Ioi (0 : ℝ),
      u ^ (ν - 1) * Real.exp (-(2 * √(A * B) / 2) * (u + u⁻¹)) =
      2 * Real.besselK ν (2 * √(A * B)) by linarith] at hcomp
  have hc_pow : c * c ^ (ν - 1) = (A / B) ^ (ν / 2) := by
    calc c * c ^ (ν - 1) = c ^ (1 : ℝ) * c ^ (ν - 1) := by rw [Real.rpow_one]
      _ = ((A / B) ^ (1 / 2 : ℝ)) ^ ν := by
          rw [← Real.rpow_add hc, add_sub_cancel]; simp [c, Real.sqrt_eq_rpow]
      _ = (A / B) ^ (ν / 2) := by rw [← Real.rpow_mul (div_pos hA hB).le]; ring_nf
  calc ∫ t in Set.Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-A / t - B * t)
      = c * (c⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-A / t - B * t)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = 2 * (c * c ^ (ν - 1)) * Real.besselK ν (2 * √(A * B)) := by rw [← hcomp]; ring
    _ = 2 * (A / B) ^ (ν / 2) * Real.besselK ν (2 * √(A * B)) := by rw [hc_pow]

/-- Schwinger heat-kernel integral representation for `K_ν(n r) / n^ν`:
for any `ν : ℝ`, `n ≥ 1`, and `r > 0`,
`K_ν(n r) / n^ν = (1 / 2) (2 π / r)^ν ∫_0^∞ t^(ν - 1) exp(-π t n^2 - r^2 / (4 π t)) dt`. -/
theorem besselK_div_rpow_eq_heatKernel {ν : ℝ} {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    Real.besselK ν ((n : ℝ) * r) / (n : ℝ) ^ ν =
      (1 / 2 : ℝ) * (2 * π / r) ^ ν *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (ν - 1) * Real.exp (-π * t * (n : ℝ) ^ 2 - r ^ 2 / (4 * π * t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hint := integral_rpow_mul_exp_neg_div_sub_mul ν (A := r ^ 2 / (4 * π))
    (B := π * (n : ℝ) ^ 2) (by positivity) (by positivity)
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
        t ^ (ν - 1) * Real.exp (-π * t * (n : ℝ) ^ 2 - r ^ 2 / (4 * π * t))) =
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ (ν - 1) * Real.exp (-(r ^ 2 / (4 * π)) / t - π * (n : ℝ) ^ 2 * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by congr 2; ring
  have hsqrt : 2 * √(r ^ 2 / (4 * π) * (π * (n : ℝ) ^ 2)) = (n : ℝ) * r := by
    rw [show r ^ 2 / (4 * π) * (π * (n : ℝ) ^ 2) = ((n : ℝ) * r / 2) ^ 2 by
      field_simp [Real.pi_ne_zero]; ring, Real.sqrt_sq (by positivity)]; ring
  have hpow : (r ^ 2 / (4 * π) / (π * (n : ℝ) ^ 2)) ^ (ν / 2) = (r / (2 * π * (n : ℝ))) ^ ν := by
    rw [show r ^ 2 / (4 * π) / (π * (n : ℝ) ^ 2) = (r / (2 * π * (n : ℝ))) ^ 2 by
      field_simp [Real.pi_ne_zero, hn_pos.ne']; ring,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hpow3 : (2 * π / r) ^ ν * (r / (2 * π * (n : ℝ))) ^ ν = ((n : ℝ) ^ ν)⁻¹ := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show (2 * π / r) * (r / (2 * π * (n : ℝ))) = (n : ℝ)⁻¹ by
        field_simp [Real.pi_ne_zero, hr.ne', hn_pos.ne'], Real.inv_rpow hn_pos.le]
  rw [hcongr, hint, hsqrt, hpow, div_eq_mul_inv, mul_comm _ ((n : ℝ) ^ ν)⁻¹, ← hpow3]; ring

/-- Schwinger heat-kernel integral representation for `cBessel D s r` valid for all `D ≥ 2`,
`|s| ≤ 1`, and `r > 0`. -/
theorem cBessel_eq_heatKernel {D : ℕ} (hD : 2 ≤ D) {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    cBessel D s r =
      (chiReal D)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        t ^ ((D : ℝ) / 2 - 1) * Real.exp (-r ^ 2 / (4 * π * t)) *
          ∑' n : ℕ, s ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
  let ν : ℝ := (D : ℝ) / 2
  let S : ℝ := ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * Real.besselK ν ((n + 1 : ℝ) * r)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    s ^ (n + 2) * (t ^ (ν - 1) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi 0)) := fun n ↦ by
    have h0 : IntegrableOn (fun t : ℝ ↦ s ^ (n + 2) * (t ^ (ν - 1) *
        Real.exp (-(r ^ 2 / (4 * π)) / t - π * (n + 1 : ℝ) ^ 2 * t))) (Set.Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_div_sub_mul ν (A := r ^ 2 / (4 * π))
        (B := π * (n + 1 : ℝ) ^ 2) (by positivity) (by positivity)).const_mul _
    exact h0.congr_fun (fun _ _ ↦ by dsimp only [F]; congr 2; ring_nf) measurableSet_Ioi
  have hF_eval : ∀ n : ℕ,
      (∫ t in Set.Ioi (0 : ℝ),
          t ^ (ν - 1) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t))) =
        2 * (r / (2 * π)) ^ ν * (Real.besselK ν ((n + 1 : ℝ) * r) / (n + 1 : ℝ) ^ ν) := by
    intro n
    have hb := besselK_div_rpow_eq_heatKernel (ν := ν) (n := n + 1) (by omega) hr
    push_cast at hb
    have hr2_ne : (2 * π / r) ^ ν ≠ 0 :=
      (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos Real.pi_pos) hr) _).ne'
    have hmul := congrArg (2 * ((2 * π / r) ^ ν)⁻¹ * ·) hb
    rw [← mul_assoc, show 2 * ((2 * π / r) ^ ν)⁻¹ * ((1 / 2 : ℝ) * (2 * π / r) ^ ν) = 1 by
      field_simp [hr2_ne], one_mul] at hmul
    rw [← hmul, ← Real.inv_rpow (by positivity), inv_div]
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    refine ((summable_cBessel_term D (s := (1 : ℝ)) (by norm_num) hr).mul_left
      (2 * (r / (2 * π)) ^ ν)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnorm : ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ = |s ^ (n + 2)| * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (ν - 1) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp only [F]; rw [norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le)]
    have hs_pow : |s ^ (n + 2)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs
    have hk_nn : 0 ≤ Real.besselK ν ((n + 1 : ℝ) * r) / (n + 1 : ℝ) ^ ν :=
      div_nonneg (Real.besselK_pos ν (mul_pos (by positivity) hr)).le (by positivity)
    rw [hnorm, hF_eval n]
    exact (mul_le_mul_of_nonneg_right hs_pow (mul_nonneg (by positivity) hk_nn)).trans_eq (by
      simp only [one_pow, one_div, ν]; ring)
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ), F n t) = 2 * (r / (2 * π)) ^ ν * S := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [show ∫ t in Set.Ioi (0 : ℝ), F n t = s ^ (n + 2) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (ν - 1) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t)) from
      integral_const_mul _ _, hF_eval n]; ring
  have hrhs : (∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t) = ∫ t in Set.Ioi (0 : ℝ),
      t ^ (ν - 1) * Real.exp (-r ^ 2 / (4 * π * t)) *
        ∑' n : ℕ, s ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    dsimp only [F]; rw [show -π * t * (n + 1 : ℝ) ^ 2 - r ^ 2 / (4 * π * t) =
      -r ^ 2 / (4 * π * t) + (-π * t * (n + 1 : ℝ) ^ 2) by ring, Real.exp_add]; ring
  rw [hlhs, hrhs] at hswap
  have hpref : (r ^ (D / 2 : ℝ) * π ^ (-(D : ℝ) / 2)) / (2 ^ (((D : ℝ) - 2) / 2) * chiReal D) *
      (2 * (r / (2 * π)) ^ ν)⁻¹ = (chiReal D)⁻¹ := by
    have hchi_ne : chiReal D ≠ 0 := (chiReal_pos (by exact_mod_cast (by omega : 1 < D))).ne'
    have hpi_neg : π ^ (-(D : ℝ) / 2) = (π ^ ν)⁻¹ := by
      rw [← Real.rpow_neg Real.pi_pos.le]; congr 1; dsimp [ν]; ring
    have h2_split : (2 : ℝ) ^ (((D : ℝ) - 2) / 2) = (2 : ℝ) ^ ν / 2 := by
      rw [show ((D : ℝ) - 2) / 2 = ν - 1 by dsimp [ν]; ring, Real.rpow_sub two_pos, Real.rpow_one]
    rw [show (D / 2 : ℝ) = ν by rfl, hpi_neg, h2_split, Real.div_rpow hr.le (by positivity),
      Real.mul_rpow zero_le_two Real.pi_pos.le]
    field_simp [hchi_ne, (Real.rpow_pos_of_pos hr ν).ne',
      (Real.rpow_pos_of_pos two_pos ν).ne', (Real.rpow_pos_of_pos Real.pi_pos ν).ne']
  have hS : (∑' n : ℕ, (s ^ (n + 2) / (n + 1 : ℝ) ^ (D / 2 : ℝ)) *
      Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r)) = S := rfl
  have hr2pi_ne : 2 * (r / (2 * π)) ^ ν ≠ 0 := by positivity
  rw [cBessel_apply, hS, ← hswap, ← hpref]; field_simp [hr2pi_ne]

/-- Schwinger heat-kernel representation of `freeEnergyThermal d s m β` for `d ≥ 1`, `s = ±1`,
`m > 0`, and `β > 0`. -/
theorem freeEnergyThermal_eq_heatKernel {d : ℕ} (hd : 1 ≤ d) {s m β : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : 0 < m) (hβ : 0 < β) :
    freeEnergyThermal d s m β =
      -(1 / β ^ (d + 1)) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (((d + 1 : ℕ) : ℝ) / 2 - 1) * Real.exp (-(m * β) ^ 2 / (4 * π * t)) *
          ∑' n : ℕ, s ^ (n + 2) * Real.exp (-π * t * (n + 1 : ℝ) ^ 2) := by
  have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  have hchi : chiReal ((d : ℝ) + 1) ≠ 0 :=
    (chiReal_pos (by exact_mod_cast (by omega : 1 < d + 1))).ne'
  rw [freeEnergyThermal_eq_radial hd s m hβ, freeEnergyThermalRadial_eq_cBessel hd hs hm hβ,
    freeEnergyOfScaling_apply,
    cBessel_eq_heatKernel (by omega : 2 ≤ d + 1) hs_abs (mul_pos hm hβ)]
  push_cast; field_simp [hchi, hβ.ne']

/-! ### Section 2: Small-argument `K_0` bound and asymptotic (`eq. Koasym`) -/

/-- Exact comparison between `Real.expIntegralE1 (x / 2)` and `Real.besselK 0 x` for `x > 0`:
`0 ≤ E_1(x / 2) - K_0(x) ≤ x / 2`. -/
theorem besselK_zero_sub_expIntegralE1_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.expIntegralE1 (x / 2) - Real.besselK 0 x ∧
      Real.expIntegralE1 (x / 2) - Real.besselK 0 x ≤ x / 2 := by
  have himg : (fun t : ℝ ↦ (x / 2) * Real.exp t) '' Set.Ioi 0 = Set.Ioi (x / 2) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by nlinarith [Real.one_lt_exp_iff.mpr ht], fun hu ↦ ?_⟩
    refine ⟨Real.log (u / (x / 2)), Real.log_pos ((one_lt_div (half_pos hx)).mpr hu), ?_⟩
    rw [Real.exp_log (div_pos (lt_trans (half_pos hx) hu) (half_pos hx))]; field_simp [hx.ne']
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t _ ↦ ((Real.hasDerivAt_exp t).const_mul (x / 2)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ Real.exp_injective (mul_left_cancel₀ (half_pos hx).ne' h))
    (fun u : ℝ ↦ Real.exp (-u) / u)
  rw [himg, ← Real.expIntegralE1_apply] at hsub
  have hE1 : Real.expIntegralE1 (x / 2) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(x / 2) * Real.exp t) := by
    rw [hsub]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hp : 0 < (x / 2) * Real.exp t := mul_pos (half_pos hx) (Real.exp_pos t)
    rw [smul_eq_mul, abs_of_pos hp, mul_div_cancel₀ _ hp.ne', neg_mul]
  have hK0 : Real.besselK 0 x = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(x / 2) * Real.exp t) * Real.exp (-(x / 2) * Real.exp (-t)) := by
    rw [Real.besselK_def]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add, Real.cosh_eq]; congr 1; ring
  have hE1_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x / 2) * Real.exp t)) (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x / 2)) * Real.exp (-(x / 2) * t))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi (a := -(x / 2)) (by linarith) 0).const_mul _
    refine h0.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.add_one_le_exp t])
  have hK0_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(x / 2) * Real.exp t) * Real.exp (-(x / 2) * Real.exp (-t)))
      (Set.Ioi 0) :=
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx).congr_fun
      (fun t _ ↦ by dsimp only; rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add,
        Real.cosh_eq]; congr 1; ring) measurableSet_Ioi
  have hdiff_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(x / 2) * Real.exp t) * (1 - Real.exp (-(x / 2) * Real.exp (-t))))
      (Set.Ioi 0) :=
    (hE1_int.sub hK0_int).congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hneg : ∀ {u : ℝ}, 0 ≤ u → Real.exp (-(x / 2) * u) ≤ 1 := fun hu ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
  rw [show Real.expIntegralE1 (x / 2) - Real.besselK 0 x = ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(x / 2) * Real.exp t) * (1 - Real.exp (-(x / 2) * Real.exp (-t))) by
    rw [hE1, hK0, ← integral_sub hE1_int hK0_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (hneg (Real.exp_pos _).le)), ?_⟩
  have h0_dom : IntegrableOn (fun t : ℝ ↦ (x / 2) * Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul (x / 2)
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (x / 2) * Real.exp (-t)) (Set.Ioi 0) :=
    h0_dom.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
  have hint_dom : ∫ t in Set.Ioi (0 : ℝ), (x / 2) * Real.exp (-t) = x / 2 := by
    rw [integral_const_mul, show (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp ((-1 : ℝ) * t)
      from funext fun _ ↦ by ring_nf, integral_exp_mul_Ioi (by norm_num) 0]; norm_num
  calc ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(x / 2) * Real.exp t) * (1 - Real.exp (-(x / 2) * Real.exp (-t)))
      ≤ ∫ t in Set.Ioi (0 : ℝ), (x / 2) * Real.exp (-t) := by
        refine setIntegral_mono_on hdiff_int hdom_int measurableSet_Ioi fun t _ ↦ ?_
        have h2 : 1 - Real.exp (-(x / 2) * Real.exp (-t)) ≤ (x / 2) * Real.exp (-t) := by
          linarith [Real.add_one_le_exp (-(x / 2) * Real.exp (-t))]
        exact (mul_le_mul (hneg (Real.exp_pos _).le) h2
          (sub_nonneg.mpr (hneg (Real.exp_pos _).le)) zero_le_one).trans_eq (one_mul _)
    _ = x / 2 := hint_dom

/-- Small-argument asymptotic expansion of `K_0` (Section IV.B, eq. `Koasym`):
`K_0(x) = -(log x - log 2 + γ_E) + O(x)` as `x → 0^+`. -/
theorem besselK_zero_small_isBigO :
    (fun x : ℝ ↦ Real.besselK 0 x - (-(Real.log x - Real.log 2 + Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun x : ℝ ↦ x := by
  refine Asymptotics.IsBigO.of_bound (3 / 2 : ℝ) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x ⟨hx0, hx1⟩
  have hK := besselK_zero_sub_expIntegralE1_bounds hx0
  have hE1 := Real.expIntegralE1_eq_tsum (half_pos hx0)
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (x / 2) ^ (n + 1) /
    (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
  have hgeom : Summable fun n : ℕ ↦ (x / 2) * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (x / 2)
  have hterm_le : ∀ n : ℕ, ‖f n‖ ≤ (x / 2) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hden : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos _)
    have hx2 : (x / 2) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
    calc (x / 2) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
        ≤ (x / 2) ^ (n + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = (x / 2) * (x / 2) ^ n := by rw [div_one, pow_succ']
      _ ≤ (x / 2) * (1 / 2 : ℝ) ^ n := by gcongr
  have hfnorm : Summable fun n : ℕ ↦ ‖f n‖ := (hgeom.of_norm_bounded hterm_le).norm
  have hS_bound : ‖∑' n : ℕ, f n‖ ≤ x := by
    have hgeom_val : ∑' n : ℕ, (x / 2) * (1 / 2 : ℝ) ^ n = x := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    exact (norm_tsum_le_tsum_norm hfnorm).trans
      ((Summable.tsum_le_tsum hterm_le hfnorm hgeom).trans_eq hgeom_val)
  have hE1' : Real.expIntegralE1 (x / 2) =
      -(Real.log x - Real.log 2 + Real.eulerMascheroniConstant) + ∑' n : ℕ, f n := by
    rw [hE1, Real.log_div hx0.ne' two_ne_zero]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0,
    show Real.besselK 0 x - (-(Real.log x - Real.log 2 + Real.eulerMascheroniConstant)) =
      (∑' n : ℕ, f n) - (Real.expIntegralE1 (x / 2) - Real.besselK 0 x) by linarith [hE1']]
  calc |(∑' n : ℕ, f n) - (Real.expIntegralE1 (x / 2) - Real.besselK 0 x)|
      ≤ |∑' n : ℕ, f n| + |Real.expIntegralE1 (x / 2) - Real.besselK 0 x| := abs_sub _ _
    _ ≤ x + x / 2 := by rw [abs_of_nonneg hK.1]; exact add_le_add hS_bound hK.2
    _ = 3 / 2 * x := by ring

/-! ### Section 3: Analytic continuation sums (`eqs. sumn, sumn3, sumn4`) -/

/-- Value `ζ(0) = -1 / 2` regularizing `∑_{n=1}^∞ 1` (Section IV.B, eq. `sumn`). -/
theorem zeta_zero_eq : riemannZeta 0 = -1 / 2 :=
  riemannZeta_zero

/-- Derivative value `ζ'(0) = -log(2 π) / 2` regularizing `∑_{n=1}^∞ log n`
(Section IV.B, eq. `sumn4`). -/
theorem deriv_zeta_zero_eq : deriv riemannZeta 0 = -((Real.log (2 * π) : ℝ) : ℂ) / 2 := by
  rw [deriv_riemannZeta_zero, Complex.ofReal_log (by positivity)]; push_cast; rfl

/-- Dirichlet eta function `η(z) = (1 - 2^(1 - z)) ζ(z)`, which provides the alternating
(`s = -1`) analytic continuation of `∑_{n=1}^∞ (-1)^{n+1} n^{-z}`. -/
noncomputable def dirichletEta (z : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z

/-- Definitional unfolding lemma for `dirichletEta`. -/
theorem dirichletEta_def :
    dirichletEta = fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
  ext z; rw [dirichletEta]

@[simp]
theorem dirichletEta_apply (z : ℂ) :
    dirichletEta z = (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z := by
  rw [dirichletEta]

/-- Value `η(0) = 1 / 2` regularizing `∑_{n=1}^∞ (-1)^{n+1}`
(Section IV.B, eq. `sumn` at `s = -1`). -/
theorem dirichletEta_zero : dirichletEta 0 = 1 / 2 := by
  rw [dirichletEta_apply, sub_zero, Complex.cpow_one, riemannZeta_zero]; norm_num

/-- Derivative value `η'(0) = (1 / 2) log(π / 2)` (so `-η'(0) = (1 / 2) log(2 / π)` rather than
`-(1 / 2) log(2 π)`), correcting eq. `sumn4` for `s = -1`. -/
theorem deriv_dirichletEta_zero : deriv dirichletEta 0 = ((Real.log (π / 2) / 2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z))
      (-((2 : ℂ) ^ (1 - (0 : ℂ)) * Complex.log 2 * (-1))) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_sub 1).const_cpow
      (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).const_sub 1
  have h2 : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have hprod : HasDerivAt (fun z : ℂ ↦ (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z)
      (-((2 : ℂ) ^ (1 - (0 : ℂ)) * Complex.log 2 * (-1)) * riemannZeta 0 +
        (1 - (2 : ℂ) ^ (1 - (0 : ℂ))) * deriv riemannZeta 0) 0 := h1.mul h2
  rw [dirichletEta_def, hprod.deriv, sub_zero, Complex.cpow_one, riemannZeta_zero,
    deriv_riemannZeta_zero, show Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by simp,
    show Complex.log (2 * (π : ℂ)) = ((Real.log (2 * π) : ℝ) : ℂ) by
      simpa [Complex.ofReal_mul] using (Complex.ofReal_log (by positivity : 0 < 2 * π).le).symm]
  have hlog_real : -Real.log 2 + Real.log (2 * π) / 2 = Real.log (π / 2) / 2 := by
    rw [Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_div Real.pi_ne_zero two_ne_zero]; ring
  calc -(2 * ((Real.log 2 : ℝ) : ℂ) * (-1)) * (-1 / 2) +
        (1 - 2) * (-((Real.log (2 * π) : ℝ) : ℂ) / 2)
      = ((-Real.log 2 + Real.log (2 * π) / 2 : ℝ) : ℂ) := by push_cast; ring
    _ = ((Real.log (π / 2) / 2 : ℝ) : ℂ) := by rw [hlog_real]

end Papers.arxiv_2404_02350
