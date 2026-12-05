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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_02350.Thermodynamics

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Massive Free Fields in the Thermal Channel (Section IV.B)

This module formalizes the general-dimension thermal-channel results from Section IV.B of André
LeClair, *Thermodynamic formulation of vacuum energy density in flat spacetime and potential
implications for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024) (with the `D = 3`
polylogarithm formula and sharp small-`r` asymptotics formalized in `ThermalChannelThreeD`):

- The thermal-channel free energy density `freeEnergyThermal` (eq. `Free1`) and its radial
  representation `freeEnergyThermalRadial` (eq. `Free2`), with `freeEnergyThermal_eq_radial`.
- The general-`D` modified Bessel expansion `cBessel` (eq. `cBessel`), the exact radial
  exponential-square-root integral `integral_rpow_mul_exp_neg_mul_sqrt`, and
  `freeEnergyThermalRadial_eq_cBessel`.
- The UV limit `tendsto_cBessel_uv` (`cFreeUV`, eq. `cUV`), the dimensional recursion
  `hasDerivAt_cBessel_add_two`, the `D = 2` derivative formula `hasDerivAt_cBessel_two`
  (eq. `dcr`), and c-theorem monotonicity `deriv_cBessel_neg` (`c'(r) < 0` for all `D ≥ 2`).

## Main declarations

* `freeEnergyThermal`, `freeEnergyThermalRadial`, `freeEnergyThermal_eq_radial`,
  `integrableOn_freeEnergyThermalRadial`, `integrable_freeEnergyThermal`.
* `cBessel`, `cBessel_tsum_one_based`, `summable_cBessel_term`,
  `integral_rpow_mul_exp_neg_mul_sqrt`, `freeEnergyThermalRadial_eq_cBessel`.
* `cFreeUV`, `tendsto_cBessel_uv`, `hasDerivAt_cBessel_add_two`, `hasDerivAt_cBessel_two`,
  `differentiableAt_cBessel`, `deriv_cBessel_neg`.

## Source correspondence

* `CCDefined.tex`, Section IV.B (lines 761–824):
  eqs. `Free1`, `Free2`, `cBessel`, `Kasym`, `cuvfb`, `cUV`, `dcr`.

## Formalization Notes

A rescaling typo in `arXiv:2404.02350v1` line 770 (`k → 2π k/β` instead of `k → k/β`) is
recorded separately; here eq. `Free2` uses the exact rescaling `k ↦ k / β`.
-/

public section

namespace Papers.arxiv_2404_02350

open Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Thermal-channel free energy density and radial reduction -/

/-- Thermal-channel free energy density in `d` spatial dimensions for statistical parameter `s`,
mass `m`, and inverse temperature `β`:
`F = (s / β) ∫ (d^d k / (2π)^d) log(1 - s exp(-β √(‖k‖^2 + m^2)))` (Section IV.B, eq. `Free1`). -/
noncomputable def freeEnergyThermal (d : ℕ) (s m β : ℝ) : ℝ :=
  (s / β) * ∫ k : EuclideanSpace ℝ (Fin d),
    (1 / (2 * π) ^ d) * Real.log (1 - s * Real.exp (-β * √(‖k‖ ^ 2 + m ^ 2)))

@[simp]
theorem freeEnergyThermal_apply (d : ℕ) (s m β : ℝ) :
    freeEnergyThermal d s m β = (s / β) * ∫ k : EuclideanSpace ℝ (Fin d),
      (1 / (2 * π) ^ d) * Real.log (1 - s * Real.exp (-β * √(‖k‖ ^ 2 + m ^ 2))) := by
  rw [freeEnergyThermal]

/-- Radial form of the thermal-channel free energy density in `d` spatial dimensions:
`F = (s / β^(d+1)) Ω_d ∫_{0}^∞ k^(d-1) log(1 - s exp(-√(k^2 + (m β)^2))) dk`
(Section IV.B, eq. `Free2`). -/
noncomputable def freeEnergyThermalRadial (d : ℕ) (s m β : ℝ) : ℝ :=
  (s / β ^ (d + 1)) * omegaD d *
    ∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2)))

@[simp]
theorem freeEnergyThermalRadial_apply (d : ℕ) (s m β : ℝ) :
    freeEnergyThermalRadial d s m β = (s / β ^ (d + 1)) * omegaD d *
      ∫ k in Set.Ioi (0 : ℝ),
        k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by
  rw [freeEnergyThermalRadial]

/-- Polar-coordinate and momentum-rescaling reduction `freeEnergyThermal = freeEnergyThermalRadial`
for `d ≥ 1` and `β > 0` (Section IV.B, eqs. `Free1`–`Free2`). -/
theorem freeEnergyThermal_eq_radial {d : ℕ} (hd : 1 ≤ d) (s m : ℝ) {β : ℝ} (hβ : 0 < β) :
    freeEnergyThermal d s m β = freeEnergyThermalRadial d s m β := by
  rw [freeEnergyThermal, freeEnergyThermalRadial, omegaD_apply]
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let f : ℝ → ℝ := fun u ↦
    (1 / (2 * π) ^ d) * Real.log (1 - s * Real.exp (-β * √(u ^ 2 + m ^ 2)))
  have hpolar := MeasureTheory.integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) f
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace_fin]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real_def, EuclideanSpace.volume_ball (Fin d) 0 1, Fintype.card_fin]
    have hGpos : 0 ≤ √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
      have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    simp [ENNReal.toReal_ofReal hGpos]
  rw [hpolar, hfinrank, hball]
  have hint_pull :
      (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • f y) =
        (1 / (2 * π) ^ d) *
          ∫ y in Set.Ioi (0 : ℝ),
            y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    dsimp only [f, smul_eq_mul]
    ring
  rw [hint_pull]
  have hscale :
      (∫ y in Set.Ioi (0 : ℝ),
          y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2)))) =
        (1 / β ^ d) *
          ∫ k in Set.Ioi (0 : ℝ),
            k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2))))
      0 (inv_pos.mpr hβ)
    rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
    have harg :
        (∫ k in Set.Ioi (0 : ℝ),
            (β⁻¹ * k) ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √((β⁻¹ * k) ^ 2 + m ^ 2)))) =
          (1 / β ^ (d - 1)) *
            ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      have hsqrt : β * √((β⁻¹ * k) ^ 2 + m ^ 2) = √(k ^ 2 + (m * β) ^ 2) := by
        have hβsq : β = √(β ^ 2) := (Real.sqrt_sq hβ.le).symm
        conv_lhs =>
          lhs
          rw [hβsq]
        rw [← Real.sqrt_mul (sq_nonneg β)]
        congr 1
        field_simp [hβ.ne']
      rw [show -β * √((β⁻¹ * k) ^ 2 + m ^ 2) = -(β * √((β⁻¹ * k) ^ 2 + m ^ 2)) by ring,
        hsqrt, mul_pow, inv_pow, one_div]
      ring
    rw [harg] at hcomp
    have hstep :
        ∫ y in Set.Ioi (0 : ℝ),
            y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2))) =
          β⁻¹ * ((1 / β ^ (d - 1)) *
            ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2)))) := by
      calc ∫ y in Set.Ioi (0 : ℝ),
              y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2)))
          = β⁻¹ * (β * ∫ y in Set.Ioi (0 : ℝ),
              y ^ (d - 1) * Real.log (1 - s * Real.exp (-β * √(y ^ 2 + m ^ 2)))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
        _ = β⁻¹ * ((1 / β ^ (d - 1)) *
              ∫ k in Set.Ioi (0 : ℝ),
                k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2)))) := by
            rw [← hcomp]
    rw [hstep, ← mul_assoc]
    congr 1
    rw [one_div, one_div, ← mul_inv, ← pow_succ', Nat.sub_add_cancel hd]
  rw [hscale]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hsqrt_pow : √π ^ d = π ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hpi_pow : π ^ d = π ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast π d, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have htwo_pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']
  have hbeta_pow : β ^ (d + 1) = β * β ^ d := pow_succ' β d
  have hG_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi_half_ne : π ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hG, hsqrt_pow, mul_pow, hpi_pow, htwo_pow, hbeta_pow]
  field_simp [hd_pos.ne', hG_ne, hpi_half_ne, hβ.ne']

/-! ### Integrability helpers on `(0, ∞)` and radial thermal free energy -/

private lemma integrableOn_pow_mul_exp_neg_mul (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun k : ℝ ↦ k ^ n * Real.exp (-c * k)) (Set.Ioi 0) := by
  have hG := Real.GammaIntegral_convergent (s := (n + 1 : ℝ)) (by positivity)
  rw [← mul_zero c, ← integrableOn_Ioi_comp_mul_left_iff _ 0 hc] at hG
  have hscale : IntegrableOn (fun k : ℝ ↦ (c ^ n)⁻¹ * (Real.exp (-(c * k)) * (c * k) ^ n))
      (Set.Ioi 0) := by
    refine (hG.const_mul (c ^ n)⁻¹).congr (Eventually.of_forall fun k ↦ ?_)
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  refine hscale.congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_pow, ← neg_mul]
  field_simp [hc.ne']

private lemma le_sqrt_sq_add {a b : ℝ} (ha : 0 ≤ a) : a ≤ √(a ^ 2 + b ^ 2) := by
  conv_lhs => rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])

private lemma le_sqrt_add_sq {a b : ℝ} (hb : 0 ≤ b) : b ≤ √(a ^ 2 + b ^ 2) := by
  rw [add_comm]; exact le_sqrt_sq_add hb

private lemma hasDerivAt_sqrt_sq_add (c k : ℝ) (hc : 0 < k ^ 2 + c) :
    HasDerivAt (fun u : ℝ ↦ √(u ^ 2 + c)) (k / √(k ^ 2 + c)) k := by
  have hsqrt : √(k ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h1 := ((hasDerivAt_pow 2 k).add_const c).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hc.ne')
  simp_rw [Real.sqrt_eq_rpow]
  refine h1.congr_deriv ?_
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow]
  norm_num
  field_simp [hsqrt]

private lemma abs_log_one_sub_le {y r : ℝ} (hr : 0 < r) (hy : |y| ≤ Real.exp (-r)) :
    |Real.log (1 - y)| ≤ |y| / (1 - Real.exp (-r)) := by
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hden_pos : 0 < 1 - Real.exp (-r) := sub_pos.mpr hexp_lt
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have h1y_pos : 0 < 1 - y := by linarith
  rcases le_or_gt 0 y with hy0 | hy0
  · have hlog_nonpos : Real.log (1 - y) ≤ 0 := Real.log_nonpos h1y_pos.le (by linarith)
    have hinv : 1 - (1 - y)⁻¹ ≤ Real.log (1 - y) := Real.one_sub_inv_le_log_of_pos h1y_pos
    have hneg_log : -Real.log (1 - y) ≤ y / (1 - y) := by
      have h2 : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp [h1y_pos.ne']; ring
      linarith
    rw [abs_of_nonpos hlog_nonpos, abs_of_nonneg hy0]
    exact hneg_log.trans (div_le_div_of_nonneg_left hy0 hden_pos (by linarith))
  · have hlog_nonneg : 0 ≤ Real.log (1 - y) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 - y) ≤ -y := by linarith [Real.log_le_sub_one_of_pos h1y_pos]
    rw [abs_of_nonneg hlog_nonneg, abs_of_neg hy0]
    exact hlog_le.trans ((le_div_iff₀ hden_pos).mpr (by nlinarith))

/-- Integrability of the radial thermal free-energy integrand on `(0, ∞)` when `m > 0`, `β > 0`,
and `|s| ≤ 1`. -/
theorem integrableOn_freeEnergyThermalRadial (d : ℕ) {s m β : ℝ} (hs : |s| ≤ 1)
    (hm : 0 < m) (hβ : 0 < β) :
    IntegrableOn
      (fun k : ℝ ↦ k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))))
      (Set.Ioi 0) := by
  set r : ℝ := m * β
  have hr : 0 < r := mul_pos hm hβ
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have hden_pos : 0 < 1 - Real.exp (-r) := sub_pos.mpr hexp_lt
  have hcont : ContinuousOn
      (fun k : ℝ ↦ k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + r ^ 2))))
      (Set.Ioi 0) := by
    refine (continuous_pow (d - 1)).continuousOn.mul (ContinuousOn.log (by fun_prop) fun k _ ↦ ?_)
    have hsq := le_sqrt_add_sq (a := k) hr.le
    have habs : |s * Real.exp (-√(k ^ 2 + r ^ 2))| ≤ Real.exp (-r) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hs (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    linarith [(le_abs_self _).trans_lt (habs.trans_lt hexp_lt)]
  have hdom : IntegrableOn
      (fun k : ℝ ↦ (1 - Real.exp (-r))⁻¹ * (k ^ (d - 1) * Real.exp (-1 * k))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul (d - 1) zero_lt_one).const_mul (1 - Real.exp (-r))⁻¹
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
  have hkr := le_sqrt_add_sq (a := k) hr.le
  have hkk := le_sqrt_sq_add (b := r) hk.le
  have hy_r : |s * Real.exp (-√(k ^ 2 + r ^ 2))| ≤ Real.exp (-r) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith))
  have hy_k : |s * Real.exp (-√(k ^ 2 + r ^ 2))| ≤ Real.exp (-1 * k) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), neg_mul, one_mul]
    exact (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans
      (by rw [one_mul]; exact Real.exp_le_exp.mpr (by linarith))
  have hlog_bound := abs_log_one_sub_le hr hy_r
  rw [norm_mul, norm_eq_abs, abs_of_nonneg (pow_nonneg hk.le _), norm_eq_abs]
  calc k ^ (d - 1) * |Real.log (1 - s * Real.exp (-√(k ^ 2 + r ^ 2)))|
      ≤ k ^ (d - 1) * (|s * Real.exp (-√(k ^ 2 + r ^ 2))| / (1 - Real.exp (-r))) :=
        mul_le_mul_of_nonneg_left hlog_bound (pow_nonneg hk.le _)
    _ ≤ k ^ (d - 1) * (Real.exp (-1 * k) / (1 - Real.exp (-r))) := by gcongr
    _ = (1 - Real.exp (-r))⁻¹ * (k ^ (d - 1) * Real.exp (-1 * k)) := by ring

/-- Integrability of the `d`-dimensional thermal free-energy integrand on
`EuclideanSpace ℝ (Fin d)` when `d ≥ 1`, `m > 0`, `β > 0`, and `|s| ≤ 1`. -/
theorem integrable_freeEnergyThermal {d : ℕ} (hd : 1 ≤ d) {s m β : ℝ} (hs : |s| ≤ 1)
    (hm : 0 < m) (hβ : 0 < β) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      (1 / (2 * π) ^ d) * Real.log (1 - s * Real.exp (-β * √(‖k‖ ^ 2 + m ^ 2)))) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  let f : ℝ → ℝ := fun u ↦
    (1 / (2 * π) ^ d) * Real.log (1 - s * Real.exp (-β * √(u ^ 2 + m ^ 2)))
  change Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦ f ‖k‖)
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (f := f), finrank_euclideanSpace_fin]
  have hrad : IntegrableOn (fun y : ℝ ↦
      (β * y) ^ (d - 1) * Real.log (1 - s * Real.exp (-√((β * y) ^ 2 + (m * β) ^ 2))))
      (Set.Ioi 0) := by
    have h0 := integrableOn_freeEnergyThermalRadial d hs hm hβ
    rw [← mul_zero β] at h0
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun k : ℝ ↦ k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))))
      0 hβ).mpr h0
  have hrad' : IntegrableOn (fun y : ℝ ↦
      (1 / (2 * π) ^ d) * ((β ^ (d - 1))⁻¹ *
        ((β * y) ^ (d - 1) * Real.log (1 - s * Real.exp (-√((β * y) ^ 2 + (m * β) ^ 2))))))
      (Set.Ioi 0) :=
    (hrad.const_mul (β ^ (d - 1))⁻¹).const_mul (1 / (2 * π) ^ d)
  refine hrad'.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  dsimp only [f, smul_eq_mul]
  have hsqrt : √((β * y) ^ 2 + (m * β) ^ 2) = β * √(y ^ 2 + m ^ 2) := by
    conv_rhs =>
      lhs
      rw [← Real.sqrt_sq hβ.le]
    rw [← Real.sqrt_mul (sq_nonneg β)]
    congr 1
    ring
  rw [hsqrt, mul_pow β y (d - 1), ← neg_mul]
  field_simp [hβ.ne']

/-! ### Bessel `K_{D/2}` series expansion of `c(r)` -/

/-- General-`D` thermal-channel scaling function expressed as a modified Bessel series:
`c(r) = (r^(D/2) π^(-D/2)) / (2^((D-2)/2) χ(D)) * ∑_{n=1}^∞ (s^(n+1) / n^(D/2)) K_{D/2}(n r)`
(Section IV.B, eq. `cBessel`, written with 0-indexed `n ↦ n + 1`). -/
noncomputable def cBessel (D : ℕ) (s r : ℝ) : ℝ :=
  (r ^ (D / 2 : ℝ) * π ^ (-(D : ℝ) / 2)) / (2 ^ (((D : ℝ) - 2) / 2) * chiReal D) *
    ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ (D / 2 : ℝ))) * Real.besselK (D / 2 : ℝ)
      ((n + 1 : ℝ) * r)

@[simp]
theorem cBessel_apply (D : ℕ) (s r : ℝ) :
    cBessel D s r =
      (r ^ (D / 2 : ℝ) * π ^ (-(D : ℝ) / 2)) / (2 ^ (((D : ℝ) - 2) / 2) * chiReal D) *
        ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ (D / 2 : ℝ))) * Real.besselK (D / 2 : ℝ)
          ((n + 1 : ℝ) * r) := by
  rw [cBessel]

/-- One-based indexing rewrite of the infinite series in `cBessel`. -/
theorem cBessel_tsum_one_based (D : ℕ) (s r : ℝ) :
    (∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ (D / 2 : ℝ))) *
        Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r)) =
      ∑' n : ℕ, if n = 0 then 0 else
        (s ^ (n + 1) / ((n : ℝ) ^ (D / 2 : ℝ))) * Real.besselK (D / 2 : ℝ) ((n : ℝ) * r) := by
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      (s ^ (n + 1) / ((n : ℝ) ^ (D / 2 : ℝ))) * Real.besselK (D / 2 : ℝ) ((n : ℝ) * r)
  have h := Nat.succ_injective.tsum_eq (f := g) fun m hm ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exfalso; simp [g] at hm
    · exact ⟨m - 1, by omega⟩
  refine Eq.trans ?_ h
  refine tsum_congr fun n ↦ ?_
  dsimp [g]
  push_cast
  ring

/-- Summability of the Bessel series in `cBessel` for any order `ν : ℝ`, exponent `α : ℝ`,
`|s| ≤ 1`, and `r > 0`. -/
theorem summable_cBessel_term_of_order (ν α : ℝ) {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    Summable fun n : ℕ ↦
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ α)) * Real.besselK ν ((n + 1 : ℝ) * r) := by
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  obtain ⟨k, hk⟩ := exists_nat_ge (-α)
  have hpow_geom : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * Real.exp (-r) ^ (n + 1) := by
    have hnorm : ‖Real.exp (-r)‖ < 1 := by
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hexp_lt
    have hbase := summable_pow_mul_geometric_of_norm_lt_one k hnorm
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  let C : ℝ := √(2 * π / r) * Real.exp (ν ^ 2 / (2 * r))
  refine (hpow_geom.mul_left C).of_norm_bounded fun n ↦ ?_
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
  have hnr : 0 < (n + 1 : ℝ) * r := mul_pos (by positivity) hr
  have hk_bound := Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hnr
  have hC1 : √(2 * π / ((n + 1 : ℝ) * r)) ≤ √(2 * π / r) := by
    refine Real.sqrt_le_sqrt ?_
    exact div_le_div_of_nonneg_left (by positivity) hr (le_mul_of_one_le_left hr.le hn)
  have hC2 : Real.exp (-((n + 1 : ℝ) * r) + ν ^ 2 / (2 * ((n + 1 : ℝ) * r))) ≤
      Real.exp (ν ^ 2 / (2 * r)) * Real.exp (-r) ^ (n + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : ν ^ 2 / (2 * ((n + 1 : ℝ) * r)) ≤ ν ^ 2 / (2 * r) := by
      gcongr
      exact le_mul_of_one_le_left hr.le hn
    have hmul : -((n + 1 : ℝ) * r) = ((n + 1 : ℕ) : ℝ) * (-r) := by push_cast; ring
    linarith
  have hk_nn : 0 < Real.besselK ν ((n + 1 : ℝ) * r) := Real.besselK_pos ν hnr
  have hk_fin : Real.besselK ν ((n + 1 : ℝ) * r) ≤ C * Real.exp (-r) ^ (n + 1) := by
    dsimp [C]
    calc Real.besselK ν ((n + 1 : ℝ) * r)
        ≤ √(2 * π / ((n + 1 : ℝ) * r)) *
            Real.exp (-((n + 1 : ℝ) * r) + ν ^ 2 / (2 * ((n + 1 : ℝ) * r))) := hk_bound
      _ ≤ √(2 * π / r) * (Real.exp (ν ^ 2 / (2 * r)) * Real.exp (-r) ^ (n + 1)) :=
          mul_le_mul hC1 hC2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
      _ = (√(2 * π / r) * Real.exp (ν ^ 2 / (2 * r))) * Real.exp (-r) ^ (n + 1) := by ring
  have hs_pow : |s ^ (n + 2)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg s) hs
  have hinv_le : ((n + 1 : ℝ) ^ α)⁻¹ ≤ (n + 1 : ℝ) ^ k := by
    rw [← Real.rpow_neg (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hn hk).trans_eq (Real.rpow_natCast _ k)
  rw [norm_mul, norm_div, norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le,
    Real.norm_of_nonneg hk_nn.le, div_eq_mul_inv]
  calc |s ^ (n + 2)| * ((n + 1 : ℝ) ^ α)⁻¹ * Real.besselK ν ((n + 1 : ℝ) * r)
      ≤ 1 * (n + 1 : ℝ) ^ k * (C * Real.exp (-r) ^ (n + 1)) := by
        gcongr
    _ = C * ((n + 1 : ℝ) ^ k * Real.exp (-r) ^ (n + 1)) := by ring

/-- Summability of the defining series of `cBessel D s r` for `|s| ≤ 1` and `r > 0`. -/
theorem summable_cBessel_term (D : ℕ) {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    Summable fun n : ℕ ↦
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ (D / 2 : ℝ))) * Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r) :=
  summable_cBessel_term_of_order (D / 2 : ℝ) (D / 2 : ℝ) hs hr

/-! ### Bessel integral identity and expansion of the radial free energy -/

private lemma hasDerivAt_rpow_neg_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ (-ν) * Real.besselK ν y)
      (-x ^ (-ν) * Real.besselK (ν + 1) x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (-ν)) (-ν * x ^ (-ν - 1)) x :=
    ((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).congr_deriv (by ring)
  have hK : HasDerivAt (Real.besselK ν) (ν / x * Real.besselK ν x - Real.besselK (ν + 1) x) x :=
    (Real.hasDerivAt_besselK ν hx).congr_deriv
      (by linear_combination (Real.besselK_add_one_sub_besselK_sub_one ν hx) / 2)
  refine (hpow.mul hK).congr_deriv ?_
  have hxpow : x ^ (-ν - 1) = x ^ (-ν) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hxpow]
  field_simp [hx.ne']
  ring

private lemma hasDerivAt_rpow_mul_besselK (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y ^ ν * Real.besselK ν y)
      (-x ^ ν * Real.besselK (ν - 1) x) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ν) (ν * x ^ (ν - 1)) x :=
    ((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).congr_deriv (by ring)
  have hK : HasDerivAt (Real.besselK ν)
      (-(ν / x * Real.besselK ν x) - Real.besselK (ν - 1) x) x :=
    (Real.hasDerivAt_besselK ν hx).congr_deriv
      (by linear_combination -(Real.besselK_add_one_sub_besselK_sub_one ν hx) / 2)
  refine (hpow.mul hK).congr_deriv ?_
  have hxpow : x ^ (ν - 1) = x ^ ν / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hxpow]
  field_simp [hx.ne']
  ring

private lemma integrableOn_pow_mul_exp_neg_mul_sqrt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun k : ℝ ↦ k ^ n * Real.exp (-x * √(k ^ 2 + 1))) (Set.Ioi 0) := by
  have hcont : Continuous fun k : ℝ ↦ k ^ n * Real.exp (-x * √(k ^ 2 + 1)) := by fun_prop
  refine (integrableOn_pow_mul_exp_neg_mul n hx).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
  have hkk : k ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_sq_add (b := (1 : ℝ)) hk.le
  rw [norm_eq_abs, abs_of_pos (mul_pos (pow_pos hk n) (Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hk.le n)

private lemma integrableOn_pow_div_sqrt_mul_exp_neg_mul_sqrt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun k : ℝ ↦ (k ^ (n + 1) / √(k ^ 2 + 1)) * Real.exp (-x * √(k ^ 2 + 1)))
      (Set.Ioi 0) := by
  have hcont : Continuous
      (fun k : ℝ ↦ (k ^ (n + 1) / √(k ^ 2 + 1)) * Real.exp (-x * √(k ^ 2 + 1))) := by
    refine Continuous.mul (Continuous.div (continuous_pow (n + 1)) (by fun_prop) fun k ↦
      (Real.sqrt_pos.mpr (by positivity)).ne') (by fun_prop)
  refine (integrableOn_pow_mul_exp_neg_mul (n + 1) hx).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
  have hsqrt_ge : 1 ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_add_sq (a := k) zero_le_one
  have hkk : k ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_sq_add (b := (1 : ℝ)) hk.le
  rw [norm_eq_abs, abs_of_pos (by positivity)]
  calc (k ^ (n + 1) / √(k ^ 2 + 1)) * Real.exp (-x * √(k ^ 2 + 1))
      ≤ (k ^ (n + 1) / 1) * Real.exp (-x * √(k ^ 2 + 1)) := by gcongr
    _ ≤ k ^ (n + 1) * Real.exp (-x * k) := by
        rw [div_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hk.le _)

private lemma integral_pow_mul_exp_neg_mul_sqrt :
    ∀ n : ℕ, ∀ {x : ℝ}, 0 < x →
      ∫ k in Set.Ioi (0 : ℝ), k ^ n * Real.exp (-x * √(k ^ 2 + 1)) =
        Real.Gamma ((n + 1 : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) /
            (√π * x ^ ((n : ℝ) / 2)) *
          Real.besselK ((n + 2 : ℝ) / 2) x
  | 0, x, hx => by
    have himg : Real.sinh '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext k
      simp only [Set.mem_image, Set.mem_Ioi]
      refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.sinh_pos_iff.mpr ht, fun hk ↦ ?_⟩
      let t : ℝ := Real.log (k + √(k ^ 2 + 1))
      have hpos : 0 < k + √(k ^ 2 + 1) := by positivity
      have h1 : (1 : ℝ) ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_add_sq (a := k) zero_le_one
      have ht : 0 < t := Real.log_pos (by linarith)
      have hexp : Real.exp t = k + √(k ^ 2 + 1) := Real.exp_log hpos
      have hexp_neg : Real.exp (-t) = √(k ^ 2 + 1) - k := by
        rw [Real.exp_neg, hexp]
        have hsq : (k + √(k ^ 2 + 1)) * (√(k ^ 2 + 1) - k) = 1 := by
          nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ k ^ 2 + 1)]
        field_simp [hpos.ne']; linarith
      refine ⟨t, ht, ?_⟩
      rw [Real.sinh_eq, hexp, hexp_neg]; ring
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi (a := (0 : ℝ)))
      (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt) Real.sinh_strictMono.injective.injOn
      (fun k : ℝ ↦ Real.exp (-x * √(k ^ 2 + 1)))
    rw [himg] at hsub
    have hlhs : (∫ k in Set.Ioi (0 : ℝ), k ^ 0 * Real.exp (-x * √(k ^ 2 + 1))) =
        ∫ k in Set.Ioi (0 : ℝ), Real.exp (-x * √(k ^ 2 + 1)) := by simp
    rw [hlhs, hsub]
    have hcongr :
        (∫ t in Set.Ioi (0 : ℝ), |Real.cosh t| • Real.exp (-x * √(Real.sinh t ^ 2 + 1))) =
          Real.besselK 1 x := by
      rw [Real.besselK_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hcosh : √(Real.sinh t ^ 2 + 1) = Real.cosh t := by
        rw [show Real.sinh t ^ 2 + 1 = Real.cosh t ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq t],
          Real.sqrt_sq (Real.cosh_pos t).le]
      rw [smul_eq_mul, abs_of_pos (Real.cosh_pos t), hcosh, one_mul, mul_comm]
    rw [hcongr]
    have hG : Real.Gamma (((0 : ℕ) + 1 : ℝ) / 2) = √π := by simpa using Real.Gamma_one_half_eq
    have hsq : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hG, Nat.cast_zero, zero_div, Real.rpow_zero, Real.rpow_zero,
      show (0 + 2 : ℝ) / 2 = 1 by norm_num]
    field_simp [hsq]
  | 1, x, hx => by
    let F : ℝ → ℝ := fun k ↦ -(x * √(k ^ 2 + 1) + 1) / x ^ 2 * Real.exp (-x * √(k ^ 2 + 1))
    have hderiv : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt F (k ^ 1 * Real.exp (-x * √(k ^ 2 + 1))) k := by
      intro k _
      have hu_pos : 0 < k ^ 2 + 1 := by positivity
      have hu := hasDerivAt_sqrt_sq_add 1 k hu_pos
      have hlin := (((hu.const_mul x).add_const 1).fun_neg).div_const (x ^ 2)
      have hexp := (hu.const_mul (-x)).exp
      refine (hlin.mul hexp).congr_deriv ?_
      have hsq_ne : √(k ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      field_simp [hx.ne', hsq_ne]; ring
    have htop : Tendsto F atTop (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ ↦ -(x * u + 1) / x ^ 2 * Real.exp (-x * u)) atTop (𝓝 0) := by
        have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 x hx
        have h2 : Tendsto (fun u : ℝ ↦ Real.exp (-x * u)) atTop (𝓝 0) := by
          simpa [Real.rpow_zero] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 x hx
        have hcomb := (h1.const_mul (-(x / x ^ 2))).add (h2.const_mul (-(1 / x ^ 2)))
        rw [mul_zero, mul_zero, add_zero] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
        rw [Real.rpow_one]; ring
      have hsqrt_top : Tendsto (fun k : ℝ ↦ √(k ^ 2 + 1)) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (le_abs_self k).trans
          (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith))) tendsto_id
      exact hlim.comp hsqrt_top
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_pow_mul_exp_neg_mul_sqrt 1 hx) htop
    have hF0 : F 0 = -(x + 1) / x ^ 2 * Real.exp (-x) := by simp [F]
    rw [hftc, hF0, show ((1 : ℕ) + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, Nat.cast_one]
    have hK := Real.besselK_three_halves hx
    rw [show (1 + 2 : ℝ) / 2 = 3 / 2 by norm_num, hK]
    have hsqrt_prod : √2 * √(π / (2 * x)) = √π / √x := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hx.le]
      field_simp [hx.ne']
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h1 : √2 / (√π * √x) * √(π / (2 * x)) = x⁻¹ := by
      rw [div_mul_eq_mul_div, hsqrt_prod, div_div,
        mul_left_comm (√x) (√π) (√x), Real.mul_self_sqrt hx.le]
      field_simp [hpi_ne, hx.ne']
    calc 0 - -(x + 1) / x ^ 2 * Real.exp (-x)
        = x⁻¹ * Real.exp (-x) * (1 + 1 / x) := by field_simp [hx.ne']; ring
      _ = (√2 / (√π * √x) * √(π / (2 * x))) * Real.exp (-x) * (1 + 1 / x) := by rw [h1]
      _ = _ := by simp_rw [← Real.sqrt_eq_rpow]; ring
  | n + 2, x, hx => by
    let J : ℝ → ℝ := fun y ↦
      ∫ k in Set.Ioi (0 : ℝ), (k ^ (n + 2) / √(k ^ 2 + 1)) * Real.exp (-y * √(k ^ 2 + 1))
    have hJ_ibp : ∀ {y : ℝ}, 0 < y →
        J y = ((n + 1 : ℝ) / y) * ∫ k in Set.Ioi (0 : ℝ), k ^ n * Real.exp (-y * √(k ^ 2 + 1)) := by
      intro y hy
      let g : ℝ → ℝ := fun k ↦ k ^ (n + 1) * Real.exp (-y * √(k ^ 2 + 1))
      let g' : ℝ → ℝ := fun k ↦ (n + 1 : ℝ) * (k ^ n * Real.exp (-y * √(k ^ 2 + 1))) -
        y * ((k ^ (n + 2) / √(k ^ 2 + 1)) * Real.exp (-y * √(k ^ 2 + 1)))
      have hg_deriv : ∀ k ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' k) k := by
        intro k _
        have hu := hasDerivAt_sqrt_sq_add 1 k (by positivity)
        have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * k ^ n) k := by
          simpa using hasDerivAt_pow (n + 1) k
        have h2 := (hu.const_mul (-y)).exp
        refine (h1.mul h2).congr_deriv ?_
        dsimp only [g']; push_cast
        have hk_pow : k ^ (n + 1) * k = k ^ (n + 2) := by ring
        linear_combination -(y * Real.exp (-y * √(k ^ 2 + 1)) / √(k ^ 2 + 1)) * hk_pow
      have hg'_int : IntegrableOn g' (Set.Ioi 0) :=
        ((integrableOn_pow_mul_exp_neg_mul_sqrt n hy).const_mul (n + 1 : ℝ)).sub
          ((integrableOn_pow_div_sqrt_mul_exp_neg_mul_sqrt (n + 1) hy).const_mul y)
      have hg_top : Tendsto g atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n + 1 : ℕ) y hy
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
        have hkk : k ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_sq_add (b := (1 : ℝ)) hk
        rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hk _) (Real.exp_pos _).le),
          Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hk _)
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int hg_top
      rw [show g 0 = 0 by simp [g], sub_zero] at hftc
      have hsplit : ∫ k in Set.Ioi (0 : ℝ), g' k =
          ((n + 1 : ℝ) * ∫ k in Set.Ioi (0 : ℝ), k ^ n * Real.exp (-y * √(k ^ 2 + 1))) -
            y * J y := by
        dsimp only [g', J]
        rw [integral_sub ((integrableOn_pow_mul_exp_neg_mul_sqrt n hy).const_mul (n + 1 : ℝ))
          ((integrableOn_pow_div_sqrt_mul_exp_neg_mul_sqrt (n + 1) hy).const_mul y),
          integral_const_mul, integral_const_mul]
      rw [hsplit] at hftc
      have hbal : ((n + 1 : ℝ) *
          ∫ k in Set.Ioi (0 : ℝ), k ^ n * Real.exp (-y * √(k ^ 2 + 1))) = y * J y :=
        sub_eq_zero.mp hftc
      rw [div_mul_eq_mul_div, eq_div_iff hy.ne', mul_comm (J y) y, ← hbal]
    have hx2 : 0 < x / 2 := half_pos hx
    let F : ℝ → ℝ → ℝ := fun y k ↦
      (k ^ (n + 2) / √(k ^ 2 + 1)) * Real.exp (-y * √(k ^ 2 + 1))
    let F' : ℝ → ℝ → ℝ := fun y k ↦ -(k ^ (n + 2) * Real.exp (-y * √(k ^ 2 + 1)))
    let bound : ℝ → ℝ := fun k ↦ k ^ (n + 2) * Real.exp (-(x / 2) * k)
    have hF_meas : ∀ y : ℝ, AEStronglyMeasurable (F y) (volume.restrict (Set.Ioi 0)) := fun y ↦
      (Continuous.mul (Continuous.div (continuous_pow (n + 2)) (by fun_prop) fun k ↦
        (Real.sqrt_pos.mpr (by positivity)).ne') (by fun_prop)).aestronglyMeasurable
    have hF_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.Ioi (x / 2))
      (F := F) (F' := F') (bound := bound) (Ioi_mem_nhds (half_lt_self hx))
      (Eventually.of_forall hF_meas) (integrableOn_pow_div_sqrt_mul_exp_neg_mul_sqrt (n + 1) hx)
      (by fun_prop : Continuous (F' x)).aestronglyMeasurable ?_
      (integrableOn_pow_mul_exp_neg_mul (n + 2) hx2) ?_).2
    · let ν : ℝ := (n + 2 : ℝ) / 2
      let C : ℝ := ((n + 1 : ℝ) * Real.Gamma ((n + 1 : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)) / √π
      have hJ_eq : J =ᶠ[𝓝 x] fun y : ℝ ↦ C * (y ^ (-ν) * Real.besselK ν y) := by
        filter_upwards [eventually_gt_nhds hx] with y hy
        rw [hJ_ibp hy, integral_pow_mul_exp_neg_mul_sqrt n hy]
        have hpowy : (y ^ ((n : ℝ) / 2))⁻¹ / y = y ^ (-ν) := by
          rw [show -ν = -((n : ℝ) / 2) - 1 by dsimp [ν]; ring, Real.rpow_sub hy, Real.rpow_one,
            Real.rpow_neg hy.le, div_eq_mul_inv]
        dsimp only [C, ν]
        calc ((n + 1 : ℝ) / y) * (Real.Gamma ((n + 1 : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) /
              (√π * y ^ ((n : ℝ) / 2)) * Real.besselK ((n + 2 : ℝ) / 2) y)
            = C * (((y ^ ((n : ℝ) / 2))⁻¹ / y) * Real.besselK ((n + 2 : ℝ) / 2) y) := by
                dsimp only [C]; ring
          _ = C * (y ^ (-ν) * Real.besselK ν y) := by rw [hpowy]
      have hd_rhs := ((hasDerivAt_rpow_neg_mul_besselK ν hx).const_mul C).congr_of_eventuallyEq
        hJ_eq
      have heq := hF_deriv.unique hd_rhs
      have hG_add : Real.Gamma (((n + 2 : ℕ) + 1 : ℝ) / 2) =
          ((n + 1 : ℝ) / 2) * Real.Gamma ((n + 1 : ℝ) / 2) := by
        rw [show (((n + 2 : ℕ) + 1 : ℝ) / 2) = ((n + 1 : ℝ) / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      have hpow2_add : (2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
        rw [show (((n + 2 : ℕ) : ℝ) / 2) = 1 + ((n : ℝ) / 2) by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_one]
      have hpowx_eq : x ^ (-ν) = (x ^ (((n + 2 : ℕ) : ℝ) / 2))⁻¹ := by
        dsimp [ν]; rw [Real.rpow_neg hx.le]; congr 2; push_cast; ring
      have hK_eq : Real.besselK (ν + 1) x = Real.besselK (((n + 2 : ℕ) + 2 : ℝ) / 2) x := by
        dsimp [ν]; congr 1; push_cast; ring
      rw [show ∫ k in Set.Ioi (0 : ℝ), F' x k =
          -∫ k in Set.Ioi (0 : ℝ), k ^ (n + 2) * Real.exp (-x * √(k ^ 2 + 1)) by
        dsimp [F']; rw [integral_neg]] at heq
      have heq_pos : ∫ k in Set.Ioi (0 : ℝ), k ^ (n + 2) * Real.exp (-x * √(k ^ 2 + 1)) =
          C * (x ^ (-ν) * Real.besselK (ν + 1) x) := by linear_combination -heq
      rw [heq_pos, hK_eq, hpowx_eq]; dsimp only [C]; rw [hG_add, hpow2_add]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k) y (hy : x / 2 < y)
      dsimp only [F', bound]
      have hkk : k ≤ √(k ^ 2 + 1) := by simpa using le_sqrt_sq_add (b := (1 : ℝ)) hk.le
      rw [norm_neg, norm_eq_abs,
        abs_of_nonneg (mul_nonneg (pow_nonneg hk.le _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hk.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _ y _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun u : ℝ ↦ -u * √(k ^ 2 + 1)) (-√(k ^ 2 + 1)) y := by
        simpa using ((hasDerivAt_id' y).neg.mul_const (√(k ^ 2 + 1))).congr_deriv (by ring)
      refine ((h1.exp).const_mul (k ^ (n + 2) / √(k ^ 2 + 1))).congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < k ^ 2 + 1)).ne']

/-- Exact radial exponential-square-root integral for any spatial dimension `d ≥ 1` and `x > 0`:
`∫_{0}^∞ k^(d-1) exp(-x √(k^2 + 1)) dk = Γ(d/2) 2^((d-1)/2) / (√π x^((d-1)/2)) K_{(d+1)/2}(x)`. -/
theorem integral_rpow_mul_exp_neg_mul_sqrt {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    ∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-x * √(k ^ 2 + 1)) =
      Real.Gamma (d / 2 : ℝ) * (2 : ℝ) ^ ((d - 1 : ℝ) / 2) /
          (√π * x ^ ((d - 1 : ℝ) / 2)) *
        Real.besselK ((d + 1 : ℝ) / 2) x := by
  have h := integral_pow_mul_exp_neg_mul_sqrt (d - 1) hx
  have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hd_cast] at h
  simpa [show (d : ℝ) - 1 + 1 = d by ring, show (d : ℝ) - 1 + 2 = d + 1 by ring] using h

/-- Equivalence between the radial thermal free-energy integral and the Bessel scaling-function
representation `freeEnergyOfScaling (d + 1) m (cBessel (d + 1) s) β` for `d ≥ 1`, `m > 0`,
`β > 0`, and `s = ±1` (Section IV.B, eqs. `Free2`–`cBessel`). -/
theorem freeEnergyThermalRadial_eq_cBessel {d : ℕ} (hd : 1 ≤ d) {s m β : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : 0 < m) (hβ : 0 < β) :
    freeEnergyThermalRadial d s m β =
      freeEnergyOfScaling (d + 1) m (cBessel (d + 1) s) β := by
  set r : ℝ := m * β
  have hr : 0 < r := mul_pos hm hβ
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let F : ℕ → ℝ → ℝ := fun n k ↦
    -(s ^ (n + 1) / (n + 1 : ℝ)) * (k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦ by
    refine ((integrableOn_pow_mul_exp_neg_mul (d - 1) zero_lt_one).const_mul
      (|-(s ^ (n + 1) / (n + 1 : ℝ))|)).mono'
      ((by fun_prop : Continuous (F n)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k (hk : 0 < k)
    have hkk := le_sqrt_sq_add (b := r) hk.le
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    have hexp_le : Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))) ≤ Real.exp (-1 * k) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul hn1 hkk hk.le (by positivity)])
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (pow_pos hk _), norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hk.le _))
      (abs_nonneg _)
  have hF_eval : ∀ n : ℕ,
      (∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2)))) =
        r ^ d * (Real.Gamma (d / 2 : ℝ) * (2 : ℝ) ^ ((d - 1 : ℝ) / 2) /
          (√π * ((n + 1 : ℝ) * r) ^ ((d - 1 : ℝ) / 2)) *
            Real.besselK ((d + 1 : ℝ) / 2) ((n + 1 : ℝ) * r)) := by
    intro n
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun k : ℝ ↦ k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2)))) 0 hr
    rw [mul_zero, smul_eq_mul] at hcomp
    have hcongr : (∫ u in Set.Ioi (0 : ℝ),
            (r * u) ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √((r * u) ^ 2 + r ^ 2)))) =
          r ^ (d - 1) * ∫ u in Set.Ioi (0 : ℝ),
            u ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * r) * √(u ^ 2 + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hsqrt : √((r * u) ^ 2 + r ^ 2) = r * √(u ^ 2 + 1) := by
        conv_rhs => lhs; rw [← Real.sqrt_sq hr.le]
        rw [← Real.sqrt_mul (sq_nonneg r)]; congr 1; ring
      rw [hsqrt, mul_pow]; ring_nf
    rw [hcongr, integral_rpow_mul_exp_neg_mul_sqrt hd (mul_pos (by positivity) hr)] at hcomp
    have hstep :
        (∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2)))) =
          r * (r ^ (d - 1) * (Real.Gamma (d / 2 : ℝ) * (2 : ℝ) ^ ((d - 1 : ℝ) / 2) /
            (√π * ((n + 1 : ℝ) * r) ^ ((d - 1 : ℝ) / 2)) *
              Real.besselK ((d + 1 : ℝ) / 2) ((n + 1 : ℝ) * r))) := by
      calc (∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))))
          = r * (r⁻¹ * ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2)))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ = r * (r ^ (d - 1) * (Real.Gamma (d / 2 : ℝ) * (2 : ℝ) ^ ((d - 1 : ℝ) / 2) /
              (√π * ((n + 1 : ℝ) * r) ^ ((d - 1 : ℝ) / 2)) *
                Real.besselK ((d + 1 : ℝ) / 2) ((n + 1 : ℝ) * r))) := by
            rw [← hcomp]
    rw [hstep, ← mul_assoc]
    congr 1; conv_rhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ k in Set.Ioi (0 : ℝ), ‖F n k‖ := by
    let I0 : ℝ := ∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-(1 / 2 : ℝ) * k)
    have hI0_int := integrableOn_pow_mul_exp_neg_mul (d - 1) (c := (1 / 2 : ℝ)) (by positivity)
    have hgeom : Summable fun n : ℕ ↦ Real.exp (-r / 2) ^ (n + 1) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective (fun a b hab ↦ by omega)
    refine (hgeom.mul_left I0).of_nonneg_of_le
      (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    have hmono : ∫ k in Set.Ioi (0 : ℝ), ‖F n k‖ ≤ ∫ k in Set.Ioi (0 : ℝ),
        Real.exp (-r / 2) ^ (n + 1) * (k ^ (d - 1) * Real.exp (-(1 / 2 : ℝ) * k)) := by
      refine setIntegral_mono_on (hF_int n).norm (hI0_int.const_mul _) measurableSet_Ioi
        fun k (hk : 0 < k) ↦ ?_
      have hhalf : (k + r) / 2 ≤ √(k ^ 2 + r ^ 2) := by
        linarith [le_sqrt_add_sq (a := k) hr.le, le_sqrt_sq_add (b := r) hk.le]
      have hexp_bound : Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))) ≤
          Real.exp (-r / 2) ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * k) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 1 * (k / 2) ≤ (n + 1 : ℝ) * (k / 2) :=
          mul_le_mul_of_nonneg_right hn1 (by positivity)
        have h2 : ((n + 1 : ℕ) : ℝ) * (-r / 2) = -((n + 1 : ℝ) * (r / 2)) := by push_cast; ring
        linarith [mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ n + 1)]
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_neg, norm_div, Real.norm_eq_abs, abs_pow, hs_abs, one_pow,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1),
        Real.norm_of_nonneg (pow_nonneg hk.le _), Real.norm_of_nonneg (Real.exp_pos _).le]
      have hinv_le : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
      calc (1 / (n + 1 : ℝ)) * (k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))))
          ≤ 1 * (k ^ (d - 1) * (Real.exp (-r / 2) ^ (n + 1) * Real.exp (-(1 / 2 : ℝ) * k))) := by
            gcongr
        _ = Real.exp (-r / 2) ^ (n + 1) * (k ^ (d - 1) * Real.exp (-(1 / 2 : ℝ) * k)) := by ring
    exact hmono.trans_eq (by rw [integral_const_mul, mul_comm])
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have hcongr : ∫ k in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n k =
      ∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + r ^ 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    have habs : |s * Real.exp (-√(k ^ 2 + r ^ 2))| < 1 := by
      rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith [le_sqrt_add_sq (a := k) hr.le]
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg.mul_left (k ^ (d - 1))
    rw [neg_neg] at hlog
    refine (hlog.congr_fun fun n ↦ ?_).tsum_eq
    change F n k = k ^ (d - 1) * -((s * Real.exp (-√(k ^ 2 + r ^ 2))) ^ (n + 1) / (n + 1 : ℝ))
    dsimp only [F]
    conv_rhs => rw [mul_pow, ← Real.exp_nat_mul]
    rw [show ((n + 1 : ℕ) : ℝ) * -√(k ^ 2 + r ^ 2) = -((n + 1 : ℝ) * √(k ^ 2 + r ^ 2)) by
      push_cast; ring]
    ring
  rw [hcongr] at hsum
  have hsum_scaled := hsum.mul_left ((s / β ^ (d + 1)) * omegaD d)
  rw [freeEnergyThermalRadial_apply, ← hsum_scaled.tsum_eq, freeEnergyOfScaling_apply,
    cBessel_apply, omegaD_apply]
  have hchi_pos : 0 < chiReal (d + 1 : ℕ) := chiReal_pos (by exact_mod_cast (by omega : 1 < d + 1))
  have hG_pos : 0 < Real.Gamma (d / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_half_pos : 0 < π ^ (d / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have hr_pow : r ^ d / r ^ ((d - 1 : ℝ) / 2) = r ^ (((d + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_sub hr]; congr 1; push_cast; ring
  have hpi_pow : (π ^ (d / 2 : ℝ))⁻¹ / √π = π ^ (-((d + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le,
      ← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
    congr 1; push_cast; ring
  have htwo_pow : (2 : ℝ) ^ ((d - 1 : ℝ) / 2) / (2 : ℝ) ^ (d - 1) =
      ((2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 2) / 2))⁻¹ := by
    rw [← Real.rpow_natCast 2 (d - 1), show ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 by
      rw [Nat.cast_sub hd, Nat.cast_one], ← Real.rpow_sub two_pos, ← Real.rpow_neg zero_le_two]
    congr 1; push_cast; ring
  have hterm_eq : ∀ n : ℕ,
      (s / β ^ (d + 1)) * (Real.Gamma (d / 2 : ℝ) * (2 : ℝ) ^ (d - 1) * π ^ (d / 2 : ℝ))⁻¹ *
          ∫ k in Set.Ioi (0 : ℝ), F n k =
        (-(chiReal (d + 1 : ℕ) / β ^ (d + 1)) *
          ((r ^ (((d + 1 : ℕ) : ℝ) / 2) * π ^ (-(((d + 1 : ℕ) : ℝ)) / 2)) /
            ((2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 2) / 2) * chiReal (d + 1 : ℕ)))) *
          ((s ^ (n + 2) / ((n + 1 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2))) *
            Real.besselK (((d + 1 : ℕ) : ℝ) / 2) ((n + 1 : ℝ) * r)) := by
    intro n
    have hF_n : ∫ k in Set.Ioi (0 : ℝ), F n k = -(s ^ (n + 1) / (n + 1 : ℝ)) *
        ∫ k in Set.Ioi (0 : ℝ), k ^ (d - 1) * Real.exp (-((n + 1 : ℝ) * √(k ^ 2 + r ^ 2))) := by
      dsimp [F]; rw [integral_const_mul]
    rw [hF_n, hF_eval n, Real.mul_rpow (by positivity) hr.le]
    have hn_combine : (n + 1 : ℝ) * (n + 1 : ℝ) ^ ((d - 1 : ℝ) / 2) =
        (n + 1 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n + 1 : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]; congr 1; push_cast; ring
    have hs_combine : s * s ^ (n + 1) = s ^ (n + 2) := by ring
    have hsqrt_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hr_pow_ne : r ^ ((d - 1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hn_pow_ne : (n + 1 : ℝ) ^ ((d - 1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have htwo_ne : (2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    calc _ = -(1 / β ^ (d + 1)) * (r ^ d / r ^ ((d - 1 : ℝ) / 2)) *
            ((π ^ (d / 2 : ℝ))⁻¹ / √π) * ((2 : ℝ) ^ ((d - 1 : ℝ) / 2) / (2 : ℝ) ^ (d - 1)) *
            ((s * s ^ (n + 1)) / ((n + 1 : ℝ) * (n + 1 : ℝ) ^ ((d - 1 : ℝ) / 2)) *
              Real.besselK ((d + 1 : ℝ) / 2) ((n + 1 : ℝ) * r)) := by
          field_simp [hG_pos.ne', hpi_half_pos.ne', hsqrt_ne, hr_pow_ne, hn_pow_ne]
      _ = -(1 / β ^ (d + 1)) * r ^ (((d + 1 : ℕ) : ℝ) / 2) *
            π ^ (-(((d + 1 : ℕ) : ℝ)) / 2) * ((2 : ℝ) ^ ((((d + 1 : ℕ) : ℝ) - 2) / 2))⁻¹ *
            ((s ^ (n + 2) / ((n + 1 : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2))) *
              Real.besselK (((d + 1 : ℕ) : ℝ) / 2) ((n + 1 : ℝ) * r)) := by
          rw [hr_pow, hpi_pow, htwo_pow, hs_combine, hn_combine]; push_cast; rfl
      _ = _ := by field_simp [hchi_pos.ne', htwo_ne]
  simp_rw [hterm_eq, tsum_mul_left]; dsimp only [r]; push_cast; ring

/-! ### UV limit, dimensional recursion, and thermodynamic c-theorem monotonicity -/

/-- UV central-charge normalization for a free massive boson (`s = 1`) or fermion (`s = -1`) in
`D` spacetime dimensions: `1` for bosons and `1 - 2^(1 - D)` for fermions (Section IV.B,
eq. `cUV`). -/
noncomputable def cFreeUV (D : ℕ) (s : ℝ) : ℝ :=
  if s = 1 then 1 else if s = -1 then 1 - (2 : ℝ)⁻¹ ^ (D - 1) else 0

@[simp]
theorem cFreeUV_apply (D : ℕ) (s : ℝ) :
    cFreeUV D s = if s = 1 then 1 else if s = -1 then 1 - (2 : ℝ)⁻¹ ^ (D - 1) else 0 := by
  rw [cFreeUV]

theorem cFreeUV_one (D : ℕ) : cFreeUV D 1 = 1 := by simp

theorem cFreeUV_neg_one (D : ℕ) : cFreeUV D (-1) = 1 - (2 : ℝ)⁻¹ ^ (D - 1) := by
  simp [show (-1 : ℝ) ≠ 1 by norm_num]

private lemma rpow_mul_besselK_le {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    x ^ ν * Real.besselK ν x ≤ (2 : ℝ) ^ (ν - 1) * Real.Gamma ν := by
  let g : ℝ → ℝ := fun t ↦ t ^ ν * Real.besselK ν t
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-t ^ ν * Real.besselK (ν - 1) t) t :=
    fun t ht ↦ hasDerivAt_rpow_mul_besselK ν ht
  have hanti : AntitoneOn g (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro t ht; rw [(hderiv t ht).deriv]
      linarith [mul_pos (Real.rpow_pos_of_pos ht ν) (Real.besselK_pos (ν - 1) ht)]
  refine ge_of_tendsto (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν) ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact hanti hy.1 hx hy.2.le

/-- UV limit `lim_{r → 0^+} c(r) = c_uv` for `D ≥ 2` and `s = ±1` (Section IV.B, eq. `cUV`). -/
theorem tendsto_cBessel_uv {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Tendsto (cBessel D s) (𝓝[>] 0) (𝓝 (cFreeUV D s)) := by
  have hD_gt1 : (1 : ℝ) < D := by exact_mod_cast (by omega : 1 < D)
  have hν_pos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  have hchi_pos : 0 < chiReal D := chiReal_pos hD_gt1
  have hzeta_pos : 0 < (riemannZeta (D : ℂ)).re := re_riemannZeta_pos hD_gt1
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let L : ℝ := (2 : ℝ) ^ ((D : ℝ) / 2 - 1) * Real.Gamma (D / 2 : ℝ)
  let f : ℝ → ℕ → ℝ := fun r n ↦ (s ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ)) *
    (((n + 1 : ℝ) * r) ^ (D / 2 : ℝ) * Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r))
  let g : ℕ → ℝ := fun n ↦ (s ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ)) * L
  let bound : ℕ → ℝ := fun n ↦ L / (n + 1 : ℝ) ^ (D : ℝ)
  have hbound_sum : Summable bound := by
    have hb : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (D : ℝ) := by
      simpa [one_div] using Real.summable_nat_rpow_inv.mpr hD_gt1
    exact (((summable_nat_add_iff 1).2 hb).mul_left L).congr fun n ↦ by
      dsimp [bound]; push_cast; ring
  have hlim_n : ∀ n : ℕ, Tendsto (f · n) (𝓝[>] 0) (𝓝 (g n)) := fun n ↦ by
    have hmul : Tendsto (fun r : ℝ ↦ (n + 1 : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_const_mul (n + 1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_pos (by positivity) hr⟩
    exact ((Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν_pos).comp hmul).const_mul
      (s ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ))
  have hbound_ev : ∀ᶠ r in 𝓝[>] 0, ∀ n : ℕ, ‖f r n‖ ≤ bound n := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) n
    have hnr : 0 < (n + 1 : ℝ) * r := mul_pos (by positivity) hr
    have hk_le := rpow_mul_besselK_le hν_pos hnr
    have hk_pos := mul_pos (Real.rpow_pos_of_pos hnr (D / 2 : ℝ)) (Real.besselK_pos (D / 2 : ℝ) hnr)
    dsimp only [f, bound]
    rw [norm_mul, norm_div, Real.norm_eq_abs, abs_pow, hs_abs, one_pow,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le,
      Real.norm_of_nonneg hk_pos.le]
    calc (1 / (n + 1 : ℝ) ^ (D : ℝ)) * _ ≤ (1 / (n + 1 : ℝ) ^ (D : ℝ)) * L := by gcongr
      _ = L / (n + 1 : ℝ) ^ (D : ℝ) := by ring
  let P : ℝ := π ^ (-(D : ℝ) / 2) / (2 ^ (((D : ℝ) - 2) / 2) * chiReal D)
  have hscaled := (tendsto_tsum_of_dominated_convergence hbound_sum hlim_n hbound_ev).const_mul P
  have hsum_val : P * ∑' n : ℕ, g n = cFreeUV D s := by
    have hg_eq : (∑' n : ℕ, g n) = L * ∑' n : ℕ, s ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ) := by
      dsimp only [g]; simp_rw [mul_comm _ L]; rw [tsum_mul_left]
    have hPL : P * L = (riemannZeta (D : ℂ)).re⁻¹ := by
      dsimp only [P, L]; rw [chiReal_apply,
        show (2 : ℝ) ^ ((D : ℝ) / 2 - 1) = (2 : ℝ) ^ (((D : ℝ) - 2) / 2) by congr 1; ring]
      push_cast
      field_simp [(Real.Gamma_pos_of_pos hν_pos).ne',
        (Real.rpow_pos_of_pos Real.pi_pos (-(D : ℝ) / 2)).ne',
        (Real.rpow_pos_of_pos two_pos (((D : ℝ) - 2) / 2)).ne', hzeta_pos.ne']
    rw [hg_eq, ← mul_assoc, hPL]
    rcases hs with rfl | rfl
    · have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ))
          (riemannZeta (D : ℂ)).re :=
        (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hD_gt1).congr_fun fun n ↦ by
          rw [one_pow, one_div, Real.rpow_neg (by positivity)]
      rw [hz.tsum_eq, inv_mul_cancel₀ hzeta_pos.ne', cFreeUV_one]
    · have hre : 1 < (D : ℂ).re := by simpa using hD_gt1
      have hL := TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hre
      have hL_summable : LSeriesSummable (fun n ↦ (-1 : ℂ) ^ (n + 1)) (D : ℂ) := by
        rw [LSeriesSummable, summable_norm_iff.symm]
        have hb : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (D : ℝ) := by
          simpa [one_div] using Real.summable_nat_rpow_inv.mpr hD_gt1
        refine hb.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [LSeries.term_of_ne_zero hn0, norm_div, norm_pow, norm_neg, norm_one, one_pow,
            show (n : ℂ) = ((n : ℝ) : ℂ) by rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
            Complex.natCast_re]
      have hL_tsum : LSeries (fun n ↦ (-1 : ℂ) ^ (n + 1)) (D : ℂ) =
          ∑' n : ℕ, (-1 : ℂ) ^ (n + 2) / (n + 1 : ℂ) ^ (D : ℂ) := by
        rw [LSeries, hL_summable.tsum_eq_zero_add, LSeries.term_zero, zero_add]
        exact tsum_congr fun n ↦ by
          rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]; push_cast; rfl
      rw [hL_tsum] at hL
      have hreal_tsum : ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ) =
          (((1 : ℂ) - 2 ^ (1 - (D : ℂ))) * riemannZeta (D : ℂ)).re := by
        have hterm : ∀ n : ℕ, (-1 : ℂ) ^ (n + 2) / (n + 1 : ℂ) ^ (D : ℂ) =
            (((-1 : ℝ) ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ) : ℝ) : ℂ) := fun n ↦ by
          rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
            Complex.ofReal_cpow (by positivity)]
          push_cast; rfl
        simp_rw [hterm] at hL
        rw [← Complex.ofReal_tsum] at hL
        simpa [Complex.ofReal_re] using congrArg Complex.re hL
      have hcp : (2 : ℂ) ^ (1 - (D : ℂ)) = (((2 : ℝ) ^ (1 - (D : ℝ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow zero_le_two]; push_cast; rfl
      have h2_re : ((1 : ℂ) - 2 ^ (1 - (D : ℂ))).re = 1 - (2 : ℝ)⁻¹ ^ (D - 1) := by
        rw [Complex.sub_re, Complex.one_re, hcp, Complex.ofReal_re,
          show (1 : ℝ) - D = -((D - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]; ring,
          Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      have h2_im : ((1 : ℂ) - 2 ^ (1 - (D : ℂ))).im = 0 := by
        rw [Complex.sub_im, Complex.one_im, hcp, Complex.ofReal_im, sub_zero]
      rw [hreal_tsum, Complex.mul_re, h2_re, h2_im, zero_mul, sub_zero,
        mul_left_comm, inv_mul_cancel₀ hzeta_pos.ne', mul_one, cFreeUV_neg_one]
  rw [hsum_val] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [cBessel_apply]; dsimp only [P, f]
  have hr_pull : ∑' n : ℕ, (s ^ (n + 2) / (n + 1 : ℝ) ^ (D : ℝ)) *
        (((n + 1 : ℝ) * r) ^ (D / 2 : ℝ) * Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r)) =
      r ^ (D / 2 : ℝ) * ∑' n : ℕ,
        (s ^ (n + 2) / (n + 1 : ℝ) ^ (D / 2 : ℝ)) * Real.besselK (D / 2 : ℝ) ((n + 1 : ℝ) * r) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [Real.mul_rpow (by positivity) hr.le,
      show (n + 1 : ℝ) ^ (D : ℝ) = (n + 1 : ℝ) ^ (D / 2 : ℝ) * (n + 1 : ℝ) ^ (D / 2 : ℝ) by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n + 1)]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n + 1) (D / 2 : ℝ)).ne']
  rw [hr_pull, ← mul_assoc, div_mul_eq_mul_div, mul_comm (π ^ (-(D : ℝ) / 2)) (r ^ (D / 2 : ℝ))]

private lemma hasDerivAt_rpow_mul_cBessel_sum {ν : ℝ} (hν : 0 ≤ ν) {s r : ℝ} (hs : |s| ≤ 1)
    (hr : 0 < r) :
    HasDerivAt
      (fun y : ℝ ↦ y ^ ν * ∑' n : ℕ,
        (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * Real.besselK ν ((n + 1 : ℝ) * y))
      (-r ^ ν * ∑' n : ℕ,
        (s ^ (n + 2) / ((n + 1 : ℝ) ^ (ν - 1))) * Real.besselK (ν - 1) ((n + 1 : ℝ) * r))
      r := by
  let t : Set ℝ := Set.Ioo (r / 2) (2 * r)
  let g : ℕ → ℝ → ℝ := fun n y ↦
    (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * (y ^ ν * Real.besselK ν ((n + 1 : ℝ) * y))
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    -(s ^ (n + 2) / ((n + 1 : ℝ) ^ (ν - 1))) * (y ^ ν * Real.besselK (ν - 1) ((n + 1 : ℝ) * y))
  let u : ℕ → ℝ := fun n ↦
    (2 * r) ^ ν * ((1 ^ (n + 2) / ((n + 1 : ℝ) ^ (ν - 1))) *
      Real.besselK (ν - 1) ((n + 1 : ℝ) * (r / 2)))
  have hu : Summable u :=
    (summable_cBessel_term_of_order (ν - 1) (ν - 1) (by norm_num : |(1 : ℝ)| ≤ 1)
      (half_pos hr)).mul_left ((2 * r) ^ ν)
  have hg : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have hy_pos : 0 < y := (half_pos hr).trans hy.1
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hny_pos : 0 < (n + 1 : ℝ) * y := mul_pos hn_pos hy_pos
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ ν) (ν * y ^ (ν - 1)) y :=
      ((hasDerivAt_id' y).rpow_const (Or.inl hy_pos.ne')).congr_deriv (by ring)
    have hK_arg : HasDerivAt (fun z : ℝ ↦ (n + 1 : ℝ) * z) (n + 1 : ℝ) y := by
      simpa using (hasDerivAt_id' y).const_mul (n + 1 : ℝ)
    have hK0 : HasDerivAt (Real.besselK ν)
        (-(ν / ((n + 1 : ℝ) * y) * Real.besselK ν ((n + 1 : ℝ) * y)) -
          Real.besselK (ν - 1) ((n + 1 : ℝ) * y)) ((n + 1 : ℝ) * y) :=
      (Real.hasDerivAt_besselK ν hny_pos).congr_deriv
        (by linear_combination -(Real.besselK_add_one_sub_besselK_sub_one ν hny_pos) / 2)
    have hK : HasDerivAt (fun z : ℝ ↦ Real.besselK ν ((n + 1 : ℝ) * z))
        ((-(ν / ((n + 1 : ℝ) * y) * Real.besselK ν ((n + 1 : ℝ) * y)) -
          Real.besselK (ν - 1) ((n + 1 : ℝ) * y)) * (n + 1 : ℝ)) y :=
      hK0.comp y hK_arg
    have hprod := (hpow.mul hK).const_mul (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν))
    refine hprod.congr_deriv ?_
    have hypow : y ^ (ν - 1) = y ^ ν / y := by rw [Real.rpow_sub hy_pos, Real.rpow_one]
    have hnpow : (n + 1 : ℝ) ^ (ν - 1) = (n + 1 : ℝ) ^ ν / (n + 1 : ℝ) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    have hnp_ne : (n + 1 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    dsimp only [g']
    rw [hypow, hnpow]
    field_simp [hy_pos.ne', hn_pos.ne', hnp_ne]
    ring
  have hg' : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hy_pos : 0 < y := (half_pos hr).trans hy.1
    have hnr2_pos : 0 < (n + 1 : ℝ) * (r / 2) := mul_pos (by positivity) (half_pos hr)
    have hK_le : Real.besselK (ν - 1) ((n + 1 : ℝ) * y) ≤
        Real.besselK (ν - 1) ((n + 1 : ℝ) * (r / 2)) :=
      Real.besselK_anti_right (ν - 1) hnr2_pos (by nlinarith [hy.1])
    have hK_pos : 0 < Real.besselK (ν - 1) ((n + 1 : ℝ) * y) :=
      Real.besselK_pos (ν - 1) (mul_pos (by positivity) hy_pos)
    have hy_le : y ^ ν ≤ (2 * r) ^ ν := Real.rpow_le_rpow hy_pos.le hy.2.le hν
    have hs_pow : |s ^ (n + 2)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg s) hs
    dsimp only [g', u]
    rw [norm_mul, norm_neg, norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le,
      norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hy_pos _).le,
      Real.norm_of_nonneg hK_pos.le, one_pow]
    calc (|s ^ (n + 2)| / (n + 1 : ℝ) ^ (ν - 1)) * (y ^ ν * Real.besselK (ν - 1) ((n + 1 : ℝ) * y))
        ≤ (1 / (n + 1 : ℝ) ^ (ν - 1)) *
            ((2 * r) ^ ν * Real.besselK (ν - 1) ((n + 1 : ℝ) * (r / 2))) := by
          gcongr
      _ = (2 * r) ^ ν *
            (1 / (n + 1 : ℝ) ^ (ν - 1) * Real.besselK (ν - 1) ((n + 1 : ℝ) * (r / 2))) := by
          ring
  have hr_mem : r ∈ t := ⟨by linarith, by linarith⟩
  have hg0 : Summable fun n : ℕ ↦ g n r := by
    refine ((summable_cBessel_term_of_order ν ν hs hr).mul_left (r ^ ν)).congr fun n ↦ ?_
    dsimp only [g]
    ring
  have hmain := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (r / 2) (2 * r)).isPreconnected hg hg' hr_mem hg0 hr_mem
  have heq : (fun y : ℝ ↦ ∑' n : ℕ, g n y) =ᶠ[𝓝 r]
      fun y : ℝ ↦ y ^ ν * ∑' n : ℕ,
        (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * Real.besselK ν ((n + 1 : ℝ) * y) := by
    filter_upwards [Ioo_mem_nhds hr_mem.1 hr_mem.2] with y _
    dsimp only [g]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  have hderiv_val : (∑' n : ℕ, g' n r) = -r ^ ν * ∑' n : ℕ,
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ (ν - 1))) * Real.besselK (ν - 1) ((n + 1 : ℝ) * r) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [g']
    ring
  rw [hderiv_val] at hmain
  exact hmain.congr_of_eventuallyEq heq.symm

/-- Dimensional recursion derivative for `cBessel` valid for all `D ≥ 2`, `|s| ≤ 1`, and
`r > 0`: `∂_r c_{D+2}(r) = -(χ(D) / (2 π χ(D+2))) * r * c_D(r)`. -/
theorem hasDerivAt_cBessel_add_two {D : ℕ} (hD : 2 ≤ D) {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    HasDerivAt (cBessel (D + 2) s)
      (-(chiReal D / (2 * π * chiReal (D + 2))) * r * cBessel D s r) r := by
  let ν : ℝ := ((D + 2 : ℕ) : ℝ) / 2
  let C : ℝ := π ^ (-((D + 2 : ℕ) : ℝ) / 2) / (2 ^ ((((D + 2 : ℕ) : ℝ) - 2) / 2) * chiReal (D + 2))
  have hbase := (hasDerivAt_rpow_mul_cBessel_sum (ν := ν) (by positivity) hs hr).const_mul C
  have hfun : (fun y : ℝ ↦ C * (y ^ ν * ∑' n : ℕ,
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * Real.besselK ν ((n + 1 : ℝ) * y))) =
      cBessel (D + 2) s := by
    ext y; rw [cBessel_apply]; dsimp only [C, ν]
    push_cast
    set S := ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ (((D : ℝ) + 2) / 2))) *
      Real.besselK (((D : ℝ) + 2) / 2) ((n + 1 : ℝ) * y)
    ring
  rw [hfun] at hbase
  refine hbase.congr_deriv ?_
  rw [cBessel_apply]
  have hchiD : chiReal D ≠ 0 := (chiReal_pos (by exact_mod_cast (by omega : 1 < D))).ne'
  have hchiD2 : chiReal (D + 2) ≠ 0 :=
    (chiReal_pos (by exact_mod_cast (by omega : 1 < D + 2))).ne'
  have hν1 : ν - 1 = (D : ℝ) / 2 := by dsimp [ν]; push_cast; ring
  have hr_split : r ^ ν = r * r ^ (D / 2 : ℝ) := by
    rw [show ν = 1 + (D : ℝ) / 2 by dsimp [ν]; push_cast; ring, Real.rpow_add hr, Real.rpow_one]
  have hpi_split : π ^ (-((D + 2 : ℕ) : ℝ) / 2) = π ^ (-(D : ℝ) / 2) * π⁻¹ := by
    rw [show -((D + 2 : ℕ) : ℝ) / 2 = -(D : ℝ) / 2 + (-1 : ℝ) by push_cast; ring,
      Real.rpow_add Real.pi_pos, Real.rpow_neg_one]
  have h2_split : (2 : ℝ) ^ ((((D + 2 : ℕ) : ℝ) - 2) / 2) =
      2 * (2 : ℝ) ^ (((D : ℝ) - 2) / 2) := by
    rw [show (((D + 2 : ℕ) : ℝ) - 2) / 2 = 1 + (((D : ℝ) - 2) / 2) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_one]
  dsimp only [C]
  rw [hν1, hr_split, hpi_split, h2_split]
  field_simp [hchiD, hchiD2, Real.pi_ne_zero,
    (Real.rpow_pos_of_pos two_pos (((D : ℝ) - 2) / 2)).ne']

/-- Exact radial derivative in `D = 2` (Section IV.B, eq. `dcr`):
`c_2'(r) = -(r / Re(ζ(2))) * ∑_{n=1}^∞ s^{n+1} K_0(n r)` for `|s| ≤ 1` and `r > 0`. -/
theorem hasDerivAt_cBessel_two {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    HasDerivAt (cBessel 2 s)
      (-(r / (riemannZeta 2).re) * ∑' n : ℕ, s ^ (n + 2) * Real.besselK 0 ((n + 1 : ℝ) * r))
      r := by
  let C : ℝ := π ^ (-(2 : ℝ) / 2) / (2 ^ (((2 : ℝ) - 2) / 2) * chiReal 2)
  have hbase := (hasDerivAt_rpow_mul_cBessel_sum (ν := 1) zero_le_one hs hr).const_mul C
  have hfun : (fun y : ℝ ↦ C * (y ^ (1 : ℝ) * ∑' n : ℕ,
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ (1 : ℝ))) * Real.besselK 1 ((n + 1 : ℝ) * y))) =
      cBessel 2 s := by
    ext y; rw [cBessel_apply]; dsimp only [C]; norm_num
    set S := ∑' n : ℕ, (s ^ (n + 2) / (n + 1 : ℝ)) * Real.besselK 1 ((n + 1 : ℝ) * y)
    ring
  rw [hfun] at hbase
  refine hbase.congr_deriv ?_
  have hchi2 : chiReal 2 = π⁻¹ * (riemannZeta 2).re := by
    rw [chiReal_apply, show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one,
      show (riemannZeta ((2 : ℝ) : ℂ)).re = (riemannZeta 2).re by norm_cast, mul_one]
  have hz_ne : (riemannZeta 2).re ≠ 0 := (re_riemannZeta_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hterm : ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ ((1 : ℝ) - 1))) *
      Real.besselK ((1 : ℝ) - 1) ((n + 1 : ℝ) * r) =
      ∑' n : ℕ, s ^ (n + 2) * Real.besselK 0 ((n + 1 : ℝ) * r) := by simp [sub_self]
  dsimp only [C]
  rw [hchi2, show (2 : ℝ) ^ (((2 : ℝ) - 2) / 2) = 1 by norm_num,
    show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one, hterm, Real.rpow_one]
  field_simp [Real.pi_ne_zero, hz_ne]

/-- Differentiability of `cBessel D s` on `(0, ∞)` for `D ≥ 2` and `|s| ≤ 1`. -/
theorem differentiableAt_cBessel {D : ℕ} (hD : 2 ≤ D) {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    DifferentiableAt ℝ (cBessel D s) r := by
  let ν : ℝ := (D : ℝ) / 2
  let C : ℝ := π ^ (-(D : ℝ) / 2) / (2 ^ (((D : ℝ) - 2) / 2) * chiReal D)
  have hbase := (hasDerivAt_rpow_mul_cBessel_sum (ν := ν) (by positivity) hs hr).const_mul C
  have hfun : (fun y : ℝ ↦ C * (y ^ ν * ∑' n : ℕ,
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ ν)) * Real.besselK ν ((n + 1 : ℝ) * y))) = cBessel D s := by
    ext y; rw [cBessel_apply]; dsimp only [C, ν]
    set S := ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ ((D : ℝ) / 2))) *
      Real.besselK ((D : ℝ) / 2) ((n + 1 : ℝ) * y)
    ring
  rw [hfun] at hbase
  exact hbase.differentiableAt

/-- Thermodynamic c-theorem monotonicity (Section III.B eq. `ctheoremeq`, line 545):
for all `D ≥ 2`, `s = ±1`, and `r > 0`, `c'(r) < 0`. -/
theorem deriv_cBessel_neg {D : ℕ} (hD : 2 ≤ D) {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) :
    deriv (cBessel D s) r < 0 := by
  let d : ℕ := D - 1
  have hd : 1 ≤ d := by omega
  have hd1 : d + 1 = D := by omega
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hchi_pos : 0 < chiReal D := chiReal_pos (by exact_mod_cast (by omega : 1 < D))
  have homega_pos : 0 < omegaD d := omegaD_pos hd
  let G : ℝ → ℝ → ℝ := fun y k ↦ k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + y ^ 2)))
  let G' : ℝ → ℝ → ℝ := fun y k ↦ s * y * k ^ (d - 1) * Real.exp (-√(k ^ 2 + y ^ 2)) /
    (√(k ^ 2 + y ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + y ^ 2))))
  let bound : ℝ → ℝ := fun k ↦ (1 - Real.exp (-r / 2))⁻¹ * (k ^ (d - 1) * Real.exp (-1 * k))
  have hden_pos : 0 < 1 - Real.exp (-r / 2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hG_meas : ∀ y ∈ Set.Ioi (r / 2),
      AEStronglyMeasurable (G y) (volume.restrict (Set.Ioi (0 : ℝ))) := fun y hy ↦ by
    have hy_pos : 0 < y := (half_pos hr).trans hy
    have hcont : Continuous (G y) := (continuous_pow (d - 1)).mul (Continuous.log (by fun_prop)
      fun k ↦ by
        have hsq := le_sqrt_add_sq (a := k) hy_pos.le
        have habs : |s * Real.exp (-√(k ^ 2 + y ^ 2))| < 1 := by
          rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
          linarith
        linarith [le_abs_self (s * Real.exp (-√(k ^ 2 + y ^ 2)))])
    exact hcont.aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' r) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : Continuous (G' r) := Continuous.div (by fun_prop) (by fun_prop) fun k ↦ by
      have hsq_pos : 0 < √(k ^ 2 + r ^ 2) := hr.trans_le (le_sqrt_add_sq (a := k) hr.le)
      have habs : |s * Real.exp (-√(k ^ 2 + r ^ 2))| < 1 := by
        rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        linarith [le_sqrt_add_sq (a := k) hr.le]
      exact (mul_pos hsq_pos (by linarith [le_abs_self (s * Real.exp (-√(k ^ 2 + r ^ 2)))])).ne'
    exact hcont.aestronglyMeasurable
  have hG_int : Integrable (G r) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_freeEnergyThermalRadial d hs_abs.le hr one_pos).congr_fun
      (fun k _ ↦ by simp [G]) measurableSet_Ioi
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_pow_mul_exp_neg_mul (d - 1) zero_lt_one).const_mul (1 - Real.exp (-r / 2))⁻¹
  have hG'_bound : ∀ y ∈ Set.Ioi (r / 2), ∀ k ∈ Set.Ioi (0 : ℝ), ‖G' y k‖ ≤ bound k := by
    intro y (hy : r / 2 < y) k (hk : 0 < k)
    have hy_pos : 0 < y := (half_pos hr).trans hy
    have hy_sq := le_sqrt_add_sq (a := k) hy_pos.le
    have hk_sq := le_sqrt_sq_add (b := y) hk.le
    have hsqrt_pos : 0 < √(k ^ 2 + y ^ 2) := hy_pos.trans_le hy_sq
    have hden_ge : 1 - Real.exp (-r / 2) ≤ 1 - s * Real.exp (-√(k ^ 2 + y ^ 2)) := by
      have hexp : Real.exp (-√(k ^ 2 + y ^ 2)) ≤ Real.exp (-r / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have habs : |s * Real.exp (-√(k ^ 2 + y ^ 2))| = Real.exp (-√(k ^ 2 + y ^ 2)) := by
        rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      linarith [le_abs_self (s * Real.exp (-√(k ^ 2 + y ^ 2)))]
    have hden_y : 0 < 1 - s * Real.exp (-√(k ^ 2 + y ^ 2)) := hden_pos.trans_le hden_ge
    dsimp only [G', bound]
    rw [norm_div, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs s, hs_abs, one_mul,
      Real.norm_of_nonneg hy_pos.le, Real.norm_of_nonneg (pow_nonneg hk.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (mul_nonneg hsqrt_pos.le hden_y.le)]
    calc y * k ^ (d - 1) * Real.exp (-√(k ^ 2 + y ^ 2)) /
          (√(k ^ 2 + y ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + y ^ 2))))
        = (y / √(k ^ 2 + y ^ 2)) * (1 - s * Real.exp (-√(k ^ 2 + y ^ 2)))⁻¹ *
            (k ^ (d - 1) * Real.exp (-√(k ^ 2 + y ^ 2))) := by
          field_simp [hsqrt_pos.ne', hden_y.ne']
      _ ≤ 1 * (1 - Real.exp (-r / 2))⁻¹ * (k ^ (d - 1) * Real.exp (-1 * k)) := by
          gcongr
          · exact (div_le_one hsqrt_pos).mpr hy_sq
          · linarith
      _ = (1 - Real.exp (-r / 2))⁻¹ * (k ^ (d - 1) * Real.exp (-1 * k)) := by ring
  have hG_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.Ioi (r / 2))
    (F := G) (F' := G') (bound := bound) (Ioi_mem_nhds (half_lt_self hr))
    (eventually_of_mem (Ioi_mem_nhds (half_lt_self hr)) hG_meas)
    hG_int hG'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk y hy
      exact hG'_bound y hy k hk)
    hbound_int ?_).2
  · have hc_eq : cBessel D s =ᶠ[𝓝 r]
        fun y : ℝ ↦ -(s * omegaD d / chiReal D) * ∫ k in Set.Ioi (0 : ℝ), G y k := by
      filter_upwards [eventually_gt_nhds hr] with y (hy : 0 < y)
      have hfe := freeEnergyThermalRadial_eq_cBessel hd hs hy one_pos
      rw [freeEnergyThermalRadial_apply, freeEnergyOfScaling_apply, hd1] at hfe
      simp only [mul_one, one_pow, div_one] at hfe
      have hfe' : s * omegaD d * ∫ k in Set.Ioi (0 : ℝ), G y k = -chiReal D * cBessel D s y := hfe
      field_simp [hchi_pos.ne']; linarith
    rw [((hG_deriv.const_mul (-(s * omegaD d / chiReal D))).congr_of_eventuallyEq hc_eq).deriv]
    let h : ℝ → ℝ := fun k ↦ r * k ^ (d - 1) * Real.exp (-√(k ^ 2 + r ^ 2)) /
      (√(k ^ 2 + r ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + r ^ 2))))
    have hG'_pull : ∫ k in Set.Ioi (0 : ℝ), G' r k = s * ∫ k in Set.Ioi (0 : ℝ), h k := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      dsimp only [G', h]; ring
    have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hG'_pull, show -(s * omegaD d / chiReal D) * (s * ∫ k in Set.Ioi (0 : ℝ), h k) =
        -(omegaD d / chiReal D) * ∫ k in Set.Ioi (0 : ℝ), h k by
      calc _ = -((s * s) * (omegaD d / chiReal D) * ∫ k in Set.Ioi (0 : ℝ), h k) := by ring
        _ = _ := by rw [hs_sq, one_mul]; ring]
    have hh_pos_on : ∀ k ∈ Set.Ioi (0 : ℝ), 0 < h k := fun k (hk : 0 < k) ↦ by
      have hsq_pos : 0 < √(k ^ 2 + r ^ 2) := hr.trans_le (le_sqrt_add_sq (a := k) hr.le)
      have habs : |s * Real.exp (-√(k ^ 2 + r ^ 2))| < 1 := by
        rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        linarith [le_sqrt_add_sq (a := k) hr.le]
      have hden : 0 < 1 - s * Real.exp (-√(k ^ 2 + r ^ 2)) := by
        linarith [le_abs_self (s * Real.exp (-√(k ^ 2 + r ^ 2)))]
      dsimp only [h]; exact div_pos (by positivity) (mul_pos hsq_pos hden)
    have hh_int : IntegrableOn h (Set.Ioi (0 : ℝ)) := by
      have hG'r : Integrable (G' r) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        hbound_int.mono' hG'_meas (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
          exact hG'_bound r (half_lt_self hr) k hk)
      have hh_eq : IntegrableOn (fun k ↦ s * G' r k) (Set.Ioi (0 : ℝ)) := hG'r.const_mul s
      refine hh_eq.congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
      dsimp only [G', h]
      calc s * (s * r * k ^ (d - 1) * Real.exp (-√(k ^ 2 + r ^ 2)) /
              (√(k ^ 2 + r ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + r ^ 2)))))
          = (s * s) * (r * k ^ (d - 1) * Real.exp (-√(k ^ 2 + r ^ 2)) /
              (√(k ^ 2 + r ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + r ^ 2))))) := by ring
        _ = r * k ^ (d - 1) * Real.exp (-√(k ^ 2 + r ^ 2)) /
              (√(k ^ 2 + r ^ 2) * (1 - s * Real.exp (-√(k ^ 2 + r ^ 2)))) := by
            rw [hs_sq, one_mul]
    have hh_int_pos : 0 < ∫ k in Set.Ioi (0 : ℝ), h k := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun k hk ↦ (hh_pos_on k hk).le)
        hh_int]
      have hsupp : Function.support h ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
        ext k; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
          and_iff_right_iff_imp]
        exact fun hk ↦ (hh_pos_on k hk).ne'
      rw [hsupp]; simp
    have hcoeff_pos : 0 < omegaD d / chiReal D := div_pos homega_pos hchi_pos
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _ y (hy : r / 2 < y)
    have hy_pos : 0 < y := (half_pos hr).trans hy
    have hsqrt_pos : 0 < √(k ^ 2 + y ^ 2) := hy_pos.trans_le (le_sqrt_add_sq (a := k) hy_pos.le)
    have hu : HasDerivAt (fun u : ℝ ↦ √(k ^ 2 + u ^ 2)) (y / √(k ^ 2 + y ^ 2)) y := by
      simpa only [add_comm] using hasDerivAt_sqrt_sq_add (k ^ 2) y (by positivity)
    have hexp : HasDerivAt (fun u : ℝ ↦ 1 - s * Real.exp (-√(k ^ 2 + u ^ 2)))
        (s * (y / √(k ^ 2 + y ^ 2)) * Real.exp (-√(k ^ 2 + y ^ 2))) y := by
      have h1 := (hu.fun_neg.exp.const_mul s).const_sub (1 : ℝ)
      refine h1.congr_deriv (by ring)
    have harg_pos : 0 < 1 - s * Real.exp (-√(k ^ 2 + y ^ 2)) := by
      have habs : |s * Real.exp (-√(k ^ 2 + y ^ 2))| < 1 := by
        rw [abs_mul, hs_abs, one_mul, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
        linarith [le_sqrt_add_sq (a := k) hy_pos.le]
      linarith [le_abs_self (s * Real.exp (-√(k ^ 2 + y ^ 2)))]
    refine ((hexp.log harg_pos.ne').const_mul (k ^ (d - 1))).congr_deriv ?_
    dsimp only [G']; field_simp [hsqrt_pos.ne', harg_pos.ne']

end Papers.arxiv_2404_02350

