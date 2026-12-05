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

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_02350.ThermalChannel

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_02350.NaiveCutoff
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Thermal-Channel Scaling Function and Vacuum Energy in `D = 3` (Section IV.B)

This module formalizes the `D = 3` (`d = 2`) thermal-channel results from Section IV.B of André
LeClair, *Thermodynamic formulation of vacuum energy density in flat spacetime and potential
implications for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024):

- The `D = 3` modified Bessel expansion `cBessel_three_eq` (eq. `3D1`) and the explicit
  half-integer reduction `besselK_three_halves_scaled` (eq. `K3asymp`).
- The exact polylogarithm formula `cBesselThreePolylog`, `cBessel_three_eq_polylog` (eq. `c3exact`),
  and its real series form `cBessel_three_eq_tsum`.
- The closed-form derivative `cBessel_three_hasDerivAt` and integral representation
  `cBessel_three_eq_integral` passing from `r = 0` via `tendsto_cBessel_uv`.
- The sharp small-`r` asymptotic expansions for bosons (`cBessel_three_boson_isBigO`) and
  fermions (`cBessel_three_fermion_isBigO`), repairing eq. `3D2`.
- The `D = 3` vacuum energy density `rhovac_three_eq` (eq. `rhovac3D`), Bose-Fermi symmetry
  `rhovac_three_bose_fermi_opposite`, sign comparison with the naive cutoff finite piece
  `rhovac_three_cutoff_opposite` (Remark line 946), and Dirichlet eta identities
  `dirichletEta_three_eq` and `dirichletEta_zero_val` (eq. `sumn1` at `s = -1`).

## Main declarations

* `cBessel_three_eq`, `besselK_three_halves_scaled`, `cBesselThreePolylog`,
  `cBesselThreePolylog_apply`, `cBessel_three_eq_tsum`, `cBessel_three_eq_polylog`.
* `cBessel_three_hasDerivAt`, `cBessel_three_eq_integral`.
* `cBessel_three_boson_isBigO`, `cBessel_three_fermion_isBigO`.
* `rhovac_three_eq`, `rhovac_three_bose_fermi_opposite`, `rhovac_three_cutoff_opposite`.
* `dirichletEta_three_eq`, `dirichletEta_zero_val`.

## Source correspondence

* `CCDefined.tex`, Section IV.B (lines 863–909, 946):
  eqs. `3D1`, `K3asymp`, `c3exact`, `c3asym`, `sumn1`, `3D2`, `rhovac3D`, and Remark line 946.

## Formalization Notes

In `arXiv:2404.02350v1` lines 882–901 (eqs. `c3asym`, `sumn2`, `3D2`), the author asserts that
there is no `r^2 log r` term for `D = 3` and assigns regularized value `log(1 - s) = 1/4`,
yielding `s r^2 / (8 ζ(3))` in eq. `3D2`. In fact, for bosons (`s = 1`) the exact expansion
retains `((1/2) r^2 log r - (1/4) r^2) / ζ(3)` (`cBessel_three_boson_isBigO`), while for
fermions (`s = -1`) the `r^2` coefficient is `-log 2 / (2 ζ(3))` (`cBessel_three_fermion_isBigO`).
In both cases the `r^3` coefficient `-s / (6 ζ(3))` and hence `ρ_vac = s m^3 / (12 π)`
(eq. `rhovac3D`) remain exact.
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### Bessel expansion and exact polylogarithm representation in `D = 3` -/

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hx zero_le_one (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- `D = 3` modified Bessel series for the scaling function `c(r)` (Section IV.B, eq. `3D1`). -/
theorem cBessel_three_eq (s r : ℝ) :
    cBessel 3 s r =
      √(2 / π) * (r ^ (3 / 2 : ℝ) / (riemannZeta 3).re) *
        ∑' n : ℕ, (s ^ (n + 2) / ((n + 1 : ℝ) ^ (3 / 2 : ℝ))) *
          Real.besselK (3 / 2) ((n + 1 : ℝ) * r) := by
  rw [cBessel_apply]
  simp only [Nat.cast_ofNat]
  rw [chiReal_three]
  have hz_ne : (riemannZeta 3).re ≠ 0 := (re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hpi_pow : π ^ (-(3 : ℝ) / 2) = (π * √π)⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -(1 + (1 / 2 : ℝ)) by norm_num,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have h2_pow : (2 : ℝ) ^ (((3 : ℝ) - 2) / 2) = √2 := by
    rw [show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hsqrt2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi_pow, h2_pow]; congr 1; rw [Real.sqrt_div zero_le_two]
  rw [show √2 * ((riemannZeta 3).re / (2 * π)) =
    √2 * ((riemannZeta 3).re / (√2 ^ 2 * π)) by rw [Real.sq_sqrt zero_le_two]]
  field_simp [hz_ne, Real.pi_ne_zero, hsqrt2_ne, hsqrtpi_ne]

/-- Scaled identity for the half-integer modified Bessel function `K_{3/2}((n + 1) r)` when
`r > 0` (Section IV.B, eq. `K3asymp`). -/
theorem besselK_three_halves_scaled {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Real.besselK (3 / 2) ((n + 1 : ℝ) * r) =
      √(π / 2) * Real.exp (-((n + 1 : ℝ) * r)) * r ^ (-(3 / 2 : ℝ)) *
        ((1 + (n + 1 : ℝ) * r) / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  rw [Real.besselK_three_halves (mul_pos hn_pos hr)]
  have hsqrt_div : √(π / (2 * ((n + 1 : ℝ) * r))) = √(π / 2) / (√(n + 1 : ℝ) * √r) := by
    rw [show π / (2 * ((n + 1 : ℝ) * r)) = (π / 2) / ((n + 1 : ℝ) * r) by
      field_simp [hn_pos.ne', hr.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le]
  rw [hsqrt_div, show r ^ (-(3 / 2 : ℝ)) = (r * √r)⁻¹ by
      rw [Real.rpow_neg hr.le, rpow_three_halves_eq hr.le],
    rpow_three_halves_eq hn_pos.le]
  have hsqr_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsqn_ne : √(n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hr.ne', hn_pos.ne', hsqr_ne, hsqn_ne]
  ring

/-- Exact `D = 3` polylogarithm scaling function
`(s / Re(ζ(3))) (Re(Li_3(s e^{-r})) + r Re(Li_2(s e^{-r})))` (Section IV.B, eq. `c3exact`). -/
noncomputable def cBesselThreePolylog (s r : ℝ) : ℝ :=
  (s / (riemannZeta 3).re) *
    ((Complex.polylog 3 ((s : ℂ) * Complex.exp (-r))).re +
      r * (Complex.polylog 2 ((s : ℂ) * Complex.exp (-r))).re)

/-- Definitional expansion of `cBesselThreePolylog`. -/
@[simp]
theorem cBesselThreePolylog_apply (s r : ℝ) :
    cBesselThreePolylog s r =
      (s / (riemannZeta 3).re) *
        ((Complex.polylog 3 ((s : ℂ) * Complex.exp (-r))).re +
          r * (Complex.polylog 2 ((s : ℂ) * Complex.exp (-r))).re) := by
  rw [cBesselThreePolylog]

private lemma abs_mul_exp_neg_lt_one {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    |s * Real.exp (-r)| < 1 := by
  have hexp : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |s| * Real.exp (-r) ≤ 1 * Real.exp (-r) := by gcongr
    _ < 1 := by simpa using hexp

private lemma summable_pow_div_nat_pow (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ) ^ k := by
  have hpow : Summable fun n : ℕ ↦ |x| ^ (n + 1) :=
    (summable_geometric_of_lt_one (abs_nonneg x) hx).comp_injective fun _ _ h ↦ by omega
  refine hpow.of_norm_bounded fun n ↦ ?_
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) ^ k := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  rw [norm_div, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (pow_nonneg (by positivity) k)]
  exact div_le_self (pow_nonneg (abs_nonneg x) _) hn

/-- Real series representation of `cBessel 3 s r` for `|s| ≤ 1` and `r > 0`. -/
theorem cBessel_three_eq_tsum {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    cBessel 3 s r =
      (s / (riemannZeta 3).re) *
        ∑' n : ℕ, ((s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 3 +
          r * ((s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 2)) := by
  rw [cBessel_three_eq]
  have hx : |s * Real.exp (-r)| < 1 := abs_mul_exp_neg_lt_one hs hr
  have hsum : Summable fun n : ℕ ↦
      (s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 3 +
        r * ((s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 2) :=
    (summable_pow_div_nat_pow 3 hx).add ((summable_pow_div_nat_pow 2 hx).mul_left r)
  have hsqrt_prod : √(2 / π) * √(π / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 / π) * (π / 2) = 1 by field_simp [Real.pi_ne_zero], Real.sqrt_one]
  have hr_cancel : r ^ (3 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hterm : ∀ n : ℕ,
      (s ^ (n + 2) / ((n + 1 : ℝ) ^ (3 / 2 : ℝ))) *
          Real.besselK (3 / 2) ((n + 1 : ℝ) * r) =
        (√(π / 2) * r ^ (-(3 / 2 : ℝ)) * s) *
          ((s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 3 +
            r * ((s * Real.exp (-r)) ^ (n + 1) / (n + 1 : ℝ) ^ 2)) := by
    intro n
    rw [besselK_three_halves_scaled hr]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hpow : s ^ (n + 2) * Real.exp (-((n + 1 : ℝ) * r)) =
        s * (s * Real.exp (-r)) ^ (n + 1) := by
      rw [show -((n + 1 : ℝ) * r) = ((n + 1 : ℕ) : ℝ) * (-r) by push_cast; ring,
        Real.exp_nat_mul, mul_pow, pow_succ']; ring
    have hden : ((n + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n + 1 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
    have hn3_ne : (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc _ = √(π / 2) * r ^ (-(3 / 2 : ℝ)) * (s ^ (n + 2) * Real.exp (-((n + 1 : ℝ) * r))) *
          ((1 + (n + 1 : ℝ) * r) / ((n + 1 : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := by field_simp [hn3_ne]
      _ = _ := by rw [hpow, hden]; field_simp [hn_pos.ne']
  simp_rw [hterm]; rw [hsum.tsum_mul_left, ← mul_assoc]; congr 1
  rw [show √(2 / π) * (r ^ (3 / 2 : ℝ) / (riemannZeta 3).re) *
        (√(π / 2) * r ^ (-(3 / 2 : ℝ)) * s) =
      (√(2 / π) * √(π / 2)) * (r ^ (3 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) *
        (s / (riemannZeta 3).re) by ring, hsqrt_prod, hr_cancel, one_mul, one_mul]

private lemma re_polylog_nat_ofReal (k : ℕ) (x : ℝ) :
    (Complex.polylog (k : ℂ) (x : ℂ)).re = ∑' n : ℕ, x ^ (n + 1) / (n + 1 : ℝ) ^ k := by
  rw [Complex.polylog_def]
  have hterm : ∀ n : ℕ, (x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ (k : ℂ)) =
      ((x ^ (n + 1) / (n + 1 : ℝ) ^ k : ℝ) : ℂ) := fun n ↦ by
    rw [Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
    push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Exact polylogarithm representation of the `D = 3` scaling function for `|s| ≤ 1` and
`r > 0`: `c(r) = (s / Re(ζ(3))) (Re(Li_3(s e^{-r})) + r Re(Li_2(s e^{-r})))`
(Section IV.B, eq. `c3exact`). -/
theorem cBessel_three_eq_polylog {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    cBessel 3 s r = cBesselThreePolylog s r := by
  have hx : |s * Real.exp (-r)| < 1 := abs_mul_exp_neg_lt_one hs hr
  have hsum3 := summable_pow_div_nat_pow 3 hx
  have hsum2 := summable_pow_div_nat_pow 2 hx
  have heq_w : (s : ℂ) * Complex.exp (-r) = ((s * Real.exp (-r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have h3 := re_polylog_nat_ofReal 3 (s * Real.exp (-r))
  have h2 := re_polylog_nat_ofReal 2 (s * Real.exp (-r))
  rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, ← heq_w] at h3
  rw [show ((2 : ℕ) : ℂ) = 2 by norm_num, ← heq_w] at h2
  rw [cBessel_three_eq_tsum hs hr, cBesselThreePolylog_apply,
    hsum3.tsum_add (hsum2.mul_left r), tsum_mul_left, h3, h2]

/-! ### Derivative and integral representation in `D = 3` -/

/-- Closed-form derivative of the `D = 3` scaling function for `|s| ≤ 1` and `r > 0`:
`c'(r) = (s / Re(ζ(3))) r log(1 - s e^{-r})` (Section IV.B). -/
theorem cBessel_three_hasDerivAt {s r : ℝ} (hs : |s| ≤ 1) (hr : 0 < r) :
    HasDerivAt (cBessel 3 s)
      ((s / (riemannZeta 3).re) * r * Real.log (1 - s * Real.exp (-r))) r := by
  by_cases hs0 : s = 0
  · subst hs0
    have heq : cBessel 3 0 = fun _ : ℝ ↦ (0 : ℝ) := by ext y; simp [cBessel_apply]
    rw [heq]; simpa using hasDerivAt_const r (0 : ℝ)
  · have hnhds : cBessel 3 s =ᶠ[𝓝 r] cBesselThreePolylog s := by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact cBessel_three_eq_polylog hs hy
    let w : ℝ → ℂ := fun y ↦ (s : ℂ) * Complex.exp (-y)
    have heq_wr : w r = ((s * Real.exp (-r) : ℝ) : ℂ) := by
      dsimp [w]; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    have hx : |s * Real.exp (-r)| < 1 := abs_mul_exp_neg_lt_one hs hr
    have hw_norm : ‖w r‖ < 1 := by rwa [heq_wr, Complex.norm_real, Real.norm_eq_abs]
    have hw0 : w r ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0) (Complex.exp_ne_zero _)
    have hofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) r :=
      (Complex.ofRealCLM.hasDerivAt (x := r)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hw_deriv : HasDerivAt w (-w r) r :=
      ((hofReal.neg.cexp).const_mul (s : ℂ)).congr_deriv (by dsimp [w]; ring)
    have hli3 : HasDerivAt (fun y : ℝ ↦ Complex.polylog 3 (w y))
        (-Complex.polylog 2 (w r)) r := by
      refine ((Complex.hasDerivAt_polylog 3 hw_norm hw0).scomp r hw_deriv).congr_deriv ?_
      rw [smul_eq_mul, show (3 : ℂ) - 1 = 2 by norm_num]; field_simp [hw0]
    have hli2 : HasDerivAt (fun y : ℝ ↦ Complex.polylog 2 (w y))
        (-Complex.polylog 1 (w r)) r := by
      refine ((Complex.hasDerivAt_polylog 2 hw_norm hw0).scomp r hw_deriv).congr_deriv ?_
      rw [smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num]; field_simp [hw0]
    have hsum : HasDerivAt (fun y : ℝ ↦ Complex.polylog 3 (w y) + (y : ℂ) * Complex.polylog 2 (w y))
        ((r : ℂ) * Complex.log (1 - w r)) r := by
      refine (hli3.add (hofReal.mul hli2)).congr_deriv ?_
      rw [Complex.polylog_one_eq hw_norm]; ring
    have hpoly : HasDerivAt (cBesselThreePolylog s)
        ((s / (riemannZeta 3).re) * ((r : ℂ) * Complex.log (1 - w r)).re) r := by
      refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hsum).congr_deriv
        (by simp)).const_mul (s / (riemannZeta 3).re)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [cBesselThreePolylog_apply, w])
    refine (hpoly.congr_of_eventuallyEq hnhds).congr_deriv ?_
    have harg_pos : 0 < 1 - s * Real.exp (-r) := by linarith [le_abs_self (s * Real.exp (-r))]
    have hlog_eq : Complex.log (1 - w r) = ((Real.log (1 - s * Real.exp (-r)) : ℝ) : ℂ) := by
      rw [heq_wr, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log harg_pos.le]
    rw [hlog_eq, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 :=
    (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub (1 : ℝ)).congr_deriv (by simp)
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  refine (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma continuousOn_mul_log_one_sub_mul_exp {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ContinuousOn (fun t : ℝ ↦ t * Real.log (1 - s * Real.exp (-t))) (Set.Ici 0) := by
  rcases hs with rfl | rfl
  · have hIoi : ContinuousOn (fun t : ℝ ↦ t * Real.log (1 - 1 * Real.exp (-t))) (Set.Ioi 0) := by
      refine continuous_id.continuousOn.mul (ContinuousOn.log (by fun_prop) fun t (ht : 0 < t) ↦ ?_)
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]
    have h0 : ContinuousWithinAt (fun t : ℝ ↦ t * Real.log (1 - 1 * Real.exp (-t)))
        (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt]
      have hsplit : Tendsto (fun t : ℝ ↦ t * Real.log (1 - 1 * Real.exp (-t))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ ↦ t * Real.log ((1 - Real.exp (-t)) / t)) (𝓝[>] 0) (𝓝 0) := by
          have := (continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul
            ((Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_one_sub_exp_neg_div)
          simpa using this
        have hsum := h1.add h2
        rw [zero_add] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have hpos : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
        rw [one_mul, ← mul_add, ← Real.log_mul ht.ne' (div_pos hpos ht).ne',
          mul_div_cancel₀ _ ht.ne']
      have hIci : (𝓝[Set.Ici (0 : ℝ)] 0) = 𝓝[>] 0 ⊔ pure 0 := by
        rw [← Set.insert_Ioi, nhdsWithin_insert, sup_comm]
      rw [hIci, tendsto_sup]
      exact ⟨by simpa using hsplit, tendsto_pure_nhds _ _⟩
    intro t ht
    rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
    · exact h0
    · exact ((hIoi t ht_pos).continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt
  · exact (continuous_id.mul (Continuous.log (by fun_prop) fun t ↦ by
      linarith [Real.exp_pos (-t)])).continuousOn

/-- Integral representation of the `D = 3` scaling function for `s = ±1` and `r > 0`, obtained
by integrating `cBessel_three_hasDerivAt` from `0` via `tendsto_cBessel_uv` (Section IV.B). -/
theorem cBessel_three_eq_integral {s r : ℝ} (hs : s = 1 ∨ s = -1) (hr : 0 < r) :
    cBessel 3 s r = cFreeUV 3 s +
      (s / (riemannZeta 3).re) * ∫ t in (0 : ℝ)..r, t * Real.log (1 - s * Real.exp (-t)) := by
  have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  let g : ℝ → ℝ := fun t ↦ t * Real.log (1 - s * Real.exp (-t))
  have hint_g : IntervalIntegrable g volume 0 r :=
    ((continuousOn_mul_log_one_sub_mul_exp hs).mono
      (by rw [Set.uIcc_of_le hr.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) r,
      HasDerivAt (cBessel 3 s) ((s / (riemannZeta 3).re) * g x) x := fun x hx ↦ by
    simpa [g, mul_assoc] using cBessel_three_hasDerivAt hs_abs hx.1
  have ha : Tendsto (cBessel 3 s) (𝓝[>] 0) (𝓝 (cFreeUV 3 s)) :=
    tendsto_cBessel_uv (by norm_num : 2 ≤ 3) hs
  have hb : Tendsto (cBessel 3 s) (𝓝[<] r) (𝓝 (cBessel 3 s r)) :=
    (cBessel_three_hasDerivAt hs_abs hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr hderiv
    (hint_g.const_mul (s / (riemannZeta 3).re)) ha hb
  rw [intervalIntegral.integral_const_mul] at hftc
  linarith

/-! ### Sharp small-`r` asymptotics for bosons and fermions (repairing eq. `3D2`) -/

private lemma one_sub_add_sq_half_sub_cube_sixth_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : ∀ u : ℝ, 1 - u ≤ Real.exp (-u) := fun u ↦ by linarith [Real.add_one_le_exp (-u)]
  have hf2 : ∀ {x : ℝ}, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    intro x hx
    let f2 : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f2 u := fun u _ ↦ by
      have hd : HasDerivAt f2 (u - 1 + Real.exp (-u)) u := by
        have hlin := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
          ((hasDerivAt_pow 2 u).div_const 2))
        exact (hlin.fun_sub (hasDerivAt_id' u).fun_neg.exp).congr_deriv (by ring)
      rw [hd.deriv]; linarith [h1 u]
    have hval := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous f2).continuousOn
      (by fun_prop : Differentiable ℝ f2).differentiableOn hderiv
      (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp [f2] at hval; norm_num at hval; linarith
  refine ⟨?_, hf2 ht⟩
  let f3 : ℝ → ℝ := fun u ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
  have hderiv3 : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv f3 u := fun u hu ↦ by
    have hd : HasDerivAt f3 (1 - u + u ^ 2 / 2 - Real.exp (-u)) u := by
      have hpoly := ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
        ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_pow 3 u).div_const 6))
      exact ((hasDerivAt_id' u).fun_neg.exp.fun_sub hpoly).congr_deriv (by ring)
    rw [hd.deriv]; linarith [hf2 (interior_subset hu : 0 ≤ u)]
  have hval3 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : Continuous f3).continuousOn
    (by fun_prop : Differentiable ℝ f3).differentiableOn hderiv3
    (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [f3] at hval3; norm_num at hval3; linarith

private lemma sub_sq_le_log_one_add {u : ℝ} (hu_lo : -(1 / 2 : ℝ) ≤ u) (hu_hi : u ≤ 0) :
    u - u ^ 2 ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have hpos : 0 < 1 + u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hpos]⟩
  let g : ℝ → ℝ := fun v ↦ Real.log (1 + v) - (v - v ^ 2)
  have hd : ∀ v ∈ interior (Set.Icc (-(1 / 2 : ℝ)) 0),
      HasDerivAt g (1 / (1 + v) - (1 - 2 * v)) v := by
    intro v hv
    rw [interior_Icc] at hv
    have hv_pos : 0 < 1 + v := by linarith [hv.1]
    have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + v)) v := by
      simpa [one_div] using ((hasDerivAt_id' v).const_add (1 : ℝ)).log hv_pos.ne'
    exact (hlog.fun_sub ((hasDerivAt_id' v).fun_sub (hasDerivAt_pow 2 v))).congr_deriv (by simp)
  have hderiv : ∀ v ∈ interior (Set.Icc (-(1 / 2 : ℝ)) 0), deriv g v ≤ 0 := fun v hv ↦ by
    rw [(hd v hv).deriv]
    rw [interior_Icc] at hv
    have hv_pos : 0 < 1 + v := by linarith [hv.1]
    rw [show 1 / (1 + v) - (1 - 2 * v) = v * (2 * v + 1) / (1 + v) by
      field_simp [hv_pos.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hv.1, hv.2]) hv_pos.le
  have hcont : ContinuousOn g (Set.Icc (-(1 / 2 : ℝ)) 0) :=
    (ContinuousOn.log (by fun_prop) fun v hv ↦ by linarith [hv.1]).sub (by fun_prop)
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (-(1 / 2 : ℝ)) 0)) :=
    fun v hv ↦ (hd v hv).differentiableAt.differentiableWithinAt
  have hval := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff hderiv
    ⟨hu_lo, hu_hi⟩ ⟨by norm_num, le_rfl⟩ hu_hi
  dsimp [g] at hval; norm_num at hval; linarith

private lemma integral_zero_r_mul_log_sub_sq_half {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, (t * Real.log t - t ^ 2 / 2) =
      (1 / 2 : ℝ) * r ^ 2 * Real.log r - (1 / 4 : ℝ) * r ^ 2 - (1 / 6 : ℝ) * r ^ 3 := by
  let F : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * t ^ 2 * Real.log t - (1 / 4 : ℝ) * t ^ 2 - (1 / 6 : ℝ) * t ^ 3
  have hF_cont : ContinuousOn F (Set.Icc 0 r) := by
    have h1 : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * t * (t * Real.log t) :=
      (continuous_const.mul continuous_id).mul Real.continuous_mul_log
    have h2 : Continuous fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 2 + (1 / 6 : ℝ) * t ^ 3 := by fun_prop
    exact ((h1.fun_sub h2).congr fun t ↦ by ring).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) r, HasDerivAt F (t * Real.log t - t ^ 2 / 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hlog := h1.fun_mul (Real.hasDerivAt_log ht.1.ne')
    have h3 : HasDerivAt (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2) (t / 2) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
    have h4 : HasDerivAt (fun z : ℝ ↦ (1 / 6 : ℝ) * z ^ 3) (t ^ 2 / 2) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
    refine ((hlog.fun_sub h3).fun_sub h4).congr_deriv ?_
    field_simp [ht.1.ne']; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.log t - t ^ 2 / 2) volume 0 r :=
    (Real.continuous_mul_log.sub (by fun_prop)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hF_cont hF_deriv hint]
  simp [F]

private lemma abs_integral_sub_le_quartic {g p : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hg : IntervalIntegrable g volume 0 r) (hp : IntervalIntegrable p volume 0 r)
    (hpt : ∀ t ∈ Set.Icc (0 : ℝ) r, |g t - p t| ≤ t ^ 3 / 4) :
    |∫ t in (0 : ℝ)..r, (g t - p t)| ≤ r ^ 4 / 16 := by
  have hint_ub : IntervalIntegrable (fun t : ℝ ↦ t ^ 3 / 4) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 / 4).intervalIntegrable 0 r
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun t ↦ g t - p t) hr
  have h2 := intervalIntegral.integral_mono_on hr (hg.sub hp).abs hint_ub hpt
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ ↦ t ^ 4 / 16) (x ^ 3 / 4) x :=
    fun x _ ↦ by simpa using ((hasDerivAt_pow 4 x).div_const 16).congr_deriv (by ring)
  have h3 : ∫ t in (0 : ℝ)..r, (t ^ 3 / 4) = r ^ 4 / 16 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ub]; ring
  linarith

/-- Sharp small-`r` asymptotic expansion for `D = 3` bosons (`s = 1`), retaining the
`((1/2) r^2 log r - (1/4) r^2) / Re(ζ(3))` terms omitted in eq. `3D2` (Section IV.B). -/
theorem cBessel_three_boson_isBigO :
    (fun r : ℝ ↦ cBessel 3 1 r -
      (1 + ((1 / 2 : ℝ) * r ^ 2 * Real.log r - (1 / 4 : ℝ) * r ^ 2 -
        (1 / 6 : ℝ) * r ^ 3) / (riemannZeta 3).re))
      =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
  have hz_pos : 0 < (riemannZeta 3).re := re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)
  refine Asymptotics.IsBigO.of_bound (1 / (16 * (riemannZeta 3).re)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hr_pos : 0 < r := hr.1
  let g : ℝ → ℝ := fun t ↦ t * Real.log (1 - 1 * Real.exp (-t))
  let p : ℝ → ℝ := fun t ↦ t * Real.log t - t ^ 2 / 2
  have hint_g : IntervalIntegrable g volume 0 r :=
    ((continuousOn_mul_log_one_sub_mul_exp (Or.inl rfl)).mono
      (by rw [Set.uIcc_of_le hr_pos.le]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hint_p : IntervalIntegrable p volume 0 r :=
    (Real.continuous_mul_log.sub (by fun_prop)).intervalIntegrable 0 r
  have habs_int : |∫ t in (0 : ℝ)..r, (g t - p t)| ≤ r ^ 4 / 16 := by
    refine abs_integral_sub_le_quartic hr_pos.le hint_g hint_p fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [g, p]
    · have ht_le1 : t ≤ 1 := ht.2.trans hr.2.le
      have hexp := one_sub_add_sq_half_sub_cube_sixth_le_exp_neg ht_pos.le
      let u : ℝ := (1 - Real.exp (-t)) / t - 1
      have hu_lo : -t / 2 ≤ u := by
        dsimp [u]; rw [le_sub_iff_add_le, le_div_iff₀ ht_pos]; linarith [hexp.2]
      have hu_hi : u ≤ -t / 2 + t ^ 2 / 6 := by
        dsimp [u]; rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]; linarith [hexp.1]
      have hlog := sub_sq_le_log_one_add (u := u) (by linarith) (by nlinarith)
      have hu_sq_le : u ^ 2 ≤ t ^ 2 / 4 := by
        have h1 : -u ≤ t / 2 := by linarith
        have h2 : 0 ≤ -u := by nlinarith
        nlinarith
      have hlog_sub : |Real.log ((1 - Real.exp (-t)) / t) - (-t / 2)| ≤ t ^ 2 / 4 := by
        rw [show (1 - Real.exp (-t)) / t = 1 + u by dsimp [u]; ring, abs_sub_le_iff]
        constructor <;> linarith
      have hsplit : g t - p t = t * (Real.log ((1 - Real.exp (-t)) / t) - (-t / 2)) := by
        have h1e : 0 < 1 - Real.exp (-t) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos))
        have hlm := Real.log_mul ht_pos.ne' (div_pos h1e ht_pos).ne'
        rw [mul_div_cancel₀ _ ht_pos.ne'] at hlm
        dsimp [g, p]
        rw [one_mul, hlm]
        ring
      rw [hsplit, abs_mul, abs_of_pos ht_pos]
      exact (mul_le_mul_of_nonneg_left hlog_sub ht_pos.le).trans_eq (by ring)
  have hdiff : cBessel 3 1 r -
      (1 + ((1 / 2 : ℝ) * r ^ 2 * Real.log r - (1 / 4 : ℝ) * r ^ 2 -
        (1 / 6 : ℝ) * r ^ 3) / (riemannZeta 3).re) =
      (1 / (riemannZeta 3).re) * ∫ t in (0 : ℝ)..r, (g t - p t) := by
    rw [cBessel_three_eq_integral (Or.inl rfl) hr_pos, cFreeUV_one,
      intervalIntegral.integral_sub hint_g hint_p, integral_zero_r_mul_log_sub_sq_half hr_pos]
    dsimp [g, p]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr_pos.le 4), hdiff, abs_mul,
    abs_of_pos (one_div_pos.mpr hz_pos)]
  exact (mul_le_mul_of_nonneg_left habs_int (one_div_pos.mpr hz_pos).le).trans_eq (by ring)

/-- Sharp small-`r` asymptotic expansion for `D = 3` fermions (`s = -1`), retaining the exact
`-log 2 / (2 Re(ζ(3))) r^2` coefficient (Section IV.B, eq. `c3asym` vs. `3D2`). -/
theorem cBessel_three_fermion_isBigO :
    (fun r : ℝ ↦ cBessel 3 (-1) r -
      (3 / 4 - Real.log 2 / (2 * (riemannZeta 3).re) * r ^ 2 +
        1 / (6 * (riemannZeta 3).re) * r ^ 3))
      =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
  have hz_pos : 0 < (riemannZeta 3).re := re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)
  refine Asymptotics.IsBigO.of_bound (1 / (16 * (riemannZeta 3).re)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hr_pos : 0 < r := hr.1
  let g : ℝ → ℝ := fun t ↦ t * Real.log (1 + Real.exp (-t))
  let p : ℝ → ℝ := fun t ↦ Real.log 2 * t - t ^ 2 / 2
  have hint_g : IntervalIntegrable g volume 0 r :=
    (continuous_id.mul (Continuous.log (by fun_prop) fun t ↦ by
      linarith [Real.exp_pos (-t)])).intervalIntegrable 0 r
  have hint_p : IntervalIntegrable p volume 0 r :=
    (by fun_prop : Continuous p).intervalIntegrable 0 r
  have habs_int : |∫ t in (0 : ℝ)..r, (g t - p t)| ≤ r ^ 4 / 16 := by
    refine abs_integral_sub_le_quartic hr_pos.le hint_g hint_p fun t ht ↦ ?_
    have ht_le1 : t ≤ 1 := ht.2.trans hr.2.le
    let v : ℝ := (Real.exp (-t) - 1) / 2
    have hv_lo : -t / 2 ≤ v := by dsimp [v]; linarith [Real.add_one_le_exp (-t)]
    have hv_hi : v ≤ -t / 2 + t ^ 2 / 4 := by
      dsimp [v]; linarith [(one_sub_add_sq_half_sub_cube_sixth_le_exp_neg ht.1).2]
    have hlog := sub_sq_le_log_one_add (u := v) (by linarith) (by nlinarith [ht.1])
    have hv_sq : v ^ 2 ≤ t ^ 2 / 4 := by
      have h1 : -v ≤ t / 2 := by linarith
      have h2 : 0 ≤ -v := by nlinarith [ht.1]
      nlinarith
    have h1v_pos : 0 < 1 + v := by linarith
    have hlog_eq : Real.log (1 + Real.exp (-t)) = Real.log 2 + Real.log (1 + v) := by
      rw [← Real.log_mul two_ne_zero h1v_pos.ne',
        show 2 * (1 + v) = 1 + Real.exp (-t) by dsimp [v]; ring]
    have hlog_sub : |Real.log (1 + Real.exp (-t)) - (Real.log 2 - t / 2)| ≤ t ^ 2 / 4 := by
      rw [hlog_eq, show Real.log 2 + Real.log (1 + v) - (Real.log 2 - t / 2) =
        Real.log (1 + v) - (-t / 2) by ring, abs_sub_le_iff]
      constructor <;> linarith
    rw [show g t - p t = t * (Real.log (1 + Real.exp (-t)) - (Real.log 2 - t / 2)) by
      dsimp [g, p]; ring, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hlog_sub ht.1).trans_eq (by ring)
  have hint_p_val : ∫ t in (0 : ℝ)..r, p t = Real.log 2 / 2 * r ^ 2 - r ^ 3 / 6 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun z : ℝ ↦ Real.log 2 / 2 * z ^ 2 - z ^ 3 / 6) (p t) t := fun t _ ↦
      (((hasDerivAt_pow 2 t).const_mul (Real.log 2 / 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)).congr_deriv (by dsimp [p]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_p]; ring
  have hdiff : cBessel 3 (-1) r -
      (3 / 4 - Real.log 2 / (2 * (riemannZeta 3).re) * r ^ 2 +
        1 / (6 * (riemannZeta 3).re) * r ^ 3) =
      (-1 / (riemannZeta 3).re) * ∫ t in (0 : ℝ)..r, (g t - p t) := by
    have hI := cBessel_three_eq_integral (Or.inr rfl) hr_pos
    have hge : (∫ t in (0 : ℝ)..r, t * Real.log (1 - (-1 : ℝ) * Real.exp (-t))) =
        ∫ t in (0 : ℝ)..r, g t := intervalIntegral.integral_congr fun t _ ↦ by
      dsimp [g]; ring_nf
    have hcuv : cFreeUV 3 (-1) = 3 / 4 := by rw [cFreeUV_neg_one]; norm_num
    rw [hI, hcuv, hge, intervalIntegral.integral_sub hint_g hint_p, hint_p_val]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr_pos.le 4), hdiff, abs_mul,
    abs_div, abs_neg, abs_one, abs_of_pos hz_pos]
  exact (mul_le_mul_of_nonneg_left habs_int (one_div_pos.mpr hz_pos).le).trans_eq (by ring)

/-! ### `D = 3` vacuum energy, Bose-Fermi symmetry, cutoff sign, and Dirichlet eta identities -/

/-- `D = 3` vacuum energy density `ρ_vac = s m^3 / (12 π)` from the `r^3` coefficient
`c_3 = -s / (6 Re(ζ(3)))` (Section IV.B, eq. `rhovac3D`). -/
theorem rhovac_three_eq (s m : ℝ) :
    vacuumEnergy 3 (-s / (6 * (riemannZeta 3).re)) m = s * m ^ 3 / (12 * π) := by
  rw [vacuumEnergy_apply]
  simp only [Nat.cast_ofNat]
  rw [chiReal_three]
  have hz : (riemannZeta 3).re ≠ 0 := (re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)).ne'
  field_simp [hz, Real.pi_ne_zero]
  ring

/-- Bose-Fermi symmetry (Property 3) for the `D = 3` vacuum energy density: bosons (`s = 1`) and
fermions (`s = -1`) contribute with opposite sign. -/
theorem rhovac_three_bose_fermi_opposite (m : ℝ) :
    vacuumEnergy 3 (-(-1 : ℝ) / (6 * (riemannZeta 3).re)) m =
        -vacuumEnergy 3 (-(1 : ℝ) / (6 * (riemannZeta 3).re)) m ∧
      (0 < m →
        vacuumEnergy 3 (-(-1 : ℝ) / (6 * (riemannZeta 3).re)) m < 0 ∧
        0 < vacuumEnergy 3 (-(1 : ℝ) / (6 * (riemannZeta 3).re)) m) := by
  rw [rhovac_three_eq, rhovac_three_eq]
  refine ⟨by ring, fun hm ↦ ?_⟩
  have hm3 : 0 < m ^ 3 / (12 * π) := by positivity
  norm_num; rw [neg_div]; exact ⟨neg_lt_zero.mpr hm3, hm3⟩

/-- Sign comparison between the regularized `D = 3` vacuum energy density and the finite piece
`s * (-m^3 / (12 π))` of the naive cutoff integral (`naiveCutoffRadial_two_finite_term_sign`,
Section IV.B Remark). -/
theorem rhovac_three_cutoff_opposite {s m : ℝ} (hm : 0 < m) :
    vacuumEnergy 3 (-s / (6 * (riemannZeta 3).re)) m = -(s * (-m ^ 3 / (12 * π))) ∧
      (0 < s → s * (-m ^ 3 / (12 * π)) < 0 ∧
        0 < vacuumEnergy 3 (-s / (6 * (riemannZeta 3).re)) m) ∧
      (s < 0 → vacuumEnergy 3 (-s / (6 * (riemannZeta 3).re)) m < 0 ∧
        0 < s * (-m ^ 3 / (12 * π))) := by
  rw [rhovac_three_eq]
  obtain ⟨heq, hpos, hneg⟩ := naiveCutoffRadial_two_finite_term_sign (s := s) hm
  exact ⟨by linarith, hpos, hneg⟩

/-- Alternating zeta (Dirichlet eta) identity at `D = 3`:
`∑_{n=1}^∞ (-1)^{n-1} / n^3 = (3 / 4) Re(ζ(3))` (Section IV.B, eq. `cuvfb`). -/
theorem dirichletEta_three_eq :
    ∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 3 = 3 / 4 * (riemannZeta 3).re := by
  have hL := TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta (s := 3) (by norm_num)
  have hL_summable : LSeriesSummable (fun n ↦ (-1 : ℂ) ^ (n + 1)) (3 : ℂ) := by
    rw [LSeriesSummable, summable_norm_iff.symm]
    refine (by simp [one_div] : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (3 : ℝ)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        show (n : ℂ) = ((n : ℝ) : ℂ) by rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
      norm_num
  have hL_tsum : LSeries (fun n ↦ (-1 : ℂ) ^ (n + 1)) (3 : ℂ) =
      ∑' n : ℕ, (((-1 : ℝ) ^ n / (n + 1 : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [LSeries, hL_summable.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
      show ((Nat.succ n : ℂ) ^ (3 : ℂ)) = (n + 1 : ℂ) ^ (3 : ℕ) by
        rw [← Complex.cpow_natCast]; push_cast; rfl,
      show (-1 : ℂ) ^ (n.succ + 1) = (-1 : ℂ) ^ n by simp [pow_succ]]
    push_cast; rfl
  have hre := congrArg Complex.re (hL_tsum ▸ hL)
  rw [← Complex.ofReal_tsum, Complex.ofReal_re,
    show (1 - (2 : ℂ) ^ (1 - (3 : ℂ))) = ((3 / 4 : ℝ) : ℂ) by
      rw [show (1 : ℂ) - 3 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre

/-- Dirichlet eta continuation value at `0`, matching the zeta-regularized divergent sum
`∑_{n=1}^∞ s^{n+1} =_{reg} -s / 2` at `s = -1` (Section IV.B, eq. `sumn1`). -/
theorem dirichletEta_zero_val :
    (1 - (2 : ℂ) ^ (1 - 0)) * riemannZeta 0 = 1 / 2 := by
  rw [Nat.sub_zero, pow_one, riemannZeta_zero]
  norm_num

end Papers.arxiv_2404_02350
