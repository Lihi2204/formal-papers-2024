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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2404_02350.Thermodynamics

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Naive Momentum-Cutoff Vacuum Energy Density (Section IV.A)

This module formalizes Section IV.A of André LeClair, *Thermodynamic formulation of vacuum energy
density in flat spacetime and potential implications for the cosmological constant*
(`arXiv:2404.02350v1`, JHEP 2024), covering the naive UV momentum-cutoff computation for a free
massive bosonic (`s = 1`) or fermionic (`s = -1`) field in `D = d + 1` spacetime dimensions:

- Momentum-ball integral `naiveCutoffIntegral` (eq. `rhoWein`) and radial integral
  `naiveCutoffRadial` (eq. `OmegaDef`), together with their equivalence
  `naiveCutoffIntegral_eq_radial` for `d ≥ 1` and `k_c ≥ 0`.
- General-dimension hypergeometric formula `naiveCutoffRadial_eq_hypergeometricPfaff` (eq. `hyper`)
  for all `k_c ≥ 0`, `m > 0`, `d ≥ 1` via `Real.ordinaryHypergeometricPfaff`, plus the
  convergent-series specialization `naiveCutoffRadial_eq_hypergeometric` on `0 ≤ k_c < m`.
- Exact closed-form evaluations for `D = 2, 3, 4` (`d = 1, 2, 3`) via the Fundamental Theorem of
  Calculus (`naiveCutoffRadial_one`, `naiveCutoffRadial_two`, `naiveCutoffRadial_three`).
- Sharp `k_c → ∞` asymptotics for `D = 2, 3, 4` (`naiveCutoffRadial_one_isBigO`,
  `naiveCutoffRadial_one_isBigO_one`, `naiveCutoffRadial_two_isBigO`,
  `naiveCutoffRadial_three_isBigO`) matching the second eq. `rhoWein`, together with the sign
  comparison `naiveCutoffRadial_two_finite_term_sign` for the `D = 3` finite term.

## Main declarations

* `naiveCutoffIntegral`, `naiveCutoffIntegral_apply`, `naiveCutoffRadial`,
  `naiveCutoffRadial_apply`, `naiveCutoffIntegral_eq_radial`.
* `naiveCutoffRadial_eq_hypergeometricPfaff`, `naiveCutoffRadial_eq_hypergeometric`.
* `naiveCutoffRadial_one`, `naiveCutoffRadial_two`, `naiveCutoffRadial_three`.
* `naiveCutoffRadial_one_isBigO`, `naiveCutoffRadial_one_isBigO_one`,
  `naiveCutoffRadial_two_isBigO`, `naiveCutoffRadial_three_isBigO`,
  `naiveCutoffRadial_two_finite_term_sign`.

## Source correspondence

* `CCDefined.tex` (Section IV.A, lines 713–755):
  - eq. `rhoWein` (line 723): `naiveCutoffIntegral`, `naiveCutoffIntegral_apply`.
  - eq. `OmegaDef` (line 729): `naiveCutoffRadial`, `naiveCutoffRadial_apply`,
    `naiveCutoffIntegral_eq_radial`.
  - eq. `hyper` (line 734): `naiveCutoffRadial_eq_hypergeometricPfaff`,
    `naiveCutoffRadial_eq_hypergeometric`.
  - second eq. `rhoWein` (lines 740–749): `naiveCutoffRadial_one`, `naiveCutoffRadial_two`,
    `naiveCutoffRadial_three`, `naiveCutoffRadial_one_isBigO`,
    `naiveCutoffRadial_one_isBigO_one`, `naiveCutoffRadial_two_isBigO`,
    `naiveCutoffRadial_three_isBigO`, `naiveCutoffRadial_two_finite_term_sign`.

## Formalization Notes

None for the definitions and exact formulas; in the large-`k_c` display (`rhoWein`, lines
740–749), the source drops the `O(1)` constant in `D = 2` (recorded in
`naiveCutoffRadial_one_isBigO_one`) and omits subleading `k_c` divergences in `D = 3, 4`
(included explicitly in `naiveCutoffRadial_two_isBigO` and `naiveCutoffRadial_three_isBigO`).
-/

public section

namespace Papers.arxiv_2404_02350

open Real MeasureTheory Filter Asymptotics Set
open scoped Topology

/-! ### Momentum-ball and radial cutoff integrals (eqs. `rhoWein`, `OmegaDef`) -/

/-- Naive momentum-cutoff vacuum energy density in `d` spatial dimensions (`D = d + 1`),
`ρ_{vac, cutoff} = (s / 2) ∫_{|k| ≤ k_c} (d^d k / (2π)^d) √(k^2 + m^2)`
(Section IV.A, eq. `rhoWein`). -/
noncomputable def naiveCutoffIntegral (d : ℕ) (s m kc : ℝ) : ℝ :=
  (s / 2) * ∫ k : EuclideanSpace ℝ (Fin d) in Metric.closedBall 0 kc,
    (1 / (2 * π) ^ d) * √(‖k‖ ^ 2 + m ^ 2)

/-- Definitional expansion of `naiveCutoffIntegral`. -/
@[simp]
theorem naiveCutoffIntegral_apply (d : ℕ) (s m kc : ℝ) :
    naiveCutoffIntegral d s m kc =
      (s / 2) * ∫ k : EuclideanSpace ℝ (Fin d) in Metric.closedBall 0 kc,
        (1 / (2 * π) ^ d) * √(‖k‖ ^ 2 + m ^ 2) := by
  rw [naiveCutoffIntegral]

/-- Radial-coordinate form of the naive momentum-cutoff vacuum energy density in `d` spatial
dimensions, `(s / 2) Ω_d ∫_0^{k_c} k^{d - 1} √(k^2 + m^2) dk`
(Section IV.A, eq. `OmegaDef`). -/
noncomputable def naiveCutoffRadial (d : ℕ) (s m kc : ℝ) : ℝ :=
  (s / 2) * omegaD d * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2)

/-- Definitional expansion of `naiveCutoffRadial`. -/
@[simp]
theorem naiveCutoffRadial_apply (d : ℕ) (s m kc : ℝ) :
    naiveCutoffRadial d s m kc =
      (s / 2) * omegaD d * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) := by
  rw [naiveCutoffRadial]

/-- Equivalence between the `d`-dimensional Euclidean momentum-ball integral and the `1`-dimensional
radial integral for `d ≥ 1` and `k_c ≥ 0` (Section IV.A, eq. `OmegaDef`). -/
theorem naiveCutoffIntegral_eq_radial {d : ℕ} (hd : 1 ≤ d) (s m : ℝ) {kc : ℝ} (hkc : 0 ≤ kc) :
    naiveCutoffIntegral d s m kc = naiveCutoffRadial d s m kc := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let g : ℝ → ℝ := fun r ↦ (1 / (2 * π) ^ d) * √(r ^ 2 + m ^ 2)
  have hind : (∫ k : EuclideanSpace ℝ (Fin d) in Metric.closedBall 0 kc, g ‖k‖) =
      ∫ k : EuclideanSpace ℝ (Fin d), (Set.Iic kc).indicator g ‖k‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_closedBall]
    congr 1 with k
    by_cases hk : k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) kc
    · have hk' : ‖k‖ ∈ Set.Iic kc := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
      simp [Set.indicator_of_mem hk, Set.indicator_of_mem hk']
    · have hk' : ‖k‖ ∉ Set.Iic kc := by simpa [Metric.mem_closedBall, dist_zero_right] using hk
      simp [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk']
  have hpolar := MeasureTheory.integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ((Set.Iic kc).indicator g)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hrad : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Set.Iic kc).indicator g y) =
      (1 / (2 * π) ^ d) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) := by
    have hcongr : (∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Set.Iic kc).indicator g y) =
        ∫ y in Ioi (0 : ℝ), (Set.Ioc 0 kc).indicator (fun z ↦ z ^ (d - 1) * g z) y := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [smul_eq_mul]
      by_cases hyk : y ≤ kc
      · have hy1 : y ∈ Set.Iic kc := hyk
        have hy2 : y ∈ Set.Ioc 0 kc := ⟨hy, hyk⟩
        simp [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
      · have hy1 : y ∉ Set.Iic kc := hyk
        have hy2 : y ∉ Set.Ioc 0 kc := fun h ↦ hyk h.2
        simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]
    rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hkc]
    calc (∫ y in (0 : ℝ)..kc, y ^ (d - 1) * g y)
        = ∫ y in (0 : ℝ)..kc, (1 / (2 * π) ^ d) * (y ^ (d - 1) * √(y ^ 2 + m ^ 2)) := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          simp only [g]
          ring
      _ = (1 / (2 * π) ^ d) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) :=
          intervalIntegral.integral_const_mul _ _
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      √π ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have homega : (d : ℝ) * (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * (1 / (2 * π) ^ d) =
      omegaD d := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hG : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
      Real.Gamma_add_one (by positivity)
    have hsq : √π ^ d = π ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (π ^ (1 / 2 : ℝ)) d,
        ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    have hpi : π ^ d = π ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast π d, ← Real.rpow_add Real.pi_pos]
      congr 1
      ring
    have h2 : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    have hGne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpine : π ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    rw [omegaD_apply, hG, hsq, mul_pow, hpi, h2]
    field_simp [hd_pos.ne', hGne, hpine]
  rw [naiveCutoffIntegral_apply, naiveCutoffRadial_apply]
  change (s / 2) * (∫ k : EuclideanSpace ℝ (Fin d) in Metric.closedBall 0 kc, g ‖k‖) = _
  rw [hind, hpolar, hdim, nsmul_eq_mul, smul_eq_mul, hvol, hrad]
  linear_combination (s / 2 * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2)) * homega

/-! ### General-dimension hypergeometric formula (eq. `hyper`) -/

/-- Hypergeometric closed form of the naive cutoff radial integral via the Pfaff continuation
`Real.ordinaryHypergeometricPfaff` for all `k_c ≥ 0`, `m > 0`, and `d ≥ 1`
(Section IV.A, eq. `hyper`). -/
theorem naiveCutoffRadial_eq_hypergeometricPfaff {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    {m kc : ℝ} (hm : 0 < m) (hkc : 0 ≤ kc) :
    naiveCutoffRadial d s m kc =
      s * (m * kc ^ d / (2 * d)) * omegaD d *
        Real.ordinaryHypergeometricPfaff (-1 / 2 : ℝ) (d / 2 : ℝ) ((2 + d : ℝ) / 2)
          (-(kc ^ 2 / m ^ 2)) := by
  rcases hkc.eq_or_lt with rfl | hkc_pos
  · simp [naiveCutoffRadial_apply, zero_pow (by omega : d ≠ 0)]
  let x : ℝ := -(kc ^ 2 / m ^ 2)
  let y : ℝ := kc ^ 2 / (kc ^ 2 + m ^ 2)
  have hden_pos : 0 < kc ^ 2 + m ^ 2 := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have harg : x / (x - 1) = y := by
    have hden_neg : -kc ^ 2 - m ^ 2 ≠ 0 := by linarith
    simp only [x, y]
    field_simp [hm.ne', hden_pos.ne', hden_neg]
    ring
  have h1x : (1 - x) ^ (-(-1 / 2 : ℝ)) = √(kc ^ 2 + m ^ 2) / m := by
    have h1x_eq : 1 - x = (kc ^ 2 + m ^ 2) / m ^ 2 := by
      simp only [x]
      field_simp [hm.ne']
      ring
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow, h1x_eq,
      Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  have hy_abs : |y| < 1 := by
    have hy_pos : 0 < y := div_pos (sq_pos_of_pos hkc_pos) hden_pos
    rw [abs_of_pos hy_pos, div_lt_one hden_pos]
    linarith [sq_pos_of_pos hm]
  have heuler := Real.ordinaryHypergeometric_eq_euler_integral (-1 / 2 : ℝ)
    (a := (1 : ℝ)) (c := (d : ℝ) / 2 + 1) (x := y)
    one_pos (by linarith) hy_abs
  have hgamma : Real.Gamma ((d : ℝ) / 2 + 1) /
      (Real.Gamma 1 * Real.Gamma ((d : ℝ) / 2 + 1 - 1)) = (d : ℝ) / 2 := by
    have hGne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring, Real.Gamma_one, one_mul,
      Real.Gamma_add_one (by positivity)]
    field_simp [hGne]
  have hint_sub : (∫ t in (0 : ℝ)..1,
      t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((d : ℝ) / 2 + 1 - 1 - 1) * (1 - y * t) ^ (-(-1 / 2 : ℝ))) =
      ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - u)) ^ (1 / 2 : ℝ) := by
    have h1 : (∫ t in (0 : ℝ)..1,
        t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((d : ℝ) / 2 + 1 - 1 - 1) *
          (1 - y * t) ^ (-(-1 / 2 : ℝ))) =
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - (1 - t))) ^ (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [sub_self, Real.rpow_zero, one_mul,
        show (d : ℝ) / 2 + 1 - 1 - 1 = (d : ℝ) / 2 - 1 by ring,
        show -(-1 / 2 : ℝ) = 1 / 2 by ring, sub_sub_cancel]
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun u ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - u)) ^ (1 / 2 : ℝ)) 1]
    norm_num
  have hmul_in : (√(kc ^ 2 + m ^ 2) / m) *
      ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - u)) ^ (1 / 2 : ℝ) =
      ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (√(kc ^ 2 * u + m ^ 2) / m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hlin : 1 - y * (1 - u) = (kc ^ 2 * u + m ^ 2) / (kc ^ 2 + m ^ 2) := by
      simp only [y]
      field_simp [hden_pos.ne']
      ring
    have hnum_nn : 0 ≤ kc ^ 2 * u + m ^ 2 := by
      have : 0 ≤ kc ^ 2 * u := mul_nonneg (sq_nonneg kc) hu.1
      positivity
    rw [← Real.sqrt_eq_rpow, hlin, Real.sqrt_div hnum_nn]
    have hsq_ne : √(kc ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    field_simp [hm.ne', hsq_ne]
  have hchg : (∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (√(kc ^ 2 * u + m ^ 2) / m)) =
      (2 / (m * kc ^ d)) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) := by
    let φ : ℝ → ℝ := fun k ↦ (k / kc) ^ 2
    let φ' : ℝ → ℝ := fun k ↦ 2 * k / kc ^ 2
    let g : ℝ → ℝ := fun u ↦ u ^ ((d : ℝ) / 2 - 1) * (√(kc ^ 2 * u + m ^ 2) / m)
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := kc)
      (f := φ) (f' := φ') (g := g) (by fun_prop)
      (fun k _ ↦ by
        have hk : HasDerivAt (fun z : ℝ ↦ z / kc) (1 / kc) k := (hasDerivAt_id k).div_const kc
        convert hk.pow 2 using 1
        ring)
      (fun k hk ↦ by
        rw [min_eq_left hkc_pos.le, max_eq_right hkc_pos.le] at hk
        dsimp only [φ']
        have hk0 : 0 < k := hk.1
        positivity)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ kc = 1 := by simp [φ, div_self hkc_pos.ne']
    rw [hφ0, hφ1] at hsub
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_Ioo_of_le hkc_pos.le fun k hk ↦ ?_
    have hk_pos : 0 < k := hk.1
    have hq_pos : 0 < k / kc := div_pos hk_pos hkc_pos
    have hpow1 : ((k / kc) ^ 2) ^ ((d : ℝ) / 2 - 1) = (k / kc) ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast (k / kc) 2, ← Real.rpow_mul hq_pos.le]
      congr 1
      ring
    have hpow2 : (k / kc) ^ ((d : ℝ) - 2) * (k / kc) = (k / kc) ^ (d - 1) := by
      nth_rw 2 [← Real.rpow_one (k / kc)]
      rw [← Real.rpow_add hq_pos, ← Real.rpow_natCast (k / kc) (d - 1),
        Nat.cast_sub hd, Nat.cast_one]
      congr 1
      ring
    have hkc_pow : kc ^ d = kc ^ (d - 1) * kc := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hsqrt_arg : kc ^ 2 * ((k / kc) ^ 2) + m ^ 2 = k ^ 2 + m ^ 2 := by
      field_simp [hkc_pos.ne']
    dsimp only [Function.comp_apply, g, φ, φ']
    rw [hpow1, hsqrt_arg]
    calc (k / kc) ^ ((d : ℝ) - 2) * (√(k ^ 2 + m ^ 2) / m) * (2 * k / kc ^ 2)
        = ((k / kc) ^ ((d : ℝ) - 2) * (k / kc)) * (2 / kc) * (√(k ^ 2 + m ^ 2) / m) := by
          field_simp [hkc_pos.ne', hm.ne']
      _ = (k / kc) ^ (d - 1) * (2 / kc) * (√(k ^ 2 + m ^ 2) / m) := by rw [hpow2]
      _ = (2 / (m * kc ^ d)) * (k ^ (d - 1) * √(k ^ 2 + m ^ 2)) := by
          rw [div_pow, hkc_pow]
          field_simp [hkc_pos.ne', hm.ne']
  have hpfaff : Real.ordinaryHypergeometricPfaff (-1 / 2 : ℝ) ((d : ℝ) / 2) ((2 + d : ℝ) / 2) x =
      (d / (m * kc ^ d)) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) := by
    rw [Real.ordinaryHypergeometricPfaff_def, h1x, harg,
      show (2 + (d : ℝ)) / 2 - (d : ℝ) / 2 = 1 by ring,
      show (2 + (d : ℝ)) / 2 = (d : ℝ) / 2 + 1 by ring,
      ordinaryHypergeometric_symm, heuler, hgamma, hint_sub]
    calc (√(kc ^ 2 + m ^ 2) / m) *
          ((d : ℝ) / 2 * ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - u)) ^ (1 / 2 : ℝ))
        = (d : ℝ) / 2 * ((√(kc ^ 2 + m ^ 2) / m) *
            ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - y * (1 - u)) ^ (1 / 2 : ℝ)) := by ring
      _ = (d : ℝ) / 2 *
            ((2 / (m * kc ^ d)) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2)) := by
          rw [hmul_in, hchg]
      _ = (d / (m * kc ^ d)) * ∫ k in (0 : ℝ)..kc, k ^ (d - 1) * √(k ^ 2 + m ^ 2) := by ring
  change _ = s * (m * kc ^ d / (2 * d)) * omegaD d *
    Real.ordinaryHypergeometricPfaff (-1 / 2 : ℝ) ((d : ℝ) / 2) ((2 + d : ℝ) / 2) x
  rw [hpfaff, naiveCutoffRadial_apply]
  have hkc_pow_ne : kc ^ d ≠ 0 := pow_ne_zero d hkc_pos.ne'
  field_simp [hm.ne', hd_pos.ne', hkc_pow_ne]

/-- Convergent-series hypergeometric form of `naiveCutoffRadial` when `0 ≤ k_c < m` and `d ≥ 1`
(Section IV.A, eq. `hyper`). -/
theorem naiveCutoffRadial_eq_hypergeometric {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    {m kc : ℝ} (hkc0 : 0 ≤ kc) (hkcm : kc < m) :
    naiveCutoffRadial d s m kc =
      s * (m * kc ^ d / (2 * d)) * omegaD d *
        ordinaryHypergeometric (-1 / 2 : ℝ) (d / 2 : ℝ) ((2 + d : ℝ) / 2)
          (-(kc ^ 2 / m ^ 2)) := by
  have hm : 0 < m := hkc0.trans_lt hkcm
  have hc : ∀ n : ℕ, ((2 + d : ℝ) / 2) + n ≠ 0 := fun n ↦ by positivity
  have hx1 : -1 < -(kc ^ 2 / m ^ 2) := by
    have hlt : kc ^ 2 / m ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hm)).mpr (by nlinarith)
    linarith
  have hx2 : -(kc ^ 2 / m ^ 2) < 1 / 2 := by
    have hnn : 0 ≤ kc ^ 2 / m ^ 2 := by positivity
    linarith
  rw [naiveCutoffRadial_eq_hypergeometricPfaff hd s hm hkc0,
    Real.ordinaryHypergeometricPfaff_eq_of_Ioo (-1 / 2 : ℝ) (d / 2 : ℝ) hc hx1 hx2]

/-! ### Exact closed forms in `D = 2, 3, 4` (`d = 1, 2, 3`) -/

private lemma add_sqrt_sq_add_sq_pos (k : ℝ) {m : ℝ} (hm : 0 < m) :
    0 < k + √(k ^ 2 + m ^ 2) := by
  rcases le_or_gt 0 k with hk | hk
  · have hsq : 0 < √(k ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
    linarith
  · have hlt : (-k) ^ 2 < k ^ 2 + m ^ 2 := by nlinarith
    have hsq : -k < √(k ^ 2 + m ^ 2) := Real.lt_sqrt_of_sq_lt hlt
    linarith

private lemma hasDerivAt_sqrt_sq_add_sq (k : ℝ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + m ^ 2)) (k / √(k ^ 2 + m ^ 2)) k := by
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + m ^ 2) (2 * k) k := by
    simpa using (hasDerivAt_pow 2 k).add_const (m ^ 2)
  convert hd.sqrt hpos.ne' using 1
  ring

private lemma hasDerivAt_log_add_sqrt_sq_add_sq (k : ℝ) {m : ℝ} (hm : 0 < m) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((x + √(x ^ 2 + m ^ 2)) / m))
      (1 / √(k ^ 2 + m ^ 2)) k := by
  have hsum_pos : 0 < k + √(k ^ 2 + m ^ 2) := add_sqrt_sq_add_sq_pos k hm
  have harg_ne : (k + √(k ^ 2 + m ^ 2)) / m ≠ 0 := (div_pos hsum_pos hm).ne'
  have hsq_ne : √(k ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : 0 < k ^ 2 + m ^ 2)).ne'
  have hd_arg : HasDerivAt (fun x : ℝ ↦ (x + √(x ^ 2 + m ^ 2)) / m)
      ((1 + k / √(k ^ 2 + m ^ 2)) / m) k :=
    ((hasDerivAt_id' k).fun_add (hasDerivAt_sqrt_sq_add_sq k hm)).div_const m
  convert hd_arg.log harg_ne using 1
  field_simp [hm.ne', hsq_ne, hsum_pos.ne']
  ring

/-- Exact closed form of the naive cutoff radial integral in `D = 2` (`d = 1`) for `m > 0`
(Section IV.A, eq. `rhoWein`). -/
theorem naiveCutoffRadial_one (s : ℝ) {m : ℝ} (hm : 0 < m) (kc : ℝ) :
    naiveCutoffRadial 1 s m kc =
      s / (4 * π) *
        (kc * √(kc ^ 2 + m ^ 2) + m ^ 2 * Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m)) := by
  let F : ℝ → ℝ := fun k ↦
    (1 / 2 : ℝ) * (k * √(k ^ 2 + m ^ 2) + m ^ 2 * Real.log ((k + √(k ^ 2 + m ^ 2)) / m))
  have hF : ∀ k ∈ Set.uIcc 0 kc, HasDerivAt F (k ^ (1 - 1) * √(k ^ 2 + m ^ 2)) k := by
    intro k _
    have hsq_pos : 0 < k ^ 2 + m ^ 2 := by positivity
    have hsq_ne : √(k ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    have hmul := (hasDerivAt_id' k).fun_mul (hasDerivAt_sqrt_sq_add_sq k hm)
    have hlog := (hasDerivAt_log_add_sqrt_sq_add_sq k hm).const_mul (m ^ 2)
    have hderiv := (hmul.fun_add hlog).const_mul (1 / 2 : ℝ)
    convert hderiv using 1
    rw [Nat.sub_self, pow_zero, one_mul]
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hsq_pos.le]
    ring
  have hint : IntervalIntegrable (fun k ↦ k ^ (1 - 1) * √(k ^ 2 + m ^ 2)) volume 0 kc :=
    (by fun_prop : Continuous fun k : ℝ ↦ k ^ (1 - 1) * √(k ^ 2 + m ^ 2)).intervalIntegrable 0 kc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF0 : F 0 = 0 := by
    simp [F, Real.sqrt_sq hm.le, div_self hm.ne']
  rw [naiveCutoffRadial_apply, omegaD_one, hftc, hF0, sub_zero]
  simp only [F]
  ring

/-- Exact closed form of the naive cutoff radial integral in `D = 3` (`d = 2`) for `m > 0`
(Section IV.A, eq. `rhoWein`). -/
theorem naiveCutoffRadial_two (s : ℝ) {m : ℝ} (hm : 0 < m) (kc : ℝ) :
    naiveCutoffRadial 2 s m kc =
      s / (12 * π) * ((kc ^ 2 + m ^ 2) ^ (3 / 2 : ℝ) - m ^ 3) := by
  let F : ℝ → ℝ := fun k ↦ (1 / 3 : ℝ) * (k ^ 2 + m ^ 2) ^ (3 / 2 : ℝ)
  have hF : ∀ k ∈ Set.uIcc 0 kc, HasDerivAt F (k ^ (2 - 1) * √(k ^ 2 + m ^ 2)) k := by
    intro k _
    have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + m ^ 2) (2 * k) k := by
      simpa using (hasDerivAt_pow 2 k).add_const (m ^ 2)
    have hrp := (hd.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul (1 / 3 : ℝ)
    convert hrp using 1
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    simp only [Nat.reduceSub, pow_one]
    ring
  have hint : IntervalIntegrable (fun k ↦ k ^ (2 - 1) * √(k ^ 2 + m ^ 2)) volume 0 kc :=
    (by fun_prop : Continuous fun k : ℝ ↦ k ^ (2 - 1) * √(k ^ 2 + m ^ 2)).intervalIntegrable 0 kc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF0 : F 0 = (1 / 3 : ℝ) * m ^ 3 := by
    dsimp only [F]
    rw [zero_pow (by decide : 2 ≠ 0), zero_add,
      ← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le]
    norm_num
  rw [naiveCutoffRadial_apply, omegaD_two, hftc, hF0]
  dsimp only [F]
  ring

/-- Exact closed form of the naive cutoff radial integral in `D = 4` (`d = 3`) for `m > 0`
(Section IV.A, eq. `rhoWein`). -/
theorem naiveCutoffRadial_three (s : ℝ) {m : ℝ} (hm : 0 < m) (kc : ℝ) :
    naiveCutoffRadial 3 s m kc =
      s / (32 * π ^ 2) *
        (kc * (2 * kc ^ 2 + m ^ 2) * √(kc ^ 2 + m ^ 2) -
          m ^ 4 * Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m)) := by
  let F : ℝ → ℝ := fun k ↦
    (1 / 8 : ℝ) *
      (k * (2 * k ^ 2 + m ^ 2) * √(k ^ 2 + m ^ 2) -
        m ^ 4 * Real.log ((k + √(k ^ 2 + m ^ 2)) / m))
  have hF : ∀ k ∈ Set.uIcc 0 kc, HasDerivAt F (k ^ (3 - 1) * √(k ^ 2 + m ^ 2)) k := by
    intro k _
    have hsq_pos : 0 < k ^ 2 + m ^ 2 := by positivity
    have hsq_ne : √(k ^ 2 + m ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (2 * x ^ 2 + m ^ 2))
        (1 * (2 * k ^ 2 + m ^ 2) + k * (2 * (2 * k))) k := by
      have hd2 := ((hasDerivAt_pow 2 k).const_mul 2).add_const (m ^ 2)
      convert (hasDerivAt_id' k).fun_mul hd2 using 2
      simp
    have hmul := hpoly.fun_mul (hasDerivAt_sqrt_sq_add_sq k hm)
    have hlog := (hasDerivAt_log_add_sqrt_sq_add_sq k hm).const_mul (m ^ 4)
    have hderiv := (hmul.fun_sub hlog).const_mul (1 / 8 : ℝ)
    convert hderiv using 1
    simp only [Nat.reduceSub]
    field_simp [hsq_ne]
    rw [Real.sq_sqrt hsq_pos.le]
    ring
  have hint : IntervalIntegrable (fun k ↦ k ^ (3 - 1) * √(k ^ 2 + m ^ 2)) volume 0 kc :=
    (by fun_prop : Continuous fun k : ℝ ↦ k ^ (3 - 1) * √(k ^ 2 + m ^ 2)).intervalIntegrable 0 kc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF0 : F 0 = 0 := by
    simp [F, Real.sqrt_sq hm.le, div_self hm.ne']
  rw [naiveCutoffRadial_apply, omegaD_three, hftc, hF0, sub_zero]
  simp only [F]
  ring

/-! ### Large-`k_c` asymptotics in `D = 2, 3, 4` (second eq. `rhoWein`) -/

private lemma sqrt_sq_add_sq_eq {kc : ℝ} (hkc : 0 < kc) (m : ℝ) :
    √(kc ^ 2 + m ^ 2) = kc * √(1 + m ^ 2 / kc ^ 2) := by
  have h1 : kc ^ 2 + m ^ 2 = kc ^ 2 * (1 + m ^ 2 / kc ^ 2) := by
    field_simp [hkc.ne']
  rw [h1, Real.sqrt_mul (sq_nonneg kc), Real.sqrt_sq hkc.le]

private lemma rpow_neg_two_eq (kc : ℝ) : kc ^ (-2 : ℝ) = (kc ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two, ← sq]

private lemma one_add_sub_order2_le_sqrt {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    1 + u / 2 - u ^ 2 / 8 ≤ √(1 + u) := by
  have hnn : 0 ≤ 1 + u / 2 - u ^ 2 / 8 := by nlinarith
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  have hdiff : (1 + u / 2 - u ^ 2 / 8) ^ 2 - (1 + u) = -(u ^ 3 * (8 - u) / 64) := by ring
  have h8 : 0 ≤ u ^ 3 * (8 - u) / 64 := by
    have : 0 ≤ 8 - u := by linarith
    positivity
  linarith

private lemma abs_sqrt_one_add_sub_order1_le {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    |√(1 + u) - (1 + u / 2)| ≤ u ^ 2 / 8 := by
  have hlower := one_add_sub_order2_le_sqrt hu0 hu2
  have hupper : √(1 + u) ≤ 1 + u / 2 := by
    have hnn : 0 ≤ 1 + u / 2 := by linarith
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma abs_sqrt_one_add_sub_order2_le {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    |√(1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ u ^ 3 / 16 := by
  have hlower := one_add_sub_order2_le_sqrt hu0 hu2
  have hupper : √(1 + u) ≤ 1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 := by
    have hnn : 0 ≤ 1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16 := by
      have : 0 ≤ u ^ 3 / 16 := by positivity
      nlinarith
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hdiff : (1 + u / 2 - u ^ 2 / 8 + u ^ 3 / 16) ^ 2 - (1 + u) =
        u ^ 4 / 64 * ((u / 2 - 1) ^ 2 + 4) := by ring
    have hpos : 0 ≤ u ^ 4 / 64 * ((u / 2 - 1) ^ 2 + 4) := by positivity
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma abs_log_add_sqrt_sub_le {kc m : ℝ} (hkc : 0 < kc) (hm : 0 < m) :
    |Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m)| ≤
      m ^ 2 / 4 * kc ^ (-2 : ℝ) := by
  let u : ℝ := m ^ 2 / kc ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hfac : (kc + √(kc ^ 2 + m ^ 2)) / m = (2 * kc / m) * ((1 + √(1 + u)) / 2) := by
    rw [sqrt_sq_add_sq_eq hkc m]
    ring
  have h1_pos : 0 < 2 * kc / m := by positivity
  have h2_ge : 1 ≤ (1 + √(1 + u)) / 2 := by
    have : 1 ≤ √(1 + u) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have h2_pos : 0 < (1 + √(1 + u)) / 2 := by linarith
  have hlog_eq : Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m) =
      Real.log ((1 + √(1 + u)) / 2) := by
    rw [hfac, Real.log_mul h1_pos.ne' h2_pos.ne']
    ring
  have hlog_nn : 0 ≤ Real.log ((1 + √(1 + u)) / 2) := Real.log_nonneg h2_ge
  have hlog_le : Real.log ((1 + √(1 + u)) / 2) ≤ u / 4 := by
    have h1 := Real.log_le_sub_one_of_pos h2_pos
    have hsqrt_le : √(1 + u) ≤ 1 + u / 2 := by
      have hnn : 0 ≤ 1 + u / 2 := by linarith
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  rw [hlog_eq, abs_of_nonneg hlog_nn, rpow_neg_two_eq]
  simpa [u, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hlog_le

/-- Sharp `k_c → ∞` asymptotic expansion in `D = 2` (`d = 1`) for `m > 0`, retaining the `O(1)`
constant `s m^2 / (8 π)` with `O(k_c^{-2})` remainder (Section IV.A, second eq. `rhoWein`). -/
theorem naiveCutoffRadial_one_isBigO (s : ℝ) {m : ℝ} (hm : 0 < m) :
    (fun kc : ℝ ↦ naiveCutoffRadial 1 s m kc -
      s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m) + m ^ 2 / (8 * π)))
      =O[atTop] fun kc : ℝ ↦ kc ^ (-2 : ℝ) := by
  let C : ℝ := |s| / (4 * π) * (m ^ 4 / 8 + m ^ 4 / 4)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 1 m)] with kc hkc
  have hkcm : m ≤ kc := (le_max_right 1 m).trans hkc
  have hkc_pos : 0 < kc := by linarith
  let u : ℝ := m ^ 2 / kc ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ 2 := by
    have hsq : m ^ 2 ≤ kc ^ 2 := by nlinarith
    exact ((div_le_one (sq_pos_of_pos hkc_pos)).mpr hsq).trans (by norm_num)
  have hterm1 : |kc * √(kc ^ 2 + m ^ 2) - (kc ^ 2 + m ^ 2 / 2)| ≤
      m ^ 4 / 8 * kc ^ (-2 : ℝ) := by
    have heq : kc * √(kc ^ 2 + m ^ 2) - (kc ^ 2 + m ^ 2 / 2) =
        kc ^ 2 * (√(1 + u) - (1 + u / 2)) := by
      rw [sqrt_sq_add_sq_eq hkc_pos m]
      simp only [u]
      field_simp [hkc_pos.ne']
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg kc)]
    refine (mul_le_mul_of_nonneg_left (abs_sqrt_one_add_sub_order1_le hu0 hu2)
      (sq_nonneg kc)).trans_eq ?_
    rw [rpow_neg_two_eq]
    simp only [u]
    field_simp [hkc_pos.ne']
  have hterm2 := abs_log_add_sqrt_sub_le hkc_pos hm
  have hdiff : naiveCutoffRadial 1 s m kc -
      s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m) + m ^ 2 / (8 * π)) =
      s / (4 * π) *
        ((kc * √(kc ^ 2 + m ^ 2) - (kc ^ 2 + m ^ 2 / 2)) +
          m ^ 2 * (Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m))) := by
    rw [naiveCutoffRadial_one s hm kc]
    ring
  have hrpow_nn : 0 ≤ kc ^ (-2 : ℝ) := Real.rpow_nonneg hkc_pos.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nn, hdiff, abs_mul,
    abs_div, abs_of_pos (by positivity : 0 < 4 * π)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
  calc |s| / (4 * π) * (|kc * √(kc ^ 2 + m ^ 2) - (kc ^ 2 + m ^ 2 / 2)| +
          m ^ 2 * |Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m)|)
      ≤ |s| / (4 * π) * (m ^ 4 / 8 * kc ^ (-2 : ℝ) + m ^ 2 * (m ^ 2 / 4 * kc ^ (-2 : ℝ))) := by
        gcongr
    _ = C * kc ^ (-2 : ℝ) := by
        simp only [C]
        ring

/-- Corollary in `D = 2` (`d = 1`) matching the paper's display (Section IV.A, eq. `rhoWein`)
with `O(1)` remainder when the constant `s m^2 / (8 π)` is dropped. -/
theorem naiveCutoffRadial_one_isBigO_one (s : ℝ) {m : ℝ} (hm : 0 < m) :
    (fun kc : ℝ ↦ naiveCutoffRadial 1 s m kc -
      s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m)))
      =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  have h1 : (fun kc : ℝ ↦ naiveCutoffRadial 1 s m kc -
      s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m) + m ^ 2 / (8 * π)))
      =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    (naiveCutoffRadial_one_isBigO s hm).trans_tendsto_nhds ℝ
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 := Asymptotics.isBigO_const_one (F := ℝ) (s * (m ^ 2 / (8 * π))) (atTop : Filter ℝ)
  refine (h1.add h2).congr_left fun kc ↦ ?_
  ring

/-- Sharp `k_c → ∞` asymptotic expansion in `D = 3` (`d = 2`) for `m > 0`, retaining the linear
`s m^2 k_c / (8 π)` term and cutoff-independent `s (-m^3 / (12 π))` term with `O(k_c^{-1})`
remainder (Section IV.A, second eq. `rhoWein`). -/
theorem naiveCutoffRadial_two_isBigO (s : ℝ) {m : ℝ} (hm : 0 < m) :
    (fun kc : ℝ ↦ naiveCutoffRadial 2 s m kc -
      s * (kc ^ 3 / (12 * π) + m ^ 2 * kc / (8 * π) - m ^ 3 / (12 * π)))
      =O[atTop] fun kc : ℝ ↦ kc ^ (-1 : ℝ) := by
  let C : ℝ := |s| / (12 * π) * (m ^ 4 / 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with kc hkc1
  have hkc_pos : 0 < kc := by linarith
  let u : ℝ := m ^ 2 / kc ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hlower : 1 + 3 / 2 * u ≤ (1 + u) * √(1 + u) := by
    have h1 : 0 ≤ 1 + 3 / 2 * u := by linarith
    have h2 : 0 ≤ (1 + u) * √(1 + u) := by positivity
    rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, mul_pow, Real.sq_sqrt (by linarith)]
    apply Real.sqrt_le_sqrt
    have : (1 + u) ^ 2 * (1 + u) - (1 + 3 / 2 * u) ^ 2 = 3 / 4 * u ^ 2 + u ^ 3 := by ring
    have hpos : 0 ≤ 3 / 4 * u ^ 2 + u ^ 3 := by positivity
    linarith
  have hupper : (1 + u) * √(1 + u) ≤ 1 + 3 / 2 * u + u ^ 2 / 2 := by
    have hsqrt_le : √(1 + u) ≤ 1 + u / 2 := by
      have hnn : 0 ≤ 1 + u / 2 := by linarith
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt (by nlinarith)
    calc (1 + u) * √(1 + u)
        ≤ (1 + u) * (1 + u / 2) := mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
      _ = 1 + 3 / 2 * u + u ^ 2 / 2 := by ring
  have hpow32 : (kc ^ 2 + m ^ 2) ^ (3 / 2 : ℝ) = kc ^ 3 * ((1 + u) * √(1 + u)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, sqrt_sq_add_sq_eq hkc_pos m]
    simp only [u]
    field_simp [hkc_pos.ne']
  have hdiff : naiveCutoffRadial 2 s m kc -
      s * (kc ^ 3 / (12 * π) + m ^ 2 * kc / (8 * π) - m ^ 3 / (12 * π)) =
      s / (12 * π) * (kc ^ 3 * ((1 + u) * √(1 + u) - (1 + 3 / 2 * u))) := by
    rw [naiveCutoffRadial_two s hm kc, hpow32]
    simp only [u]
    field_simp [hkc_pos.ne', Real.pi_ne_zero]
    ring
  have hrpow_nn : 0 ≤ kc ^ (-1 : ℝ) := Real.rpow_nonneg hkc_pos.le _
  have hrem_nn : 0 ≤ (1 + u) * √(1 + u) - (1 + 3 / 2 * u) := sub_nonneg.mpr hlower
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nn, hdiff, abs_mul,
    abs_div, abs_of_pos (by positivity : 0 < 12 * π), abs_mul,
    abs_of_nonneg (pow_nonneg hkc_pos.le 3), abs_of_nonneg hrem_nn]
  calc |s| / (12 * π) * (kc ^ 3 * ((1 + u) * √(1 + u) - (1 + 3 / 2 * u)))
      ≤ |s| / (12 * π) * (kc ^ 3 * (u ^ 2 / 2)) := by
        gcongr
        linarith
    _ = C * kc ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        simp only [C, u]
        field_simp [hkc_pos.ne', Real.pi_ne_zero]

/-- Sharp `k_c → ∞` asymptotic expansion in `D = 4` (`d = 3`) for `m > 0`, retaining the quadratic
`s m^2 k_c^2 / (16 π^2)` term and `O(1)` constant `s m^4 / (128 π^2)` with `O(k_c^{-2})`
remainder (Section IV.A, second eq. `rhoWein`). -/
theorem naiveCutoffRadial_three_isBigO (s : ℝ) {m : ℝ} (hm : 0 < m) :
    (fun kc : ℝ ↦ naiveCutoffRadial 3 s m kc -
      s * (kc ^ 4 / (16 * π ^ 2) + m ^ 2 * kc ^ 2 / (16 * π ^ 2) -
        m ^ 4 / (32 * π ^ 2) * Real.log (2 * kc / m) + m ^ 4 / (128 * π ^ 2)))
      =O[atTop] fun kc : ℝ ↦ kc ^ (-2 : ℝ) := by
  let C : ℝ := |s| / (32 * π ^ 2) * (5 / 16 * m ^ 6 + m ^ 6 / 4)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max 1 m)] with kc hkc
  have hkcm : m ≤ kc := (le_max_right 1 m).trans hkc
  have hkc_pos : 0 < kc := by linarith
  let u : ℝ := m ^ 2 / kc ^ 2
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have hsq : m ^ 2 ≤ kc ^ 2 := by nlinarith
    exact (div_le_one (sq_pos_of_pos hkc_pos)).mpr hsq
  have hu2 : u ≤ 2 := hu1.trans (by norm_num)
  have hterm1 : |kc * (2 * kc ^ 2 + m ^ 2) * √(kc ^ 2 + m ^ 2) -
      (2 * kc ^ 4 + 2 * m ^ 2 * kc ^ 2 + m ^ 4 / 4)| ≤
      5 / 16 * m ^ 6 * kc ^ (-2 : ℝ) := by
    have heq : kc * (2 * kc ^ 2 + m ^ 2) * √(kc ^ 2 + m ^ 2) -
        (2 * kc ^ 4 + 2 * m ^ 2 * kc ^ 2 + m ^ 4 / 4) =
        kc ^ 4 * ((2 + u) * (√(1 + u) - (1 + u / 2 - u ^ 2 / 8)) - u ^ 3 / 8) := by
      rw [sqrt_sq_add_sq_eq hkc_pos m]
      simp only [u]
      field_simp [hkc_pos.ne']
      ring
    have htri : |(2 + u) * (√(1 + u) - (1 + u / 2 - u ^ 2 / 8)) - u ^ 3 / 8| ≤
        3 * (u ^ 3 / 16) + u ^ 3 / 8 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 + u),
        abs_of_nonneg (by positivity : 0 ≤ u ^ 3 / 8)]
      have h2u : 2 + u ≤ 3 := by linarith
      have hmul : (2 + u) * |√(1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ 3 * (u ^ 3 / 16) :=
        mul_le_mul h2u (abs_sqrt_one_add_sub_order2_le hu0 hu2) (abs_nonneg _) (by positivity)
      linarith
    rw [heq, abs_mul, abs_of_nonneg (pow_nonneg hkc_pos.le 4)]
    refine (mul_le_mul_of_nonneg_left htri (pow_nonneg hkc_pos.le 4)).trans_eq ?_
    rw [rpow_neg_two_eq]
    simp only [u]
    field_simp [hkc_pos.ne']
    ring
  have hterm2 := abs_log_add_sqrt_sub_le hkc_pos hm
  have hdiff : naiveCutoffRadial 3 s m kc -
      s * (kc ^ 4 / (16 * π ^ 2) + m ^ 2 * kc ^ 2 / (16 * π ^ 2) -
        m ^ 4 / (32 * π ^ 2) * Real.log (2 * kc / m) + m ^ 4 / (128 * π ^ 2)) =
      s / (32 * π ^ 2) *
        ((kc * (2 * kc ^ 2 + m ^ 2) * √(kc ^ 2 + m ^ 2) -
            (2 * kc ^ 4 + 2 * m ^ 2 * kc ^ 2 + m ^ 4 / 4)) -
          m ^ 4 * (Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m))) := by
    rw [naiveCutoffRadial_three s hm kc]
    ring
  have hrpow_nn : 0 ≤ kc ^ (-2 : ℝ) := Real.rpow_nonneg hkc_pos.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrpow_nn, hdiff, abs_mul,
    abs_div, abs_of_pos (by positivity : 0 < 32 * π ^ 2)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hm.le 4)]
  calc |s| / (32 * π ^ 2) *
        (|kc * (2 * kc ^ 2 + m ^ 2) * √(kc ^ 2 + m ^ 2) -
            (2 * kc ^ 4 + 2 * m ^ 2 * kc ^ 2 + m ^ 4 / 4)| +
          m ^ 4 * |Real.log ((kc + √(kc ^ 2 + m ^ 2)) / m) - Real.log (2 * kc / m)|)
      ≤ |s| / (32 * π ^ 2) *
          (5 / 16 * m ^ 6 * kc ^ (-2 : ℝ) + m ^ 4 * (m ^ 2 / 4 * kc ^ (-2 : ℝ))) := by gcongr
    _ = C * kc ^ (-2 : ℝ) := by
        simp only [C]
        ring

/-- In `D = 3` (`d = 2`), the cutoff-independent finite piece `s * (-m ^ 3 / (12 * π))` of
`naiveCutoffRadial 2 s m kc` has the opposite sign to `s * m ^ 3 / (12 * π)` (Section IV.A,
eq. `rhoWein`, vs. the regularized `D = 3` vacuum energy in Section IV.B). -/
theorem naiveCutoffRadial_two_finite_term_sign {s m : ℝ} (hm : 0 < m) :
    s * (-m ^ 3 / (12 * π)) = -(s * m ^ 3 / (12 * π)) ∧
      (0 < s → s * (-m ^ 3 / (12 * π)) < 0 ∧ 0 < s * m ^ 3 / (12 * π)) ∧
      (s < 0 → s * m ^ 3 / (12 * π) < 0 ∧ 0 < s * (-m ^ 3 / (12 * π))) := by
  have hbase : 0 < m ^ 3 / (12 * π) := by positivity
  have hneg : s * (-m ^ 3 / (12 * π)) = -(s * (m ^ 3 / (12 * π))) := by ring
  have hpos : s * m ^ 3 / (12 * π) = s * (m ^ 3 / (12 * π)) := by ring
  refine ⟨by ring, ?_, ?_⟩
  · intro hs
    rw [hneg, hpos]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hs
    rw [hneg, hpos]
    exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2404_02350
