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
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2404_02350.AffineToda
public import Papers.arxiv_2404_02350.HeatKernel
public import Papers.arxiv_2404_02350.Integrable2D
public import Papers.arxiv_2404_02350.NaiveCutoff
public import Papers.arxiv_2404_02350.ThermalAsymptotics
public import Papers.arxiv_2404_02350.ThermalChannelThreeD

import PaperLib.NumberTheory.LSeries.HurwitzIdentities.Multiplication
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Standard-Lean-Axioms Errata Counterexamples (`arXiv:2404.02350v1`)

This module formalizes counterexamples and discrepancy witnesses for all compiled source
discrepancies
identified in André LeClair, *Thermodynamic formulation of vacuum energy density in flat spacetime
and potential implications for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024),
using only standard Lean axioms (`0` `sorry`s, `0` megatheorems):

- **Section IV.A (`rhoWein`)**: omitted `O(1)` constant in `D = 2` (`erratum_rhoWein_twoD`) and
  omitted subleading `k_c` and `k_c^2` divergences in `D = 3, 4` (`erratum_rhoWein_threeD`,
  `erratum_rhoWein_fourD`).
- **Section IV.B (`Free2`)**: literal momentum rescaling `k ↦ 2 π k / β` mismatching eq. `Free2`
  by `(2 π)^{-d}` (`erratum_freeEnergyThermal_rescaling`).
- **Section IV.B (`Koasym`)**: sharp bound `expIntegralE1_sub_besselK_zero_le` and refutation of
  `O(r^2)` remainder in `K_0(n r)` (`erratum_besselK_zero_not_isBigO_sq`).
- **Section IV.B–C (`sumn4`, `fermion1`)**: fermion `s = -1` zeta-vs-eta regularization
  discrepancy (`erratum_sumn4_fermion`) and Hurwitz `s = 1` shift discrepancy `4 log 2`
  (`erratum_fermion1_hurwitz`).
- **Section IV.B (`cofr`, `rhovac2D`, `sumn2`, `3D2`, `c4D2`, `rhovac4D`)**: missing linear/cubic
  terms for `D = 2, 4` bosons, fermion `log(π / r)` vs `log(4 π / r)` mismatch, `log 2 ≠ 1/4`,
  and missing `D = 3` `r^2 log r` / `r^2` coefficients.
- **Section IV.C (`D2Boson3`, `D2Boson4`, `4Dc`)**: coefficient, sign, and zero-mode typos.
- **Sections V.C–VI (`shGasym`, `cQCDfit`)**: sign errors in the `N = 1` sinh-Gordon weak-coupling
  expansion (`erratum_shGasym_signs`, `erratum_shGasym_signs_quartic`) and `41.72` vs `42.72` prose
  mismatch (`erratum_cQCDfit_prose_mismatch`).
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Complex Filter MeasureTheory Real Set
open scoped Topology

private lemma not_isBigO_pow_mul_of_ne_zero {c : ℝ} (hc : c ≠ 0) {k m : ℕ} (hkm : k < m) :
    ¬ ((fun r : ℝ ↦ c * r ^ k) =O[𝓝[>] 0] fun r : ℝ ↦ r ^ m) := by
  intro hO
  obtain ⟨C, hC_ev⟩ := hO.bound
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hC_ev
  obtain ⟨δ, hδ, hC⟩ := hC_ev
  set C0 : ℝ := max C 0
  set r : ℝ := min (δ / 2) (min (1 / 2) (|c| / (2 * (C0 + 1))))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (lt_min (by norm_num) (by positivity))
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_one : r < 1 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hr_bound : ‖c * r ^ k‖ ≤ C * ‖r ^ m‖ := hC ⟨hr_pos, hr_lt_δ⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos k),
    abs_of_pos (pow_pos hr_pos m)] at hr_bound
  have hpow : r ^ m ≤ r ^ k * r := by
    rw [show m = k + (m - k) by omega, pow_add]
    have hmk : 1 ≤ m - k := by omega
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hr_pos.le hr_lt_one.le hmk).trans_eq (pow_one r))
      (pow_nonneg hr_pos.le k)
  have h1 : |c| * r ^ k ≤ C0 * (r ^ k * r) := by
    calc |c| * r ^ k ≤ C * r ^ m := hr_bound
      _ ≤ C0 * r ^ m := mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr_pos.le m)
      _ ≤ C0 * (r ^ k * r) := mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
  have h2 : |c| ≤ C0 * r :=
    le_of_mul_le_mul_right (h1.trans_eq (by ring)) (pow_pos hr_pos k)
  have hr_le_c : r ≤ |c| / (2 * (C0 + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h3 : C0 * r < |c| := by
    have hpos : 0 < |c| := abs_pos.mpr hc
    have hd : 0 < C0 + 1 := by linarith [le_max_right C 0]
    calc C0 * r ≤ C0 * (|c| / (2 * (C0 + 1))) :=
          mul_le_mul_of_nonneg_left hr_le_c (le_max_right C 0)
      _ < (C0 + 1) * (|c| / (C0 + 1)) := by
          have hhalf : |c| / (2 * (C0 + 1)) < |c| / (C0 + 1) :=
            div_lt_div_of_pos_left hpos hd (by linarith)
          exact mul_lt_mul' (by linarith) hhalf (by positivity) hd
      _ = |c| := mul_div_cancel₀ _ hd.ne'
  linarith

/-! ### Section IV.A: Naive momentum cutoff (`eq. rhoWein`) -/

/-- Discrepancy in `D = 2` eq. `rhoWein` (`CCDefined.tex:743`): omitting the `O(1)` term
`s m^2 / (8 π)` leaves a non-zero limit as `k_c → ∞`. -/
theorem erratum_rhoWein_twoD {s m : ℝ} (hs : s ≠ 0) (hm : 0 < m) :
    ¬ Tendsto (fun kc : ℝ ↦ naiveCutoffRadial 1 s m kc -
        s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m)))
      atTop (𝓝 0) := by
  intro hlim
  have hsharp :
      Tendsto (fun kc : ℝ ↦ naiveCutoffRadial 1 s m kc -
          s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m) + m ^ 2 / (8 * π)))
        atTop (𝓝 0) :=
    (naiveCutoffRadial_one_isBigO s hm).trans_tendsto
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  have hsub := hlim.sub hsharp
  rw [sub_zero] at hsub
  have hconst :
      (fun kc : ℝ ↦ (naiveCutoffRadial 1 s m kc -
          s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m))) -
          (naiveCutoffRadial 1 s m kc -
          s * (kc ^ 2 / (4 * π) + m ^ 2 / (4 * π) * Real.log (2 * kc / m) + m ^ 2 / (8 * π)))) =
        fun _ : ℝ ↦ s * (m ^ 2 / (8 * π)) := by
    ext kc; ring
  rw [hconst] at hsub
  have hzero : s * (m ^ 2 / (8 * π)) = 0 := tendsto_nhds_unique tendsto_const_nhds hsub
  have hm2 : m ^ 2 / (8 * π) ≠ 0 := div_ne_zero (sq_pos_of_pos hm).ne' (by positivity)
  exact (mul_eq_zero.mp hzero).elim hs hm2

/-- Discrepancy in `D = 3` eq. `rhoWein` (`CCDefined.tex:745`): omitting the linear divergence
`s m^2 k_c / (8 π)` leaves an unbounded remainder as `k_c → ∞`. -/
theorem erratum_rhoWein_threeD {s m : ℝ} (hs : s ≠ 0) (hm : 0 < m) :
    ¬ ((fun kc : ℝ ↦ naiveCutoffRadial 2 s m kc -
        s * (kc ^ 3 / (12 * π) - m ^ 3 / (12 * π))) =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hO
  have hrem :
      (fun kc : ℝ ↦ naiveCutoffRadial 2 s m kc -
          s * (kc ^ 3 / (12 * π) + m ^ 2 * kc / (8 * π) - m ^ 3 / (12 * π)))
        =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    (naiveCutoffRadial_two_isBigO s hm).trans_tendsto_nhds ℝ
      (tendsto_rpow_neg_atTop one_pos)
  have hlin : (fun kc : ℝ ↦ (s * m ^ 2 / (8 * π)) * kc) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    refine (hO.sub hrem).congr_left fun kc ↦ ?_
    ring
  obtain ⟨C, hC_ev⟩ := hlin.bound
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨K, hK⟩ := hC_ev
  have hc_pos : 0 < |s * m ^ 2 / (8 * π)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero hs (sq_pos_of_pos hm).ne') (by positivity))
  set kc : ℝ := max K ((max C 0 + 1) / |s * m ^ 2 / (8 * π)| + 1)
  have hkc_pos : 0 < kc := lt_of_lt_of_le (by positivity) (le_max_right K _)
  have hbd := hK kc (le_max_left _ _)
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul, abs_of_pos hkc_pos] at hbd
  have hgt : max C 0 + 1 ≤ |s * m ^ 2 / (8 * π)| * kc := by
    have hle : (max C 0 + 1) / |s * m ^ 2 / (8 * π)| ≤ kc :=
      (by linarith : (max C 0 + 1) / |s * m ^ 2 / (8 * π)| ≤
        (max C 0 + 1) / |s * m ^ 2 / (8 * π)| + 1).trans (le_max_right _ _)
    calc max C 0 + 1 = |s * m ^ 2 / (8 * π)| * ((max C 0 + 1) / |s * m ^ 2 / (8 * π)|) := by
          field_simp [hc_pos.ne']
      _ ≤ |s * m ^ 2 / (8 * π)| * kc := mul_le_mul_of_nonneg_left hle hc_pos.le
  linarith [le_max_left C 0]

/-- Discrepancy in `D = 4` eq. `rhoWein` (`CCDefined.tex:747`): omitting the quadratic divergence
`s m^2 k_c^2 / (16 π^2)` leaves an unbounded remainder as `k_c → ∞`. -/
theorem erratum_rhoWein_fourD {s m : ℝ} (hs : s ≠ 0) (hm : 0 < m) :
    ¬ ((fun kc : ℝ ↦ naiveCutoffRadial 3 s m kc -
        s * (kc ^ 4 / (16 * π ^ 2) - m ^ 4 / (32 * π ^ 2) * Real.log (2 * kc / m)))
      =O[atTop] fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hO
  have hrem :
      (fun kc : ℝ ↦ naiveCutoffRadial 3 s m kc -
          s * (kc ^ 4 / (16 * π ^ 2) + m ^ 2 * kc ^ 2 / (16 * π ^ 2) -
            m ^ 4 / (32 * π ^ 2) * Real.log (2 * kc / m) + m ^ 4 / (128 * π ^ 2)))
        =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    (naiveCutoffRadial_three_isBigO s hm).trans_tendsto_nhds ℝ
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  have hconst :=
    Asymptotics.isBigO_const_one (F := ℝ) (s * m ^ 4 / (128 * π ^ 2)) (atTop : Filter ℝ)
  have hquad :
      (fun kc : ℝ ↦ (s * m ^ 2 / (16 * π ^ 2)) * kc ^ 2) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    refine ((hO.sub hrem).sub hconst).congr_left fun kc ↦ ?_
    ring
  obtain ⟨C, hC_ev⟩ := hquad.bound
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨K, hK⟩ := hC_ev
  have hc_pos : 0 < |s * m ^ 2 / (16 * π ^ 2)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero hs (sq_pos_of_pos hm).ne') (by positivity))
  set kc : ℝ := max (max K 1) ((max C 0 + 1) / |s * m ^ 2 / (16 * π ^ 2)| + 1)
  have hkc_ge_K : K ≤ kc := (le_max_left K 1).trans (le_max_left _ _)
  have hkc_ge_1 : 1 ≤ kc := (le_max_right K 1).trans (le_max_left _ _)
  have hkc_pos : 0 < kc := by linarith
  have hbd := hK kc hkc_ge_K
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_mul, abs_of_pos (pow_pos hkc_pos 2)] at hbd
  have hkc_le_sq : kc ≤ kc ^ 2 := by nlinarith
  have hgt : max C 0 + 1 ≤ |s * m ^ 2 / (16 * π ^ 2)| * kc ^ 2 := by
    have hle : (max C 0 + 1) / |s * m ^ 2 / (16 * π ^ 2)| ≤ kc ^ 2 :=
      ((by linarith : (max C 0 + 1) / |s * m ^ 2 / (16 * π ^ 2)| ≤
        (max C 0 + 1) / |s * m ^ 2 / (16 * π ^ 2)| + 1).trans (le_max_right _ _)).trans hkc_le_sq
    calc max C 0 + 1 =
          |s * m ^ 2 / (16 * π ^ 2)| * ((max C 0 + 1) / |s * m ^ 2 / (16 * π ^ 2)|) := by
          field_simp [hc_pos.ne']
      _ ≤ |s * m ^ 2 / (16 * π ^ 2)| * kc ^ 2 := mul_le_mul_of_nonneg_left hle hc_pos.le
  linarith [le_max_left C 0]

/-! ### Section IV.B: Rescaling in `Free2` (`CCDefined.tex:770–774`) -/

/-- Applying the stated rescaling `k ↦ 2 π k / β` while retaining `Ω_d` gives `(2 π)^{-d}`
times `freeEnergyThermal d s m β`, which strictly differs from `freeEnergyThermal d s m β` since
`freeEnergyThermal d s m β < 0`. -/
theorem erratum_freeEnergyThermal_rescaling {d : ℕ} (hd : 1 ≤ d) {s m β : ℝ}
    (hs : s = 1 ∨ s = -1) (hm : 0 < m) (hβ : 0 < β) :
    (s / β ^ (d + 1)) * omegaD d * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2))) =
      (2 * π) ^ (-(d : ℤ)) * freeEnergyThermal d s m β ∧
    (s / β ^ (d + 1)) * omegaD d * ∫ k in Set.Ioi (0 : ℝ),
        k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2))) ≠
      freeEnergyThermal d s m β := by
  have h2pi_pos : 0 < 2 * π := by positivity
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (d - 1) * Real.log (1 - s * Real.exp (-√(u ^ 2 + (m * β) ^ 2))))
    0 h2pi_pos
  rw [mul_zero, smul_eq_mul] at hcomp
  have hpull :
      (∫ k in Set.Ioi (0 : ℝ),
          (2 * π * k) ^ (d - 1) *
            Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2)))) =
        (2 * π) ^ (d - 1) * ∫ k in Set.Ioi (0 : ℝ),
          k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    rw [mul_pow]; ring
  rw [hpull] at hcomp
  have hpow_d : (2 * π) * (2 * π) ^ (d - 1) = (2 * π) ^ d := by
    conv_rhs => rw [(Nat.sub_add_cancel hd).symm, pow_succ']
  have hint_eq :
      (∫ k in Set.Ioi (0 : ℝ),
          k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2)))) =
        (2 * π) ^ (-(d : ℤ)) * ∫ u in Set.Ioi (0 : ℝ),
          u ^ (d - 1) * Real.log (1 - s * Real.exp (-√(u ^ 2 + (m * β) ^ 2))) := by
    have hmul : (2 * π) ^ d * ∫ k in Set.Ioi (0 : ℝ),
          k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2))) =
        ∫ u in Set.Ioi (0 : ℝ),
          u ^ (d - 1) * Real.log (1 - s * Real.exp (-√(u ^ 2 + (m * β) ^ 2))) := by
      calc (2 * π) ^ d * ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2)))
          = (2 * π) * ((2 * π) ^ (d - 1) * ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2)))) := by
            rw [← mul_assoc, hpow_d]
        _ = (2 * π) * ((2 * π)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
              u ^ (d - 1) * Real.log (1 - s * Real.exp (-√(u ^ 2 + (m * β) ^ 2)))) := by
            rw [hcomp]
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
    rw [zpow_neg, zpow_natCast]
    exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d h2pi_pos.ne')).mpr hmul
  have heq :
      (s / β ^ (d + 1)) * omegaD d * ∫ k in Set.Ioi (0 : ℝ),
          k ^ (d - 1) * Real.log (1 - s * Real.exp (-√((2 * π * k) ^ 2 + (m * β) ^ 2))) =
        (2 * π) ^ (-(d : ℤ)) * freeEnergyThermal d s m β := by
    rw [hint_eq, freeEnergyThermal_eq_radial hd s m hβ, freeEnergyThermalRadial_apply]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hs_abs : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  let g : ℝ → ℝ := fun k ↦
    -(s * (k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2)))))
  have hg_pos : ∀ k ∈ Set.Ioi (0 : ℝ), 0 < g k := fun k (hk : 0 < k) ↦ by
    have hrt : 0 < √(k ^ 2 + (m * β) ^ 2) := by positivity
    have hexp_pos : 0 < Real.exp (-√(k ^ 2 + (m * β) ^ 2)) := Real.exp_pos _
    have hexp_lt : Real.exp (-√(k ^ 2 + (m * β) ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrt)
    have hkd : 0 < k ^ (d - 1) := pow_pos hk _
    rcases hs with rfl | rfl
    · have hlog_neg : Real.log (1 - 1 * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) < 0 :=
        Real.log_neg (by linarith) (by linarith)
      dsimp only [g]; nlinarith
    · have hlog_pos : 0 < Real.log (1 - (-1 : ℝ) * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) :=
        Real.log_pos (by linarith)
      dsimp only [g]; nlinarith
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_freeEnergyThermalRadial d hs_abs hm hβ).const_mul (-s))
      (fun _ _ ↦ by dsimp only [g]; ring) measurableSet_Ioi
  have hint_pos : 0 < ∫ k in Set.Ioi (0 : ℝ), g k := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun k hk ↦ (hg_pos k hk).le)
      hg_int]
    have hsupp : Function.support g ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext k
      simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Set.mem_Ioi,
        and_iff_right_iff_imp]
      exact fun hk ↦ (hg_pos k hk).ne'
    rw [hsupp]; simp
  have hfe_neg : freeEnergyThermal d s m β < 0 := by
    rw [freeEnergyThermal_eq_radial hd s m hβ, freeEnergyThermalRadial_apply]
    have hpull_neg : -s * ∫ k in Set.Ioi (0 : ℝ), g k =
        ∫ k in Set.Ioi (0 : ℝ),
          k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by
      have hg_pull : ∫ k in Set.Ioi (0 : ℝ), g k =
          -s * ∫ k in Set.Ioi (0 : ℝ),
            k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [g]; ring
      have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [hg_pull]
      calc -s * (-s * ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))))
          = (s * s) * ∫ k in Set.Ioi (0 : ℝ),
              k ^ (d - 1) * Real.log (1 - s * Real.exp (-√(k ^ 2 + (m * β) ^ 2))) := by ring
        _ = _ := by rw [hs_sq, one_mul]
    rw [← hpull_neg]
    have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hrew : (s / β ^ (d + 1)) * omegaD d * (-s * ∫ k in Set.Ioi (0 : ℝ), g k) =
        -(omegaD d / β ^ (d + 1)) * ∫ k in Set.Ioi (0 : ℝ), g k := by
      calc (s / β ^ (d + 1)) * omegaD d * (-s * ∫ k in Set.Ioi (0 : ℝ), g k)
          = -((s * s) * (omegaD d / β ^ (d + 1)) * ∫ k in Set.Ioi (0 : ℝ), g k) := by ring
        _ = -(omegaD d / β ^ (d + 1)) * ∫ k in Set.Ioi (0 : ℝ), g k := by
            rw [hs_sq, one_mul]; ring
    rw [hrew]
    have hcoeff : 0 < omegaD d / β ^ (d + 1) := div_pos (omegaD_pos hd) (pow_pos hβ _)
    nlinarith
  intro hbad
  have hscale_one : (2 * π) ^ (-(d : ℤ)) = 1 := by
    have hfe_ne : freeEnergyThermal d s m β ≠ 0 := hfe_neg.ne
    exact mul_right_cancel₀ hfe_ne (by simpa using hbad)
  have h1lt : 1 < (2 * π) ^ d :=
    one_lt_pow₀ (by linarith [Real.two_le_pi] : (1 : ℝ) < 2 * π) (by omega)
  rw [zpow_neg, zpow_natCast, inv_eq_one] at hscale_one
  linarith

/-! ### Section IV.B: Small-argument remainder of `K_0` (`eq. Koasym`, `CCDefined.tex:827`) -/

/-- Sharp upper bound on `E_1(x / 2) - K_0(x)` for `x > 0`:
`E_1(x / 2) - K_0(x) ≤ (x / 2) exp(-x / 2) - (x / 2)^2 E_1(x / 2)`. -/
theorem expIntegralE1_sub_besselK_zero_le {x : ℝ} (hx : 0 < x) :
    Real.expIntegralE1 (x / 2) - Real.besselK 0 x ≤
      (x / 2) * Real.exp (-(x / 2)) - (x / 2) ^ 2 * Real.expIntegralE1 (x / 2) := by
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
  have hexp_neg_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hmix_int :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t)) (Set.Ioi 0) := by
    refine hexp_neg_int.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hle : Real.exp (-(x / 2) * Real.exp t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos t).le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hle
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t)
  let F' : ℝ → ℝ := fun t ↦
    Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t) +
      (x / 2) * Real.exp (-(x / 2) * Real.exp t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(x / 2) * Real.exp u))
        ((-(x / 2) * Real.exp t) * Real.exp (-(x / 2) * Real.exp t)) t :=
      (((Real.hasDerivAt_exp t).const_mul (-(x / 2))).exp).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hexp_cancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [F']
    calc Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t) +
          -Real.exp (-t) * (-(x / 2) * Real.exp t * Real.exp (-(x / 2) * Real.exp t))
        = Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t) +
            (x / 2) * (Real.exp (-t) * Real.exp t) * Real.exp (-(x / 2) * Real.exp t) := by ring
      _ = _ := by rw [hexp_cancel, mul_one]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun t ↦ ?_) Real.tendsto_exp_neg_atTop_nhds_zero
    have hle : Real.exp (-(x / 2) * Real.exp t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos t).le)
    dsimp only [F]
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hle
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hmix_int.add (hE1_int.const_mul _))
    hF_top
  rw [show F 0 = -Real.exp (-(x / 2)) by simp [F], sub_neg_eq_add, zero_add] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t)) +
        (x / 2) * Real.expIntegralE1 (x / 2) := by
    dsimp only [F']
    rw [integral_add hmix_int (hE1_int.const_mul _), integral_const_mul, hE1]
  have hmix_eq :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t) =
        Real.exp (-(x / 2)) - (x / 2) * Real.expIntegralE1 (x / 2) := by
    linarith [hftc, hsplit]
  have hdiff_eq :
      Real.expIntegralE1 (x / 2) - Real.besselK 0 x = ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(x / 2) * Real.exp t) * (1 - Real.exp (-(x / 2) * Real.exp (-t))) := by
    rw [hE1, hK0, ← integral_sub hE1_int hK0_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hdiff_eq]
  calc ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(x / 2) * Real.exp t) * (1 - Real.exp (-(x / 2) * Real.exp (-t)))
      ≤ ∫ t in Set.Ioi (0 : ℝ), (x / 2) * (Real.exp (-t) * Real.exp (-(x / 2) * Real.exp t)) := by
        refine setIntegral_mono_on hdiff_int (hmix_int.const_mul _) measurableSet_Ioi fun t _ ↦ ?_
        have h1 : 1 - Real.exp (-(x / 2) * Real.exp (-t)) ≤ (x / 2) * Real.exp (-t) := by
          linarith [Real.add_one_le_exp (-(x / 2) * Real.exp (-t))]
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
    _ = (x / 2) * Real.exp (-(x / 2)) - (x / 2) ^ 2 * Real.expIntegralE1 (x / 2) := by
        rw [integral_const_mul, hmix_eq]; ring

/-- Refutation of the `O(r^2)` remainder claimed in eq. `Koasym` (`CCDefined.tex:827`):
`K_0(n r) + log(n r / 2) + γ_E` fails to be `O(r^2)` as `r → 0^+` for every `n ≥ 1`. -/
theorem erratum_besselK_zero_not_isBigO_sq {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((fun r : ℝ ↦ Real.besselK 0 ((n : ℝ) * r) -
        (-(Real.log r + Real.log n - Real.log 2 + Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r ↦ r ^ 2) := by
  intro hO
  obtain ⟨C, hC_ev⟩ := hO.bound
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hC_ev
  obtain ⟨δ, hδ, hC⟩ := hC_ev
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℝ := max C 0 / (n : ℝ) ^ 2 + Real.eulerMascheroniConstant / 4 + 2
  set r : ℝ := min (δ / 2) (min (1 / (2 * (n : ℝ))) (2 / (n : ℝ) * Real.exp (-4 * M)))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (lt_min (by positivity) (by positivity))
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  set x : ℝ := (n : ℝ) * r
  have hx0 : 0 < x := mul_pos hn_pos hr_pos
  have hx1 : x < 1 := by
    have hr_le : r ≤ 1 / (2 * (n : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    calc x = (n : ℝ) * r := rfl
      _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left hr_le hn_pos.le
      _ = 1 / 2 := by field_simp [hn_pos.ne']
      _ < 1 := by norm_num
  have hE1 := Real.expIntegralE1_eq_tsum (half_pos hx0)
  have hsub := expIntegralE1_sub_besselK_zero_le hx0
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (x / 2) ^ (k + 1) /
    (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  have hgeom : Summable fun k : ℕ ↦ (x / 2) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (x / 2)
  have hterm_le : ∀ k : ℕ, ‖f k‖ ≤ (x / 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hden : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos _)
    have hx2 : (x / 2) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    dsimp only [f]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
    calc (x / 2) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
        ≤ (x / 2) ^ (k + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = (x / 2) * (x / 2) ^ k := by rw [div_one, pow_succ']
      _ ≤ (x / 2) * (1 / 2 : ℝ) ^ k := by gcongr
  have hfsummable : Summable f := hgeom.of_norm_bounded hterm_le
  have hS_bound : |∑' k : ℕ, f k| ≤ x := by
    have hfnorm : Summable fun k : ℕ ↦ ‖f k‖ := hfsummable.norm
    have hgeom_val : ∑' k : ℕ, (x / 2) * (1 / 2 : ℝ) ^ k = x := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    exact (norm_tsum_le_tsum_norm hfnorm).trans
      ((Summable.tsum_le_tsum hterm_le hfnorm hgeom).trans_eq hgeom_val)
  have htail_bound : |∑' k : ℕ, f (k + 1)| ≤ x ^ 2 / 2 := by
    have htail_geom : Summable fun k : ℕ ↦ (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((x / 2) ^ 2)
    have htail_le : ∀ k : ℕ, ‖f (k + 1)‖ ≤ (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
      have hden : (1 : ℝ) ≤ (((k + 1) + 1 : ℕ) : ℝ) * (((k + 1) + 1).factorial : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
      have hx2 : (x / 2) ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      dsimp only [f]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (pow_nonneg (by positivity) _), Real.norm_of_nonneg (by positivity)]
      calc (x / 2) ^ (k + 1 + 1) / (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + 1).factorial : ℝ))
          ≤ (x / 2) ^ (k + 1 + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
        _ = (x / 2) ^ 2 * (x / 2) ^ k := by rw [div_one]; ring
        _ ≤ (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k := by gcongr
    have htail_norm : Summable fun k : ℕ ↦ ‖f (k + 1)‖ := (htail_geom.of_norm_bounded htail_le).norm
    have htail_val : ∑' k : ℕ, (x / 2) ^ 2 * (1 / 2 : ℝ) ^ k = x ^ 2 / 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact (norm_tsum_le_tsum_norm htail_norm).trans
      ((Summable.tsum_le_tsum htail_le htail_norm htail_geom).trans_eq htail_val)
  have hsplit : ∑' k : ℕ, f k = x / 2 + ∑' k : ℕ, f (k + 1) := by
    rw [hfsummable.tsum_eq_zero_add]; simp [f]
  let L : ℝ := -(Real.log (x / 2) + Real.eulerMascheroniConstant)
  have hL_eq : -(Real.log r + Real.log n - Real.log 2 + Real.eulerMascheroniConstant) = L := by
    dsimp only [L]
    rw [Real.log_div hx0.ne' two_ne_zero, Real.log_mul hn_pos.ne' hr_pos.ne']; ring
  have hexp_nonneg : 0 ≤ (x / 2) * (1 - Real.exp (-(x / 2))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hS_ge_neg1 : -1 ≤ ∑' k : ℕ, f k := by
    have h1 := (abs_le.mp hS_bound).1
    linarith
  have htail_ge : -(x ^ 2 / 2) ≤ ∑' k : ℕ, f (k + 1) := (abs_le.mp htail_bound).1
  have hE1_L : Real.expIntegralE1 (x / 2) = L + ∑' k : ℕ, f k := by
    rw [hE1]; dsimp only [L]; ring
  have hK_lower :
      x ^ 2 * (-(1 / 4 : ℝ) * Real.log (x / 2) - Real.eulerMascheroniConstant / 4 - 1) ≤
        Real.besselK 0 x - L := by
    calc x ^ 2 * (-(1 / 4 : ℝ) * Real.log (x / 2) - Real.eulerMascheroniConstant / 4 - 1)
        = (x / 2) ^ 2 * (L - 1) - x ^ 2 / 4 - x ^ 2 / 2 := by dsimp only [L]; ring
      _ ≤ (x / 2) ^ 2 * (L + ∑' k : ℕ, f k) + (x / 2) * (1 - Real.exp (-(x / 2))) +
            ∑' k : ℕ, f (k + 1) := by nlinarith [sq_nonneg (x / 2)]
      _ = (L + (x / 2 + ∑' k : ℕ, f (k + 1))) - (x / 2) * Real.exp (-(x / 2)) +
            (x / 2) ^ 2 * (L + ∑' k : ℕ, f k) - L := by ring
      _ = Real.expIntegralE1 (x / 2) - (x / 2) * Real.exp (-(x / 2)) +
            (x / 2) ^ 2 * Real.expIntegralE1 (x / 2) - L := by rw [← hsplit, ← hE1_L]
      _ ≤ Real.besselK 0 x - L := by linarith
  have hx2_le_exp : x / 2 ≤ Real.exp (-4 * M) := by
    have hr_le : r ≤ 2 / (n : ℝ) * Real.exp (-4 * M) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc x / 2 = (n : ℝ) * r / 2 := rfl
      _ ≤ (n : ℝ) * (2 / (n : ℝ) * Real.exp (-4 * M)) / 2 := by gcongr
      _ = Real.exp (-4 * M) := by field_simp [hn_pos.ne']
  have hlog_le : Real.log (x / 2) ≤ -4 * M := by
    have h1 := Real.log_le_log (half_pos hx0) hx2_le_exp
    rwa [Real.log_exp] at h1
  have hcoeff_gt : max C 0 / (n : ℝ) ^ 2 + 1 ≤
      -(1 / 4 : ℝ) * Real.log (x / 2) - Real.eulerMascheroniConstant / 4 - 1 := by
    dsimp only [M] at hlog_le; linarith
  have hr_bd :
      ‖Real.besselK 0 ((n : ℝ) * r) -
          -(Real.log r + Real.log n - Real.log 2 + Real.eulerMascheroniConstant)‖ ≤
        C * ‖r ^ 2‖ :=
    hC ⟨hr_pos, hr_lt_δ⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hr_pos), hL_eq] at hr_bd
  have hle_C : Real.besselK 0 x - L ≤ max C 0 * r ^ 2 :=
    (le_abs_self _).trans (hr_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg r)))
  have hgt_C : max C 0 * r ^ 2 + x ^ 2 ≤ Real.besselK 0 x - L := by
    calc max C 0 * r ^ 2 + x ^ 2
        = x ^ 2 * (max C 0 / (n : ℝ) ^ 2 + 1) := by dsimp only [x]; field_simp [hn_pos.ne']
      _ ≤ x ^ 2 * (-(1 / 4 : ℝ) * Real.log (x / 2) - Real.eulerMascheroniConstant / 4 - 1) :=
          mul_le_mul_of_nonneg_left hcoeff_gt (sq_nonneg x)
      _ ≤ Real.besselK 0 x - L := hK_lower
  linarith [sq_pos_of_pos hx0]

/-! ### Section IV.B–C: Fermion zeta vs. eta and Hurwitz shift (`sumn4`, `fermion1`) -/

/-- Fermionic (`s = -1`) regularization discrepancy in eq. `sumn4` (`CCDefined.tex:845`):
`-s ζ'(0) ≠ -η'(0)` (exact difference `-(Real.log 2 : ℂ) ≠ 0`). -/
theorem erratum_sumn4_fermion :
    -(-1 : ℂ) * deriv riemannZeta 0 ≠ -deriv dirichletEta 0 := by
  rw [deriv_zeta_zero_eq, deriv_dirichletEta_zero]
  intro h
  have hre := congrArg Complex.re h
  simp only [one_mul, neg_neg, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re] at hre
  have hlog_eq : Real.log (2 * π) = Real.log (π / 2) := by linarith
  have hmul_eq : 2 * π = π / 2 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_eq
  linarith [Real.pi_pos]

private lemma sum_one_div_two_mul_add_one (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (2 * (n : ℝ) + 1) =
      (harmonic (2 * N) : ℝ) - (1 / 2 : ℝ) * (harmonic N : ℝ) := by
  induction N with
  | zero => simp [harmonic_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by ring,
      harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    have h1 : (2 * (N : ℝ) + 1 + 1)⁻¹ = (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹ := by
      field_simp; ring
    have h2 : (1 : ℝ) / (2 * (N : ℝ) + 1) = ((2 * (N : ℝ) + 1) : ℝ)⁻¹ := one_div _
    rw [h1, h2]
    ring

/-- Fermionic Hurwitz regularization discrepancy in eq. `fermion1` (`CCDefined.tex:1066`):
`2 ζ(1, 1 / 2) ≠ 2 ζ(1)`, and the truncated difference `2 ∑_{n < N} 1 / (n + 1/2) - 2 H_N`
converges to `4 log 2 ≠ 0`. -/
theorem erratum_fermion1_hurwitz :
    2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 ≠ 2 * riemannZeta 1 ∧
      Tendsto (fun N : ℕ ↦
          2 * (∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)) - 2 * (harmonic N : ℝ))
        atTop (𝓝 (4 * Real.log 2)) ∧
      4 * Real.log 2 ≠ 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : (4 * Real.log 2 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, hlog2_ne⟩
  · rw [HurwitzZeta.hurwitzZeta_half_one_eq_riemannZeta_add]
    intro h
    have hre := congrArg Complex.re (show (4 : ℂ) * Real.log 2 = 0 by linear_combination h)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  · have hev : (fun N : ℕ ↦
        2 * (∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)) - 2 * (harmonic N : ℝ)) =ᶠ[atTop]
        (fun N : ℕ ↦ 4 * ((harmonic (2 * N) : ℝ) - Real.log (2 * N)) -
          4 * ((harmonic N : ℝ) - Real.log N) + 4 * Real.log 2) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hsum : ∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ) =
          2 * ∑ n ∈ Finset.range N, (1 : ℝ) / (2 * (n : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        field_simp
      rw [hsum, sum_one_div_two_mul_add_one N, Real.log_mul two_ne_zero hN_pos.ne']
      ring
    have h2N : Tendsto (fun N : ℕ ↦ (harmonic (2 * N) : ℝ) - Real.log (2 * N))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
      have h := Real.tendsto_harmonic_sub_log.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩ :
          Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop)
      exact h.congr fun N ↦ by simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    have hlim : Tendsto (fun N : ℕ ↦
        4 * ((harmonic (2 * N) : ℝ) - Real.log (2 * N)) -
          4 * ((harmonic N : ℝ) - Real.log N) + 4 * Real.log 2)
        atTop (𝓝 (4 * Real.eulerMascheroniConstant - 4 * Real.eulerMascheroniConstant +
          4 * Real.log 2)) :=
      ((h2N.const_mul 4).sub (Real.tendsto_harmonic_sub_log.const_mul 4)).add tendsto_const_nhds
    rw [sub_self, zero_add] at hlim
    exact hlim.congr' hev.symm

/-! ### Section IV.B: `D = 2, 3, 4` expansions (`cofr`, `rhovac2D`, `sumn2`, `3D2`, `c4D2`) -/

/-- Discrepancy in `D = 2` bosonic eq. `cofr` (`CCDefined.tex:851`): dropping the linear term
`-3 r / π` is incompatible with `O(r^4)`. -/
theorem erratum_cofr_boson_missing_linear :
    ¬ ((fun r : ℝ ↦ cBessel 2 1 r -
        (1 + 3 * r ^ 2 / (2 * π ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r ↦ r ^ 4) := by
  intro hO
  have hlin : (fun r : ℝ ↦ (-(3 / π)) * r ^ 1) =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
    refine (hO.sub cBessel_two_boson_isBigO).congr_left fun r ↦ ?_
    ring
  exact not_isBigO_pow_mul_of_ne_zero (neg_ne_zero.mpr (div_ne_zero three_ne_zero Real.pi_ne_zero))
    (by decide : 1 < 4) hlin

/-- Discrepancy in `D = 2` fermionic eq. `cofr` (`CCDefined.tex:851`): using `log(4 π / r)`
instead of `log(π / r)` creates an `O(r^2)` error incompatible with `O(r^4)`. -/
theorem erratum_cofr_fermion_log :
    ¬ ((fun r : ℝ ↦ cBessel 2 (-1) r -
        (1 / 2 - 3 * r ^ 2 / (2 * π ^ 2) *
          (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r ↦ r ^ 4) := by
  intro hO
  have hsq : (fun r : ℝ ↦ (3 * Real.log 2 / π ^ 2) * r ^ 2) =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
    refine (hO.sub cBessel_two_fermion_isBigO).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hlog : Real.log (4 * π / r) = Real.log (π / r) + 2 * Real.log 2 := by
      rw [show 4 * π / r = (π / r) * 2 ^ 2 by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast; ring
    rw [hlog]; ring
  have hc_ne : 3 * Real.log 2 / π ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero three_ne_zero (Real.log_pos one_lt_two).ne')
      (sq_pos_of_pos Real.pi_pos).ne'
  exact not_isBigO_pow_mul_of_ne_zero hc_ne (by decide : 2 < 4) hsq

/-- Discrepancy in `D = 2` fermionic eq. `rhovac2D` (`CCDefined.tex:857`): `log(4 π / r)` differs
from the exact `log(π / r)` for every `m ≠ 0` and `r > 0`. -/
theorem erratum_rhovac2D_fermion {m r : ℝ} (hm : m ≠ 0) (hr : 0 < r) :
    m ^ 2 / (4 * π) * (Real.log (4 * π / r) + 1 / 2 - Real.eulerMascheroniConstant) ≠
      m ^ 2 / (4 * π) * (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant) := by
  have hc : m ^ 2 / (4 * π) ≠ 0 := div_ne_zero (sq_pos_of_ne_zero hm).ne' (by positivity)
  have hlog : Real.log (π / r) < Real.log (4 * π / r) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hr)
  intro h
  have h1 := mul_left_cancel₀ hc h
  linarith

/-- Discrepancy in eq. `sumn2` (`CCDefined.tex:895`): at `s = -1`, `log(1 - s) = log 2 ≠ 1 / 4`. -/
theorem erratum_sumn2_log_two :
    Real.log (1 - (-1 : ℝ)) ≠ 1 / 4 := by
  norm_num
  linarith [Real.log_two_gt_d9]

/-- Discrepancy in `D = 3` bosonic eq. `3D2` (`CCDefined.tex:900`): omitting the `r^2 log r` and
corrected `r^2` terms is incompatible with `O(r^4)`. -/
theorem erratum_3D2_boson :
    ¬ ((fun r : ℝ ↦ cBessel 3 1 r -
        (1 + r ^ 2 / (8 * (riemannZeta 3).re) - r ^ 3 / (6 * (riemannZeta 3).re)))
      =O[𝓝[>] 0] fun r ↦ r ^ 4) := by
  intro hO
  have hz_pos : 0 < (riemannZeta 3).re := re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)
  have hdiff :
      (fun r : ℝ ↦ r ^ 2 * ((1 / 2 * Real.log r - 3 / 8) / (riemannZeta 3).re))
        =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
    refine (hO.sub cBessel_three_boson_isBigO).congr_left fun r ↦ ?_
    ring
  obtain ⟨C, hC_ev⟩ := hdiff.bound
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hC_ev
  obtain ⟨δ, hδ, hC⟩ := hC_ev
  set C0 : ℝ := max C 0
  set r : ℝ := min (δ / 2) (min (1 / 2) (Real.exp (-2 * (C0 * (riemannZeta 3).re + 1))))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (lt_min (by norm_num) (Real.exp_pos _))
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_one : r < 1 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hr_bd :
      ‖r ^ 2 * ((1 / 2 * Real.log r - 3 / 8) / (riemannZeta 3).re)‖ ≤ C * ‖r ^ 4‖ :=
    hC ⟨hr_pos, hr_lt_δ⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos),
    abs_of_pos (pow_pos hr_pos 4)] at hr_bd
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt_one
  have hnum_neg : 1 / 2 * Real.log r - 3 / 8 < 0 := by linarith
  have habs_val : |(1 / 2 * Real.log r - 3 / 8) / (riemannZeta 3).re| =
      (-(1 / 2) * Real.log r + 3 / 8) / (riemannZeta 3).re := by
    rw [abs_div, abs_of_pos hz_pos, abs_of_neg hnum_neg]; ring
  rw [habs_val] at hr_bd
  have hr_le_exp : r ≤ Real.exp (-2 * (C0 * (riemannZeta 3).re + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlog_le : Real.log r ≤ -2 * (C0 * (riemannZeta 3).re + 1) := by
    have h1 := Real.log_le_log hr_pos hr_le_exp
    rwa [Real.log_exp] at h1
  have hr_sq_le : r ^ 2 * ((-(1 / 2) * Real.log r + 3 / 8) / (riemannZeta 3).re) ≤
      C0 * r ^ 4 :=
    hr_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr_pos.le 4))
  have hdiv : (-(1 / 2) * Real.log r + 3 / 8) / (riemannZeta 3).re ≤ C0 * r ^ 2 :=
    le_of_mul_le_mul_left (hr_sq_le.trans_eq (by ring)) (sq_pos_of_pos hr_pos)
  have hle_C0 : (-(1 / 2) * Real.log r + 3 / 8) / (riemannZeta 3).re ≤ C0 :=
    hdiv.trans (mul_le_of_le_one_right (le_max_right C 0)
      (pow_le_one₀ hr_pos.le hr_lt_one.le))
  have hmul_C0 : -(1 / 2) * Real.log r + 3 / 8 ≤ C0 * (riemannZeta 3).re :=
    (div_le_iff₀ hz_pos).mp hle_C0
  linarith

/-- Discrepancy in `D = 3` fermionic eq. `3D2` (`CCDefined.tex:900`): using `1 / 4` instead of
`log 2` gives the wrong `r^2` coefficient, incompatible with `O(r^4)`. -/
theorem erratum_3D2_fermion :
    ¬ ((fun r : ℝ ↦ cBessel 3 (-1) r -
        (3 / 4 - r ^ 2 / (8 * (riemannZeta 3).re) + r ^ 3 / (6 * (riemannZeta 3).re)))
      =O[𝓝[>] 0] fun r ↦ r ^ 4) := by
  intro hO
  have hz_pos : 0 < (riemannZeta 3).re := re_riemannZeta_pos (by norm_num : (1 : ℝ) < 3)
  have hsq :
      (fun r : ℝ ↦ ((1 / 8 - Real.log 2 / 2) / (riemannZeta 3).re) * r ^ 2)
        =O[𝓝[>] 0] fun r ↦ r ^ 4 := by
    refine (hO.sub cBessel_three_fermion_isBigO).congr_left fun r ↦ ?_
    ring
  have hc_ne : (1 / 8 - Real.log 2 / 2) / (riemannZeta 3).re ≠ 0 := by
    have hneg : 1 / 8 - Real.log 2 / 2 < 0 := by linarith [Real.log_two_gt_d9]
    exact div_ne_zero hneg.ne hz_pos.ne'
  exact not_isBigO_pow_mul_of_ne_zero hc_ne (by decide : 2 < 4) hsq

/-- Discrepancy in `D = 4` bosonic eq. `c4D2` (`CCDefined.tex:933`): omitting the cubic term
`15 r^3 / (2 π^3)` is incompatible with `O(r^6)`. -/
theorem erratum_c4D2_boson_missing_cubic :
    ¬ ((fun r : ℝ ↦ cBessel 4 1 r -
        (1 - 15 * r ^ 2 / (4 * π ^ 2) - 45 * r ^ 4 / (16 * π ^ 4) *
          (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r ↦ r ^ 6) := by
  intro hO
  have hcub : (fun r : ℝ ↦ (15 / (2 * π ^ 3)) * r ^ 3) =O[𝓝[>] 0] fun r ↦ r ^ 6 := by
    refine (hO.sub cBessel_four_boson_isBigO).congr_left fun r ↦ ?_
    ring
  exact not_isBigO_pow_mul_of_ne_zero (by positivity) (by decide : 3 < 6) hcub

/-- Discrepancy in `D = 4` fermionic eq. `c4D2` (`CCDefined.tex:933`): using `log(4 π / r)`
instead of `log(π / r)` creates an `O(r^4)` error incompatible with `O(r^6)`. -/
theorem erratum_c4D2_fermion_log :
    ¬ ((fun r : ℝ ↦ cBessel 4 (-1) r -
        (7 / 8 - 15 * r ^ 2 / (8 * π ^ 2) + 45 * r ^ 4 / (16 * π ^ 4) *
          (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)))
      =O[𝓝[>] 0] fun r ↦ r ^ 6) := by
  intro hO
  have hquart :
      (fun r : ℝ ↦ (-(45 * Real.log 2 / (8 * π ^ 4))) * r ^ 4) =O[𝓝[>] 0] fun r ↦ r ^ 6 := by
    refine (hO.sub cBessel_four_fermion_isBigO).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hlog : Real.log (4 * π / r) = Real.log (π / r) + 2 * Real.log 2 := by
      rw [show 4 * π / r = (π / r) * 2 ^ 2 by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast; ring
    rw [hlog]; ring
  have hc_ne : -(45 * Real.log 2 / (8 * π ^ 4)) ≠ 0 := by
    have hlog2 := Real.log_pos one_lt_two
    have hpi4 : 0 < π ^ 4 := pow_pos Real.pi_pos 4
    exact neg_ne_zero.mpr (by positivity)
  exact not_isBigO_pow_mul_of_ne_zero hc_ne (by decide : 4 < 6) hquart

/-- Discrepancy in `D = 4` fermionic eq. `rhovac4D` (`CCDefined.tex:939`): `log(4 π / r)`
differs from the exact `log(π / r)` for every `m ≠ 0` and `r > 0`. -/
theorem erratum_rhovac4D_fermion {m r : ℝ} (hm : m ≠ 0) (hr : 0 < r) :
    -(m ^ 4 / (32 * π ^ 2)) * (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant) ≠
      -(m ^ 4 / (32 * π ^ 2)) * (Real.log (π / r) + 3 / 4 - Real.eulerMascheroniConstant) := by
  have hc : -(m ^ 4 / (32 * π ^ 2)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 4 hm) (by positivity))
  have hlog : Real.log (π / r) < Real.log (4 * π / r) :=
    Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hr)
  intro h
  have h1 := mul_left_cancel₀ hc h
  linarith

/-! ### Section IV.C: Typographical coefficient, sign, and zero-mode errata -/

/-- Coefficient typo in eq. `D2Boson3` (`CCDefined.tex:1023`): `(π / β^2) * (2 ζ(-1))` equals
`-π / (6 β^2)`, not `-π / (12 β^2)`. -/
theorem erratum_D2Boson3_coeff {β : ℝ} (hβ : β ≠ 0) :
    (π / β ^ 2) * (2 * (riemannZeta (-1 : ℂ)).re) = -(π / (6 * β ^ 2)) ∧
      -(π / (6 * β ^ 2)) ≠ -(π / (12 * β ^ 2)) := by
  have hz : riemannZeta (-1 : ℂ) = -1 / 12 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 1
    norm_num at h
    rw [h]
    ring
  have hz_re : (riemannZeta (-1 : ℂ)).re = -1 / 12 := by
    rw [hz]; norm_num
  rw [hz_re]
  refine ⟨by ring, ?_⟩
  have hpos : 0 < π / (12 * β ^ 2) :=
    div_pos Real.pi_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hβ))
  have hdouble : π / (6 * β ^ 2) = 2 * (π / (12 * β ^ 2)) := by ring
  intro h
  linarith

/-- Sign typo in eq. `D2Boson4` (`CCDefined.tex:1031`): subtracting `-I` adds `+I` rather than
`-I` when `I > 0`. -/
theorem erratum_D2Boson4_sign {Fsum I : ℝ} (hI : 0 < I) :
    Fsum - (-I) = Fsum + I ∧ Fsum - (-I) ≠ Fsum - I :=
  ⟨by ring, by linarith⟩

/-- Omitted `n = 0` zero-mode contribution in eq. `4Dc` (`CCDefined.tex:1089` vs. eq. `4Db`):
the `n = 0` summand evaluates to `-r^2 / (4 π β^4) ≠ 0` for `r > 0` and `β ≠ 0`. -/
theorem erratum_4Dc_zero_mode {r β : ℝ} (hr : 0 < r) (hβ : β ≠ 0) :
    -(r / (2 * β ^ 4)) * √((0 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) = -(r ^ 2 / (4 * π * β ^ 4)) ∧
      -(r ^ 2 / (4 * π * β ^ 4)) ≠ 0 := by
  have hsqrt : √((0 : ℝ) ^ 2 + (r / (2 * π)) ^ 2) = r / (2 * π) := by
    rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  refine ⟨by ring, ?_⟩
  have hpos : 0 < r ^ 2 / (4 * π * β ^ 4) := by
    have h4 : 0 < β ^ 4 := by
      have : β ^ 4 = (β ^ 2) ^ 2 := by ring
      rw [this]; positivity
    positivity
  exact neg_ne_zero.mpr hpos.ne'

/-! ### Sections V.C–VI: Sinh-Gordon sign errors (`shGasym`) and QCD prose mismatch (`cQCDfit`) -/

/-- Stronger `O(b^4)` refutation for the constant-fixed version of eq. `shGasym`
(`CCDefined.tex:1390`): even after fixing `-1 / (8 π)` to `+1 / (8 π)`, the `O(b^2)` sign error
prevents an `O(b^4)` remainder. -/
theorem erratum_shGasym_signs_quartic {m₁ : ℝ} (hm : m₁ ≠ 0) :
    let fPaperConstFixed : ℝ → ℝ := fun b ↦ -m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) -
      π * b ^ 2 / 48 + π * b ^ 4 / 48 - (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)
    ¬ ((fun b : ℝ ↦ rhovacToda 1 m₁ b - fPaperConstFixed b) =O[𝓝[≠] 0] fun b ↦ b ^ 4) := by
  intro fPaperConstFixed hO
  let fTrue : ℝ → ℝ := fun b ↦ -m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) +
    π * b ^ 2 / 48 - π * b ^ 4 / 48 + (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)
  have hb8_4 : (fun b : ℝ ↦ b ^ 8) =O[𝓝[≠] (0 : ℝ)] fun b ↦ b ^ 4 := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with b hb
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    calc |b| ^ 8 = |b| ^ 4 * |b| ^ 4 := by ring
      _ ≤ |b| ^ 4 * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (abs_nonneg b) hb.le) (pow_nonneg (abs_nonneg b) 4)
      _ = |b| ^ 4 := mul_one _
  have htrue4 : (fun b : ℝ ↦ rhovacToda 1 m₁ b - fTrue b) =O[𝓝[≠] 0] fun b ↦ b ^ 4 :=
    (rhovacToda_one_taylor m₁).trans hb8_4
  let c₄ : ℝ := -(m₁ ^ 2 * π / 24)
  let c₆ : ℝ := m₁ ^ 2 * (60 + 7 * π ^ 2) * π / 1440
  have hhot : (fun b : ℝ ↦ c₄ * b ^ 4 + c₆ * b ^ 6) =O[𝓝[≠] (0 : ℝ)] fun b ↦ b ^ 4 := by
    refine Asymptotics.isBigO_iff.mpr ⟨|c₄| + |c₆|, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with b hb
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hb6 : |b ^ 6| ≤ |b ^ 4| := by
      rw [abs_pow, abs_pow]
      calc |b| ^ 6 = |b| ^ 4 * |b| ^ 2 := by ring
        _ ≤ |b| ^ 4 * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (abs_nonneg b) hb.le) (pow_nonneg (abs_nonneg b) 4)
        _ = |b| ^ 4 := mul_one _
    calc |c₄ * b ^ 4 + c₆ * b ^ 6| ≤ |c₄ * b ^ 4| + |c₆ * b ^ 6| := abs_add_le _ _
      _ = |c₄| * |b ^ 4| + |c₆| * |b ^ 6| := by rw [abs_mul, abs_mul]
      _ ≤ |c₄| * |b ^ 4| + |c₆| * |b ^ 4| := by gcongr
      _ = (|c₄| + |c₆|) * |b ^ 4| := by ring
  have hquad : (fun b : ℝ ↦ (m₁ ^ 2 * π / 24) * b ^ 2) =O[𝓝[≠] 0] fun b ↦ b ^ 4 := by
    refine ((htrue4.sub hO).sub hhot).congr_left fun b ↦ ?_
    dsimp only [fTrue, fPaperConstFixed, c₄, c₆]
    ring
  have hquad_gt : (fun b : ℝ ↦ (m₁ ^ 2 * π / 24) * b ^ 2) =O[𝓝[>] 0] fun b ↦ b ^ 4 :=
    hquad.mono (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  exact not_isBigO_pow_mul_of_ne_zero (by positivity) (by decide : 2 < 4) hquad_gt

/-- Sign errata in the `N = 1` sinh-Gordon weak-coupling expansion (`CCDefined.tex:1390`, eq.
`shGasym`): the paper's signs fail even to converge to `rhovacToda 1 m₁ b` as `b → 0`, and
fixing only `-1 / (8 π)` to `+1 / (8 π)` still fails at `O(b^8)` (in fact at `O(b^4)`). -/
theorem erratum_shGasym_signs {m₁ : ℝ} (hm : m₁ ≠ 0) :
    let fPaper : ℝ → ℝ := fun b ↦ -m₁ ^ 2 * (1 / (8 * π * b ^ 2) - 1 / (8 * π) -
      π * b ^ 2 / 48 + π * b ^ 4 / 48 - (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)
    let fPaperConstFixed : ℝ → ℝ := fun b ↦ -m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) -
      π * b ^ 2 / 48 + π * b ^ 4 / 48 - (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)
    ¬ Tendsto (fun b : ℝ ↦ rhovacToda 1 m₁ b - fPaper b) (𝓝[≠] 0) (𝓝 0) ∧
      ¬ ((fun b : ℝ ↦ rhovacToda 1 m₁ b - fPaperConstFixed b) =O[𝓝[≠] 0] fun b ↦ b ^ 8) := by
  intro fPaper fPaperConstFixed
  refine ⟨?_, ?_⟩
  · intro hlim
    let fTrue : ℝ → ℝ := fun b ↦ -m₁ ^ 2 * (1 / (8 * π * b ^ 2) + 1 / (8 * π) +
      π * b ^ 2 / 48 - π * b ^ 4 / 48 + (60 + 7 * π ^ 2) * π * b ^ 6 / 2880)
    have hb8_lim : Tendsto (fun b : ℝ ↦ b ^ 8) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun b : ℝ ↦ b ^ 8).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have htrue_lim : Tendsto (fun b : ℝ ↦ rhovacToda 1 m₁ b - fTrue b) (𝓝[≠] 0) (𝓝 0) :=
      (rhovacToda_one_taylor m₁).trans_tendsto hb8_lim
    have hpoly_lim :
        Tendsto (fun b : ℝ ↦ -(m₁ ^ 2 / (4 * π)) - (m₁ ^ 2 * π / 24) * b ^ 2 +
            (m₁ ^ 2 * π / 24) * b ^ 4 - (m₁ ^ 2 * (60 + 7 * π ^ 2) * π / 1440) * b ^ 6)
          (𝓝[≠] 0) (𝓝 (-(m₁ ^ 2 / (4 * π)))) := by
      simpa using ((by fun_prop : Continuous fun b : ℝ ↦ -(m₁ ^ 2 / (4 * π)) -
        (m₁ ^ 2 * π / 24) * b ^ 2 + (m₁ ^ 2 * π / 24) * b ^ 4 -
        (m₁ ^ 2 * (60 + 7 * π ^ 2) * π / 1440) * b ^ 6).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hsub := hlim.sub htrue_lim
    rw [sub_zero] at hsub
    have hcongr :
        (fun b : ℝ ↦ (rhovacToda 1 m₁ b - fPaper b) - (rhovacToda 1 m₁ b - fTrue b)) =
          (fun b : ℝ ↦ -(m₁ ^ 2 / (4 * π)) - (m₁ ^ 2 * π / 24) * b ^ 2 +
            (m₁ ^ 2 * π / 24) * b ^ 4 - (m₁ ^ 2 * (60 + 7 * π ^ 2) * π / 1440) * b ^ 6) := by
      ext b; dsimp only [fPaper, fTrue]; ring
    rw [hcongr] at hsub
    have hzero : -(m₁ ^ 2 / (4 * π)) = 0 := tendsto_nhds_unique hpoly_lim hsub
    have hpos : 0 < m₁ ^ 2 / (4 * π) := div_pos (sq_pos_of_ne_zero hm) (by positivity)
    linarith
  · intro hO
    have hb8_4 : (fun b : ℝ ↦ b ^ 8) =O[𝓝[≠] (0 : ℝ)] fun b ↦ b ^ 4 := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with b hb
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
      calc |b| ^ 8 = |b| ^ 4 * |b| ^ 4 := by ring
        _ ≤ |b| ^ 4 * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (abs_nonneg b) hb.le) (pow_nonneg (abs_nonneg b) 4)
        _ = |b| ^ 4 := mul_one _
    exact erratum_shGasym_signs_quartic hm (hO.trans hb8_4)

/-- Section VI prose typo (`CCDefined.tex:1475`): `cQCDFit 0 = 42.72 ≠ 41.72`. -/
theorem erratum_cQCDfit_prose_mismatch :
    cQCDFit 0 = 42.72 ∧ cQCDFit 0 ≠ 41.72 := by
  rw [cQCDFit_apply]
  norm_num

end Papers.arxiv_2404_02350
