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

public import Papers.arxiv_2404_02350.Modularity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Full `D = 4` Bosonic Spatially Compactified Modularity (Section IV.C)

This module completes the `D = 4` bosonic spatially compactified (SpC) modularity proof of
Section IV.C of André LeClair, *Thermodynamic formulation of vacuum energy density in flat
spacetime and potential implications for the cosmological constant* (`arXiv:2404.02350v1`,
JHEP 2024), building on `Modularity`:

- Renormalized `D = 4` Matsubara sum `spcSumFourRenorm`, continuum subtraction
  `spcIntFourRenorm`, and counterterm `spcFourBosonCounterterm`.
- Exact `r = 0` (`m = 0`) evaluations `spcSumFourRenorm_zero_eq` and `spcIntFourRenorm_zero_eq`,
  and exact `r`-integral reductions `spcSumFourRenorm_sub_zero_eq` and
  `spcIntFourRenorm_sub_zero_eq`.
- Exact `r`-derivative `spcIntFourRenorm_hasDerivAt_r` and sharp `O(N^{-2})` asymptotics
  `spcIntFourRenorm_deriv_isBigO` (`4Df`) and `spcIntFour_log_asym` (`4Dg`).
- All-`r` modularity convergence `tendsto_spcFourBoson_sub_int` to `freeEnergyThermal 3 1 m β`
  via uniform `D = 2` SpC integrand convergence and `hasDerivAt_cBessel_add_two`.
- Small-`r` modularity matching `spcFourBoson_matching_eq` linking `4De`, `c4D2`, and `rhovac4D`.

## Main declarations

* `spcSumFourRenorm`, `spcSumFourRenorm_def`, `spcSumFourRenorm_apply`,
  `spcIntFourRenorm`, `spcIntFourRenorm_def`, `spcIntFourRenorm_apply`,
  `spcFourBosonCounterterm`, `spcFourBosonCounterterm_def`, `spcFourBosonCounterterm_apply`,
  `spcSumFourRenorm_zero_eq`, `spcSumFourRenorm_sub_zero_eq`, `spcIntFourRenorm_zero_eq`,
  `spcIntFourRenorm_sub_zero_eq`, `spcIntFourRenorm_hasDerivAt_r`,
  `spcIntFourRenorm_deriv_sub_asym_bound`, `spcIntFourRenorm_deriv_isBigO`,
  `spcIntFourRenorm_sub_asym_bound`, `spcIntFour_log_asym`, `tendsto_spcFourBoson_sub_int`,
  `spcFourBoson_matching_eq`.

## Source correspondence

* `CCDefined.tex`, Section IV.C (`D = 4` bosons, lines 1074–1116,
  eqs. `4Da`–`4Dg`).
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real
open scoped Topology

/-- `k_c`-renormalized `D = 4` bosonic mode sum with Matsubara cutoff `N`
(Section IV.C, eqs. `4Da`–`4De`). -/
noncomputable def spcSumFourRenorm (N : ℕ) (r β : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, spcFourBosonModeRenorm n r β

/-- Unapplied definitional equality for `spcSumFourRenorm`. -/
theorem spcSumFourRenorm_def :
    spcSumFourRenorm = fun (N : ℕ) (r β : ℝ) ↦
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, spcFourBosonModeRenorm n r β := by
  ext N r β
  rw [spcSumFourRenorm]

/-- Definitional expansion of `spcSumFourRenorm`. -/
@[simp]
theorem spcSumFourRenorm_apply (N : ℕ) (r β : ℝ) :
    spcSumFourRenorm N r β =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, spcFourBosonModeRenorm n r β := by
  rw [spcSumFourRenorm]

/-- `k_c`-renormalized `D = 4` SpC continuum subtraction integral with cutoff `N`
(Section IV.C, eqs. `spactified1`, `4Df`, `4Dg`). -/
noncomputable def spcIntFourRenorm (N r β : ℝ) : ℝ :=
  -(2 * π ^ 2 / (3 * β ^ 4)) *
    ∫ x in (-N : ℝ)..N, (x ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)

/-- Unapplied definitional equality for `spcIntFourRenorm`. -/
theorem spcIntFourRenorm_def :
    spcIntFourRenorm = fun N r β : ℝ ↦
      -(2 * π ^ 2 / (3 * β ^ 4)) *
        ∫ x in (-N : ℝ)..N, (x ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
  ext N r β
  rw [spcIntFourRenorm]

/-- Definitional expansion of `spcIntFourRenorm`. -/
@[simp]
theorem spcIntFourRenorm_apply (N r β : ℝ) :
    spcIntFourRenorm N r β =
      -(2 * π ^ 2 / (3 * β ^ 4)) *
        ∫ x in (-N : ℝ)..N, (x ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [spcIntFourRenorm]

/-- UV counterterm for the `D = 4` bosonic SpC difference `spcSumFourRenorm - spcIntFourRenorm`,
removing the `N^3`, `N^2`, and `r^2 N` divergences and restoring the `ζ(-3)` and `ζ(-1)`
zero-point shifts. -/
noncomputable def spcFourBosonCounterterm (N : ℕ) (r β : ℝ) : ℝ :=
  -(2 * π ^ 2 / (3 * β ^ 4)) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 / 2) +
    π ^ 2 / (90 * β ^ 4) - (r ^ 2 / (4 * β ^ 4)) * ((N : ℝ) + 1 / 6)

/-- Unapplied definitional equality for `spcFourBosonCounterterm`. -/
theorem spcFourBosonCounterterm_def :
    spcFourBosonCounterterm = fun (N : ℕ) (r β : ℝ) ↦
      -(2 * π ^ 2 / (3 * β ^ 4)) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 / 2) +
        π ^ 2 / (90 * β ^ 4) - (r ^ 2 / (4 * β ^ 4)) * ((N : ℝ) + 1 / 6) := by
  ext N r β
  rw [spcFourBosonCounterterm]

/-- Definitional expansion of `spcFourBosonCounterterm`. -/
@[simp]
theorem spcFourBosonCounterterm_apply (N : ℕ) (r β : ℝ) :
    spcFourBosonCounterterm N r β =
      -(2 * π ^ 2 / (3 * β ^ 4)) * ((N : ℝ) ^ 3 + (N : ℝ) ^ 2 / 2) +
        π ^ 2 / (90 * β ^ 4) - (r ^ 2 / (4 * β ^ 4)) * ((N : ℝ) + 1 / 6) := by
  rw [spcFourBosonCounterterm]

/-- Closed-form polynomial evaluation of `spcSumFourRenorm N 0 β`. -/
theorem spcSumFourRenorm_zero_eq (N : ℕ) (β : ℝ) :
    spcSumFourRenorm N 0 β =
      -(2 * π ^ 2 / (3 * β ^ 4)) * ((N : ℝ) ^ 4 / 2 + (N : ℝ) ^ 3 + (N : ℝ) ^ 2 / 2) := by
  have hsum_cubes :
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, ((n : ℝ) ^ 2 + (0 / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) =
        (N : ℝ) ^ 4 / 2 + (N : ℝ) ^ 3 + (N : ℝ) ^ 2 / 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc (-(N + 1 : ℤ)) (N + 1 : ℤ) =
          insert (-(N + 1 : ℤ)) (insert (N + 1 : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hmem1 : (-(N + 1 : ℤ)) ∉ insert (N + 1 : ℤ) (Finset.Icc (-(N : ℤ)) N) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hmem2 : (N + 1 : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
        simp only [Finset.mem_Icc]
        omega
      have hcube : ∀ x : ℝ, (x ^ 2 + (0 / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) = |x| ^ 3 := fun x ↦ by
        rw [zero_div, zero_pow two_ne_zero, add_zero, ← sq_abs x, ← Real.rpow_natCast |x| 2,
          ← Real.rpow_mul (abs_nonneg x),
          show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [Nat.cast_add, Nat.cast_one, hIcc, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
        hcube, hcube]
      have h1 : ((-(N + 1 : ℤ) : ℤ) : ℝ) = -((N : ℝ) + 1) := by push_cast; ring
      have h2 : ((N + 1 : ℤ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [h1, h2, abs_neg, abs_of_nonneg (by positivity)]
      push_cast
      ring
  rw [spcSumFourRenorm_apply]
  simp_rw [spcFourBosonModeRenorm_apply, ← Finset.mul_sum, hsum_cubes]

private lemma spcFourMode_deriv_integral_eq (x : ℝ) {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hβ : 0 < β) :
    -(2 * π ^ 2 / (3 * β ^ 4)) *
        ((x ^ 2 + (b / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) -
          (x ^ 2 + (a / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) =
      ∫ t in a..b, -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ -(2 * π ^ 2 / (3 * β ^ 4)) * (x ^ 2 + (t / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (-(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    have hpos : 0 < x ^ 2 + (t / (2 * π)) ^ 2 := by positivity
    have hsq : HasDerivAt (fun z : ℝ ↦ x ^ 2 + (z / (2 * π)) ^ 2) (t / (2 * π ^ 2)) t := by
      have h1 := (((hasDerivAt_id' t).div_const (2 * π)).pow 2).const_add (x ^ 2)
      refine h1.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [Real.pi_ne_zero]
    have hrp := (hsq.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul
      (-(2 * π ^ 2 / (3 * β ^ 4)))
    refine hrp.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    field_simp [Real.pi_ne_zero, hβ.ne']
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2))
        volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦
      -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2)).intervalIntegrable a b
  symm
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint).trans (by dsimp only [F]; ring)

/-- Exact integral representation of `spcSumFourRenorm N r β - spcSumFourRenorm N 0 β`
integrating eq. `4Db` from `0` to `r` for `r ≥ 0` and `β > 0`. -/
theorem spcSumFourRenorm_sub_zero_eq (N : ℕ) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    spcSumFourRenorm N r β - spcSumFourRenorm N 0 β =
      ∫ t in (0 : ℝ)..r, -(t / (2 * π * β ^ 2)) * spcSumTwoBoson N (t / β) β := by
  have hint_fn : ∀ t : ℝ,
      -(t / (2 * π * β ^ 2)) * spcSumTwoBoson N (t / β) β =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2) := by
    intro t
    rw [spcSumTwoBoson_apply, ← Finset.mul_sum]
    have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        √((t / β) ^ 2 + (2 * π * (n : ℝ) / β) ^ 2) =
          (2 * π / β) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2) := by
      intro n _
      have hc : 0 < 2 * π / β := by positivity
      conv_rhs => rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp [Real.pi_ne_zero, hβ.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    field_simp [Real.pi_ne_zero, hβ.ne']
  simp_rw [hint_fn]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  have heps : ∀ ε ∈ Set.Ioo (0 : ℝ) r,
      spcSumFourRenorm N r β - spcSumFourRenorm N ε β =
        ∫ t in ε..r, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
          -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2) := by
    intro ε ⟨hε0, hεr⟩
    have hint_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
        IntervalIntegrable (fun t : ℝ ↦ -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2))
          volume ε r := fun n _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦
        -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2)).intervalIntegrable ε r
    rw [intervalIntegral.integral_finsetSum hint_n, spcSumFourRenorm_apply,
      spcSumFourRenorm_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [spcFourBosonModeRenorm_apply]
    rw [← mul_sub, spcFourMode_deriv_integral_eq (n : ℝ) hε0 hεr.le hβ]
  have hcont_lhs :
      Continuous fun ε : ℝ ↦ spcSumFourRenorm N r β - spcSumFourRenorm N ε β := by
    refine continuous_const.sub ?_
    dsimp only [spcSumFourRenorm]
    refine continuous_finsetSum _ fun n _ ↦ ?_
    simp_rw [spcFourBosonModeRenorm_apply]
    fun_prop
  have hcont_rhs : Continuous fun ε : ℝ ↦
      ∫ t in ε..r, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2) := by
    let g : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2)
    have hg_cont : Continuous g := continuous_finsetSum _ fun n _ ↦ by fun_prop
    have hsplit : (fun ε : ℝ ↦ ∫ t in ε..r, g t) =
        fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r, g t) - ∫ t in (0 : ℝ)..ε, g t := by
      ext ε
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ε) (hg_cont.intervalIntegrable ε r)]
      ring
    rw [hsplit]
    exact continuous_const.sub (intervalIntegral.continuous_primitive hg_cont.intervalIntegrable 0)
  have hlim_eq : Tendsto (fun ε : ℝ ↦ spcSumFourRenorm N r β - spcSumFourRenorm N ε β)
      (𝓝[>] 0) (𝓝 (spcSumFourRenorm N r β - spcSumFourRenorm N 0 β)) :=
    hcont_lhs.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      ∫ t in ε..r, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2))
      (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        -(t / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (t / (2 * π)) ^ 2))) :=
    hcont_rhs.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim_eq (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
  exact (heps ε hε).symm

/-- Exact evaluation `spcIntFourRenorm N 0 β = -(π^2 N^4 / (3 β^4))` for `N ≥ 0`. -/
theorem spcIntFourRenorm_zero_eq {N : ℝ} (hN : 0 ≤ N) (β : ℝ) :
    spcIntFourRenorm N 0 β = -(π ^ 2 * N ^ 4 / (3 * β ^ 4)) := by
  have hcongr : (∫ x in (-N : ℝ)..N, (x ^ 2 + (0 / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) =
      ∫ x in (-N : ℝ)..N, |x| ^ 3 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [zero_div, zero_pow two_ne_zero, add_zero, ← sq_abs x, ← Real.rpow_natCast |x| 2,
      ← Real.rpow_mul (abs_nonneg x),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint_neg : (∫ x in (-N : ℝ)..0, |x| ^ 3) = ∫ x in (0 : ℝ)..N, |x| ^ 3 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ |x| ^ 3) (a := (0 : ℝ)) (b := N)
    simp only [abs_neg, neg_zero] at hcomp
    exact hcomp.symm
  have hint_pos : (∫ x in (0 : ℝ)..N, |x| ^ 3) = ∫ x in (0 : ℝ)..N, x ^ 3 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hN] at hx
    rw [abs_of_nonneg hx.1]
  have hsplit : (∫ x in (-N : ℝ)..N, |x| ^ 3) =
      (∫ x in (-N : ℝ)..0, |x| ^ 3) + ∫ x in (0 : ℝ)..N, |x| ^ 3 := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ |x| ^ 3) volume (-N) 0 :=
      (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ 3).intervalIntegrable (-N) 0
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ 3) volume 0 N :=
      (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ 3).intervalIntegrable 0 N
    exact (intervalIntegral.integral_add_adjacent_intervals hi hi2).symm
  rw [spcIntFourRenorm_apply, hcongr, hsplit, hint_neg, hint_pos, integral_pow,
    zero_pow (by norm_num : 3 + 1 ≠ 0), sub_zero]
  ring

private lemma spcIntTwo_mul_t_eq (N t β : ℝ) (hβ : 0 < β) :
    -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β =
      ∫ x in (-N : ℝ)..N, -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2) := by
  have hcongr :
      (∫ x in (-N : ℝ)..N, √((t / β) ^ 2 + (2 * π * x / β) ^ 2)) =
        (2 * π / β) * ∫ x in (-N : ℝ)..N, √(x ^ 2 + (t / (2 * π)) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hc : 0 < 2 * π / β := by positivity
    conv_rhs => rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  rw [spcIntTwo_apply, hcongr, ← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  field_simp [Real.pi_ne_zero, hβ.ne']

private lemma continuous_spcIntTwo_mul_t (N β : ℝ) (hβ : 0 < β) :
    Continuous fun t : ℝ ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β := by
  rw [show (fun t : ℝ ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β) =
      fun t : ℝ ↦ ∫ x in (-N : ℝ)..N, -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2) by
    ext t; exact spcIntTwo_mul_t_eq N t β hβ]
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let R : ℝ := |t₀| + 1
  let B : ℝ := (R / (2 * β ^ 4)) * √(N ^ 2 + (R / (2 * π)) ^ 2)
  have hcont_sub :
      Continuous fun p : Set.Icc (t₀ - 1) (t₀ + 1) ↦
        ∫ x in (-N : ℝ)..N, -((p : ℝ) / (2 * β ^ 4)) * √(x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2) := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ ↦ B)
      (fun p ↦ (by fun_prop : Continuous fun x : ℝ ↦
        -((p : ℝ) / (2 * β ^ 4)) * √(x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2)).aestronglyMeasurable)
      (fun p ↦ Eventually.of_forall fun x hx ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun x _ ↦
        (by fun_prop : Continuous fun p : Set.Icc (t₀ - 1) (t₀ + 1) ↦
          -((p : ℝ) / (2 * β ^ 4)) * √(x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2)))
    have hp_abs : |(p : ℝ)| ≤ R := by
      have ⟨hp1, hp2⟩ := p.2
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (le_refl |t₀|)]
    have hx_abs : |x| ≤ |N| := by
      have hN_bd := abs_le.mp (le_refl |N|)
      rcases le_or_gt (-N) N with hN | hN
      · rw [Set.uIoc_of_le hN] at hx
        exact abs_le.mpr ⟨by linarith [hx.1, hN_bd.2], by linarith [hx.2, hN_bd.2]⟩
      · rw [Set.uIoc_of_ge hN.le] at hx
        exact abs_le.mpr ⟨by linarith [hx.1, hN_bd.1], by linarith [hx.2, hN_bd.1]⟩
    have hx_sq : x ^ 2 ≤ N ^ 2 := by
      rw [← sq_abs x, ← sq_abs N]
      exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
    have hp_sq : ((p : ℝ) / (2 * π)) ^ 2 ≤ (R / (2 * π)) ^ 2 := by
      rw [div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs (p : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (p : ℝ)]) hp_abs
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * β ^ 4),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    calc |(p : ℝ)| / (2 * β ^ 4) * √(x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2)
        ≤ R / (2 * β ^ 4) * √(N ^ 2 + (R / (2 * π)) ^ 2) := by
          gcongr
      _ = B := rfl
  have hcontOn : ContinuousOn
      (fun t : ℝ ↦ ∫ x in (-N : ℝ)..N, -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2))
      (Set.Icc (t₀ - 1) (t₀ + 1)) :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma spcIntFourRenorm_sub_pos_eq (N : ℝ) {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hβ : 0 < β) :
    spcIntFourRenorm N b β - spcIntFourRenorm N a β =
      ∫ t in a..b, -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β := by
  let φ : ℝ → ℝ → ℝ := fun t x ↦ -(t / (2 * β ^ 4)) * √(x ^ 2 + (t / (2 * π)) ^ 2)
  have hφ_cont : Continuous (Function.uncurry φ) := by
    dsimp only [φ]
    fun_prop
  have hφ_int : IntegrableOn (Function.uncurry φ) (Set.uIoc a b ×ˢ Set.uIoc (-N) N) := by
    have hcomp : IsCompact (Set.uIcc a b ×ˢ Set.uIcc (-N) N) :=
      isCompact_uIcc.prod isCompact_uIcc
    exact (hφ_cont.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hφ_int
  have h_inner : (∫ x in (-N : ℝ)..N, ∫ t in a..b, φ t x) =
      spcIntFourRenorm N b β - spcIntFourRenorm N a β := by
    have hcongr : (∫ x in (-N : ℝ)..N, ∫ t in a..b, φ t x) =
        ∫ x in (-N : ℝ)..N,
          -(2 * π ^ 2 / (3 * β ^ 4)) *
            ((x ^ 2 + (b / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) -
              (x ^ 2 + (a / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      exact (spcFourMode_deriv_integral_eq x ha hab hβ).symm
    have hi_b : IntervalIntegrable
        (fun x : ℝ ↦ (x ^ 2 + (b / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) volume (-N) N :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (x ^ 2 + (b / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)).intervalIntegrable (-N) N
    have hi_a : IntervalIntegrable
        (fun x : ℝ ↦ (x ^ 2 + (a / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) volume (-N) N :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (x ^ 2 + (a / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)).intervalIntegrable (-N) N
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi_b hi_a,
      spcIntFourRenorm_apply, spcIntFourRenorm_apply]
    ring
  have h_outer : (∫ t in a..b, ∫ x in (-N : ℝ)..N, φ t x) =
      ∫ t in a..b, -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact (spcIntTwo_mul_t_eq N t β hβ).symm
  rw [← h_outer, hswap, h_inner]

/-- Exact integral representation of `spcIntFourRenorm N r β - spcIntFourRenorm N 0 β`
integrating `-(t / (2 π β^2)) * spcIntTwo 1 N (t / β) β` from `0` to `r` (`r ≥ 0, β > 0`). -/
theorem spcIntFourRenorm_sub_zero_eq (N : ℝ) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    spcIntFourRenorm N r β - spcIntFourRenorm N 0 β =
      ∫ t in (0 : ℝ)..r, -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  let g : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β
  have hg_cont : Continuous g := continuous_spcIntTwo_mul_t N β hβ
  have hcont_lhs : Continuous fun ε : ℝ ↦ spcIntFourRenorm N r β - spcIntFourRenorm N ε β := by
    refine continuous_const.sub ?_
    dsimp only [spcIntFourRenorm]
    refine continuous_const.mul ?_
    refine continuous_iff_continuousAt.mpr fun ε₀ ↦ ?_
    let R : ℝ := |ε₀| + 1
    let B : ℝ := (N ^ 2 + (R / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)
    have hsub : Continuous fun p : Set.Icc (ε₀ - 1) (ε₀ + 1) ↦
        ∫ x in (-N : ℝ)..N, (x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ ↦ B)
        (fun p ↦ (by fun_prop : Continuous fun x : ℝ ↦
          (x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)).aestronglyMeasurable)
        (fun p ↦ Eventually.of_forall fun x hx ↦ ?_)
        intervalIntegrable_const
        (Eventually.of_forall fun x _ ↦
          (by fun_prop : Continuous fun p : Set.Icc (ε₀ - 1) (ε₀ + 1) ↦
            (x ^ 2 + ((p : ℝ) / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)))
      have hp_abs : |(p : ℝ)| ≤ R := by
        have ⟨hp1, hp2⟩ := p.2
        rw [abs_le]
        constructor <;> linarith [abs_le.mp (le_refl |ε₀|)]
      have hx_abs : |x| ≤ |N| := by
        have hN_bd := abs_le.mp (le_refl |N|)
        rcases le_or_gt (-N) N with hN | hN
        · rw [Set.uIoc_of_le hN] at hx
          exact abs_le.mpr ⟨by linarith [hx.1, hN_bd.2], by linarith [hx.2, hN_bd.2]⟩
        · rw [Set.uIoc_of_ge hN.le] at hx
          exact abs_le.mpr ⟨by linarith [hx.1, hN_bd.1], by linarith [hx.2, hN_bd.1]⟩
      have hx_sq : x ^ 2 ≤ N ^ 2 := by
        rw [← sq_abs x, ← sq_abs N]
        exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
      have hp_sq : ((p : ℝ) / (2 * π)) ^ 2 ≤ (R / (2 * π)) ^ 2 := by
        rw [div_pow, div_pow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (p : ℝ)]
        exact sq_le_sq' (by linarith [abs_nonneg (p : ℝ)]) hp_abs
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    exact (continuousOn_iff_continuous_domRestrict.mpr hsub).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hcont_rhs : Continuous fun ε : ℝ ↦ ∫ t in ε..r, g t := by
    have hsplit : (fun ε : ℝ ↦ ∫ t in ε..r, g t) =
        fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r, g t) - ∫ t in (0 : ℝ)..ε, g t := by
      ext ε
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ε) (hg_cont.intervalIntegrable ε r)]
      ring
    rw [hsplit]
    exact continuous_const.sub (intervalIntegral.continuous_primitive hg_cont.intervalIntegrable 0)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ spcIntFourRenorm N r β - spcIntFourRenorm N ε β)
      (𝓝[>] 0) (𝓝 (spcIntFourRenorm N r β - spcIntFourRenorm N 0 β)) :=
    hcont_lhs.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ ∫ t in ε..r, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, g t)) :=
    hcont_rhs.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε ⟨hε0, hεr⟩
  exact (spcIntFourRenorm_sub_pos_eq N hε0 hεr.le hβ).symm

/-- Exact `r`-derivative of `spcIntFourRenorm N r β` for `r > 0` and `β > 0`
(Section IV.C, eq. `4Df`):
`∂_r spcIntFourRenorm N r β = -(r / (2 π β^2)) * spcIntTwo 1 N (r / β) β`. -/
theorem spcIntFourRenorm_hasDerivAt_r (N : ℝ) {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    HasDerivAt (fun t : ℝ ↦ spcIntFourRenorm N t β)
      (-(r / (2 * π * β ^ 2)) * spcIntTwo 1 N (r / β) β) r := by
  let g : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 N (t / β) β
  have hg_cont : Continuous g := continuous_spcIntTwo_mul_t N β hβ
  have hev : (fun t : ℝ ↦ spcIntFourRenorm N t β) =ᶠ[𝓝 r]
      fun t : ℝ ↦ spcIntFourRenorm N (r / 2) β + ∫ u in (r / 2)..t, g u := by
    filter_upwards [Ioo_mem_nhds (half_lt_self hr) (by linarith : r < 2 * r)] with t ht
    have hsub := spcIntFourRenorm_sub_pos_eq N (half_pos hr) ht.1.le hβ
    linarith
  have hderiv := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable (r / 2) r)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt).const_add
    (spcIntFourRenorm N (r / 2) β)
  exact hderiv.congr_of_eventuallyEq hev

/-- Uniform `O(r^5 / (β^4 N^2))` bound on the `r`-derivative asymptotic of `spcIntFourRenorm`
(Section IV.C, eq. `4Df`) for `N ≥ 1`, `r > 0`, and `β > 0`. -/
theorem spcIntFourRenorm_deriv_sub_asym_bound {N : ℕ} (hN : 1 ≤ N) {r β : ℝ} (hr : 0 < r)
    (hβ : 0 < β) :
    |-(r / (2 * π * β ^ 2)) * spcIntTwo 1 (N : ℝ) (r / β) β -
        (-(r * (N : ℝ) ^ 2 / (2 * β ^ 4)) -
          r ^ 3 / (8 * π ^ 2 * β ^ 4) *
            (Real.log (4 * π / r) + Real.log N + 1 / 2))| ≤
      3 * r ^ 5 / (256 * π ^ 4 * β ^ 4) * (N : ℝ) ^ (-2 : ℝ) := by
  have hm : 0 < r / β := div_pos hr hβ
  have hbd := spcIntTwo_sub_asym_bound hN hm hβ
  have hrb : (r / β) * β = r := div_mul_cancel₀ r hβ.ne'
  rw [hrb] at hbd
  have hdiff :
      -(r / (2 * π * β ^ 2)) * spcIntTwo 1 (N : ℝ) (r / β) β -
          (-(r * (N : ℝ) ^ 2 / (2 * β ^ 4)) -
            r ^ 3 / (8 * π ^ 2 * β ^ 4) *
              (Real.log (4 * π / r) + Real.log N + 1 / 2)) =
        -(r / (2 * π * β ^ 2)) *
          (spcIntTwo 1 (N : ℝ) (r / β) β -
            (π / β ^ 2) *
              ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
                (Real.log (4 * π / r) + Real.log N + 1 / 2))) := by
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < r / (2 * π * β ^ 2))]
  calc (r / (2 * π * β ^ 2)) *
        |spcIntTwo 1 (N : ℝ) (r / β) β -
          (π / β ^ 2) *
            ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
              (Real.log (4 * π / r) + Real.log N + 1 / 2))|
      ≤ (r / (2 * π * β ^ 2)) * (3 * r ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ)) := by
        gcongr
    _ = 3 * r ^ 5 / (256 * π ^ 4 * β ^ 4) * (N : ℝ) ^ (-2 : ℝ) := by
        field_simp [Real.pi_ne_zero, hβ.ne']
        ring

/-- Large-`N` asymptotic expansion of `∂_r spcIntFourRenorm` (Section IV.C, eq. `4Df`) with
`O(N^{-2})` remainder for fixed `r > 0` and `β > 0`. -/
theorem spcIntFourRenorm_deriv_isBigO {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    (fun N : ℕ ↦
      deriv (fun t : ℝ ↦ spcIntFourRenorm (N : ℝ) t β) r -
        (-(r * (N : ℝ) ^ 2 / (2 * β ^ 4)) -
          r ^ 3 / (8 * π ^ 2 * β ^ 4) *
            (Real.log (4 * π / r) + Real.log N + 1 / 2)))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (3 * r ^ 5 / (256 * π ^ 4 * β ^ 4)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [(spcIntFourRenorm_hasDerivAt_r (N : ℝ) hr hβ).deriv, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact spcIntFourRenorm_deriv_sub_asym_bound hN hr hβ

private lemma abs_log_le_inv_add_self {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t⁻¹ + t := by
  rcases le_or_gt 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hlog := Real.log_le_sub_one_of_pos ht
    have hinv : 0 ≤ t⁻¹ := (inv_pos.mpr ht).le
    linarith
  · rw [abs_of_nonpos (Real.log_nonpos ht.le h1.le), ← Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    linarith

private lemma integral_cube_mul_log_div {K : ℝ} (hK : 0 < K) (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, t ^ 3 * (Real.log (K / t) + C) =
      (r ^ 4 / 4) * (Real.log (K / r) + C + 1 / 4) := by
  let f : ℝ → ℝ := fun t ↦ t ^ 3 * (Real.log (K / t) + C)
  let G : ℝ → ℝ := fun t ↦ (t ^ 4 / 4) * (Real.log (K / t) + C + 1 / 4)
  have hf_bound : ∀ t ∈ Set.Ioc (0 : ℝ) r,
      ‖f t‖ ≤ r ^ 3 * (|Real.log K| + |C|) + r ^ 2 + r ^ 4 := by
    intro t ⟨ht0, htr⟩
    have hlog : |Real.log (K / t) + C| ≤ |Real.log K| + (t⁻¹ + t) + |C| := by
      rw [Real.log_div hK.ne' ht0.ne']
      calc |Real.log K - Real.log t + C|
          ≤ |Real.log K - Real.log t| + |C| := abs_add_le _ _
        _ ≤ |Real.log K| + |Real.log t| + |C| := by gcongr; exact abs_sub _ _
        _ ≤ |Real.log K| + (t⁻¹ + t) + |C| := by gcongr; exact abs_log_le_inv_add_self ht0
    have h3_inv : t ^ 3 * t⁻¹ = t ^ 2 := by
      field_simp [ht0.ne']
    have h3_mul : t ^ 3 * t = t ^ 4 := by ring
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht0 3)]
    calc t ^ 3 * |Real.log (K / t) + C|
        ≤ t ^ 3 * (|Real.log K| + (t⁻¹ + t) + |C|) :=
          mul_le_mul_of_nonneg_left hlog (pow_pos ht0 3).le
      _ = t ^ 3 * (|Real.log K| + |C|) + t ^ 3 * t⁻¹ + t ^ 3 * t := by ring
      _ = t ^ 3 * (|Real.log K| + |C|) + t ^ 2 + t ^ 4 := by rw [h3_inv, h3_mul]
      _ ≤ r ^ 3 * (|Real.log K| + |C|) + r ^ 2 + r ^ 4 := by gcongr
  have hf_meas : Measurable f := by
    dsimp only [f]
    exact (measurable_id.pow_const 3).mul
      (((measurable_const.div measurable_id).log).add_const C)
  have hf_int_on : ∀ b : ℝ, 0 ≤ b → b ≤ r → IntervalIntegrable f volume 0 b := by
    intro b hb0 hbr
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb0]
    have hconst : IntegrableOn (fun _ : ℝ ↦ r ^ 3 * (|Real.log K| + |C|) + r ^ 2 + r ^ 4)
        (Set.Ioc 0 b) := integrableOn_const (measure_Ioc_lt_top.ne)
    refine hconst.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hf_bound t ⟨ht.1, ht.2.trans hbr⟩
  have heps : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∫ t in ε..r, f t = G r - G ε := by
    intro ε ⟨hε0, hεr⟩
    have hG : ∀ t ∈ Set.uIcc ε r, HasDerivAt G (f t) t := by
      intro t ht
      rw [Set.uIcc_of_le hεr.le] at ht
      have ht0 : 0 < t := hε0.trans_le ht.1
      have hp1 : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 4) (t ^ 3) t :=
        ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by ring)
      have hdiv : HasDerivAt (fun z : ℝ ↦ K / z) (-K / t ^ 2) t :=
        (((hasDerivAt_id' t).inv ht0.ne').const_mul K).congr_deriv (by field_simp [ht0.ne'])
      have hp2 : HasDerivAt (fun z : ℝ ↦ Real.log (K / z) + C + 1 / 4) (-t⁻¹) t :=
        (((hdiv.log (div_pos hK ht0).ne').add_const C).add_const (1 / 4)).congr_deriv
          (by field_simp [hK.ne', ht0.ne'])
      refine (hp1.mul hp2).congr_deriv ?_
      dsimp only [f]
      field_simp [ht0.ne']
      ring
    have hint : IntervalIntegrable f volume ε r :=
      (hf_int_on r hr.le le_rfl).mono_set (by
        rw [Set.uIcc_of_le hεr.le, Set.uIcc_of_le hr.le]
        exact Set.Icc_subset_Icc hε0.le le_rfl)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  have hlim_G : Tendsto (fun ε : ℝ ↦ G r - G ε) (𝓝[>] 0) (𝓝 (G r)) := by
    have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) :=
      (tendsto_pow_mul_log_div_nhdsGT_zero (k := 4) (by norm_num) hK (C + 1 / 4) (1 / 4)).congr
        fun t ↦ by dsimp only [G]; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hG0
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t in ε..r, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, f t)) := by
    have hsplit : ∀ ε ∈ Set.Ioo (0 : ℝ) r,
        (∫ t in ε..r, f t) = (∫ t in (0 : ℝ)..r, f t) - ∫ t in (0 : ℝ)..ε, f t := by
      intro ε ⟨hε0, hεr⟩
      have h1 := hf_int_on ε hε0.le hεr.le
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1
        (by
          have hi := hf_int_on r hr.le le_rfl
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεr.le]
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le] at hi
          exact hi.mono_set (Set.Ioc_subset_Ioc_left hε0.le))
      linarith
    let M : ℝ := r ^ 3 * (|Real.log K| + |C|) + r ^ 2 + r ^ 4
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using ((continuous_const_mul M).tendsto 0).mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
      calc ‖∫ t in (0 : ℝ)..ε, f t‖
          ≤ ∫ t in (0 : ℝ)..ε, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hε0.le
        _ ≤ ∫ t in (0 : ℝ)..ε, M := by
            refine intervalIntegral.integral_mono_on hε0.le
              (hf_int_on ε hε0.le hεr.le).norm intervalIntegrable_const fun t ht ↦ ?_
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · dsimp only [f, M]
              simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
                norm_zero]
              positivity
            · exact hf_bound t ⟨ht0, ht.2.trans hεr.le⟩
        _ = M * ε := by simp [smul_eq_mul, mul_comm]
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r, f t) - ∫ t in (0 : ℝ)..ε, f t)
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, f t)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact hsub.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε hε ↦ (hsplit ε hε).symm)
  exact tendsto_nhds_unique hlim_int (hlim_G.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr)
    fun ε hε ↦ (heps ε hε).symm))

/-- Uniform `O(r^6 / (β^4 N^2))` bound on the `spcIntFourRenorm` asymptotic expansion
(Section IV.C, eq. `4Dg`) valid for all `N ≥ 1`, `r > 0`, and `β > 0`. -/
theorem spcIntFourRenorm_sub_asym_bound {N : ℕ} (hN : 1 ≤ N) {r β : ℝ} (hr : 0 < r)
    (hβ : 0 < β) :
    |spcIntFourRenorm (N : ℝ) r β -
        (-(π ^ 2 * (N : ℝ) ^ 4 / (3 * β ^ 4)) - r ^ 2 * (N : ℝ) ^ 2 / (4 * β ^ 4) -
          r ^ 4 / (32 * π ^ 2 * β ^ 4) *
            (Real.log (4 * π / r) + Real.log N + 3 / 4))| ≤
      (r ^ 6 / (512 * π ^ 4 * β ^ 4)) * (N : ℝ) ^ (-2 : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 (N : ℝ) (t / β) β
  let p : ℝ → ℝ := fun t ↦ -(t * (N : ℝ) ^ 2 / (2 * β ^ 4)) -
    t ^ 3 / (8 * π ^ 2 * β ^ 4) * (Real.log (4 * π / t) + Real.log N + 1 / 2)
  have hg_int : IntervalIntegrable g volume 0 r :=
    (continuous_spcIntTwo_mul_t (N : ℝ) β hβ).intervalIntegrable 0 r
  have hp_int1 : IntervalIntegrable (fun t : ℝ ↦ -(t * (N : ℝ) ^ 2 / (2 * β ^ 4))) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦
      -(t * (N : ℝ) ^ 2 / (2 * β ^ 4))).intervalIntegrable 0 r
  have hp_int2 : IntervalIntegrable
      (fun t : ℝ ↦ -(1 / (8 * π ^ 2 * β ^ 4)) *
        (t ^ 3 * (Real.log (4 * π / t) + Real.log N + 1 / 2)))
      volume 0 r := by
    have hmeas : Measurable fun t : ℝ ↦
        t ^ 3 * (Real.log (4 * π / t) + Real.log N + 1 / 2) :=
      (measurable_id.pow_const 3).mul
        ((((measurable_const.div measurable_id).log).add_const (Real.log N)).add_const (1 / 2))
    have hint_core : IntervalIntegrable
        (fun t : ℝ ↦ t ^ 3 * (Real.log (4 * π / t) + Real.log N + 1 / 2)) volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      let M : ℝ := r ^ 3 * (|Real.log (4 * π)| + |Real.log N + 1 / 2|) + r ^ 2 + r ^ 4
      refine (integrableOn_const (measure_Ioc_lt_top.ne) (C := M)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, htr⟩
      have hlog : |Real.log (4 * π / t) + Real.log N + 1 / 2| ≤
          |Real.log (4 * π)| + (t⁻¹ + t) + |Real.log N + 1 / 2| := by
        rw [Real.log_div (by positivity) ht0.ne', add_assoc]
        calc |Real.log (4 * π) - Real.log t + (Real.log N + 1 / 2)|
            ≤ |Real.log (4 * π) - Real.log t| + |Real.log N + 1 / 2| := abs_add_le _ _
          _ ≤ |Real.log (4 * π)| + |Real.log t| + |Real.log N + 1 / 2| := by
              gcongr; exact abs_sub _ _
          _ ≤ |Real.log (4 * π)| + (t⁻¹ + t) + |Real.log N + 1 / 2| := by
              gcongr; exact abs_log_le_inv_add_self ht0
      have h3_inv : t ^ 3 * t⁻¹ = t ^ 2 := by field_simp [ht0.ne']
      have h3_mul : t ^ 3 * t = t ^ 4 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ht0 3)]
      calc t ^ 3 * |Real.log (4 * π / t) + Real.log N + 1 / 2|
          ≤ t ^ 3 * (|Real.log (4 * π)| + (t⁻¹ + t) + |Real.log N + 1 / 2|) :=
            mul_le_mul_of_nonneg_left hlog (pow_pos ht0 3).le
        _ = t ^ 3 * (|Real.log (4 * π)| + |Real.log N + 1 / 2|) + t ^ 3 * t⁻¹ + t ^ 3 * t := by
            ring
        _ = t ^ 3 * (|Real.log (4 * π)| + |Real.log N + 1 / 2|) + t ^ 2 + t ^ 4 := by
            rw [h3_inv, h3_mul]
        _ ≤ M := by dsimp [M]; gcongr
    exact hint_core.const_mul (-(1 / (8 * π ^ 2 * β ^ 4)))
  have hp_eq : p = fun t : ℝ ↦ -(t * (N : ℝ) ^ 2 / (2 * β ^ 4)) +
      -(1 / (8 * π ^ 2 * β ^ 4)) * (t ^ 3 * (Real.log (4 * π / t) + Real.log N + 1 / 2)) := by
    ext t
    dsimp only [p]
    ring
  have hp_int : IntervalIntegrable p volume 0 r := by
    rw [hp_eq]
    exact hp_int1.add hp_int2
  have hp_eval : ∫ t in (0 : ℝ)..r, p t =
      -(r ^ 2 * (N : ℝ) ^ 2 / (4 * β ^ 4)) -
        r ^ 4 / (32 * π ^ 2 * β ^ 4) * (Real.log (4 * π / r) + Real.log N + 3 / 4) := by
    rw [hp_eq, intervalIntegral.integral_add hp_int1 hp_int2, intervalIntegral.integral_const_mul]
    have h1 : (∫ t in (0 : ℝ)..r, -(t * (N : ℝ) ^ 2 / (2 * β ^ 4))) =
        -(r ^ 2 * (N : ℝ) ^ 2 / (4 * β ^ 4)) := by
      have hrw : (fun t : ℝ ↦ -(t * (N : ℝ) ^ 2 / (2 * β ^ 4))) =
          fun t : ℝ ↦ -((N : ℝ) ^ 2 / (2 * β ^ 4)) * t := by ext t; ring
      rw [hrw, intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    have h2 := integral_cube_mul_log_div (K := 4 * π) (by positivity) (Real.log N + 1 / 2) hr
    have h2' : (∫ t in (0 : ℝ)..r, t ^ 3 * (Real.log (4 * π / t) + Real.log N + 1 / 2)) =
        (r ^ 4 / 4) * (Real.log (4 * π / r) + Real.log N + 3 / 4) := by
      simpa only [add_assoc, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] using h2
    rw [h1, h2']
    ring
  have hdiff : spcIntFourRenorm (N : ℝ) r β -
        (-(π ^ 2 * (N : ℝ) ^ 4 / (3 * β ^ 4)) - r ^ 2 * (N : ℝ) ^ 2 / (4 * β ^ 4) -
          r ^ 4 / (32 * π ^ 2 * β ^ 4) * (Real.log (4 * π / r) + Real.log N + 3 / 4)) =
      ∫ t in (0 : ℝ)..r, (g t - p t) := by
    have h0 := spcIntFourRenorm_zero_eq (Nat.cast_nonneg N) β
    have hsub := spcIntFourRenorm_sub_zero_eq (N : ℝ) hr.le hβ
    rw [intervalIntegral.integral_sub hg_int hp_int]
    change _ = (∫ t in (0 : ℝ)..r, g t) - ∫ t in (0 : ℝ)..r, p t
    rw [← hsub, h0, hp_eval]
    ring
  rw [hdiff]
  let C : ℝ := 3 / (256 * π ^ 4 * β ^ 4) * (N : ℝ) ^ (-2 : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hbd_fn : ∀ t ∈ Set.Ioc (0 : ℝ) r, ‖g t - p t‖ ≤ C * t ^ 5 := by
    intro t ⟨ht0, _⟩
    rw [Real.norm_eq_abs]
    exact (spcIntFourRenorm_deriv_sub_asym_bound hN ht0 hβ).trans_eq (by dsimp [C]; ring)
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ C * t ^ 5) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ ↦ C * t ^ 5).intervalIntegrable 0 r
  calc |∫ t in (0 : ℝ)..r, (g t - p t)|
      = ‖∫ t in (0 : ℝ)..r, (g t - p t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..r, ‖g t - p t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hr.le
    _ ≤ ∫ t in (0 : ℝ)..r, C * t ^ 5 := by
        refine intervalIntegral.integral_mono_on hr.le (hg_int.sub hp_int).norm hbound_int
          fun t ⟨ht0, htr⟩ ↦ ?_
        rcases ht0.eq_or_lt with rfl | ht_pos
        · have hg0 : g 0 = 0 := by dsimp [g]; simp
          have hp0 : p 0 = 0 := by dsimp [p]; simp
          rw [hg0, hp0, sub_zero, norm_zero]
          positivity
        · exact hbd_fn t ⟨ht_pos, htr⟩
    _ = C * (r ^ 6 / 6) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by decide : 5 + 1 ≠ 0),
          sub_zero]
        ring
    _ = (r ^ 6 / (512 * π ^ 4 * β ^ 4)) * (N : ℝ) ^ (-2 : ℝ) := by
        dsimp [C]
        ring

/-- Large-`N` asymptotic expansion of `spcIntFourRenorm` (Section IV.C, eq. `4Dg`) with
`O(N^{-2})` remainder for fixed `r > 0` and `β > 0`. -/
theorem spcIntFour_log_asym {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    (fun N : ℕ ↦ spcIntFourRenorm (N : ℝ) r β -
      (-(π ^ 2 * (N : ℝ) ^ 4 / (3 * β ^ 4)) - r ^ 2 * (N : ℝ) ^ 2 / (4 * β ^ 4) -
        r ^ 4 / (32 * π ^ 2 * β ^ 4) *
          (Real.log (4 * π / r) + Real.log N + 3 / 4)))
      =O[atTop] fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (r ^ 6 / (512 * π ^ 4 * β ^ 4)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  exact spcIntFourRenorm_sub_asym_bound hN hr hβ

private lemma spcFourBoson_diff_integral_eq (N : ℕ) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    spcSumFourRenorm N r β - spcIntFourRenorm (N : ℝ) r β - spcFourBosonCounterterm N r β =
      -(π ^ 2 / (90 * β ^ 4)) +
        ∫ t in (0 : ℝ)..r, -(t / (2 * π * β ^ 2)) *
          (spcSumTwoBoson N (t / β) β - spcIntTwo 1 (N : ℝ) (t / β) β -
            (π / β ^ 2) * ((N : ℝ) + 1 / 6)) := by
  let f : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * spcSumTwoBoson N (t / β) β
  let g : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 (N : ℝ) (t / β) β
  let h : ℝ → ℝ := fun t ↦ -(t / (2 * π * β ^ 2)) * ((π / β ^ 2) * ((N : ℝ) + 1 / 6))
  have hf_cont : Continuous f := by
    dsimp only [f]
    simp_rw [spcSumTwoBoson_apply]
    fun_prop
  have hg_cont : Continuous g := continuous_spcIntTwo_mul_t (N : ℝ) β hβ
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hf_int : IntervalIntegrable f volume 0 r := hf_cont.intervalIntegrable 0 r
  have hg_int : IntervalIntegrable g volume 0 r := hg_cont.intervalIntegrable 0 r
  have hh_int : IntervalIntegrable h volume 0 r := hh_cont.intervalIntegrable 0 r
  have hh_eval : ∫ t in (0 : ℝ)..r, h t = -(r ^ 2 / (4 * β ^ 4)) * ((N : ℝ) + 1 / 6) := by
    have hrw : h = fun t : ℝ ↦ -(((N : ℝ) + 1 / 6) / (2 * β ^ 4)) * t := by
      ext t
      dsimp only [h]
      field_simp [Real.pi_ne_zero, hβ.ne']
    rw [hrw, intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
    ring
  have hcongr : (∫ t in (0 : ℝ)..r, -(t / (2 * π * β ^ 2)) *
      (spcSumTwoBoson N (t / β) β - spcIntTwo 1 (N : ℝ) (t / β) β -
        (π / β ^ 2) * ((N : ℝ) + 1 / 6))) =
      ∫ t in (0 : ℝ)..r, (f t - g t - h t) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [f, g, h]
    ring
  rw [hcongr, intervalIntegral.integral_sub (hf_int.sub hg_int) hh_int,
    intervalIntegral.integral_sub hf_int hg_int, hh_eval]
  change _ = -(π ^ 2 / (90 * β ^ 4)) +
    ((∫ t in (0 : ℝ)..r, f t) - (∫ t in (0 : ℝ)..r, g t) -
      -(r ^ 2 / (4 * β ^ 4)) * ((N : ℝ) + 1 / 6))
  rw [← spcSumFourRenorm_sub_zero_eq N hr hβ, ← spcIntFourRenorm_sub_zero_eq (N : ℝ) hr hβ,
    spcSumFourRenorm_zero_eq N β, spcIntFourRenorm_zero_eq (Nat.cast_nonneg N) β,
    spcFourBosonCounterterm_apply]
  ring

private lemma freeEnergyThermal_two_boson_eq {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    freeEnergyThermal 1 1 (t / β) β = -(π / (6 * β ^ 2)) * cBessel 2 1 t := by
  have hm : 0 < t / β := div_pos ht hβ
  rw [freeEnergyThermal_eq_radial le_rfl 1 (t / β) hβ,
    freeEnergyThermalRadial_eq_cBessel le_rfl (Or.inl rfl) hm hβ,
    freeEnergyOfScaling_apply, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, chiReal_two,
    div_mul_cancel₀ t hβ.ne']
  ring

private lemma spcFour_limit_integral_eq {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    let φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (t / (12 * β ^ 4)) * cBessel 2 1 t
    IntervalIntegrable φ volume 0 r ∧
      -(π ^ 2 / (90 * β ^ 4)) + ∫ t in (0 : ℝ)..r, φ t = freeEnergyThermal 3 1 (r / β) β := by
  intro φ
  have hcont_c2 : ContinuousOn (fun t : ℝ ↦ (t / (12 * β ^ 4)) * cBessel 2 1 t) (Set.Ioi 0) :=
    fun t (ht : t ∈ Set.Ioi 0) ↦
      ((continuousAt_id.div_const (12 * β ^ 4)).mul
        (differentiableAt_cBessel (D := 2) (by norm_num) (s := 1) (by norm_num)
          ht).continuousAt).continuousWithinAt
  have hlim0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hcb : Tendsto (cBessel 2 1) (𝓝[>] 0) (𝓝 1) := by
      simpa [cFreeUV_one] using tendsto_cBessel_uv (D := 2) le_rfl (Or.inl rfl)
    have ht0 : Tendsto (fun t : ℝ ↦ t / (12 * β ^ 4)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t / (12 * β ^ 4)) (𝓝 0) (𝓝 (0 / (12 * β ^ 4))) :=
        (continuous_id.div_const (12 * β ^ 4)).tendsto 0
      rw [zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun t : ℝ ↦ (t / (12 * β ^ 4)) * cBessel 2 1 t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using ht0.mul hcb
    exact hmul.congr' (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      dsimp only [φ]
      rw [ite_eq_right ht.not_ge])
  have hcontOn : ContinuousOn φ (Set.Icc 0 r) := by
    intro t ⟨ht0, _⟩
    rcases ht0.eq_or_lt with rfl | ht_pos
    · have hci : ContinuousWithinAt φ (Set.Ioi 0) 0 := by
        refine hlim0.mono_left (le_refl _) |>.trans_eq ?_
        dsimp only [φ]
        rw [ite_eq_left le_rfl]
      have hsub : Set.Icc (0 : ℝ) r ⊆ insert (0 : ℝ) (Set.Ioi 0) := fun z ⟨hz0, _⟩ ↦ by
        rcases hz0.eq_or_lt with rfl | hz_pos
        · exact Set.mem_insert 0 _
        · exact Set.mem_insert_of_mem 0 hz_pos
      exact (continuousWithinAt_insert_self.mpr hci).mono hsub
    · have hca : ContinuousAt φ t := by
        refine (hcont_c2.continuousAt (Ioi_mem_nhds ht_pos)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht_pos] with z (hz : 0 < z)
        dsimp only [φ]
        rw [ite_eq_right hz.not_ge]
      exact hca.continuousWithinAt
  have hint : IntervalIntegrable φ volume 0 r := hcontOn.intervalIntegrable_of_Icc hr.le
  refine ⟨hint, ?_⟩
  let G : ℝ → ℝ := fun t ↦ -(π ^ 2 / (90 * β ^ 4)) * cBessel 4 1 t
  have heps : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∫ t in ε..r, φ t = G r - G ε := by
    intro ε ⟨hε0, hεr⟩
    have hG : ∀ t ∈ Set.uIcc ε r, HasDerivAt G (φ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hεr.le] at ht
      have ht_pos : 0 < t := hε0.trans_le ht.1
      have hd := hasDerivAt_cBessel_add_two (D := 2) le_rfl (s := 1) (by norm_num) ht_pos
      push_cast at hd
      rw [chiReal_two, show (2 : ℝ) + 2 = 4 by norm_num, chiReal_four] at hd
      have hG_deriv : HasDerivAt G (-(π ^ 2 / (90 * β ^ 4)) *
          (-(15 / (2 * π ^ 2)) * t * cBessel 2 1 t)) t := by
        dsimp only [G]
        exact (hd.const_mul _).congr_deriv (by field_simp [Real.pi_ne_zero]; ring)
      refine hG_deriv.congr_deriv ?_
      dsimp only [φ]
      rw [ite_eq_right ht_pos.not_ge]
      field_simp [Real.pi_ne_zero]
      ring
    have hint_er : IntervalIntegrable φ volume ε r :=
      hint.mono_set (by
        rw [Set.uIcc_of_le hεr.le, Set.uIcc_of_le hr.le]
        exact Set.Icc_subset_Icc hε0.le le_rfl)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_er
  have hlim_G : Tendsto (fun ε : ℝ ↦ G r - G ε) (𝓝[>] 0)
      (𝓝 (G r - -(π ^ 2 / (90 * β ^ 4)))) := by
    have hc4 : Tendsto (cBessel 4 1) (𝓝[>] 0) (𝓝 1) := by
      simpa [cFreeUV_one] using tendsto_cBessel_uv (D := 4) (by norm_num) (Or.inl rfl)
    have hG0 : Tendsto G (𝓝[>] 0) (𝓝 (-(π ^ 2 / (90 * β ^ 4)))) := by
      simpa only [G, mul_one] using hc4.const_mul (-(π ^ 2 / (90 * β ^ 4)))
    exact tendsto_const_nhds.sub hG0
  have hlim_int : Tendsto (fun ε : ℝ ↦ ∫ t in ε..r, φ t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, φ t)) := by
    have hsplit : ∀ ε ∈ Set.Ioo (0 : ℝ) r,
        (∫ t in ε..r, φ t) = (∫ t in (0 : ℝ)..r, φ t) - ∫ t in (0 : ℝ)..ε, φ t := by
      intro ε ⟨hε0, hεr⟩
      have h1 : IntervalIntegrable φ volume 0 ε :=
        hint.mono_set (by
          rw [Set.uIcc_of_le hε0.le, Set.uIcc_of_le hr.le]
          exact Set.Icc_subset_Icc le_rfl hεr.le)
      have h2 : IntervalIntegrable φ volume ε r :=
        hint.mono_set (by
          rw [Set.uIcc_of_le hεr.le, Set.uIcc_of_le hr.le]
          exact Set.Icc_subset_Icc hε0.le le_rfl)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontOn
    have h0 : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, φ t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using ((continuous_const_mul (max M 0)).tendsto 0).mono_left nhdsWithin_le_nhds)
      filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε0, hεr⟩
      calc ‖∫ t in (0 : ℝ)..ε, φ t‖
          ≤ ∫ t in (0 : ℝ)..ε, ‖φ t‖ := intervalIntegral.norm_integral_le_integral_norm hε0.le
        _ ≤ ∫ t in (0 : ℝ)..ε, max M 0 := by
            refine intervalIntegral.integral_mono_on hε0.le
              (hint.mono_set (by
                rw [Set.uIcc_of_le hε0.le, Set.uIcc_of_le hr.le]
                exact Set.Icc_subset_Icc le_rfl hεr.le)).norm
              intervalIntegrable_const fun t ht ↦ ?_
            exact (hM t ⟨ht.1, ht.2.trans hεr.le⟩).trans (le_max_left M 0)
        _ = max M 0 * ε := by simp [smul_eq_mul, mul_comm]
    have hsub : Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..r, φ t) - ∫ t in (0 : ℝ)..ε, φ t)
        (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..r, φ t)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact hsub.congr' (eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε hε ↦ (hsplit ε hε).symm)
  have heq : ∫ t in (0 : ℝ)..r, φ t = G r - -(π ^ 2 / (90 * β ^ 4)) :=
    tendsto_nhds_unique hlim_int (hlim_G.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε hε ↦ (heps ε hε).symm))
  have hF3 : freeEnergyThermal 3 1 (r / β) β = G r := by
    have hm : 0 < r / β := div_pos hr hβ
    rw [freeEnergyThermal_eq_radial (by norm_num) 1 (r / β) hβ,
      freeEnergyThermalRadial_eq_cBessel (by norm_num) (Or.inl rfl) hm hβ,
      freeEnergyOfScaling_apply, show (3 + 1 : ℕ) = 4 from rfl,
      show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four, div_mul_cancel₀ r hβ.ne']
    dsimp only [G]
    ring
  rw [heq, hF3]
  ring

/-- Exact `D = 4` bosonic SpC modularity (Section IV.C, eqs. `4Da`–`4Dg`): for every `m > 0`
and `β > 0`, the regularized difference `spcSumFourRenorm - spcIntFourRenorm -
spcFourBosonCounterterm` converges as `N → ∞` to `freeEnergyThermal 3 1 m β`. -/
theorem tendsto_spcFourBoson_sub_int {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
        spcSumFourRenorm N (m * β) β - spcIntFourRenorm (N : ℝ) (m * β) β -
          spcFourBosonCounterterm N (m * β) β)
      atTop (𝓝 (freeEnergyThermal 3 1 m β)) := by
  let r : ℝ := m * β
  have hr : 0 < r := mul_pos hm hβ
  let φ : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (t / (12 * β ^ 4)) * cBessel 2 1 t
  obtain ⟨hφ_int, hφ_eval⟩ := spcFour_limit_integral_eq hr hβ
  have hr_div : r / β = m := by dsimp [r]; exact mul_div_cancel_right₀ m hβ.ne'
  rw [hr_div] at hφ_eval
  let f : ℕ → ℝ → ℝ := fun N t ↦ -(t / (2 * π * β ^ 2)) *
    (spcSumTwoBoson N (t / β) β - spcIntTwo 1 (N : ℝ) (t / β) β -
      (π / β ^ 2) * ((N : ℝ) + 1 / 6))
  let tailInvSq : ℕ → ℝ := fun N ↦ ∑' k : ℕ, (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2
  let ε : ℕ → ℝ := fun N ↦
    (r ^ 3 / (8 * π ^ 2 * β ^ 4)) * |harmonic N - Real.log N - Real.eulerMascheroniConstant| +
      (r ^ 5 / (128 * π ^ 4 * β ^ 4)) * tailInvSq N +
      (3 * r ^ 5 / (256 * π ^ 4 * β ^ 4)) * (N : ℝ) ^ (-2 : ℝ)
  have hinv_summable : Summable fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1) ^ 2 := by
    have h2 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    rw [← summable_nat_add_iff 1] at h2
    refine h2.congr fun l ↦ ?_
    push_cast
    rw [one_div, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_err_bd : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) r, ‖f N t - φ t‖ ≤ ε N := by
    intro N hN t ⟨ht0, htr⟩
    rcases ht0.eq_or_lt with rfl | ht_pos
    · have hf0 : f N 0 = 0 := by dsimp [f]; simp
      have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [ite_eq_left le_rfl]
      rw [hf0, hφ0, sub_zero, norm_zero]
      have ht_nn : 0 ≤ tailInvSq N := tsum_nonneg fun _ ↦ by positivity
      dsimp only [ε]
      positivity
    · have hmt : 0 < t / β := div_pos ht_pos hβ
      have htb : (t / β) * β = t := div_mul_cancel₀ t hβ.ne'
      have hzeta := spcTwoBoson_zetaReg_eq N hmt hβ
      rw [htb] at hzeta
      have hF2 : freeEnergyThermal 1 1 (t / β) β =
          -π / (6 * β ^ 2) + t / (2 * β ^ 2) -
            t ^ 2 / (4 * π * β ^ 2) *
              (Real.log (4 * π / t) + 1 / 2 - Real.eulerMascheroniConstant) +
            (2 * π / β ^ 2) * ∑' l : ℕ, (√((l + 1 : ℝ) ^ 2 + (t / (2 * π)) ^ 2) -
              (l + 1 : ℝ) - (t / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ))) := by
        rw [freeEnergyThermal_two_boson_eq ht_pos hβ, cBessel_two_boson_eq ht_pos]
        field_simp [Real.pi_ne_zero, hβ.ne']
        ring
      let Tt : ℕ → ℝ := fun l ↦ √((l + 1 : ℝ) ^ 2 + (t / (2 * π)) ^ 2) -
        (l + 1 : ℝ) - (t / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ))
      have hTs := summable_termT_shifted (a := 1) (by norm_num) t
      have hsplit := hTs.sum_add_tsum_nat_add N
      have hsum_sub : (∑ l ∈ Finset.range N, Tt l) - ∑' l : ℕ, Tt l = -∑' k : ℕ, Tt (k + N) := by
        linarith
      have hT_tail : |∑' k : ℕ, Tt (k + N)| ≤
          (r ^ 4 / (128 * π ^ 4)) * tailInvSq N := by
        have hTs_shift : Summable fun k : ℕ ↦ Tt (k + N) := (summable_nat_add_iff N).mpr hTs
        have hinv_shift : Summable fun k : ℕ ↦ (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
          have hs := (summable_nat_add_iff N).mpr hinv_summable
          exact hs.congr fun k ↦ by push_cast; rfl
        have hterm : ∀ k : ℕ, |Tt (k + N)| ≤
            (t ^ 4 / (128 * π ^ 4)) * ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2) := fun k ↦ by
          have hb := termT_shifted_bound (a := 1) (by norm_num) t (k + N)
          rw [Real.norm_eq_abs] at hb
          exact hb.trans_eq (by push_cast; ring)
        calc |∑' k : ℕ, Tt (k + N)|
            ≤ ∑' k : ℕ, |Tt (k + N)| := norm_tsum_le_tsum_norm hTs_shift.norm
          _ ≤ ∑' k : ℕ, (t ^ 4 / (128 * π ^ 4)) * ((1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 2) :=
              hTs_shift.norm.tsum_le_tsum hterm (hinv_shift.mul_left _)
          _ = (t ^ 4 / (128 * π ^ 4)) * tailInvSq N := by rw [tsum_mul_left]
          _ ≤ (r ^ 4 / (128 * π ^ 4)) * tailInvSq N := by
              have ht_nn : 0 ≤ tailInvSq N := tsum_nonneg fun _ ↦ by positivity
              gcongr
      have hint_bd := spcIntTwo_sub_asym_bound hN hmt hβ
      rw [htb] at hint_bd
      have hdiff_in :
          (spcSumTwoBoson N (t / β) β - spcIntTwo 1 (N : ℝ) (t / β) β -
              (π / β ^ 2) * ((N : ℝ) + 1 / 6)) -
            (-(π / (6 * β ^ 2)) * cBessel 2 1 t) =
            (t ^ 2 / (4 * π * β ^ 2)) *
                (harmonic N - Real.log N - Real.eulerMascheroniConstant) -
              (2 * π / β ^ 2) * (∑' k : ℕ, Tt (k + N)) -
              (spcIntTwo 1 (N : ℝ) (t / β) β -
                (π / β ^ 2) * ((N : ℝ) ^ 2 + t ^ 2 / (4 * π ^ 2) *
                  (Real.log (4 * π / t) + Real.log N + 1 / 2))) := by
        rw [← freeEnergyThermal_two_boson_eq ht_pos hβ, hzeta, hF2]
        dsimp only
        have hsum_rep :
            (∑ l ∈ Finset.range N, (√((l + 1 : ℝ) ^ 2 + (t / (2 * π)) ^ 2) -
              (l + 1 : ℝ) - (t / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ)))) =
            (∑' l : ℕ, (√((l + 1 : ℝ) ^ 2 + (t / (2 * π)) ^ 2) -
              (l + 1 : ℝ) - (t / (2 * π)) ^ 2 / (2 * (l + 1 : ℝ)))) -
              ∑' k : ℕ, Tt (k + N) := by
          dsimp only [Tt]
          linarith [hsum_sub]
        rw [hsum_rep]
        ring
      have hf_diff : f N t - φ t =
          -(t / (2 * π * β ^ 2)) *
            ((spcSumTwoBoson N (t / β) β - spcIntTwo 1 (N : ℝ) (t / β) β -
                (π / β ^ 2) * ((N : ℝ) + 1 / 6)) -
              (-(π / (6 * β ^ 2)) * cBessel 2 1 t)) := by
        dsimp only [f, φ]
        rw [ite_eq_right ht_pos.not_ge]
        field_simp [Real.pi_ne_zero]
        ring
      rw [Real.norm_eq_abs, hf_diff, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < t / (2 * π * β ^ 2)), hdiff_in]
      have htri :
          |(t ^ 2 / (4 * π * β ^ 2)) *
                (harmonic N - Real.log N - Real.eulerMascheroniConstant) -
              (2 * π / β ^ 2) * (∑' k : ℕ, Tt (k + N)) -
              (spcIntTwo 1 (N : ℝ) (t / β) β -
                (π / β ^ 2) * ((N : ℝ) ^ 2 + t ^ 2 / (4 * π ^ 2) *
                  (Real.log (4 * π / t) + Real.log N + 1 / 2)))| ≤
            (r ^ 2 / (4 * π * β ^ 2)) *
                |harmonic N - Real.log N - Real.eulerMascheroniConstant| +
              (2 * π / β ^ 2) * ((r ^ 4 / (128 * π ^ 4)) * tailInvSq N) +
              3 * r ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ) := by
        have h1 : |(t ^ 2 / (4 * π * β ^ 2)) *
              (harmonic N - Real.log N - Real.eulerMascheroniConstant)| ≤
            (r ^ 2 / (4 * π * β ^ 2)) *
              |harmonic N - Real.log N - Real.eulerMascheroniConstant| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < t ^ 2 / (4 * π * β ^ 2))]
          gcongr
        have h2 : |(2 * π / β ^ 2) * (∑' k : ℕ, Tt (k + N))| ≤
            (2 * π / β ^ 2) * ((r ^ 4 / (128 * π ^ 4)) * tailInvSq N) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / β ^ 2)]
          exact mul_le_mul_of_nonneg_left hT_tail (by positivity)
        have h3 : |spcIntTwo 1 (N : ℝ) (t / β) β -
              (π / β ^ 2) * ((N : ℝ) ^ 2 + t ^ 2 / (4 * π ^ 2) *
                (Real.log (4 * π / t) + Real.log N + 1 / 2))| ≤
            3 * r ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ) :=
          hint_bd.trans (by gcongr)
        let A := (t ^ 2 / (4 * π * β ^ 2)) *
          (harmonic N - Real.log N - Real.eulerMascheroniConstant)
        let B := (2 * π / β ^ 2) * (∑' k : ℕ, Tt (k + N))
        let C := spcIntTwo 1 (N : ℝ) (t / β) β -
          (π / β ^ 2) * ((N : ℝ) ^ 2 + t ^ 2 / (4 * π ^ 2) *
            (Real.log (4 * π / t) + Real.log N + 1 / 2))
        calc |A - B - C|
            ≤ |A - B| + |C| := abs_sub _ _
          _ ≤ (|A| + |B|) + |C| := add_le_add (abs_sub _ _) le_rfl
          _ ≤ _ := add_le_add (add_le_add h1 h2) h3
      calc (t / (2 * π * β ^ 2)) * |_ - _|
          ≤ (r / (2 * π * β ^ 2)) *
              ((r ^ 2 / (4 * π * β ^ 2)) *
                  |harmonic N - Real.log N - Real.eulerMascheroniConstant| +
                (2 * π / β ^ 2) * ((r ^ 4 / (128 * π ^ 4)) * tailInvSq N) +
                3 * r ^ 4 / (128 * π ^ 3 * β ^ 2) * (N : ℝ) ^ (-2 : ℝ)) := by
            gcongr
        _ = ε N := by
            dsimp only [ε]
            field_simp [Real.pi_ne_zero, hβ.ne']
            ring
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (r ^ 3 / (8 * π ^ 2 * β ^ 4)) *
        |harmonic N - Real.log N - Real.eulerMascheroniConstant|) atTop (𝓝 0) := by
      have hharm : Tendsto (fun N : ℕ ↦ |harmonic N - Real.log N - Real.eulerMascheroniConstant|)
          atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using
          (Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant).abs
      simpa only [mul_zero] using hharm.const_mul (r ^ 3 / (8 * π ^ 2 * β ^ 4))
    have h2 : Tendsto (fun N : ℕ ↦ (r ^ 5 / (128 * π ^ 4 * β ^ 4)) * tailInvSq N) atTop (𝓝 0) := by
      have htail : Tendsto tailInvSq atTop (𝓝 0) := by
        have ht := tendsto_sum_nat_add (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1) ^ 2)
        refine ht.congr fun N ↦ tsum_congr fun k ↦ ?_
        push_cast
        ring
      simpa only [mul_zero] using htail.const_mul (r ^ 5 / (128 * π ^ 4 * β ^ 4))
    have h3 : Tendsto (fun N : ℕ ↦ (3 * r ^ 5 / (256 * π ^ 4 * β ^ 4)) * (N : ℝ) ^ (-2 : ℝ))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using hpow.const_mul (3 * r ^ 5 / (256 * π ^ 4 * β ^ 4))
    simpa only [add_zero] using (h1.add h2).add h3
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..r, f N t)
      atTop (𝓝 (∫ t in (0 : ℝ)..r, φ t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hε_lim.const_mul r)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hf_int : IntervalIntegrable (f N) volume 0 r := by
      have hf_cont : Continuous (f N) := by
        dsimp only [f]
        simp_rw [spcSumTwoBoson_apply]
        have hc_int : Continuous fun t : ℝ ↦ spcIntTwo 1 (N : ℝ) (t / β) β := by
          let R_fn := fun t : ℝ ↦ -(t / (2 * π * β ^ 2)) * spcIntTwo 1 (N : ℝ) (t / β) β
          have heq : spcIntTwo 1 (N : ℝ) (0 / β) β = spcIntTwo 1 (N : ℝ) 0 β := by simp
          have hf_sub : Continuous fun t : ℝ ↦
              ∫ x in (-(N : ℝ))..(N : ℝ), √((t / β) ^ 2 + (2 * π * x / β) ^ 2) := by
            refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
            let R₀ : ℝ := |t₀| + 1
            let B₀ : ℝ := √((R₀ / β) ^ 2 + (2 * π * (N : ℝ) / β) ^ 2)
            have hsub : Continuous fun p : Set.Icc (t₀ - 1) (t₀ + 1) ↦
                ∫ x in (-(N : ℝ))..(N : ℝ), √(((p : ℝ) / β) ^ 2 + (2 * π * x / β) ^ 2) := by
              refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ : ℝ ↦ B₀)
                (fun p ↦ (by fun_prop : Continuous fun x : ℝ ↦
                  √(((p : ℝ) / β) ^ 2 + (2 * π * x / β) ^ 2)).aestronglyMeasurable)
                (fun p ↦ Eventually.of_forall fun x hx ↦ ?_)
                intervalIntegrable_const
                (Eventually.of_forall fun x _ ↦
                  (by fun_prop : Continuous fun p : Set.Icc (t₀ - 1) (t₀ + 1) ↦
                    √(((p : ℝ) / β) ^ 2 + (2 * π * x / β) ^ 2)))
              have hp_abs : |(p : ℝ)| ≤ R₀ := by
                have ⟨hp1, hp2⟩ := p.2
                rw [abs_le]
                constructor <;> linarith [abs_le.mp (le_refl |t₀|)]
              have hx_abs : |x| ≤ (N : ℝ) := by
                rw [Set.uIoc_of_le (by linarith [N.cast_nonneg (α := ℝ)])] at hx
                exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
              have hp_sq : ((p : ℝ) / β) ^ 2 ≤ (R₀ / β) ^ 2 := by
                rw [div_pow, div_pow]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                rw [← sq_abs (p : ℝ)]
                exact sq_le_sq' (by linarith [abs_nonneg (p : ℝ)]) hp_abs
              have hx_sq : (2 * π * x / β) ^ 2 ≤ (2 * π * (N : ℝ) / β) ^ 2 := by
                rw [div_pow, div_pow]
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                have h2π : |2 * π * x| ≤ 2 * π * (N : ℝ) := by
                  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
                  exact mul_le_mul_of_nonneg_left hx_abs (by positivity)
                rw [← sq_abs (2 * π * x)]
                exact sq_le_sq' (by linarith [abs_nonneg (2 * π * x)]) h2π
              rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
              exact Real.sqrt_le_sqrt (by linarith)
            exact (continuousOn_iff_continuous_domRestrict.mpr hsub).continuousAt
              (Icc_mem_nhds (by linarith) (by linarith))
          simpa only [spcIntTwo_apply] using hf_sub.const_mul (1 / (2 * β))
        exact (by fun_prop : Continuous fun t : ℝ ↦ -(t / (2 * π * β ^ 2))).mul
          (((by fun_prop : Continuous fun t : ℝ ↦
            (1 / (2 * β)) * ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
              √((t / β) ^ 2 + (2 * π * (n : ℝ) / β) ^ 2)).sub hc_int).sub continuous_const)
      exact hf_cont.intervalIntegrable 0 r
    rw [norm_norm, ← intervalIntegral.integral_sub hf_int hφ_int]
    calc ‖∫ t in (0 : ℝ)..r, (f N t - φ t)‖
        ≤ ∫ t in (0 : ℝ)..r, ‖f N t - φ t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.le
      _ ≤ ∫ _ in (0 : ℝ)..r, ε N :=
          intervalIntegral.integral_mono_on hr.le (hf_int.sub hφ_int).norm
            intervalIntegrable_const (h_err_bd N hN)
      _ = r * ε N := by simp [smul_eq_mul]
  have hall := (tendsto_const_nhds.add hint_lim).congr
    fun N ↦ (spcFourBoson_diff_integral_eq N hr.le hβ).symm
  rwa [hφ_eval] at hall

/-- Full `D = 4` bosonic SpC modularity matching (Section IV.C, eqs. `4De`, `c4D2`, `rhovac4D`):
for `m > 0` and `β > 0`, the `N → ∞` SpC limit equals `-(π^2 / (90 β^4)) * c_4(1, m β)`,
reproduces the exact small-`r` asymptotic expansion (with `-r^3 / (12 π β^4)` from the `n = 0`
zero mode), and extracts `m^4 / (32 π^2) * (log(4 π / r) + 3 / 4 - γ_E)` matching
`vacuumEnergy 4`. -/
theorem spcFourBoson_matching_eq {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
        spcSumFourRenorm N (m * β) β - spcIntFourRenorm (N : ℝ) (m * β) β -
          spcFourBosonCounterterm N (m * β) β)
      atTop (𝓝 (-(π ^ 2 / (90 * β ^ 4)) * cBessel 4 1 (m * β))) ∧
      ((fun r : ℝ ↦ -(π ^ 2 / (90 * β ^ 4)) * cBessel 4 1 r -
        (-(π ^ 2 / (90 * β ^ 4)) + r ^ 2 / (24 * β ^ 4) - r ^ 3 / (12 * π * β ^ 4) +
          r ^ 4 / (32 * π ^ 2 * β ^ 4) *
            (Real.log (4 * π / r) + 3 / 4 - Real.eulerMascheroniConstant)))
        =O[𝓝[>] 0] fun r : ℝ ↦ r ^ 6) ∧
      (-(π ^ 2 / (90 * β ^ 4)) *
        (-(45 / (16 * π ^ 4)) *
          (Real.log (4 * π / (m * β)) + 3 / 4 - Real.eulerMascheroniConstant))) *
        (m * β) ^ 4 =
      vacuumEnergy 4
        (-(45 / (16 * π ^ 4)) *
          (Real.log (4 * π / (m * β)) + 3 / 4 - Real.eulerMascheroniConstant)) m := by
  have hF_eq : freeEnergyThermal 3 1 m β = -(π ^ 2 / (90 * β ^ 4)) * cBessel 4 1 (m * β) := by
    rw [freeEnergyThermal_eq_radial (by norm_num) 1 m hβ,
      freeEnergyThermalRadial_eq_cBessel (by norm_num) (Or.inl rfl) hm hβ,
      freeEnergyOfScaling_apply, show (3 + 1 : ℕ) = 4 from rfl,
      show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
    ring
  refine ⟨by rw [← hF_eq]; exact tendsto_spcFourBoson_sub_int hm hβ, ?_, ?_⟩
  · have hO := cBessel_four_boson_isBigO.const_mul_left (-(π ^ 2 / (90 * β ^ 4)))
    refine hO.congr_left fun r ↦ ?_
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  · rw [rhovac_four_boson_eq m (m * β)]
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring

end Papers.arxiv_2404_02350
