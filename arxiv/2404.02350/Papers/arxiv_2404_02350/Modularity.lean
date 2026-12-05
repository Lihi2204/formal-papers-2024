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

public import PaperLib.NumberTheory.LSeries.HurwitzIdentities.Multiplication
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_02350.HeatKernelModularity
public import Papers.arxiv_2404_02350.NaiveCutoff

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Spatially Compactified Modularity: `D = 2` Fermions & `D = 4` Boson Modes (Sec. IV.C)

This module formalizes the `D = 2` fermionic spatially compactified (SpC) modularity proof and
the single-mode `D = 4` bosonic momentum-cutoff reduction of Section IV.C of André LeClair,
*Thermodynamic formulation of vacuum energy density in flat spacetime and potential implications
for the cosmological constant* (`arXiv:2404.02350v1`, JHEP 2024), building on
`HeatKernelModularity`. The full `D = 4` bosonic summation, continuum asymptotics, and small-`r`
modularity matching follow in `ModularityFourD`.

## Main declarations

* `hurwitzZeta_half_eq`, `hurwitzZeta_half_one_eq`, `two_mul_hurwitzZeta_half_neg_one`,
  `sum_inv_nat_add_half`, `tendsto_sum_inv_nat_add_half_sub_log`,
  `spcSumTwoFermion`, `spcSumTwoFermion_def`, `spcSumTwoFermion_apply`, `spcSumTwoFermion_eq`,
  `spcTwoFermion_zetaReg_eq`, `tendsto_spcTwoFermion_sub_int`.
* `spcFourBosonMode`, `spcFourBosonMode_def`, `spcFourBosonMode_apply`,
  `spcFourBosonMode_eq_radial`, `spcFourModeIntegral_eq`, `spcFourBosonMode_eq_sub`,
  `spcFourBosonModeRenorm`, `spcFourBosonModeRenorm_def`, `spcFourBosonModeRenorm_apply`,
  `spcFourBosonModeRenorm_hasDerivAt_r`, `spcFourBoson_zero_value`.

## Source correspondence

* `CCDefined.tex`, Section IV.C:
  - `D = 2` fermions (lines 1049–1068, eqs. `Hurwitz`, `Hurwitz2`, `fermion1`).
  - `D = 4` boson mode reduction and `m = 0` value (lines 1074–1103, eqs. `4Da`–`4Db`, `4De`).
-/

public section

namespace Papers.arxiv_2404_02350

open Asymptotics Filter MeasureTheory Set Real Complex
open scoped Topology

/-! ### Section 1: `D = 2` Fermions (eqs. `Hurwitz`–`fermion1`) -/

/-- Hurwitz zeta duplication specialization `ζ(s, 1/2) = (2^s - 1) ζ(s)` for `s ≠ 1`
(Section IV.C, eq. `Hurwitz2`). -/
theorem hurwitzZeta_half_eq {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s =
      ((2 : ℂ) ^ s - 1) * riemannZeta s :=
  HurwitzZeta.hurwitzZeta_half hs

/-- Exact `s = 1` pole shift `ζ(1, 1/2) = ζ(1) + 2 log 2` showing the extra `2 log 2` relative
to eq. `fermion1` of `arXiv:2404.02350v1`. -/
theorem hurwitzZeta_half_one_eq :
    HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 1 =
      riemannZeta 1 + (2 : ℂ) * Real.log 2 :=
  HurwitzZeta.hurwitzZeta_half_one_eq_riemannZeta_add

/-- Zeta value `2 ζ(-1, 1/2) = 1 / 12` for the fermionic half-integer sum
(Section IV.C, eq. `fermion1`). -/
theorem two_mul_hurwitzZeta_half_neg_one :
    2 * HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) (-1) = 1 / 12 := by
  rw [hurwitzZeta_half_eq (by norm_num)]
  have hz : riemannZeta (-1) = -1 / 12 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 1
    simp only [Nat.cast_one, pow_one, one_add_one_eq_two] at h
    rw [h]
    norm_num [bernoulli]
  have h2 : (2 : ℂ) ^ (-1 : ℂ) = 1 / 2 := by
    rw [show (-1 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg_one]
    norm_num
  rw [hz, h2]
  norm_num

/-- Finite harmonic identity `∑_{n=0}^{N-1} 1 / (n + 1/2) = 2 H_{2N} - H_N`. -/
theorem sum_inv_nat_add_half (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ) =
      2 * (harmonic (2 * N) : ℝ) - (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      harmonic_succ (2 * N + 1), harmonic_succ (2 * N), harmonic_succ N]
    push_cast
    have h1 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (N : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h4 : ((N : ℝ) + 1 / 2) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring

/-- Large-`N` limit `∑_{n=0}^{N-1} 1 / (n + 1/2) - log N → γ_E + 2 log 2` as `N → ∞`,
shifting `log(4 π / r)` to `log(π / r)`. -/
theorem tendsto_sum_inv_nat_add_half_sub_log :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)) - Real.log N)
      atTop (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2)) := by
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hharm2 :
      Tendsto (fun N : ℕ ↦ (harmonic (2 * N) : ℝ) - Real.log ((2 * N : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp h2N
  have hcomb :
      Tendsto (fun N : ℕ ↦
          2 * ((harmonic (2 * N) : ℝ) - Real.log ((2 * N : ℕ) : ℝ)) -
            ((harmonic N : ℝ) - Real.log N) + 2 * Real.log 2)
        atTop (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2)) := by
    have h := ((hharm2.const_mul 2).sub Real.tendsto_harmonic_sub_log).add
      (tendsto_const_nhds (x := 2 * Real.log 2))
    rwa [show 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant + 2 * Real.log 2 =
      Real.eulerMascheroniConstant + 2 * Real.log 2 by ring] at h
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log N := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hN_pos.ne']
  rw [sum_inv_nat_add_half N, hlog2N]
  ring

/-- `D = 2` spatially compactified fermionic mode sum with Matsubara cutoff `N`
(Section IV.C, eq. `spactified1` for `s = -1`):
`F_sum(N, m, β) = -(1 / (2 β)) ∑_{n=-N}^{N-1} √(m^2 + (2 π (n + 1/2) / β)^2)`. -/
noncomputable def spcSumTwoFermion (N : ℕ) (m β : ℝ) : ℝ :=
  -(1 / (2 * β)) *
    ∑ n ∈ Finset.Ico (-(N : ℤ)) N, √(m ^ 2 + (2 * π * ((n : ℝ) + 1 / 2) / β) ^ 2)

/-- Unapplied definitional equality for `spcSumTwoFermion`. -/
theorem spcSumTwoFermion_def :
    spcSumTwoFermion = fun (N : ℕ) (m β : ℝ) ↦
      -(1 / (2 * β)) *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, √(m ^ 2 + (2 * π * ((n : ℝ) + 1 / 2) / β) ^ 2) := by
  ext N m β
  rw [spcSumTwoFermion]

/-- Definitional expansion of `spcSumTwoFermion`. -/
@[simp]
theorem spcSumTwoFermion_apply (N : ℕ) (m β : ℝ) :
    spcSumTwoFermion N m β =
      -(1 / (2 * β)) *
        ∑ n ∈ Finset.Ico (-(N : ℤ)) N, √(m ^ 2 + (2 * π * ((n : ℝ) + 1 / 2) / β) ^ 2) := by
  rw [spcSumTwoFermion]

/-- Symmetric pairing of positive and negative half-integer Matsubara modes in `spcSumTwoFermion`
for `β ≠ 0`. -/
theorem spcSumTwoFermion_eq (N : ℕ) (m : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    spcSumTwoFermion N m β =
      -(1 / β) * ∑ n ∈ Finset.range N, √(m ^ 2 + (2 * π * (n + 1 / 2 : ℝ) / β) ^ 2) := by
  have hsum_split :
      (∑ n ∈ Finset.Ico (-(N : ℤ)) N, √(m ^ 2 + (2 * π * ((n : ℝ) + 1 / 2) / β) ^ 2)) =
        2 * ∑ k ∈ Finset.range N, √(m ^ 2 + (2 * π * (k + 1 / 2 : ℝ) / β) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIco : Finset.Ico (-(N + 1 : ℤ)) (N + 1 : ℤ) =
          insert (-(N + 1 : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hmem1 : (-(N + 1 : ℤ)) ∉ insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      have hmem2 : (N : ℤ) ∉ Finset.Ico (-(N : ℤ)) N := by
        simp only [Finset.mem_Ico]
        omega
      rw [Nat.cast_add, Nat.cast_one, hIco, Finset.sum_insert hmem1, Finset.sum_insert hmem2,
        ih, Finset.sum_range_succ]
      have hneg : √(m ^ 2 + (2 * π * (((-(N + 1 : ℤ) : ℤ) : ℝ) + 1 / 2) / β) ^ 2) =
          √(m ^ 2 + (2 * π * (N + 1 / 2 : ℝ) / β) ^ 2) := by
        congr 2
        push_cast
        ring
      have hpos : √(m ^ 2 + (2 * π * ((N : ℤ) + 1 / 2 : ℝ) / β) ^ 2) =
          √(m ^ 2 + (2 * π * (N + 1 / 2 : ℝ) / β) ^ 2) := by
        congr 2
      rw [hneg, hpos]
      ring
  rw [spcSumTwoFermion_apply, hsum_split]
  field_simp [hβ]

/-- Explicit UV-divergence cancellation in `D = 2` fermionic SpC modularity: all `N^2` and
`log N` divergences cancel identically, leaving the shifted harmonic difference
`∑_{n=0}^{N-1} 1/(n+1/2) - log N - 2 log 2`, the convergent series, and the `O(N^{-2})`
continuum remainder. -/
theorem spcTwoFermion_zetaReg_eq (N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    let r : ℝ := m * β
    let a : ℝ := r / (2 * π)
    let S : ℝ := ∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)
    let Tf : ℕ → ℝ := fun l ↦
      √((l + 1 / 2 : ℝ) ^ 2 + a ^ 2) - (l + 1 / 2 : ℝ) - a ^ 2 / (2 * (l + 1 / 2 : ℝ))
    spcSumTwoFermion N m β - spcIntTwo (-1) (N : ℝ) m β - π / (12 * β ^ 2) =
      -π / (12 * β ^ 2) +
        r ^ 2 / (4 * π * β ^ 2) *
          (Real.log (π / r) + 1 / 2 - (S - Real.log N - 2 * Real.log 2)) -
        (2 * π / β ^ 2) * ∑ l ∈ Finset.range N, Tf l +
        (spcIntTwo 1 (N : ℝ) m β -
          (π / β ^ 2) *
            ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
              (Real.log (4 * π / r) + Real.log N + 1 / 2))) := by
  intro r a S Tf
  have hr : 0 < r := mul_pos hm hβ
  have hsum_lin : ∑ l ∈ Finset.range N, (l + 1 / 2 : ℝ) = (N : ℝ) ^ 2 / 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hTf_split : (∑ l ∈ Finset.range N, Tf l) =
      (∑ l ∈ Finset.range N, √((l + 1 / 2 : ℝ) ^ 2 + a ^ 2)) -
        (N : ℝ) ^ 2 / 2 - (a ^ 2 / 2) * S := by
    have hrewrite : (∑ l ∈ Finset.range N, Tf l) =
        ∑ l ∈ Finset.range N, (√((l + 1 / 2 : ℝ) ^ 2 + a ^ 2) - (l + 1 / 2 : ℝ) -
          (a ^ 2 / 2) * ((1 : ℝ) / (l + 1 / 2 : ℝ))) :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [Tf]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_lin, ← Finset.mul_sum]
  have hsum_factor :
      spcSumTwoFermion N m β =
        -(2 * π / β ^ 2) * ∑ l ∈ Finset.range N, √((l + 1 / 2 : ℝ) ^ 2 + a ^ 2) := by
    rw [spcSumTwoFermion_eq N m hβ.ne']
    have hterm : ∀ l ∈ Finset.range N,
        √(m ^ 2 + (2 * π * (l + 1 / 2 : ℝ) / β) ^ 2) =
          (2 * π / β) * √((l + 1 / 2 : ℝ) ^ 2 + a ^ 2) := by
      intro l _
      have hc : 0 < 2 * π / β := by positivity
      rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      dsimp only [a, r]
      field_simp [Real.pi_ne_zero, hβ.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  have hint_neg : spcIntTwo (-1) (N : ℝ) m β = -spcIntTwo 1 (N : ℝ) m β := by
    simp only [spcIntTwo_apply]
    ring
  have hlog4 : Real.log (4 * π / r) = Real.log (π / r) + 2 * Real.log 2 := by
    rw [show 4 * π / r = (π / r) * 2 ^ 2 by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  rw [hsum_factor, hint_neg, hTf_split, hlog4]
  dsimp only [r, a]
  field_simp [Real.pi_ne_zero, hβ.ne']
  ring

/-- Exact `D = 2` fermionic SpC modularity (Section IV.C, eqs. `Hurwitz`–`fermion1`):
the regularized SpC difference converges as `N → ∞` to `freeEnergyThermal 1 (-1) m β`. -/
theorem tendsto_spcTwoFermion_sub_int {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
        spcSumTwoFermion N m β - spcIntTwo (-1) (N : ℝ) m β - π / (12 * β ^ 2))
      atTop (𝓝 (freeEnergyThermal 1 (-1) m β)) := by
  let r : ℝ := m * β
  let a : ℝ := r / (2 * π)
  let Tf : ℕ → ℝ := fun l ↦
    √((l + 1 / 2 : ℝ) ^ 2 + a ^ 2) - (l + 1 / 2 : ℝ) - a ^ 2 / (2 * (l + 1 / 2 : ℝ))
  have hr : 0 < r := mul_pos hm hβ
  have hF_eq : freeEnergyThermal 1 (-1) m β =
      -π / (12 * β ^ 2) +
        r ^ 2 / (4 * π * β ^ 2) * (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant) -
        (2 * π / β ^ 2) * ∑' l : ℕ, Tf l := by
    rw [freeEnergyThermal_eq_radial le_rfl (-1) m hβ,
      freeEnergyThermalRadial_eq_cBessel le_rfl (Or.inr rfl) hm hβ,
      freeEnergyOfScaling_apply, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, chiReal_two,
      cBessel_two_fermion_eq hr]
    dsimp only [r, a, Tf]
    field_simp [Real.pi_ne_zero, hβ.ne']
    ring
  have h1 :
      Tendsto (fun N : ℕ ↦
          -π / (12 * β ^ 2) +
            r ^ 2 / (4 * π * β ^ 2) *
              (Real.log (π / r) + 1 / 2 -
                ((∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)) - Real.log N -
                  2 * Real.log 2)))
        atTop
        (𝓝 (-π / (12 * β ^ 2) +
          r ^ 2 / (4 * π * β ^ 2) *
            (Real.log (π / r) + 1 / 2 - Real.eulerMascheroniConstant))) := by
    have hshift :
        Tendsto (fun N : ℕ ↦
            (∑ n ∈ Finset.range N, (1 : ℝ) / (n + 1 / 2 : ℝ)) - Real.log N - 2 * Real.log 2)
          atTop (𝓝 Real.eulerMascheroniConstant) := by
      have h := tendsto_sum_inv_nat_add_half_sub_log.sub
        (tendsto_const_nhds (x := 2 * Real.log 2))
      rwa [add_sub_cancel_right] at h
    exact (tendsto_const_nhds.add ((tendsto_const_nhds.sub hshift).const_mul _)).congr
      fun _ ↦ rfl
  have h2 : Tendsto (fun N : ℕ ↦ (2 * π / β ^ 2) * ∑ l ∈ Finset.range N, Tf l)
      atTop (𝓝 ((2 * π / β ^ 2) * ∑' l : ℕ, Tf l)) :=
    ((summable_termT_shifted (a := 1 / 2) le_rfl r).hasSum.tendsto_sum_nat).const_mul _
  have h3 :
      Tendsto (fun N : ℕ ↦
          spcIntTwo 1 (N : ℝ) m β -
            (π / β ^ 2) *
              ((N : ℝ) ^ 2 + r ^ 2 / (4 * π ^ 2) *
                (Real.log (4 * π / r) + Real.log N + 1 / 2)))
        atTop (𝓝 0) :=
    (spcIntTwo_isBigO hm hβ).trans_tendsto
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  have hall := ((h1.sub h2).add h3).congr (fun N ↦ (spcTwoFermion_zetaReg_eq N hm hβ).symm)
  rw [add_zero, ← hF_eq] at hall
  exact hall

/-! ### Section 2: `D = 4` Bosons (eqs. `4Da`–`4Dg`) -/

/-- `D = 4` bosonic SpC momentum-cutoff mode integral over the 2D transverse momentum ball
`‖k‖ ≤ k_c` at Matsubara index `n` (Section IV.C, eq. `spactified1` for `d = 3, s = 1`). -/
noncomputable def spcFourBosonMode (n : ℤ) (m β kc : ℝ) : ℝ :=
  (1 / (2 * β)) * ∫ k : EuclideanSpace ℝ (Fin 2) in Metric.closedBall 0 kc,
    (1 / (2 * π) ^ 2) * √(‖k‖ ^ 2 + (2 * π * (n : ℝ) / β) ^ 2 + m ^ 2)

/-- Unapplied definitional equality for `spcFourBosonMode`. -/
theorem spcFourBosonMode_def :
    spcFourBosonMode = fun (n : ℤ) (m β kc : ℝ) ↦
      (1 / (2 * β)) * ∫ k : EuclideanSpace ℝ (Fin 2) in Metric.closedBall 0 kc,
        (1 / (2 * π) ^ 2) * √(‖k‖ ^ 2 + (2 * π * (n : ℝ) / β) ^ 2 + m ^ 2) := by
  ext n m β kc
  rw [spcFourBosonMode]

/-- Definitional expansion of `spcFourBosonMode`. -/
@[simp]
theorem spcFourBosonMode_apply (n : ℤ) (m β kc : ℝ) :
    spcFourBosonMode n m β kc =
      (1 / (2 * β)) * ∫ k : EuclideanSpace ℝ (Fin 2) in Metric.closedBall 0 kc,
        (1 / (2 * π) ^ 2) * √(‖k‖ ^ 2 + (2 * π * (n : ℝ) / β) ^ 2 + m ^ 2) := by
  rw [spcFourBosonMode]

/-- Polar-coordinate reduction and momentum rescaling `k ↦ 2 π k / β` of `spcFourBosonMode`
(Section IV.C, eq. `4Da`) for `β > 0` and `kc ≥ 0`. -/
theorem spcFourBosonMode_eq_radial (n : ℤ) (m : ℝ) {β kc : ℝ} (hβ : 0 < β) (hkc : 0 ≤ kc) :
    spcFourBosonMode n m β kc =
      (2 * π ^ 2 / β ^ 4) *
        ∫ x in (0 : ℝ)..(kc * β / (2 * π)),
          x * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2) := by
  let M : ℝ := √((2 * π * (n : ℝ) / β) ^ 2 + m ^ 2)
  have hM_sq : M ^ 2 = (2 * π * (n : ℝ) / β) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hnaive : spcFourBosonMode n m β kc = (1 / β) * naiveCutoffIntegral 2 1 M kc := by
    rw [spcFourBosonMode_apply, naiveCutoffIntegral_apply]
    have hcongr :
        (∫ k : EuclideanSpace ℝ (Fin 2) in Metric.closedBall 0 kc,
          (1 / (2 * π) ^ 2) * √(‖k‖ ^ 2 + (2 * π * (n : ℝ) / β) ^ 2 + m ^ 2)) =
          ∫ k : EuclideanSpace ℝ (Fin 2) in Metric.closedBall 0 kc,
            (1 / (2 * π) ^ 2) * √(‖k‖ ^ 2 + M ^ 2) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun k _ ↦ ?_
      rw [hM_sq, add_assoc]
    rw [hcongr]
    ring
  have hrad := naiveCutoffIntegral_eq_radial (d := 2) (by norm_num) 1 M hkc
  rw [naiveCutoffRadial_apply, omegaD_two] at hrad
  have hc_pos : 0 < 2 * π / β := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun k : ℝ ↦ k ^ (2 - 1) * √(k ^ 2 + M ^ 2)) (a := (0 : ℝ)) (b := kc * β / (2 * π))
    hc_pos.ne'
  rw [mul_zero, show (2 * π / β) * (kc * β / (2 * π)) = kc by
    field_simp [Real.pi_ne_zero, hβ.ne'], smul_eq_mul] at hcomp
  have hrescaled :
      (∫ k in (0 : ℝ)..kc, k ^ (2 - 1) * √(k ^ 2 + M ^ 2)) =
        (2 * π / β) ^ 3 *
          ∫ x in (0 : ℝ)..(kc * β / (2 * π)),
            x * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2) := by
    have h1 :
        (∫ k in (0 : ℝ)..kc, k ^ (2 - 1) * √(k ^ 2 + M ^ 2)) =
          (2 * π / β) *
            ∫ x in (0 : ℝ)..(kc * β / (2 * π)),
              ((2 * π / β) * x) ^ (2 - 1) * √(((2 * π / β) * x) ^ 2 + M ^ 2) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    have h2 :
        (∫ x in (0 : ℝ)..(kc * β / (2 * π)),
            ((2 * π / β) * x) ^ (2 - 1) * √(((2 * π / β) * x) ^ 2 + M ^ 2)) =
          (2 * π / β) ^ 2 *
            ∫ x in (0 : ℝ)..(kc * β / (2 * π)),
              x * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hsqrt : √(((2 * π / β) * x) ^ 2 + M ^ 2) =
          (2 * π / β) * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2) := by
        conv_rhs => rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
        rw [hM_sq]
        congr 1
        field_simp [Real.pi_ne_zero, hβ.ne']
        ring
      rw [hsqrt, show (2 - 1 : ℕ) = 1 by norm_num, pow_one]
      ring
    rw [h1, h2]
    ring
  rw [hnaive, hrad, hrescaled]
  field_simp [Real.pi_ne_zero, hβ.ne']

/-- Exact evaluation of the radial `D = 4` mode integral
`∫_0^{kc} x √(A^2 + x^2) dx = ((A^2 + kc^2)^{3/2} - |A|^3) / 3` for `kc ≥ 0`. -/
theorem spcFourModeIntegral_eq (A : ℝ) {kc : ℝ} (hkc : 0 ≤ kc) :
    ∫ x in (0 : ℝ)..kc, x * √(A ^ 2 + x ^ 2) =
      ((A ^ 2 + kc ^ 2) ^ (3 / 2 : ℝ) - |A| ^ 3) / 3 := by
  rcases eq_or_ne A 0 with rfl | hA
  · have hcongr : (∫ x in (0 : ℝ)..kc, x * √(0 ^ 2 + x ^ 2)) = ∫ x in (0 : ℝ)..kc, x ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hkc] at hx
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hx.1]
      ring
    have hpow : (kc ^ 2) ^ (3 / 2 : ℝ) = kc ^ 3 := by
      rw [← Real.rpow_natCast kc 2, ← Real.rpow_mul hkc,
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hcongr, integral_pow, zero_pow (by decide : 3 ≠ 0), sub_zero, zero_pow two_ne_zero,
      zero_add, abs_zero, zero_pow (by decide : 3 ≠ 0), sub_zero, hpow]
    ring
  · have hA_pos : 0 < A ^ 2 := sq_pos_of_ne_zero hA
    let F : ℝ → ℝ := fun x ↦ (A ^ 2 + x ^ 2) ^ (3 / 2 : ℝ) / 3
    have hF : ∀ x ∈ Set.uIcc 0 kc, HasDerivAt F (x * √(A ^ 2 + x ^ 2)) x := by
      intro x _
      have hpos : 0 < A ^ 2 + x ^ 2 := by positivity
      have hd : HasDerivAt (fun t : ℝ ↦ A ^ 2 + t ^ 2) (2 * x) x :=
        ((hasDerivAt_pow 2 x).const_add (A ^ 2)).congr_deriv (by ring)
      refine ((hd.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).div_const 3).congr_deriv ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ x * √(A ^ 2 + x ^ 2)) volume 0 kc :=
      (by fun_prop : Continuous fun x : ℝ ↦ x * √(A ^ 2 + x ^ 2)).intervalIntegrable 0 kc
    have hF0 : F 0 = |A| ^ 3 / 3 := by
      dsimp only [F]
      rw [zero_pow two_ne_zero, add_zero, ← sq_abs A, ← Real.rpow_natCast |A| 2,
        ← Real.rpow_mul (abs_nonneg A),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hF0]
    dsimp only [F]
    ring

/-- Explicit `k_c`-cutoff evaluation of `spcFourBosonMode` separating the `k_c`-dependent UV piece
from the `k_c`-independent finite mode energy (Section IV.C, eqs. `4Da`–`4Db`). -/
theorem spcFourBosonMode_eq_sub (n : ℤ) (m : ℝ) {β kc : ℝ} (hβ : 0 < β) (hkc : 0 ≤ kc) :
    let kc' : ℝ := kc * β / (2 * π)
    spcFourBosonMode n m β kc =
      (2 * π ^ 2 / (3 * β ^ 4)) *
        (((n : ℝ) ^ 2 + kc' ^ 2 + (m * β / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) -
          ((n : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)) := by
  intro kc'
  have hkc' : 0 ≤ kc' := by positivity
  let A : ℝ := √((n : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2)
  have hA_sq : A ^ 2 = (n : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2 := Real.sq_sqrt (by positivity)
  have hcongr :
      (∫ x in (0 : ℝ)..kc', x * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2)) =
        ∫ x in (0 : ℝ)..kc', x * √(A ^ 2 + x ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hA_sq]
    ring_nf
  have hA_cube : |A| ^ 3 = ((n : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (((n : ℝ) ^ 2 + (m * β / (2 * π)) ^ 2) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (3 : ℕ) = 3 / 2 by norm_num]
  rw [spcFourBosonMode_eq_radial n m hβ hkc]
  change (2 * π ^ 2 / β ^ 4) *
      (∫ x in (0 : ℝ)..kc', x * √((n : ℝ) ^ 2 + x ^ 2 + (m * β / (2 * π)) ^ 2)) = _
  rw [hcongr, spcFourModeIntegral_eq A hkc', hA_sq, hA_cube]
  ring

/-- `k_c`-renormalized `D = 4` bosonic Matsubara mode energy in terms of `r = m β`:
`-(2 π^2 / (3 β^4)) (n^2 + (r / (2 π))^2)^{3/2}` (Section IV.C, eqs. `4Da`–`4Db`). -/
noncomputable def spcFourBosonModeRenorm (n : ℤ) (r β : ℝ) : ℝ :=
  -(2 * π ^ 2 / (3 * β ^ 4)) * ((n : ℝ) ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ)

/-- Unapplied definitional equality for `spcFourBosonModeRenorm`. -/
theorem spcFourBosonModeRenorm_def :
    spcFourBosonModeRenorm = fun (n : ℤ) (r β : ℝ) ↦
      -(2 * π ^ 2 / (3 * β ^ 4)) * ((n : ℝ) ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
  ext n r β
  rw [spcFourBosonModeRenorm]

/-- Definitional expansion of `spcFourBosonModeRenorm`. -/
@[simp]
theorem spcFourBosonModeRenorm_apply (n : ℤ) (r β : ℝ) :
    spcFourBosonModeRenorm n r β =
      -(2 * π ^ 2 / (3 * β ^ 4)) * ((n : ℝ) ^ 2 + (r / (2 * π)) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [spcFourBosonModeRenorm]

/-- Exact `r`-derivative of a single renormalized `D = 4` bosonic mode for `r > 0`
(Section IV.C, eq. `4Db`):
`∂_r spcFourBosonModeRenorm n r β = -(r / (2 β^4)) √(n^2 + (r / (2 π))^2)`. -/
theorem spcFourBosonModeRenorm_hasDerivAt_r (n : ℤ) {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    HasDerivAt (fun t : ℝ ↦ spcFourBosonModeRenorm n t β)
      (-(r / (2 * β ^ 4)) * √((n : ℝ) ^ 2 + (r / (2 * π)) ^ 2)) r := by
  have hpos : 0 < (n : ℝ) ^ 2 + (r / (2 * π)) ^ 2 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ (n : ℝ) ^ 2 + (t / (2 * π)) ^ 2) (r / (2 * π ^ 2)) r := by
    have h1 := (((hasDerivAt_id' r).div_const (2 * π)).pow 2).const_add ((n : ℝ) ^ 2)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [Real.pi_ne_zero]
  have hrp := (hsq.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul
    (-(2 * π ^ 2 / (3 * β ^ 4)))
  refine hrp.congr_deriv ?_
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
  field_simp [Real.pi_ne_zero, hβ.ne']

/-- Exact `r = 0` (`m = 0`) value `-(4 π^2 / (3 β^4)) ζ(-3) = -π^2 / (90 β^4)` matching
`freeEnergyOfScaling 4 0 (fun _ ↦ 1) β` and `c_uv = 4 π^4 ζ(-3) / (3 ζ(4)) = 1`
(Section IV.C, eq. `4De`). -/
theorem spcFourBoson_zero_value (β : ℝ) :
    -(4 * π ^ 2 / (3 * β ^ 4)) * (riemannZeta (-3)).re = -(π ^ 2 / (90 * β ^ 4)) ∧
      -(π ^ 2 / (90 * β ^ 4)) = freeEnergyOfScaling 4 0 (fun _ ↦ 1) β ∧
      4 * π ^ 4 * (riemannZeta (-3)).re / (3 * (riemannZeta 4).re) = 1 := by
  have hz_neg3 : (riemannZeta (-3)).re = 1 / 120 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 3
    simp only [Nat.cast_ofNat] at h
    have hval : riemannZeta (-3) = (1 / 120 : ℂ) := by
      rw [h]
      norm_num [bernoulli]
    rw [hval]
    norm_num
  have hz4 : (riemannZeta 4).re = π ^ 4 / 90 := by
    norm_cast
    rw [riemannZeta_four]
    norm_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [hz_neg3]
    ring
  · rw [freeEnergyOfScaling_apply, show ((4 : ℕ) : ℝ) = 4 by norm_num, chiReal_four]
    ring
  · rw [hz_neg3, hz4]
    field_simp [Real.pi_ne_zero]
    norm_num

end Papers.arxiv_2404_02350
