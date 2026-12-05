module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_08343.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SPD Uniform Linear Array Channel Gain Analysis (arXiv:2404.08343v1, Section III.C)

Formalizes Section III.C of Ouyang et al. (arXiv:2404.08343v1), covering:
* Closed-form evaluation of the finite-aperture SPD uniform linear array (ULA) near-field
  channel gain with and without reactive terms (Corollary 1, eq. (23)).
* Asymptotic limits `G_{eva}^{ula}` and `G_{rad}^{ula}` as `M → ∞` (Corollary 1, eqs. (24)–(25)).
* Reactive near-field gain reduction `G_{eva}^{ula} < G_{rad}^{ula}`, wavelength distance
  evaluation `G_{eva}^{ula} / G_{rad}^{ula} ≈ 98.35%` at `r a_Φ = λ`, and large-distance
  asymptotic decay (Remark 6, line 398).

## Main declarations
* `Papers.arxiv_2404_08343.spdUlaIntegralGain`, `spdUlaRadiatingIntegralGain`: 1D integral
  channel gains for an SPD ULA along the `x`-axis.
* `Papers.arxiv_2404_08343.spdUlaRadiatingFiniteGain`: closed-form finite-aperture
  radiating-only SPD ULA channel gain.
* `Papers.arxiv_2404_08343.spdUlaIntegralGain_eq_spdUlaFiniteGain`: exact closed-form evaluation
  of the SPD ULA near-field channel gain (Corollary 1, eq. (23)).
* `Papers.arxiv_2404_08343.tendsto_spdUlaFiniteGain`, `tendsto_spdUlaRadiatingFiniteGain`:
  asymptotic SPD ULA channel gains as `M → ∞` (Corollary 1, eqs. (24)–(25)).
* `Papers.arxiv_2404_08343.spdUlaAsymGainEva_lt_spdUlaAsymGainRad`,
  `spdUlaReactiveRatio_at_wavelength_bounds`, `tendsto_spdUlaReactiveRatio_atTop`: reactive gain
  degradation and `≈ 98.35%` ratio at `r a_Φ = λ` (Remark 6).

## Source correspondence
* `Manuscript.tex`, Section III.C (lines 351–403), Corollary 1,
  equations (23)–(25), and Remarks 5–6.
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set Filter
open scoped Topology

/-! ### Integral and Finite-Aperture Closed-Form SPD ULA Gains (Section III.C, eq. (23)) -/

/-- 1D integral near-field channel gain of an SPD ULA along the `x`-axis (`M_z = 1`, `M_x = M`),
obtained by setting `m_z = 0` and passing to the continuous 1D integral (Section III.C). -/
noncomputable def spdUlaIntegralGain (η Rrad A d r k₀ φ θ : ℝ) (M : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  let ε := d / r
  (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d * r)) *
    ∫ x in (-(M : ℝ) * ε / 2)..((M : ℝ) * ε / 2),
      (kernelFn Φ Ψ Θ 3 x 0 -
        (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 x 0 +
        (1 / (k₀ ^ 4 * r ^ 4)) * kernelFn Φ Ψ Θ 7 x 0)

theorem spdUlaIntegralGain_def (η Rrad A d r k₀ φ θ : ℝ) (M : ℕ) :
    spdUlaIntegralGain η Rrad A d r k₀ φ θ M =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d * r)) *
        ∫ x in (-(M : ℝ) * (d / r) / 2)..((M : ℝ) * (d / r) / 2),
          (kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 x 0 -
            (1 / (k₀ ^ 2 * r ^ 2)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 x 0 +
            (1 / (k₀ ^ 4 * r ^ 4)) *
              kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 x 0) := by
  unfold spdUlaIntegralGain; rfl

/-- Radiating-only 1D integral near-field channel gain of an SPD ULA (Section III.C). -/
noncomputable def spdUlaRadiatingIntegralGain (η Rrad A d r φ θ : ℝ) (M : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  let ε := d / r
  (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d * r)) *
    ∫ x in (-(M : ℝ) * ε / 2)..((M : ℝ) * ε / 2), kernelFn Φ Ψ Θ 3 x 0

theorem spdUlaRadiatingIntegralGain_def (η Rrad A d r φ θ : ℝ) (M : ℕ) :
    spdUlaRadiatingIntegralGain η Rrad A d r φ θ M =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d * r)) *
        ∫ x in (-(M : ℝ) * (d / r) / 2)..((M : ℝ) * (d / r) / 2),
          kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 x 0 := by
  unfold spdUlaRadiatingIntegralGain; rfl

/-- Closed-form finite-aperture radiating-only SPD ULA channel gain (Section III.C). -/
noncomputable def spdUlaRadiatingFiniteGain (η Rrad A d r φ θ : ℝ) (M : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let aSq := ulaTransverseSq φ θ
  let ε := d / r
  let xPlus := (M : ℝ) * ε / 2 + Φ
  let xMinus := (M : ℝ) * ε / 2 - Φ
  let term (x : ℝ) : ℝ := x / (aSq * Real.sqrt (x ^ 2 + aSq))
  (η / (32 * Real.pi * Rrad)) * (A * Ψ / (d * r)) * (term xPlus + term xMinus)

theorem spdUlaRadiatingFiniteGain_def (η Rrad A d r φ θ : ℝ) (M : ℕ) :
    spdUlaRadiatingFiniteGain η Rrad A d r φ θ M =
      let Φ := dirCosX φ θ
      let Ψ := dirCosY φ θ
      let aSq := ulaTransverseSq φ θ
      let ε := d / r
      let xPlus := (M : ℝ) * ε / 2 + Φ
      let xMinus := (M : ℝ) * ε / 2 - Φ
      let term (x : ℝ) : ℝ := x / (aSq * Real.sqrt (x ^ 2 + aSq))
      (η / (32 * Real.pi * Rrad)) * (A * Ψ / (d * r)) * (term xPlus + term xMinus) := by
  unfold spdUlaRadiatingFiniteGain; rfl

private lemma rpow_three_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
  have hexp : ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_add_of_nonneg hy zero_le_one (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma rpow_five_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((5 : ℝ) / 2) = y ^ 2 * Real.sqrt y := by
  have hexp : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
  rw [hexp, Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num), Real.rpow_two,
    Real.sqrt_eq_rpow]

private lemma hasDerivAt_ulaAntideriv3 {aSq : ℝ} (haSq : 0 < aSq) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t / aSq) * (aSq + t ^ 2) ^ (-(1 : ℝ) / 2))
      ((aSq + u ^ 2) ^ (-(3 : ℝ) / 2)) u := by
  have hbase : aSq + u ^ 2 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ t / aSq) (1 / aSq) u :=
    (hasDerivAt_id u).div_const aSq
  have hquad : HasDerivAt (fun t : ℝ ↦ aSq + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add aSq
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (aSq + t ^ 2) ^ (-(1 : ℝ) / 2))
        ((2 * u) * (-(1 : ℝ) / 2) * (aSq + u ^ 2) ^ (-(1 : ℝ) / 2 - 1)) u :=
    HasDerivAt.rpow_const (p := -(1 : ℝ) / 2) hquad (Or.inl hbase)
  convert hlin.mul hrpow using 1
  have hexp : -(1 : ℝ) / 2 = 1 + (-(3 : ℝ) / 2) := by norm_num
  have hexp' : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
  rw [hexp', hexp, Real.rpow_add (by positivity), Real.rpow_one]
  field_simp [haSq.ne']
  ring

private lemma hasDerivAt_ulaAntideriv5 {aSq : ℝ} (haSq : 0 < aSq) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ((t * (3 * aSq + 2 * t ^ 2)) / (3 * aSq ^ 2)) *
        (aSq + t ^ 2) ^ (-(3 : ℝ) / 2))
      ((aSq + u ^ 2) ^ (-(5 : ℝ) / 2)) u := by
  have hbase : aSq + u ^ 2 ≠ 0 := by positivity
  have hpoly :
      HasDerivAt (fun t : ℝ ↦ (t * (3 * aSq + 2 * t ^ 2)) / (3 * aSq ^ 2))
        ((1 * (3 * aSq + 2 * u ^ 2) + u * (0 + 2 * (2 * u ^ (2 - 1)))) / (3 * aSq ^ 2)) u :=
    (((hasDerivAt_id u).mul
      ((hasDerivAt_const u (3 * aSq)).add ((hasDerivAt_pow 2 u).const_mul 2)))).div_const _
  have hquad : HasDerivAt (fun t : ℝ ↦ aSq + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add aSq
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (aSq + t ^ 2) ^ (-(3 : ℝ) / 2))
        ((2 * u) * (-(3 : ℝ) / 2) * (aSq + u ^ 2) ^ (-(3 : ℝ) / 2 - 1)) u :=
    HasDerivAt.rpow_const (p := -(3 : ℝ) / 2) hquad (Or.inl hbase)
  convert hpoly.mul hrpow using 1
  have hexp : -(3 : ℝ) / 2 = 1 + (-(5 : ℝ) / 2) := by norm_num
  have hexp' : -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 := by norm_num
  rw [hexp', hexp, Real.rpow_add (by positivity), Real.rpow_one]
  simp only [Nat.reduceSubDiff, pow_one]
  field_simp [haSq.ne']
  ring

private lemma hasDerivAt_ulaAntideriv7 {aSq : ℝ} (haSq : 0 < aSq) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        ((t * (15 * aSq ^ 2 + 20 * aSq * t ^ 2 + 8 * t ^ 4)) / (15 * aSq ^ 3)) *
          (aSq + t ^ 2) ^ (-(5 : ℝ) / 2))
      ((aSq + u ^ 2) ^ (-(7 : ℝ) / 2)) u := by
  have hbase : aSq + u ^ 2 ≠ 0 := by positivity
  have hinner :
      HasDerivAt (fun t : ℝ ↦ 15 * aSq ^ 2 + 20 * aSq * t ^ 2 + 8 * t ^ 4)
        ((0 + (20 * aSq) * (2 * u ^ (2 - 1))) + 8 * (4 * u ^ (4 - 1))) u :=
    (((hasDerivAt_const u (15 * aSq ^ 2)).add
      ((hasDerivAt_pow 2 u).const_mul (20 * aSq))).add
      ((hasDerivAt_pow 4 u).const_mul 8))
  have hpoly :
      HasDerivAt
        (fun t : ℝ ↦ (t * (15 * aSq ^ 2 + 20 * aSq * t ^ 2 + 8 * t ^ 4)) / (15 * aSq ^ 3))
        ((1 * (15 * aSq ^ 2 + 20 * aSq * u ^ 2 + 8 * u ^ 4) +
          u * ((0 + (20 * aSq) * (2 * u ^ (2 - 1))) + 8 * (4 * u ^ (4 - 1)))) /
          (15 * aSq ^ 3)) u :=
    ((hasDerivAt_id u).mul hinner).div_const _
  have hquad : HasDerivAt (fun t : ℝ ↦ aSq + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add aSq
  have hrpow :
      HasDerivAt (fun t : ℝ ↦ (aSq + t ^ 2) ^ (-(5 : ℝ) / 2))
        ((2 * u) * (-(5 : ℝ) / 2) * (aSq + u ^ 2) ^ (-(5 : ℝ) / 2 - 1)) u :=
    HasDerivAt.rpow_const (p := -(5 : ℝ) / 2) hquad (Or.inl hbase)
  convert hpoly.mul hrpow using 1
  have hexp : -(5 : ℝ) / 2 = 1 + (-(7 : ℝ) / 2) := by norm_num
  have hexp' : -(5 : ℝ) / 2 - 1 = -(7 : ℝ) / 2 := by norm_num
  rw [hexp', hexp, Real.rpow_add (by positivity), Real.rpow_one]
  simp only [Nat.reduceSubDiff, pow_one]
  field_simp [haSq.ne']
  ring

private lemma kernelFn_zero_eq_rpow (φ θ : ℝ) (n : ℕ) (x : ℝ) :
    kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n x 0 =
      (ulaTransverseSq φ θ + (x - dirCosX φ θ) ^ 2) ^ (-(n : ℝ) / 2) := by
  rw [kernelFn_def, ulaTransverseSq_eq_dirCosY_sq_add_dirCosZ_sq]
  congr 1
  ring

private lemma intervalIntegral_kernelFn_three {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ)
    (L : ℝ) :
    ∫ x in (-L)..L, kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 x 0 =
      (L + dirCosX φ θ) /
          (ulaTransverseSq φ θ * Real.sqrt ((L + dirCosX φ θ) ^ 2 + ulaTransverseSq φ θ)) +
        (L - dirCosX φ θ) /
          (ulaTransverseSq φ θ * Real.sqrt ((L - dirCosX φ θ) ^ 2 + ulaTransverseSq φ θ)) := by
  simp_rw [kernelFn_zero_eq_rpow φ θ 3, Nat.cast_ofNat]
  set Φ := dirCosX φ θ
  set aSq := ulaTransverseSq φ θ
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(3 : ℝ) / 2)) Φ]
  have hcont : Continuous (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(3 : ℝ) / 2)) :=
    Continuous.rpow (by fun_prop) continuous_const fun u ↦ Or.inl (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_ulaAntideriv3 haSq u) (hcont.intervalIntegrable _ _)]
  have heval (u : ℝ) :
      (u / aSq) * (aSq + u ^ 2) ^ (-(1 : ℝ) / 2) =
        u / (aSq * Real.sqrt (u ^ 2 + aSq)) := by
    have hexp : -(1 : ℝ) / 2 = -((1 : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, add_comm aSq (u ^ 2)]
    ring
  have hneg : -L - Φ = -(L + Φ) := by ring
  rw [heval (L - Φ), heval (-L - Φ), hneg, neg_sq, neg_div, sub_neg_eq_add, add_comm]

private lemma intervalIntegral_kernelFn_five {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ)
    (L : ℝ) :
    ∫ x in (-L)..L, kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 x 0 =
      ((L + dirCosX φ θ) * (3 * ulaTransverseSq φ θ + 2 * (L + dirCosX φ θ) ^ 2)) /
          (3 * ulaTransverseSq φ θ ^ 2 *
            (ulaTransverseSq φ θ + (L + dirCosX φ θ) ^ 2) ^ ((3 : ℝ) / 2)) +
        ((L - dirCosX φ θ) * (3 * ulaTransverseSq φ θ + 2 * (L - dirCosX φ θ) ^ 2)) /
          (3 * ulaTransverseSq φ θ ^ 2 *
            (ulaTransverseSq φ θ + (L - dirCosX φ θ) ^ 2) ^ ((3 : ℝ) / 2)) := by
  simp_rw [kernelFn_zero_eq_rpow φ θ 5, Nat.cast_ofNat]
  set Φ := dirCosX φ θ
  set aSq := ulaTransverseSq φ θ
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(5 : ℝ) / 2)) Φ]
  have hcont : Continuous (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(5 : ℝ) / 2)) :=
    Continuous.rpow (by fun_prop) continuous_const fun u ↦ Or.inl (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_ulaAntideriv5 haSq u) (hcont.intervalIntegrable _ _)]
  have heval (u : ℝ) :
      ((u * (3 * aSq + 2 * u ^ 2)) / (3 * aSq ^ 2)) * (aSq + u ^ 2) ^ (-(3 : ℝ) / 2) =
        (u * (3 * aSq + 2 * u ^ 2)) / (3 * aSq ^ 2 * (aSq + u ^ 2) ^ ((3 : ℝ) / 2)) := by
    have hexp : -(3 : ℝ) / 2 = -((3 : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_neg (by positivity)]
    ring
  have hneg : -L - Φ = -(L + Φ) := by ring
  rw [heval (L - Φ), heval (-L - Φ), hneg, neg_sq, neg_mul, neg_div, sub_neg_eq_add, add_comm]

private lemma intervalIntegral_kernelFn_seven {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ)
    (L : ℝ) :
    ∫ x in (-L)..L, kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 x 0 =
      ((L + dirCosX φ θ) *
          (15 * ulaTransverseSq φ θ ^ 2 + 20 * ulaTransverseSq φ θ * (L + dirCosX φ θ) ^ 2 +
            8 * (L + dirCosX φ θ) ^ 4)) /
          (15 * ulaTransverseSq φ θ ^ 3 *
            (ulaTransverseSq φ θ + (L + dirCosX φ θ) ^ 2) ^ ((5 : ℝ) / 2)) +
        ((L - dirCosX φ θ) *
          (15 * ulaTransverseSq φ θ ^ 2 + 20 * ulaTransverseSq φ θ * (L - dirCosX φ θ) ^ 2 +
            8 * (L - dirCosX φ θ) ^ 4)) /
          (15 * ulaTransverseSq φ θ ^ 3 *
            (ulaTransverseSq φ θ + (L - dirCosX φ θ) ^ 2) ^ ((5 : ℝ) / 2)) := by
  simp_rw [kernelFn_zero_eq_rpow φ θ 7, Nat.cast_ofNat]
  set Φ := dirCosX φ θ
  set aSq := ulaTransverseSq φ θ
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(7 : ℝ) / 2)) Φ]
  have hcont : Continuous (fun u : ℝ ↦ (aSq + u ^ 2) ^ (-(7 : ℝ) / 2)) :=
    Continuous.rpow (by fun_prop) continuous_const fun u ↦ Or.inl (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_ulaAntideriv7 haSq u) (hcont.intervalIntegrable _ _)]
  have heval (u : ℝ) :
      ((u * (15 * aSq ^ 2 + 20 * aSq * u ^ 2 + 8 * u ^ 4)) / (15 * aSq ^ 3)) *
          (aSq + u ^ 2) ^ (-(5 : ℝ) / 2) =
        (u * (15 * aSq ^ 2 + 20 * aSq * u ^ 2 + 8 * u ^ 4)) /
          (15 * aSq ^ 3 * (aSq + u ^ 2) ^ ((5 : ℝ) / 2)) := by
    have hexp : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_neg (by positivity)]
    ring
  have hneg : -L - Φ = -(L + Φ) := by ring
  have hpow4 : (-(L + Φ)) ^ 4 = (L + Φ) ^ 4 := by ring
  rw [heval (L - Φ), heval (-L - Φ), hneg, neg_sq, hpow4, neg_mul, neg_div, sub_neg_eq_add,
    add_comm]

/-- Closed-form evaluation of the radiating-only SPD ULA channel gain (Section III.C). -/
theorem spdUlaRadiatingIntegralGain_eq_spdUlaRadiatingFiniteGain
    {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ) (η Rrad A d r : ℝ) (M : ℕ) :
    spdUlaRadiatingIntegralGain η Rrad A d r φ θ M =
      spdUlaRadiatingFiniteGain η Rrad A d r φ θ M := by
  rw [spdUlaRadiatingIntegralGain_def, spdUlaRadiatingFiniteGain_def]
  have hlim : -(M : ℝ) * (d / r) / 2 = -((M : ℝ) * (d / r) / 2) := by ring
  rw [hlim, intervalIntegral_kernelFn_three haSq]
  ring

/-- Closed-form finite-aperture SPD ULA near-field channel gain (Section III.C, Corollary 1,
eq. (23), `SPD_Power_Gain_ULA_Calculation`). -/
theorem spdUlaIntegralGain_eq_spdUlaFiniteGain
    {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ) (η Rrad A d r k₀ : ℝ) (M : ℕ) :
    spdUlaIntegralGain η Rrad A d r k₀ φ θ M =
      spdUlaFiniteGain η Rrad A d r k₀ φ θ M := by
  rw [spdUlaIntegralGain_def, spdUlaFiniteGain_def]
  set L := (M : ℝ) * (d / r) / 2
  have hlim : -(M : ℝ) * (d / r) / 2 = -L := by simp only [L]; ring
  have hΨ_ne : dirCosY φ θ ≠ 0 ∨ dirCosZ θ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ulaTransverseSq φ θ = 0 := by
      rw [ulaTransverseSq_eq_dirCosY_sq_add_dirCosZ_sq, h.1, h.2]
      ring
    linarith
  have hint_cont (n : ℕ) :
      IntervalIntegrable (fun x : ℝ ↦ kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n x 0)
        volume (-L) L := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp_rw [kernelFn_def]
    refine Continuous.rpow (by fun_prop) continuous_const fun x ↦ Or.inl ?_
    rcases hΨ_ne with hΨ | hΘ
    · positivity
    · positivity
  rw [hlim, intervalIntegral.integral_add
    ((hint_cont 3).sub ((hint_cont 5).const_mul _)) ((hint_cont 7).const_mul _),
    intervalIntegral.integral_sub (hint_cont 3) ((hint_cont 5).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_kernelFn_three haSq L, intervalIntegral_kernelFn_five haSq L,
    intervalIntegral_kernelFn_seven haSq L]
  ring

/-! ### Asymptotic SPD ULA Channel Gains and Reactive Region Analysis (Section III.C) -/

private lemma tendsto_div_sq_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / x ^ 2) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

private lemma tendsto_div_pow_four_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ c / x ^ 4) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))

private lemma tendsto_ulaTerm3_atTop {aSq : ℝ} (haSq : 0 < aSq) :
    Tendsto (fun x : ℝ ↦ x / (aSq * Real.sqrt (x ^ 2 + aSq))) atTop (nhds (1 / aSq)) := by
  have hlim :
      Tendsto (fun x : ℝ ↦ 1 / (aSq * Real.sqrt (1 + aSq / x ^ 2))) atTop
        (nhds (1 / (aSq * Real.sqrt (1 + 0)))) := by
    refine tendsto_const_nhds.div ?_ (by positivity)
    exact tendsto_const_nhds.mul
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_div_sq_atTop aSq)))
  rw [add_zero, Real.sqrt_one, mul_one] at hlim
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  dsimp only
  have hfactor : x ^ 2 + aSq = x ^ 2 * (1 + aSq / x ^ 2) := by
    field_simp [hx.ne']
  rw [hfactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  field_simp [hx.ne', haSq.ne']

private lemma tendsto_ulaTerm5_atTop {k₀ r : ℝ} (hk₀ : k₀ ≠ 0) (hr : r ≠ 0)
    {aSq : ℝ} (haSq : 0 < aSq) :
    Tendsto
      (fun x : ℝ ↦
        ((1 / (k₀ ^ 2 * r ^ 2)) * x * (3 * aSq + 2 * x ^ 2)) /
          (3 * aSq ^ 2 * (aSq + x ^ 2) ^ ((3 : ℝ) / 2)))
      atTop (nhds ((2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq ^ 2))) := by
  have hnum :
      Tendsto (fun x : ℝ ↦ (1 / (k₀ ^ 2 * r ^ 2)) * (3 * aSq / x ^ 2 + 2)) atTop
        (nhds ((1 / (k₀ ^ 2 * r ^ 2)) * (0 + 2))) :=
    tendsto_const_nhds.mul ((tendsto_div_sq_atTop (3 * aSq)).add tendsto_const_nhds)
  have hden :
      Tendsto
        (fun x : ℝ ↦ 3 * aSq ^ 2 * (aSq / x ^ 2 + 1) * Real.sqrt (aSq / x ^ 2 + 1))
        atTop (nhds (3 * aSq ^ 2 * (0 + 1) * Real.sqrt (0 + 1))) := by
    refine ((tendsto_const_nhds.mul ((tendsto_div_sq_atTop aSq).add tendsto_const_nhds)).mul ?_)
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_div_sq_atTop aSq).add tendsto_const_nhds)
  have hden_ne : 3 * aSq ^ 2 * (0 + 1) * Real.sqrt (0 + 1) ≠ 0 := by
    rw [zero_add, Real.sqrt_one]
    positivity
  have hdiv := hnum.div hden hden_ne
  have hlim_eq :
      ((1 / (k₀ ^ 2 * r ^ 2)) * (0 + 2)) / (3 * aSq ^ 2 * (0 + 1) * Real.sqrt (0 + 1)) =
        (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq ^ 2) := by
    rw [zero_add, zero_add, Real.sqrt_one]
    field_simp [hk₀, hr, haSq.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  simp only [Pi.div_apply]
  rw [rpow_three_halves_eq (add_nonneg haSq.le (sq_nonneg x))]
  have hfactor : aSq + x ^ 2 = x ^ 2 * (aSq / x ^ 2 + 1) := by
    field_simp [hx.ne']
  rw [hfactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hnum_eq :
      (1 / (k₀ ^ 2 * r ^ 2)) * x * (3 * aSq + 2 * x ^ 2) =
        x ^ 3 * ((1 / (k₀ ^ 2 * r ^ 2)) * (3 * aSq / x ^ 2 + 2)) := by
    field_simp [hx.ne']
  rw [hnum_eq]
  field_simp [hx.ne', haSq.ne', hk₀, hr]

private lemma tendsto_ulaTerm7_atTop {k₀ r : ℝ} (hk₀ : k₀ ≠ 0) (hr : r ≠ 0)
    {aSq : ℝ} (haSq : 0 < aSq) :
    Tendsto
      (fun x : ℝ ↦
        (x * (15 * aSq ^ 2 + 20 * aSq * x ^ 2 + 8 * x ^ 4)) /
          (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (aSq + x ^ 2) ^ ((5 : ℝ) / 2)))
      atTop (nhds ((8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 3))) := by
  have hnum :
      Tendsto (fun x : ℝ ↦ 15 * aSq ^ 2 / x ^ 4 + 20 * aSq / x ^ 2 + 8) atTop
        (nhds (0 + 0 + 8)) :=
    ((tendsto_div_pow_four_atTop (15 * aSq ^ 2)).add (tendsto_div_sq_atTop (20 * aSq))).add
      tendsto_const_nhds
  have hden :
      Tendsto
        (fun x : ℝ ↦
          15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (aSq / x ^ 2 + 1) ^ 2 * Real.sqrt (aSq / x ^ 2 + 1))
        atTop (nhds (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (0 + 1) ^ 2 * Real.sqrt (0 + 1))) := by
    refine (tendsto_const_nhds.mul (((tendsto_div_sq_atTop aSq).add tendsto_const_nhds).pow 2)).mul
      ?_
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_div_sq_atTop aSq).add tendsto_const_nhds)
  have hden_ne : 15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (0 + 1) ^ 2 * Real.sqrt (0 + 1) ≠ 0 := by
    rw [zero_add, Real.sqrt_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero 4 hk₀)) (pow_ne_zero 4 hr)) (pow_ne_zero 3 haSq.ne'))
      (pow_ne_zero 2 one_ne_zero)) one_ne_zero
  have hdiv := hnum.div hden hden_ne
  have hlim_eq :
      (0 + 0 + 8) / (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (0 + 1) ^ 2 * Real.sqrt (0 + 1)) =
        (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 3) := by
    rw [zero_add, zero_add, zero_add, Real.sqrt_one]
    field_simp [hk₀, hr, haSq.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  simp only [Pi.div_apply]
  rw [rpow_five_halves_eq (add_nonneg haSq.le (sq_nonneg x))]
  have hfactor : aSq + x ^ 2 = x ^ 2 * (aSq / x ^ 2 + 1) := by
    field_simp [hx.ne']
  rw [hfactor, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hnum_eq :
      x * (15 * aSq ^ 2 + 20 * aSq * x ^ 2 + 8 * x ^ 4) =
        x ^ 5 * (15 * aSq ^ 2 / x ^ 4 + 20 * aSq / x ^ 2 + 8) := by
    field_simp [hx.ne']
  rw [hnum_eq]
  field_simp [hx.ne', haSq.ne', hk₀, hr]

private lemma tendsto_ulaEndpoint_atTop {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (c : ℝ) :
    Tendsto (fun M : ℕ ↦ (M : ℝ) * (d / r) / 2 + c) atTop atTop := by
  have hhalf : 0 < (d / r) / 2 := half_pos (div_pos hd hr)
  have hmul : Tendsto (fun M : ℕ ↦ (M : ℝ) * ((d / r) / 2)) atTop atTop :=
    Tendsto.atTop_mul_const hhalf tendsto_natCast_atTop_atTop
  refine (tendsto_atTop_add_const_right atTop c hmul).congr fun M ↦ ?_
  ring

/-- Asymptotic SPD ULA near-field channel gain `G_{eva}^{ula}` as `M → ∞`
(Section III.C, Corollary 1, eq. (24), `SPD_Power_Gain_ULA_Asym_Calculation`). -/
theorem tendsto_spdUlaFiniteGain
    {d r k₀ : ℝ} (hd : 0 < d) (hr : 0 < r) (hk₀ : k₀ ≠ 0)
    {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ) (η Rrad A : ℝ) :
    Tendsto (spdUlaFiniteGain η Rrad A d r k₀ φ θ) atTop
      (nhds (spdUlaAsymGainEva η Rrad A d r k₀ φ θ)) := by
  set aSq := ulaTransverseSq φ θ
  have hterm :
      Tendsto
        (fun x : ℝ ↦
          x / (aSq * Real.sqrt (x ^ 2 + aSq)) -
            ((1 / (k₀ ^ 2 * r ^ 2)) * x * (3 * aSq + 2 * x ^ 2)) /
              (3 * aSq ^ 2 * (aSq + x ^ 2) ^ ((3 : ℝ) / 2)) +
            (x * (15 * aSq ^ 2 + 20 * aSq * x ^ 2 + 8 * x ^ 4)) /
              (15 * k₀ ^ 4 * r ^ 4 * aSq ^ 3 * (aSq + x ^ 2) ^ ((5 : ℝ) / 2)))
        atTop
        (nhds
          (1 / aSq - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq ^ 2) +
            (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 3))) :=
    ((tendsto_ulaTerm3_atTop haSq).sub (tendsto_ulaTerm5_atTop hk₀ hr.ne' haSq)).add
      (tendsto_ulaTerm7_atTop hk₀ hr.ne' haSq)
  have hplus := hterm.comp (tendsto_ulaEndpoint_atTop hd hr (dirCosX φ θ))
  have hminus := hterm.comp (tendsto_ulaEndpoint_atTop hd hr (-dirCosX φ θ))
  have hsum :=
    (hplus.add hminus).const_mul ((η / (32 * Real.pi * Rrad)) * (A * dirCosY φ θ / (d * r)))
  convert hsum using 2 with M
  · rw [spdUlaFiniteGain_def]
    dsimp only [Function.comp_apply, aSq]
    have hsub : (M : ℝ) * (d / r) / 2 + -dirCosX φ θ = (M : ℝ) * (d / r) / 2 - dirCosX φ θ := by
      ring
    rw [hsub]
  · rw [spdUlaAsymGainEva_def]
    change (η * A * dirCosY φ θ *
        (1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
          (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))) /
      (16 * Real.pi * Rrad * d * r * aSq) = _
    field_simp [haSq.ne']
    ring

/-- Asymptotic convergence of the 1D integral SPD ULA channel gain as `M → ∞`. -/
theorem tendsto_spdUlaIntegralGain
    {d r k₀ : ℝ} (hd : 0 < d) (hr : 0 < r) (hk₀ : k₀ ≠ 0)
    {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ) (η Rrad A : ℝ) :
    Tendsto (spdUlaIntegralGain η Rrad A d r k₀ φ θ) atTop
      (nhds (spdUlaAsymGainEva η Rrad A d r k₀ φ θ)) :=
  (tendsto_spdUlaFiniteGain hd hr hk₀ haSq η Rrad A).congr fun M ↦
    (spdUlaIntegralGain_eq_spdUlaFiniteGain haSq η Rrad A d r k₀ M).symm

/-- Asymptotic SPD ULA radiating-only channel gain `G_{rad}^{ula}` as `M → ∞`
(Section III.C, eq. (25), `SPD_Radiating_Power_Gain_ULA_Asym_Calculation`). -/
theorem tendsto_spdUlaRadiatingFiniteGain
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ)
    (η Rrad A : ℝ) :
    Tendsto (spdUlaRadiatingFiniteGain η Rrad A d r φ θ) atTop
      (nhds (spdUlaAsymGainRad η Rrad A d r φ θ)) := by
  set aSq := ulaTransverseSq φ θ
  have hterm := tendsto_ulaTerm3_atTop haSq
  have hplus := hterm.comp (tendsto_ulaEndpoint_atTop hd hr (dirCosX φ θ))
  have hminus := hterm.comp (tendsto_ulaEndpoint_atTop hd hr (-dirCosX φ θ))
  have hsum :=
    (hplus.add hminus).const_mul ((η / (32 * Real.pi * Rrad)) * (A * dirCosY φ θ / (d * r)))
  convert hsum using 2 with M
  · rw [spdUlaRadiatingFiniteGain_def]
    dsimp only [Function.comp_apply, aSq]
    have hsub : (M : ℝ) * (d / r) / 2 + -dirCosX φ θ = (M : ℝ) * (d / r) / 2 - dirCosX φ θ := by
      ring
    rw [hsub]
  · rw [spdUlaAsymGainRad_def]
    change (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq) = _
    field_simp [haSq.ne']
    ring

/-- Asymptotic convergence of the radiating-only 1D integral SPD ULA channel gain as `M → ∞`. -/
theorem tendsto_spdUlaRadiatingIntegralGain
    {d r : ℝ} (hd : 0 < d) (hr : 0 < r) {φ θ : ℝ} (haSq : 0 < ulaTransverseSq φ θ)
    (η Rrad A : ℝ) :
    Tendsto (spdUlaRadiatingIntegralGain η Rrad A d r φ θ) atTop
      (nhds (spdUlaAsymGainRad η Rrad A d r φ θ)) :=
  (tendsto_spdUlaRadiatingFiniteGain hd hr haSq η Rrad A).congr fun M ↦
    (spdUlaRadiatingIntegralGain_eq_spdUlaRadiatingFiniteGain haSq η Rrad A d r M).symm

/-- Reactive near-field terms strictly reduce the asymptotic SPD ULA channel gain
(`G_{eva}^{ula} < G_{rad}^{ula}`) whenever `k₀ r a_Φ > √(4 / 5)` (Section III.C, Remark 6). -/
theorem spdUlaAsymGainEva_lt_spdUlaAsymGainRad
    {η Rrad A d r k₀ φ θ : ℝ} (hη : 0 < η) (hRrad : 0 < Rrad) (hA : 0 < A)
    (hd : 0 < d) (hr : 0 < r) (hk₀ : 0 < k₀) (hΨ : 0 < dirCosY φ θ)
    (haSq : 0 < ulaTransverseSq φ θ)
    (hdist : Real.sqrt (4 / 5) < k₀ * r * Real.sqrt (ulaTransverseSq φ θ)) :
    spdUlaAsymGainEva η Rrad A d r k₀ φ θ < spdUlaAsymGainRad η Rrad A d r φ θ := by
  set aSq := ulaTransverseSq φ θ
  have hsq : (4 / 5 : ℝ) < k₀ ^ 2 * r ^ 2 * aSq := by
    have h1 : Real.sqrt (4 / 5) ^ 2 < (k₀ * r * Real.sqrt aSq) ^ 2 :=
      pow_lt_pow_left₀ hdist (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by norm_num), mul_pow, mul_pow, Real.sq_sqrt haSq.le] at h1
    exact h1
  set u := k₀ ^ 2 * r ^ 2 * aSq
  have hu : 0 < u := by positivity
  have hfactor_lt : 1 - (2 / 3 : ℝ) / u + (8 / 15 : ℝ) / u ^ 2 < 1 := by
    have hdiff :
        1 - (1 - (2 / 3 : ℝ) / u + (8 / 15 : ℝ) / u ^ 2) =
          (2 * (5 * u - 4)) / (15 * u ^ 2) := by
      field_simp [hu.ne']
      ring
    have hpos : 0 < (2 * (5 * u - 4)) / (15 * u ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  rw [spdUlaAsymGainEva_def, spdUlaAsymGainRad_def]
  dsimp only
  have hu2 : k₀ ^ 4 * r ^ 4 * aSq ^ 2 = u ^ 2 := by
    simp only [u]
    ring
  rw [show k₀ ^ 2 * r ^ 2 * ulaTransverseSq φ θ = u from rfl,
    show k₀ ^ 4 * r ^ 4 * ulaTransverseSq φ θ ^ 2 = u ^ 2 from hu2]
  have hpre : 0 < (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq) := by
    positivity
  calc
    (η * A * dirCosY φ θ * (1 - (2 / 3 : ℝ) / u + (8 / 15 : ℝ) / u ^ 2)) /
        (16 * Real.pi * Rrad * d * r * aSq)
        = ((η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq)) *
            (1 - (2 / 3 : ℝ) / u + (8 / 15 : ℝ) / u ^ 2) := by ring
    _ < ((η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq)) * 1 :=
          mul_lt_mul_of_pos_left hfactor_lt hpre
    _ = (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq) := mul_one _

/-- At distance `r a_Φ = λ` (`k₀ = 2π / λ`), the SPD ULA reactive-to-radiating gain ratio
`G_{eva}^{ula} / G_{rad}^{ula} = 1 - 1/(6π²) + 1/(30π⁴) ≈ 98.35%` lies in `(0.9834, 0.9836)`
(Section III.C, Remark 6, line 398). -/
theorem spdUlaReactiveRatio_at_wavelength_bounds
    {η Rrad A d r k₀ lam φ θ : ℝ} (hη : η ≠ 0) (hRrad : Rrad ≠ 0) (hA : A ≠ 0)
    (hd : d ≠ 0) (hr : r ≠ 0) (hΨ : dirCosY φ θ ≠ 0) (hlam : 0 < lam)
    (haSq : 0 < ulaTransverseSq φ θ)
    (hdist : r * Real.sqrt (ulaTransverseSq φ θ) = lam)
    (hk₀ : k₀ = 2 * Real.pi / lam) :
    0.9834 < spdUlaAsymGainEva η Rrad A d r k₀ φ θ / spdUlaAsymGainRad η Rrad A d r φ θ ∧
      spdUlaAsymGainEva η Rrad A d r k₀ φ θ / spdUlaAsymGainRad η Rrad A d r φ θ < 0.9836 := by
  set aSq := ulaTransverseSq φ θ
  have hu : k₀ ^ 2 * r ^ 2 * aSq = 4 * Real.pi ^ 2 := by
    have h1 : k₀ * r * Real.sqrt aSq = 2 * Real.pi := by
      rw [mul_assoc, hdist, hk₀]
      field_simp [hlam.ne']
    have h2 : (k₀ * r * Real.sqrt aSq) ^ 2 = (2 * Real.pi) ^ 2 := by rw [h1]
    rw [mul_pow, mul_pow, Real.sq_sqrt haSq.le] at h2
    linarith [show (2 * Real.pi) ^ 2 = 4 * Real.pi ^ 2 by ring]
  have hratio :
      spdUlaAsymGainEva η Rrad A d r k₀ φ θ / spdUlaAsymGainRad η Rrad A d r φ θ =
        1 - 1 / (6 * Real.pi ^ 2) + 1 / (30 * Real.pi ^ 4) := by
    rw [spdUlaAsymGainEva_def, spdUlaAsymGainRad_def]
    dsimp only [aSq]
    have hpre_ne : (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero hη hA) hΨ) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) Real.pi_ne_zero) hRrad) hd) hr) haSq.ne'
    have hsimp :
        (η * A * dirCosY φ θ *
            (1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
              (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))) /
          (16 * Real.pi * Rrad * d * r * aSq) /
          ((η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq)) =
          1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
            (8 / 15 : ℝ) / ((k₀ ^ 2 * r ^ 2 * aSq) ^ 2) := by
      have hpow : k₀ ^ 4 * r ^ 4 * aSq ^ 2 = (k₀ ^ 2 * r ^ 2 * aSq) ^ 2 := by ring
      rw [hpow]
      field_simp [hpre_ne]
    rw [hsimp, hu]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hratio]
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.87 : ℝ) := by nlinarith
  have hpi4_lo : (97.39 : ℝ) < Real.pi ^ 4 := by
    have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  have hpi4_hi : Real.pi ^ 4 < (97.42 : ℝ) := by
    have : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
    nlinarith
  have hterm2_lo : 1 / (6 * (9.87 : ℝ)) < 1 / (6 * Real.pi ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hterm2_hi : 1 / (6 * Real.pi ^ 2) < 1 / (6 * (9.869 : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hterm4_lo : 1 / (30 * (97.42 : ℝ)) < 1 / (30 * Real.pi ^ 4) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hterm4_hi : 1 / (30 * Real.pi ^ 4) < 1 / (30 * (97.39 : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> linarith

/-- Rapid large-distance decay of the reactive region impact for SPD ULAs:
`lim_{r → ∞} G_{eva}^{ula}(r) / G_{rad}^{ula}(r) = 1` (Section III.C, Remark 6). -/
theorem tendsto_spdUlaReactiveRatio_atTop
    {η Rrad A d k₀ φ θ : ℝ} (hη : η ≠ 0) (hRrad : Rrad ≠ 0) (hA : A ≠ 0)
    (hd : d ≠ 0) (hk₀ : k₀ ≠ 0) (hΨ : dirCosY φ θ ≠ 0) (haSq : 0 < ulaTransverseSq φ θ) :
    Tendsto
      (fun r : ℝ ↦ spdUlaAsymGainEva η Rrad A d r k₀ φ θ / spdUlaAsymGainRad η Rrad A d r φ θ)
      atTop (nhds 1) := by
  set aSq := ulaTransverseSq φ θ
  have hcongr :
      ∀ᶠ r : ℝ in atTop,
        spdUlaAsymGainEva η Rrad A d r k₀ φ θ / spdUlaAsymGainRad η Rrad A d r φ θ =
          1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
            (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2) := by
    refine (eventually_gt_atTop 0).mono fun r hr ↦ ?_
    rw [spdUlaAsymGainEva_def, spdUlaAsymGainRad_def]
    have hpre_ne : (η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq) ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero hη hA) hΨ) ?_
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) Real.pi_ne_zero) hRrad) hd) hr.ne') haSq.ne'
    change (η * A * dirCosY φ θ *
        (1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
          (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))) /
      (16 * Real.pi * Rrad * d * r * aSq) /
      ((η * A * dirCosY φ θ) / (16 * Real.pi * Rrad * d * r * aSq)) = _
    field_simp [hpre_ne, haSq.ne']
  have hr2 : Tendsto (fun r : ℝ ↦ k₀ ^ 2 * r ^ 2 * aSq) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ 2 * (k₀ ^ 2 * aSq)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity : 0 < k₀ ^ 2 * aSq) (tendsto_pow_atTop two_ne_zero)
    exact h1.congr fun r ↦ by ring
  have hr4 : Tendsto (fun r : ℝ ↦ k₀ ^ 4 * r ^ 4 * aSq ^ 2) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ 4 * (k₀ ^ 4 * aSq ^ 2)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity : 0 < k₀ ^ 4 * aSq ^ 2)
        (tendsto_pow_atTop (by decide : 4 ≠ 0))
    exact h1.congr fun r ↦ by ring
  have hlim :
      Tendsto
        (fun r : ℝ ↦
          1 - (2 / 3 : ℝ) / (k₀ ^ 2 * r ^ 2 * aSq) +
            (8 / 15 : ℝ) / (k₀ ^ 4 * r ^ 4 * aSq ^ 2))
        atTop (nhds (1 - 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr2)).add
      (tendsto_const_nhds.div_atTop hr4)
  rw [sub_zero, add_zero] at hlim
  exact hlim.congr' (hcongr.mono fun _ h ↦ h.symm)

end Papers.arxiv_2404_08343
