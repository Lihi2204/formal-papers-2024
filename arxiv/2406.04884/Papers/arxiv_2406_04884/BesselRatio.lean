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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Modified Bessel Ratio and Kuramoto Self-Consistency Root

Periodic Bessel integral identities on `[0, 2π]`, strict monotonicity and asymptotic properties of
the scaled modified Bessel ratio `Real.besselIRatioDiv 0` complementing
`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio`, existence, uniqueness, monotonicity,
and asymptotic limits of the positive Kuramoto self-consistency root for inverse temperature
`β > 2`, and a counterexample to the minus-sign convention in the single-mode self-consistency
equation.

## Main declarations

- `integral_exp_mul_cos_nat_mul`, `integral_cos_mul_exp_mul_cos_nat_mul`,
  `integral_sin_mul_exp_mul_cos_nat_mul`
- `besselIRatio_zero_eq_div`, `strictAntiOn_besselIRatioDiv_zero`,
  `besselIRatioDiv_zero_lt_half`, `tendsto_besselIRatioDiv_zero_atTop`
- `existsUnique_pos_kuramoto_root`, `kuramoto_root_eq_zero_of_le_two`, `kuramotoOrderParam`,
  `besselIRatio_mul_kuramotoOrderParam`, `strictMonoOn_kuramotoOrderParam`,
  `tendsto_kuramotoOrderParam_nhdsGT_two`, `tendsto_kuramotoOrderParam_atTop`,
  `tendsto_mul_kuramotoOrderParam_atTop`
- `kuramoto_signed_selfConsistency_only_zero`

## Source correspondence

Formalizes the monochromatic Kuramoto self-consistency analysis from `arXiv:2406.04884` (v1),
Section 2 (Examples: Kuramoto model, `e:self_consist_single`), under standard Lean axioms.

## Formalization Notes

In `arXiv:2406.04884` (v1), `e:self_consist_single`, the exponent in the monochromatic Kuramoto
self-consistency equation is written with a minus sign (`exp(-β r cos x)`), for which `r = 0` is
the unique real solution for every `β > 0` (`kuramoto_signed_selfConsistency_only_zero`). With
the plus sign (`exp(β r cos x)`), a unique positive root `kuramotoOrderParam β ∈ (0, 1)` exists
for every `β > 2`.
-/

public section

namespace Papers.arxiv_2406_04884

open Filter
open scoped Topology

/-! ### Periodic `cos(k x)` Bessel integral identities -/

private lemma integral_periodic_nat_mul {g : ℝ → ℝ} (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_cont : Continuous g) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g ((k : ℝ) * x) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [intervalIntegral.integral_comp_mul_left (f := g) hk_ne]
  simp only [mul_zero, smul_eq_mul]
  have h_end : (k : ℝ) * (2 * Real.pi) = 0 + (k : ℤ) • (2 * Real.pi) := by
    simp [zsmul_eq_mul]
  rw [h_end, hg_per.intervalIntegral_add_zsmul_eq (k : ℤ) 0
    (fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂)]
  rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul, zero_add]
  have hshift := hg_per.intervalIntegral_add_eq 0 (-Real.pi)
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [zero_add, hpi] at hshift
  exact hshift

private lemma integral_exp_mul_cos_Icc (z : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.exp (z * Real.cos θ) = 2 * Real.pi * Real.besselI 0 z := by
  simpa using Real.integral_exp_mul_cos_mul_cos z 0

private lemma integral_cos_mul_exp_mul_cos_Icc (z : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.exp (z * Real.cos θ) =
      2 * Real.pi * Real.besselI 1 z := by
  have h := Real.integral_exp_mul_cos_mul_cos z 1
  have hcomm :
      (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.exp (z * Real.cos θ)) =
        ∫ θ in (-Real.pi)..Real.pi, Real.exp (z * Real.cos θ) * Real.cos ((1 : ℕ) * θ) := by
    congr 1; ext θ; simp [mul_comm]
  rw [hcomm, h]
  simp

/-- Normalization integral for a single cosine mode `k ≥ 1` on `[0, 2π]`, expressed in terms of
the modified Bessel function `Real.besselI 0`. -/
theorem integral_exp_mul_cos_nat_mul (k : ℕ) (hk : k ≠ 0) (z : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (z * Real.cos ((k : ℝ) * x)) =
      2 * Real.pi * Real.besselI 0 z := by
  have hper : Function.Periodic (fun θ ↦ Real.exp (z * Real.cos θ)) (2 * Real.pi) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  rw [integral_periodic_nat_mul hper (by fun_prop) hk, integral_exp_mul_cos_Icc]

/-- First cosine moment integral for a single mode `k ≥ 1` on `[0, 2π]`, expressed in terms of
the modified Bessel function `Real.besselI 1`. -/
theorem integral_cos_mul_exp_mul_cos_nat_mul (k : ℕ) (hk : k ≠ 0) (z : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((k : ℝ) * x) * Real.exp (z * Real.cos ((k : ℝ) * x)) =
      2 * Real.pi * Real.besselI 1 z := by
  have hper :
      Function.Periodic (fun θ ↦ Real.cos θ * Real.exp (z * Real.cos θ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_add_two_pi]
  rw [integral_periodic_nat_mul hper (by fun_prop) hk, integral_cos_mul_exp_mul_cos_Icc]

/-- First sine moment integral for a single cosine mode `k ≥ 1` on `[0, 2π]` vanishes by odd
symmetry. -/
theorem integral_sin_mul_exp_mul_cos_nat_mul (k : ℕ) (hk : k ≠ 0) (z : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((k : ℝ) * x) * Real.exp (z * Real.cos ((k : ℝ) * x)) = 0 := by
  have hper :
      Function.Periodic (fun θ ↦ Real.sin θ * Real.exp (z * Real.cos θ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  rw [integral_periodic_nat_mul hper (by fun_prop) hk]
  have hneg :
      (∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.exp (z * Real.cos θ)) =
        -(∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.exp (z * Real.cos θ)) := by
    calc ∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.exp (z * Real.cos θ)
        = ∫ θ in (-Real.pi)..Real.pi, -(Real.sin (-θ) * Real.exp (z * Real.cos (-θ))) := by
          congr 1; ext θ; simp [Real.sin_neg, Real.cos_neg]
      _ = -(∫ θ in (-Real.pi)..Real.pi, Real.sin (-θ) * Real.exp (z * Real.cos (-θ))) :=
          intervalIntegral.integral_neg
      _ = -(∫ θ in (-Real.pi)..Real.pi, Real.sin θ * Real.exp (z * Real.cos θ)) := by
          rw [intervalIntegral.integral_comp_neg
            (f := fun θ ↦ Real.sin θ * Real.exp (z * Real.cos θ))]
          simp
  linarith

/-! ### Modified Bessel ratio `Real.besselIRatio 0` and scaled ratio `Real.besselIRatioDiv 0` -/

private lemma besselI_natCast_neg (n : ℕ) (z : ℝ) :
    Real.besselI n (-z) = (-1 : ℝ) ^ n * Real.besselI n z := by
  have h1 := Real.hasSum_besselI_natCast n (-z)
  have h2 := (Real.hasSum_besselI_natCast n z).mul_left ((-1 : ℝ) ^ n)
  have heq :
      (fun j : ℕ ↦ (-z / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))) =
        fun j : ℕ ↦
          (-1 : ℝ) ^ n *
            ((z / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))) := by
    ext j
    have hpow : (-z / 2) ^ (2 * j + n) = (-1 : ℝ) ^ n * (z / 2) ^ (2 * j + n) := by
      rw [show -z / 2 = (-1 : ℝ) * (z / 2) by ring, mul_pow, pow_add, pow_mul]
      norm_num
    rw [hpow, mul_div_assoc]
  rw [heq] at h1
  exact h1.unique h2

/-- For every real `z`, the order-zero modified Bessel ratio `Real.besselIRatio 0 z` coincides
with the quotient `Real.besselI 1 z / Real.besselI 0 z`. -/
theorem besselIRatio_zero_eq_div (z : ℝ) :
    Real.besselIRatio 0 z = Real.besselI 1 z / Real.besselI 0 z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hpos : 0 < -z := neg_pos.mpr hz
    have h0 : Real.besselI 0 (-z) = Real.besselI 0 z := by
      simpa using besselI_natCast_neg 0 z
    have h1 : Real.besselI 1 (-z) = -Real.besselI 1 z := by
      simpa using besselI_natCast_neg 1 z
    have hrat : Real.besselIRatio 0 (-z) = Real.besselI 1 (-z) / Real.besselI 0 (-z) := by
      simpa using Real.besselIRatio_eq_div 0 hpos
    rw [Real.besselIRatio_neg 0, h0, h1, neg_div] at hrat
    linarith
  · have h1 : Real.besselI 1 0 = 0 := by
      have hneg := besselI_natCast_neg 1 0
      simp only [neg_zero, pow_one, neg_one_mul, Nat.cast_one] at hneg
      linarith
    simp [Real.besselIRatio_zero, h1]
  · simpa using Real.besselIRatio_eq_div 0 hz

private lemma hasSum_besselI_zero_sq (z : ℝ) :
    HasSum (fun j : ℕ ↦ ((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹ * ((z / 2) ^ 2) ^ j)
      (Real.besselI 0 z) := by
  have h := Real.hasSum_besselI_natCast 0 z
  have heq :
      (fun j : ℕ ↦ (z / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * ((j + 0).factorial : ℝ))) =
        fun j : ℕ ↦ ((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹ * ((z / 2) ^ 2) ^ j := by
    ext j
    simp only [add_zero]
    rw [pow_mul, div_eq_inv_mul]
  rw [heq] at h
  simpa using h

private lemma hasSum_besselI_one_div_sq {z : ℝ} (hz : z ≠ 0) :
    HasSum
      (fun j : ℕ ↦
        (((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹ / ((j : ℝ) + 1)) * ((z / 2) ^ 2) ^ j)
      (2 * (Real.besselI 1 z / z)) := by
  have h := (Real.hasSum_besselI_natCast 1 z).mul_left (2 / z)
  have hsum : 2 / z * Real.besselI ((1 : ℕ) : ℝ) z = 2 * (Real.besselI 1 z / z) := by
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  rw [hsum] at h
  have heq :
      (fun j : ℕ ↦
        2 / z * ((z / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))) =
        fun j : ℕ ↦
          (((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹ / ((j : ℝ) + 1)) * ((z / 2) ^ 2) ^ j := by
    ext j
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac, pow_add, pow_one, pow_mul]
    field_simp
  rw [heq] at h
  exact h

private lemma pair_factor_nonneg_of_le {s t : ℝ} (hs : 0 < s) (hst : s < t) {j k : ℕ}
    (hjk : j ≤ k) :
    0 ≤ (((j : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k) := by
  have ht : 0 < t := lt_trans hs hst
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have h1 : 0 ≤ ((j : ℝ) + 1)⁻¹ - ((↑(j + d) : ℝ) + 1)⁻¹ := by
    rw [sub_nonneg]
    apply inv_anti₀ (by positivity)
    push_cast
    linarith
  have h2 : 0 ≤ s ^ j * t ^ (j + d) - t ^ j * s ^ (j + d) := by
    have hfac : s ^ j * t ^ (j + d) - t ^ j * s ^ (j + d) =
        s ^ j * t ^ j * (t ^ d - s ^ d) := by
      rw [pow_add, pow_add]; ring
    rw [hfac]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hst.le d))
  exact mul_nonneg h1 h2

private lemma pair_term_nonneg {s t : ℝ} (hs : 0 < s) (hst : s < t) (j k : ℕ) :
    0 ≤ (((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹ *
          ((k.factorial : ℝ) * (k.factorial : ℝ))⁻¹) *
        (((j : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k) := by
  rw [mul_assoc]
  refine mul_nonneg (by positivity) ?_
  rcases le_total j k with hjk | hkj
  · exact pair_factor_nonneg_of_le hs hst hjk
  · have hsymm :
        (((j : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k) =
          (((k : ℝ) + 1)⁻¹ - ((j : ℝ) + 1)⁻¹) * (s ^ k * t ^ j - t ^ k * s ^ j) := by ring
    rw [hsymm]
    exact pair_factor_nonneg_of_le hs hst hkj

/-- The scaled modified Bessel ratio `Real.besselIRatioDiv 0` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_besselIRatioDiv_zero :
    StrictAntiOn (Real.besselIRatioDiv 0) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx_pos : (0 : ℝ) < x := hx
  have hy_pos : (0 : ℝ) < y := hy
  set s : ℝ := (x / 2) ^ 2
  set t : ℝ := (y / 2) ^ 2
  have hs : 0 < s := by positivity
  have hst : s < t := by dsimp only [s, t]; nlinarith
  set a : ℕ → ℝ := fun j ↦ ((j.factorial : ℝ) * (j.factorial : ℝ))⁻¹
  set D : ℕ → ℝ := fun N ↦
    (∑ j ∈ Finset.range N, (a j / ((j : ℝ) + 1)) * s ^ j) *
        (∑ k ∈ Finset.range N, a k * t ^ k) -
      (∑ j ∈ Finset.range N, (a j / ((j : ℝ) + 1)) * t ^ j) *
        (∑ k ∈ Finset.range N, a k * s ^ k)
  have hD_tendsto :
      Tendsto D atTop
        (𝓝 (2 * (Real.besselI 1 x / x) * Real.besselI 0 y -
          2 * (Real.besselI 1 y / y) * Real.besselI 0 x)) :=
    ((hasSum_besselI_one_div_sq hx_pos.ne').tendsto_sum_nat.mul
        (hasSum_besselI_zero_sq y).tendsto_sum_nat).sub
      ((hasSum_besselI_one_div_sq hy_pos.ne').tendsto_sum_nat.mul
        (hasSum_besselI_zero_sq x).tendsto_sum_nat)
  set f : ℕ → ℕ → ℝ := fun j k ↦
    (a j * a k) * (((j : ℝ) + 1)⁻¹ - ((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k)
  have hD_ge : ∀ N : ℕ, 2 ≤ N → (t - s) / 4 ≤ D N := by
    intro N hN
    have hD_double :
        D N = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (a j * a k) * ((j : ℝ) + 1)⁻¹ * (s ^ j * t ^ k - t ^ j * s ^ k) := by
      dsimp only [D]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hD_swap :
        D N = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (a j * a k) * (-((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k) := by
      rw [hD_double, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h2D : 2 * D N = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j k := by
      calc 2 * D N = D N + D N := two_mul (D N)
        _ = (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              (a j * a k) * ((j : ℝ) + 1)⁻¹ * (s ^ j * t ^ k - t ^ j * s ^ k)) +
            (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              (a j * a k) * (-((k : ℝ) + 1)⁻¹) * (s ^ j * t ^ k - t ^ j * s ^ k)) := by
            nth_rw 1 [hD_double]; rw [hD_swap]
        _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j k := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    have h01 : f 0 1 = (t - s) / 2 := by dsimp only [f, a]; norm_num; ring
    have hsum_ge : f 0 1 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j k := by
      have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      calc f 0 1
          ≤ ∑ k ∈ Finset.range N, f 0 k :=
            Finset.single_le_sum (fun k _ ↦ pair_term_nonneg hs hst 0 k) h1
        _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, f j k :=
            Finset.single_le_sum
              (fun j _ ↦ Finset.sum_nonneg (fun k _ ↦ pair_term_nonneg hs hst j k)) h0
    linarith
  have hlim_ge :
      (t - s) / 4 ≤
        2 * (Real.besselI 1 x / x) * Real.besselI 0 y -
          2 * (Real.besselI 1 y / y) * Real.besselI 0 x :=
    ge_of_tendsto hD_tendsto (Filter.eventually_atTop.mpr ⟨2, hD_ge⟩)
  have hI0x : 0 < Real.besselI 0 x := Real.besselI_zero_left_pos x
  have hI0y : 0 < Real.besselI 0 y := Real.besselI_zero_left_pos y
  rw [Real.besselIRatioDiv_eq_div 0 hy_pos.ne', Real.besselIRatioDiv_eq_div 0 hx_pos.ne',
    besselIRatio_zero_eq_div, besselIRatio_zero_eq_div,
    div_right_comm (Real.besselI 1 y), div_right_comm (Real.besselI 1 x),
    div_lt_div_iff₀ hI0y hI0x]
  linarith

/-- For every `z > 0`, the scaled modified Bessel ratio satisfies
`Real.besselIRatioDiv 0 z < 1 / 2`. -/
theorem besselIRatioDiv_zero_lt_half {z : ℝ} (hz : 0 < z) :
    Real.besselIRatioDiv 0 z < 1 / 2 := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hlt : Real.besselIRatioDiv 0 z < Real.besselIRatioDiv 0 (z / 2) :=
    strictAntiOn_besselIRatioDiv_zero hz2 hz (by linarith)
  have hcont : Continuous (Real.besselIRatioDiv 0) :=
    Real.continuous_besselIRatioDiv (by norm_num)
  have htend : Tendsto (Real.besselIRatioDiv 0) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have ht : Tendsto (Real.besselIRatioDiv 0) (𝓝[>] 0) (𝓝 (Real.besselIRatioDiv 0 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Real.besselIRatioDiv 0 0 = 1 / 2 := by
      rw [Real.besselIRatioDiv_zero (by norm_num)]
      norm_num
    rwa [h0] at ht
  have hle : Real.besselIRatioDiv 0 (z / 2) ≤ 1 / 2 := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hz2] with w hw
    exact (strictAntiOn_besselIRatioDiv_zero hw.1 hz2 hw.2).le
  linarith

/-- As `z → +∞`, `Real.besselIRatioDiv 0 z` converges to `0`. -/
theorem tendsto_besselIRatioDiv_zero_atTop :
    Tendsto (Real.besselIRatioDiv 0) atTop (𝓝 0) := by
  have h := (Real.tendsto_besselIRatio_atTop 0).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.besselIRatioDiv_eq_div 0 hz.ne', div_eq_mul_inv]

/-! ### Kuramoto self-consistency root -/

/-- For every inverse temperature `β > 2`, there exists a unique positive solution `r > 0`
to the Kuramoto self-consistency equation `Real.besselIRatio 0 (β * r) = r`. -/
theorem existsUnique_pos_kuramoto_root {β : ℝ} (hβ : 2 < β) :
    ∃! r : ℝ, 0 < r ∧ Real.besselIRatio 0 (β * r) = r := by
  have hβ_pos : 0 < β := by linarith
  have hinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ_pos
  have hinv_lt : β⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hβ
  have h0_val : Real.besselIRatioDiv 0 0 = 1 / 2 := by
    rw [Real.besselIRatioDiv_zero (by norm_num)]
    norm_num
  have hb_ev : ∀ᶠ b in atTop, Real.besselIRatioDiv 0 b < β⁻¹ :=
    tendsto_besselIRatioDiv_zero_atTop.eventually (Iio_mem_nhds hinv_pos)
  obtain ⟨b, hb_lt, hb_ge⟩ := (hb_ev.and (Filter.eventually_ge_atTop (1 : ℝ))).exists
  have hb_nonneg : (0 : ℝ) ≤ b := by linarith
  have hmem : β⁻¹ ∈ Set.Icc (Real.besselIRatioDiv 0 b) (Real.besselIRatioDiv 0 0) := by
    rw [h0_val]
    exact ⟨hb_lt.le, hinv_lt.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ :=
    intermediate_value_Icc' hb_nonneg
      (Real.continuous_besselIRatioDiv (by norm_num)).continuousOn hmem
  have hz_pos : 0 < z := by
    rcases eq_or_lt_of_le hz_mem.1 with h0 | hpos
    · rw [← h0, h0_val] at hz_eq
      linarith
    · exact hpos
  refine ⟨z / β, ⟨div_pos hz_pos hβ_pos, ?_⟩, ?_⟩
  · have hmul : β * (z / β) = z := mul_div_cancel₀ z hβ_pos.ne'
    rw [hmul]
    have hdiv := hz_eq
    rw [Real.besselIRatioDiv_eq_div 0 hz_pos.ne', div_eq_iff hz_pos.ne'] at hdiv
    rw [hdiv, div_eq_mul_inv, mul_comm]
  · intro r ⟨hr_pos, hr_sol⟩
    have hzr_pos : 0 < β * r := mul_pos hβ_pos hr_pos
    have hdiv_r : Real.besselIRatioDiv 0 (β * r) = β⁻¹ := by
      rw [Real.besselIRatioDiv_eq_div 0 hzr_pos.ne', hr_sol]
      field_simp [hβ_pos.ne', hr_pos.ne']
    have hbr_eq_z : β * r = z :=
      strictAntiOn_besselIRatioDiv_zero.injOn hzr_pos hz_pos (hdiv_r.trans hz_eq.symm)
    rw [← hbr_eq_z, mul_div_cancel_left₀ r hβ_pos.ne']

/-- For `0 < β ≤ 2`, the only nonnegative solution of `Real.besselIRatio 0 (β * r) = r` is
`r = 0`. -/
theorem kuramoto_root_eq_zero_of_le_two {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) {r : ℝ}
    (hr : 0 ≤ r) (hsol : Real.besselIRatio 0 (β * r) = r) : r = 0 := by
  by_contra hr_ne
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr_ne)
  have hbr_pos : 0 < β * r := mul_pos hβ hr_pos
  have hlt := besselIRatioDiv_zero_lt_half hbr_pos
  have hval : Real.besselIRatioDiv 0 (β * r) = β⁻¹ := by
    rw [Real.besselIRatioDiv_eq_div 0 hbr_pos.ne', hsol]
    field_simp [hβ.ne', hr_pos.ne']
  rw [hval, one_div] at hlt
  have hge : (2 : ℝ)⁻¹ ≤ β⁻¹ := inv_anti₀ hβ hβ2
  linarith

/-- The nonnegative Kuramoto order parameter `r(β)`: equal to `0` for `β ≤ 2` and to the unique
positive solution of `Real.besselIRatio 0 (β * r) = r` for `β > 2`. -/
noncomputable def kuramotoOrderParam (β : ℝ) : ℝ :=
  if h : 2 < β then (existsUnique_pos_kuramoto_root h).choose else 0

private lemma kuramotoOrderParam_of_gt_two {β : ℝ} (hβ : 2 < β) :
    kuramotoOrderParam β = (existsUnique_pos_kuramoto_root hβ).choose := by
  rw [kuramotoOrderParam]
  split_ifs with h
  · rfl
  · exact (h hβ).elim

/-- For `β ≤ 2`, `kuramotoOrderParam β = 0`. -/
theorem kuramotoOrderParam_of_le_two {β : ℝ} (hβ : β ≤ 2) : kuramotoOrderParam β = 0 := by
  rw [kuramotoOrderParam]
  split_ifs with h
  · linarith
  · rfl

/-- For `β > 2`, `kuramotoOrderParam β` is strictly positive. -/
theorem kuramotoOrderParam_pos {β : ℝ} (hβ : 2 < β) : 0 < kuramotoOrderParam β := by
  rw [kuramotoOrderParam_of_gt_two hβ]
  exact (existsUnique_pos_kuramoto_root hβ).choose_spec.1.1

/-- For `β > 2`, `kuramotoOrderParam β` solves `Real.besselIRatio 0 (β * r) = r`. -/
theorem besselIRatio_mul_kuramotoOrderParam {β : ℝ} (hβ : 2 < β) :
    Real.besselIRatio 0 (β * kuramotoOrderParam β) = kuramotoOrderParam β := by
  rw [kuramotoOrderParam_of_gt_two hβ]
  exact (existsUnique_pos_kuramoto_root hβ).choose_spec.1.2

/-- For `β > 2`, `kuramotoOrderParam β < 1`. -/
theorem kuramotoOrderParam_lt_one {β : ℝ} (hβ : 2 < β) : kuramotoOrderParam β < 1 := by
  rw [← besselIRatio_mul_kuramotoOrderParam hβ]
  exact Real.besselIRatio_lt_one (by norm_num) (β * kuramotoOrderParam β)

/-- Uniqueness of the positive root: any `r > 0` solving `Real.besselIRatio 0 (β * r) = r` for
`β > 2` equals `kuramotoOrderParam β`. -/
theorem kuramotoOrderParam_unique {β r : ℝ} (hβ : 2 < β) (hr : 0 < r)
    (hsol : Real.besselIRatio 0 (β * r) = r) : r = kuramotoOrderParam β := by
  rw [kuramotoOrderParam_of_gt_two hβ]
  exact (existsUnique_pos_kuramoto_root hβ).choose_spec.2 r ⟨hr, hsol⟩

private lemma besselIRatioDiv_mul_kuramotoOrderParam {β : ℝ} (hβ : 2 < β) :
    Real.besselIRatioDiv 0 (β * kuramotoOrderParam β) = β⁻¹ := by
  have hβ_pos : 0 < β := by linarith
  have hr_pos : 0 < kuramotoOrderParam β := kuramotoOrderParam_pos hβ
  rw [Real.besselIRatioDiv_eq_div 0 (mul_pos hβ_pos hr_pos).ne',
    besselIRatio_mul_kuramotoOrderParam hβ]
  field_simp [hβ_pos.ne', hr_pos.ne']

/-- The Kuramoto order parameter `β ↦ kuramotoOrderParam β` is strictly increasing on `(2, ∞)`. -/
theorem strictMonoOn_kuramotoOrderParam : StrictMonoOn kuramotoOrderParam (Set.Ioi 2) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  have hβ₁_gt : 2 < β₁ := hβ₁
  have hβ₂_gt : 2 < β₂ := hβ₂
  have hz₁ : 0 < β₁ * kuramotoOrderParam β₁ :=
    mul_pos (by linarith) (kuramotoOrderParam_pos hβ₁_gt)
  have hz₂ : 0 < β₂ * kuramotoOrderParam β₂ :=
    mul_pos (by linarith) (kuramotoOrderParam_pos hβ₂_gt)
  have hdiv_lt :
      Real.besselIRatioDiv 0 (β₂ * kuramotoOrderParam β₂) <
        Real.besselIRatioDiv 0 (β₁ * kuramotoOrderParam β₁) := by
    rw [besselIRatioDiv_mul_kuramotoOrderParam hβ₁_gt,
      besselIRatioDiv_mul_kuramotoOrderParam hβ₂_gt]
    exact inv_strictAnti₀ (by linarith) h12
  have hz_lt : β₁ * kuramotoOrderParam β₁ < β₂ * kuramotoOrderParam β₂ := by
    by_contra hle
    have := strictAntiOn_besselIRatioDiv_zero.antitoneOn hz₂ hz₁ (not_lt.mp hle)
    linarith
  rw [← besselIRatio_mul_kuramotoOrderParam hβ₁_gt,
    ← besselIRatio_mul_kuramotoOrderParam hβ₂_gt]
  exact Real.strictMono_besselIRatio (by norm_num) hz_lt

/-- As `β → 2⁺`, the Kuramoto order parameter `kuramotoOrderParam β` converges to `0`. -/
theorem tendsto_kuramotoOrderParam_nhdsGT_two :
    Tendsto kuramotoOrderParam (𝓝[>] 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := 2 * ε
  have hη_pos : 0 < η := by positivity
  have hdiv_pos : 0 < Real.besselIRatioDiv 0 η :=
    Real.besselIRatioDiv_pos (by norm_num) η
  have hdiv_lt : Real.besselIRatioDiv 0 η < 1 / 2 := besselIRatioDiv_zero_lt_half hη_pos
  have hβ0_gt : 2 < (Real.besselIRatioDiv 0 η)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hdiv_pos]
    simpa [one_div] using hdiv_lt
  filter_upwards [Ioo_mem_nhdsGT hβ0_gt] with β hβ
  have hβ_gt : 2 < β := hβ.1
  have hr_pos : 0 < kuramotoOrderParam β := kuramotoOrderParam_pos hβ_gt
  have hz_pos : 0 < β * kuramotoOrderParam β := mul_pos (by linarith) hr_pos
  have hdiv_gt : Real.besselIRatioDiv 0 η < Real.besselIRatioDiv 0 (β * kuramotoOrderParam β) := by
    rw [besselIRatioDiv_mul_kuramotoOrderParam hβ_gt]
    exact (lt_inv_comm₀ (by linarith) hdiv_pos).mp hβ.2
  have hz_lt : β * kuramotoOrderParam β < η := by
    by_contra hle
    have := strictAntiOn_besselIRatioDiv_zero.antitoneOn hη_pos hz_pos (not_lt.mp hle)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
  nlinarith

/-- As `β → +∞`, `β * kuramotoOrderParam β` diverges to `+∞`. -/
theorem tendsto_mul_kuramotoOrderParam_atTop :
    Tendsto (fun β ↦ β * kuramotoOrderParam β) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hdiv_pos : 0 < Real.besselIRatioDiv 0 M' :=
    Real.besselIRatioDiv_pos (by norm_num) M'
  refine ⟨max 3 ((Real.besselIRatioDiv 0 M')⁻¹ + 1), fun β hβ ↦ ?_⟩
  have hβ_gt2 : 2 < β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hβ)
  have hβ_gt_inv : (Real.besselIRatioDiv 0 M')⁻¹ < β :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hβ)
  have hz_pos : 0 < β * kuramotoOrderParam β :=
    mul_pos (by linarith) (kuramotoOrderParam_pos hβ_gt2)
  have hdiv_lt :
      Real.besselIRatioDiv 0 (β * kuramotoOrderParam β) < Real.besselIRatioDiv 0 M' := by
    rw [besselIRatioDiv_mul_kuramotoOrderParam hβ_gt2]
    exact (inv_lt_comm₀ (by linarith) hdiv_pos).mpr hβ_gt_inv
  have hM'_lt : M' < β * kuramotoOrderParam β := by
    by_contra hle
    have := strictAntiOn_besselIRatioDiv_zero.antitoneOn hz_pos hM'_pos (not_lt.mp hle)
    linarith
  exact le_trans (le_max_left M 1) hM'_lt.le

/-- As `β → +∞`, the Kuramoto order parameter `kuramotoOrderParam β` converges to `1`. -/
theorem tendsto_kuramotoOrderParam_atTop :
    Tendsto kuramotoOrderParam atTop (𝓝 1) := by
  have hcomp := (Real.tendsto_besselIRatio_atTop 0).comp tendsto_mul_kuramotoOrderParam_atTop
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with β hβ
  exact besselIRatio_mul_kuramotoOrderParam hβ

/-! ### Erratum counterexample for the minus-sign self-consistency equation -/

/-- With the minus sign `exp (-β * r * cos x)` written in the single-mode Kuramoto
self-consistency equation, `r = 0` is the only real solution for any `β > 0`. -/
theorem kuramoto_signed_selfConsistency_only_zero {β r : ℝ} (hβ : 0 < β)
    (hsol :
      r =
        (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x * Real.exp (-β * r * Real.cos x)) /
          (∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-β * r * Real.cos x))) :
    r = 0 := by
  have hnum :
      (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x * Real.exp (-β * r * Real.cos x)) =
        2 * Real.pi * Real.besselI 1 (-(β * r)) := by
    simpa [neg_mul] using integral_cos_mul_exp_mul_cos_nat_mul 1 one_ne_zero (-(β * r))
  have hden :
      (∫ x in (0 : ℝ)..(2 * Real.pi), Real.exp (-β * r * Real.cos x)) =
        2 * Real.pi * Real.besselI 0 (-(β * r)) := by
    simpa [neg_mul] using integral_exp_mul_cos_nat_mul 1 one_ne_zero (-(β * r))
  rw [hnum, hden] at hsol
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hratio : r = -Real.besselIRatio 0 (β * r) := by
    have hsimp :
        (2 * Real.pi * Real.besselI 1 (-(β * r))) /
          (2 * Real.pi * Real.besselI 0 (-(β * r))) =
        Real.besselIRatio 0 (-(β * r)) := by
      rw [besselIRatio_zero_eq_div]
      exact mul_div_mul_left _ _ h2pi
    rw [hsimp, Real.besselIRatio_neg 0] at hsol
    exact hsol
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hpos : 0 < Real.besselIRatio 0 (β * (-r)) :=
      Real.besselIRatio_pos (by norm_num) (mul_pos hβ (neg_pos.mpr hr_neg))
    have hneg : Real.besselIRatio 0 (β * r) = -Real.besselIRatio 0 (β * (-r)) := by
      rw [show β * r = -(β * (-r)) by ring, Real.besselIRatio_neg 0]
    linarith
  · rfl
  · have hpos : 0 < Real.besselIRatio 0 (β * r) :=
      Real.besselIRatio_pos (by norm_num) (mul_pos hβ hr_pos)
    linarith

end Papers.arxiv_2406_04884
