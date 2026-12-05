module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koya Sakakibara, "Well-conditioned dipole-type method of fundamental solutions: derivation and its
mathematical analysis", arXiv:2408.00212 (2024-07-31), https://arxiv.org/abs/2408.00212v1. Original
paper copyright (c) 2024 Koya Sakakibara, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_00212/README.md. -/

public import Papers.arxiv_2408_00212.FrequencyResponse

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convergence Rate Estimates and Disk Benchmark Instantiation for DSM-QR

This module formalizes Theorem 1.3 (`\label{thm:error_estimate}`, Section 1 and Section 4.3)
and the disk benchmark instantiation of Section 5.1 of Koya Sakakibara, *Well-conditioned
dipole-type method of fundamental solutions: derivation and its mathematical analysis*
(`arXiv:2408.00212`, `main.tex`).

## Main declarations

- `tendsto_diskSupNorm_sub_dsmApprox`: Theorem 1.3(i) — uniform convergence on `Metric.ball 0 ρ`
  when the boundary Fourier series is absolutely convergent.
- `diskSupNorm_sub_dsmApprox_le_rpow`: Theorem 1.3(ii) — algebraic rate `O(N ^ (-α + 1))` when
  `‖f_n‖ = O(|n| ^ (-α))` with `1 < α`.
- `diskSupNorm_sub_dsmApprox_le_exp`: Theorem 1.3(iii) — exponential rate `O(a ^ (N / 2))`
  (`a > κ^2`), `O(N * κ^N)` (`a = κ^2`), or `O(κ^N)` (`a < κ^2`).
- `diskBenchmarkBoundary`, `diskBoundaryFourierCoeff_diskBenchmarkBoundary_eq_zero`,
  `diskBenchmark_wellConditioned_and_expConvergent`: Section 5.1 disk benchmark `f(x, y) = x^2 y^3`
  with `ρ = 1` and `R = 11 / 10`.

## Source correspondence

- Section 1 (`\label{thm:error_estimate}`, lines 213–237) and Section 4.3 (lines 893–961):
  `tendsto_diskSupNorm_sub_dsmApprox`, `diskSupNorm_sub_dsmApprox_le_rpow`,
  `diskSupNorm_sub_dsmApprox_le_exp`.
- Section 5.1 (lines 968–989): `diskBenchmarkBoundary`,
  `diskBenchmark_wellConditioned_and_expConvergent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_00212

open Complex Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

/-- Positivity of `2 * π` for Fourier analysis on `AddCircle (2 * Real.pi)`. -/
local instance instTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 4. Convergence and error-rate estimates (Theorem 1.3) -/

/-- Symmetric truncation decomposition of `∑' n : ℤ, ‖c n‖ * g_n^{(N)}` at cutoff `M ≥ 1`:
splits into `|n| = 0` (which vanishes), `1 ≤ |n| < M`, and `M ≤ |n|`. -/
private lemma tsum_modeError_le_split {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {N : ℕ} (hN : Odd N)
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ ↦ ‖c n‖)) (M : ℕ) (hM : 1 ≤ M) :
    (∑' n : ℤ, ‖c n‖ * dsmModeError ρ R N n) ≤
      (∑ k ∈ Finset.range (M - 1),
        (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)) +
      2 * (∑' k : ℕ, (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖)) := by
  have hR : 0 < R := hρ.trans hρR
  let a : ℤ → ℝ := fun n ↦ ‖c n‖ * dsmModeError ρ R N n
  have ha_summ : Summable a :=
    (hc.mul_right 2).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (dsmModeError_nonneg ρ R N n))
      (fun n ↦ mul_le_mul_of_nonneg_left (dsmModeError_le_two hρ hρR hN n) (norm_nonneg _))
  have ha_pos : Summable (fun k : ℕ ↦ a ((k + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp ha_summ).1
  have ha_neg : Summable (fun k : ℕ ↦ a (-((k + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp ha_summ).2
  have ha0 : a 0 = 0 := by simp [a, dsmModeError_zero hρ hR hN]
  have hsymm : ∀ k : ℕ,
      a (-((k + 1 : ℕ) : ℤ)) = ‖c (-((k + 1 : ℕ) : ℤ))‖ * dsmModeError ρ R N (k + 1 : ℕ) := by
    intro k
    dsimp [a]
    rw [dsmModeError_neg ρ R N ((k : ℤ) + 1)]
  have hsplit_int : (∑' n : ℤ, a n) =
      ∑' k : ℕ, (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ) := by
    have hZ : (∑' n : ℤ, a n) =
        (∑' k : ℕ, a ((k + 1 : ℕ) : ℤ)) + a 0 + ∑' k : ℕ, a (-((k + 1 : ℕ) : ℤ)) :=
      (ha_pos.hasSum.of_add_one_of_neg_add_one ha_neg.hasSum).tsum_eq
    rw [hZ, ha0, add_zero, ← ha_pos.tsum_add ha_neg]
    refine tsum_congr fun k ↦ ?_
    rw [hsymm k]
    dsimp [a]
    ring
  rw [hsplit_int]
  have hpair_summ : Summable (fun k : ℕ ↦
      (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)) := by
    refine (ha_pos.add ha_neg).congr fun k ↦ ?_
    rw [hsymm k]
    dsimp [a]
    ring
  rw [← hpair_summ.sum_add_tsum_nat_add (M - 1)]
  gcongr
  have hc_pos : Summable (fun k : ℕ ↦ ‖c ((M + k : ℕ) : ℤ)‖) := by
    refine ((summable_nat_add_iff M).mpr
      (summable_int_iff_summable_nat_and_neg.mp hc).1).congr fun k ↦ ?_
    congr 2; omega
  have hc_neg : Summable (fun k : ℕ ↦ ‖c (-((M + k : ℕ) : ℤ))‖) := by
    refine ((summable_nat_add_iff M).mpr
      (summable_int_iff_summable_nat_and_neg.mp hc).2).congr fun k ↦ ?_
    congr 2; omega
  have htail_summ : Summable (fun k : ℕ ↦
      (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖) * 2) :=
    (hc_pos.add hc_neg).mul_right 2
  calc
    (∑' k : ℕ,
        (‖c ((k + (M - 1) + 1 : ℕ) : ℤ)‖ + ‖c (-((k + (M - 1) + 1 : ℕ) : ℤ))‖) *
          dsmModeError ρ R N ((k + (M - 1) + 1 : ℕ) : ℤ))
      ≤ ∑' k : ℕ, (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖) * 2 := by
        refine (hpair_summ.comp_injective (add_left_injective (M - 1))).tsum_le_tsum
          (fun k ↦ ?_) htail_summ
        have heq : (k + (M - 1) + 1 : ℕ) = M + k := by omega
        rw [heq]
        exact mul_le_mul_of_nonneg_left
          (dsmModeError_le_two hρ hρR hN _) (by positivity)
    _ = 2 * (∑' k : ℕ, (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖)) := by
        rw [tsum_mul_right, mul_comm]

/-- Bound the truncated head mode sum when `‖c n‖ ≤ B` for all `n : ℤ`. -/
private lemma sum_modeError_head_le_of_bound {ρ R B : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hB : 0 ≤ B) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    {c : ℤ → ℂ} (hcB : ∀ n : ℤ, ‖c n‖ ≤ B) :
    (∑ k ∈ Finset.range (N / 3 - 1),
      (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)) ≤
      (4 * B / ((ρ / R)⁻¹ ^ 2 - 1)) * (ρ / R) ^ (N / 3) := by
  have hR : 0 < R := hρ.trans hρR
  let κ := ρ / R
  have hκ0 : 0 < κ := div_pos hρ hR
  have hκ1 : κ < 1 := (div_lt_one hR).mpr hρR
  have hgeom : (∑ k ∈ Finset.range (N / 3 - 1),
      (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)) ≤
      4 * B * ∑ k ∈ Finset.range (N / 3 - 1), κ ^ (N - 2 * (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : 1 ≤ k + 1 := by omega
    have hkN : 2 * (k + 1) + 1 ≤ N := by omega
    have hg := dsmModeError_le_two_mul_pow hρ hR hN hk1 hkN
    calc
      (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)
        ≤ (B + B) * (2 * κ ^ (N - 2 * (k + 1))) :=
          mul_le_mul (add_le_add (hcB _) (hcB _)) hg (dsmModeError_nonneg ρ R N _) (by positivity)
      _ = 4 * B * κ ^ (N - 2 * (k + 1)) := by ring
  have hκ_inv : 1 < κ⁻¹ := one_lt_inv₀ hκ0 |>.mpr hκ1
  have hκ_inv2 : 1 < κ⁻¹ ^ 2 := one_lt_pow₀ hκ_inv (by norm_num)
  have hsum_geom : (∑ k ∈ Finset.range (N / 3 - 1), κ ^ (N - 2 * (k + 1))) ≤
      κ ^ (N / 3) / (κ⁻¹ ^ 2 - 1) := by
    have hrewrite : ∀ k ∈ Finset.range (N / 3 - 1),
        κ ^ (N - 2 * (k + 1)) = κ ^ N * (κ⁻¹ ^ 2) ^ (k + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hle : 2 * (k + 1) ≤ N := by omega
      calc
        κ ^ (N - 2 * (k + 1)) = κ ^ N * (κ ^ (2 * (k + 1)))⁻¹ :=
          pow_sub₀ κ hκ0.ne' hle
        _ = κ ^ N * (κ⁻¹ ^ 2) ^ (k + 1) := by
          rw [pow_mul, inv_pow, inv_pow]
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
    have hgeom_bound : (∑ k ∈ Finset.range (N / 3 - 1), (κ⁻¹ ^ 2) ^ (k + 1)) ≤
        (κ⁻¹ ^ 2) ^ (N / 3) / (κ⁻¹ ^ 2 - 1) := by
      have hs : (∑ k ∈ Finset.range (N / 3 - 1), (κ⁻¹ ^ 2) ^ (k + 1)) =
          (κ⁻¹ ^ 2) * ∑ k ∈ Finset.range (N / 3 - 1), (κ⁻¹ ^ 2) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ pow_succ' _ k
      rw [hs, geom_sum_eq hκ_inv2.ne', mul_div_assoc',
        div_le_div_iff_of_pos_right (sub_pos.mpr hκ_inv2)]
      have hexp_eq : (N / 3 - 1) + 1 = N / 3 := by omega
      calc
        κ⁻¹ ^ 2 * ((κ⁻¹ ^ 2) ^ (N / 3 - 1) - 1)
          = (κ⁻¹ ^ 2) ^ ((N / 3 - 1) + 1) - κ⁻¹ ^ 2 := by rw [pow_succ']; ring
        _ ≤ (κ⁻¹ ^ 2) ^ (N / 3) := by rw [hexp_eq]; linarith
    calc
      κ ^ N * ∑ k ∈ Finset.range (N / 3 - 1), (κ⁻¹ ^ 2) ^ (k + 1)
        ≤ κ ^ N * ((κ⁻¹ ^ 2) ^ (N / 3) / (κ⁻¹ ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_bound (pow_nonneg hκ0.le _)
      _ = (κ ^ N * (κ⁻¹ ^ 2) ^ (N / 3)) / (κ⁻¹ ^ 2 - 1) := by ring
      _ ≤ κ ^ (N / 3) / (κ⁻¹ ^ 2 - 1) := by
          refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hκ_inv2.le)
          have hsplitN : N = (N - 2 * (N / 3)) + 2 * (N / 3) := by omega
          have hκN : κ ^ N = κ ^ (N - 2 * (N / 3)) * κ ^ (2 * (N / 3)) := by
            conv_lhs =>
              arg 2
              rw [hsplitN]
            rw [pow_add]
          calc
            κ ^ N * (κ⁻¹ ^ 2) ^ (N / 3)
              = κ ^ (N - 2 * (N / 3)) * (κ ^ (2 * (N / 3)) * (κ⁻¹) ^ (2 * (N / 3))) := by
                rw [hκN, ← pow_mul, mul_comm 2 (N / 3)]
                ring
            _ = κ ^ (N - 2 * (N / 3)) := by
                rw [← mul_pow, mul_inv_cancel₀ hκ0.ne', one_pow, mul_one]
            _ ≤ κ ^ (N / 3) :=
                pow_le_pow_of_le_one hκ0.le hκ1.le (by omega)
  calc
    _ ≤ 4 * B * (κ ^ (N / 3) / (κ⁻¹ ^ 2 - 1)) :=
        hgeom.trans (mul_le_mul_of_nonneg_left hsum_geom (by positivity))
    _ = (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3) := by ring

/-- **Theorem 1.3(i)**: If the Fourier series of `f` on
`Metric.sphere 0 ρ` is absolutely convergent
(`Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖)`), then `u^{(N)}` converges uniformly
to the exact harmonic solution `u` on `Metric.ball 0 ρ` as odd `N → ∞`. -/
theorem tendsto_diskSupNorm_sub_dsmApprox {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f u : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ)) :
    Tendsto
      (fun N : ℕ ↦ diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z))
      (atTop ⊓ 𝓟 {N : ℕ | Odd N}) (𝓝 0) := by
  have hR : 0 < R := hρ.trans hρR
  let κ := ρ / R
  have hκ0 : 0 < κ := div_pos hρ hR
  have hκ1 : κ < 1 := (div_lt_one hR).mpr hρR
  let B := boundarySupNorm ρ f
  have hB : 0 ≤ B := boundarySupNorm_nonneg ρ f
  let c := diskBoundaryFourierCoeff ρ f
  have hc_pos : Summable (fun k : ℕ ↦ ‖c (k : ℤ)‖) :=
    (summable_int_iff_summable_nat_and_neg.mp hc).1
  have hc_neg : Summable (fun k : ℕ ↦ ‖c (-(k : ℤ))‖) :=
    (summable_int_iff_summable_nat_and_neg.mp hc).2
  have htail_pos : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖c ((M + k : ℕ) : ℤ)‖) atTop (𝓝 0) := by
    have h0 := tendsto_sum_nat_add (fun k : ℕ ↦ ‖c (k : ℤ)‖)
    refine h0.congr fun M ↦ tsum_congr fun k ↦ ?_
    congr 2; omega
  have htail_neg : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ‖c (-((M + k : ℕ) : ℤ))‖) atTop (𝓝 0) := by
    have h0 := tendsto_sum_nat_add (fun k : ℕ ↦ ‖c (-(k : ℤ))‖)
    refine h0.congr fun M ↦ tsum_congr fun k ↦ ?_
    congr 2; omega
  have htail : Tendsto (fun M : ℕ ↦
      2 * (∑' k : ℕ, (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖))) atTop (𝓝 0) := by
    have hsum_eq : ∀ M : ℕ,
        2 * (∑' k : ℕ, (‖c ((M + k : ℕ) : ℤ)‖ + ‖c (-((M + k : ℕ) : ℤ))‖)) =
          2 * ((∑' k : ℕ, ‖c ((M + k : ℕ) : ℤ)‖) + (∑' k : ℕ, ‖c (-((M + k : ℕ) : ℤ))‖)) := by
      intro M
      have hp : Summable (fun k : ℕ ↦ ‖c ((M + k : ℕ) : ℤ)‖) :=
        ((summable_nat_add_iff M).mpr hc_pos).congr fun k ↦ by congr 2; omega
      have hn : Summable (fun k : ℕ ↦ ‖c (-((M + k : ℕ) : ℤ))‖) :=
        ((summable_nat_add_iff M).mpr hc_neg).congr fun k ↦ by congr 2; omega
      rw [hp.tsum_add hn]
    simp_rw [hsum_eq]
    simpa using (htail_pos.add htail_neg).const_mul 2
  have hdiv3 : Tendsto (fun N : ℕ ↦ N / 3) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨3 * b, fun n hn ↦ by omega⟩
  have hexp_lim : Tendsto (fun N : ℕ ↦ (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3)) atTop (𝓝 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).comp hdiv3).const_mul
      (4 * B / (κ⁻¹ ^ 2 - 1))
    rwa [mul_zero] at h0
  have hupper_lim : Tendsto (fun N : ℕ ↦
      (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3) +
        2 * (∑' k : ℕ, (‖c ((N / 3 + k : ℕ) : ℤ)‖ + ‖c (-((N / 3 + k : ℕ) : ℤ))‖)))
      (atTop ⊓ 𝓟 {N : ℕ | Odd N}) (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦
        (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3) +
          2 * (∑' k : ℕ, (‖c ((N / 3 + k : ℕ) : ℤ)‖ + ‖c (-((N / 3 + k : ℕ) : ℤ))‖)))
        (atTop ⊓ 𝓟 {N : ℕ | Odd N}) (𝓝 (0 + 0)) :=
      (hexp_lim.add (htail.comp hdiv3)).mono_left inf_le_left
    rwa [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun N ↦ diskSupNorm_nonneg ρ _) ?_
  have hev3 : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 {N : ℕ | Odd N}, 3 ≤ N :=
    (eventually_ge_atTop 3).filter_mono inf_le_left
  have hevodd : ∀ᶠ N : ℕ in atTop ⊓ 𝓟 {N : ℕ | Odd N}, Odd N :=
    (eventually_principal.mpr fun _ h ↦ h).filter_mono inf_le_right
  filter_upwards [hev3, hevodd] with N hN3 hNodd
  have hM : 1 ≤ N / 3 := by omega
  calc
    diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z)
      ≤ ∑' n : ℤ, ‖c n‖ * dsmModeError ρ R N n :=
        diskSupNorm_sub_dsmApprox_le_tsum hρ hρR hNodd hf hc hu_harm hu_cont hu_bdry
    _ ≤ (∑ k ∈ Finset.range (N / 3 - 1),
          (‖c (k + 1 : ℕ)‖ + ‖c (-((k + 1 : ℕ) : ℤ))‖) * dsmModeError ρ R N (k + 1 : ℕ)) +
        2 * (∑' k : ℕ, (‖c ((N / 3 + k : ℕ) : ℤ)‖ + ‖c (-((N / 3 + k : ℕ) : ℤ))‖)) :=
        tsum_modeError_le_split hρ hρR hNodd hc (N / 3) hM
    _ ≤ (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3) +
        2 * (∑' k : ℕ, (‖c ((N / 3 + k : ℕ) : ℤ)‖ + ‖c (-((N / 3 + k : ℕ) : ℤ))‖)) := by
        gcongr
        exact sum_modeError_head_le_of_bound hρ hρR hB hNodd hN3
          (fun n ↦ norm_diskBoundaryFourierCoeff_le_boundarySupNorm hρ hf n)

/-- **Theorem 1.3(iii) (`\label{thm:error_estimate}`, exponential decay)**: Suppose `0 < ρ < R`,
`f` is continuous on `Metric.sphere 0 ρ`, `u` solves the disk Dirichlet problem, and there exist
`a ∈ Set.Ioo (0 : ℝ) 1` and `C₀ > 0` such that `‖f_n‖ ≤ C₀ * a ^ |n|` for all `n : ℤ`. Then there
exists a constant `C > 0` independent of `N` such that for all odd `N ≥ 3`, setting `κ = ρ / R`:
`diskSupNorm ρ (u - u^{(N)}) ≤ C * (if κ^2 < a then a^(N/2) else if a = κ^2 then N * κ^N else κ^N)`.
-/
theorem diskSupNorm_sub_dsmApprox_le_exp {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f u : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ))
    {a C₀ : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hC₀ : 0 < C₀)
    (hcoeff : ∀ n : ℤ, ‖diskBoundaryFourierCoeff ρ f n‖ ≤ C₀ * a ^ n.natAbs) :
    ∃ C > 0, ∀ N : ℕ, Odd N → 3 ≤ N →
      let κ := ρ / R
      diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z) ≤
        C * if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
            else if a = κ ^ 2 then (N : ℝ) * κ ^ N
            else κ ^ N := by
  have hR : 0 < R := hρ.trans hρR
  let κ := ρ / R
  have hκ0 : 0 < κ := div_pos hρ hR
  have hκ1 : κ < 1 := (div_lt_one hR).mpr hρR
  have ha0 : 0 < a := ha.1
  have hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖) := by
    have hgeom : Summable (fun n : ℤ ↦ C₀ * a ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨(summable_geometric_of_lt_one ha.1.le ha.2).mul_left C₀, ?_⟩
      have hneg : (fun k : ℕ ↦ C₀ * a ^ (-(k : ℤ)).natAbs) =
          fun k : ℕ ↦ C₀ * a ^ k := by
        ext k; rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [hneg]
      exact (summable_geometric_of_lt_one ha.1.le ha.2).mul_left C₀
    exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcoeff
  let C_tail : ℝ := 4 * C₀ / (1 - a)
  let C_mid : ℝ := if κ ^ 2 < a then 4 * C₀ * κ⁻¹ / (a * κ⁻¹ ^ 2 - 1)
    else if a = κ ^ 2 then 4 * C₀
    else 4 * C₀ / (1 - a * κ⁻¹ ^ 2)
  refine ⟨C_mid + C_tail, ?_, fun N hN hN3 ↦ ?_⟩
  · have hC_tail_pos : 0 < C_tail := div_pos (by positivity) (sub_pos.mpr ha.2)
    have hC_mid_pos : 0 < C_mid := by
      dsimp only [C_mid]
      split_ifs with h1 h2
      · have hτ : 1 < a * κ⁻¹ ^ 2 := by
          have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ0
          rw [inv_pow, ← div_eq_mul_inv, one_lt_div hκ2_pos]
          exact h1
        exact div_pos (by positivity) (sub_pos.mpr hτ)
      · positivity
      · have hτ : a * κ⁻¹ ^ 2 < 1 := by
          have hlt : a < κ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
          have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ0
          rw [inv_pow, ← div_eq_mul_inv, div_lt_one hκ2_pos]
          exact hlt
        exact div_pos (by positivity) (sub_pos.mpr hτ)
    linarith
  · dsimp only
    let K := (N - 1) / 2
    have hN_eq : N = 2 * K + 1 := by rcases hN with ⟨k, rfl⟩; dsimp [K]; omega
    have hM1 : 1 ≤ K + 1 := by omega
    have ha_half_le : ∀ M : ℕ, (N : ℝ) / 2 ≤ (M : ℝ) → a ^ M ≤ a ^ ((N : ℝ) / 2) := by
      intro M hM
      rw [← Real.rpow_natCast a M]
      exact Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le hM
    have hrate_ge_half : a ^ ((N : ℝ) / 2) ≤
        if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
        else if a = κ ^ 2 then (N : ℝ) * κ ^ N
        else κ ^ N := by
      split_ifs with h1 h2
      · exact le_rfl
      · subst h2
        have hpow : (κ ^ 2) ^ ((N : ℝ) / 2) = κ ^ N := by
          rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ0.le]
          have : ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast]
        rw [hpow]
        have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        nlinarith [pow_nonneg hκ0.le N]
      · have hlt : a ≤ κ ^ 2 := le_of_not_gt h1
        calc
          a ^ ((N : ℝ) / 2) ≤ (κ ^ 2) ^ ((N : ℝ) / 2) :=
            Real.rpow_le_rpow ha.1.le hlt (by positivity)
          _ = κ ^ N := by
            rw [← Real.rpow_natCast κ 2, ← Real.rpow_mul hκ0.le]
            have : ((2 : ℕ) : ℝ) * ((N : ℝ) / 2) = (N : ℝ) := by push_cast; ring
            rw [this, Real.rpow_natCast]
    have hIII : 2 * (∑' k : ℕ,
        (‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
          ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖)) ≤
        C_tail * (if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
          else if a = κ ^ 2 then (N : ℝ) * κ ^ N
          else κ ^ N) := by
      have hgeom_tail : (∑' k : ℕ,
          (‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖)) ≤
          2 * C₀ * a ^ (K + 1) / (1 - a) := by
        have hsumm_g : Summable (fun k : ℕ ↦ 2 * C₀ * a ^ (K + 1) * a ^ k) :=
          (summable_geometric_of_lt_one ha.1.le ha.2).mul_left _
        have hle : (∑' k : ℕ,
            (‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
              ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖)) ≤
            ∑' k : ℕ, 2 * C₀ * a ^ (K + 1) * a ^ k := by
          refine hsumm_g.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) |>.tsum_le_tsum
            (fun k ↦ ?_) hsumm_g
          · have h1 := hcoeff ((K + 1 + k : ℕ) : ℤ)
            have h2 := hcoeff (-((K + 1 + k : ℕ) : ℤ))
            have hnat1 : (((K + 1 + k : ℕ) : ℤ)).natAbs = K + 1 + k := by omega
            have hnat2 : (-((K + 1 + k : ℕ) : ℤ)).natAbs = K + 1 + k := by omega
            rw [hnat1] at h1; rw [hnat2] at h2
            calc
              ‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
                  ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖
                ≤ C₀ * a ^ (K + 1 + k) + C₀ * a ^ (K + 1 + k) := add_le_add h1 h2
              _ = 2 * C₀ * a ^ (K + 1) * a ^ k := by rw [pow_add]; ring
          · have h1 := hcoeff ((K + 1 + k : ℕ) : ℤ)
            have h2 := hcoeff (-((K + 1 + k : ℕ) : ℤ))
            have hnat1 : (((K + 1 + k : ℕ) : ℤ)).natAbs = K + 1 + k := by omega
            have hnat2 : (-((K + 1 + k : ℕ) : ℤ)).natAbs = K + 1 + k := by omega
            rw [hnat1] at h1; rw [hnat2] at h2
            calc
              ‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
                  ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖
                ≤ C₀ * a ^ (K + 1 + k) + C₀ * a ^ (K + 1 + k) := add_le_add h1 h2
              _ = 2 * C₀ * a ^ (K + 1) * a ^ k := by rw [pow_add]; ring
        rw [tsum_mul_left, tsum_geometric_of_lt_one ha.1.le ha.2] at hle
        linarith [show 2 * C₀ * a ^ (K + 1) * (1 - a)⁻¹ = 2 * C₀ * a ^ (K + 1) / (1 - a) by ring]
      have hK_half : (N : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
        have : N ≤ 2 * (K + 1) := by omega
        have : (N : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hC_tail_nonneg : 0 ≤ C_tail := div_nonneg (by positivity) (sub_nonneg.mpr ha.2.le)
      calc
        2 * (∑' k : ℕ,
            (‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
              ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖))
          ≤ 2 * (2 * C₀ * a ^ (K + 1) / (1 - a)) := by linarith
        _ = C_tail * a ^ (K + 1) := by dsimp [C_tail]; ring
        _ ≤ C_tail * a ^ ((N : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (ha_half_le (K + 1) hK_half) hC_tail_nonneg
        _ ≤ C_tail * (if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
              else if a = κ ^ 2 then (N : ℝ) * κ ^ N
              else κ ^ N) :=
            mul_le_mul_of_nonneg_left hrate_ge_half hC_tail_nonneg
    have hII_base : (∑ k ∈ Finset.range K,
        (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
          ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
          dsmModeError ρ R N (k + 1 : ℕ)) ≤
        4 * C₀ * κ ^ N * ∑ k ∈ Finset.range K, (a * κ⁻¹ ^ 2) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : 1 ≤ k + 1 := by omega
      have hkN : 2 * (k + 1) + 1 ≤ N := by omega
      have h1 := hcoeff (k + 1 : ℕ)
      have h2 := hcoeff (-((k + 1 : ℕ) : ℤ))
      have hnat1 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      have hnat2 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [hnat1] at h1; rw [hnat2] at h2
      have hg := dsmModeError_le_two_mul_pow hρ hR hN hk1 hkN
      have hpow_nonneg : 0 ≤ κ ^ (N - 2 * (k + 1)) := pow_nonneg hκ0.le _
      have hpow_eq : a ^ (k + 1) * κ ^ (N - 2 * (k + 1)) =
          κ ^ N * (a * κ⁻¹ ^ 2) ^ (k + 1) := by
        have hle : 2 * (k + 1) ≤ N := by omega
        calc
          a ^ (k + 1) * κ ^ (N - 2 * (k + 1))
            = a ^ (k + 1) * (κ ^ N * (κ ^ (2 * (k + 1)))⁻¹) := by
              rw [pow_sub₀ κ hκ0.ne' hle]
          _ = κ ^ N * (a * κ⁻¹ ^ 2) ^ (k + 1) := by
              rw [mul_pow, pow_mul, inv_pow, ← pow_mul, mul_comm 2 (k + 1), pow_mul]
              ring
      calc
        (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
            dsmModeError ρ R N (k + 1 : ℕ)
          ≤ (C₀ * a ^ (k + 1) + C₀ * a ^ (k + 1)) * (2 * κ ^ (N - 2 * (k + 1))) :=
            mul_le_mul (add_le_add h1 h2) hg (dsmModeError_nonneg ρ R N _) (by positivity)
        _ = 4 * C₀ * (a ^ (k + 1) * κ ^ (N - 2 * (k + 1))) := by ring
        _ = 4 * C₀ * κ ^ N * (a * κ⁻¹ ^ 2) ^ (k + 1) := by rw [hpow_eq]; ring
    have hII : (∑ k ∈ Finset.range K,
        (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
          ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
          dsmModeError ρ R N (k + 1 : ℕ)) ≤
        C_mid * (if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
          else if a = κ ^ 2 then (N : ℝ) * κ ^ N
          else κ ^ N) := by
      let τ := a * κ⁻¹ ^ 2
      have hτ0 : 0 < τ := mul_pos ha.1 (sq_pos_of_pos (inv_pos.mpr hκ0))
      by_cases h1 : κ ^ 2 < a
      · have hτ1 : 1 < τ := by
          have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ0
          dsimp [τ]; rw [inv_pow, ← div_eq_mul_inv, one_lt_div hκ2_pos]; exact h1
        have hgeom_sum : (∑ k ∈ Finset.range K, τ ^ (k + 1)) ≤ τ ^ (K + 1) / (τ - 1) := by
          have hs : (∑ k ∈ Finset.range K, τ ^ (k + 1)) = τ * ∑ k ∈ Finset.range K, τ ^ k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ pow_succ' τ k
          rw [hs, geom_sum_eq hτ1.ne', mul_div_assoc',
            div_le_div_iff_of_pos_right (sub_pos.mpr hτ1)]
          calc
            τ * (τ ^ K - 1) = τ ^ (K + 1) - τ := by rw [pow_succ']; ring
            _ ≤ τ ^ (K + 1) := by linarith
        have hκ_cancel : κ ^ N * τ ^ (K + 1) = κ⁻¹ * a ^ (K + 1) := by
          have hN2K : N + 1 = 2 * (K + 1) := by omega
          calc
            κ ^ N * (a * κ⁻¹ ^ 2) ^ (K + 1)
              = a ^ (K + 1) * (κ ^ N * (κ ^ (2 * (K + 1)))⁻¹) := by
                rw [mul_pow, ← pow_mul, mul_comm 2 (K + 1), inv_pow]; ring
            _ = a ^ (K + 1) * (κ ^ N * (κ ^ (N + 1))⁻¹) := by rw [hN2K]
            _ = a ^ (K + 1) * (κ ^ N * ((κ ^ N)⁻¹ * κ⁻¹)) := by rw [pow_succ κ N, mul_inv]
            _ = κ⁻¹ * a ^ (K + 1) := by
                calc
                  a ^ (K + 1) * (κ ^ N * ((κ ^ N)⁻¹ * κ⁻¹))
                    = a ^ (K + 1) * κ⁻¹ * (κ ^ N * (κ ^ N)⁻¹) := by ring
                  _ = κ⁻¹ * a ^ (K + 1) := by
                      rw [mul_inv_cancel₀ (pow_ne_zero N hκ0.ne'), mul_one, mul_comm]
        have hK_half : (N : ℝ) / 2 ≤ ((K + 1 : ℕ) : ℝ) := by
          have : N ≤ 2 * (K + 1) := by omega
          have : (N : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        simp only [C_mid, h1, ↓reduceIte]
        calc
          (∑ k ∈ Finset.range K,
              (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
                ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
                dsmModeError ρ R N (k + 1 : ℕ))
            ≤ 4 * C₀ * κ ^ N * ∑ k ∈ Finset.range K, τ ^ (k + 1) := hII_base
          _ ≤ 4 * C₀ * κ ^ N * (τ ^ (K + 1) / (τ - 1)) :=
              mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg (by positivity) (pow_nonneg hκ0.le N))
          _ = (4 * C₀ / (τ - 1)) * (κ ^ N * τ ^ (K + 1)) := by ring
          _ = (4 * C₀ * κ⁻¹ / (τ - 1)) * a ^ (K + 1) := by rw [hκ_cancel]; ring
          _ ≤ (4 * C₀ * κ⁻¹ / (τ - 1)) * a ^ ((N : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (ha_half_le (K + 1) hK_half)
                (div_nonneg (by positivity) (sub_nonneg.mpr hτ1.le))
      · by_cases h2 : a = κ ^ 2
        · have hτ_eq : τ = 1 := by
            dsimp [τ]; rw [h2, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hκ0.ne')]
          simp only [C_mid, h2, lt_irrefl, ↓reduceIte]
          have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show K ≤ N by omega)
          have h1_sum : (∑ k ∈ Finset.range K, (a * κ⁻¹ ^ 2) ^ (k + 1)) = (K : ℝ) := by
            have : ∀ k ∈ Finset.range K, (a * κ⁻¹ ^ 2) ^ (k + 1) = (1 : ℝ) := by
              intro k _; change τ ^ (k + 1) = 1; rw [hτ_eq, one_pow]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one]
          calc
            (∑ k ∈ Finset.range K,
                (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
                  ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
                  dsmModeError ρ R N (k + 1 : ℕ))
              ≤ 4 * C₀ * κ ^ N * ∑ k ∈ Finset.range K, (a * κ⁻¹ ^ 2) ^ (k + 1) := hII_base
            _ = 4 * C₀ * (K : ℝ) * κ ^ N := by rw [h1_sum]; ring
            _ ≤ 4 * C₀ * ((N : ℝ) * κ ^ N) := by
                have hle4 : 4 * C₀ * (K : ℝ) ≤ 4 * C₀ * (N : ℝ) :=
                  mul_le_mul_of_nonneg_left hKN (by positivity)
                calc
                  4 * C₀ * (K : ℝ) * κ ^ N ≤ (4 * C₀ * (N : ℝ)) * κ ^ N :=
                    mul_le_mul_of_nonneg_right hle4 (pow_nonneg hκ0.le N)
                  _ = 4 * C₀ * ((N : ℝ) * κ ^ N) := by ring
        · have hτ1 : τ < 1 := by
            have hlt : a < κ ^ 2 := lt_of_le_of_ne (not_lt.mp h1) h2
            have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ0
            dsimp [τ]; rw [inv_pow, ← div_eq_mul_inv, div_lt_one hκ2_pos]; exact hlt
          have hgeom_sum : (∑ k ∈ Finset.range K, τ ^ (k + 1)) ≤ (1 - τ)⁻¹ := by
            have hs : (∑ k ∈ Finset.range K, τ ^ (k + 1)) = τ * ∑ k ∈ Finset.range K, τ ^ k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ pow_succ' τ k
            rw [hs, geom_sum_eq hτ1.ne, mul_div_assoc', ← neg_div_neg_eq, neg_sub, ← one_div,
              div_le_div_iff_of_pos_right (sub_pos.mpr hτ1)]
            have hτK_nonneg : 0 ≤ τ ^ K := pow_nonneg hτ0.le K
            nlinarith
          simp only [C_mid, h1, h2, ↓reduceIte]
          calc
            (∑ k ∈ Finset.range K,
                (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
                  ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
                  dsmModeError ρ R N (k + 1 : ℕ))
              ≤ 4 * C₀ * κ ^ N * ∑ k ∈ Finset.range K, τ ^ (k + 1) := hII_base
            _ ≤ 4 * C₀ * κ ^ N * (1 - τ)⁻¹ :=
                mul_le_mul_of_nonneg_left hgeom_sum
                  (mul_nonneg (by positivity) (pow_nonneg hκ0.le N))
            _ = (4 * C₀ / (1 - τ)) * κ ^ N := by ring
    calc
      diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z)
        ≤ ∑' n : ℤ, ‖diskBoundaryFourierCoeff ρ f n‖ * dsmModeError ρ R N n :=
          diskSupNorm_sub_dsmApprox_le_tsum hρ hρR hN hf hc hu_harm hu_cont hu_bdry
      _ ≤ (∑ k ∈ Finset.range K,
            (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
              ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
              dsmModeError ρ R N (k + 1 : ℕ)) +
          2 * (∑' k : ℕ,
            (‖diskBoundaryFourierCoeff ρ f ((K + 1 + k : ℕ) : ℤ)‖ +
              ‖diskBoundaryFourierCoeff ρ f (-((K + 1 + k : ℕ) : ℤ))‖)) := by
          simpa [K, show (K + 1) - 1 = K by omega] using
            tsum_modeError_le_split hρ hρR hN hc (K + 1) hM1
      _ ≤ (C_mid + C_tail) * (if κ ^ 2 < a then a ^ ((N : ℝ) / 2)
            else if a = κ ^ 2 then (N : ℝ) * κ ^ N
            else κ ^ N) := by
          linarith [add_le_add hII hIII]

/-- **Theorem 1.3(ii) (`\label{thm:error_estimate}`, algebraic decay)**: Suppose `0 < ρ < R`,
`f` is continuous on `Metric.sphere 0 ρ`, `u` solves the disk Dirichlet problem, and there exist
`1 < α` and `C₀ > 0` such that `‖f_n‖ ≤ C₀ * (|n| : ℝ) ^ (-α)` for all nonzero `n : ℤ`. Then
there exists `C > 0` independent of `N` such that for all odd `N ≥ 3`,
`diskSupNorm ρ (u - u^{(N)}) ≤ C * (N : ℝ) ^ (-α + 1)`. -/
theorem diskSupNorm_sub_dsmApprox_le_rpow {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f u : ℂ → ℝ} (hf : ContinuousOn f (Metric.sphere 0 ρ))
    (hu_harm : HarmonicOnNhd u (Metric.ball 0 ρ))
    (hu_cont : ContinuousOn u (Metric.closedBall 0 ρ))
    (hu_bdry : Set.EqOn u f (Metric.sphere 0 ρ))
    {α C₀ : ℝ} (hα : 1 < α) (hC₀ : 0 < C₀)
    (hcoeff : ∀ n : ℤ, n ≠ 0 → ‖diskBoundaryFourierCoeff ρ f n‖ ≤ C₀ * (n.natAbs : ℝ) ^ (-α)) :
    ∃ C > 0, ∀ N : ℕ, Odd N → 3 ≤ N →
      diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z) ≤
        C * (N : ℝ) ^ (-α + 1) := by
  have hR : 0 < R := hρ.trans hρR
  let κ := ρ / R
  have hκ0 : 0 < κ := div_pos hρ hR
  have hκ1 : κ < 1 := (div_lt_one hR).mpr hρR
  have hp_summ : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-α)) := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ α)⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hα
    refine ((summable_nat_add_iff 1).mpr h1).congr fun k ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  have hc : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff ρ f n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_nat_add_iff 1).mp ?_, (summable_nat_add_iff 1).mp ?_⟩
    · refine (hp_summ.mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h1 := hcoeff ((k + 1 : ℕ) : ℤ) hne
      have hnat : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [hnat] at h1
      exact h1
    · refine (hp_summ.mul_left C₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      have hne : (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      have h1 := hcoeff (-((k + 1 : ℕ) : ℤ)) hne
      have hnat : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [hnat] at h1
      exact h1
  -- Exponential `κ ^ (N / 3)` is bounded by `C_exp * (N : ℝ) ^ (-α + 1)` for all `N ≥ 3`.
  have hexp_dom : ∃ C_exp > 0, ∀ N : ℕ, 3 ≤ N → κ ^ (N / 3) ≤ C_exp * (N : ℝ) ^ (-α + 1) := by
    have hlog_neg : Real.log κ / 3 < 0 := div_neg_of_neg_of_pos (Real.log_neg hκ0 hκ1) (by norm_num)
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (α - 1) * Real.exp ((Real.log κ / 3) * x))
        atTop (𝓝 0) := by
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        (α - 1) (-(Real.log κ / 3)) (neg_pos.mpr hlog_neg)
      refine h0.congr fun x ↦ ?_
      ring_nf
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨X₀, hX₀⟩ := hlim 1 zero_lt_one
    let N₀ : ℕ := max 3 (Nat.ceil X₀ + 1)
    let S : Finset ℕ := Finset.Icc 3 N₀
    let M_fin : ℝ := S.sup' ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 3 _⟩⟩
      (fun n : ℕ ↦ κ ^ (n / 3) * (n : ℝ) ^ (α - 1))
    refine ⟨max 1 (max (M_fin + 1) κ⁻¹), by positivity, fun N hN3 ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN_rpow_pos : 0 < (N : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos hN_pos _
    have hrpow_inv : ((N : ℝ) ^ (α - 1))⁻¹ = (N : ℝ) ^ (-α + 1) := by
      rw [← Real.rpow_neg hN_pos.le]; ring_nf
    rw [← hrpow_inv, le_mul_inv_iff₀ hN_rpow_pos]
    by_cases hN_le : N ≤ N₀
    · have hmem : N ∈ S := Finset.mem_Icc.mpr ⟨hN3, hN_le⟩
      calc
        κ ^ (N / 3) * (N : ℝ) ^ (α - 1)
          ≤ S.sup' ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 3 _⟩⟩
              (fun n : ℕ ↦ κ ^ (n / 3) * (n : ℝ) ^ (α - 1)) :=
            Finset.le_sup' (fun n : ℕ ↦ κ ^ (n / 3) * (n : ℝ) ^ (α - 1)) hmem
        _ = M_fin := rfl
        _ ≤ max 1 (max (M_fin + 1) κ⁻¹) :=
            le_trans (by linarith) (le_max_of_le_right (le_max_left _ _))
    · have hX : X₀ ≤ (N : ℝ) := by
        have : Nat.ceil X₀ + 1 ≤ N := le_trans (le_max_right 3 _) (le_of_not_ge hN_le)
        exact le_trans (Nat.le_ceil X₀) (by exact_mod_cast (show Nat.ceil X₀ ≤ N by omega))
      have h1 := hX₀ (N : ℝ) hX
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hN_rpow_pos.le (Real.exp_nonneg _))] at h1
      have hκ_exp : κ ^ (N / 3) ≤ κ⁻¹ * Real.exp ((Real.log κ / 3) * (N : ℝ)) := by
        have hsub : (N : ℝ) / 3 - 1 ≤ ((N / 3 : ℕ) : ℝ) := by
          have : N ≤ 3 * (N / 3) + 2 := by omega
          have : (N : ℝ) ≤ 3 * ((N / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast this
          linarith
        calc
          κ ^ (N / 3) = Real.exp (Real.log κ * ((N / 3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hκ0]
          _ ≤ Real.exp (Real.log κ * ((N : ℝ) / 3 - 1)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonpos_left hsub (Real.log_neg hκ0 hκ1).le
          _ = Real.exp (-Real.log κ) * Real.exp ((Real.log κ / 3) * (N : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          _ = κ⁻¹ * Real.exp ((Real.log κ / 3) * (N : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log hκ0]
      calc
        κ ^ (N / 3) * (N : ℝ) ^ (α - 1)
          ≤ κ⁻¹ * ((N : ℝ) ^ (α - 1) * Real.exp ((Real.log κ / 3) * (N : ℝ))) := by
            nlinarith
        _ ≤ κ⁻¹ * 1 := mul_le_mul_of_nonneg_left h1.le (inv_nonneg.mpr hκ0.le)
        _ ≤ max 1 (max (M_fin + 1) κ⁻¹) := by
            rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
  rcases hexp_dom with ⟨C_exp, hC_exp, hC_exp_bound⟩
  -- Tail of `p`-series bound `∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α) ≤ (1 + (α - 1)⁻¹) * M ^ (-α + 1)`
  -- for any `1 ≤ M`.
  have hp_tail_bound : ∀ M : ℕ, 1 ≤ M →
      (∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α)) ≤ (1 + (α - 1)⁻¹) * (M : ℝ) ^ (-α + 1) := by
    intro M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hsumm_M : Summable (fun k : ℕ ↦ ((M + k : ℕ) : ℝ) ^ (-α)) := by
      have h := (summable_nat_add_iff (M - 1)).mpr hp_summ
      refine h.congr fun k ↦ ?_
      have heq : k + (M - 1) + 1 = M + k := by omega
      simp [heq]
    have hstep : ∀ k : ℕ,
        ((M + k + 1 : ℕ) : ℝ) ^ (-α) ≤
          ∫ x in ((M + k : ℕ) : ℝ)..((M + k + 1 : ℕ) : ℝ), x ^ (-α) := by
      intro k
      have hab : ((M + k : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show M + k ≤ M + k + 1 by omega)
      have hpos_left : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < M + k by omega)
      have hcont_int : ContinuousOn (fun x : ℝ ↦ x ^ (-α))
          (Set.uIcc ((M + k : ℕ) : ℝ) ((M + k + 1 : ℕ) : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
        rw [Set.uIcc_of_le hab] at hx
        linarith [hx.1]
      have hle_on : ∀ x ∈ Set.Icc ((M + k : ℕ) : ℝ) ((M + k + 1 : ℕ) : ℝ),
          ((M + k + 1 : ℕ) : ℝ) ^ (-α) ≤ x ^ (-α) := by
        intro x hx
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos_left hx.1) hx.2 (by linarith)
      have hint := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const (μ := MeasureTheory.volume)) hcont_int.intervalIntegrable hle_on
      simpa using hint
    have hpartial : ∀ K : ℕ,
        (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℝ) ^ (-α)) ≤
          (α - 1)⁻¹ * (M : ℝ) ^ (-α + 1) := by
      intro K
      have hsum_int : (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℝ) ^ (-α)) ≤
          ∫ x in (M : ℝ)..((M + K : ℕ) : ℝ), x ^ (-α) := by
        induction K with
        | zero => simp
        | succ K' ih =>
          rw [Finset.sum_range_succ]
          have hab : (M : ℝ) ≤ ((M + (K' + 1) : ℕ) : ℝ) := by
            exact_mod_cast (show M ≤ M + (K' + 1) by omega)
          have hcont_big : ContinuousOn (fun x : ℝ ↦ x ^ (-α))
              (Set.uIcc (M : ℝ) ((M + (K' + 1) : ℕ) : ℝ)) := by
            refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
            rw [Set.uIcc_of_le hab] at hx
            linarith [hx.1]
          have hmem_mid : ((M + K' : ℕ) : ℝ) ∈ Set.uIcc (M : ℝ) ((M + (K' + 1) : ℕ) : ℝ) := by
            rw [Set.uIcc_of_le hab, Set.mem_Icc]
            exact ⟨by exact_mod_cast (show M ≤ M + K' by omega),
              by exact_mod_cast (show M + K' ≤ M + (K' + 1) by omega)⟩
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := MeasureTheory.volume)
            (hcont_big.mono (Set.uIcc_subset_uIcc_left hmem_mid)).intervalIntegrable
            (hcont_big.mono (Set.uIcc_subset_uIcc_right hmem_mid)).intervalIntegrable
          have heq_idx : M + (K' + 1) = M + K' + 1 := by omega
          rw [heq_idx] at hadd ⊢
          rw [← hadd]
          exact add_le_add ih (hstep K')
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (M : ℝ) ((M + K : ℕ) : ℝ) := by
        have hab : (M : ℝ) ≤ ((M + K : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M + K by omega)
        rw [Set.uIcc_of_le hab, Set.mem_Icc]
        rintro ⟨h1, _⟩; linarith
      rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)] at hsum_int
      have hMK_pos : 0 ≤ ((M + K : ℕ) : ℝ) ^ (-α + 1) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hneg_inv : (-α + 1)⁻¹ = -(α - 1)⁻¹ := by
        rw [← inv_neg]
        congr 1
        ring
      calc
        (∑ k ∈ Finset.range K, ((M + k + 1 : ℕ) : ℝ) ^ (-α))
          ≤ (((M + K : ℕ) : ℝ) ^ (-α + 1) - (M : ℝ) ^ (-α + 1)) / (-α + 1) := hsum_int
        _ = (M : ℝ) ^ (-α + 1) / (α - 1) -
              ((M + K : ℕ) : ℝ) ^ (-α + 1) * (α - 1)⁻¹ := by
            rw [div_eq_mul_inv, div_eq_mul_inv, hneg_inv]
            ring
        _ ≤ (M : ℝ) ^ (-α + 1) / (α - 1) :=
            sub_le_self _ (mul_nonneg hMK_pos (inv_nonneg.mpr (sub_nonneg.mpr hα.le)))
        _ = (α - 1)⁻¹ * (M : ℝ) ^ (-α + 1) := by ring
    have hshift : (∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α)) =
        (M : ℝ) ^ (-α) + ∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ (-α) := by
      rw [hsumm_M.tsum_eq_zero_add]
      simp [add_assoc]
    have htsum_tail : (∑' k : ℕ, ((M + k + 1 : ℕ) : ℝ) ^ (-α)) ≤
        (α - 1)⁻¹ * (M : ℝ) ^ (-α + 1) :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hpartial
    have hM_first : (M : ℝ) ^ (-α) ≤ (M : ℝ) ^ (-α + 1) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    linarith
  let B := boundarySupNorm ρ f
  have hB : 0 ≤ B := boundarySupNorm_nonneg ρ f
  let C_mid := 4 * B / (κ⁻¹ ^ 2 - 1) * C_exp
  let C_tail := 4 * C₀ * (1 + (α - 1)⁻¹) * (6 : ℝ) ^ (α - 1)
  have hκ_inv : 1 < κ⁻¹ := one_lt_inv₀ hκ0 |>.mpr hκ1
  have hκ_inv2 : 1 < κ⁻¹ ^ 2 := one_lt_pow₀ hκ_inv (by norm_num)
  have hC_mid_nonneg : 0 ≤ C_mid :=
    mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hκ_inv2.le)) hC_exp.le
  have hC_tail_nonneg : 0 ≤ C_tail := by
    dsimp [C_tail]
    have : 0 ≤ (α - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.le)
    positivity
  refine ⟨C_mid + C_tail + 1, by linarith, fun N hN hN3 ↦ ?_⟩
  have hM1 : 1 ≤ N / 3 := by omega
  have hM_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N / 3 by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hII : (∑ k ∈ Finset.range (N / 3 - 1),
      (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
        ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
        dsmModeError ρ R N (k + 1 : ℕ)) ≤
      C_mid * (N : ℝ) ^ (-α + 1) := by
    calc
      (∑ k ∈ Finset.range (N / 3 - 1),
          (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
            dsmModeError ρ R N (k + 1 : ℕ))
        ≤ (4 * B / (κ⁻¹ ^ 2 - 1)) * κ ^ (N / 3) :=
          sum_modeError_head_le_of_bound hρ hρR hB hN hN3
            (fun n ↦ norm_diskBoundaryFourierCoeff_le_boundarySupNorm hρ hf n)
      _ ≤ (4 * B / (κ⁻¹ ^ 2 - 1)) * (C_exp * (N : ℝ) ^ (-α + 1)) :=
          mul_le_mul_of_nonneg_left (hC_exp_bound N hN3)
            (div_nonneg (by positivity) (sub_nonneg.mpr hκ_inv2.le))
      _ = C_mid * (N : ℝ) ^ (-α + 1) := by dsimp [C_mid]; ring
  have hIII : 2 * (∑' k : ℕ,
      (‖diskBoundaryFourierCoeff ρ f ((N / 3 + k : ℕ) : ℤ)‖ +
        ‖diskBoundaryFourierCoeff ρ f (-((N / 3 + k : ℕ) : ℤ))‖)) ≤
      C_tail * (N : ℝ) ^ (-α + 1) := by
    have hsumm_p : Summable (fun k : ℕ ↦ 2 * C₀ * ((N / 3 + k : ℕ) : ℝ) ^ (-α)) := by
      have h := (summable_nat_add_iff (N / 3 - 1)).mpr hp_summ
      refine (h.mul_left (2 * C₀)).congr fun k ↦ ?_
      have heq : k + (N / 3 - 1) + 1 = N / 3 + k := by omega
      simp [heq]
    have hcoeff_tsum : (∑' k : ℕ,
        (‖diskBoundaryFourierCoeff ρ f ((N / 3 + k : ℕ) : ℤ)‖ +
          ‖diskBoundaryFourierCoeff ρ f (-((N / 3 + k : ℕ) : ℤ))‖)) ≤
        2 * C₀ * ∑' k : ℕ, ((N / 3 + k : ℕ) : ℝ) ^ (-α) := by
      rw [← tsum_mul_left]
      refine hsumm_p.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) |>.tsum_le_tsum
        (fun k ↦ ?_) hsumm_p
      · have hne1 : ((N / 3 + k : ℕ) : ℤ) ≠ 0 := by omega
        have hne2 : (-((N / 3 + k : ℕ) : ℤ)) ≠ 0 := by omega
        have h1 := hcoeff ((N / 3 + k : ℕ) : ℤ) hne1
        have h2 := hcoeff (-((N / 3 + k : ℕ) : ℤ)) hne2
        have hnat1 : (((N / 3 + k : ℕ) : ℤ)).natAbs = N / 3 + k := by omega
        have hnat2 : (-((N / 3 + k : ℕ) : ℤ)).natAbs = N / 3 + k := by omega
        rw [hnat1] at h1; rw [hnat2] at h2
        linarith
      · have hne1 : ((N / 3 + k : ℕ) : ℤ) ≠ 0 := by omega
        have hne2 : (-((N / 3 + k : ℕ) : ℤ)) ≠ 0 := by omega
        have h1 := hcoeff ((N / 3 + k : ℕ) : ℤ) hne1
        have h2 := hcoeff (-((N / 3 + k : ℕ) : ℤ)) hne2
        have hnat1 : (((N / 3 + k : ℕ) : ℤ)).natAbs = N / 3 + k := by omega
        have hnat2 : (-((N / 3 + k : ℕ) : ℤ)).natAbs = N / 3 + k := by omega
        rw [hnat1] at h1; rw [hnat2] at h2
        linarith
    have hM_cmp : ((N / 3 : ℕ) : ℝ) ^ (-α + 1) ≤ (6 : ℝ) ^ (α - 1) * (N : ℝ) ^ (-α + 1) := by
      have hN_le_6M : (N : ℝ) ≤ 6 * ((N / 3 : ℕ) : ℝ) := by
        have : N ≤ 6 * (N / 3) := by omega
        exact_mod_cast this
      calc
        ((N / 3 : ℕ) : ℝ) ^ (-α + 1)
          = (((N / 3 : ℕ) : ℝ) ^ (α - 1))⁻¹ := by
            rw [← Real.rpow_neg hM_pos.le]; ring_nf
        _ ≤ (((N : ℝ) / 6) ^ (α - 1))⁻¹ := by
            refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ = (6 : ℝ) ^ (α - 1) * (N : ℝ) ^ (-α + 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (by positivity), mul_inv,
              ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg (by positivity)]
            have h6 : ((6 : ℝ)⁻¹) ^ (-(α - 1)) = (6 : ℝ) ^ (α - 1) := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
            rw [h6]
            ring_nf
    calc
      2 * (∑' k : ℕ,
          (‖diskBoundaryFourierCoeff ρ f ((N / 3 + k : ℕ) : ℤ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((N / 3 + k : ℕ) : ℤ))‖))
        ≤ 4 * C₀ * ∑' k : ℕ, ((N / 3 + k : ℕ) : ℝ) ^ (-α) := by linarith
      _ ≤ 4 * C₀ * ((1 + (α - 1)⁻¹) * ((N / 3 : ℕ) : ℝ) ^ (-α + 1)) :=
          mul_le_mul_of_nonneg_left (hp_tail_bound (N / 3) hM1) (by positivity)
      _ ≤ 4 * C₀ * ((1 + (α - 1)⁻¹) * ((6 : ℝ) ^ (α - 1) * (N : ℝ) ^ (-α + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hM_cmp (by positivity)) (by positivity)
      _ = C_tail * (N : ℝ) ^ (-α + 1) := by dsimp [C_tail]; ring
  have hN_rpow_nonneg : 0 ≤ (N : ℝ) ^ (-α + 1) := Real.rpow_nonneg hN_pos.le _
  calc
    diskSupNorm ρ (fun z ↦ u z - dsmApprox ρ R N (dsmCollocCoeffs ρ R N f) z)
      ≤ ∑' n : ℤ, ‖diskBoundaryFourierCoeff ρ f n‖ * dsmModeError ρ R N n :=
        diskSupNorm_sub_dsmApprox_le_tsum hρ hρR hN hf hc hu_harm hu_cont hu_bdry
    _ ≤ (∑ k ∈ Finset.range (N / 3 - 1),
          (‖diskBoundaryFourierCoeff ρ f (k + 1 : ℕ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((k + 1 : ℕ) : ℤ))‖) *
            dsmModeError ρ R N (k + 1 : ℕ)) +
        2 * (∑' k : ℕ,
          (‖diskBoundaryFourierCoeff ρ f ((N / 3 + k : ℕ) : ℤ)‖ +
            ‖diskBoundaryFourierCoeff ρ f (-((N / 3 + k : ℕ) : ℤ))‖)) :=
        tsum_modeError_le_split hρ hρR hN hc (N / 3) hM1
    _ ≤ (C_mid + C_tail + 1) * (N : ℝ) ^ (-α + 1) := by
        linarith [add_le_add hII hIII]

/-! ### 5. Intended-domain benchmark instantiation (Section 5.1) -/

/-- Boundary data `f(x, y) = x^2 y^3` on the unit disk `Metric.ball (0 : ℂ) 1` from Section 5.1
of `arXiv:2408.00212`. -/
def diskBenchmarkBoundary (z : ℂ) : ℝ :=
  z.re ^ 2 * z.im ^ 3

/-- Definitional formula for `diskBenchmarkBoundary`. -/
theorem diskBenchmarkBoundary_def (z : ℂ) :
    diskBenchmarkBoundary z = z.re ^ 2 * z.im ^ 3 :=
  rfl

/-- `diskBenchmarkBoundary` is continuous on `Metric.sphere (0 : ℂ) 1`. -/
theorem continuousOn_diskBenchmarkBoundary :
    ContinuousOn diskBenchmarkBoundary (Metric.sphere (0 : ℂ) 1) := by
  have hcont : Continuous diskBenchmarkBoundary := by
    unfold diskBenchmarkBoundary
    fun_prop
  exact hcont.continuousOn

private lemma diskBenchmarkBoundary_trig_poly (θ : ℝ) :
    (circleBoundaryMap 1 diskBenchmarkBoundary (θ : AddCircle (2 * Real.pi)) : ℂ) =
      (Complex.I / 32) * (Complex.exp (Complex.I * 5 * θ) - Complex.exp (Complex.I * (-5) * θ)) -
      (Complex.I / 32) * (Complex.exp (Complex.I * 3 * θ) - Complex.exp (Complex.I * (-3) * θ)) -
      (Complex.I / 16) *
        (Complex.exp (Complex.I * 1 * θ) - Complex.exp (Complex.I * (-1) * θ)) := by
  rw [circleBoundaryMap_coe, diskBenchmarkBoundary_def, Complex.ofReal_one, one_mul]
  have hre : ((Complex.exp (Complex.I * θ)).re : ℂ) =
      (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) / 2 := by
    have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I]
    have h2 : Complex.exp (-(Complex.I * θ)) = Complex.cos θ - Complex.sin θ * Complex.I := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h1, h2]
    simp [Complex.add_re, Complex.mul_re]
  have him : ((Complex.exp (Complex.I * θ)).im : ℂ) =
      (Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ))) / (2 * Complex.I) := by
    have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I]
    have h2 : Complex.exp (-(Complex.I * θ)) = Complex.cos θ - Complex.sin θ * Complex.I := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [h1, h2]
    simp [Complex.add_im, Complex.mul_im]
    field_simp [Complex.I_ne_zero]
    ring
  push_cast
  rw [hre, him]
  set e := Complex.exp (Complex.I * θ)
  set em := Complex.exp (-(Complex.I * θ))
  have heem : e * em = 1 := by
    dsimp [e, em]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hp5 : Complex.exp (Complex.I * 5 * θ) = e ^ 5 := by
    dsimp [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm5 : Complex.exp (Complex.I * (-5) * θ) = em ^ 5 := by
    dsimp [em]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp3 : Complex.exp (Complex.I * 3 * θ) = e ^ 3 := by
    dsimp [e]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm3 : Complex.exp (Complex.I * (-3) * θ) = em ^ 3 := by
    dsimp [em]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp1 : Complex.exp (Complex.I * 1 * θ) = e := by
    dsimp [e]; congr 1; ring
  have hm1 : Complex.exp (Complex.I * (-1) * θ) = em := by
    dsimp [em]; congr 1; ring
  rw [hp5, hm5, hp3, hm3, hp1, hm1]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2I3 : (2 * Complex.I) ^ 3 = -8 * Complex.I := by
    calc
      (2 * Complex.I) ^ 3 = 8 * (Complex.I ^ 2 * Complex.I) := by ring
      _ = -8 * Complex.I := by rw [hI2]; ring
  rw [div_pow, div_pow, h2I3]
  field_simp [Complex.I_ne_zero]
  rw [hI2]
  linear_combination
    512 * (e ^ 3 + 2 * e * (e * em + 1) - 2 * em * (e * em + 1) - em ^ 3) * heem

/-- All boundary Fourier coefficients `diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n` vanish
for `5 < n.natAbs`. -/
theorem diskBoundaryFourierCoeff_diskBenchmarkBoundary_eq_zero {n : ℤ} (hn : 5 < n.natAbs) :
    diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n = 0 := by
  have horth : ∀ k : ℤ, k ≠ n →
      fourierCoeff (T := 2 * Real.pi) (@fourier (2 * Real.pi) k) n = 0 := by
    intro k hkn
    rw [fourierCoeff_fourier, Pi.single_eq_of_ne hkn.symm]
  let g : AddCircle (2 * Real.pi) → ℂ :=
    (Complex.I / 32) • (@fourier (2 * Real.pi) 5 - @fourier (2 * Real.pi) (-5)) -
    (Complex.I / 32) • (@fourier (2 * Real.pi) 3 - @fourier (2 * Real.pi) (-3)) -
    (Complex.I / 16) • (@fourier (2 * Real.pi) 1 - @fourier (2 * Real.pi) (-1))
  have heq_fun : (fun θ : AddCircle (2 * Real.pi) ↦
      (circleBoundaryMap 1 diskBenchmarkBoundary θ : ℂ)) = g := by
    ext θ
    induction θ using QuotientAddGroup.induction_on with
    | H t =>
      rw [diskBenchmarkBoundary_trig_poly]
      have hfour : ∀ k : ℤ, @fourier (2 * Real.pi) k (t : AddCircle (2 * Real.pi)) =
          Complex.exp (Complex.I * k * t) := by
        intro k
        rw [_root_.fourier_coe_apply]
        congr 1
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
        push_cast; field_simp [h2pi]
      simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfour]
      push_cast; rfl
  have hint : ∀ k : ℤ, Integrable (fun θ : AddCircle (2 * Real.pi) ↦
      @fourier (2 * Real.pi) (-n) θ • @fourier (2 * Real.pi) k θ) AddCircle.haarAddCircle := by
    intro k
    exact integrableOn_univ.mp
      (((fourier (-n)).continuous.smul (fourier k).continuous).continuousOn.integrableOn_compact
        isCompact_univ)
  have hint_term : ∀ (c : ℂ) (k : ℤ),
      Integrable (fun t : AddCircle (2 * Real.pi) ↦
        c • (@fourier (2 * Real.pi) (-n) t • @fourier (2 * Real.pi) k t))
      AddCircle.haarAddCircle :=
    fun c k ↦ (hint k).smul c
  let p : ℂ → ℤ → ℤ → AddCircle (2 * Real.pi) → ℂ := fun c k₁ k₂ t ↦
    c • (@fourier (2 * Real.pi) (-n) t • @fourier (2 * Real.pi) k₁ t) -
    c • (@fourier (2 * Real.pi) (-n) t • @fourier (2 * Real.pi) k₂ t)
  have hint_pair : ∀ (c : ℂ) (k₁ k₂ : ℤ), Integrable (p c k₁ k₂) AddCircle.haarAddCircle :=
    fun c k₁ k₂ ↦ (hint_term c k₁).sub (hint_term c k₂)
  have heval_pair : ∀ (c : ℂ) (k₁ k₂ : ℤ),
      (∫ t : AddCircle (2 * Real.pi), p c k₁ k₂ t ∂AddCircle.haarAddCircle) =
      c • (fourierCoeff (@fourier (2 * Real.pi) k₁) n -
           fourierCoeff (@fourier (2 * Real.pi) k₂) n) := by
    intro c k₁ k₂
    change (∫ t : AddCircle (2 * Real.pi),
      (c • (@fourier (2 * Real.pi) (-n) t • @fourier (2 * Real.pi) k₁ t) -
       c • (@fourier (2 * Real.pi) (-n) t • @fourier (2 * Real.pi) k₂ t))
      ∂AddCircle.haarAddCircle) = _
    rw [integral_sub (hint_term c k₁) (hint_term c k₂), integral_smul, integral_smul,
      ← smul_sub]
    rfl
  let p12 : AddCircle (2 * Real.pi) → ℂ := fun t ↦
    p (Complex.I / 32) 5 (-5) t - p (Complex.I / 32) 3 (-3) t
  have hp12 : Integrable p12 AddCircle.haarAddCircle :=
    (hint_pair (Complex.I / 32) 5 (-5)).sub (hint_pair (Complex.I / 32) 3 (-3))
  have heval_p12 : (∫ t : AddCircle (2 * Real.pi), p12 t ∂AddCircle.haarAddCircle) =
      (∫ t : AddCircle (2 * Real.pi), p (Complex.I / 32) 5 (-5) t ∂AddCircle.haarAddCircle) -
      (∫ t : AddCircle (2 * Real.pi), p (Complex.I / 32) 3 (-3) t ∂AddCircle.haarAddCircle) :=
    integral_sub (hint_pair (Complex.I / 32) 5 (-5)) (hint_pair (Complex.I / 32) 3 (-3))
  rw [diskBoundaryFourierCoeff_def, heq_fun, fourierCoeff]
  have hpoint : (fun t : AddCircle (2 * Real.pi) ↦ @fourier (2 * Real.pi) (-n) t • g t) =
      fun t : AddCircle (2 * Real.pi) ↦ p12 t - p (Complex.I / 16) 1 (-1) t := by
    ext t
    simp only [g, p12, p, Pi.sub_apply, Pi.smul_apply, smul_sub,
      smul_comm (@fourier (2 * Real.pi) (-n) t)]
  rw [hpoint, integral_sub hp12 (hint_pair (Complex.I / 16) 1 (-1)), heval_p12,
    heval_pair, heval_pair, heval_pair,
    horth 5 (by omega), horth (-5) (by omega), horth 3 (by omega),
    horth (-3) (by omega), horth 1 (by omega), horth (-1) (by omega)]
  simp

/-- Joint intended-domain instantiation of Theorems 1.1, 1.2, and 1.3 on the disk benchmark
`f(x, y) = x^2 y^3` with `ρ = 1` and `R = 11 / 10` (Section 5.1):
1. The DSM-QR collocation system is uniquely solvable with `1 < cond_2(G) < 2`.
2. `u = diskHarmonicSeries 1 diskBenchmarkBoundary` solves the disk Dirichlet problem on
   `Metric.ball (0 : ℂ) 1`.
3. The disk `L^∞` error decays exponentially (`O((10 / 11)^N)` for any `a < (10 / 11)^2`) as
   odd `N → ∞`. -/
theorem diskBenchmark_wellConditioned_and_expConvergent :
    (∀ N : ℕ, Odd N → 3 ≤ N →
      IsUnit (dsmCollocMatrix 1 (11 / 10) N N) ∧
      1 < l2CondNumber (dsmCollocMatrix 1 (11 / 10) N N) ∧
      l2CondNumber (dsmCollocMatrix 1 (11 / 10) N N) < 2) ∧
    (HarmonicOnNhd (diskHarmonicSeries 1 diskBenchmarkBoundary) (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn (diskHarmonicSeries 1 diskBenchmarkBoundary) (Metric.closedBall (0 : ℂ) 1) ∧
      Set.EqOn (diskHarmonicSeries 1 diskBenchmarkBoundary) diskBenchmarkBoundary
        (Metric.sphere (0 : ℂ) 1)) ∧
    (∃ C > 0, ∀ N : ℕ, Odd N → 3 ≤ N →
      diskSupNorm 1 (fun z ↦ diskHarmonicSeries 1 diskBenchmarkBoundary z -
        dsmApprox 1 (11 / 10) N (dsmCollocCoeffs 1 (11 / 10) N diskBenchmarkBoundary) z) ≤
          C * ((10 : ℝ) / 11) ^ N) := by
  have hρ : (0 : ℝ) < 1 := zero_lt_one
  have hρR : (1 : ℝ) < 11 / 10 := by norm_num
  have hR : (0 : ℝ) < 11 / 10 := by norm_num
  let B := boundarySupNorm 1 diskBenchmarkBoundary
  have hB : 0 ≤ B := boundarySupNorm_nonneg 1 diskBenchmarkBoundary
  let a : ℝ := (1 / 2 : ℝ) * ((10 / 11 : ℝ) ^ 2)
  have ha : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [a]; norm_num, by dsimp [a]; norm_num⟩
  let C₀ : ℝ := (B + 1) * a⁻¹ ^ 5
  have hC₀ : 0 < C₀ := by positivity
  have hcoeff : ∀ n : ℤ,
      ‖diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n‖ ≤ C₀ * a ^ n.natAbs := by
    intro n
    by_cases hn5 : 5 < n.natAbs
    · rw [diskBoundaryFourierCoeff_diskBenchmarkBoundary_eq_zero hn5, norm_zero]
      positivity
    · have hcB : ‖diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n‖ ≤ B :=
        norm_diskBoundaryFourierCoeff_le_boundarySupNorm hρ continuousOn_diskBenchmarkBoundary n
      have hpow_ge : a ^ 5 ≤ a ^ n.natAbs :=
        pow_le_pow_of_le_one ha.1.le ha.2.le (by omega)
      calc
        ‖diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n‖
          ≤ B := hcB
        _ ≤ (B + 1) * (a⁻¹ ^ 5 * a ^ 5) := by
            rw [← mul_pow, inv_mul_cancel₀ ha.1.ne', one_pow, mul_one]; linarith
        _ = C₀ * a ^ 5 := by dsimp [C₀]; ring
        _ ≤ C₀ * a ^ n.natAbs := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hc_summ : Summable (fun n : ℤ ↦ ‖diskBoundaryFourierCoeff 1 diskBenchmarkBoundary n‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_geometric_of_lt_one ha.1.le ha.2).mul_left C₀ |>.of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa using hcoeff k), ?_⟩
    have hneg : (fun k : ℕ ↦ C₀ * a ^ (-(k : ℤ)).natAbs) =
        fun k : ℕ ↦ C₀ * a ^ k := by ext k; rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hg : Summable (fun k : ℕ ↦ C₀ * a ^ (-(k : ℤ)).natAbs) := by
      rw [hneg]
      exact (summable_geometric_of_lt_one ha.1.le ha.2).mul_left C₀
    exact hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hcoeff _)
  have hu_harm := harmonicOnNhd_diskHarmonicSeries hρ hc_summ
  have hu_cont := continuousOn_diskHarmonicSeries hρ hc_summ
  have hu_bdry := eqOn_sphere_diskHarmonicSeries hρ continuousOn_diskBenchmarkBoundary hc_summ
  obtain ⟨C, hC, hC_bound⟩ := diskSupNorm_sub_dsmApprox_le_exp hρ hρR
    continuousOn_diskBenchmarkBoundary hu_harm hu_cont hu_bdry ha hC₀ hcoeff
  refine ⟨fun N hN hN3 ↦ ⟨isUnit_dsmCollocMatrix hρ hR hN,
      one_lt_l2CondNumber_dsmCollocMatrix hρ hρR hN hN3,
      l2CondNumber_dsmCollocMatrix_lt_two hρ hρR hN hN3⟩,
    ⟨hu_harm, hu_cont, hu_bdry⟩,
    ⟨C, hC, fun N hN hN3 ↦ ?_⟩⟩
  have hstep := hC_bound N hN hN3
  dsimp only at hstep
  have hκ_eq : (1 : ℝ) / (11 / 10) = 10 / 11 := by norm_num
  have h1 : ¬ ((1 : ℝ) / (11 / 10)) ^ 2 < a := by rw [hκ_eq]; dsimp [a]; norm_num
  have h2 : a ≠ ((1 : ℝ) / (11 / 10)) ^ 2 := by rw [hκ_eq]; dsimp [a]; norm_num
  rw [ite_eq_right (fun h ↦ absurd h h1), ite_eq_right (fun h ↦ absurd h h2), hκ_eq] at hstep
  exact hstep

end Papers.arxiv_2408_00212
