module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12152.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Unconditional Small-Node Bounds for $1 \le n \le 10$

This module establishes unconditional explicit numerical enclosures for $\log 7$, the
Euler--Mascheroni constant $\gamma$, truncated series representations of `Real.expIntegralSeries`,
and the discrete Stieltjes approximation error
$\varepsilon_n = \mathrm{li}_*(e^n) - \mathrm{li}(e^n)$ for $1 \le n \le 10$, proving the initial
range of `\label{thm:varepsilon_n}` (`section2.tex`, `\label{tab:stieltjes-error-bounds}` in
`section6.tex`) under standard Lean axioms without external numerical hypotheses.

## Main results

- `log_seven_bounds`: explicit rational enclosure of $\log 7$ to within $10^{-9}$.
- `eulerMascheroniConstant_bounds`: explicit rational enclosure of `Real.eulerMascheroniConstant` to
  within $10^{-7}$ via the second-order Euler--Maclaurin correction $d_m$.
- `expIntegralSeries_nat_bounds`: explicit finite partial-sum and geometric tail enclosure of
  `Real.expIntegralSeries (n : ℝ)` for `n < K + 2`.
- `stieltjesSeqError_sharp_bounds_le_ten`: unconditional proof of the sharp bounds
  $\frac{\sqrt{2\pi}}{3\sqrt{n}} - h_n \le \varepsilon_n \le \frac{\sqrt{2\pi}}{3\sqrt{n}}$
  for all $1 \le n \le 10$.
- `stieltjesSeqError_nonneg_le_ten`: nonnegativity $0 \le \varepsilon_n$ for all $1 \le n \le 10$.
-/

public section

namespace Papers.arxiv_2406_12152

open Filter Real Set
open scoped Topology

/-! ### 1. Tight bounds on `log 7` -/

private lemma sum_range_ten_inv_eight :
    (∑ i ∈ Finset.range 10, (1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      90328291871 / 676457349120 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Unconditional tight enclosure of $\log 7$ derived from `log_two_near_10` and the Taylor series
for $\log(1 - 1/8)$ truncated at $10$ terms. -/
theorem log_seven_bounds :
    (19459101486 : ℝ) / 10 ^ 10 < log 7 ∧ log 7 < (19459101495 : ℝ) / 10 ^ 10 := by
  have h7 : (7 : ℝ) = 2 ^ 3 * (1 - 1 / 8) := by norm_num
  have hlog7 : log 7 = 3 * log 2 + log (1 - 1 / 8) := by
    rw [h7, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have hrem := abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  rw [sum_range_ten_inv_eight] at hrem
  have h2 := abs_sub_le_iff.mp log_two_near_10
  have hrem' := abs_le.mp hrem
  norm_num at h2 hrem'
  constructor <;> linarith

/-! ### 2. Tight bounds on `eulerMascheroniConstant` -/

private noncomputable def gammaAuxA (m : ℕ) : ℝ :=
  (harmonic m : ℝ) - log ((m : ℝ) + 1 / 2)

private noncomputable def gammaAuxD (m : ℕ) : ℝ :=
  gammaAuxA m - 1 / (24 * ((m : ℝ) + 1 / 2) ^ 2)

private lemma tendsto_gammaAuxD : Tendsto gammaAuxD atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun m : ℕ ↦ (harmonic m : ℝ) - log (m : ℝ)) atTop
      (𝓝 eulerMascheroniConstant) := tendsto_harmonic_sub_log
  have h2 : Tendsto (fun m : ℕ ↦ log (1 + 1 / (2 * (m : ℝ)))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun m : ℕ ↦ 1 + 1 / (2 * (m : ℝ))) atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    rw [add_zero] at hdiv
    have hcomp := (continuousAt_log one_ne_zero).tendsto.comp hdiv
    change Tendsto (fun m : ℕ ↦ log (1 + 1 / (2 * (m : ℝ)))) atTop (𝓝 (log 1)) at hcomp
    rw [log_one] at hcomp
    exact hcomp
  have h3 : Tendsto (fun m : ℕ ↦ 1 / (24 * ((m : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hm : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp hm).const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun m : ℕ ↦
      ((harmonic m : ℝ) - log (m : ℝ)) - log (1 + 1 / (2 * (m : ℝ))) -
        1 / (24 * ((m : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 (eulerMascheroniConstant - 0 - 0)) :=
    (h1.sub h2).sub h3
  rw [sub_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsplit : (m : ℝ) + 1 / 2 = (m : ℝ) * (1 + 1 / (2 * (m : ℝ))) := by
    field_simp [hm_pos.ne']
  rw [gammaAuxD, gammaAuxA, hsplit, log_mul hm_pos.ne' (by positivity)]
  ring

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    2 * u + 2 / 3 * u ^ 3 ≤ log ((1 + u) / (1 - u)) ∧
      log ((1 + u) / (1 - u)) ≤ 2 * u + 2 / 3 * u ^ 3 + 8 / 15 * u ^ 5 := by
  have hlog : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      log ((1 + t) / (1 - t)) = log (1 + t) - log (1 - t) := fun t ht ↦
    log_div (by linarith [ht.1]) (by linarith [ht.2])
  have hderiv_log : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ log (1 + s) - log (1 - s)) ((1 + t)⁻¹ + (1 - t)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ log (1 + s)) ((1 + t)⁻¹ * 1) t :=
      (((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ log (1 - s)) ((1 - t)⁻¹ * (-1)) t :=
      (((hasDerivAt_id' t).const_sub 1).log (by linarith [ht.2])).congr_deriv (by ring)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hp1_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 2 * s + 2 / 3 * s ^ 3) (2 + 2 * t ^ 2) t := fun t ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t := (hasDerivAt_id' t).const_mul 2
    have hb : HasDerivAt (fun s : ℝ ↦ 2 / 3 * s ^ 3) (2 / 3 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
    exact (ha.fun_add hb).congr_deriv (by ring)
  have hp2_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 2 * s + 2 / 3 * s ^ 3 + 8 / 15 * s ^ 5)
        (2 + 2 * t ^ 2 + 8 / 3 * t ^ 4) t := fun t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ 8 / 15 * s ^ 5) (8 / 15 * (5 * t ^ 4)) t := by
      simpa using (hasDerivAt_pow 5 t).const_mul (8 / 15 : ℝ)
    exact ((hp1_deriv t).fun_add hc).congr_deriv (by ring)
  have hmono1 : MonotoneOn
      (fun t : ℝ ↦ log (1 + t) - log (1 - t) - (2 * t + 2 / 3 * t ^ 3)) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ((continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
        (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne').sub
        (continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
        (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne')).sub
        (Continuous.continuousOn (by fun_prop))
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      exact ((hderiv_log t ht').fun_sub (hp1_deriv t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self ht
      rw [((hderiv_log t ht').fun_sub (hp1_deriv t)).deriv]
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hid : (1 + t)⁻¹ + (1 - t)⁻¹ - (2 + 2 * t ^ 2) = 2 * t ^ 4 / (1 - t ^ 2) := by
        field_simp [h1pt.ne', h1mt.ne', h1mt2.ne']
        ring
      rw [hid]
      positivity
  have hmono2 : MonotoneOn
      (fun t : ℝ ↦ (2 * t + 2 / 3 * t ^ 3 + 8 / 15 * t ^ 5) - (log (1 + t) - log (1 - t)))
      (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine (Continuous.continuousOn (by fun_prop)).sub
        ((continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
          (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne').sub
        (continuousOn_log.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
          (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne'))
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
      exact ((hp2_deriv t).fun_sub (hderiv_log t ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self ht
      rw [((hp2_deriv t).fun_sub (hderiv_log t ht')).deriv]
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hid : 2 + 2 * t ^ 2 + 8 / 3 * t ^ 4 - ((1 + t)⁻¹ + (1 - t)⁻¹) =
          2 * t ^ 4 * (1 - 4 * t ^ 2) / (3 * (1 - t ^ 2)) := by
        field_simp [h1pt.ne', h1mt.ne', h1mt2.ne']
        ring
      rw [hid]
      have h4t : 0 ≤ 1 - 4 * t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_nonneg (mul_nonneg (by positivity) h4t) (by positivity)
  have hu_mem : u ∈ Icc (0 : ℝ) (1 / 2) := ⟨hu0, hu1⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h1 := hmono1 h0_mem hu_mem hu0
  have h2 := hmono2 h0_mem hu_mem hu0
  simp only [add_zero, sub_zero, log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero] at h1 h2
  rw [hlog u hu_mem]
  constructor <;> linarith

private lemma gammaAuxA_sub_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (12 * (m : ℝ) ^ 3) ≤ gammaAuxA (m - 1) - gammaAuxA m ∧
      gammaAuxA (m - 1) - gammaAuxA m ≤ 1 / (12 * (m : ℝ) ^ 3) + 1 / (60 * (m : ℝ) ^ 5) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hharm : (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
    have hsucc : m = m - 1 + 1 := by omega
    conv_lhs => rw [hsucc, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    simp [Nat.sub_add_cancel hm1]
  have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  set u : ℝ := 1 / (2 * (m : ℝ))
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hratio : ((m : ℝ) + 1 / 2) / ((m : ℝ) - 1 / 2) = (1 + u) / (1 - u) := by
    have hmm : (m : ℝ) - 1 / 2 ≠ 0 := by linarith
    have h1mu : 1 - u ≠ 0 := by linarith
    dsimp [u]
    field_simp [hm_pos.ne', hmm, h1mu]
  have hdiff : gammaAuxA (m - 1) - gammaAuxA m = log ((1 + u) / (1 - u)) - 2 * u := by
    rw [gammaAuxA, gammaAuxA, hm_sub, hharm, ← hratio,
      log_div (by linarith : (m : ℝ) + 1 / 2 ≠ 0) (by linarith : (m : ℝ) - 1 / 2 ≠ 0)]
    have h2u : 2 * u = 1 / (m : ℝ) := by dsimp [u]; field_simp [hm_pos.ne']
    rw [h2u]
    ring
  have hb := log_one_add_div_one_sub_bounds hu0 hu1
  have hu3 : 2 / 3 * u ^ 3 = 1 / (12 * (m : ℝ) ^ 3) := by
    dsimp [u]; field_simp [hm_pos.ne']; ring
  have hu5 : 8 / 15 * u ^ 5 = 1 / (60 * (m : ℝ) ^ 5) := by
    dsimp [u]; field_simp [hm_pos.ne']; ring
  rw [hdiff]
  constructor <;> linarith

private lemma abs_gammaAuxD_sub_le {m : ℕ} (hm : 2 ≤ m) :
    |gammaAuxD (m - 1) - gammaAuxD m| ≤ 1 / (18 * (m : ℝ) ^ 5) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) - 1 / 2 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    ring
  have hmm : (m : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hmp : (m : ℝ) + 1 / 2 ≠ 0 := by linarith
  have hm2 : (m : ℝ) ^ 2 - 1 / 4 ≠ 0 := by nlinarith
  have htdiff :
      1 / (24 * (((m - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) - 1 / (24 * ((m : ℝ) + 1 / 2) ^ 2) =
        (m : ℝ) / (12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) := by
    rw [hm_sub, div_sub_div _ _ (by positivity) (by positivity)]
    have hnum : 1 * (24 * ((m : ℝ) + 1 / 2) ^ 2) - 24 * ((m : ℝ) - 1 / 2) ^ 2 * 1 =
        48 * (m : ℝ) := by ring
    have hden : 24 * ((m : ℝ) - 1 / 2) ^ 2 * (24 * ((m : ℝ) + 1 / 2) ^ 2) =
        48 * (12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  have hterr :
      (m : ℝ) / (12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) - 1 / (12 * (m : ℝ) ^ 3) =
        (8 * (m : ℝ) ^ 2 - 1) / (192 * (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) := by
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    have hnum : (m : ℝ) * (12 * (m : ℝ) ^ 3) - 12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 * 1 =
        (3 / 4 : ℝ) * (8 * (m : ℝ) ^ 2 - 1) := by ring
    have hden : 12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 * (12 * (m : ℝ) ^ 3) =
        (3 / 4 : ℝ) * (192 * (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  have hterr_nonneg :
      0 ≤ (m : ℝ) / (12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) - 1 / (12 * (m : ℝ) ^ 3) := by
    rw [hterr]
    have hnum : 0 ≤ 8 * (m : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hterr_le :
      (m : ℝ) / (12 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2) - 1 / (12 * (m : ℝ) ^ 3) ≤
        1 / (18 * (m : ℝ) ^ 5) := by
    rw [hterr, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm2_ge : (15 / 16 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - 1 / 4 := by nlinarith
    have hden_ge : (225 / 256 : ℝ) * (m : ℝ) ^ 4 ≤ ((m : ℝ) ^ 2 - 1 / 4) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hm2_ge 2
      linarith [show ((15 / 16 : ℝ) * (m : ℝ) ^ 2) ^ 2 = (225 / 256 : ℝ) * (m : ℝ) ^ 4 by ring]
    have hrhs_ge : (675 / 4 : ℝ) * (m : ℝ) ^ 7 ≤
        192 * (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ 192 * (m : ℝ) ^ 3)
      linarith [show 192 * (m : ℝ) ^ 3 * ((225 / 256 : ℝ) * (m : ℝ) ^ 4) =
        (675 / 4 : ℝ) * (m : ℝ) ^ 7 by ring]
    have hlhs_le : (8 * (m : ℝ) ^ 2 - 1) * (18 * (m : ℝ) ^ 5) ≤ 144 * (m : ℝ) ^ 7 := by
      nlinarith [show 0 ≤ (m : ℝ) ^ 5 by positivity]
    have hpow7 : (0 : ℝ) ≤ (m : ℝ) ^ 7 := by positivity
    linarith
  have ha := gammaAuxA_sub_bounds hm
  have hD : gammaAuxD (m - 1) - gammaAuxD m =
      (gammaAuxA (m - 1) - gammaAuxA m) -
        (1 / (24 * (((m - 1 : ℕ) : ℝ) + 1 / 2) ^ 2) - 1 / (24 * ((m : ℝ) + 1 / 2) ^ 2)) := by
    rw [gammaAuxD, gammaAuxD]
    ring
  rw [hD, htdiff, abs_le]
  have h160_18 : 1 / (60 * (m : ℝ) ^ 5) ≤ 1 / (18 * (m : ℝ) ^ 5) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hm_pos 5])
  constructor <;> linarith

private lemma inv_pow_five_le_telescope {m : ℕ} (hm : 2 ≤ m) :
    1 / (18 * (m : ℝ) ^ 5) ≤ (1 / 72 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) ^ 4 - 1 / (m : ℝ) ^ 4) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  rw [hm_sub]
  have hid :
      (1 / 72 : ℝ) * (1 / ((m : ℝ) - 1) ^ 4 - 1 / (m : ℝ) ^ 4) =
        ((m : ℝ) ^ 4 - ((m : ℝ) - 1) ^ 4) / (72 * ((m : ℝ) - 1) ^ 4 * (m : ℝ) ^ 4) := by
    field_simp [hmm1_pos.ne', hm_pos.ne']
  rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 4 * ((m : ℝ) - 1) ^ 4 ≤ (m : ℝ) * ((m : ℝ) ^ 4 - ((m : ℝ) - 1) ^ 4) := by
    have hdiff : (m : ℝ) * ((m : ℝ) ^ 4 - ((m : ℝ) - 1) ^ 4) - 4 * ((m : ℝ) - 1) ^ 4 =
        10 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) + 15 * (m : ℝ) - 4 := by ring
    have hnonneg : 0 ≤ 10 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) + 15 * (m : ℝ) - 4 := by nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hpoly (by positivity : (0 : ℝ) ≤ 18 * (m : ℝ) ^ 4)
  linarith [
    show 18 * (m : ℝ) ^ 4 * (4 * ((m : ℝ) - 1) ^ 4) = 1 * (72 * ((m : ℝ) - 1) ^ 4 * (m : ℝ) ^ 4)
      by ring,
    show 18 * (m : ℝ) ^ 4 * ((m : ℝ) * ((m : ℝ) ^ 4 - ((m : ℝ) - 1) ^ 4)) =
      ((m : ℝ) ^ 4 - ((m : ℝ) - 1) ^ 4) * (18 * (m : ℝ) ^ 5) by ring]

private lemma abs_gammaAuxD_sub_24_le {N : ℕ} (hN : 24 ≤ N) :
    |gammaAuxD N - gammaAuxD 24| ≤
      (1 / 72 : ℝ) * (1 / (24 : ℝ) ^ 4 - 1 / (N : ℝ) ^ 4) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk2 : 2 ≤ k + 1 := by omega
    have hstep : |gammaAuxD (k + 1) - gammaAuxD k| ≤
        (1 / 72 : ℝ) * (1 / (k : ℝ) ^ 4 - 1 / ((k + 1 : ℕ) : ℝ) ^ 4) := by
      have h1 := abs_gammaAuxD_sub_le hk2
      have h2 := inv_pow_five_le_telescope hk2
      rw [abs_sub_comm] at h1
      simpa [Nat.add_sub_cancel] using h1.trans h2
    calc
      |gammaAuxD (k + 1) - gammaAuxD 24|
        = |(gammaAuxD (k + 1) - gammaAuxD k) + (gammaAuxD k - gammaAuxD 24)| := by ring_nf
      _ ≤ |gammaAuxD (k + 1) - gammaAuxD k| + |gammaAuxD k - gammaAuxD 24| := abs_add_le _ _
      _ ≤ (1 / 72 : ℝ) * (1 / (k : ℝ) ^ 4 - 1 / ((k + 1 : ℕ) : ℝ) ^ 4) +
            (1 / 72 : ℝ) * (1 / (24 : ℝ) ^ 4 - 1 / (k : ℝ) ^ 4) := add_le_add hstep ih
      _ = (1 / 72 : ℝ) * (1 / (24 : ℝ) ^ 4 - 1 / ((k + 1 : ℕ) : ℝ) ^ 4) := by ring

private lemma abs_eulerMascheroniConstant_sub_gammaAuxD_24 :
    |eulerMascheroniConstant - gammaAuxD 24| ≤ 1 / (72 * (24 : ℝ) ^ 4) := by
  have hcont : Tendsto (fun N : ℕ ↦ |gammaAuxD N - gammaAuxD 24|) atTop
      (𝓝 |eulerMascheroniConstant - gammaAuxD 24|) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto
      eulerMascheroniConstant).comp tendsto_gammaAuxD
  refine le_of_tendsto hcont ?_
  filter_upwards [eventually_ge_atTop 24] with N hN
  refine (abs_gammaAuxD_sub_24_le hN).trans ?_
  have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 4 := by positivity
  linarith [show (1 / 72 : ℝ) * (1 / (24 : ℝ) ^ 4) = 1 / (72 * (24 : ℝ) ^ 4) by ring]

private lemma harmonic_24_eq : harmonic 24 = 1347822955 / 356948592 := by
  simp only [harmonic, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- Unconditional `< 10⁻⁷` enclosure of `Real.eulerMascheroniConstant` obtained via the
second-order corrected sequence $d_{24}$ and telescoping $|d_{m-1} - d_m| \le \frac{1}{18 m^5}$. -/
theorem eulerMascheroniConstant_bounds :
    (57721560 : ℝ) / 10 ^ 8 ≤ eulerMascheroniConstant ∧
      eulerMascheroniConstant ≤ (57721569 : ℝ) / 10 ^ 8 := by
  have herr := abs_le.mp abs_eulerMascheroniConstant_sub_gammaAuxD_24
  have hharm : (harmonic 24 : ℝ) = (1347822955 : ℝ) / 356948592 := by
    rw [harmonic_24_eq]
    norm_num
  have hlog_arg : ((24 : ℕ) : ℝ) + 1 / 2 = (7 : ℝ) ^ 2 / 2 := by norm_num
  have hlog24 : log (((24 : ℕ) : ℝ) + 1 / 2) = 2 * log 7 - log 2 := by
    rw [hlog_arg, log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have ht24 : 1 / (24 * (((24 : ℕ) : ℝ) + 1 / 2) ^ 2) = 1 / 14406 := by norm_num
  have hd24 : gammaAuxD 24 =
      (1347822955 : ℝ) / 356948592 - (2 * log 7 - log 2) - 1 / 14406 := by
    rw [gammaAuxD, gammaAuxA, hharm, hlog24, ht24]
  have h7 := log_seven_bounds
  have h2 := abs_sub_le_iff.mp log_two_near_10
  norm_num at h2
  rw [hd24] at herr
  constructor <;> linarith

/-! ### 3. Truncation and tail bounds for `expIntegralSeries` -/

private lemma exp_one_bounds :
    (2718281828459 : ℝ) / 10 ^ 12 ≤ exp 1 ∧ exp 1 ≤ (2718281828460 : ℝ) / 10 ^ 12 := by
  have h := abs_sub_le_iff.mp exp_one_near_20
  constructor <;> linarith

/-- Explicit finite partial-sum and geometric tail enclosure for `Real.expIntegralSeries (n : ℝ)`
whenever $n < K + 2$. -/
theorem expIntegralSeries_nat_bounds {n K : ℕ} (hnK : n < K + 2) :
    (∑ k ∈ Finset.range K,
      (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) ≤
        expIntegralSeries (n : ℝ) ∧
      expIntegralSeries (n : ℝ) ≤
        (∑ k ∈ Finset.range K,
          (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) +
        (n : ℝ) ^ (K + 1) / (((K + 1 : ℕ) : ℝ) * ((K + 1).factorial : ℝ)) /
          (1 - (n : ℝ) / ((K + 2 : ℕ) : ℝ)) := by
  let term : ℕ → ℝ := fun k ↦
    (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by dsimp [term]; positivity
  have hs : Summable term := summable_expIntegralSeries_term (n : ℝ)
  have hsum : expIntegralSeries (n : ℝ) =
      (∑ k ∈ Finset.range K, term k) + ∑' m : ℕ, term (m + K) := by
    rw [expIntegralSeries_apply]
    exact (hs.sum_add_tsum_nat_add K).symm
  have htail_nonneg : 0 ≤ ∑' m : ℕ, term (m + K) :=
    tsum_nonneg fun m ↦ hterm_nonneg (m + K)
  let r : ℝ := (n : ℝ) / ((K + 2 : ℕ) : ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hnK
  have hterm_le : ∀ m : ℕ, term (m + K) ≤ term K * r ^ m := by
    intro m
    induction m with
    | zero => simp [term]
    | succ m ih =>
      have hstep : term (m + 1 + K) ≤ term (m + K) * r := by
        dsimp [term, r]
        have hsucc_eq : m + 1 + K + 1 = (m + K + 1) + 1 := by omega
        rw [hsucc_eq, pow_succ, Nat.factorial_succ]
        push_cast
        have hmK1_pos : (0 : ℝ) < m + K + 1 := by positivity
        have hmK2_pos : (0 : ℝ) < m + K + 1 + 1 := by positivity
        have hfac_pos : (0 : ℝ) < (m + K + 1).factorial :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hid :
            (n : ℝ) ^ (m + K + 1) * (n : ℝ) /
              ((m + K + 1 + 1 : ℝ) * ((m + K + 1 + 1 : ℝ) * ((m + K + 1).factorial : ℝ))) =
            ((n : ℝ) ^ (m + K + 1) / ((m + K + 1 : ℝ) * ((m + K + 1).factorial : ℝ))) *
              ((n : ℝ) * (m + K + 1 : ℝ) / ((m + K + 1 + 1 : ℝ) * (m + K + 1 + 1 : ℝ))) := by
          field_simp [hmK1_pos.ne', hmK2_pos.ne', hfac_pos.ne']
        rw [hid]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod : (m + K + 1 : ℝ) * (K + 2 : ℝ) ≤ (m + K + 1 + 1 : ℝ) ^ 2 := by nlinarith
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        calc
          (n : ℝ) * (m + K + 1 : ℝ) * (K + 2 : ℝ)
            = (n : ℝ) * ((m + K + 1 : ℝ) * (K + 2 : ℝ)) := by ring
          _ ≤ (n : ℝ) * (m + K + 1 + 1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hprod hn_nonneg
          _ = (n : ℝ) * ((m + K + 1 + 1 : ℝ) * (m + K + 1 + 1 : ℝ)) := by ring
      calc
        term (m + 1 + K) ≤ term (m + K) * r := hstep
        _ ≤ (term K * r ^ m) * r := mul_le_mul_of_nonneg_right ih hr0
        _ = term K * r ^ (m + 1) := by rw [pow_succ]; ring
  have hgeom : Summable (fun m : ℕ ↦ term K * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (term K)
  have htail_le : (∑' m : ℕ, term (m + K)) ≤ term K / (1 - r) := by
    have htsum := ((summable_nat_add_iff K).mpr hs).tsum_le_tsum hterm_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, ← div_eq_mul_inv] at htsum
    exact htsum
  refine ⟨?_, ?_⟩
  · rw [hsum]
    linarith
  · rw [hsum]
    exact add_le_add le_rfl htail_le

/-! ### 4. Certified `Nat`-interval verification for $1 \le n \le 10$ -/

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_div_succ (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a / b + 1 : ℕ) : ℝ)) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h : a ≤ (a / b + 1) * b := by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add hb).le
  exact_mod_cast h

private def scaleM : ℕ := 10 ^ 8
private def scaleM1 : ℕ := 10 ^ 11

private def expPowLo (n : ℕ) : ℕ :=
  (2718281828459 ^ n * scaleM) / (10 ^ 12) ^ n

private def expPowHi (n : ℕ) : ℕ :=
  (2718281828460 ^ n * scaleM) / (10 ^ 12) ^ n + 1

private def s1NatLo (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => s1NatLo n k + (k.factorial * scaleM1) / n ^ (k + 1)

private def prodLo (n : ℕ) : ℕ :=
  (expPowLo n * s1NatLo n n) / scaleM1

private def prodHi (n : ℕ) : ℕ :=
  (expPowHi n * (s1NatLo n n + n)) / scaleM1 + 1

private def eiFastAux (n M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | rem + 1, k, nPow, fac =>
    let nPow' := nPow * n
    let fac' := fac * (k + 1)
    (nPow' * M) / ((k + 1) * fac') + eiFastAux n M rem (k + 1) nPow' fac'

private def eiLo (n : ℕ) : ℕ := eiFastAux n scaleM 40 0 1 1
private def eiHi (n : ℕ) : ℕ := eiLo n + 41

private def gammaLo : ℕ := 57721560
private def gammaHi : ℕ := 57721569

private def logLo : ℕ → ℕ
  | 1 => 0
  | 2 => 69314718
  | 3 => 109861228
  | 4 => 2 * 69314718
  | 5 => 160943791
  | 6 => 69314718 + 109861228
  | 7 => 194591014
  | 8 => 3 * 69314718
  | 9 => 2 * 109861228
  | 10 => 69314718 + 160943791
  | _ => 0

private def logHi : ℕ → ℕ
  | 1 => 0
  | 2 => 69314719
  | 3 => 109861229
  | 4 => 2 * 69314719
  | 5 => 160943792
  | 6 => 69314719 + 109861229
  | 7 => 194591015
  | 8 => 3 * 69314719
  | 9 => 2 * 109861229
  | 10 => 69314719 + 160943792
  | _ => 0

private def spiLo : ℕ := 250662800
private def spiHi : ℕ := 250662850

private def sqLo : ℕ → ℕ
  | 1 => 100000000
  | 2 => 141421356
  | 3 => 173205080
  | 4 => 200000000
  | 5 => 223606797
  | 6 => 244948974
  | 7 => 264575131
  | 8 => 282842712
  | 9 => 300000000
  | 10 => 316227766
  | 11 => 331662479
  | _ => 0

private def sqHi (k : ℕ) : ℕ := sqLo k + 1

private def ubLo (n : ℕ) : ℕ := (spiLo * scaleM) / (3 * sqHi n)
private def ubHi (n : ℕ) : ℕ := (spiHi * scaleM) / (3 * sqLo n) + 1

private def hnLo (n : ℕ) : ℕ :=
  (spiLo * (sqLo (n + 1) - scaleM) * scaleM * scaleM) /
    (3 * sqHi n * sqHi (n + 1) * (sqHi n + sqHi (n + 1)))

private lemma sq_nat_check :
    (List.range 11).all (fun i ↦
      let k := i + 1
      decide (sqLo k * sqLo k ≤ k * scaleM * scaleM) &&
        decide (k * scaleM * scaleM ≤ sqHi k * sqHi k) &&
        decide (scaleM ≤ sqLo k)) = true := by
  decide

private lemma smallNode_nat_check :
    (List.range 10).all (fun i ↦
      let n := i + 1
      decide (ubHi n + gammaHi + logHi n + eiHi n ≤ hnLo n + prodLo n) &&
        decide (prodHi n ≤ ubLo n + gammaLo + logLo n + eiLo n)) = true := by
  decide

private lemma ei_tail_bound_le_ten :
    (21 : ℝ) * 10 ^ 41 / (16 * 41 * (41 : ℕ).factorial) ≤ 1 / (scaleM : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by unfold scaleM; positivity)]
  norm_cast

private lemma expPow_bounds (n : ℕ) :
    (expPowLo n : ℝ) / (scaleM : ℝ) ≤ exp 1 ^ n ∧
      exp 1 ^ n ≤ (expPowHi n : ℝ) / (scaleM : ℝ) := by
  have he := exp_one_bounds
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hden : (0 : ℕ) < (10 ^ 12) ^ n := pow_pos (by positivity) n
  have hpow_lo : ((2718281828459 : ℝ) / 10 ^ 12) ^ n ≤ exp 1 ^ n :=
    pow_le_pow_left₀ (by positivity) he.1 n
  have hpow_hi : exp 1 ^ n ≤ ((2718281828460 : ℝ) / 10 ^ 12) ^ n :=
    pow_le_pow_left₀ (exp_pos 1).le he.2 n
  refine ⟨?_, ?_⟩
  · have hdiv := nat_div_le_real_div (2718281828459 ^ n * scaleM) ((10 ^ 12) ^ n) hden
    rw [expPowLo]
    refine (div_le_div_iff_of_pos_right hM).mpr hdiv |>.trans ?_
    calc
      ((2718281828459 ^ n * scaleM : ℕ) : ℝ) / ((10 ^ 12) ^ n : ℕ) / (scaleM : ℝ)
        = (2718281828459 : ℝ) ^ n / (10 ^ 12 : ℝ) ^ n := by
            push_cast; field_simp [hM.ne']; norm_num
      _ = ((2718281828459 : ℝ) / 10 ^ 12) ^ n := by rw [div_pow]
      _ ≤ exp 1 ^ n := hpow_lo
  · have hdiv := real_div_le_nat_div_succ (2718281828460 ^ n * scaleM) ((10 ^ 12) ^ n) hden
    rw [expPowHi]
    refine hpow_hi.trans ?_
    calc
      ((2718281828460 : ℝ) / 10 ^ 12) ^ n
        = ((2718281828460 ^ n * scaleM : ℕ) : ℝ) / ((10 ^ 12) ^ n : ℕ) / (scaleM : ℝ) := by
            rw [div_pow]; push_cast; field_simp [hM.ne']; norm_num
      _ ≤ (((2718281828460 ^ n * scaleM) / (10 ^ 12) ^ n + 1 : ℕ) : ℝ) / (scaleM : ℝ) :=
            (div_le_div_iff_of_pos_right hM).mpr hdiv

private lemma s1NatLo_eq_sum (n K : ℕ) :
    s1NatLo n K = ∑ k ∈ Finset.range K, (k.factorial * scaleM1) / n ^ (k + 1) := by
  induction K with
  | zero => simp [s1NatLo]
  | succ k ih => rw [s1NatLo, Finset.sum_range_succ, ih]

private lemma s1_bounds {n : ℕ} (hn1 : 1 ≤ n) :
    (s1NatLo n n : ℝ) / (scaleM1 : ℝ) ≤
        ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ∧
      ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ≤
        ((s1NatLo n n + n : ℕ) : ℝ) / (scaleM1 : ℝ) := by
  have hM1 : (0 : ℝ) < scaleM1 := by unfold scaleM1; positivity
  rw [s1NatLo_eq_sum]
  push_cast
  rw [add_div, Finset.sum_div]
  have hn_cast : (n : ℝ) / (scaleM1 : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) / (scaleM1 : ℝ) := by
    simp [div_eq_mul_inv]
  rw [hn_cast, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · have hden : 0 < n ^ (k + 1) := pow_pos hn1 (k + 1)
    have hdiv := nat_div_le_real_div (k.factorial * scaleM1) (n ^ (k + 1)) hden
    refine ((div_le_div_iff_of_pos_right hM1).mpr hdiv).trans_eq ?_
    push_cast
    field_simp [hM1.ne']
  · have hden : 0 < n ^ (k + 1) := pow_pos hn1 (k + 1)
    have hdiv := real_div_le_nat_div_succ (k.factorial * scaleM1) (n ^ (k + 1)) hden
    have h1 : (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ≤
        (((k.factorial * scaleM1 / n ^ (k + 1) + 1 : ℕ) : ℝ)) / (scaleM1 : ℝ) := by
      refine le_trans (le_of_eq ?_) ((div_le_div_iff_of_pos_right hM1).mpr hdiv)
      push_cast
      field_simp [hM1.ne']
    refine h1.trans_eq ?_
    push_cast
    ring

private lemma prod_bounds {n : ℕ} (hn1 : 1 ≤ n) :
    (prodLo n : ℝ) / (scaleM : ℝ) ≤
        exp 1 ^ n * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ∧
      exp 1 ^ n * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ≤
        (prodHi n : ℝ) / (scaleM : ℝ) := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hM1_pos : 0 < scaleM1 := by unfold scaleM1; positivity
  have hM1 : (0 : ℝ) < scaleM1 := Nat.cast_pos.mpr hM1_pos
  have he := expPow_bounds n
  have hs := s1_bounds hn1
  refine ⟨?_, ?_⟩
  · have hdiv := nat_div_le_real_div (expPowLo n * s1NatLo n n) scaleM1 hM1_pos
    rw [prodLo]
    have hmul : (expPowLo n : ℝ) / (scaleM : ℝ) * ((s1NatLo n n : ℝ) / (scaleM1 : ℝ)) ≤
        exp 1 ^ n * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) :=
      mul_le_mul he.1 hs.1 (by positivity) (by positivity)
    refine le_trans ((div_le_div_iff_of_pos_right hM).mpr hdiv) ?_
    refine le_trans (le_of_eq ?_) hmul
    push_cast
    ring
  · have hdiv := real_div_le_nat_div_succ (expPowHi n * (s1NatLo n n + n)) scaleM1 hM1_pos
    rw [prodHi]
    have hmul : exp 1 ^ n * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) ≤
        (expPowHi n : ℝ) / (scaleM : ℝ) * (((s1NatLo n n + n : ℕ) : ℝ) / (scaleM1 : ℝ)) :=
      mul_le_mul he.2 hs.2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    refine le_trans hmul ?_
    refine le_trans (le_of_eq ?_) ((div_le_div_iff_of_pos_right hM).mpr hdiv)
    push_cast
    ring

private lemma eiFastAux_eq_sum (n M rem k : ℕ) :
    eiFastAux n M rem k (n ^ k) k.factorial =
      ∑ j ∈ Finset.Ico k (k + rem), (n ^ (j + 1) * M) / ((j + 1) * (j + 1).factorial) := by
  induction rem generalizing k with
  | zero => simp [eiFastAux]
  | succ rem ih =>
    rw [eiFastAux]
    have hpow : n ^ k * n = n ^ (k + 1) := (pow_succ n k).symm
    have hfac : k.factorial * (k + 1) = (k + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
    rw [hpow, hfac, ih (k + 1), Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (rem + 1)),
      show k + 1 + rem = k + (rem + 1) by omega]

private lemma eiLo_eq_sum (n : ℕ) :
    eiLo n =
      ∑ k ∈ Finset.range 40, (n ^ (k + 1) * scaleM) / ((k + 1) * (k + 1).factorial) := by
  simpa [eiLo, Nat.Ico_zero_eq_range] using eiFastAux_eq_sum n scaleM 40 0

private lemma ei_bounds {n : ℕ} (hn10 : n ≤ 10) :
    (eiLo n : ℝ) / (scaleM : ℝ) ≤ expIntegralSeries (n : ℝ) ∧
      expIntegralSeries (n : ℝ) ≤ (eiHi n : ℝ) / (scaleM : ℝ) := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hseries := expIntegralSeries_nat_bounds (n := n) (K := 40) (by omega)
  have hlo_sum : (eiLo n : ℝ) / (scaleM : ℝ) ≤
      ∑ k ∈ Finset.range 40,
        (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) := by
    rw [eiLo_eq_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hden : 0 < (k + 1) * (k + 1).factorial :=
      Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos _)
    have hdiv := nat_div_le_real_div (n ^ (k + 1) * scaleM) ((k + 1) * (k + 1).factorial) hden
    refine ((div_le_div_iff_of_pos_right hM).mpr hdiv).trans_eq ?_
    push_cast
    field_simp [hM.ne']
  have hhi_sum :
      ∑ k ∈ Finset.range 40,
          (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) ≤
        ((eiLo n + 40 : ℕ) : ℝ) / (scaleM : ℝ) := by
    rw [eiLo_eq_sum, Nat.cast_add, Nat.cast_sum]
    rw [add_div, Finset.sum_div]
    have h40 : ((40 : ℕ) : ℝ) / (scaleM : ℝ) = ∑ _k ∈ Finset.range 40, (1 : ℝ) / (scaleM : ℝ) := by
      simp [div_eq_mul_inv]
    rw [h40, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hden : 0 < (k + 1) * (k + 1).factorial :=
      Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos _)
    have hdiv := real_div_le_nat_div_succ (n ^ (k + 1) * scaleM) ((k + 1) * (k + 1).factorial) hden
    have h1 : (n : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) ≤
        (((n ^ (k + 1) * scaleM / ((k + 1) * (k + 1).factorial) + 1 : ℕ) : ℝ)) /
          (scaleM : ℝ) := by
      refine le_trans (le_of_eq ?_) ((div_le_div_iff_of_pos_right hM).mpr hdiv)
      push_cast
      field_simp [hM.ne']
    refine h1.trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have htail_le :
      (n : ℝ) ^ (40 + 1) / (((40 + 1 : ℕ) : ℝ) * ((40 + 1).factorial : ℝ)) /
          (1 - (n : ℝ) / ((40 + 2 : ℕ) : ℝ)) ≤
        1 / (scaleM : ℝ) := by
    have hn_le : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
    have hnum_le : (n : ℝ) ^ (40 + 1) / (((40 + 1 : ℕ) : ℝ) * ((40 + 1).factorial : ℝ)) ≤
        (10 : ℝ) ^ 41 / (41 * (41 : ℕ).factorial) := by
      have hpow : (n : ℝ) ^ (40 + 1) ≤ (10 : ℝ) ^ 41 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 41
      have hden_eq : (((40 + 1 : ℕ) : ℝ) * ((40 + 1).factorial : ℝ)) =
          41 * (41 : ℕ).factorial := by norm_num
      rw [hden_eq]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    have hden_ge : (16 / 21 : ℝ) ≤ 1 - (n : ℝ) / ((40 + 2 : ℕ) : ℝ) := by
      norm_num
      linarith
    have hdiv_le :
        (n : ℝ) ^ (40 + 1) / (((40 + 1 : ℕ) : ℝ) * ((40 + 1).factorial : ℝ)) /
            (1 - (n : ℝ) / ((40 + 2 : ℕ) : ℝ)) ≤
          ((10 : ℝ) ^ 41 / (41 * (41 : ℕ).factorial)) / (16 / 21 : ℝ) :=
      div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    refine hdiv_le.trans ?_
    have heq : ((10 : ℝ) ^ 41 / (41 * (41 : ℕ).factorial)) / (16 / 21 : ℝ) =
        (21 : ℝ) * 10 ^ 41 / (16 * 41 * (41 : ℕ).factorial) := by ring
    rw [heq]
    exact ei_tail_bound_le_ten
  refine ⟨hlo_sum.trans hseries.1, hseries.2.trans ?_⟩
  have hcast : (eiHi n : ℝ) / (scaleM : ℝ) =
      ((eiLo n + 40 : ℕ) : ℝ) / (scaleM : ℝ) + 1 / (scaleM : ℝ) := by
    rw [eiHi]
    push_cast
    ring
  rw [hcast]
  exact add_le_add hhi_sum htail_le

private lemma log_nat_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    (logLo n : ℝ) / (scaleM : ℝ) ≤ log (n : ℝ) ∧
      log (n : ℝ) ≤ (logHi n : ℝ) / (scaleM : ℝ) := by
  have h2 := And.intro log_two_gt_d9 log_two_lt_d9
  have h3 := And.intro log_three_gt_d9 log_three_lt_d9
  have h5 := And.intro log_five_gt_d9 log_five_lt_d9
  have h7 := log_seven_bounds
  interval_cases n <;> simp only [logLo, logHi, scaleM]
  · simp
  · push_cast; constructor <;> linarith
  · push_cast; constructor <;> linarith
  · have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
    push_cast; rw [h4]; constructor <;> linarith
  · push_cast; constructor <;> linarith
  · have h6 : log (6 : ℝ) = log 2 + log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
    push_cast; rw [h6]; constructor <;> linarith
  · push_cast; constructor <;> linarith
  · have h8 : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]; norm_num
    push_cast; rw [h8]; constructor <;> linarith
  · have h9 : log (9 : ℝ) = 2 * log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
    push_cast; rw [h9]; constructor <;> linarith
  · have h10 : log (10 : ℝ) = log 2 + log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
    push_cast; rw [h10]; constructor <;> linarith

private lemma spi_bounds :
    (spiLo : ℝ) / (scaleM : ℝ) ≤ √(2 * π) ∧ √(2 * π) ≤ (spiHi : ℝ) / (scaleM : ℝ) := by
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < 3.141593 := pi_lt_d6
  refine ⟨?_, ?_⟩
  · rw [le_sqrt (by unfold spiLo scaleM; positivity) (by positivity)]
    unfold spiLo scaleM
    norm_num at *
    linarith
  · rw [sqrt_le_iff]
    refine ⟨by unfold spiHi scaleM; positivity, ?_⟩
    unfold spiHi scaleM
    norm_num at *
    linarith

private lemma sq_nat_row {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k ≤ 11) :
    sqLo k * sqLo k ≤ k * scaleM * scaleM ∧
      k * scaleM * scaleM ≤ sqHi k * sqHi k ∧ scaleM ≤ sqLo k := by
  have h := List.all_eq_true.mp sq_nat_check (k - 1) (by rw [List.mem_range]; omega)
  simp only [Nat.sub_add_cancel hk1, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma sq_bounds {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k ≤ 11) :
    (sqLo k : ℝ) / (scaleM : ℝ) ≤ √(k : ℝ) ∧ √(k : ℝ) ≤ (sqHi k : ℝ) / (scaleM : ℝ) := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hrow := sq_nat_row hk1 hk11
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hM]
    have hsq : ((sqLo k : ℝ) ^ 2) ≤ (k : ℝ) * (scaleM : ℝ) ^ 2 := by
      have : sqLo k * sqLo k ≤ k * (scaleM * scaleM) := by linarith [hrow.1]
      exact_mod_cast (by simpa [sq] using this : sqLo k ^ 2 ≤ k * scaleM ^ 2)
    have hsq_le : (sqLo k : ℝ) ^ 2 ≤ (√(k : ℝ) * (scaleM : ℝ)) ^ 2 := by
      have : √(k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt (Nat.cast_nonneg k)
      nlinarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  · rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlt : (k : ℝ) * (scaleM : ℝ) ^ 2 ≤ (sqHi k : ℝ) ^ 2 := by
      have : k * (scaleM * scaleM) ≤ sqHi k * sqHi k := by linarith [hrow.2.1]
      exact_mod_cast (by simpa [sq] using this : k * scaleM ^ 2 ≤ sqHi k ^ 2)
    rw [div_pow, le_div_iff₀ (pow_pos hM 2)]
    exact hlt

private lemma sqLo_pos {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k ≤ 11) : 0 < sqLo k := by
  have hM : 0 < scaleM := by unfold scaleM; positivity
  exact hM.trans_le (sq_nat_row hk1 hk11).2.2

private lemma ub_bounds {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    (ubLo n : ℝ) / (scaleM : ℝ) ≤ √(2 * π) / (3 * √(n : ℝ)) ∧
      √(2 * π) / (3 * √(n : ℝ)) ≤ (ubHi n : ℝ) / (scaleM : ℝ) := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hpi := spi_bounds
  have hsq := sq_bounds hn1 (by omega)
  have hsq_pos : 0 < √(n : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hsqLo_pos : 0 < sqLo n := sqLo_pos hn1 (by omega)
  have hsqHi_pos : 0 < sqHi n := by rw [sqHi]; omega
  refine ⟨?_, ?_⟩
  · have hdiv := nat_div_le_real_div (spiLo * scaleM) (3 * sqHi n) (by positivity)
    rw [ubLo]
    have h1 : (spiLo : ℝ) / (scaleM : ℝ) / (3 * ((sqHi n : ℝ) / (scaleM : ℝ))) ≤
        √(2 * π) / (3 * √(n : ℝ)) :=
      div_le_div₀ (by positivity) hpi.1 (by positivity)
        (mul_le_mul_of_nonneg_left hsq.2 (by norm_num))
    refine le_trans ((div_le_div_iff_of_pos_right hM).mpr hdiv) ?_
    refine le_trans (le_of_eq ?_) h1
    push_cast
    have hne : (sqHi n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqHi_pos).ne'
    field_simp [hM.ne', hne]
  · have hdiv := real_div_le_nat_div_succ (spiHi * scaleM) (3 * sqLo n) (by positivity)
    rw [ubHi]
    have h1 : √(2 * π) / (3 * √(n : ℝ)) ≤
        (spiHi : ℝ) / (scaleM : ℝ) / (3 * ((sqLo n : ℝ) / (scaleM : ℝ))) :=
      div_le_div₀ (by positivity) hpi.2 (by positivity)
        (mul_le_mul_of_nonneg_left hsq.1 (by norm_num))
    refine le_trans h1 ?_
    refine le_trans (le_of_eq ?_) ((div_le_div_iff_of_pos_right hM).mpr hdiv)
    push_cast
    have hne : (sqLo n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqLo_pos).ne'
    field_simp [hM.ne', hne]

private lemma hnLo_le_stieltjesLowerCorr {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    (hnLo n : ℝ) / (scaleM : ℝ) ≤ stieltjesLowerCorr n := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hpi := spi_bounds
  have hsqn := sq_bounds hn1 (by omega)
  have hsqn1 := sq_bounds (k := n + 1) (by omega) (by omega)
  have hsqHi_n_pos : 0 < sqHi n := by rw [sqHi]; omega
  have hsqHi_n1_pos : 0 < sqHi (n + 1) := by rw [sqHi]; omega
  have hle_M : scaleM ≤ sqLo (n + 1) := (sq_nat_row (k := n + 1) (by omega) (by omega)).2.2
  have hden_nat_pos : 0 < 3 * sqHi n * sqHi (n + 1) * (sqHi n + sqHi (n + 1)) := by positivity
  have hdiv := nat_div_le_real_div
    (spiLo * (sqLo (n + 1) - scaleM) * scaleM * scaleM)
    (3 * sqHi n * sqHi (n + 1) * (sqHi n + sqHi (n + 1))) hden_nat_pos
  rw [hnLo]
  have hnum_le :
      (spiLo : ℝ) / (scaleM : ℝ) * (((sqLo (n + 1) : ℝ) / (scaleM : ℝ)) - 1) ≤
        √(2 * π) * (√((n : ℝ) + 1) - 1) := by
    have h1 : 0 ≤ ((sqLo (n + 1) : ℝ) / (scaleM : ℝ)) - 1 := by
      have : (scaleM : ℝ) ≤ sqLo (n + 1) := by exact_mod_cast hle_M
      rw [sub_nonneg, le_div_iff₀ hM]
      linarith
    have h2 : ((sqLo (n + 1) : ℝ) / (scaleM : ℝ)) - 1 ≤ √((n : ℝ) + 1) - 1 := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      linarith [hsqn1.1]
    exact mul_le_mul hpi.1 h2 h1 (by positivity)
  have hden_le :
      3 * √(n : ℝ) * √((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1)) ≤
        3 * ((sqHi n : ℝ) / (scaleM : ℝ)) * ((sqHi (n + 1) : ℝ) / (scaleM : ℝ)) *
          ((sqHi n : ℝ) / (scaleM : ℝ) + (sqHi (n + 1) : ℝ) / (scaleM : ℝ)) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hsqn1' : √((n : ℝ) + 1) ≤ (sqHi (n + 1) : ℝ) / (scaleM : ℝ) := by
      rw [← hcast]; exact hsqn1.2
    have h3 : 3 * √(n : ℝ) ≤ 3 * ((sqHi n : ℝ) / (scaleM : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqn.2 (by norm_num)
    have hprod : 3 * √(n : ℝ) * √((n : ℝ) + 1) ≤
        3 * ((sqHi n : ℝ) / (scaleM : ℝ)) * ((sqHi (n + 1) : ℝ) / (scaleM : ℝ)) :=
      mul_le_mul h3 hsqn1' (sqrt_nonneg _) (by positivity)
    have hsum : √(n : ℝ) + √((n : ℝ) + 1) ≤
        (sqHi n : ℝ) / (scaleM : ℝ) + (sqHi (n + 1) : ℝ) / (scaleM : ℝ) :=
      add_le_add hsqn.2 hsqn1'
    exact mul_le_mul hprod hsum (by positivity) (by positivity)
  have hreal_div :
      (spiLo : ℝ) / (scaleM : ℝ) * (((sqLo (n + 1) : ℝ) / (scaleM : ℝ)) - 1) /
          (3 * ((sqHi n : ℝ) / (scaleM : ℝ)) * ((sqHi (n + 1) : ℝ) / (scaleM : ℝ)) *
            ((sqHi n : ℝ) / (scaleM : ℝ) + (sqHi (n + 1) : ℝ) / (scaleM : ℝ))) ≤
        stieltjesLowerCorr n := by
    have hsc : stieltjesLowerCorr n =
        √(2 * π) * (√((n : ℝ) + 1) - 1) /
          (3 * √(n : ℝ) * √((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1))) := rfl
    rw [hsc]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
    have hsn1 : 0 < √((n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < 3 * √(n : ℝ) * √((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1)) := by
      positivity
    have hnum_nonneg : 0 ≤ √(2 * π) * (√((n : ℝ) + 1) - 1) :=
      mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (one_le_sqrt.mpr (by linarith)))
    refine div_le_div₀ hnum_nonneg hnum_le hden_pos hden_le
  refine le_trans ((div_le_div_iff_of_pos_right hM).mpr hdiv) ?_
  refine le_trans (le_of_eq ?_) hreal_div
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_M]
  push_cast
  have hne1 : (sqHi n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqHi_n_pos).ne'
  have hne2 : (sqHi (n + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hsqHi_n1_pos).ne'
  have hne3 : (sqHi n : ℝ) + (sqHi (n + 1) : ℝ) ≠ 0 := by positivity
  field_simp [hM.ne', hne1, hne2, hne3]

private lemma stieltjesSeqError_eq_series_nat {n : ℕ} (hn1 : 1 ≤ n) :
    stieltjesSeqError n =
      exp 1 ^ n * ∑ k ∈ Finset.range n, (k.factorial : ℝ) / (n : ℝ) ^ (k + 1) -
        (eulerMascheroniConstant + log (n : ℝ) + expIntegralSeries (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hexp_gt1 : 1 < exp (n : ℝ) := one_lt_exp_iff.mpr hn_pos
  have hexp_pow : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]
  rw [stieltjesSeqError_apply, stieltjesApproxError_def, stieltjesLogIntegral_exp_nat hn1,
    logIntegralTrunc_def, pvLogIntegral_eq_series hexp_gt1, log_exp, hexp_pow, Finset.mul_sum]
  have hsum :
      ∑ x ∈ Finset.range n, exp 1 ^ n / (n : ℝ) * ((x.factorial : ℝ) / (n : ℝ) ^ x) =
        exp 1 ^ n * ∑ x ∈ Finset.range n, (x.factorial : ℝ) / (n : ℝ) ^ (x + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  rw [hsum]

/-- Sharp explicit bounds for $\varepsilon_n$ at all initial nodes
$1 \le n \le 10$, proved unconditionally under standard Lean axioms. -/
theorem stieltjesSeqError_sharp_bounds_le_ten {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    √(2 * π) / (3 * √(n : ℝ)) - stieltjesLowerCorr n ≤ stieltjesSeqError n ∧
      stieltjesSeqError n ≤ √(2 * π) / (3 * √(n : ℝ)) := by
  have hM : (0 : ℝ) < scaleM := by unfold scaleM; positivity
  have hcheck :
      ubHi n + gammaHi + logHi n + eiHi n ≤ hnLo n + prodLo n ∧
        prodHi n ≤ ubLo n + gammaLo + logLo n + eiLo n := by
    have h_all := List.all_eq_true.mp smallNode_nat_check (n - 1) (by
      rw [List.mem_range]; omega)
    simp only [Nat.sub_add_cancel hn1, Bool.and_eq_true, decide_eq_true_eq] at h_all
    exact h_all
  have h1_real :
      ((ubHi n : ℝ) + gammaHi + logHi n + eiHi n) / (scaleM : ℝ) ≤
        ((hnLo n : ℝ) + prodLo n) / (scaleM : ℝ) := by
    exact_mod_cast (div_le_div_iff_of_pos_right hM).mpr (by exact_mod_cast hcheck.1)
  have h2_real :
      (prodHi n : ℝ) / (scaleM : ℝ) ≤
        ((ubLo n : ℝ) + gammaLo + logLo n + eiLo n) / (scaleM : ℝ) := by
    exact_mod_cast (div_le_div_iff_of_pos_right hM).mpr (by exact_mod_cast hcheck.2)
  have hseq := stieltjesSeqError_eq_series_nat hn1
  have hprod := prod_bounds hn1
  have hgamma := eulerMascheroniConstant_bounds
  have hgamma_nat :
      (gammaLo : ℝ) / (scaleM : ℝ) ≤ eulerMascheroniConstant ∧
        eulerMascheroniConstant ≤ (gammaHi : ℝ) / (scaleM : ℝ) := by
    have hlo_eq : (gammaLo : ℝ) / (scaleM : ℝ) = (57721560 : ℝ) / 10 ^ 8 := by
      rw [gammaLo, scaleM]; norm_num
    have hhi_eq : (gammaHi : ℝ) / (scaleM : ℝ) = (57721569 : ℝ) / 10 ^ 8 := by
      rw [gammaHi, scaleM]; norm_num
    rw [hlo_eq, hhi_eq]
    exact hgamma
  have hlog := log_nat_bounds hn1 hn10
  have hei := ei_bounds hn10
  have hub := ub_bounds hn1 hn10
  have hhn := hnLo_le_stieltjesLowerCorr hn1 hn10
  simp only [add_div] at h1_real h2_real
  refine ⟨?_, ?_⟩
  · linarith [hseq, hprod.1, hgamma_nat.2, hlog.2, hei.2, hub.2, hhn, h1_real]
  · linarith [hseq, hprod.2, hgamma_nat.1, hlog.1, hei.1, hub.1, h2_real]

/-- Nonnegativity $0 \le \varepsilon_n$ for all $1 \le n \le 10$, deduced from
`zero_le_sub_stieltjesLowerCorr` and `stieltjesSeqError_sharp_bounds_le_ten`. -/
theorem stieltjesSeqError_nonneg_le_ten {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    0 ≤ stieltjesSeqError n :=
  (zero_le_sub_stieltjesLowerCorr hn1).trans (stieltjesSeqError_sharp_bounds_le_ten hn1 hn10).1

end Papers.arxiv_2406_12152
end
