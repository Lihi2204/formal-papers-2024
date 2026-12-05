module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Distributions.Binomial
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StochasticDomination.PoissonBinomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Binomial.Tail

/-!
# Kaas–Buhrman Binomial Median Inequality

This module proves the Kaas–Buhrman (1980) binomial median theorem used in the proof of Lemma 3.4
(`lem:inner_succeeds_1/4`, `main.tex:740`) of Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`):
for all `N : ℕ` and `P ∈ [0, 1]`, a `Bin(N, P)` random variable is at least `⌊N P⌋` with
probability at least `1 / 2`.

## Main results

* `Papers.arxiv_2404_03813.binomial_ge_floor_mean_ge_half`:
  `1 / 2 ≤ (ProbabilityTheory.binomial N P).real {k | ⌊N P⌋₊ ≤ k}`.
* `Papers.arxiv_2404_03813.iid_count_ge_floor_ge_half`:
  corresponding bound for the number of hits of an event `S` in `N` i.i.d. draws from a `PMF`.

## References

* R. Kaas, J. M. Buhrman, *Mean, Median and Mode in Binomial Distributions*,
  Statist. Neerlandica 34(1):13–18 (1980).
* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Section 3.1 (Lemma 3.4).
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-- Case 1 (`1 ≤ a ≤ b`): `∫_{a/(a+b)}^1 t^{a-1}(1-t)^b dt ≤ ∫_0^{a/(a+b)} t^{a-1}(1-t)^b dt`
via the Möbius substitutions `t = a u / (a u + b)` and `t = a / (a + b u)`. -/
private lemma beta_median_le_case {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) ≤
    ∫ t in (0 : ℝ)..(a : ℝ) / ((a : ℝ) + b), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) := by
  have haR : (0 : ℝ) < a := by positivity
  have hb1 : 1 ≤ b := le_trans ha hab
  have hbR : (0 : ℝ) < b := by positivity
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  have hN : (0 : ℝ) < (a : ℝ) + b := by positivity
  have hpow_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) = t ^ (a - 1) * (1 - t) ^ b := fun t _ _ => by
    rw [← Real.rpow_natCast t (a - 1), ← Real.rpow_natCast (1 - t) b, Nat.cast_sub ha,
      Nat.cast_one]
  have hL_eq :
      ∫ t in (0 : ℝ)..(a : ℝ) / ((a : ℝ) + b), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) =
      ∫ t in (0 : ℝ)..(a : ℝ) / ((a : ℝ) + b), t ^ (a - 1) * (1 - t) ^ b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by positivity)] at ht
    exact hpow_eq t ht.1 (ht.2.trans ((div_le_one hN).mpr (by linarith)))
  have hR_eq :
      ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) =
      ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ (a - 1) * (1 - t) ^ b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ((div_le_one hN).mpr (by linarith))] at ht
    exact hpow_eq t (le_trans (by positivity) ht.1) ht.2
  rw [hL_eq, hR_eq]
  let φ₁ : ℝ → ℝ := fun u => (a : ℝ) * u / ((a : ℝ) * u + b)
  let φ₁' : ℝ → ℝ := fun u => (a : ℝ) * b / ((a : ℝ) * u + b) ^ 2
  have hφ₁_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ₁ (φ₁' u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : 0 < (a : ℝ) * u + b := by nlinarith [hu.1]
    have hnum : HasDerivAt (fun w : ℝ => (a : ℝ) * w) ((a : ℝ) * 1) u :=
      (hasDerivAt_id u).const_mul (a : ℝ)
    have hden_d : HasDerivAt (fun w : ℝ => (a : ℝ) * w + b) ((a : ℝ) * 1 + 0) u :=
      hnum.add (hasDerivAt_const u (b : ℝ))
    have hd : HasDerivAt φ₁
        (((a : ℝ) * 1 * ((a : ℝ) * u + b) - (a : ℝ) * u * ((a : ℝ) * 1 + 0)) /
          ((a : ℝ) * u + b) ^ 2) u := hnum.div hden_d hden.ne'
    convert hd using 1
    dsimp only [φ₁']
    field_simp [hden.ne']
    ring
  have hL_sub :
      ∫ t in (0 : ℝ)..(a : ℝ) / ((a : ℝ) + b), t ^ (a - 1) * (1 - t) ^ b =
      (a : ℝ) ^ a * (b : ℝ) ^ (b + 1) *
        ∫ u in (0 : ℝ)..(1 : ℝ), u ^ (a - 1) / ((a : ℝ) * u + b) ^ (a + b + 1) := by
    have h0 : φ₁ 0 = 0 := by simp [φ₁]
    have h1 : φ₁ 1 = (a : ℝ) / ((a : ℝ) + b) := by simp [φ₁]
    conv_lhs => rw [← h0, ← h1]
    rw [← intervalIntegral.integral_comp_mul_deriv hφ₁_deriv
      (by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hden : 0 < (a : ℝ) * u + b := by nlinarith [hu.1]
        exact (continuousAt_const.div (((continuousAt_const.mul continuousAt_id).add
          continuousAt_const).pow 2) (pow_ne_zero 2 hden.ne')).continuousWithinAt)
      (by fun_prop)]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : (a : ℝ) * u + b ≠ 0 := by nlinarith [hu.1]
    have h1m : 1 - φ₁ u = (b : ℝ) / ((a : ℝ) * u + b) := by
      dsimp only [φ₁]; field_simp [hden]; ring
    change φ₁ u ^ (a - 1) * (1 - φ₁ u) ^ b * φ₁' u = _
    rw [h1m]
    dsimp only [φ₁, φ₁']
    rw [div_pow, div_pow, mul_pow]
    have hpow_a : (a : ℝ) ^ (a - 1) * (a : ℝ) = (a : ℝ) ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have hpow_b : (b : ℝ) ^ b * (b : ℝ) = (b : ℝ) ^ (b + 1) := by rw [← pow_succ]
    have hpow_d : ((a : ℝ) * u + b) ^ (a - 1) * ((a : ℝ) * u + b) ^ b *
        ((a : ℝ) * u + b) ^ 2 = ((a : ℝ) * u + b) ^ (a + b + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    field_simp [hden]
    rw [← hpow_a, ← hpow_b, ← hpow_d]
    ring
  let φ₂ : ℝ → ℝ := fun u => (a : ℝ) / ((a : ℝ) + b * u)
  let φ₂' : ℝ → ℝ := fun u => -((a : ℝ) * b) / ((a : ℝ) + b * u) ^ 2
  have hφ₂_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ₂ (φ₂' u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : 0 < (a : ℝ) + b * u := by nlinarith [hu.1]
    have hnum : HasDerivAt (fun _ : ℝ => (a : ℝ)) 0 u := hasDerivAt_const u (a : ℝ)
    have hden_d : HasDerivAt (fun w : ℝ => (a : ℝ) + b * w) (0 + (b : ℝ) * 1) u :=
      (hasDerivAt_const u (a : ℝ)).add ((hasDerivAt_id u).const_mul (b : ℝ))
    have hd : HasDerivAt φ₂
        ((0 * ((a : ℝ) + b * u) - (a : ℝ) * (0 + (b : ℝ) * 1)) / ((a : ℝ) + b * u) ^ 2) u :=
      hnum.div hden_d hden.ne'
    convert hd using 1
    dsimp only [φ₂']
    field_simp [hden.ne']
    ring
  have hR_sub :
      ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ (a - 1) * (1 - t) ^ b =
      (a : ℝ) ^ a * (b : ℝ) ^ (b + 1) *
        ∫ u in (0 : ℝ)..(1 : ℝ), u ^ b / ((a : ℝ) + b * u) ^ (a + b + 1) := by
    have h0 : φ₂ 0 = 1 := by simp [φ₂, haR.ne']
    have h1 : φ₂ 1 = (a : ℝ) / ((a : ℝ) + b) := by simp [φ₂]
    have hsymm :
        ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ (a - 1) * (1 - t) ^ b =
        -(∫ t in φ₂ 0..φ₂ 1, t ^ (a - 1) * (1 - t) ^ b) := by
      rw [h0, h1, intervalIntegral.integral_symm]
    rw [hsymm]
    rw [← intervalIntegral.integral_comp_mul_deriv hφ₂_deriv
        (by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hden : 0 < (a : ℝ) + b * u := by nlinarith [hu.1]
          exact (continuousAt_const.div ((continuousAt_const.add
            (continuousAt_const.mul continuousAt_id)).pow 2)
            (pow_ne_zero 2 hden.ne')).continuousWithinAt)
        (by fun_prop)]
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : (a : ℝ) + b * u ≠ 0 := by nlinarith [hu.1]
    have h1m : 1 - φ₂ u = (b : ℝ) * u / ((a : ℝ) + b * u) := by
      dsimp only [φ₂]; field_simp [hden]; ring
    change -(φ₂ u ^ (a - 1) * (1 - φ₂ u) ^ b * φ₂' u) = _
    rw [h1m]
    dsimp only [φ₂, φ₂']
    rw [div_pow, div_pow, mul_pow]
    have hpow_a : (a : ℝ) ^ (a - 1) * (a : ℝ) = (a : ℝ) ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have hpow_b : (b : ℝ) ^ b * (b : ℝ) = (b : ℝ) ^ (b + 1) := by rw [← pow_succ]
    have hpow_d : ((a : ℝ) + b * u) ^ (a - 1) * ((a : ℝ) + b * u) ^ b *
        ((a : ℝ) + b * u) ^ 2 = ((a : ℝ) + b * u) ^ (a + b + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    field_simp [hden]
    rw [← hpow_a, ← hpow_b, ← hpow_d]
    ring
  rw [hL_sub, hR_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : 0 < (a : ℝ) + b * u := by nlinarith [hu.1]
    exact ((continuousAt_id.pow b).div ((continuousAt_const.add
      (continuousAt_const.mul continuousAt_id)).pow (a + b + 1))
      (pow_ne_zero _ hden.ne')).continuousWithinAt
  · refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hden : 0 < (a : ℝ) * u + b := by nlinarith [hu.1]
    exact ((continuousAt_id.pow (a - 1)).div (((continuousAt_const.mul continuousAt_id).add
      continuousAt_const).pow (a + b + 1)) (pow_ne_zero _ hden.ne')).continuousWithinAt
  · intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · rw [zero_pow (Nat.ne_of_gt hb1), zero_div]
      positivity
    · let A : ℝ := (a : ℝ)
      let B : ℝ := (b : ℝ)
      have hden1 : 0 < A * u + B := by nlinarith
      have hden2 : 0 < A + B * u := by nlinarith
      have hposL : 0 < u ^ (a - 1) / (A * u + B) ^ (a + b + 1) := by positivity
      have hposR : 0 < u ^ b / (A + B * u) ^ (a + b + 1) := by positivity
      rw [← Real.log_le_log_iff hposR hposL]
      let h : ℝ → ℝ := fun v =>
        ((a : ℝ) - 1 - b) * Real.log v + ((a : ℝ) + b + 1) * Real.log ((A + B * v) / (A * v + B))
      have hh_eq : Real.log (u ^ (a - 1) / (A * u + B) ^ (a + b + 1)) -
          Real.log (u ^ b / (A + B * u) ^ (a + b + 1)) = h u := by
        dsimp only [h]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_div hden2.ne' hden1.ne']
        simp only [Nat.cast_sub ha, Nat.cast_one, Nat.cast_add]
        ring
      suffices hnonneg : 0 ≤ h u by linarith
      have hh_deriv : ∀ v : ℝ, 0 < v →
          HasDerivAt h
            (((A - 1 - B) / v) +
              (A + B + 1) * ((B ^ 2 - A ^ 2) / ((A + B * v) * (A * v + B)))) v := by
        intro v hv0
        have hd1 : 0 < A * v + B := by nlinarith
        have hd2 : 0 < A + B * v := by nlinarith
        have hquot : HasDerivAt (fun w => (A + B * w) / (A * w + B))
            ((B ^ 2 - A ^ 2) / (A * v + B) ^ 2) v := by
          have hnum : HasDerivAt (fun w => A + B * w) (0 + B * 1) v :=
            (hasDerivAt_const v A).add ((hasDerivAt_id v).const_mul B)
          have hden : HasDerivAt (fun w => A * w + B) (A * 1 + 0) v :=
            ((hasDerivAt_id v).const_mul A).add (hasDerivAt_const v B)
          have hd : HasDerivAt (fun w => (A + B * w) / (A * w + B))
              (((0 + B * 1) * (A * v + B) - (A + B * v) * (A * 1 + 0)) / (A * v + B) ^ 2) v :=
            hnum.div hden hd1.ne'
          convert hd using 1; field_simp [hd1.ne']; ring
        have hlogq := hquot.log (div_pos hd2 hd1).ne'
        have hh' := ((Real.hasDerivAt_log hv0.ne').const_mul ((a : ℝ) - 1 - b)).add
          (hlogq.const_mul ((a : ℝ) + b + 1))
        convert hh' using 1
        field_simp [hv0.ne', hd1.ne', hd2.ne']
        dsimp only [A, B]; ring
      have hanti : AntitoneOn h (Set.Icc u 1) :=
        antitoneOn_of_deriv_nonpos (convex_Icc u 1)
          (fun v hv => (hh_deriv v (lt_of_lt_of_le hu0 hv.1)).continuousAt.continuousWithinAt)
          (fun v hv => (hh_deriv v (lt_of_lt_of_le hu0 (interior_subset hv).1)).differentiableAt
            |>.differentiableWithinAt)
          (fun v hv => by
            rw [interior_Icc] at hv
            have hv0 : 0 < v := lt_trans hu0 hv.1
            have hd1 : 0 < A * v + B := by nlinarith
            have hd2 : 0 < A + B * v := by nlinarith
            rw [(hh_deriv v hv0).deriv]
            have hden_ge : v * (A + B) ^ 2 ≤ (A + B * v) * (A * v + B) := by
              nlinarith [sq_nonneg (1 - v), mul_pos haR hbR]
            have hBA : 0 ≤ B ^ 2 - A ^ 2 := by nlinarith
            have hfrac : (B ^ 2 - A ^ 2) / ((A + B * v) * (A * v + B)) ≤
                (B ^ 2 - A ^ 2) / (v * (A + B) ^ 2) :=
              div_le_div_of_nonneg_left hBA (by positivity) hden_ge
            have hbd : (A - 1 - B) / v +
                (A + B + 1) * ((B ^ 2 - A ^ 2) / ((A + B * v) * (A * v + B))) ≤
                (A - 1 - B) / v + (A + B + 1) * ((B ^ 2 - A ^ 2) / (v * (A + B) ^ 2)) := by
              gcongr
            refine hbd.trans ?_
            have hAB : A + B ≠ 0 := hN.ne'
            have hfin : (A - 1 - B) / v + (A + B + 1) * ((B ^ 2 - A ^ 2) / (v * (A + B) ^ 2)) =
                -(2 * A) / (v * (A + B)) := by
              field_simp [hv0.ne', hAB]; ring
            rw [hfin]
            exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have h10 : h 1 = 0 := by
        have hAB : A + B ≠ 0 := hN.ne'
        have hdiv : (A + B * 1) / (A * 1 + B) = 1 := by
          rw [mul_one, mul_one, div_self hAB]
        simp only [h, hdiv, Real.log_one, mul_zero, add_zero]
      rw [← h10]
      exact hanti ⟨le_rfl, hu.2⟩ ⟨hu.2, le_rfl⟩ hu.2

/-- Case 2 (`1 ≤ b < a`): reflect `[x₀, 1]` into `[2 x₀ - 1, x₀] ⊆ [0, x₀]`
around `x₀ = a / (a + b)`. -/
private lemma beta_median_gt_case {a b : ℕ} (hb : 1 ≤ b) (hba : b < a) :
    ∫ t in (a : ℝ) / ((a : ℝ) + b)..(1 : ℝ), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) ≤
    ∫ t in (0 : ℝ)..(a : ℝ) / ((a : ℝ) + b), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) := by
  have ha : 1 ≤ a := by omega
  have ha_ge : b + 1 ≤ a := hba
  have haR : (0 : ℝ) < a := by positivity
  have hbR : (0 : ℝ) < b := by positivity
  have hN : (0 : ℝ) < (a : ℝ) + b := by positivity
  let x0 : ℝ := (a : ℝ) / ((a : ℝ) + b)
  let r : ℝ := (b : ℝ) / ((a : ℝ) + b)
  have hx0_pos : 0 < x0 := div_pos haR hN
  have hx0_add : x0 + r = 1 := by dsimp only [x0, r]; field_simp [hN.ne']
  have hr_pos : 0 < r := div_pos hbR hN
  have hrx0 : r < x0 := div_lt_div_of_pos_right (Nat.cast_lt.mpr hba) hN
  have hpow_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) = t ^ (a - 1) * (1 - t) ^ b := fun t _ _ => by
    rw [← Real.rpow_natCast t (a - 1), ← Real.rpow_natCast (1 - t) b, Nat.cast_sub ha,
      Nat.cast_one]
  have hL_eq :
      ∫ t in (0 : ℝ)..x0, t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) =
      ∫ t in (0 : ℝ)..x0, t ^ (a - 1) * (1 - t) ^ b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by positivity)] at ht
    exact hpow_eq t ht.1 (ht.2.trans (by linarith))
  have hR_eq :
      ∫ t in x0..(1 : ℝ), t ^ ((a : ℝ) - 1) * (1 - t) ^ (b : ℝ) =
      ∫ t in x0..(1 : ℝ), t ^ (a - 1) * (1 - t) ^ b := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : x0 ≤ 1)] at ht
    exact hpow_eq t (le_trans (by positivity) ht.1) ht.2
  rw [hL_eq, hR_eq]
  let f : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ b
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hsplit : ∫ t in (0 : ℝ)..x0, f t =
      (∫ t in (0 : ℝ)..(x0 - r), f t) + ∫ t in (x0 - r)..x0, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hnonneg_tail : 0 ≤ ∫ t in (0 : ℝ)..(x0 - r), f t := by
    refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
    dsimp only [f]
    exact mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (by linarith [ht.2]) _)
  have hLeft : ∫ t in (x0 - r)..x0, f t = ∫ s in (0 : ℝ)..r, f (x0 - s) := by
    have h := intervalIntegral.integral_comp_sub_left f x0 (a := 0) (b := r)
    rw [sub_zero] at h
    exact h.symm
  have hRight : ∫ t in x0..(1 : ℝ), f t = ∫ s in (0 : ℝ)..r, f (x0 + s) := by
    have h := intervalIntegral.integral_comp_add_left f x0 (a := 0) (b := r)
    rw [add_zero, hx0_add] at h
    exact h.symm
  suffices hmid : ∫ s in (0 : ℝ)..r, f (x0 + s) ≤ ∫ s in (0 : ℝ)..r, f (x0 - s) by
    linarith [hsplit, hnonneg_tail, hLeft, hRight]
  refine intervalIntegral.integral_mono_on hr_pos.le
    ((hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    ((hf_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _) ?_
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hsr
  · dsimp only [f]
    have h1 : 1 - (x0 + r) = 0 := by linarith
    rw [h1, zero_pow (Nat.ne_of_gt hb), mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · have hl1 : 0 < x0 - s := by linarith
    have hl2 : 0 < 1 - (x0 - s) := by linarith [hs.1, hx0_add, hr_pos]
    have hr1 : 0 < x0 + s := by linarith [hs.1]
    have hr2 : 0 < 1 - (x0 + s) := by linarith
    have hfL_pos : 0 < f (x0 - s) := by dsimp only [f]; positivity
    have hfR_pos : 0 < f (x0 + s) := by dsimp only [f]; positivity
    rw [← Real.log_le_log_iff hfR_pos hfL_pos]
    let φ : ℝ → ℝ := fun u =>
      ((a : ℝ) - 1) * (Real.log (x0 - u) - Real.log (x0 + u)) +
      (b : ℝ) * (Real.log (r + u) - Real.log (r - u))
    have hφ_eq : Real.log (f (x0 - s)) - Real.log (f (x0 + s)) = φ s := by
      dsimp only [f, φ]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Nat.cast_sub ha, Nat.cast_one]
      have h1a : 1 - (x0 - s) = r + s := by linarith
      have h1b : 1 - (x0 + s) = r - s := by linarith
      rw [h1a, h1b]
      ring
    suffices hφ_nn : 0 ≤ φ s by linarith
    have hφ_deriv : ∀ u : ℝ, 0 ≤ u → u < r →
        HasDerivAt φ
          (2 * ((a : ℝ) * (b : ℝ) ^ 2 +
            ((a : ℝ) ^ 2 - (a : ℝ) - (b : ℝ) ^ 2) * (((a : ℝ) + b) * u) ^ 2) /
            (((a : ℝ) + b) ^ 3 * (x0 ^ 2 - u ^ 2) * (r ^ 2 - u ^ 2))) u := by
      intro u hu0 hur
      have h1 : x0 - u ≠ 0 := by linarith
      have h2 : x0 + u ≠ 0 := by linarith
      have h3 : r + u ≠ 0 := by linarith
      have h4 : r - u ≠ 0 := by linarith
      have hden1 : 0 < x0 ^ 2 - u ^ 2 := by nlinarith
      have hden2 : 0 < r ^ 2 - u ^ 2 := by nlinarith
      have hd1 : HasDerivAt (fun w => Real.log (x0 - w)) (-1 / (x0 - u)) u := by
        have hlin : HasDerivAt (fun w => x0 - w) (0 - 1) u :=
          (hasDerivAt_const u x0).sub (hasDerivAt_id u)
        convert hlin.log h1 using 1; ring
      have hd2 : HasDerivAt (fun w => Real.log (x0 + w)) (1 / (x0 + u)) u := by
        have hlin : HasDerivAt (fun w => x0 + w) (0 + 1) u :=
          (hasDerivAt_const u x0).add (hasDerivAt_id u)
        convert hlin.log h2 using 1; ring
      have hd3 : HasDerivAt (fun w => Real.log (r + w)) (1 / (r + u)) u := by
        have hlin : HasDerivAt (fun w => r + w) (0 + 1) u :=
          (hasDerivAt_const u r).add (hasDerivAt_id u)
        convert hlin.log h3 using 1; ring
      have hd4 : HasDerivAt (fun w => Real.log (r - w)) (-1 / (r - u)) u := by
        have hlin : HasDerivAt (fun w => r - w) (0 - 1) u :=
          (hasDerivAt_const u r).sub (hasDerivAt_id u)
        convert hlin.log h4 using 1; ring
      have hφd := ((hd1.sub hd2).const_mul ((a : ℝ) - 1)).add ((hd3.sub hd4).const_mul (b : ℝ))
      convert hφd using 1
      field_simp [h1, h2, h3, h4, hden1.ne', hden2.ne', hN.ne']
      dsimp only [x0, r]
      field_simp [hN.ne']
      ring
    have hmono : MonotoneOn φ (Set.Icc 0 s) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun u hu => (hφ_deriv u hu.1 (lt_of_le_of_lt hu.2 hsr)).continuousAt.continuousWithinAt)
        (fun u hu => (hφ_deriv u (interior_subset hu).1
          (lt_of_le_of_lt (interior_subset hu).2 hsr)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [interior_Icc] at hu
          have hur : u < r := lt_trans hu.2 hsr
          rw [(hφ_deriv u hu.1.le hur).deriv]
          have hden1 : 0 < x0 ^ 2 - u ^ 2 := by nlinarith [hu.1, hur, hrx0, hx0_pos]
          have hden2 : 0 < r ^ 2 - u ^ 2 := by nlinarith [hu.1, hur, hr_pos]
          have hcoeff : 0 ≤ (a : ℝ) ^ 2 - (a : ℝ) - (b : ℝ) ^ 2 := by
            have ha_geR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha_ge
            nlinarith
          exact div_nonneg (by positivity) (by positivity))
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [← hφ0]
    exact hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1

/-- **Kaas–Buhrman (1980) binomial median theorem**:
For all `N : ℕ` and `P ∈ [0, 1]`, `Pr[Bin(N, P) ≥ ⌊N P⌋] ≥ 1 / 2`. -/
theorem binomial_ge_floor_mean_ge_half (N : ℕ) (P : I) :
    (1 : ℝ) / 2 ≤ (ProbabilityTheory.binomial N P).real {k : ℕ | ⌊(N : ℝ) * (P : ℝ)⌋₊ ≤ k} := by
  set k : ℕ := ⌊(N : ℝ) * (P : ℝ)⌋₊
  by_cases hk0 : k = 0
  · have hset : {j : ℕ | k ≤ j} = Set.univ := by ext j; simp [hk0]
    rw [hset, MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    norm_num
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_le_NP : (k : ℝ) ≤ (N : ℝ) * (P : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) P.2.1)
    have hk_le_N : k ≤ N := by
      have : (k : ℝ) ≤ (N : ℝ) := hk_le_NP.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) P.2.2)
      exact_mod_cast this
    by_cases hkN : k = N
    · have hNpos : (0 : ℝ) < N := by
        have : 1 ≤ N := hkN ▸ hk_pos
        positivity
      have hP1 : (P : ℝ) = 1 :=
        le_antisymm P.2.2 (by nlinarith [show (k : ℝ) = N by exact_mod_cast hkN])
      have hPeq : P = 1 := Subtype.ext hP1
      rw [hPeq, hkN]
      have htail := TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta
        (n := N) (m := N) 1
      rw [htail]
      simp only [Set.Icc.coe_one, sub_self, zero_add]
      rw [TauCeti.regularizedIncompleteBeta_one_right (by positivity) zero_le_one le_rfl,
        Real.one_rpow]
      norm_num
    · have hlt : k < N := lt_of_le_of_ne hk_le_N hkN
      let b : ℕ := N - k
      have hb : 1 ≤ b := by omega
      have hN_eq : N = k + b := by omega
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      let p0 : I := ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) hNpos.le,
        (div_le_one hNpos).mpr (Nat.cast_le.mpr hk_le_N)⟩
      have hp0_le_P : (p0 : ℝ) ≤ (P : ℝ) := (div_le_iff₀ hNpos).mpr (by linarith)
      have hdom := Cslib.Probability.binomial_stochasticallyDominates_of_le N hp0_le_P
      have hmono_tail :
          (ProbabilityTheory.binomial N p0).real {j : ℕ | k ≤ j} ≤
          (ProbabilityTheory.binomial N P).real {j : ℕ | k ≤ j} := by
        have hIci := hdom.Ici_le k
        exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hIci
      refine le_trans ?_ hmono_tail
      rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta]
      have hb_cast : (N : ℝ) - (k : ℝ) + 1 = (b : ℝ) + 1 := by
        rw [hN_eq]; push_cast; ring
      rw [hb_cast]
      have hkR : (0 : ℝ) < k := by positivity
      have hb1R : (0 : ℝ) < (b : ℝ) + 1 := by positivity
      rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hkR hb1R p0.2]
      have hbeta_pos : 0 < ProbabilityTheory.beta (k : ℝ) ((b : ℝ) + 1) :=
        ProbabilityTheory.beta_pos hkR hb1R
      have hbeta_eq : ProbabilityTheory.beta (k : ℝ) ((b : ℝ) + 1) =
          ∫ t in (0 : ℝ)..(1 : ℝ), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ) := by
        have h1 := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hkR hb1R
          (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
        have hreg1 : TauCeti.regularizedIncompleteBeta (k : ℝ) ((b : ℝ) + 1) 1 = 1 := by
          have := TauCeti.regularizedIncompleteBeta_symm hkR hb1R 1
          rw [sub_self] at this
          have h0 : TauCeti.regularizedIncompleteBeta ((b : ℝ) + 1) (k : ℝ) 0 = 0 := by
            rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hb1R hkR ⟨le_rfl, zero_le_one⟩]
            simp
          linarith
        rw [hreg1] at h1
        have h1' := (eq_div_iff hbeta_pos.ne').mp h1
        simpa [add_sub_cancel_right] using h1'
      rw [div_le_div_iff₀ two_pos hbeta_pos, one_mul, add_sub_cancel_right, hbeta_eq]
      have hInt :
          ∫ t in (0 : ℝ)..(1 : ℝ), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ) =
          (∫ t in (0 : ℝ)..(p0 : ℝ), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ)) +
          ∫ t in (p0 : ℝ)..(1 : ℝ), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ) := by
        have hcont : ContinuousOn (fun t : ℝ => t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ))
            (Set.Icc 0 1) := by
          have hEqOn : Set.EqOn (fun t : ℝ => t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ))
              (fun t : ℝ => t ^ (k - 1) * (1 - t) ^ b) (Set.Icc 0 1) := by
            intro t _
            dsimp only
            rw [← Real.rpow_natCast t (k - 1), ← Real.rpow_natCast (1 - t) b,
              Nat.cast_sub hk_pos, Nat.cast_one]
          exact (Continuous.continuousOn (by fun_prop)).congr hEqOn
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.mono (by rw [Set.uIcc_of_le p0.2.1]; exact Set.Icc_subset_Icc_right p0.2.2)
            |>.intervalIntegrable)
          (hcont.mono (by rw [Set.uIcc_of_le p0.2.2]; exact Set.Icc_subset_Icc_left p0.2.1)
            |>.intervalIntegrable)).symm
      rw [hInt]
      have hp0_val : (p0 : ℝ) = (k : ℝ) / ((k : ℝ) + b) := by
        dsimp only [p0]; rw [hN_eq]; push_cast; rfl
      rw [hp0_val]
      have hcmp :
          ∫ t in (k : ℝ) / ((k : ℝ) + b)..(1 : ℝ), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ) ≤
          ∫ t in (0 : ℝ)..(k : ℝ) / ((k : ℝ) + b), t ^ ((k : ℝ) - 1) * (1 - t) ^ (b : ℝ) := by
        rcases le_or_gt k b with hle | hgt
        · exact beta_median_le_case hk_pos hle
        · exact beta_median_gt_case hb hgt
      linarith

/-- Bridge from `binomial_ge_floor_mean_ge_half` to `Cslib.Probability.PMF.iid`:
if each i.i.d. draw hits event `S` with probability at least `P`, then among `N` i.i.d. draws,
at least `⌊N P⌋` land in `S` with probability at least `1 / 2`. -/
theorem iid_count_ge_floor_ge_half {α : Type*} [Finite α] [DecidableEq α] (q : PMF α)
    (S : Finset α) (N : ℕ) {P : ℝ} (hP0 : 0 ≤ P)
    (hP_le : P ≤ (q.toOuterMeasure (S : Set α)).toReal) :
    (1 : ℝ) / 2 ≤
      ((Cslib.Probability.PMF.iid q N).toOuterMeasure
        {ω : Fin N → α |
          ⌊(N : ℝ) * P⌋₊ ≤ #(Finset.univ.filter fun i : Fin N => ω i ∈ S)}).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hP1 : P ≤ 1 := hP_le.trans (by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one q (S : Set α)))
  let P_I : I := ⟨P, hP0, hP1⟩
  let qS : ℝ := (q.toOuterMeasure (S : Set α)).toReal
  have hqS0 : 0 ≤ qS := ENNReal.toReal_nonneg
  have hqS1 : qS ≤ 1 := by
    simpa [qS] using ENNReal.toReal_mono ENNReal.one_ne_top
      (Cslib.Probability.PMF.toOuterMeasure_le_one q (S : Set α))
  let qS_I : I := ⟨qS, hqS0, hqS1⟩
  have hlaw :
      ((Cslib.Probability.PMF.iid q N).toOuterMeasure
        {ω : Fin N → α | ⌊(N : ℝ) * P⌋₊ ≤ #(Finset.univ.filter fun i : Fin N => ω i ∈ S)}).toReal =
      (ProbabilityTheory.binomial N qS_I).real {k : ℕ | ⌊(N : ℝ) * P⌋₊ ≤ k} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hbin_sum :
        (ProbabilityTheory.binomial N qS_I).real {k : ℕ | ⌊(N : ℝ) * P⌋₊ ≤ k} =
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
          (N.choose k : ℝ) * qS ^ k * (1 - qS) ^ (N - k) := by
      have hreg := TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta
        (n := N) (m := ⌊(N : ℝ) * P⌋₊) qS_I
      have hsum := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
        (n := N) (m := ⌊(N : ℝ) * P⌋₊) qS_I
      rw [hreg, ← hsum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hbin_sum]
    let Aof : (Fin N → α) → Finset (Fin N) := fun ω => Finset.univ.filter fun i => ω i ∈ S
    have hfiber_sum : ∀ A : Finset (Fin N),
        ∑ ω ∈ Finset.univ.filter (fun ω => Aof ω = A),
          ((Cslib.Probability.PMF.iid q N) ω).toReal =
        qS ^ #A * (1 - qS) ^ (N - #A) := by
      intro A
      have hrew : ∀ ω ∈ Finset.univ.filter (fun ω => Aof ω = A),
          ((Cslib.Probability.PMF.iid q N) ω).toReal =
          ∏ i : Fin N, (q (ω i)).toReal *
            (if i ∈ A then (if ω i ∈ S then 1 else 0) else (if ω i ∉ S then 1 else 0)) := by
        intro ω hω
        have hA : Aof ω = A := (Finset.mem_filter.mp hω).2
        rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ A
        · have hmem : ω i ∈ S := by
            rw [← hA] at hi; exact (Finset.mem_filter.mp hi).2
          simp [hi, hmem]
        · have hnmem : ω i ∉ S := by
            rw [← hA] at hi; simpa [Aof] using hi
          simp [hi, hnmem]
      rw [Finset.sum_congr rfl hrew]
      have hext :
          ∑ ω ∈ Finset.univ.filter (fun ω => Aof ω = A),
            ∏ i : Fin N, (q (ω i)).toReal *
              (if i ∈ A then (if ω i ∈ S then 1 else 0) else (if ω i ∉ S then 1 else 0)) =
          ∑ ω : Fin N → α,
            ∏ i : Fin N, (q (ω i)).toReal *
              (if i ∈ A then (if ω i ∈ S then 1 else 0) else (if ω i ∉ S then 1 else 0)) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro ω _ hnot
        have hne : Aof ω ≠ A := by simpa using hnot
        have hex : ∃ i : Fin N, (i ∈ A ∧ ω i ∉ S) ∨ (i ∉ A ∧ ω i ∈ S) := by
          by_contra hall
          push Not at hall
          apply hne
          ext i
          simp only [Aof, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by_contra fun hi => (hall i).2 hi h,
            fun h => (hall i).1 h⟩
        obtain ⟨i, ⟨hi, hn⟩ | ⟨hi, hm⟩⟩ := hex
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hn])
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hm])
      rw [hext]
      rw [← Fintype.prod_sum (fun (i : Fin N) (a : α) =>
        (q a).toReal * (if i ∈ A then (if a ∈ S then 1 else 0) else (if a ∉ S then 1 else 0)))]
      have hfactor : ∀ i : Fin N,
          ∑ a : α, (q a).toReal *
            (if i ∈ A then (if a ∈ S then 1 else 0) else (if a ∉ S then 1 else 0)) =
          if i ∈ A then qS else 1 - qS := fun i => by
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero]
          dsimp only [qS]
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun a _ => by simp
        · simp only [hi, ↓reduceIte, mul_ite, mul_one, mul_zero]
          have hcompl : ∑ a : α, (if a ∉ S then (q a).toReal else 0) =
              1 - ∑ a : α, (if a ∈ S then (q a).toReal else 0) := by
            have htot := Cslib.Probability.PMF.sum_toReal q
            have hadd : ∑ a : α, (if a ∈ S then (q a).toReal else 0) +
                ∑ a : α, (if a ∉ S then (q a).toReal else 0) = ∑ a : α, (q a).toReal := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
            linarith
          rw [hcompl]
          dsimp only [qS]
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          congr 1; refine Finset.sum_congr rfl fun a _ => by simp
      simp_rw [hfactor, Finset.prod_ite, Finset.prod_const]
      have hc1 : #(Finset.univ.filter fun i : Fin N => i ∈ A) = #A := by simp
      have hc2 : #(Finset.univ.filter fun i : Fin N => i ∉ A) = N - #A := by
        have := Finset.card_compl A
        simpa [Finset.filter_not, Finset.sdiff_eq_inter_compl] using this
      rw [hc1, hc2]
    have hstep1 :
        ∑ ω : Fin N → α,
          (if ω ∈ {ω : Fin N → α | ⌊(N : ℝ) * P⌋₊ ≤ #(Finset.univ.filter fun i : Fin N => ω i ∈ S)}
            then ((Cslib.Probability.PMF.iid q N) ω).toReal else 0) =
        ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A => ⌊(N : ℝ) * P⌋₊ ≤ #A),
          qS ^ #A * (1 - qS) ^ (N - #A) := by
      have hite :
          ∑ ω : Fin N → α,
            (if ω ∈ {ω : Fin N → α |
                ⌊(N : ℝ) * P⌋₊ ≤ #(Finset.univ.filter fun i : Fin N => ω i ∈ S)}
              then ((Cslib.Probability.PMF.iid q N) ω).toReal else 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → α => ⌊(N : ℝ) * P⌋₊ ≤ #(Aof ω)),
            ((Cslib.Probability.PMF.iid q N) ω).toReal := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp only [Set.mem_ofPred_eq, Aof]
      rw [hite]
      have hbiU :
          Finset.univ.filter (fun ω : Fin N → α => ⌊(N : ℝ) * P⌋₊ ≤ #(Aof ω)) =
          ((Finset.univ : Finset (Finset (Fin N))).filter (fun A => ⌊(N : ℝ) * P⌋₊ ≤ #A)).biUnion
            (fun A => Finset.univ.filter (fun ω => Aof ω = A)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun h => ⟨Aof ω, h, rfl⟩, fun ⟨A, hA, hEq⟩ => hEq ▸ hA⟩
      rw [hbiU, Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun A _ => hfiber_sum A
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hstep2 :
        ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A => ⌊(N : ℝ) * P⌋₊ ≤ #A),
          qS ^ #A * (1 - qS) ^ (N - #A) =
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
            qS ^ k * (1 - qS) ^ (N - k) := by
      have hcard_eq :
          ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
            ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
              qS ^ k * (1 - qS) ^ (N - k) =
          ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
            ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
              qS ^ #A * (1 - qS) ^ (N - #A) := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A hA => ?_
        rw [(Finset.mem_powersetCard.mp hA).2]
      rw [hcard_eq]
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨k, ⟨_, hk⟩, hEq⟩
          omega
        · intro h
          refine ⟨#A, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A), h⟩, rfl⟩
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro A h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    have hstep3 :
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
          ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
            qS ^ k * (1 - qS) ^ (N - k) =
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => ⌊(N : ℝ) * P⌋₊ ≤ k),
          (N.choose k : ℝ) * qS ^ k * (1 - qS) ^ (N - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    refine Eq.trans ?_ (hstep1.trans (hstep2.trans hstep3))
    refine Finset.sum_congr rfl fun _ _ => by congr 1
  rw [hlaw]
  have hdom := Cslib.Probability.binomial_stochasticallyDominates_of_le N
    (p := P_I) (q := qS_I) hP_le
  have hIci := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (hdom.Ici_le ⌊(N : ℝ) * P⌋₊)
  exact (binomial_ge_floor_mean_ge_half N P_I).trans hIci

end Papers.arxiv_2404_03813
