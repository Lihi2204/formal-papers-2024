module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwen Qiu, Bohao Ma, Andre Milzarek,
   "Convergence of SGD with momentum in the nonconvex case: A time window-based analysis",
   arXiv:2405.16954, https://arxiv.org/abs/2405.16954. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16954.ChungRates
public import Papers.arxiv_2405_16954.IterateConvergence
public import Papers.arxiv_2405_16954.ScheduleRates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rate Setup and Polynomial-Clock Rates (`arXiv:2405.16954`)

This module formalizes the Łojasiewicz merit-constant predicate `HasMeritLojasiewiczAt`, the
shared trajectory KL recursion (`merit_sub_kl_recursion`), linear clock bounds along time windows,
the block-to-iterate rate transfer helper (`window_to_iterate_rates_of_bound`), and Part `(a)` of
Theorem `thm:convergence-rate` (`convergence_rate_rpow_pathwise`, `convergence_rate_rpow`) from
Junwen Qiu, Bohao Ma, and Andre Milzarek, *Convergence of SGD with momentum in the nonconvex
setting: A time window-based analysis*, `arXiv:2405.16954` (2024).

## Main declarations

* `Papers.arxiv_2405_16954.HasMeritLojasiewiczAt`: quantitative merit Łojasiewicz condition
  with explicit constant `C > 0` from `lem:mer-kl`.
* `Papers.arxiv_2405_16954.merit_smooth_lojasiewicz_at_exists`: existence of `C > 0` witnessing
  `HasMeritLojasiewiczAt f L lam x₀ θ C`.
* `Papers.arxiv_2405_16954.merit_sub_kl_recursion`,
  `Papers.arxiv_2405_16954.window_to_iterate_rates_of_bound`: shared KL recursion and time-window
  transfer estimates for Section 6.
* `Papers.arxiv_2405_16954.convergence_rate_rpow_pathwise`,
  `Papers.arxiv_2405_16954.convergence_rate_rpow`: Part `(a)` of `thm:convergence-rate`
  (`g(x) = x^r`, `r > 1/2`), proving `‖x^k - x^*‖ = O(Δ_k^{-φ(θ)})` and
  `max(|f(x^k) - f(x^*)|, ‖∇f(x^k)‖^2) = O(Δ_k^{-ψ(θ)})` almost surely on `boundedSubseqEvent x`.

## Source correspondence

* `\label{thm:convergence-rate}` (a) (`sgdm.tex`, lines 837–849,
  1420–1626): `convergence_rate_rpow_pathwise`, `convergence_rate_rpow`.

## Formalization Notes

None. Step 5 optimizes `ϑ = max θ ((1 + 2 * r) / (4 * r))` directly against
`(1 - ϑ) * ratePsi r θ` and `2 * r * ϑ - 1`, avoiding the minor notation slip `ψ(ϑ)` in
`sgdm.tex` line 1600.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2405_16954

section ScalarRateHelpers

lemma rpow_add_le_two_mul_rpow_add {p a b : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp1).2 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have hmul := mul_le_mul_of_nonneg_left hconv hpow_pos.le
  have hlhs : (2 : ℝ) ^ p * (1 / 2 * a + 1 / 2 * b) ^ p = (a + b) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  have h2p_div : (2 : ℝ) ^ p * (1 / 2 : ℝ) ≤ 2 := by
    have hsub : (2 : ℝ) ^ p * (1 / 2 : ℝ) = (2 : ℝ) ^ (p - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_neg_one]
      ring
    rw [hsub]
    calc (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hrhs : (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) ≤ 2 * (a ^ p + b ^ p) := by
    calc (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p)
        = ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by ring
      _ ≤ 2 * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_right h2p_div (add_nonneg (Real.rpow_nonneg ha p)
            (Real.rpow_nonneg hb p))
  linarith

private lemma rpow_convex_tangent_le {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hy : 0 ≤ y) :
    x ^ p + p * x ^ (p - 1) * (y - x) ≤ y ^ p := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc x y) := fun t ht ↦
      (ContinuousAt.rpow_const continuousAt_id
        (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ by
        simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl (hx.trans ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hxy hcont hderiv
    have hxp : x ^ (p - 1) ≤ c ^ (p - 1) :=
      Real.rpow_le_rpow hx.le hc.1.le (by linarith)
    have heq : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) :=
      (div_eq_iff (sub_ne_zero.mpr hxy.ne')).mp hslope.symm
    have hmul : p * x ^ (p - 1) * (y - x) ≤ p * c ^ (p - 1) * (y - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxp (by linarith))
        (sub_nonneg.mpr hxy.le)
    linarith
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc y x) := fun t _ ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inr (by linarith))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
      fun t ht ↦ by
        simpa using (hasDerivAt_id t).rpow_const (p := p) (Or.inl (lt_of_le_of_lt hy ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hyx hcont hderiv
    have hcx : c ^ (p - 1) ≤ x ^ (p - 1) :=
      Real.rpow_le_rpow (lt_of_le_of_lt hy hc.1).le hc.2.le (by linarith)
    have heq : x ^ p - y ^ p = p * c ^ (p - 1) * (x - y) :=
      (div_eq_iff (sub_ne_zero.mpr hyx.ne')).mp hslope.symm
    have hmul : p * c ^ (p - 1) * (x - y) ≤ p * x ^ (p - 1) * (x - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcx (by linarith))
        (sub_nonneg.mpr hyx.le)
    linarith

private lemma inv_rpow_ratio_succ_eventually_le {r c : ℝ} (hc : 1 < c) :
    ∃ K ≥ (1 : ℕ), ∀ k ≥ K, (k : ℝ) ^ (-r) ≤ c * ((k + 1 : ℕ) : ℝ) ^ (-r) := by
  have hdiv_lim : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ r) atTop (𝓝 1) := by
    have hq : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) =ᶠ[atTop]
          fun k : ℕ ↦ 1 + ((k : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hk0]
      refine Tendsto.congr' heq.symm ?_
      simpa only [add_zero, Function.comp_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).comp
          tendsto_natCast_atTop_atTop
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ r) 1 :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hq
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hdiv_lim.eventually (gt_mem_nhds hc))
  refine ⟨max K₀ 1, le_max_right _ _, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 := (hK₀ k ((le_max_left K₀ 1).trans hk)).le
  have heq : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ r =
      ((k : ℝ) ^ (-r)) / (((k + 1 : ℕ) : ℝ) ^ (-r)) := by
    rw [Real.div_rpow hk1_pos.le hk_pos.le, Real.rpow_neg hk_pos.le, Real.rpow_neg hk1_pos.le]
    field_simp
  rw [heq] at h1
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hk1_pos _)).mp h1

private lemma poly_rec_half_isBigO {y : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hy : ∀ k ≥ k₀, 0 ≤ y k) {C_lam D r : ℝ} (hC : 0 < C_lam) (hD : 0 ≤ D) (hr : 0 < r)
    (hrec : ∀ k ≥ k₀, y (k + 1) ≤ (1 - C_lam) * y k + D * (k : ℝ) ^ (-2 * r)) :
    y =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-2 * r) := by
  by_cases hC1 : 1 ≤ C_lam
  · refine Asymptotics.isBigO_iff.mpr ⟨D * (2 : ℝ) ^ (2 * r), ?_⟩
    filter_upwards [eventually_ge_atTop (k₀ + 1)] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hkk₀ : k₀ ≤ k := by omega
    have hk1 : 1 ≤ k := hk₀.trans hkk₀
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep := hrec k hkk₀
    have hneg : (1 - C_lam) * y k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy k hkk₀)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      push_cast; linarith
    have hrpow : (k : ℝ) ^ (-2 * r) ≤ (2 : ℝ) ^ (2 * r) * ((k + 1 : ℕ) : ℝ) ^ (-2 * r) := by
      have h1 : (((k + 1 : ℕ) : ℝ)) ^ (2 * r) ≤ (2 * (k : ℝ)) ^ (2 * r) :=
        Real.rpow_le_rpow hk1_pos.le hle (by positivity)
      rw [Real.mul_rpow zero_le_two hk_pos.le] at h1
      rw [show (-2 : ℝ) * r = -(2 * r) by ring, Real.rpow_neg hk_pos.le,
        Real.rpow_neg hk1_pos.le]
      have hk_rp : 0 < (k : ℝ) ^ (2 * r) := Real.rpow_pos_of_pos hk_pos _
      have hk1_rp : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * r) := Real.rpow_pos_of_pos hk1_pos _
      calc ((k : ℝ) ^ (2 * r))⁻¹
          = (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (k : ℝ) ^ (2 * r))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (2 * r) * (((k + 1 : ℕ) : ℝ) ^ (2 * r))⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hk1_rp h1) (by positivity)
    have hy_succ : 0 ≤ y (k + 1) := hy (k + 1) (by omega)
    rw [Real.norm_of_nonneg hy_succ,
      Real.norm_of_nonneg (Real.rpow_nonneg hk1_pos.le _)]
    calc y (k + 1) ≤ D * (k : ℝ) ^ (-2 * r) := by linarith
      _ ≤ D * ((2 : ℝ) ^ (2 * r) * ((k + 1 : ℕ) : ℝ) ^ (-2 * r)) :=
          mul_le_mul_of_nonneg_left hrpow hD
      _ = D * (2 : ℝ) ^ (2 * r) * ((k + 1 : ℕ) : ℝ) ^ (-2 * r) := by ring
  · have hC_lt : C_lam < 1 := not_le.mp hC1
    have h1C : 0 < 1 - C_lam := sub_pos.mpr hC_lt
    let c : ℝ := (2 - C_lam) / (2 * (1 - C_lam))
    have hc_gt : 1 < c := by
      dsimp only [c]
      rw [one_lt_div (by positivity)]
      linarith
    obtain ⟨K₁, hK₁1, hratio⟩ := inv_rpow_ratio_succ_eventually_le (r := 2 * r) hc_gt
    let K : ℕ := max K₁ k₀
    have hKk₀ : k₀ ≤ K := le_max_right _ _
    have hKK₁ : K₁ ≤ K := le_max_left _ _
    have hK1 : 1 ≤ K := hK₁1.trans hKK₁
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    let E : ℝ := (2 - C_lam) / (C_lam * (1 - C_lam)) * D + y K * (K : ℝ) ^ (2 * r)
    have hE_nn : 0 ≤ E := add_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) hD)
      (mul_nonneg (hy K hKk₀) (Real.rpow_nonneg hK_pos.le _))
    have hind : ∀ k ≥ K, y k ≤ E * (k : ℝ) ^ (-2 * r) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h1 : y K * (K : ℝ) ^ (2 * r) ≤ E :=
          le_add_of_nonneg_left (mul_nonneg (div_nonneg (by linarith) (by positivity)) hD)
        have hKr_pos : 0 < (K : ℝ) ^ (2 * r) := Real.rpow_pos_of_pos hK_pos _
        calc y K = (y K * (K : ℝ) ^ (2 * r)) * (K : ℝ) ^ (-2 * r) := by
              rw [show (-2 : ℝ) * r = -(2 * r) by ring, Real.rpow_neg hK_pos.le, mul_assoc,
                mul_inv_cancel₀ hKr_pos.ne', mul_one]
          _ ≤ E * (K : ℝ) ^ (-2 * r) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hK_pos.le _)
      | succ m hm ih =>
        have hmk₀ : k₀ ≤ m := hKk₀.trans hm
        have hmK₁ : K₁ ≤ m := hKK₁.trans hm
        have hstep := hrec m hmk₀
        have hcoeff_le : ((1 - C_lam) * E + D) * c ≤ E := by
          have h1 : (1 - C_lam) * c = (2 - C_lam) / 2 := by
            dsimp only [c]; field_simp [h1C.ne']
          have h2 : D * c = (C_lam / 2) * ((2 - C_lam) / (C_lam * (1 - C_lam)) * D) := by
            dsimp only [c]; field_simp [hC.ne', h1C.ne']
          have h3 : (2 - C_lam) / (C_lam * (1 - C_lam)) * D ≤ E :=
            le_add_of_nonneg_right (mul_nonneg (hy K hKk₀) (Real.rpow_nonneg hK_pos.le _))
          calc ((1 - C_lam) * E + D) * c
              = ((1 - C_lam) * c) * E + D * c := by ring
            _ = ((2 - C_lam) / 2) * E +
                  (C_lam / 2) * ((2 - C_lam) / (C_lam * (1 - C_lam)) * D) := by rw [h1, h2]
            _ ≤ ((2 - C_lam) / 2) * E + (C_lam / 2) * E :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))
            _ = E := by ring
        have hpos_m : 0 ≤ (1 - C_lam) * E + D := add_nonneg (mul_nonneg h1C.le hE_nn) hD
        have hrat : (m : ℝ) ^ (-2 * r) ≤ c * ((m + 1 : ℕ) : ℝ) ^ (-2 * r) := by
          rw [show (-2 : ℝ) * r = -(2 * r) by ring]
          exact hratio m hmK₁
        calc y (m + 1) ≤ (1 - C_lam) * y m + D * (m : ℝ) ^ (-2 * r) := hstep
          _ ≤ (1 - C_lam) * (E * (m : ℝ) ^ (-2 * r)) + D * (m : ℝ) ^ (-2 * r) :=
              add_le_add (mul_le_mul_of_nonneg_left ih h1C.le) le_rfl
          _ = ((1 - C_lam) * E + D) * (m : ℝ) ^ (-2 * r) := by ring
          _ ≤ ((1 - C_lam) * E + D) * (c * ((m + 1 : ℕ) : ℝ) ^ (-2 * r)) :=
              mul_le_mul_of_nonneg_left hrat hpos_m
          _ = (((1 - C_lam) * E + D) * c) * ((m + 1 : ℕ) : ℝ) ^ (-2 * r) := by ring
          _ ≤ E * ((m + 1 : ℕ) : ℝ) ^ (-2 * r) :=
              mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (by positivity) _)
    refine Asymptotics.isBigO_iff.mpr ⟨E, ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [Real.norm_of_nonneg (hy k (hKk₀.trans hk)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
    exact hind k hk

private lemma poly_rec_gt_half_isBigO {y : ℕ → ℝ} {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hy : ∀ k ≥ k₀, 0 ≤ y k) {θ r C_lam D : ℝ} (hθ1 : 1 / 2 < θ) (hθ2 : θ < 1)
    (hr : 1 / 2 < r) (hC : 0 < C_lam) (hD : 0 ≤ D)
    (hrec : ∀ k ≥ k₀, y (k + 1) ≤ y k - C_lam * y k ^ (2 * θ) + D * (k : ℝ) ^ (-4 * θ * r)) :
    y =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-ratePsi r θ) := by
  have h2θ_gt1 : 1 < 2 * θ := by linarith
  have hden_pos : 0 < 2 * θ - 1 := by linarith
  have h4den_pos : 0 < 4 * θ - 2 := by linarith
  let μ : ℝ := min r (1 / (4 * θ - 2))
  have hμ_pos : 0 < μ := lt_min (by linarith) (one_div_pos.mpr h4den_pos)
  have hμ_r : μ ≤ r := min_le_left _ _
  have hμ_bound : μ ≤ 1 / (4 * θ - 2) := min_le_right _ _
  have h2μ_eq : 2 * μ = ratePsi r θ := by
    rw [ratePsi_of_ne hθ1.ne']
    calc 2 * min r (1 / (4 * θ - 2))
        = min (2 * r) (2 * (1 / (4 * θ - 2))) := mul_min_of_nonneg r _ zero_le_two
      _ = min (2 * r) (1 / (2 * θ - 1)) := by congr 1; field_simp; ring
  let D_lam : ℝ := ((2 * θ - 1) * (C_lam * θ))⁻¹
  have hD_lam : 0 < D_lam := inv_pos.mpr (mul_pos hden_pos (mul_pos hC (by linarith)))
  let s : ℝ := 2 * μ * (2 * θ - 1)
  let t' : ℝ := 4 * θ * μ
  let q : ℝ := 2 / (2 * θ - 1)
  let p' : ℝ := C_lam * (2 * θ - 1) * D_lam ^ (2 * θ / (2 * θ - 1)) + D
  have hs_pos : 0 < s := mul_pos (mul_pos zero_lt_two hμ_pos) hden_pos
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]
    calc 2 * μ * (2 * θ - 1) = μ * (4 * θ - 2) := by ring
      _ ≤ (1 / (4 * θ - 2)) * (4 * θ - 2) := mul_le_mul_of_nonneg_right hμ_bound h4den_pos.le
      _ = 1 := one_div_mul_cancel h4den_pos.ne'
  have hp'_pos : 0 < p' := by
    have h1 : 0 < C_lam * (2 * θ - 1) * D_lam ^ (2 * θ / (2 * θ - 1)) :=
      mul_pos (mul_pos hC hden_pos) (Real.rpow_pos_of_pos hD_lam _)
    linarith
  have hq_pos : 0 < q := div_pos zero_lt_two hden_pos
  have hrec' : ∀ k ≥ k₀,
      y (k + 1) ≤ (1 - q * ((k : ℝ) + 0) ^ (-s)) * y k + p' * ((k : ℝ) + 0) ^ (-t') := by
    intro k hk
    have hk1 : 1 ≤ k := hk₀.trans hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    let xk : ℝ := D_lam ^ (1 / (2 * θ - 1)) * (k : ℝ) ^ (-2 * μ)
    have hxk_pos : 0 < xk := mul_pos (Real.rpow_pos_of_pos hD_lam _) (Real.rpow_pos_of_pos hk_pos _)
    have htang := rpow_convex_tangent_le h2θ_gt1.le hxk_pos (hy k hk)
    have hxk_sub1 : xk ^ (2 * θ - 1) = D_lam * (k : ℝ) ^ (-s) := by
      dsimp only [xk]
      rw [Real.mul_rpow (Real.rpow_nonneg hD_lam.le _) (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_mul hD_lam.le, ← Real.rpow_mul hk_pos.le,
        one_div_mul_cancel hden_pos.ne', Real.rpow_one]
      congr 2; dsimp only [s]; ring
    have hxk_pow : xk ^ (2 * θ) = D_lam ^ (2 * θ / (2 * θ - 1)) * (k : ℝ) ^ (-t') := by
      dsimp only [xk]
      rw [Real.mul_rpow (Real.rpow_nonneg hD_lam.le _) (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_mul hD_lam.le, ← Real.rpow_mul hk_pos.le]
      congr 2
      · ring
      · dsimp only [t']; ring
    have hcoeff_q : 2 * θ * C_lam * D_lam = q := by
      dsimp only [D_lam, q]
      field_simp [hden_pos.ne', hC.ne', (by linarith : θ ≠ 0)]
    have hsub_C : C_lam * (2 * θ * xk ^ (2 * θ - 1)) = q * (k : ℝ) ^ (-s) := by
      rw [hxk_sub1]
      calc C_lam * (2 * θ * (D_lam * (k : ℝ) ^ (-s)))
          = (2 * θ * C_lam * D_lam) * (k : ℝ) ^ (-s) := by ring
        _ = q * (k : ℝ) ^ (-s) := by rw [hcoeff_q]
    have hconst_C : C_lam * (2 * θ - 1) * xk ^ (2 * θ) =
        C_lam * (2 * θ - 1) * D_lam ^ (2 * θ / (2 * θ - 1)) * (k : ℝ) ^ (-t') := by
      rw [hxk_pow]; ring
    have hxkx : xk ^ (2 * θ) = xk ^ (2 * θ - 1) * xk := by
      calc xk ^ (2 * θ) = xk ^ ((2 * θ - 1) + 1) := by congr 1; ring
        _ = xk ^ (2 * θ - 1) * xk := by rw [Real.rpow_add hxk_pos, Real.rpow_one]
    have htang_mul : C_lam * (2 * θ * xk ^ (2 * θ - 1) * y k - (2 * θ - 1) * xk ^ (2 * θ)) ≤
        C_lam * y k ^ (2 * θ) := by
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      calc 2 * θ * xk ^ (2 * θ - 1) * y k - (2 * θ - 1) * xk ^ (2 * θ)
          = xk ^ (2 * θ) + (2 * θ) * xk ^ (2 * θ - 1) * (y k - xk) := by
            rw [hxkx]; ring
        _ ≤ y k ^ (2 * θ) := htang
    have hkr_le : (k : ℝ) ^ (-4 * θ * r) ≤ (k : ℝ) ^ (-t') := by
      refine Real.rpow_le_rpow_of_exponent_le hk_ge1 ?_
      dsimp only [t']; nlinarith
    have hstep := hrec k hk
    rw [add_zero]
    calc y (k + 1) ≤ y k - C_lam * y k ^ (2 * θ) + D * (k : ℝ) ^ (-4 * θ * r) := hstep
      _ ≤ y k - C_lam * (2 * θ * xk ^ (2 * θ - 1) * y k - (2 * θ - 1) * xk ^ (2 * θ)) +
            D * (k : ℝ) ^ (-t') :=
          add_le_add (sub_le_sub_left htang_mul (y k)) (mul_le_mul_of_nonneg_left hkr_le hD)
      _ = (1 - C_lam * (2 * θ * xk ^ (2 * θ - 1))) * y k +
            C_lam * (2 * θ - 1) * xk ^ (2 * θ) + D * (k : ℝ) ^ (-t') := by ring
      _ = (1 - q * (k : ℝ) ^ (-s)) * y k + p' * (k : ℝ) ^ (-t') := by
          rw [hsub_C, hconst_C]; dsimp only [p']; ring
  rcases eq_or_lt_of_le hs_le1 with hs1 | hs1
  · have ht'_lt : t' < q + 1 := by
      have hμ_eq : μ = 1 / (4 * θ - 2) := by
        dsimp only [s] at hs1
        have : μ * (4 * θ - 2) = 1 := by linarith
        exact eq_one_div_of_mul_eq_one_left this
      have ht'_eq : t' = 2 * θ / (2 * θ - 1) := by
        dsimp only [t']
        rw [hμ_eq, show (4 * θ - 2 : ℝ) = 2 * (2 * θ - 1) by ring]
        field_simp [hden_pos.ne']
        ring
      have hq1_eq : q + 1 = (2 * θ + 1) / (2 * θ - 1) := by
        dsimp only [q]; field_simp [hden_pos.ne']; ring
      rw [ht'_eq, hq1_eq]
      exact div_lt_div_of_pos_right (by linarith) hden_pos
    have hrec_h : ∀ k ≥ k₀,
        y (k + 1) ≤ (1 - q * ((k : ℝ) + 0) ^ (-1 : ℝ)) * y k + p' * ((k : ℝ) + 0) ^ (-t') := by
      intro k hk; simpa only [hs1] using hrec' k hk
    have hchung := generalized_chung_rate_harmonic_eventually hk₀ hy le_rfl hp'_pos ht'_lt hrec_h
    have hexp : 1 - t' = -ratePsi r θ := by
      have hμ_eq : μ = 1 / (4 * θ - 2) := by
        dsimp only [s] at hs1
        have : μ * (4 * θ - 2) = 1 := by linarith
        exact eq_one_div_of_mul_eq_one_left this
      rw [← h2μ_eq]
      calc 1 - t' = 1 - 4 * θ * μ := rfl
        _ = 1 - (4 * θ - 2) * μ - 2 * μ := by ring
        _ = 1 - (4 * θ - 2) * (1 / (4 * θ - 2)) - 2 * μ := by rw [hμ_eq]
        _ = -ratePsi r θ := by rw [mul_one_div_cancel h4den_pos.ne', ← h2μ_eq]; ring
        _ = _ := by rw [h2μ_eq]
    simpa only [add_zero, hexp] using hchung
  · have hchung :=
      generalized_chung_rate_subharmonic_eventually hk₀ hy le_rfl hs_pos hs1 hp'_pos hq_pos hrec'
    have hexp : s - t' = -ratePsi r θ := by
      rw [← h2μ_eq]; dsimp only [s, t']; ring
    simpa only [add_zero, hexp] using hchung

private lemma ratePhi_eq_min_ϑ {r θ : ℝ} (hr : 1 / 2 < r) (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let ϑ := max θ ((1 + 2 * r) / (4 * r))
    ϑ ∈ Set.Ico θ 1 ∧ 1 / (2 * r) < ϑ ∧
      ratePhi r θ = min ((1 - ϑ) * ratePsi r θ) (2 * r * ϑ - 1) := by
  intro ϑ
  have hr0 : 0 < r := by linarith
  have hcrit_lt1 : (1 + 2 * r) / (4 * r) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h12r_lt : 1 / (2 * r) < (1 + 2 * r) / (4 * r) := by
    calc 1 / (2 * r) = 2 / (4 * r) := by ring
      _ < (1 + 2 * r) / (4 * r) := div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨⟨le_max_left _ _, max_lt hθ.2 hcrit_lt1⟩, lt_of_lt_of_le h12r_lt (le_max_right _ _), ?_⟩
  rcases lt_or_ge θ ((1 + 2 * r) / (4 * r)) with hlt | hge
  · have hϑ_eq : ϑ = (1 + 2 * r) / (4 * r) := max_eq_right hlt.le
    have h2r_le : 2 * r * ϑ - 1 = r - 1 / 2 := by
      rw [hϑ_eq]; field_simp [hr0.ne']; ring
    have hpsi_eq : ratePsi r θ = 2 * r := by
      by_cases hhalf : θ = 1 / 2
      · rw [hhalf, ratePsi_half]
      · have hden : 0 < 2 * θ - 1 := by linarith [lt_of_le_of_ne hθ.1 (Ne.symm hhalf)]
        rw [ratePsi_of_ne hhalf, min_eq_left]
        rw [le_div_iff₀ hden]
        have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 4 * r)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
    have h1ϑ_eq : (1 - ϑ) * ratePsi r θ = r - 1 / 2 := by
      rw [hpsi_eq, hϑ_eq]; field_simp [hr0.ne']; ring
    have hphi_eq : ratePhi r θ = r - 1 / 2 := by
      by_cases hhalf : θ = 1 / 2
      · rw [hhalf, ratePhi_half]
      · have hden : 0 < 2 * θ - 1 := by linarith [lt_of_le_of_ne hθ.1 (Ne.symm hhalf)]
        rw [ratePhi_of_ne hhalf, min_eq_left]
        rw [le_div_iff₀ hden]
        have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 4 * r)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        linarith
    rw [hphi_eq, h1ϑ_eq, h2r_le, min_self]
  · have hϑ_eq : ϑ = θ := max_eq_left hge
    have hhalf_lt : 1 / 2 < (1 + 2 * r) / (4 * r) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hθ_gt : 1 / 2 < θ := hhalf_lt.trans_le hge
    have hden : 0 < 2 * θ - 1 := by linarith
    have hmul : 1 + 2 * r ≤ 4 * r * θ := by
      have := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 4 * r)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have hpsi_le : 1 / (2 * θ - 1) ≤ 2 * r := by
      rw [div_le_iff₀ hden]; linarith
    have hphi_le : (1 - θ) / (2 * θ - 1) ≤ r - 1 / 2 := by
      rw [div_le_iff₀ hden]; linarith
    have hr_le_2r : r - 1 / 2 ≤ 2 * r * θ - 1 := by linarith
    rw [ratePhi_of_ne hθ_gt.ne', min_eq_right hphi_le, hϑ_eq, ratePsi_of_ne hθ_gt.ne',
      min_eq_right hpsi_le]
    have h1θ_le : (1 - θ) * (1 / (2 * θ - 1)) ≤ 2 * r * θ - 1 :=
      (by ring_nf : (1 - θ) * (1 / (2 * θ - 1)) = (1 - θ) / (2 * θ - 1)).symm ▸
        (hphi_le.trans hr_le_2r)
    rw [min_eq_left h1θ_le, div_eq_mul_one_div]

lemma timeClock_windowIndex_linear_bounds {α : ℕ → ℝ} (hα : IsBasicStepSize α) {T : ℝ}
    (hT0 : 0 < T) :
    ∃ K_lin ≥ (1 : ℕ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ k ≥ K_lin,
      c₁ * (k : ℝ) ≤ timeClock α (windowIndex α T k) ∧
        timeClock α (windowIndex α T (k + 1)) ≤ c₂ * (k : ℝ) := by
  have hα_pos : ∀ k ≥ 1, 0 < α k := fun k hk ↦ hα.pos hk
  obtain ⟨K_δ, hK_δ1, hK_δ⟩ := timeScale_windowIndex_mem_Icc hα_pos hα.tendsto_zero
    hα.not_summable hT0 (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨K_α, hK_α⟩ := eventually_atTop.mp (hα.tendsto_zero.eventually (gt_mem_nhds hT0))
  let K_lin : ℕ := max (2 * K_δ + 1) (max K_α 1)
  have hK_δ_le : K_δ ≤ K_lin := by omega
  have hK_α_le : K_α ≤ K_lin := (le_max_left K_α 1).trans (le_max_right _ _)
  have hK_lin1 : 1 ≤ K_lin := (le_max_right K_α 1).trans (le_max_right _ _)
  let c₁ : ℝ := T / 4
  let c₂ : ℝ := timeClock α (windowIndex α T K_δ) + 3 * T
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by
    have hclk_nn : 0 ≤ timeClock α (windowIndex α T K_δ) :=
      timeClock_nonneg (fun i hi ↦ (hα.pos hi).le) _
    linarith
  refine ⟨K_lin, hK_lin1, c₁, hc₁, c₂, hc₂, fun k hk ↦ ⟨?_, ?_⟩⟩
  · have hk_δ : K_δ ≤ k := hK_δ_le.trans hk
    have hsum_ge := timeScale_windowIndex_sum_ge (fun i hi ↦ (hK_δ i hi).1) le_rfl hk_δ
    have h1K : 1 ≤ windowIndex α T K_δ := hK_δ1.trans (le_windowIndex α T K_δ)
    have hγ : windowIndex α T K_δ ≤ windowIndex α T k :=
      (windowIndex_strictMono α T).monotone hk_δ
    have hadd := timeScale_add (α := α) h1K hγ
    have hpos1 : 0 ≤ timeScale α 1 (windowIndex α T K_δ) :=
      timeScale_nonneg (fun i hi ↦ (hα.pos hi).le) _
    have hsub : timeScale α 1 (windowIndex α T k) ≤ timeClock α (windowIndex α T k) := by
      rw [timeClock_def]
      exact timeScale_mono_right (fun i hi ↦ (hα.pos hi).le) (Nat.le_succ _)
    have hk_half : (k : ℝ) ≤ 2 * ((k - K_δ : ℕ) : ℝ) := by
      have hk2 : k ≤ 2 * (k - K_δ) := by
        have : 2 * K_δ + 1 ≤ k := (le_max_left _ _).trans hk
        omega
      exact_mod_cast hk2
    have hc₁_le : c₁ * (k : ℝ) ≤ (1 / 2 : ℝ) * T * ((k - K_δ : ℕ) : ℝ) := by
      dsimp only [c₁]
      nlinarith [hT0]
    linarith
  · have hk_δ : K_δ ≤ k + 1 := hK_δ_le.trans (hk.trans (Nat.le_succ k))
    have hsub_le := timeClock_windowIndex_sub_le hα_pos hK_δ1
      (fun j hj ↦ (hK_δ j hj).2) le_rfl hk_δ
    have hk_α : K_α ≤ windowIndex α T (k + 1) :=
      (hK_α_le.trans (hk.trans (Nat.le_succ k))).trans (le_windowIndex α T (k + 1))
    have hα_le : α (windowIndex α T (k + 1)) ≤ T := (hK_α _ hk_α).le
    have hle1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hK_lin1.trans hk)
    have hclk_nn : 0 ≤ timeClock α (windowIndex α T K_δ) :=
      timeClock_nonneg (fun i hi ↦ (hα.pos hi).le) _
    have hcast : ((k + 1 - K_δ : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 - K_δ ≤ k + 1)
    have hmulT : T * ((k + 1 - K_δ : ℕ) : ℝ) ≤ T * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hcast hT0.le
    calc timeClock α (windowIndex α T (k + 1))
        ≤ timeClock α (windowIndex α T K_δ) + T * ((k + 1 - K_δ : ℕ) : ℝ) +
            α (windowIndex α T (k + 1)) := by linarith
      _ ≤ timeClock α (windowIndex α T K_δ) + T * ((k : ℝ) + 1) + T := by linarith
      _ = (timeClock α (windowIndex α T K_δ) + 2 * T) * 1 + T * (k : ℝ) := by ring
      _ ≤ (timeClock α (windowIndex α T K_δ) + 2 * T) * (k : ℝ) + T * (k : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hle1 (add_nonneg hclk_nn (by positivity : 0 ≤ 2 * T))) le_rfl
      _ = c₂ * (k : ℝ) := by dsimp only [c₂]; ring

end ScalarRateHelpers

section MeritLojasiewiczAndSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Quantitative Łojasiewicz property of the merit function `merit f L lam` at `(x₀, x₀)` with
exponent `θ ∈ [1/2, 1)` and explicit constant `C > 0` (`lem:mer-kl`). -/
def HasMeritLojasiewiczAt (f : E → ℝ) (L lam : ℝ) (x₀ : E) (θ C : ℝ) : Prop :=
  0 < C ∧ θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
    ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ),
      ∀ x ∈ U ∩ {y : E | |f y - f x₀| < η},
        ∀ z ∈ U ∩ {y : E | |f y - f x₀| < η},
          C * |merit f L lam x z - f x₀| ^ θ ≤ ‖meritGrad f L lam x z‖

lemma hasMeritLojasiewiczAt_def (f : E → ℝ) (L lam : ℝ) (x₀ : E) (θ C : ℝ) :
    HasMeritLojasiewiczAt f L lam x₀ θ C =
      (0 < C ∧ θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ),
          ∀ x ∈ U ∩ {y : E | |f y - f x₀| < η},
            ∀ z ∈ U ∩ {y : E | |f y - f x₀| < η},
              C * |merit f L lam x z - f x₀| ^ θ ≤ ‖meritGrad f L lam x z‖) := by
  rfl

@[simp, grind =]
lemma hasMeritLojasiewiczAt_iff {f : E → ℝ} {L lam : ℝ} {x₀ : E} {θ C : ℝ} :
    HasMeritLojasiewiczAt f L lam x₀ θ C ↔
      0 < C ∧ θ ∈ Set.Ico (1 / 2 : ℝ) 1 ∧
        ∃ U ∈ 𝓝 x₀, ∃ η > (0 : ℝ),
          ∀ x ∈ U ∩ {y : E | |f y - f x₀| < η},
            ∀ z ∈ U ∩ {y : E | |f y - f x₀| < η},
              C * |merit f L lam x z - f x₀| ^ θ ≤ ‖meritGrad f L lam x z‖ := by
  rfl

/-- Existence of a quantitative merit Łojasiewicz constant `C > 0` from
`HasSmoothLojasiewiczAt f x₀ θ` (`lem:mer-kl`). -/
theorem merit_smooth_lojasiewicz_at_exists {L fLow lam θ : ℝ} {f : E → ℝ} {x₀ : E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1)
    (hkl : HasSmoothLojasiewiczAt f x₀ θ) :
    ∃ C > (0 : ℝ), HasMeritLojasiewiczAt f L lam x₀ θ C := by
  have hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := (hasSmoothLojasiewiczAt_iff.mp hkl).1
  obtain ⟨U, hU, η, hη, C, hC, hineq⟩ := merit_smooth_lojasiewicz_at hf hlam hkl
  exact ⟨C, hC, hC, hθ, U, hU, η, hη, hineq⟩

lemma measure_inter_eq_of_measure_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hB : MeasurableSet B) (hA : P A = 1) :
    P (A ∩ B) = P B := by
  have h := MeasureTheory.Measure.measure_inter_eq_of_measure_eq hB
    (hA.trans measure_univ.symm) (Set.subset_univ _) (by rw [hA]; exact ENNReal.one_ne_top)
  rwa [Set.univ_inter] at h

/-- Pathwise KL recursion for `y_k = merit (a_k, b_k) - f(x^*) + u_k`: for `k ≥ K₁`,
`0 ≤ y_k`, one-step descent holds, the KL gradient bound holds with `|merit - f(x^*)| < 1`,
and `y_{k+1} ≤ y_k - C_λ y_k^{2θ} + 2 C_λ u_k^{2θ}` (`eq:thm-rate-4`, `eq:thm-rate-y-1`). -/
theorem merit_sub_kl_recursion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ θ C : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα : IsBasicStepSize α) (hx : IsSGDMProcess ℱ f lam nu α x e)
    (he : IsSGDMNoise e ℱ P σ) {ω : Ω}
    (hω : ω ∈ errorEvent α (fun _ ↦ 1) (canonicalWindow L lam nu) e)
    {xStar : E} (hmer_kl : HasMeritLojasiewiczAt f L lam xStar θ C)
    (hx_lim : Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar)) :
    ∃ K₁ ≥ 1,
      ∀ k ≥ K₁,
        let T := canonicalWindow L lam nu
        let ak := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
        let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
        let ak1 := meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
        let bk1 := auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
        let yk := merit f L lam ak bk - f xStar + tailError lam T α e k ω
        let yk1 := merit f L lam ak1 bk1 - f xStar + tailError lam T α e (k + 1) ω
        let C_lam := C ^ 2 * T / (200 * (1 - lam))
        0 ≤ yk ∧
          yk1 + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
            (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤ yk ∧
          |merit f L lam ak bk - f xStar| < 1 ∧
          C * |merit f L lam ak bk - f xStar| ^ θ ≤ ‖meritGrad f L lam ak bk‖ ∧
          yk1 ≤ yk - C_lam * yk ^ (2 * θ) +
            2 * C_lam * tailError lam T α e k ω ^ (2 * θ) := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  obtain ⟨fStar, K_T, hK_T1, hfStar_le, hstep_u, _, hxz_lim, hxprev_lim, _, _, hfx_lim, _⟩ :=
    global_convergence_pathwise hf hlam hnu hα hx he hω
  have hfStar_eq : fStar = f xStar :=
    tendsto_nhds_unique hfx_lim ((hf.hasLipschitzGrad.continuous.tendsto xStar).comp hx_lim)
  subst hfStar_eq
  obtain ⟨hC, hθ, U, hU, η, hη, hkl⟩ := hasMeritLojasiewiczAt_iff.mp hmer_kl
  have h_mf_lim : Tendsto (fun k ↦ meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      atTop (𝓝 xStar) := by
    have h_diff : Tendsto (fun k ↦ ‖meritFirst lam (fun j ↦ x j ω) (windowIndex α T k) -
        x (windowIndex α T k) ω‖) atTop (𝓝 0) := by
      by_cases hlam0 : lam = 0
      · subst hlam0
        have heq : (fun k ↦ ‖meritFirst 0 (fun j ↦ x j ω) (windowIndex α T k) -
            x (windowIndex α T k) ω‖) = fun k ↦
            ‖x (windowIndex α T k) ω - x (windowIndex α T k - 1) ω‖ := by
          ext k; simp only [meritFirst_zero, norm_sub_rev]
        rw [heq]
        exact hxprev_lim.comp (windowIndex_strictMono α T).tendsto_atTop
      · simp only [meritFirst_of_ne hlam0, sub_self, norm_zero]
        exact tendsto_const_nhds
    have hxγ : Tendsto (fun k ↦ x (windowIndex α T k) ω) atTop (𝓝 xStar) :=
      hx_lim.comp (windowIndex_strictMono α T).tendsto_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxγ ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using h_diff.add hxγ)
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h_z_lim : Tendsto (fun k ↦ auxZ lam (fun j ↦ x j ω) (windowIndex α T k))
      atTop (𝓝 xStar) := by
    have hxz_γ := hxz_lim.comp (windowIndex_strictMono α T).tendsto_atTop
    have hxγ := hx_lim.comp (windowIndex_strictMono α T).tendsto_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero] at hxγ ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by simpa using hxz_γ.add hxγ)
    calc ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - xStar‖
        ≤ ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - x (windowIndex α T k) ω‖ +
            ‖x (windowIndex α T k) ω - xStar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖x (windowIndex α T k) ω - auxZ lam (fun j ↦ x j ω) (windowIndex α T k)‖ +
            ‖x (windowIndex α T k) ω - xStar‖ := by rw [norm_sub_rev]
  have hf_mf_lim : Tendsto (fun k ↦ f (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)))
      atTop (𝓝 (f xStar)) :=
    (hf.hasLipschitzGrad.continuous.tendsto xStar).comp h_mf_lim
  have hf_z_lim : Tendsto (fun k ↦ f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)))
      atTop (𝓝 (f xStar)) :=
    (hf.hasLipschitzGrad.continuous.tendsto xStar).comp h_z_lim
  have hmer_lim : Tendsto (fun k ↦ merit f L lam
      (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) atTop (𝓝 (f xStar)) := by
    have hdiff0 : Tendsto (fun k ↦
        ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
          meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦
          ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
            meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero] at h_mf_lim h_z_lim
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using h_z_lim.add h_mf_lim)
        calc ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
              meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖
            ≤ ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - xStar‖ +
                ‖xStar - meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) - xStar‖ +
                ‖meritFirst lam (fun j ↦ x j ω) (windowIndex α T k) - xStar‖ := by
              rw [norm_sub_rev xStar]
      simpa only [zero_pow two_ne_zero] using hsub.pow 2
    have heq : (fun k ↦ merit f L lam
        (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
        (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))) = fun k ↦
        f (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) +
          meritZeta L lam * ‖auxZ lam (fun j ↦ x j ω) (windowIndex α T k) -
            meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)‖ ^ 2 := by
      ext k; exact merit_def f L lam _ _
    rw [heq]
    simpa only [mul_zero, add_zero] using hf_z_lim.add (hdiff0.const_mul (meritZeta L lam))
  obtain ⟨K_aU, hK_aU⟩ := eventually_atTop.mp (h_mf_lim.eventually hU)
  obtain ⟨K_bU, hK_bU⟩ := eventually_atTop.mp (h_z_lim.eventually hU)
  obtain ⟨K_fa, hK_fa⟩ := Metric.tendsto_atTop.mp hf_mf_lim η hη
  obtain ⟨K_fb, hK_fb⟩ := Metric.tendsto_atTop.mp hf_z_lim η hη
  obtain ⟨K_m1, hK_m1⟩ := Metric.tendsto_atTop.mp hmer_lim 1 one_pos
  let K₁ : ℕ := max K_T (max (max K_aU K_bU) (max K_fa (max K_fb K_m1)))
  have hK_T_le : K_T ≤ K₁ := le_max_left _ _
  have hK_aU_le : K_aU ≤ K₁ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_bU_le : K_bU ≤ K₁ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_fa_le : K_fa ≤ K₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_fb_le : K_fb ≤ K₁ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_m1_le : K_m1 ≤ K₁ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨K₁, hK_T1.trans hK_T_le, fun k hk ↦ ?_⟩
  have hkT : K_T ≤ k := hK_T_le.trans hk
  let ak := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
  let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
  let ak1 := meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
  let bk1 := auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
  let uk := tailError lam T α e k ω
  let uk1 := tailError lam T α e (k + 1) ω
  let yk := merit f L lam ak bk - f xStar + uk
  let yk1 := merit f L lam ak1 bk1 - f xStar + uk1
  let C_lam := C ^ 2 * T / (200 * (1 - lam))
  have hyk_nn : 0 ≤ yk := by linarith [hfStar_le k hkT]
  have hdesc : yk1 + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
      (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤ yk := by
    have hs := hstep_u k hkT
    dsimp only [yk, yk1, ak, bk, ak1, bk1, uk, uk1]
    linarith
  have hm1_k : |merit f L lam ak bk - f xStar| < 1 := by
    simpa only [Real.dist_eq] using hK_m1 k (hK_m1_le.trans hk)
  have hkl_k : C * |merit f L lam ak bk - f xStar| ^ θ ≤ ‖meritGrad f L lam ak bk‖ :=
    hkl ak
      ⟨hK_aU k (hK_aU_le.trans hk),
        by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hK_fa k (hK_fa_le.trans hk)⟩
      bk
      ⟨hK_bU k (hK_bU_le.trans hk),
        by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hK_fb k (hK_fb_le.trans hk)⟩
  have hsq_kl : C ^ 2 * |merit f L lam ak bk - f xStar| ^ (2 * θ) ≤
      ‖meritGrad f L lam ak bk‖ ^ 2 := by
    have h1 : (C * |merit f L lam ak bk - f xStar| ^ θ) ^ 2 ≤ ‖meritGrad f L lam ak bk‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) θ)) hkl_k 2
    have h2 : (C * |merit f L lam ak bk - f xStar| ^ θ) ^ 2 =
        C ^ 2 * |merit f L lam ak bk - f xStar| ^ (2 * θ) := by
      rw [mul_pow, ← Real.rpow_natCast (|merit f L lam ak bk - f xStar| ^ θ) 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm θ 2]
    linarith
  have hgap : 2 * C_lam * |merit f L lam ak bk - f xStar| ^ (2 * θ) ≤ yk - yk1 := by
    have h1 : (T / (100 * (1 - lam))) * (C ^ 2 * |merit f L lam ak bk - f xStar| ^ (2 * θ)) ≤
        (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_kl (by positivity)
    have h2 : (T / (100 * (1 - lam))) * (C ^ 2 * |merit f L lam ak bk - f xStar| ^ (2 * θ)) =
        2 * C_lam * |merit f L lam ak bk - f xStar| ^ (2 * θ) := by
      dsimp only [C_lam]; field_simp [h1lam.ne']; ring
    have hd_nn : 0 ≤ (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 := by positivity
    linarith
  have huk_nn : 0 ≤ uk := tailError_nonneg hlam.2 hT0 α e k ω
  have hyk_le : yk ≤ |merit f L lam ak bk - f xStar| + uk := by
    have hle := le_abs_self (merit f L lam ak bk - f xStar)
    dsimp only [yk]
    linarith
  have hy_pow : yk ^ (2 * θ) ≤ 2 * (|merit f L lam ak bk - f xStar| ^ (2 * θ) + uk ^ (2 * θ)) := by
    calc yk ^ (2 * θ) ≤ (|merit f L lam ak bk - f xStar| + uk) ^ (2 * θ) :=
          Real.rpow_le_rpow hyk_nn hyk_le (by linarith [hθ.1])
      _ ≤ 2 * (|merit f L lam ak bk - f xStar| ^ (2 * θ) + uk ^ (2 * θ)) :=
          rpow_add_le_two_mul_rpow_add (by linarith [hθ.1]) (by linarith [hθ.2])
            (abs_nonneg _) huk_nn
  have hC_lam_nn : 0 ≤ C_lam := by dsimp only [C_lam]; positivity
  have hC_pow : C_lam * yk ^ (2 * θ) ≤
      2 * C_lam * |merit f L lam ak bk - f xStar| ^ (2 * θ) + 2 * C_lam * uk ^ (2 * θ) := by
    calc C_lam * yk ^ (2 * θ)
        ≤ C_lam * (2 * (|merit f L lam ak bk - f xStar| ^ (2 * θ) + uk ^ (2 * θ))) :=
          mul_le_mul_of_nonneg_left hy_pow hC_lam_nn
      _ = _ := by ring
  exact ⟨hyk_nn, hdesc, hm1_k, hkl_k, by linarith⟩

/-- Block-to-iterate rate transfer: if `0 ≤ w k`, `y_k ≤ C_y * w k`, and `tailError ... k ≤
C_u * w k` for all `k ≥ K₀`, then for all `k ≥ K₀` and all `ℓ ∈ windowSet α T k`,
`max |f(x^ℓ) - f(x^*)| ‖∇f(x^ℓ)‖^2 ≤ M * w k` (`Steps 3–4`). -/
theorem window_to_iterate_rates_of_bound {Ω : Type*} {L fLow lam nu : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    {ω : Ω} {xStar : E} {w : ℕ → ℝ} {C_y C_u : ℝ} (hC_y : 0 ≤ C_y)
    {K₀ : ℕ} (hw : ∀ k ≥ K₀, 0 ≤ w k)
    (hstep : ∀ k ≥ K₀,
      let T := canonicalWindow L lam nu
      let ak := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
      let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
      let ak1 := meritFirst lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
      let bk1 := auxZ lam (fun j ↦ x j ω) (windowIndex α T (k + 1))
      let yk := merit f L lam ak bk - f xStar + tailError lam T α e k ω
      let yk1 := merit f L lam ak1 bk1 - f xStar + tailError lam T α e (k + 1) ω
      0 ≤ yk ∧ 0 ≤ yk1 ∧
        yk1 + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
          (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤ yk ∧
        yk ≤ C_y * w k ∧ tailError lam T α e k ω ≤ C_u * w k) :
    ∃ M ≥ (0 : ℝ), ∀ k ≥ K₀, ∀ ℓ ∈ windowSet α (canonicalWindow L lam nu) k,
      max |f (x ℓ ω) - f xStar| (‖gradient f (x ℓ ω)‖ ^ 2) ≤ M * w k := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hζ : 0 < meritZeta L lam := meritZeta_pos hL hlam.2
  let M_mg : ℝ := (100 * (1 - lam) / T) * C_y
  let M_d : ℝ := (12 / L) * C_y
  let M_ab : ℝ := (4 * meritZeta L lam ^ 2)⁻¹ * M_mg
  let M_gz : ℝ := 2 * M_mg
  let M_gxγ : ℝ := 2 * M_gz + 2 * L ^ 2 * M_ab
  let M_gxℓ : ℝ := 2 * M_gxγ + 2 * L ^ 2 * M_d
  let M_fz : ℝ := C_y + meritZeta L lam * M_ab + C_u
  let M_fxγ : ℝ := max M_gxγ M_gz / (2 * L) + L * M_ab
  let M_fxℓ : ℝ := max M_gxℓ M_gxγ / (2 * L) + L * M_d
  let M : ℝ := max M_gxℓ (M_fxℓ + M_fxγ + M_fz)
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨M, hM_nn, fun k hk ℓ hℓ ↦ ?_⟩
  obtain ⟨hyk_nn, hyk1_nn, hdesc, hyk_w, huk_w⟩ := hstep k hk
  have hwk_nn : 0 ≤ w k := hw k hk
  let ak := meritFirst lam (fun j ↦ x j ω) (windowIndex α T k)
  let bk := auxZ lam (fun j ↦ x j ω) (windowIndex α T k)
  let dk := windowDiam α T lam (fun j ↦ x j ω) k
  let uk := tailError lam T α e k ω
  let yk := merit f L lam ak bk - f xStar + uk
  have hd_sq : dk ^ 2 ≤ M_d * w k := by
    have h1 : (L / 12) * dk ^ 2 ≤ yk := by
      have h3 : 0 ≤ (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 := by positivity
      linarith
    have h2 : dk ^ 2 ≤ (12 / L) * yk := by
      calc dk ^ 2 = (12 / L) * ((L / 12) * dk ^ 2) := by field_simp [hL.ne']
        _ ≤ (12 / L) * yk := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (by calc (12 / L) * yk ≤ (12 / L) * (C_y * w k) :=
          mul_le_mul_of_nonneg_left hyk_w (by positivity)
        _ = M_d * w k := by dsimp only [M_d]; ring)
  have hmg_sq : ‖meritGrad f L lam ak bk‖ ^ 2 ≤ M_mg * w k := by
    have h1 : (T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2 ≤ yk := by
      have h2 : 0 ≤ (L / 12) * dk ^ 2 := by positivity
      linarith
    have h2 : ‖meritGrad f L lam ak bk‖ ^ 2 ≤ (100 * (1 - lam) / T) * yk := by
      calc ‖meritGrad f L lam ak bk‖ ^ 2
          = (100 * (1 - lam) / T) * ((T / (100 * (1 - lam))) * ‖meritGrad f L lam ak bk‖ ^ 2) := by
              field_simp [hT0.ne', h1lam.ne']
        _ ≤ (100 * (1 - lam) / T) * yk := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact h2.trans (by calc (100 * (1 - lam) / T) * yk
          ≤ (100 * (1 - lam) / T) * (C_y * w k) := mul_le_mul_of_nonneg_left hyk_w (by positivity)
        _ = M_mg * w k := by dsimp only [M_mg]; ring)
  have hab_sq : ‖bk - ak‖ ^ 2 ≤ M_ab * w k := by
    have h1 := four_meritZeta_sq_mul_norm_sq_le_norm_meritGrad_sq f L lam ak bk
    rw [norm_sub_rev bk ak]
    calc ‖ak - bk‖ ^ 2
        = (4 * meritZeta L lam ^ 2)⁻¹ * (4 * meritZeta L lam ^ 2 * ‖ak - bk‖ ^ 2) := by
            field_simp [hζ.ne']
      _ ≤ (4 * meritZeta L lam ^ 2)⁻¹ * ‖meritGrad f L lam ak bk‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (4 * meritZeta L lam ^ 2)⁻¹ * (M_mg * w k) :=
          mul_le_mul_of_nonneg_left hmg_sq (by positivity)
      _ = M_ab * w k := by dsimp only [M_ab]; ring
  have hgz_sq : ‖gradient f bk‖ ^ 2 ≤ M_gz * w k := by
    have h1 := norm_gradient_sq_le_two_mul_norm_meritGrad_sq f L lam ak bk
    calc ‖gradient f bk‖ ^ 2 ≤ 2 * ‖meritGrad f L lam ak bk‖ ^ 2 := h1
      _ ≤ 2 * (M_mg * w k) := mul_le_mul_of_nonneg_left hmg_sq zero_le_two
      _ = M_gz * w k := by dsimp only [M_gz]; ring
  have hxb_sq : ‖x (windowIndex α T k) ω - bk‖ ^ 2 ≤ M_ab * w k := by
    by_cases hlam0 : lam = 0
    · have heq : bk = x (windowIndex α T k) ω := by simp only [bk, hlam0, auxZ_zero]
      rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) hwk_nn
    · have heq : ak = x (windowIndex α T k) ω := by simp only [ak, meritFirst_of_ne hlam0]
      rwa [← heq, norm_sub_rev]
  have hgxγ_sq : ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 ≤ M_gxγ * w k := by
    have htri : ‖gradient f (x (windowIndex α T k) ω)‖ ≤
        ‖gradient f bk‖ + L * ‖x (windowIndex α T k) ω - bk‖ := by
      calc ‖gradient f (x (windowIndex α T k) ω)‖
          = ‖gradient f bk + (gradient f (x (windowIndex α T k) ω) - gradient f bk)‖ := by
              rw [add_sub_cancel]
        _ ≤ ‖gradient f bk‖ + ‖gradient f (x (windowIndex α T k) ω) - gradient f bk‖ :=
              norm_add_le _ _
        _ ≤ ‖gradient f bk‖ + L * ‖x (windowIndex α T k) ω - bk‖ :=
              add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
    have hsq : ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 ≤
        2 * ‖gradient f bk‖ ^ 2 + 2 * L ^ 2 * ‖x (windowIndex α T k) ω - bk‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖gradient f bk‖ + L * ‖x (windowIndex α T k) ω - bk‖) ^ 2 ≤
          2 * ‖gradient f bk‖ ^ 2 + 2 * (L * ‖x (windowIndex α T k) ω - bk‖) ^ 2 := by
        nlinarith [sq_nonneg (‖gradient f bk‖ - L * ‖x (windowIndex α T k) ω - bk‖)]
      nlinarith
    calc ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2
        ≤ 2 * ‖gradient f bk‖ ^ 2 + 2 * L ^ 2 * ‖x (windowIndex α T k) ω - bk‖ ^ 2 := hsq
      _ ≤ 2 * (M_gz * w k) + 2 * L ^ 2 * (M_ab * w k) :=
          add_le_add (mul_le_mul_of_nonneg_left hgz_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hxb_sq (by positivity : 0 ≤ 2 * L ^ 2))
      _ = M_gxγ * w k := by dsimp only [M_gxγ]; ring
  have hxℓ_sq : ‖x ℓ ω - x (windowIndex α T k) ω‖ ^ 2 ≤ M_d * w k := by
    have h1 : ‖x ℓ ω - x (windowIndex α T k) ω‖ ≤ dk :=
      norm_sub_windowIndex_le_windowDiam α T lam (fun j ↦ x j ω) hℓ
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hd_sq
  have hgxℓ_sq : ‖gradient f (x ℓ ω)‖ ^ 2 ≤ M_gxℓ * w k := by
    have htri : ‖gradient f (x ℓ ω)‖ ≤
        ‖gradient f (x (windowIndex α T k) ω)‖ + L * ‖x ℓ ω - x (windowIndex α T k) ω‖ := by
      calc ‖gradient f (x ℓ ω)‖
          = ‖gradient f (x (windowIndex α T k) ω) +
              (gradient f (x ℓ ω) - gradient f (x (windowIndex α T k) ω))‖ := by
              rw [add_sub_cancel]
        _ ≤ ‖gradient f (x (windowIndex α T k) ω)‖ +
              ‖gradient f (x ℓ ω) - gradient f (x (windowIndex α T k) ω)‖ := norm_add_le _ _
        _ ≤ ‖gradient f (x (windowIndex α T k) ω)‖ + L * ‖x ℓ ω - x (windowIndex α T k) ω‖ :=
              add_le_add le_rfl (hf.hasLipschitzGrad.2.2 _ _)
    have hsq : ‖gradient f (x ℓ ω)‖ ^ 2 ≤
        2 * ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 +
          2 * L ^ 2 * ‖x ℓ ω - x (windowIndex α T k) ω‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (‖gradient f (x (windowIndex α T k) ω)‖ +
            L * ‖x ℓ ω - x (windowIndex α T k) ω‖) ^ 2 ≤
          2 * ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 +
            2 * (L * ‖x ℓ ω - x (windowIndex α T k) ω‖) ^ 2 := by
        nlinarith [sq_nonneg (‖gradient f (x (windowIndex α T k) ω)‖ -
          L * ‖x ℓ ω - x (windowIndex α T k) ω‖)]
      nlinarith
    calc ‖gradient f (x ℓ ω)‖ ^ 2
        ≤ 2 * ‖gradient f (x (windowIndex α T k) ω)‖ ^ 2 +
            2 * L ^ 2 * ‖x ℓ ω - x (windowIndex α T k) ω‖ ^ 2 := hsq
      _ ≤ 2 * (M_gxγ * w k) + 2 * L ^ 2 * (M_d * w k) :=
          add_le_add (mul_le_mul_of_nonneg_left hgxγ_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hxℓ_sq (by positivity : 0 ≤ 2 * L ^ 2))
      _ = M_gxℓ * w k := by dsimp only [M_gxℓ]; ring
  have hfz : |f bk - f xStar| ≤ M_fz * w k := by
    have heq : f bk - f xStar = yk - meritZeta L lam * ‖bk - ak‖ ^ 2 - uk := by
      dsimp only [yk]; rw [merit_def]; ring
    have hpen_nn : 0 ≤ meritZeta L lam * ‖bk - ak‖ ^ 2 := mul_nonneg hζ.le (sq_nonneg _)
    have huk_nn : 0 ≤ uk := tailError_nonneg hlam.2 hT0 α e k ω
    have habs : |f bk - f xStar| ≤ yk + meritZeta L lam * ‖bk - ak‖ ^ 2 + uk := by
      rw [heq]
      calc |yk - meritZeta L lam * ‖bk - ak‖ ^ 2 - uk|
          ≤ |yk - meritZeta L lam * ‖bk - ak‖ ^ 2| + |uk| := abs_sub _ _
        _ ≤ (|yk| + |meritZeta L lam * ‖bk - ak‖ ^ 2|) + |uk| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = yk + meritZeta L lam * ‖bk - ak‖ ^ 2 + uk := by
            rw [abs_of_nonneg hyk_nn, abs_of_nonneg hpen_nn, abs_of_nonneg huk_nn]
    calc |f bk - f xStar|
        ≤ C_y * w k + meritZeta L lam * (M_ab * w k) + C_u * w k :=
          habs.trans (add_le_add (add_le_add hyk_w (mul_le_mul_of_nonneg_left hab_sq hζ.le)) huk_w)
      _ = M_fz * w k := by dsimp only [M_fz]; ring
  have hfxγ : |f (x (windowIndex α T k) ω) - f bk| ≤ M_fxγ * w k := by
    have hsm := smooth_abs_sub_le hf (x (windowIndex α T k) ω) bk
    have hmax : max (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) (‖gradient f bk‖ ^ 2) ≤
        max M_gxγ M_gz * w k :=
      max_le (hgxγ_sq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwk_nn))
        (hgz_sq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwk_nn))
    calc |f (x (windowIndex α T k) ω) - f bk|
        ≤ max (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) (‖gradient f bk‖ ^ 2) / (2 * L) +
            L * ‖x (windowIndex α T k) ω - bk‖ ^ 2 := hsm
      _ ≤ (max M_gxγ M_gz * w k) / (2 * L) + L * (M_ab * w k) :=
          add_le_add (div_le_div_of_nonneg_right hmax (by positivity))
            (mul_le_mul_of_nonneg_left hxb_sq hL.le)
      _ = M_fxγ * w k := by dsimp only [M_fxγ]; ring
  have hfxℓ : |f (x ℓ ω) - f (x (windowIndex α T k) ω)| ≤ M_fxℓ * w k := by
    have hsm := smooth_abs_sub_le hf (x ℓ ω) (x (windowIndex α T k) ω)
    have hmax : max (‖gradient f (x ℓ ω)‖ ^ 2) (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) ≤
        max M_gxℓ M_gxγ * w k :=
      max_le (hgxℓ_sq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwk_nn))
        (hgxγ_sq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwk_nn))
    calc |f (x ℓ ω) - f (x (windowIndex α T k) ω)|
        ≤ max (‖gradient f (x ℓ ω)‖ ^ 2) (‖gradient f (x (windowIndex α T k) ω)‖ ^ 2) / (2 * L) +
            L * ‖x ℓ ω - x (windowIndex α T k) ω‖ ^ 2 := hsm
      _ ≤ (max M_gxℓ M_gxγ * w k) / (2 * L) + L * (M_d * w k) :=
          add_le_add (div_le_div_of_nonneg_right hmax (by positivity))
            (mul_le_mul_of_nonneg_left hxℓ_sq hL.le)
      _ = M_fxℓ * w k := by dsimp only [M_fxℓ]; ring
  have hfx_tot : |f (x ℓ ω) - f xStar| ≤ (M_fxℓ + M_fxγ + M_fz) * w k := by
    have htri : |f (x ℓ ω) - f xStar| ≤
        |f (x ℓ ω) - f (x (windowIndex α T k) ω)| +
          |f (x (windowIndex α T k) ω) - f bk| + |f bk - f xStar| := by
      calc |f (x ℓ ω) - f xStar|
          = |(f (x ℓ ω) - f (x (windowIndex α T k) ω)) +
              (f (x (windowIndex α T k) ω) - f xStar)| := by ring_nf
        _ ≤ |f (x ℓ ω) - f (x (windowIndex α T k) ω)| +
              |f (x (windowIndex α T k) ω) - f xStar| := abs_add_le _ _
        _ = |f (x ℓ ω) - f (x (windowIndex α T k) ω)| +
              |(f (x (windowIndex α T k) ω) - f bk) + (f bk - f xStar)| := by ring_nf
        _ ≤ |f (x ℓ ω) - f (x (windowIndex α T k) ω)| +
              (|f (x (windowIndex α T k) ω) - f bk| + |f bk - f xStar|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = _ := by ring
    calc |f (x ℓ ω) - f xStar|
        ≤ M_fxℓ * w k + M_fxγ * w k + M_fz * w k :=
          htri.trans (add_le_add (add_le_add hfxℓ hfxγ) hfz)
      _ = (M_fxℓ + M_fxγ + M_fz) * w k := by ring
  exact max_le (hfx_tot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hwk_nn))
    (hgxℓ_sq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hwk_nn))

end MeritLojasiewiczAndSetup

section PolynomialClockRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pathwise polynomial-clock convergence rates (`thm:convergence-rate` `(a)`): for any sample
`ω` in `errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e` (`r > 1/2`) and
in `boundedSubseqEvent x`, `{x^k(ω)}` converges to a critical point `x^* ∈ critSet f`, and for
every Łojasiewicz exponent `θ` at `x^*`, `‖x^k(ω) - x^*‖ = O(Δ_k^{-ratePhi r θ})` and
`max |f(x^k(ω)) - f(x^*)| ‖∇f(x^k(ω))‖^2 = O(Δ_k^{-ratePsi r θ})`. -/
theorem convergence_rate_rpow_pathwise [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {L fLow lam nu σ r : ℝ} {f : E → ℝ}
    {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) {ω : Ω}
    (hω_s : ω ∈ errorEvent α (fun k ↦ timeClock α k ^ r) (canonicalWindow L lam nu) e)
    (hω_x : ω ∈ boundedSubseqEvent x) :
    ∃ xStar ∈ critSet f, Tendsto (fun k ↦ x k ω) atTop (𝓝 xStar) ∧
      ∀ θ : ℝ, HasSmoothLojasiewiczAt f xStar θ →
        (fun k ↦ ‖x k ω - xStar‖) =O[atTop] (fun k ↦ timeClock α k ^ (-ratePhi r θ)) ∧
        (fun k ↦ max |f (x k ω) - f xStar| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
          (fun k ↦ timeClock α k ^ (-ratePsi r θ)) := by
  let T := canonicalWindow L lam nu
  have hL : 0 < L := hf.pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hT0 : 0 < T := canonicalWindow_pos hL hlam.2 hnu
  have hr_pos : 0 < r := by linarith
  have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
  have hα := hαβ.isBasicStepSize
  have hω_1 : ω ∈ errorEvent α (fun _ ↦ 1) T e :=
    errorEvent_rpow_subset_errorEvent_one hα_pos hr_pos T e hω_s
  obtain ⟨xStar, hxStar_crit, hsum_d, hx_lim⟩ :=
    iterate_convergence_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω_s hω_x
  refine ⟨xStar, hxStar_crit, hx_lim, fun θ hkl_θ ↦ ?_⟩
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 := (hasSmoothLojasiewiczAt_iff.mp hkl_θ).1
  obtain ⟨C, hC, hmer_kl⟩ := merit_smooth_lojasiewicz_at_exists hf hlam hkl_θ
  obtain ⟨K₁, hK₁, hrec_all⟩ :=
    merit_sub_kl_recursion hf hlam hnu hα hx he hω_1 hmer_kl hx_lim
  obtain ⟨K_lin, hK_lin1, c₁, hc₁, c₂, hc₂, hlin⟩ :=
    timeClock_windowIndex_linear_bounds hα hT0
  have hsum_w : Summable fun j : ℕ ↦
      timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2 := by
    have h1 := mem_errorEvent_iff.mp hω_s
    refine h1.congr fun j ↦ ?_
    have hnn := timeClock_nonneg (fun i hi ↦ (hα_pos i hi).le) (windowIndex α T j)
    rw [← Real.rpow_natCast (timeClock α (windowIndex α T j) ^ r) 2, ← Real.rpow_mul hnn,
      Nat.cast_ofNat, mul_comm r 2]
  have hB_lim : Tendsto (fun k : ℕ ↦ (8 / ((1 - lam) * T)) *
      ∑' i : ℕ, timeClock α (windowIndex α T (k + i)) ^ (2 * r) *
        aggError α T e (k + i) ω ^ 2) atTop (𝓝 0) := by
    have htail : Tendsto (fun k : ℕ ↦
        ∑' i : ℕ, timeClock α (windowIndex α T (k + i)) ^ (2 * r) *
          aggError α T e (k + i) ω ^ 2) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ∑' i : ℕ, timeClock α (windowIndex α T (k + i)) ^ (2 * r) *
            aggError α T e (k + i) ω ^ 2) = fun k ↦
          (∑' j : ℕ, timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2) -
            ∑ j ∈ Finset.range k,
              timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2 := by
        ext k
        have hs := hsum_w.sum_add_tsum_nat_add k
        have h2 : ∑' i : ℕ, timeClock α (windowIndex α T (i + k)) ^ (2 * r) *
              aggError α T e (i + k) ω ^ 2 =
            ∑' i : ℕ, timeClock α (windowIndex α T (k + i)) ^ (2 * r) *
              aggError α T e (k + i) ω ^ 2 := by
          congr 1; ext i; rw [add_comm]
        linarith
      rw [heq]
      have hlim : Tendsto (fun k : ℕ ↦
          (∑' j : ℕ, timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2) -
            ∑ j ∈ Finset.range k,
              timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2) atTop
          (𝓝 ((∑' j : ℕ, timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2) -
            ∑' j : ℕ, timeClock α (windowIndex α T j) ^ (2 * r) * aggError α T e j ω ^ 2)) :=
        tendsto_const_nhds.sub hsum_w.hasSum.tendsto_sum_nat
      rw [sub_self] at hlim
      exact hlim
    simpa only [mul_zero] using htail.const_mul (8 / ((1 - lam) * T))
  have hclk_uk : ∀ k ≥ 1, timeClock α (windowIndex α T k) ^ (2 * r) * tailError lam T α e k ω ≤
      (8 / ((1 - lam) * T)) *
        ∑' i : ℕ, timeClock α (windowIndex α T (k + i)) ^ (2 * r) *
          aggError α T e (k + i) ω ^ 2 := by
    intro k hk
    have hsum_s : Summable fun j : ℕ ↦ aggError α T e j ω ^ 2 := by
      simpa [mem_errorEvent_iff] using hω_1
    have hsum_ki : Summable fun i : ℕ ↦ aggError α T e (k + i) ω ^ 2 :=
      (summable_nat_add_iff k).mpr hsum_s |>.congr fun i ↦ by rw [add_comm]
    have hsum_wki : Summable fun i : ℕ ↦
        timeClock α (windowIndex α T (k + i)) ^ (2 * r) * aggError α T e (k + i) ω ^ 2 :=
      (summable_nat_add_iff k).mpr hsum_w |>.congr fun i ↦ by rw [add_comm]
    have hwk_nn : 0 ≤ timeClock α (windowIndex α T k) ^ (2 * r) :=
      Real.rpow_nonneg (timeClock_nonneg (fun j hj ↦ (hα_pos j hj).le) _) _
    have hle : ∀ i : ℕ,
        timeClock α (windowIndex α T k) ^ (2 * r) * aggError α T e (k + i) ω ^ 2 ≤
          timeClock α (windowIndex α T (k + i)) ^ (2 * r) * aggError α T e (k + i) ω ^ 2 :=
      fun i ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (timeClock_nonneg (fun j hj ↦ (hα_pos j hj).le) _)
          (timeClock_mono (fun j hj ↦ (hα_pos j hj).le)
            ((windowIndex_strictMono α T).monotone (Nat.le_add_right k i))) (by positivity))
        (sq_nonneg _)
    have htsum := (hsum_ki.mul_left (timeClock α (windowIndex α T k) ^ (2 * r))).tsum_le_tsum
      hle hsum_wki
    rw [hsum_ki.tsum_mul_left] at htsum
    rw [tailError_def]
    calc timeClock α (windowIndex α T k) ^ (2 * r) *
          ((8 / ((1 - lam) * T)) * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2)
        = (8 / ((1 - lam) * T)) *
            (timeClock α (windowIndex α T k) ^ (2 * r) * ∑' i : ℕ, aggError α T e (k + i) ω ^ 2) :=
          by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htsum (by positivity)
  obtain ⟨K_u0, hK_u0⟩ := eventually_atTop.mp (hB_lim.eventually (gt_mem_nhds one_pos))
  let K_u : ℕ := max K_u0 K_lin
  have huk_rpow : ∀ k ≥ K_u, tailError lam T α e k ω ≤ c₁ ^ (-2 * r) * (k : ℝ) ^ (-2 * r) := by
    intro k hk
    have hk_lin : K_lin ≤ k := (le_max_right _ _).trans hk
    have hk1 : 1 ≤ k := hK_lin1.trans hk_lin
    have hclk_ge : c₁ * (k : ℝ) ≤ timeClock α (windowIndex α T k) := (hlin k hk_lin).1
    have hclk_pos : 0 < timeClock α (windowIndex α T k) :=
      timeClock_pos hα_pos (hk1.trans (le_windowIndex α T k))
    have h1 : timeClock α (windowIndex α T k) ^ (2 * r) * tailError lam T α e k ω ≤ 1 :=
      (hclk_uk k hk1).trans (hK_u0 k ((le_max_left _ _).trans hk)).le
    have h2 : tailError lam T α e k ω ≤ timeClock α (windowIndex α T k) ^ (-2 * r) := by
      have hw_pos : 0 < timeClock α (windowIndex α T k) ^ (2 * r) := Real.rpow_pos_of_pos hclk_pos _
      rw [show (-2 : ℝ) * r = -(2 * r) by ring, Real.rpow_neg hclk_pos.le, ← one_div]
      have hmul_le :
          tailError lam T α e k ω * timeClock α (windowIndex α T k) ^ (2 * r) ≤ 1 := by
        linarith [mul_comm (timeClock α (windowIndex α T k) ^ (2 * r)) (tailError lam T α e k ω)]
      exact (le_div_iff₀ hw_pos).mpr hmul_le
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have h3 : timeClock α (windowIndex α T k) ^ (-2 * r) ≤ (c₁ * (k : ℝ)) ^ (-2 * r) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hk_pos) hclk_ge (by linarith)
    rw [Real.mul_rpow hc₁.le hk_pos.le] at h3
    exact h2.trans h3
  let C_lam : ℝ := C ^ 2 * T / (200 * (1 - lam))
  have hC_lam_pos : 0 < C_lam := by dsimp only [C_lam]; positivity
  let y : ℕ → ℝ := fun k ↦
    merit f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
      (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) - f xStar + tailError lam T α e k ω
  let k₀ : ℕ := max K₁ K_u
  have hk₀1 : 1 ≤ k₀ := hK₁.trans (le_max_left _ _)
  have hy_nn : ∀ k ≥ k₀, 0 ≤ y k := fun k hk ↦ (hrec_all k ((le_max_left _ _).trans hk)).1
  have hy_isBigO : y =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-ratePsi r θ) := by
    let D : ℝ := 2 * C_lam * (c₁ ^ (-2 * r)) ^ (2 * θ)
    have hD_nn : 0 ≤ D := by positivity
    have hrec_y : ∀ k ≥ k₀,
        y (k + 1) ≤ y k - C_lam * y k ^ (2 * θ) + D * (k : ℝ) ^ (-4 * θ * r) := by
      intro k hk
      have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
      have hku : K_u ≤ k := (le_max_right _ _).trans hk
      have hstep := (hrec_all k hk1).2.2.2.2
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hk₀1.trans hk)
      have huk_nn := tailError_nonneg hlam.2 hT0 α e k ω
      have hu_rpow : tailError lam T α e k ω ^ (2 * θ) ≤
          (c₁ ^ (-2 * r)) ^ (2 * θ) * (k : ℝ) ^ (-4 * θ * r) := by
        calc tailError lam T α e k ω ^ (2 * θ)
            ≤ (c₁ ^ (-2 * r) * (k : ℝ) ^ (-2 * r)) ^ (2 * θ) :=
              Real.rpow_le_rpow huk_nn (huk_rpow k hku) (by linarith [hθ_mem.1])
          _ = (c₁ ^ (-2 * r)) ^ (2 * θ) * ((k : ℝ) ^ (-2 * r)) ^ (2 * θ) :=
              Real.mul_rpow (Real.rpow_nonneg hc₁.le _) (Real.rpow_nonneg hk_pos.le _)
          _ = (c₁ ^ (-2 * r)) ^ (2 * θ) * (k : ℝ) ^ (-4 * θ * r) := by
              rw [← Real.rpow_mul hk_pos.le]; congr 2; ring
      have h2C := mul_le_mul_of_nonneg_left hu_rpow (mul_nonneg zero_le_two hC_lam_pos.le)
      calc y (k + 1)
          ≤ y k - C_lam * y k ^ (2 * θ) + 2 * C_lam * tailError lam T α e k ω ^ (2 * θ) := hstep
        _ ≤ y k - C_lam * y k ^ (2 * θ) + D * (k : ℝ) ^ (-4 * θ * r) := by
            dsimp only [D]; linarith
    rcases eq_or_lt_of_le hθ_mem.1 with hhalf | hgt
    · rw [← hhalf, ratePsi_half]
      have hrec_half : ∀ k ≥ k₀, y (k + 1) ≤ (1 - C_lam) * y k + D * (k : ℝ) ^ (-2 * r) := by
        intro k hk
        have h := hrec_y k hk
        rw [← hhalf] at h
        have h21 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
        have h41 : -4 * (1 / 2 : ℝ) * r = -2 * r := by ring
        rw [h21, Real.rpow_one, h41] at h
        linarith
      exact (poly_rec_half_isBigO hk₀1 hy_nn hC_lam_pos hD_nn hr_pos hrec_half).congr_right
        fun k ↦ by rw [show (-2 : ℝ) * r = -(2 * r) by ring]
    · exact poly_rec_gt_half_isBigO hk₀1 hy_nn hgt hθ_mem.2 hr hC_lam_pos hD_nn hrec_y
  obtain ⟨C_y, hC_y_pos, hC_y_ev⟩ := Asymptotics.isBigO_iff'.mp hy_isBigO
  obtain ⟨K_y, hK_y⟩ := eventually_atTop.mp hC_y_ev
  let K₂ : ℕ := max k₀ K_y
  have hK₂1 : 1 ≤ K₂ := hk₀1.trans (le_max_left _ _)
  let C_u : ℝ := c₁ ^ (-2 * r)
  have hC_u_nn : 0 ≤ C_u := Real.rpow_nonneg hc₁.le _
  have hpsi_le : ratePsi r θ ≤ 2 * r := ratePsi_le_two_mul r θ
  have hpsi_pos : 0 < ratePsi r θ := ratePsi_pos hr hθ_mem
  have hphi_pos : 0 < ratePhi r θ := ratePhi_pos hr hθ_mem
  have hwin_step : ∀ k ≥ K₂,
      0 ≤ y k ∧ 0 ≤ y (k + 1) ∧
        y (k + 1) + (L / 12) * windowDiam α T lam (fun j ↦ x j ω) k ^ 2 +
          (T / (100 * (1 - lam))) *
            ‖meritGrad f L lam (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
              (auxZ lam (fun j ↦ x j ω) (windowIndex α T k))‖ ^ 2 ≤ y k ∧
        y k ≤ C_y * (k : ℝ) ^ (-ratePsi r θ) ∧
        tailError lam T α e k ω ≤ C_u * (k : ℝ) ^ (-ratePsi r θ) := by
    intro k hk
    have hk_k₀ : k₀ ≤ k := (le_max_left _ _).trans hk
    have hk_K₁ : K₁ ≤ k := (le_max_left _ _).trans hk_k₀
    have hk_Ky : K_y ≤ k := (le_max_right _ _).trans hk
    have hk_Ku : K_u ≤ k := (le_max_right _ _).trans hk_k₀
    have hrec_k := hrec_all k hk_K₁
    have hrec_k1 := hrec_all (k + 1) (hk_K₁.trans (Nat.le_succ k))
    have hyk_b := hK_y k hk_Ky
    rw [Real.norm_of_nonneg hrec_k.1,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)] at hyk_b
    have hk1_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hK₂1.trans hk)
    have hrpow_cmp : (k : ℝ) ^ (-2 * r) ≤ (k : ℝ) ^ (-ratePsi r θ) :=
      Real.rpow_le_rpow_of_exponent_le hk1_ge (by linarith)
    have huk_b : tailError lam T α e k ω ≤ C_u * (k : ℝ) ^ (-ratePsi r θ) :=
      (huk_rpow k hk_Ku).trans (mul_le_mul_of_nonneg_left hrpow_cmp hC_u_nn)
    exact ⟨hrec_k.1, hrec_k1.1, hrec_k.2.1, hyk_b, huk_b⟩
  obtain ⟨M, hM_nn, hM_win⟩ := window_to_iterate_rates_of_bound hf hlam hnu hC_y_pos.le
    (C_u := C_u) (w := fun k : ℕ ↦ (k : ℝ) ^ (-ratePsi r θ))
    (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) hwin_step
  have hrate_fg : (fun k ↦ max |f (x k ω) - f xStar| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
      (fun k ↦ timeClock α k ^ (-ratePsi r θ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨M * c₂ ^ ratePsi r θ, ?_⟩
    filter_upwards [eventually_gt_atTop (windowIndex α T K₂)] with ℓ hℓ_gt
    obtain ⟨k, hkK₂, hk_mem⟩ := exists_ge_mem_windowSet_of_lt hℓ_gt
    have hk_lin : K_lin ≤ k :=
      (le_max_right K_u0 K_lin).trans
        ((le_max_right K₁ K_u).trans ((le_max_left k₀ K_y).trans hkK₂))
    have hk1 : 1 ≤ k := hK_lin1.trans hk_lin
    have hℓ1 : 1 ≤ ℓ :=
      (hk1.trans (le_windowIndex α T k)).trans ((mem_windowSet_iff α T k ℓ).mp hk_mem).1.le
    have hclk_ℓ_pos : 0 < timeClock α ℓ := timeClock_pos hα_pos hℓ1
    have hclk_le : timeClock α ℓ ≤ c₂ * (k : ℝ) := by
      have h1 : timeClock α ℓ ≤ timeClock α (windowIndex α T (k + 1)) :=
        timeClock_mono (fun i hi ↦ (hα_pos i hi).le) ((mem_windowSet_iff α T k ℓ).mp hk_mem).2
      exact h1.trans (hlin k hk_lin).2
    have hinv_k : (k : ℝ) ^ (-ratePsi r θ) ≤ c₂ ^ ratePsi r θ * timeClock α ℓ ^ (-ratePsi r θ) := by
      have h1 : timeClock α ℓ ^ ratePsi r θ ≤ (c₂ * (k : ℝ)) ^ ratePsi r θ :=
        Real.rpow_le_rpow hclk_ℓ_pos.le hclk_le hpsi_pos.le
      rw [Real.mul_rpow hc₂.le (Nat.cast_nonneg k)] at h1
      have htp : 0 < timeClock α ℓ ^ ratePsi r θ := Real.rpow_pos_of_pos hclk_ℓ_pos _
      calc (k : ℝ) ^ (-ratePsi r θ)
          = ((k : ℝ) ^ ratePsi r θ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg k) _
        _ = c₂ ^ ratePsi r θ * (c₂ ^ ratePsi r θ * (k : ℝ) ^ ratePsi r θ)⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₂ _).ne', one_mul]
        _ ≤ c₂ ^ ratePsi r θ * (timeClock α ℓ ^ ratePsi r θ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ htp h1) (Real.rpow_nonneg hc₂.le _)
        _ = c₂ ^ ratePsi r θ * timeClock α ℓ ^ (-ratePsi r θ) := by
            rw [Real.rpow_neg hclk_ℓ_pos.le]
    have hfg_nn : 0 ≤ max |f (x ℓ ω) - f xStar| (‖gradient f (x ℓ ω)‖ ^ 2) :=
      le_max_of_le_left (abs_nonneg _)
    rw [Real.norm_of_nonneg hfg_nn, Real.norm_of_nonneg (Real.rpow_nonneg hclk_ℓ_pos.le _)]
    calc max |f (x ℓ ω) - f xStar| (‖gradient f (x ℓ ω)‖ ^ 2)
        ≤ M * (k : ℝ) ^ (-ratePsi r θ) := hM_win k hkK₂ ℓ hk_mem
      _ ≤ M * (c₂ ^ ratePsi r θ * timeClock α ℓ ^ (-ratePsi r θ)) :=
          mul_le_mul_of_nonneg_left hinv_k hM_nn
      _ = M * c₂ ^ ratePsi r θ * timeClock α ℓ ^ (-ratePsi r θ) := by ring
  have hrate_x : (fun k ↦ ‖x k ω - xStar‖) =O[atTop] (fun k ↦ timeClock α k ^ (-ratePhi r θ)) := by
    let ϑ : ℝ := max θ ((1 + 2 * r) / (4 * r))
    obtain ⟨hϑ_mem, hϑ_gt, hphi_min⟩ := ratePhi_eq_min_ϑ hr hθ_mem
    have hϑ_lo : θ ≤ ϑ := hϑ_mem.1
    have hϑ_hi : ϑ < 1 := hϑ_mem.2
    have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by norm_num) (hθ_mem.1.trans hϑ_lo)
    have h2rϑ : 1 < 2 * r * ϑ := by
      have := mul_lt_mul_of_pos_right hϑ_gt (by positivity : 0 < 2 * r)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    obtain ⟨K_kl, hK_kl1, hkl_win⟩ := kl_window_ineq_unified hf hlam hnu hαβ hx he
    let K₃ : ℕ := max K₂ K_kl
    have hK₃1 : 1 ≤ K₃ := hK₂1.trans (le_max_left _ _)
    let sM : ℝ := 150 * (1 + 2 * nu) / (1 - lam) ^ 3
    let sC : ℝ := 3 * (1 + 2 * nu) * C * T
    have hsM_nn : 0 ≤ sM := div_nonneg (by positivity) (pow_nonneg h1lam.le 3)
    have hsC_nn : 0 ≤ sC := by positivity
    let C_sum : ℝ := sM * (C * (1 - ϑ))⁻¹ * C_y ^ (1 - ϑ) +
      sC * (c₁ ^ (-2 * r)) ^ ϑ * (1 + 1 / (2 * r * ϑ - 1))
    have hC_sum_nn : 0 ≤ C_sum := by
      have h1 : 0 < 1 - ϑ := sub_pos.mpr hϑ_hi
      have h2 : 0 < 2 * r * ϑ - 1 := sub_pos.mpr h2rϑ
      dsimp only [C_sum]; positivity
    have htail_d : ∀ m ≥ K₃, ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
        C_sum * (m : ℝ) ^ (-ratePhi r θ) := by
      intro m hm
      have hm_K₂ : K₂ ≤ m := (le_max_left _ _).trans hm
      have hm_k₀ : k₀ ≤ m := (le_max_left _ _).trans hm_K₂
      have hm_K₁ : K₁ ≤ m := (le_max_left _ _).trans hm_k₀
      have hm_K_y : K_y ≤ m := (le_max_right _ _).trans hm_K₂
      have hm_K_u : K_u ≤ m := (le_max_right _ _).trans hm_k₀
      have hm1 : 1 ≤ m := hK₃1.trans hm
      let Ψ : ℕ → ℝ := fun k ↦ klPotential f L lam C ϑ (f xStar)
        (meritFirst lam (fun j ↦ x j ω) (windowIndex α T k))
        (auxZ lam (fun j ↦ x j ω) (windowIndex α T k)) (tailError lam T α e k ω)
      have hpartial : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
            sM * (Ψ m - Ψ (m + N)) +
              sC * ∑ j ∈ Finset.range N, tailError lam T α e (m + j) ω ^ ϑ := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          have hstep_N : windowDiam α T lam (fun i ↦ x i ω) (m + N) ≤
              sM * (Ψ (m + N) - Ψ (m + N + 1)) + sC * tailError lam T α e (m + N) ω ^ ϑ := by
            have hk_K₁ : K₁ ≤ m + N := hm_K₁.trans (Nat.le_add_right m N)
            have hk_Kkl : K_kl ≤ m + N :=
              ((le_max_right K₂ K_kl).trans hm).trans (Nat.le_add_right m N)
            have hrec_mN := hrec_all (m + N) hk_K₁
            have hrec_mN1 := hrec_all (m + N + 1) (hk_K₁.trans (Nat.le_succ _))
            have hfy1 : f xStar ≤ merit f L lam
                (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (m + N)))
                (auxZ lam (fun j ↦ x j ω) (windowIndex α T (m + N))) +
                tailError lam T α e (m + N) ω := by linarith [hrec_mN.1]
            have hfy2 : f xStar ≤ merit f L lam
                (meritFirst lam (fun j ↦ x j ω) (windowIndex α T (m + N + 1)))
                (auxZ lam (fun j ↦ x j ω) (windowIndex α T (m + N + 1))) +
                tailError lam T α e (m + N + 1) ω := by linarith [hrec_mN1.1]
            exact hkl_win ω hω_1 xStar hC hθ_mem hϑ_lo hϑ_hi (m + N) hk_Kkl hrec_mN.2.2.2.1
              hrec_mN.2.2.1 hfy1 hfy2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, show m + (N + 1) = m + N + 1 by omega]
          linarith
      have hΨ_nn : ∀ k ≥ K₁, 0 ≤ Ψ k := fun k hk ↦
        klPotential_nonneg hC hϑ_hi (by linarith [(hrec_all k hk).1])
      have hshift_u : Summable fun j : ℕ ↦ tailError lam T α e (m + j) ω ^ ϑ :=
        (summable_nat_add_iff m).mpr
          (summable_tailError_rpow_of_mem_errorEvent hα_pos hαβ.tendsto_zero
            hα_ns hlam hT0 hr hϑ_gt hϑ_pos hω_s) |>.congr fun j ↦ by rw [add_comm]
      have hpartial' : ∀ N : ℕ,
          ∑ j ∈ Finset.range N, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
            sM * Ψ m + sC * ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ := by
        intro N
        have h1 := hpartial N
        have hΨ_mN : 0 ≤ Ψ (m + N) := hΨ_nn (m + N) (hm_K₁.trans (Nat.le_add_right m N))
        have hu_le : ∑ j ∈ Finset.range N, tailError lam T α e (m + j) ω ^ ϑ ≤
            ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ :=
          hshift_u.sum_le_tsum _ fun _ _ ↦
            Real.rpow_nonneg (tailError_nonneg hlam.2 hT0 α e _ ω) ϑ
        nlinarith [hsM_nn, hsC_nn, hΨ_mN, hu_le]
      have hshift_d : Summable fun j : ℕ ↦ windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
        (summable_nat_add_iff m).mpr hsum_d |>.congr fun j ↦ by rw [add_comm]
      have hsum_d_le : ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) ≤
          sM * Ψ m + sC * ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ :=
        le_of_tendsto hshift_d.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial')
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hΨ_bound : Ψ m ≤ (C * (1 - ϑ))⁻¹ * C_y ^ (1 - ϑ) * (m : ℝ) ^ (-ratePhi r θ) := by
        have hym := (hwin_step m hm_K₂).2.2.2.1
        have h1ϑ : 0 < 1 - ϑ := sub_pos.mpr hϑ_hi
        have hrpow_y : y m ^ (1 - ϑ) ≤ (C_y * (m : ℝ) ^ (-ratePsi r θ)) ^ (1 - ϑ) :=
          Real.rpow_le_rpow (hwin_step m hm_K₂).1 hym h1ϑ.le
        rw [Real.mul_rpow hC_y_pos.le (Real.rpow_nonneg hm_pos.le _),
          ← Real.rpow_mul hm_pos.le] at hrpow_y
        have hexp_cmp : (m : ℝ) ^ (-ratePsi r θ * (1 - ϑ)) ≤ (m : ℝ) ^ (-ratePhi r θ) := by
          refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
          have h1 := min_le_left ((1 - ϑ) * ratePsi r θ) (2 * r * ϑ - 1)
          rw [← hphi_min] at h1
          linarith
        have hΨ_eq : Ψ m = (C * (1 - ϑ))⁻¹ * y m ^ (1 - ϑ) := klPotential_def ..
        rw [hΨ_eq]
        calc (C * (1 - ϑ))⁻¹ * y m ^ (1 - ϑ)
            ≤ (C * (1 - ϑ))⁻¹ * (C_y ^ (1 - ϑ) * (m : ℝ) ^ (-ratePsi r θ * (1 - ϑ))) :=
              mul_le_mul_of_nonneg_left hrpow_y (by positivity)
          _ ≤ (C * (1 - ϑ))⁻¹ * (C_y ^ (1 - ϑ) * (m : ℝ) ^ (-ratePhi r θ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
                (by positivity)
          _ = _ := by ring
      have hu_tsum_bound : ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ ≤
          (c₁ ^ (-2 * r)) ^ ϑ * (1 + 1 / (2 * r * ϑ - 1)) * (m : ℝ) ^ (-ratePhi r θ) := by
        have hsum_neg : Summable fun j : ℕ ↦ ((j + m : ℕ) : ℝ) ^ (-(2 * r * ϑ)) := by
          have h0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * r * ϑ))⁻¹ :=
            Real.summable_nat_rpow_inv.mpr h2rϑ
          exact ((summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * r * ϑ))⁻¹) m).mpr h0).congr
            fun j ↦ by rw [Real.rpow_neg (by positivity)]
        have hpt : ∀ j : ℕ, tailError lam T α e (m + j) ω ^ ϑ ≤
            (c₁ ^ (-2 * r)) ^ ϑ * ((j + m : ℕ) : ℝ) ^ (-(2 * r * ϑ)) := fun j ↦ by
          have hmj_pos : (0 : ℝ) < (j + m : ℕ) := by positivity
          have hu_j := huk_rpow (m + j) (hm_K_u.trans (Nat.le_add_right m j))
          have hu_nn := tailError_nonneg hlam.2 hT0 α e (m + j) ω
          calc tailError lam T α e (m + j) ω ^ ϑ
              ≤ (c₁ ^ (-2 * r) * ((m + j : ℕ) : ℝ) ^ (-2 * r)) ^ ϑ :=
                Real.rpow_le_rpow hu_nn hu_j hϑ_pos.le
            _ = (c₁ ^ (-2 * r)) ^ ϑ * (((m + j : ℕ) : ℝ) ^ (-2 * r)) ^ ϑ :=
                Real.mul_rpow (Real.rpow_nonneg hc₁.le _) (Real.rpow_nonneg (by positivity) _)
            _ = (c₁ ^ (-2 * r)) ^ ϑ * ((j + m : ℕ) : ℝ) ^ (-(2 * r * ϑ)) := by
                rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((m + j : ℕ) : ℝ)),
                  Nat.add_comm m j, show (-2 * r) * ϑ = -(2 * r * ϑ) by ring]
        have htsum_1 : ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ ≤
            (c₁ ^ (-2 * r)) ^ ϑ * ∑' j : ℕ, ((j + m : ℕ) : ℝ) ^ (-(2 * r * ϑ)) := by
          rw [← hsum_neg.tsum_mul_left]
          exact hshift_u.tsum_le_tsum hpt (hsum_neg.mul_left _)
        have htsum_2 := tsum_rpow_neg_le h2rϑ hm1
        have hexp_cmp : (m : ℝ) ^ (1 - 2 * r * ϑ) ≤ (m : ℝ) ^ (-ratePhi r θ) := by
          refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
          have h1 := min_le_right ((1 - ϑ) * ratePsi r θ) (2 * r * ϑ - 1)
          rw [← hphi_min] at h1
          linarith
        calc ∑' j : ℕ, tailError lam T α e (m + j) ω ^ ϑ
            ≤ (c₁ ^ (-2 * r)) ^ ϑ * ((1 + 1 / (2 * r * ϑ - 1)) * (m : ℝ) ^ (1 - 2 * r * ϑ)) :=
              htsum_1.trans (mul_le_mul_of_nonneg_left htsum_2 (by positivity))
          _ ≤ (c₁ ^ (-2 * r)) ^ ϑ * ((1 + 1 / (2 * r * ϑ - 1)) * (m : ℝ) ^ (-ratePhi r θ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cmp (by positivity))
                (by positivity)
          _ = _ := by ring
      calc ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j)
          ≤ sM * ((C * (1 - ϑ))⁻¹ * C_y ^ (1 - ϑ) * (m : ℝ) ^ (-ratePhi r θ)) +
              sC * ((c₁ ^ (-2 * r)) ^ ϑ * (1 + 1 / (2 * r * ϑ - 1)) *
                (m : ℝ) ^ (-ratePhi r θ)) :=
            hsum_d_le.trans (add_le_add (mul_le_mul_of_nonneg_left hΨ_bound hsM_nn)
              (mul_le_mul_of_nonneg_left hu_tsum_bound hsC_nn))
        _ = C_sum * (m : ℝ) ^ (-ratePhi r θ) := by dsimp only [C_sum]; ring
    refine Asymptotics.isBigO_iff.mpr ⟨2 * C_sum * c₂ ^ ratePhi r θ, ?_⟩
    filter_upwards [eventually_gt_atTop (windowIndex α T K₃)] with ℓ hℓ_gt
    obtain ⟨m, hmK₃, hm_mem⟩ := exists_ge_mem_windowSet_of_lt hℓ_gt
    have hm_lin : K_lin ≤ m :=
      (le_max_right K_u0 K_lin).trans ((le_max_right K₁ K_u).trans
        ((le_max_left k₀ K_y).trans ((le_max_left K₂ K_kl).trans hmK₃)))
    have hm1 : 1 ≤ m := hK_lin1.trans hm_lin
    have hℓ1 : 1 ≤ ℓ :=
      (hm1.trans (le_windowIndex α T m)).trans ((mem_windowSet_iff α T m ℓ).mp hm_mem).1.le
    have hclk_ℓ_pos : 0 < timeClock α ℓ := timeClock_pos hα_pos hℓ1
    have hclk_le : timeClock α ℓ ≤ c₂ * (m : ℝ) := by
      have h1 : timeClock α ℓ ≤ timeClock α (windowIndex α T (m + 1)) :=
        timeClock_mono (fun i hi ↦ (hα_pos i hi).le) ((mem_windowSet_iff α T m ℓ).mp hm_mem).2
      exact h1.trans (hlin m hm_lin).2
    have hinv_m : (m : ℝ) ^ (-ratePhi r θ) ≤ c₂ ^ ratePhi r θ * timeClock α ℓ ^ (-ratePhi r θ) := by
      have h1 : timeClock α ℓ ^ ratePhi r θ ≤ (c₂ * (m : ℝ)) ^ ratePhi r θ :=
        Real.rpow_le_rpow hclk_ℓ_pos.le hclk_le hphi_pos.le
      rw [Real.mul_rpow hc₂.le (Nat.cast_nonneg m)] at h1
      have htp : 0 < timeClock α ℓ ^ ratePhi r θ := Real.rpow_pos_of_pos hclk_ℓ_pos _
      calc (m : ℝ) ^ (-ratePhi r θ)
          = ((m : ℝ) ^ ratePhi r θ)⁻¹ := Real.rpow_neg (Nat.cast_nonneg m) _
        _ = c₂ ^ ratePhi r θ * (c₂ ^ ratePhi r θ * (m : ℝ) ^ ratePhi r θ)⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc₂ _).ne', one_mul]
        _ ≤ c₂ ^ ratePhi r θ * (timeClock α ℓ ^ ratePhi r θ)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ htp h1) (Real.rpow_nonneg hc₂.le _)
        _ = c₂ ^ ratePhi r θ * timeClock α ℓ ^ (-ratePhi r θ) := by
            rw [Real.rpow_neg hclk_ℓ_pos.le]
    have hshift_d : Summable fun j : ℕ ↦ windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
      (summable_nat_add_iff m).mpr hsum_d |>.congr fun j ↦ by rw [add_comm]
    have hdm_le : windowDiam α T lam (fun i ↦ x i ω) m ≤
        ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) :=
      hshift_d.le_tsum 0 fun _ _ ↦ windowDiam_nonneg α T lam _ _
    have hdist_le := norm_sub_limit_le_tsum_windowDiam hsum_d hx_lim hm_mem
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hclk_ℓ_pos.le _)]
    calc ‖x ℓ ω - xStar‖
        ≤ windowDiam α T lam (fun i ↦ x i ω) m +
            ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) := hdist_le
      _ ≤ 2 * ∑' j : ℕ, windowDiam α T lam (fun i ↦ x i ω) (m + j) := by linarith
      _ ≤ 2 * (C_sum * (m : ℝ) ^ (-ratePhi r θ)) :=
          mul_le_mul_of_nonneg_left (htail_d m hmK₃) zero_le_two
      _ ≤ 2 * (C_sum * (c₂ ^ ratePhi r θ * timeClock α ℓ ^ (-ratePhi r θ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_m hC_sum_nn) zero_le_two
      _ = 2 * C_sum * c₂ ^ ratePhi r θ * timeClock α ℓ ^ (-ratePhi r θ) := by ring
  exact ⟨hrate_x, hrate_fg⟩

/-- **Polynomial-clock local convergence rates (`thm:convergence-rate` `(a)`)**: there exists a
strongly measurable critical-point mapping `x^* : Ω → E` and a measurable event
`R ⊆ boundedSubseqEvent x` with `P R = P (boundedSubseqEvent x)` such that on `R`,
`x^k(ω) → x^*(ω) ∈ critSet f`, `‖x^k(ω) - x^*(ω)‖ = O(Δ_k^{-φ(θ)})`, and
`max(|f(x^k(ω)) - f(x^*(ω))|, ‖∇f(x^k(ω))‖^2) = O(Δ_k^{-ψ(θ)})` for every Łojasiewicz exponent
`θ` at `x^*(ω)`. -/
theorem convergence_rate_rpow [ProperSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {L fLow lam nu σ r : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x e : ℕ → Ω → E}
    (hf : IsSmoothLowerBounded L fLow f) (hkl : HasLojasiewiczOnCrit f)
    (hlam : lam ∈ Set.Ico (0 : ℝ) 1) (hnu : 0 ≤ nu)
    (hα_pos : ∀ k ≥ 1, 0 < α k) (hα_anti : AntitoneOn α (Set.Ici 1))
    (hα_ns : ¬ Summable α) (hr : 1 / 2 < r)
    (hα_sum : Summable fun k : ℕ ↦ α k ^ 2 * timeClock α k ^ (2 * r))
    (hx : IsSGDMProcess ℱ f lam nu α x e) (he : IsSGDMNoise e ℱ P σ) :
    ∃ xStar : Ω → E, StronglyMeasurable xStar ∧
      ∃ R : Set Ω, MeasurableSet R ∧ R ⊆ boundedSubseqEvent x ∧ P R = P (boundedSubseqEvent x) ∧
        ∀ ω ∈ R, xStar ω ∈ critSet f ∧ Tendsto (fun k ↦ x k ω) atTop (𝓝 (xStar ω)) ∧
          ∀ θ : ℝ, HasSmoothLojasiewiczAt f (xStar ω) θ →
            (fun k ↦ ‖x k ω - xStar ω‖) =O[atTop] (fun k ↦ timeClock α k ^ (-ratePhi r θ)) ∧
            (fun k ↦ max |f (x k ω) - f (xStar ω)| (‖gradient f (x k ω)‖ ^ 2)) =O[atTop]
              (fun k ↦ timeClock α k ^ (-ratePsi r θ)) := by
  let T := canonicalWindow L lam nu
  have hαβ := isAdmissibleStepSize_timeClock_rpow hα_pos hα_anti hα_ns hr hα_sum
  have hx_meas : ∀ k, StronglyMeasurable (x k) := fun k ↦ (hx.stronglyAdapted k).mono (ℱ.le k)
  have he_meas : ∀ k, StronglyMeasurable (e k) :=
    fun k ↦ (he.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))
  let R : Set Ω := errorEvent α (fun k ↦ timeClock α k ^ r) T e ∩ boundedSubseqEvent x
  have hR_meas : MeasurableSet R :=
    (measurableSet_errorEvent he_meas).inter (measurableSet_boundedSubseqEvent hx_meas)
  have hR_prob : P R = P (boundedSubseqEvent x) :=
    measure_inter_eq_of_measure_eq_one (measurableSet_boundedSubseqEvent hx_meas)
      (prob_errorEvent_eq_one he hαβ)
  refine ⟨limitIter x, stronglyMeasurable_limitIter hx_meas, R, hR_meas,
    Set.inter_subset_right, hR_prob, fun ω hω ↦ ?_⟩
  obtain ⟨z, hz_crit, hz_lim, hrate⟩ :=
    convergence_rate_rpow_pathwise hf hkl hlam hnu hα_pos hα_anti hα_ns hr hα_sum hx he hω.1 hω.2
  obtain ⟨hlim, heq⟩ := tendsto_limitIter_of_tendsto hz_lim
  refine ⟨heq ▸ hz_crit, hlim, fun θ hθ ↦ ?_⟩
  rw [heq] at hθ ⊢
  exact hrate θ hθ

end PolynomialClockRates

end Papers.arxiv_2405_16954
