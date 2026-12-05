module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaTwoNegBinomial
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Explicit Phase Transitions for $\kappa = 2$ (`Theorem~\ref{thm:kappa=2}`)

This module proves parts `(1)`, `(2)`, and `(4)` of `Theorem~\ref{thm:kappa=2}` of
`arXiv:2406.00831v1` (Binomial$(d, \pi)$, Poisson$(\lambda)$, and two-point $\{0, d\}$) and combines
them with `thm_kappa2_negBinomial` into the unified `thm_kappa2`.

## Main declarations

- `Papers.arxiv_2406_00831.thm_kappa2_binomial`
- `Papers.arxiv_2406_00831.thm_kappa2_poisson`
- `Papers.arxiv_2406_00831.thm_kappa2_zeroD`
- `Papers.arxiv_2406_00831.thm_kappa2`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:kappa=2}`) and §6.6.1, §6.6.2, §6.6.4.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. PGF derivatives and algebraic power inequalities -/

section Helpers

private lemma hasDerivAt_pgf_binomial (d : ℕ) (π : unitInterval) (t : ℝ) :
    HasDerivAt (TauCeti.Probability.pgf id (ProbabilityTheory.binomial d π))
      ((π : ℝ) * (d : ℝ) * (1 - (π : ℝ) + (π : ℝ) * t) ^ (d - 1)) t := by
  have hfun : TauCeti.Probability.pgf id (ProbabilityTheory.binomial d π) =
      fun s ↦ (1 - (π : ℝ) + (π : ℝ) * s) ^ d :=
    funext (TauCeti.Probability.pgf_binomial d π)
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (π : ℝ) + (π : ℝ) * s) (π : ℝ) t := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul (π : ℝ)).const_add (1 - (π : ℝ))
  refine ((hasDerivAt_pow d _).comp t hlin).congr_deriv ?_
  ring

private lemma hasDerivAt_pgf_poisson (lam : ℝ≥0) (t : ℝ) :
    HasDerivAt (TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure lam))
      ((lam : ℝ) * Real.exp ((lam : ℝ) * (t - 1))) t := by
  have hfun : TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure lam) =
      fun s ↦ Real.exp ((lam : ℝ) * (s - 1)) :=
    funext (TauCeti.Probability.pgf_poissonMeasure lam)
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ (lam : ℝ) * (s - 1)) (lam : ℝ) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const 1).const_mul (lam : ℝ)
  refine hlin.exp.congr_deriv ?_
  ring

private lemma power_deriv_bound {d : ℕ} (hd : 2 ≤ d) {α q t : ℝ} (hα : 0 < α) (hq : 0 < q)
    (ht0 : 0 ≤ t) (ht1 : 0 ≤ q - α * t ^ d)
    (hthr : α * q ^ (d - 1) ≤ ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d) :
    α ^ 2 * (d : ℝ) ^ 2 * ((q - α * t ^ d) * t) ^ (d - 1) ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hprod_nonneg : 0 ≤ (q - α * t ^ d) * t := mul_nonneg ht1 ht0
  refine le_of_pow_le_pow_left₀ (by omega : d ≠ 0) zero_le_one ?_
  let c : ℝ := (q / (((d : ℝ) + 1) * α)) ^ ((d : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc_pow : c ^ d = q / (((d : ℝ) + 1) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one]
  have hineq := pow_succ_sub_mul_add_nonneg (div_nonneg ht0 hc_pos.le) d
  have hqt : (q - α * t ^ d) * t ≤ α * c ^ (d + 1) * d := by
    have hmul := mul_le_mul_of_nonneg_left
      (show ((d : ℝ) + 1) * (t / c) - (t / c) ^ (d + 1) ≤ d from by linarith)
      (show 0 ≤ α * c ^ (d + 1) by positivity)
    have hL : α * c ^ (d + 1) * (((d : ℝ) + 1) * (t / c) - (t / c) ^ (d + 1)) =
        (q - α * t ^ d) * t := by
      have hcd : α * c ^ (d + 1) / c = α * c ^ d := by rw [pow_succ]; field_simp
      have hqeq : α * c ^ d * (d + 1) = q := by rw [hc_pow]; field_simp
      calc α * c ^ (d + 1) * (((d : ℝ) + 1) * (t / c) - (t / c) ^ (d + 1))
          = (α * c ^ (d + 1) / c) * ((d : ℝ) + 1) * t - α * (t ^ (d + 1)) := by
              rw [mul_sub, div_pow]; field_simp
        _ = q * t - α * t ^ (d + 1) := by rw [hcd, hqeq]
        _ = (q - α * t ^ d) * t := by rw [pow_succ]; ring
    linarith
  have hpow_le : ((q - α * t ^ d) * t) ^ d ≤
      (d : ℝ) ^ d * q ^ (d + 1) / (((d : ℝ) + 1) ^ (d + 1) * α) := by
    calc ((q - α * t ^ d) * t) ^ d
        ≤ (α * c ^ (d + 1) * d) ^ d := pow_le_pow_left₀ hprod_nonneg hqt d
      _ = (α * d) ^ d * (c ^ d) ^ (d + 1) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm (d + 1) d, pow_mul]; ring
      _ = (d : ℝ) ^ d * q ^ (d + 1) / (((d : ℝ) + 1) ^ (d + 1) * α) := by
          rw [hc_pow, div_pow, mul_pow, mul_pow, pow_succ α d]
          have hαne : α ≠ 0 := hα.ne'
          field_simp
  let m : ℕ := d - 1
  have hm : d = m + 1 := by omega
  have hfull : (α ^ 2 * (d : ℝ) ^ 2 * ((q - α * t ^ d) * t) ^ (d - 1)) ^ d ≤
      (α * q ^ (d - 1) * (d : ℝ) ^ d / ((d : ℝ) + 1) ^ (d - 1)) ^ (d + 1) := by
    have hpow_d1 := pow_le_pow_left₀ (pow_nonneg hprod_nonneg d) hpow_le (d - 1)
    have hL_eq : (α ^ 2 * (d : ℝ) ^ 2 * ((q - α * t ^ d) * t) ^ (d - 1)) ^ d =
        (α ^ (2 * d) * (d : ℝ) ^ (2 * d)) * (((q - α * t ^ d) * t) ^ d) ^ (d - 1) := by
      rw [mul_pow, mul_pow, ← pow_mul α 2 d, ← pow_mul (d : ℝ) 2 d,
        ← pow_mul ((q - α * t ^ d) * t) (d - 1) d, mul_comm (d - 1) d,
        pow_mul ((q - α * t ^ d) * t) d (d - 1)]
    rw [hL_eq]
    refine (mul_le_mul_of_nonneg_left hpow_d1 (by positivity)).trans_eq ?_
    change α ^ (2 * d) * (d : ℝ) ^ (2 * d) *
        ((d : ℝ) ^ d * q ^ (d + 1) / (((d : ℝ) + 1) ^ (d + 1) * α)) ^ m =
        (α * q ^ m * (d : ℝ) ^ d / ((d : ℝ) + 1) ^ m) ^ (d + 1)
    rw [hm, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hαne : α ≠ 0 := hα.ne'
    have hdp1 : ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp only [Nat.cast_add, Nat.cast_one]
    have he1 : α ^ (2 * (m + 1)) = α ^ (m + 1 + 1) * α ^ m := by
      rw [← pow_add]; congr 1; omega
    have he2 : ((m : ℝ) + 1) ^ (2 * (m + 1)) * ((m : ℝ) + 1) ^ ((m + 1) * m) =
        ((m : ℝ) + 1) ^ ((m + 1) * (m + 1 + 1)) := by
      rw [← pow_add]; congr 1; ring
    have he3 : q ^ ((m + 1 + 1) * m) = q ^ (m * (m + 1 + 1)) := by congr 1; ring
    have he4 : ((m : ℝ) + 1 + 1) ^ ((m + 1 + 1) * m) =
        ((m : ℝ) + 1 + 1) ^ (m * (m + 1 + 1)) := by congr 1; ring
    calc α ^ (2 * (m + 1)) * ((m : ℝ) + 1) ^ (2 * (m + 1)) *
          ((m : ℝ) + 1) ^ ((m + 1) * m) * q ^ ((m + 1 + 1) * m) *
          ((m : ℝ) + 1 + 1) ^ (m * (m + 1 + 1))
        = (α ^ (2 * (m + 1))) * (((m : ℝ) + 1) ^ (2 * (m + 1)) *
            ((m : ℝ) + 1) ^ ((m + 1) * m)) * q ^ ((m + 1 + 1) * m) *
            ((m : ℝ) + 1 + 1) ^ (m * (m + 1 + 1)) := by ring
      _ = ((m : ℝ) + 1 + 1) ^ ((m + 1 + 1) * m) * α ^ m * α ^ (m + 1 + 1) *
            q ^ (m * (m + 1 + 1)) * ((m : ℝ) + 1) ^ ((m + 1) * (m + 1 + 1)) := by
          rw [he1, he2, he3, he4]; ring
  have hbase : α * q ^ (d - 1) * (d : ℝ) ^ d / ((d : ℝ) + 1) ^ (d - 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hthr (show 0 ≤ (d : ℝ) ^ d by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at hmul
  exact hfull.trans ((pow_le_one₀ (by positivity) hbase).trans_eq (one_pow d).symm)

private lemma power_point_ineq {d : ℕ} (hd : 2 ≤ d) {α q : ℝ} (hα : 0 < α) (hq : 0 < q)
    (hfail : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d < α * q ^ (d - 1)) :
    let s₀ : ℝ := (q / (((d : ℝ) + 1) * α)) ^ ((d : ℝ)⁻¹)
    q - α * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d ≤ s₀ ∧ s₀ < (d : ℝ) * q / ((d : ℝ) + 1) := by
  intro s₀
  have hd_pos : (0 : ℝ) < d := by positivity
  have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
  have hs₀_pow : s₀ ^ d = q / (((d : ℝ) + 1) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne',
      Real.rpow_one]
  let a : ℝ := (d : ℝ) * q / (((d : ℝ) + 1) * s₀)
  have hineq := pow_succ_sub_mul_add_nonneg (show 0 ≤ a by positivity) d
  have h1 : q - α * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d ≤ s₀ := by
    have hmul := mul_le_mul_of_nonneg_left
      (show ((d : ℝ) + 1) * a - a ^ (d + 1) ≤ d from by linarith)
      (show 0 ≤ s₀ / d by positivity)
    have hL : (s₀ / d) * (((d : ℝ) + 1) * a - a ^ (d + 1)) =
        q - α * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d := by
      have ha1 : (s₀ / d) * (((d : ℝ) + 1) * a) = q := by dsimp [a]; field_simp
      have ha2 : (s₀ / d) * a ^ (d + 1) = α * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d := by
        dsimp [a]
        rw [pow_succ, div_pow, mul_pow, mul_pow, hs₀_pow, div_pow, mul_pow]
        have hd1ne : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [mul_sub, ha1, ha2]
    have hR : (s₀ / d) * d = s₀ := by field_simp
    linarith
  have h2 : s₀ < (d : ℝ) * q / ((d : ℝ) + 1) := by
    refine lt_of_pow_lt_pow_left₀ d (by positivity) ?_
    rw [hs₀_pow, div_pow, mul_pow]
    have hm : d = (d - 1) + 1 := by omega
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow_dp1 : ((d : ℝ) + 1) ^ d = ((d : ℝ) + 1) ^ (d - 1) * ((d : ℝ) + 1) := by
      rw [← pow_succ, ← hm]
    have hpow_q : q ^ d = q ^ (d - 1) * q := by
      rw [← pow_succ, ← hm]
    have hmul0 := mul_lt_mul_of_pos_right hfail
      (show 0 < (d : ℝ) ^ d * ((d : ℝ) + 1) by positivity)
    have hmul : ((d : ℝ) + 1) ^ d < α * q ^ (d - 1) * ((d : ℝ) ^ d * ((d : ℝ) + 1)) := by
      have hleft : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d * ((d : ℝ) ^ d * ((d : ℝ) + 1)) =
          ((d : ℝ) + 1) ^ d := by
        rw [hpow_dp1]; field_simp
      linarith [hmul0, hleft]
    calc q * ((d : ℝ) + 1) ^ d
        < q * (α * q ^ (d - 1) * ((d : ℝ) ^ d * ((d : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left hmul hq
      _ = ((d : ℝ) ^ d * q ^ d) * (((d : ℝ) + 1) * α) := by
          rw [hpow_q]; ring
  exact ⟨h1, h2⟩

end Helpers

/-! ### 2. `Theorem~\ref{thm:kappa=2}` parts `(1)`, `(2)`, `(4)` and combined theorem -/

section TheoremKappa2

/-- **`Theorem~\ref{thm:kappa=2}` part (1)** (`Binomial(d, \pi)`): for $d \ge 2$ and
$0 < \pi \le 1$, $d_{1,1} = 0$ if and only if
$(1 - p_{-1} - p_1)\pi(1 - \pi p_1)^{d - 1} \le (d + 1)^{d - 1} d^{-d}$. -/
theorem thm_kappa2_binomial {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {d : ℕ} (hd : 2 ≤ d) {π : unitInterval} (hπ : 0 < (π : ℝ)) :
    drawProb (ProbabilityTheory.binomial d π) pm1 p0 p1 2 1 1 = 0 ↔
      (1 - pm1 - p1) * (π : ℝ) * (1 - (π : ℝ) * p1) ^ (d - 1) ≤
        ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by
  have hp0_eq : 1 - pm1 - p1 = p0 := by linarith
  rw [hp0_eq]
  have hπ1 : (π : ℝ) ≤ 1 := π.2.2
  have hq_nonneg : 0 ≤ 1 - (π : ℝ) * p1 := by nlinarith [show p1 ≤ 1 by linarith]
  constructor
  · intro hd0
    by_contra hfail; push Not at hfail
    have hq_pos : 0 < 1 - (π : ℝ) * p1 := by
      refine lt_of_le_of_ne hq_nonneg fun heq ↦ ?_
      have h0 : p0 * (π : ℝ) * (1 - (π : ℝ) * p1) ^ (d - 1) = 0 := by
        rw [← heq, zero_pow (by omega : d - 1 ≠ 0)]; ring
      have hrhs : (0 : ℝ) < ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by positivity
      linarith
    have hp0_pos : 0 < p0 := by
      by_contra hle
      have : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
      have hrhs : (0 : ℝ) < ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by positivity
      subst this; simp at hfail; linarith
    let q : ℝ := 1 - (π : ℝ) * p1
    let α : ℝ := (π : ℝ) * p0
    have hα_pos : 0 < α := mul_pos hπ hp0_pos
    have hfail' : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d < α * q ^ (d - 1) := by
      dsimp [α, q]; linarith
    obtain ⟨h1, h2⟩ := power_point_ineq hd hα_pos hq_pos hfail'
    let s₀ : ℝ := (q / (((d : ℝ) + 1) * α)) ^ ((d : ℝ)⁻¹)
    let x₀ : ℝ := (s₀ - (1 - (π : ℝ))) / (π : ℝ)
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
    have hs₀_pow : s₀ ^ d = q / (((d : ℝ) + 1) * α) := by
      have hd_pos : (0 : ℝ) < d := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    have hx₀_lt1 : x₀ < 1 := by
      have hq1 : (d : ℝ) * q / ((d : ℝ) + 1) < 1 := by
        have : q ≤ 1 := by dsimp [q]; nlinarith
        rw [div_lt_one (by positivity)]; nlinarith
      have hs₀_lt1 : s₀ < 1 := h2.trans hq1
      dsimp [x₀]; rw [div_lt_one hπ]; linarith
    have hx₀_pos : 0 < x₀ := by
      dsimp [x₀]; rw [div_pos_iff_of_pos_right hπ]
      have hbin : ((d : ℝ) + 1) * (π : ℝ) * (1 - (π : ℝ)) ^ d < 1 := by
        have hsum1 : ((π : ℝ) + (1 - (π : ℝ))) ^ (d + 1) = 1 := by simp
        rw [add_pow] at hsum1
        have hsum_ge :
            ∑ k ∈ ({0, 1} : Finset ℕ), (π : ℝ) ^ k * (1 - (π : ℝ)) ^ (d + 1 - k) *
              ((d + 1).choose k : ℝ) ≤ 1 := by
          conv_rhs => rw [← hsum1]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ ?_)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
          · positivity
        have h01 : (0 : ℕ) ≠ 1 := by decide
        rw [Finset.sum_pair h01] at hsum_ge
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
          mul_one, pow_one, Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_add] at hsum_ge
        rcases lt_or_eq_of_le hπ1 with hπlt | hπeq
        · have : 0 < (1 - (π : ℝ)) ^ (d + 1) := pow_pos (sub_pos.mpr hπlt) (d + 1)
          linarith
        · rw [hπeq, sub_self, zero_pow (by omega), mul_zero]
          exact zero_lt_one
      have hmul_lt : ((d : ℝ) + 1) * α * (1 - (π : ℝ)) ^ d < q := by
        have hp0_le_q : p0 ≤ q := by dsimp [q]; nlinarith [show p0 ≤ 1 - p1 by linarith]
        calc ((d : ℝ) + 1) * α * (1 - (π : ℝ)) ^ d
            = (((d : ℝ) + 1) * (π : ℝ) * (1 - (π : ℝ)) ^ d) * p0 := by dsimp [α]; ring
          _ ≤ (((d : ℝ) + 1) * (π : ℝ) * (1 - (π : ℝ)) ^ d) * q :=
              mul_le_mul_of_nonneg_left hp0_le_q (by positivity)
          _ < 1 * q := mul_lt_mul_of_pos_right hbin hq_pos
          _ = q := one_mul q
      have hpow_lt : (1 - (π : ℝ)) ^ d < s₀ ^ d := by
        rw [hs₀_pow, lt_div_iff₀ (by positivity)]
        linarith
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ hs₀_pos.le (show s₀ ≤ 1 - (π : ℝ) by linarith) d
      linarith
    have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_lt1.le⟩
    have hsx₀ : 1 - (π : ℝ) + (π : ℝ) * x₀ = s₀ := by dsimp [x₀]; field_simp; ring
    have hg_x₀ : 1 - (π : ℝ) + (π : ℝ) * gKappa2 (ProbabilityTheory.binomial d π) p0 p1 x₀ =
        (d : ℝ) * q / ((d : ℝ) + 1) := by
      rw [gKappa2_apply, TauCeti.Probability.pgf_binomial, hsx₀, hs₀_pow]
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have hdp1 : (d : ℝ) + 1 ≠ 0 := by positivity
      dsimp [q, α]; field_simp; ring
    have hh_x₀ : hKappa2 (ProbabilityTheory.binomial d π) p0 p1 x₀ ≤ x₀ := by
      have hh_s : 1 - (π : ℝ) + (π : ℝ) * hKappa2 (ProbabilityTheory.binomial d π) p0 p1 x₀ ≤
          s₀ := by
        rw [hKappa2_apply, gKappa2_apply, TauCeti.Probability.pgf_binomial, hg_x₀]
        calc 1 - (π : ℝ) + (π : ℝ) * (1 - p1 - p0 * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d)
            = q - α * ((d : ℝ) * q / ((d : ℝ) + 1)) ^ d := by dsimp [q, α]; ring
          _ ≤ s₀ := h1
      rw [← hsx₀] at hh_s
      nlinarith
    have hg_gt : x₀ < gKappa2 (ProbabilityTheory.binomial d π) p0 p1 x₀ := by
      have : 1 - (π : ℝ) + (π : ℝ) * x₀ <
          1 - (π : ℝ) + (π : ℝ) * gKappa2 (ProbabilityTheory.binomial d π) p0 p1 x₀ := by
        rw [hsx₀, hg_x₀]; exact h2
      nlinarith
    exact False.elim (drawProb_kappa2_ne_zero_of_point (ProbabilityTheory.binomial d π)
      hpm1 hp0 hp1 hsum hx₀_mem hh_x₀ hg_gt hd0)
  · intro hthr
    have hp0_or : p0 < 1 ∨ 0 < (ProbabilityTheory.binomial d π).real {0} := by
      rcases lt_or_eq_of_le hπ1 with hπlt | hπeq
      · right
        rw [ProbabilityTheory.binomial_real_zero]
        exact pow_pos (sub_pos.mpr hπlt) d
      · left
        by_contra hge; push Not at hge
        have hp0_eq : p0 = 1 := le_antisymm (by linarith) hge
        have hp1_eq : p1 = 0 := by linarith
        rw [hp0_eq, hπeq, hp1_eq] at hthr
        simp only [mul_zero, sub_zero, one_pow, mul_one] at hthr
        linarith [succ_pow_pred_lt_pow hd]
    refine drawProb_kappa2_eq_zero_of_deriv_le_one (ProbabilityTheory.binomial d π)
      hpm1 hp0 hp1 hsum hp0_or fun x hx ↦ ?_
    rcases hp0.eq_or_lt with rfl | hp0_pos
    · have hconst : hKappa2 (ProbabilityTheory.binomial d π) 0 p1 = fun _ ↦ 1 - p1 := by
        ext t; simp [hKappa2_apply, gKappa2_apply]
      rw [hconst, deriv_const]; norm_num
    · have hq_pos : 0 < 1 - (π : ℝ) * p1 := by
        by_contra hle
        have hq0 : 1 - (π : ℝ) * p1 = 0 := le_antisymm (not_lt.mp hle) hq_nonneg
        have hprod : (π : ℝ) * p1 = 1 := by linarith
        have hp1_le : p1 ≤ 1 := by linarith
        have hp1_eq : p1 = 1 := by nlinarith
        linarith
      have hx_der := hasDerivAt_pgf_binomial d π x
      have hgx_der := hasDerivAt_pgf_binomial d π
        (gKappa2 (ProbabilityTheory.binomial d π) p0 p1 x)
      have hh_der := hasDerivAt_hKappa2_of_hasDerivAt_pgf
        (ProbabilityTheory.binomial d π) p0 p1 x _ _ hx_der hgx_der
      rw [hh_der.deriv]
      let s := 1 - (π : ℝ) + (π : ℝ) * x
      have hs_nonneg : 0 ≤ s := by dsimp [s]; nlinarith [hx.1]
      have hg_arg : 1 - (π : ℝ) + (π : ℝ) * gKappa2 (ProbabilityTheory.binomial d π) p0 p1 x =
          (1 - (π : ℝ) * p1) - ((π : ℝ) * p0) * s ^ d := by
        rw [gKappa2_apply, TauCeti.Probability.pgf_binomial]; dsimp [s]; ring
      have hg_nonneg : 0 ≤ (1 - (π : ℝ) * p1) - ((π : ℝ) * p0) * s ^ d := by
        rw [← hg_arg]
        have hm := (gKappa2_mapsTo (ProbabilityTheory.binomial d π) hpm1 hp0 hp1 hsum
          ⟨hx.1.le, hx.2.le⟩).1
        nlinarith
      have hbound := power_deriv_bound hd (mul_pos hπ hp0_pos) hq_pos hs_nonneg hg_nonneg
        (by linarith)
      refine le_trans (le_of_eq ?_) hbound
      rw [hg_arg]
      calc p0 ^ 2 * ((π : ℝ) * (d : ℝ) *
              ((1 - (π : ℝ) * p1) - ((π : ℝ) * p0) * s ^ d) ^ (d - 1)) *
              ((π : ℝ) * (d : ℝ) * s ^ (d - 1))
          = ((π : ℝ) * p0) ^ 2 * (d : ℝ) ^ 2 *
              (((1 - (π : ℝ) * p1) - ((π : ℝ) * p0) * s ^ d) ^ (d - 1) * s ^ (d - 1)) := by ring
        _ = ((π : ℝ) * p0) ^ 2 * (d : ℝ) ^ 2 *
              (((1 - (π : ℝ) * p1) - ((π : ℝ) * p0) * s ^ d) * s) ^ (d - 1) := by
            rw [← mul_pow _ s (d - 1)]

/-- **`Theorem~\ref{thm:kappa=2}` part (2)** (`Poisson(\lambda)`): for $\lambda > 0$,
$d_{1,1} = 0$ if and only if $(1 - p_{-1} - p_1)\lambda e^{-\lambda p_1} \le e$. -/
theorem thm_kappa2_poisson {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    drawProb (ProbabilityTheory.poissonMeasure lam) pm1 p0 p1 2 1 1 = 0 ↔
      (1 - pm1 - p1) * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1)) ≤ Real.exp 1 := by
  have hp0_eq : 1 - pm1 - p1 = p0 := by linarith
  rw [hp0_eq]
  have hlamR : (0 : ℝ) < lam := hlam
  constructor
  · intro hd0
    by_contra hfail; push Not at hfail
    have hp0_pos : 0 < p0 := by
      by_contra hle
      have : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
      subst this; simp only [zero_mul] at hfail
      linarith [Real.exp_pos (1 : ℝ)]
    let x₀ : ℝ := 1 - (Real.log ((lam : ℝ) * p0)) / (lam : ℝ)
    have hlam_p0_gt1 : 1 < (lam : ℝ) * p0 := by
      have hexp_le : Real.exp (-((lam : ℝ) * p1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      have h1 : p0 * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1)) ≤ (lam : ℝ) * p0 := by
        calc p0 * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1))
            ≤ p0 * (lam : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hp0 hlamR.le)
          _ = (lam : ℝ) * p0 := by ring
      linarith
    have hx₀_lt1 : x₀ < 1 := by
      have hlog : 0 < Real.log ((lam : ℝ) * p0) := Real.log_pos hlam_p0_gt1
      have hdiv : 0 < Real.log ((lam : ℝ) * p0) / (lam : ℝ) := div_pos hlog hlamR
      dsimp [x₀]; linarith
    have hx₀_pos : 0 < x₀ := by
      have hlt_exp : (lam : ℝ) * p0 < Real.exp (lam : ℝ) := by
        have hp0_le : p0 ≤ 1 := by linarith
        have h1 : (lam : ℝ) * p0 ≤ (lam : ℝ) := mul_le_of_le_one_right hlamR.le hp0_le
        have h2 : (lam : ℝ) + 1 ≤ Real.exp (lam : ℝ) := Real.add_one_le_exp (lam : ℝ)
        linarith
      have hlog_lt : Real.log ((lam : ℝ) * p0) < (lam : ℝ) := by
        rw [Real.log_lt_iff_lt_exp (mul_pos hlamR hp0_pos)]
        exact hlt_exp
      have hdiv_lt : Real.log ((lam : ℝ) * p0) / (lam : ℝ) < 1 :=
        (div_lt_one hlamR).mpr hlog_lt
      dsimp [x₀]; linarith
    have hg_x₀ : gKappa2 (ProbabilityTheory.poissonMeasure lam) p0 p1 x₀ =
        1 - p1 - (lam : ℝ)⁻¹ := by
      rw [gKappa2_apply, TauCeti.Probability.pgf_poissonMeasure]
      have harg : (lam : ℝ) * (x₀ - 1) = -Real.log ((lam : ℝ) * p0) := by
        dsimp [x₀]; field_simp; ring
      rw [harg, Real.exp_neg, Real.exp_log (mul_pos hlamR hp0_pos)]
      field_simp
    have hh_x₀ : hKappa2 (ProbabilityTheory.poissonMeasure lam) p0 p1 x₀ ≤ x₀ := by
      rw [hKappa2_apply, hg_x₀, gKappa2_apply, TauCeti.Probability.pgf_poissonMeasure]
      have harg : (lam : ℝ) * (1 - p1 - (lam : ℝ)⁻¹ - 1) = -((lam : ℝ) * p1) - 1 := by
        field_simp; ring
      rw [harg]
      let u : ℝ := (lam : ℝ) * p0 * Real.exp (-((lam : ℝ) * p1) - 1)
      have hu_pos : 0 < u := mul_pos (mul_pos hlamR hp0_pos) (Real.exp_pos _)
      have hlog_u := Real.log_le_sub_one_of_pos hu_pos
      have hlog_eq : Real.log u = Real.log ((lam : ℝ) * p0) - ((lam : ℝ) * p1 + 1) := by
        dsimp [u]
        rw [Real.log_mul (mul_pos hlamR hp0_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hlog_eq] at hlog_u
      have hmul : Real.log ((lam : ℝ) * p0) ≤ (lam : ℝ) * p1 + (lam : ℝ) * p0 *
          Real.exp (-((lam : ℝ) * p1) - 1) := by dsimp [u] at hlog_u; linarith
      have hdiv : Real.log ((lam : ℝ) * p0) / (lam : ℝ) ≤
          p1 + p0 * Real.exp (-((lam : ℝ) * p1) - 1) := by
        rw [div_le_iff₀ hlamR]
        calc Real.log ((lam : ℝ) * p0)
            ≤ (lam : ℝ) * p1 + (lam : ℝ) * p0 * Real.exp (-((lam : ℝ) * p1) - 1) := hmul
          _ = (p1 + p0 * Real.exp (-((lam : ℝ) * p1) - 1)) * (lam : ℝ) := by ring
      dsimp [x₀]; linarith
    have hg_gt : x₀ < gKappa2 (ProbabilityTheory.poissonMeasure lam) p0 p1 x₀ := by
      rw [hg_x₀]
      have hlog_gt : (lam : ℝ) * p1 + 1 < Real.log ((lam : ℝ) * p0) := by
        rw [Real.lt_log_iff_exp_lt (mul_pos hlamR hp0_pos)]
        have hmul_exp := mul_lt_mul_of_pos_right hfail (Real.exp_pos ((lam : ℝ) * p1))
        calc Real.exp ((lam : ℝ) * p1 + 1)
            = Real.exp 1 * Real.exp ((lam : ℝ) * p1) := by rw [Real.exp_add, mul_comm]
          _ < p0 * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1)) * Real.exp ((lam : ℝ) * p1) :=
              hmul_exp
          _ = (lam : ℝ) * p0 * (Real.exp (-((lam : ℝ) * p1)) * Real.exp ((lam : ℝ) * p1)) := by
              ring
          _ = (lam : ℝ) * p0 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hdiv_gt : p1 + (lam : ℝ)⁻¹ < Real.log ((lam : ℝ) * p0) / (lam : ℝ) := by
        rw [lt_div_iff₀ hlamR]
        calc (p1 + (lam : ℝ)⁻¹) * (lam : ℝ) = (lam : ℝ) * p1 + 1 := by field_simp
          _ < Real.log ((lam : ℝ) * p0) := hlog_gt
      dsimp [x₀]; linarith
    exact False.elim (drawProb_kappa2_ne_zero_of_point (ProbabilityTheory.poissonMeasure lam)
      hpm1 hp0 hp1 hsum ⟨hx₀_pos.le, hx₀_lt1.le⟩ hh_x₀ hg_gt hd0)
  · intro hthr
    have hp0_or : p0 < 1 ∨ 0 < (ProbabilityTheory.poissonMeasure lam).real {0} := by
      right
      rw [TauCeti.Probability.poissonMeasure_real_singleton_zero]
      exact Real.exp_pos _
    refine drawProb_kappa2_eq_zero_of_deriv_le_one (ProbabilityTheory.poissonMeasure lam)
      hpm1 hp0 hp1 hsum hp0_or fun x _ ↦ ?_
    have hx_der := hasDerivAt_pgf_poisson lam x
    have hgx_der := hasDerivAt_pgf_poisson lam
      (gKappa2 (ProbabilityTheory.poissonMeasure lam) p0 p1 x)
    have hh_der := hasDerivAt_hKappa2_of_hasDerivAt_pgf
      (ProbabilityTheory.poissonMeasure lam) p0 p1 x _ _ hx_der hgx_der
    rw [hh_der.deriv]
    rw [gKappa2_apply, TauCeti.Probability.pgf_poissonMeasure]
    let v : ℝ := (lam : ℝ) * p0 * Real.exp ((lam : ℝ) * (x - 1))
    have hv_exp : v ≤ Real.exp (v - 1) := by simpa [add_comm] using Real.add_one_le_exp (v - 1)
    have hv_bound : v * Real.exp (-v) ≤ Real.exp (-1) := by
      calc v * Real.exp (-v) ≤ Real.exp (v - 1) * Real.exp (-v) :=
            mul_le_mul_of_nonneg_right hv_exp (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have hprod_eq : p0 ^ 2 * ((lam : ℝ) * Real.exp ((lam : ℝ) *
        (1 - p1 - p0 * Real.exp ((lam : ℝ) * (x - 1)) - 1))) *
        ((lam : ℝ) * Real.exp ((lam : ℝ) * (x - 1))) =
        (p0 * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1))) * (v * Real.exp (-v)) := by
      dsimp [v]
      have he : (lam : ℝ) * (1 - p1 - p0 * Real.exp ((lam : ℝ) * (x - 1)) - 1) =
          -((lam : ℝ) * p1) - (lam : ℝ) * p0 * Real.exp ((lam : ℝ) * (x - 1)) := by ring
      rw [he, sub_eq_add_neg, Real.exp_add]
      ring
    rw [hprod_eq]
    calc (p0 * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1))) * (v * Real.exp (-v))
        ≤ (Real.exp 1) * (Real.exp (-1)) :=
          mul_le_mul hthr hv_bound (mul_nonneg (by dsimp [v]; positivity) (Real.exp_pos _).le)
            (Real.exp_pos 1).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- **`Theorem~\ref{thm:kappa=2}` part (4)** (`twoPointOffspringMeasure π d` supported on
$\{0, d\}$): for $d \ge 2$ and $0 < \pi < 1$, $d_{1,1} = 0$ if and only if
$(1 - p_{-1} - p_1)\pi\{\pi(1 - p_1) + p_{-1}(1 - \pi)\}^{d - 1} \le (d + 1)^{d - 1} d^{-d}$. -/
theorem thm_kappa2_zeroD {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {d : ℕ} (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    drawProb (twoPointOffspringMeasure π d) pm1 p0 p1 2 1 1 = 0 ↔
      (1 - pm1 - p1) * π * (π * (1 - p1) + pm1 * (1 - π)) ^ (d - 1) ≤
        ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure π d) :=
    isProbabilityMeasure_twoPointOffspringMeasure hπ0.le hπ1.le d
  have hp0_eq : 1 - pm1 - p1 = p0 := by linarith
  rw [hp0_eq]
  let q : ℝ := π * (1 - p1) + pm1 * (1 - π)
  let α : ℝ := p0 * π
  have hq_eq : 1 - p1 - p0 * (1 - π) = q := by
    have : p0 = 1 - pm1 - p1 := by linarith
    dsimp [q]; rw [this]; ring
  have hq_nonneg : 0 ≤ q := add_nonneg (mul_nonneg hπ0.le (by linarith))
    (mul_nonneg hpm1 (sub_nonneg.mpr hπ1.le))
  have hq_le1 : q ≤ 1 := by rw [← hq_eq]; nlinarith [sub_nonneg.mpr hπ1.le]
  have hg_formula : ∀ x : ℝ,
      gKappa2 (twoPointOffspringMeasure π d) p0 p1 x = q - α * x ^ d := fun x ↦ by
    rw [gKappa2_apply, pgf_twoPointOffspringMeasure hπ0.le hπ1.le]
    dsimp [α]; rw [← hq_eq]; ring
  constructor
  · intro hd0
    by_contra hfail; push Not at hfail
    have hq_pos : 0 < q := by
      refine lt_of_le_of_ne hq_nonneg fun heq ↦ ?_
      have h0 : p0 * π * q ^ (d - 1) = 0 := by
        rw [← heq, zero_pow (by omega : d - 1 ≠ 0)]; ring
      have hrhs : (0 : ℝ) < ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by positivity
      linarith
    have hp0_pos : 0 < p0 := by
      by_contra hle
      have : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
      subst this; simp only [zero_mul] at hfail
      have hrhs : (0 : ℝ) < ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d := by positivity
      linarith
    have hα_pos : 0 < α := mul_pos hp0_pos hπ0
    obtain ⟨h1, h2⟩ := power_point_ineq hd hα_pos hq_pos (show _ < α * q ^ (d - 1) by
      dsimp [α, q]; linarith)
    let x₀ : ℝ := (q / (((d : ℝ) + 1) * α)) ^ ((d : ℝ)⁻¹)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (by positivity) _
    have hx₀_pow : x₀ ^ d = q / (((d : ℝ) + 1) * α) := by
      have hd_pos : (0 : ℝ) < d := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd_pos.ne',
        Real.rpow_one]
    have hx₀_lt1 : x₀ < 1 := by
      have hlt : (d : ℝ) * q / ((d : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      exact h2.trans hlt
    have hg_x₀ : gKappa2 (twoPointOffspringMeasure π d) p0 p1 x₀ =
        (d : ℝ) * q / ((d : ℝ) + 1) := by
      rw [hg_formula, hx₀_pow]
      have hαne : α ≠ 0 := hα_pos.ne'
      have hd1ne : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hh_x₀ : hKappa2 (twoPointOffspringMeasure π d) p0 p1 x₀ ≤ x₀ := by
      rw [hKappa2_apply, hg_formula, hg_x₀]
      exact h1
    have hg_gt : x₀ < gKappa2 (twoPointOffspringMeasure π d) p0 p1 x₀ := by
      rw [hg_x₀]; exact h2
    exact False.elim (drawProb_kappa2_ne_zero_of_point (twoPointOffspringMeasure π d)
      hpm1 hp0 hp1 hsum ⟨hx₀_pos.le, hx₀_lt1.le⟩ hh_x₀ hg_gt hd0)
  · intro hthr
    have hp0_or : p0 < 1 ∨ 0 < (twoPointOffspringMeasure π d).real {0} := by
      right
      rw [twoPointOffspringMeasure_real_zero hπ1.le (by omega : 0 < d)]
      exact sub_pos.mpr hπ1
    refine drawProb_kappa2_eq_zero_of_deriv_le_one (twoPointOffspringMeasure π d)
      hpm1 hp0 hp1 hsum hp0_or fun x hx ↦ ?_
    rcases hp0.eq_or_lt with rfl | hp0_pos
    · have hconst : hKappa2 (twoPointOffspringMeasure π d) 0 p1 = fun _ ↦ 1 - p1 := by
        ext t; simp [hKappa2_apply, gKappa2_apply]
      rw [hconst, deriv_const]; norm_num
    · have hq_pos : 0 < q := by
        have h1mp1 : 0 < 1 - p1 := by linarith
        exact add_pos_of_pos_of_nonneg (mul_pos hπ0 h1mp1)
          (mul_nonneg hpm1 (sub_nonneg.mpr hπ1.le))
      have hx_der := hasDerivAt_pgf_twoPointOffspringMeasure hπ0.le hπ1.le d x
      have hgx_der := hasDerivAt_pgf_twoPointOffspringMeasure hπ0.le hπ1.le d
        (gKappa2 (twoPointOffspringMeasure π d) p0 p1 x)
      have hh_der := hasDerivAt_hKappa2_of_hasDerivAt_pgf
        (twoPointOffspringMeasure π d) p0 p1 x _ _ hx_der hgx_der
      rw [hh_der.deriv, hg_formula]
      have hg_nonneg : 0 ≤ q - α * x ^ d := by
        rw [← hg_formula]
        exact (gKappa2_mapsTo (twoPointOffspringMeasure π d)
          hpm1 hp0 hp1 hsum ⟨hx.1.le, hx.2.le⟩).1
      have hbound := power_deriv_bound hd (mul_pos hp0_pos hπ0) hq_pos hx.1.le hg_nonneg
        (by dsimp [q]; linarith)
      refine le_trans (le_of_eq ?_) hbound
      calc p0 ^ 2 * (π * (d : ℝ) * (q - α * x ^ d) ^ (d - 1)) * (π * (d : ℝ) * x ^ (d - 1))
          = (p0 * π) ^ 2 * (d : ℝ) ^ 2 * ((q - α * x ^ d) ^ (d - 1) * x ^ (d - 1)) := by ring
        _ = (p0 * π) ^ 2 * (d : ℝ) ^ 2 * ((q - α * x ^ d) * x) ^ (d - 1) := by
            rw [← mul_pow _ x (d - 1)]

/-- **`Theorem~\ref{thm:kappa=2}`** of `arXiv:2406.00831v1`: combined characterization of
$d_{1,1} = 0$ at $\kappa = 2$ for Binomial, Poisson, Negative Binomial, and two-point $\{0, d\}$
offspring distributions. -/
theorem thm_kappa2 {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1) :
    (∀ {d : ℕ}, 2 ≤ d → ∀ {π : unitInterval}, 0 < (π : ℝ) →
      (drawProb (ProbabilityTheory.binomial d π) pm1 p0 p1 2 1 1 = 0 ↔
        (1 - pm1 - p1) * (π : ℝ) * (1 - (π : ℝ) * p1) ^ (d - 1) ≤
          ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d)) ∧
    (∀ {lam : ℝ≥0}, 0 < lam →
      (drawProb (ProbabilityTheory.poissonMeasure lam) pm1 p0 p1 2 1 1 = 0 ↔
        (1 - pm1 - p1) * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1)) ≤ Real.exp 1)) ∧
    (∀ {r : ℕ}, 1 ≤ r → ∀ {π : ℝ}, 0 < π → π ≤ 1 →
      (drawProb (TauCeti.Probability.negativeBinomialMeasure r π) pm1 p0 p1 2 1 1 = 0 ↔
        ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - pm1 - p1) * π ^ r ≤
          (p1 + π - p1 * π) ^ (r + 1) * (r : ℝ) ^ r)) ∧
    (∀ {d : ℕ}, 2 ≤ d → ∀ {π : ℝ}, 0 < π → π < 1 →
      (drawProb (twoPointOffspringMeasure π d) pm1 p0 p1 2 1 1 = 0 ↔
        (1 - pm1 - p1) * π * (π * (1 - p1) + pm1 * (1 - π)) ^ (d - 1) ≤
          ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d)) :=
  ⟨fun {_} hd {_} hπ ↦ thm_kappa2_binomial hpm1 hp0 hp1 hsum hd hπ,
   fun {_} hlam ↦ thm_kappa2_poisson hpm1 hp0 hp1 hsum hlam,
   fun {_} hr {_} hπ0 hπ1 ↦ thm_kappa2_negBinomial hpm1 hp0 hp1 hsum hr hπ0 hπ1,
   fun {_} hd {_} hπ0 hπ1 ↦ thm_kappa2_zeroD hpm1 hp0 hp1 hsum hd hπ0 hπ1⟩

end TheoremKappa2

end Papers.arxiv_2406_00831
