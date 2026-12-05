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

public import Papers.arxiv_2406_00831.KappaTwoBase
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Negative Binomial Phase Transition for $\kappa = 2$ (`Theorem~\ref{thm:kappa=2}` part 3)

This module proves part `(3)` of `Theorem~\ref{thm:kappa=2}` of `arXiv:2406.00831v1`: exact
necessary and sufficient condition for $d_{1,1} = 0$ at $\kappa = 2$ when the offspring
distribution $\chi$ is $\mathrm{NegativeBinomial}(r, \pi)$.

## Main declarations

- `Papers.arxiv_2406_00831.thm_kappa2_negBinomial`
- `Papers.arxiv_2406_00831.rem_kappa2_geometric_drawProb_zero`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:kappa=2}` part 3) and §6.6.3 (including the
  remark on $r = 1$, $\mathrm{Geometric}(\pi)$).

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Negative binomial PGF derivative and `Theorem~\ref{thm:kappa=2}` part (3) -/

section NegativeBinomialKappa2

private lemma hasDerivAt_pgf_negBinomial {r : ℕ} (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r π))
      ((r : ℝ) * π ^ r * (1 - π) / (1 - (1 - π) * t) ^ (r + 1)) t := by
  let U : Set ℝ := {s : ℝ | |(1 - π) * s| < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
  have ht_U : t ∈ U := by
    change |(1 - π) * t| < 1
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hπ1) ht0)]
    calc (1 - π) * t ≤ (1 - π) * 1 := mul_le_mul_of_nonneg_left ht1 (sub_nonneg.mpr hπ1)
      _ < 1 := by linarith
  have hev : (fun s ↦ (π / (1 - (1 - π) * s)) ^ r)
      =ᶠ[𝓝 t] TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r π) := by
    filter_upwards [hU_open.mem_nhds ht_U] with s hs
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [TauCeti.Probability.pgf_negativeBinomialMeasure hr_pos hπ0 hπ1 hs,
      Real.rpow_eq_pow, Real.rpow_natCast]
  have hden_pos : 0 < 1 - (1 - π) * t := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) ht_U)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - (1 - π) * s) (-(1 - π)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + -(1 - π) * s) (-(1 - π)) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-(1 - π))).const_add 1
    have hfun : (fun s : ℝ ↦ 1 - (1 - π) * s) = fun s : ℝ ↦ 1 + -(1 - π) * s :=
      funext fun s ↦ by ring
    rwa [hfun]
  have hfrac : HasDerivAt (fun s : ℝ ↦ π / (1 - (1 - π) * s))
      (π * (1 - π) / (1 - (1 - π) * t) ^ 2) t := by
    refine ((hasDerivAt_const t π).div hden hden_pos.ne').congr_deriv ?_
    ring
  have hpow := ((hasDerivAt_pow r _).comp t hfrac).congr_of_eventuallyEq hev.symm
  refine hpow.congr_deriv ?_
  have hr1 : r = (r - 1) + 1 := by omega
  have hd_ne : 1 - (1 - π) * t ≠ 0 := hden_pos.ne'
  calc (r : ℝ) * (π / (1 - (1 - π) * t)) ^ (r - 1) * (π * (1 - π) / (1 - (1 - π) * t) ^ 2)
      = (r : ℝ) * (π ^ (r - 1) * π) * (1 - π) /
          ((1 - (1 - π) * t) ^ (r - 1) * (1 - (1 - π) * t) * (1 - (1 - π) * t)) := by
          rw [div_pow]; field_simp
    _ = (r : ℝ) * π ^ r * (1 - π) / (1 - (1 - π) * t) ^ (r + 1) := by
          rw [← pow_succ π (r - 1), ← hr1, ← pow_succ (1 - (1 - π) * t) (r - 1), ← hr1,
            ← pow_succ (1 - (1 - π) * t) r]

/-- **`Theorem~\ref{thm:kappa=2}` part (3)** (`NegativeBinomial(r, \pi)`): for $r \ge 1$ and
$0 < \pi \le 1$, $d_{1,1} = 0$ if and only if
$(r - 1)^{r + 1}(1 - \pi)(1 - p_{-1} - p_1)\pi^r \le (p_1 + \pi - p_1 \pi)^{r + 1} r^r$. -/
theorem thm_kappa2_negBinomial {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {r : ℕ} (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1) :
    drawProb (TauCeti.Probability.negativeBinomialMeasure r π) pm1 p0 p1 2 1 1 = 0 ↔
      ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - pm1 - p1) * π ^ r ≤
        (p1 + π - p1 * π) ^ (r + 1) * (r : ℝ) ^ r := by
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast (Nat.zero_le r)
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r π) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hrR hπ0 hπ1
  have hp0_eq : 1 - pm1 - p1 = p0 := by linarith
  rw [hp0_eq]
  let D : ℝ := p1 + π - p1 * π
  have hD_pos : 0 < D := by
    have : D = π + p1 * (1 - π) := by dsimp [D]; ring
    nlinarith [mul_nonneg hp1 (sub_nonneg.mpr hπ1)]
  constructor
  · intro hd0
    by_contra hfail; push Not at hfail
    have hr2 : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1
      simp only [Nat.cast_one, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, zero_mul, pow_one, mul_one] at hfail
      have hD2 : D ^ 2 = (p1 + π - p1 * π) ^ (1 + 1) := rfl
      linarith [sq_pos_of_pos hD_pos, hD2]
    have hp0_pos : 0 < p0 := by
      by_contra hle
      have : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
      subst this; simp only [mul_zero, zero_mul] at hfail
      have hrhs : (0 : ℝ) < D ^ (r + 1) * (r : ℝ) ^ r := by positivity
      dsimp [D] at hrhs; linarith
    have hπlt1 : π < 1 := by
      by_contra hge
      have hπeq : π = 1 := le_antisymm hπ1 (not_lt.mp hge)
      subst hπeq; simp only [sub_self, mul_zero, zero_mul] at hfail
      have hrhs : (0 : ℝ) < (p1 + 1 - p1 * 1) ^ (r + 1) * (r : ℝ) ^ r := by
        rw [show p1 + 1 - p1 * 1 = 1 by ring]; positivity
      linarith
    have h1mπ : 0 < 1 - π := sub_pos.mpr hπlt1
    have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      linarith
    let s₀ : ℝ := (((r : ℝ) - 1) * (1 - π) * p0 * π ^ r / D) ^ ((r : ℝ)⁻¹)
    let x₀ : ℝ := (1 - s₀) / (1 - π)
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
    have hs₀_pow : s₀ ^ r = ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r / D := by
      have hr_pos : (0 : ℝ) < r := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr_pos.ne',
        Real.rpow_one]
    have hx₀_lt1 : x₀ < 1 := by
      have hπ_lt_s₀ : π < s₀ := by
        refine lt_of_pow_lt_pow_left₀ r hs₀_pos.le ?_
        rw [hs₀_pow, lt_div_iff₀ hD_pos]
        have hstep : D ^ (r + 1) * (r : ℝ) ^ r <
            ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r := by
          dsimp [D]; exact hfail
        have hratio1 : 1 < (r : ℝ) / ((r : ℝ) - 1) := by
          rw [one_lt_div hrm1_pos]; linarith
        have hratio2 : 1 ≤ D / π := by
          rw [one_le_div hπ0]; dsimp [D]; nlinarith [mul_nonneg hp1 h1mπ.le]
        have hpow_gt : 1 < ((r : ℝ) * D / (((r : ℝ) - 1) * π)) ^ r := by
          have : 1 < (r : ℝ) * D / (((r : ℝ) - 1) * π) := by
            rw [(div_mul_div_comm (r : ℝ) ((r : ℝ) - 1) D π).symm]
            exact one_lt_mul_of_lt_of_le hratio1 hratio2
          exact one_lt_pow₀ this (by omega)
        have hmul := mul_lt_mul_of_pos_right hstep
          (show 0 < (((r : ℝ) - 1) ^ r)⁻¹ by positivity)
        calc π ^ r * D
            < π ^ r * D * ((r : ℝ) * D / (((r : ℝ) - 1) * π)) ^ r :=
              lt_mul_of_one_lt_right (mul_pos (pow_pos hπ0 r) hD_pos) hpow_gt
          _ = D ^ (r + 1) * (r : ℝ) ^ r * (((r : ℝ) - 1) ^ r)⁻¹ := by
              rw [div_pow, mul_pow, mul_pow, pow_succ D r]
              have hπne : π ≠ 0 := hπ0.ne'
              have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
              field_simp
          _ < ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r * (((r : ℝ) - 1) ^ r)⁻¹ := hmul
          _ = ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r := by
              rw [pow_succ ((r : ℝ) - 1) r]
              have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
              field_simp
      dsimp [x₀]; rw [div_lt_one h1mπ]; linarith
    have hx₀_pos : 0 < x₀ := by
      have hs₀_lt1 : s₀ < 1 := by
        refine lt_of_pow_lt_pow_left₀ r zero_le_one ?_
        rw [one_pow, hs₀_pow, div_lt_one hD_pos]
        have hbin : (r : ℝ) * π ^ (r - 1) * (1 - π) < 1 := by
          have hsum1 : (π + (1 - π)) ^ r = 1 := by simp
          rw [add_pow] at hsum1
          have hsum_ge :
              ∑ k ∈ ({r - 1, r} : Finset ℕ), π ^ k * (1 - π) ^ (r - k) * (r.choose k : ℝ) ≤
                1 := by
            conv_rhs => rw [← hsum1]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k _ _ ↦ ?_)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
            · positivity
          have hne : r - 1 ≠ r := by omega
          rw [Finset.sum_pair hne] at hsum_ge
          have hcr : r.choose (r - 1) = r := by
            rw [Nat.choose_symm_of_eq_add (by omega : r = (r - 1) + 1), Nat.choose_one_right]
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
            show r - (r - 1) = 1 by omega, pow_one, hcr] at hsum_ge
          have hπr : 0 < π ^ r := pow_pos hπ0 r
          linarith
        have hlt1 : ((r : ℝ) - 1) * π ^ (r - 1) * (1 - π) < 1 := by
          have : 0 ≤ π ^ (r - 1) * (1 - π) := mul_nonneg (pow_nonneg hπ0.le _) h1mπ.le
          nlinarith
        have hp0_le : p0 ≤ 1 - p1 := by linarith
        have h1mp1_pos : 0 < 1 - p1 := by linarith
        have hD_ge : π * (1 - p1) ≤ D := by dsimp [D]; nlinarith
        have hπ_r : π ^ r = π ^ (r - 1) * π := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1, pow_succ]
        calc ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r
            ≤ (((r : ℝ) - 1) * π ^ (r - 1) * (1 - π)) * (π * (1 - p1)) := by
              rw [show ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r =
                  (((r : ℝ) - 1) * π ^ (r - 1) * (1 - π)) * (π * p0) by rw [hπ_r]; ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp0_le hπ0.le)
                (by positivity)
          _ < 1 * (π * (1 - p1)) := mul_lt_mul_of_pos_right hlt1 (mul_pos hπ0 h1mp1_pos)
          _ ≤ D := by linarith
      dsimp [x₀]; exact div_pos (sub_pos.mpr hs₀_lt1) h1mπ
    have hx₀_mem : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_lt1.le⟩
    have hsx₀ : 1 - (1 - π) * x₀ = s₀ := by dsimp [x₀]; field_simp; ring
    have hpgf_x₀ :
        TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r π) x₀ =
          π ^ r / s₀ ^ r := by
      have hdom : |(1 - π) * x₀| < 1 := by
        rw [abs_of_nonneg (mul_nonneg h1mπ.le hx₀_pos.le)]
        nlinarith
      rw [TauCeti.Probability.pgf_negativeBinomialMeasure (by exact_mod_cast hr) hπ0 hπ1 hdom,
        Real.rpow_eq_pow, Real.rpow_natCast, hsx₀, div_pow]
    have hg_s : 1 - (1 - π) *
        gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀ =
        (r : ℝ) * D / ((r : ℝ) - 1) := by
      rw [gKappa2_apply, hpgf_x₀, hs₀_pow]
      have h1 : 1 - (1 - π) *
          (1 - p1 - p0 * (π ^ r / (((r : ℝ) - 1) * (1 - π) * p0 * π ^ r / D))) =
          D + D / ((r : ℝ) - 1) := by
        have hπne : π ≠ 0 := hπ0.ne'
        have hp0ne : p0 ≠ 0 := hp0_pos.ne'
        have h1mπne : 1 - π ≠ 0 := h1mπ.ne'
        have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
        have hDne : D ≠ 0 := hD_pos.ne'
        dsimp [D]; field_simp; ring
      rw [h1]
      have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
      field_simp; ring
    have hm_r : r = (r - 1) + 1 := by omega
    have hpow_rm1 : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) ^ (r - 1) * ((r : ℝ) - 1) := by
      conv_lhs => arg 2; rw [hm_r]
      exact pow_succ ((r : ℝ) - 1) (r - 1)
    have hpow_D : D ^ r = D ^ (r - 1) * D := by
      conv_lhs => arg 2; rw [hm_r]
      exact pow_succ D (r - 1)
    have hh_x₀ : hKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀ ≤ x₀ := by
      have hg_mem := gKappa2_mapsTo (TauCeti.Probability.negativeBinomialMeasure r π)
        hpm1 hp0 hp1 hsum hx₀_mem
      have hdom_g :
          |(1 - π) * gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀| < 1 := by
        rw [abs_of_nonneg (mul_nonneg h1mπ.le hg_mem.1)]
        nlinarith [hg_mem.2]
      have hpgf_g :
          TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r π)
            (gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀) =
            π ^ r / ((r : ℝ) * D / ((r : ℝ) - 1)) ^ r := by
        rw [TauCeti.Probability.pgf_negativeBinomialMeasure (by exact_mod_cast hr) hπ0 hπ1 hdom_g,
          Real.rpow_eq_pow, Real.rpow_natCast, hg_s, div_pow]
      have hs_le : s₀ ≤ 1 - (1 - π) *
          hKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀ := by
        rw [hKappa2_apply, gKappa2_apply, hpgf_g]
        have hs_rhs : 1 - (1 - π) *
            (1 - p1 - p0 * (π ^ r / ((r : ℝ) * D / ((r : ℝ) - 1)) ^ r)) =
            D + ((r : ℝ) - 1) ^ (r - 1) * s₀ ^ r / ((r : ℝ) ^ r * D ^ (r - 1)) := by
          rw [hs₀_pow, div_pow, mul_pow, hpow_rm1, hpow_D]
          have h1D : ∀ x : ℝ, 1 - (1 - π) * (1 - p1 - x) = D + (1 - π) * x := fun x ↦ by
            dsimp [D]; ring
          rw [h1D]
          have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
          have hDne : D ≠ 0 := hD_pos.ne'
          have hrne : (r : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hs_rhs]
        let a : ℝ := ((r : ℝ) - 1) * s₀ / ((r : ℝ) * D)
        have hineq := pow_succ_sub_mul_add_nonneg (show 0 ≤ a by positivity) (r - 1)
        have hm : (r - 1) + 1 = r := by omega
        rw [hm] at hineq
        have hmul := mul_le_mul_of_nonneg_left
          (show (((r - 1 : ℕ) : ℝ) + 1) * a - a ^ r ≤ (r - 1 : ℕ) from by linarith)
          (show 0 ≤ D / ((r : ℝ) - 1) by positivity)
        have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr]
        rw [hcast1] at hmul
        have hL : D / ((r : ℝ) - 1) * (((r : ℝ) - 1 + 1) * a - a ^ r) =
            s₀ - ((r : ℝ) - 1) ^ (r - 1) * s₀ ^ r / ((r : ℝ) ^ r * D ^ (r - 1)) := by
          dsimp [a]
          rw [mul_sub, div_pow, mul_pow, mul_pow, hpow_rm1, hpow_D]
          have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
          have hDne : D ≠ 0 := hD_pos.ne'
          have hrne : (r : ℝ) ≠ 0 := by positivity
          field_simp; ring
        have hR : D / ((r : ℝ) - 1) * ((r : ℝ) - 1) = D := by
          have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
          field_simp
        linarith
      rw [← hsx₀] at hs_le
      nlinarith
    have hg_gt : x₀ < gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x₀ := by
      have hs_lt : (r : ℝ) * D / ((r : ℝ) - 1) < s₀ := by
        refine lt_of_pow_lt_pow_left₀ r hs₀_pos.le ?_
        rw [hs₀_pow, div_pow, mul_pow, div_lt_div_iff₀ (by positivity) hD_pos]
        have hfail' : (r : ℝ) ^ r * D ^ (r + 1) <
            ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r := by
          rw [mul_comm ((r : ℝ) ^ r)]; dsimp [D]; exact hfail
        calc (r : ℝ) ^ r * D ^ r * D
            = (r : ℝ) ^ r * D ^ (r + 1) := by rw [pow_succ]; ring
          _ < ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r := hfail'
          _ = ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r * ((r : ℝ) - 1) ^ r := by
              rw [pow_succ ((r : ℝ) - 1) r]; ring
      rw [← hg_s, ← hsx₀] at hs_lt
      nlinarith
    exact False.elim (drawProb_kappa2_ne_zero_of_point
      (TauCeti.Probability.negativeBinomialMeasure r π)
      hpm1 hp0 hp1 hsum hx₀_mem hh_x₀ hg_gt hd0)
  · intro hthr
    have hp0_or : p0 < 1 ∨
        0 < (TauCeti.Probability.negativeBinomialMeasure r π).real {0} := by
      right
      rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hrR hπ0 hπ1,
        Real.rpow_natCast]
      exact pow_pos hπ0 r
    refine drawProb_kappa2_eq_zero_of_deriv_le_one
      (TauCeti.Probability.negativeBinomialMeasure r π)
      hpm1 hp0 hp1 hsum hp0_or fun x hx ↦ ?_
    have hg_mem := gKappa2_mapsTo (TauCeti.Probability.negativeBinomialMeasure r π)
      hpm1 hp0 hp1 hsum ⟨hx.1.le, hx.2.le⟩
    have hx_der := hasDerivAt_pgf_negBinomial hr hπ0 hπ1 hx.1.le hx.2.le
    have hgx_der := hasDerivAt_pgf_negBinomial hr hπ0 hπ1 hg_mem.1 hg_mem.2
    have hh_der := hasDerivAt_hKappa2_of_hasDerivAt_pgf
      (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x _ _ hx_der hgx_der
    rw [hh_der.deriv]
    rcases hp0.eq_or_lt with rfl | hp0_pos
    · simp
    rcases eq_or_lt_of_le hπ1 with rfl | hπlt1
    · simp
    have h1mπ : 0 < 1 - π := sub_pos.mpr hπlt1
    let s : ℝ := 1 - (1 - π) * x
    have hs_pos : 0 < s := by dsimp [s]; nlinarith [hx.2]
    have hdom_x : |(1 - π) * x| < 1 := by
      rw [abs_of_nonneg (mul_nonneg h1mπ.le hx.1.le)]; nlinarith [hx.2]
    have hs_gx : 1 - (1 - π) *
        gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x =
        D + (1 - π) * p0 * π ^ r / s ^ r := by
      rw [gKappa2_apply, TauCeti.Probability.pgf_negativeBinomialMeasure
        (by exact_mod_cast hr) hπ0 hπ1 hdom_x, Real.rpow_eq_pow, Real.rpow_natCast, div_pow]
      change 1 - (1 - π) * (1 - p1 - p0 * (π ^ r / s ^ r)) = _
      dsimp [D]; ring
    let f1 : ℝ := D * s + (1 - π) * p0 * π ^ r / s ^ (r - 1)
    have hf1_pos : 0 < f1 := by dsimp [f1]; positivity
    have hderiv_eq : p0 ^ 2 * ((r : ℝ) * π ^ r * (1 - π) /
          (1 - (1 - π) * gKappa2 (TauCeti.Probability.negativeBinomialMeasure r π) p0 p1 x) ^
            (r + 1)) *
        ((r : ℝ) * π ^ r * (1 - π) / s ^ (r + 1)) =
        (r : ℝ) ^ 2 * p0 ^ 2 * (1 - π) ^ 2 * π ^ (2 * r) / f1 ^ (r + 1) := by
      rw [hs_gx]
      have hpow_s : s ^ r = s ^ (r - 1) * s := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => arg 2; rw [hr1]
        exact pow_succ s (r - 1)
      have hf1_eq : (D + (1 - π) * p0 * π ^ r / s ^ r) * s = f1 := by
        dsimp [f1]; rw [hpow_s]
        have hsne : s ≠ 0 := hs_pos.ne'
        field_simp
      rw [← hf1_eq, mul_pow]
      have hsne : s ≠ 0 := hs_pos.ne'
      have hden1 : (D + (1 - π) * p0 * π ^ r / s ^ r) ^ (r + 1) ≠ 0 := by positivity
      field_simp
      rw [← pow_mul, mul_comm r 2]
    rw [hderiv_eq]
    rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
    · have hf1_ge : p0 * (1 - π) * π ≤ f1 := by
        have h1 : 0 ≤ D * s := mul_nonneg hD_pos.le hs_pos.le
        dsimp [f1]; simp only [pow_zero, div_one, pow_one]; linarith
      rw [div_le_one (by positivity)]
      have hsq : ((1 : ℕ) : ℝ) ^ 2 * p0 ^ 2 * (1 - π) ^ 2 * π ^ (2 * 1) =
          (p0 * (1 - π) * π) ^ 2 := by norm_num; ring
      rw [hsq]
      exact pow_le_pow_left₀ (by positivity) hf1_ge 2
    · have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      let s₀ : ℝ := (((r : ℝ) - 1) * (1 - π) * p0 * π ^ r / D) ^ ((r : ℝ)⁻¹)
      have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
      have hs₀_pow : s₀ ^ r = ((r : ℝ) - 1) * (1 - π) * p0 * π ^ r / D := by
        have hr_pos : (0 : ℝ) < r := by positivity
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr_pos.ne',
          Real.rpow_one]
      have hineq := pow_succ_sub_mul_add_nonneg (show 0 ≤ s₀ / s by positivity) (r - 1)
      have hm1 : (r - 1) + 1 = r := by omega
      rw [hm1] at hineq
      have hcast1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simp [Nat.cast_sub hr]
      rw [hcast1] at hineq
      have hpow_s : s ^ r = s ^ (r - 1) * s := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => arg 2; rw [hr1]
        exact pow_succ s (r - 1)
      have hf1_ge : (r : ℝ) * D * s₀ / ((r : ℝ) - 1) ≤ f1 := by
        have hmul := mul_le_mul_of_nonneg_left hineq
          (show 0 ≤ D * s / ((r : ℝ) - 1) by positivity)
        have hL : D * s / ((r : ℝ) - 1) *
            ((s₀ / s) ^ r - ((r : ℝ) - 1 + 1) * (s₀ / s) + ((r : ℝ) - 1)) =
            f1 - (r : ℝ) * D * s₀ / ((r : ℝ) - 1) := by
          rw [div_pow, hpow_s]
          have hsne : s ≠ 0 := hs_pos.ne'
          have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
          have hDne : D ≠ 0 := hD_pos.ne'
          dsimp [f1]
          rw [mul_add, mul_sub]
          have hterm1 : D * s / ((r : ℝ) - 1) * (s₀ ^ r / (s ^ (r - 1) * s)) =
              (1 - π) * p0 * π ^ r / s ^ (r - 1) := by
            rw [hs₀_pow]; field_simp
          have hterm2 : D * s / ((r : ℝ) - 1) * (((r : ℝ) - 1 + 1) * (s₀ / s)) =
              (r : ℝ) * D * s₀ / ((r : ℝ) - 1) := by
            field_simp; ring
          have hterm3 : D * s / ((r : ℝ) - 1) * ((r : ℝ) - 1) = D * s := by field_simp
          rw [hterm1, hterm2, hterm3]; ring
        linarith
      refine le_of_pow_le_pow_left₀ (by omega : r ≠ 0) zero_le_one ?_
      have hpow_f1 : ((r : ℝ) * D * s₀ / ((r : ℝ) - 1)) ^ (r * (r + 1)) ≤ f1 ^ (r * (r + 1)) :=
        pow_le_pow_left₀ (by positivity) hf1_ge (r * (r + 1))
      have hden_eq : ((r : ℝ) * D * s₀ / ((r : ℝ) - 1)) ^ (r * (r + 1)) =
          (r : ℝ) ^ (r * (r + 1)) * D ^ ((r - 1) * (r + 1)) * (1 - π) ^ (r + 1) *
            p0 ^ (r + 1) * π ^ (r * (r + 1)) / ((r : ℝ) - 1) ^ ((r - 1) * (r + 1)) := by
        have hstep1 : ((r : ℝ) * D * s₀ / ((r : ℝ) - 1)) ^ r =
            (r : ℝ) ^ r * D ^ (r - 1) * (1 - π) * p0 * π ^ r / ((r : ℝ) - 1) ^ (r - 1) := by
          rw [div_pow, mul_pow, mul_pow, hs₀_pow]
          have hpow_rm1 : ((r : ℝ) - 1) ^ r = ((r : ℝ) - 1) ^ (r - 1) * ((r : ℝ) - 1) := by
            have hr1 : r = (r - 1) + 1 := by omega
            conv_lhs => arg 2; rw [hr1]
            exact pow_succ ((r : ℝ) - 1) (r - 1)
          have hpow_D : D ^ r = D ^ (r - 1) * D := by
            have hr1 : r = (r - 1) + 1 := by omega
            conv_lhs => arg 2; rw [hr1]
            exact pow_succ D (r - 1)
          rw [hpow_rm1, hpow_D]
          have hDne : D ≠ 0 := hD_pos.ne'
          have hrm1ne : (r : ℝ) - 1 ≠ 0 := hrm1_pos.ne'
          field_simp
        rw [pow_mul, hstep1, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [one_pow, div_pow, ← pow_mul, div_le_one (by positivity)]
      have hpow_thr : (((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r) ^ (r - 1) ≤
          (D ^ (r + 1) * (r : ℝ) ^ r) ^ (r - 1) :=
        pow_le_pow_left₀ (by positivity) hthr (r - 1)
      have hmul_thr := mul_le_mul_of_nonneg_left hpow_thr
        (show 0 ≤ (r : ℝ) ^ (2 * r) * p0 ^ (r + 1) * (1 - π) ^ (r + 1) * π ^ (r * (r + 1)) by
          positivity)
      have hL_id : (r : ℝ) ^ (2 * r) * p0 ^ (r + 1) * (1 - π) ^ (r + 1) * π ^ (r * (r + 1)) *
          (((r : ℝ) - 1) ^ (r + 1) * (1 - π) * p0 * π ^ r) ^ (r - 1) =
          ((r : ℝ) ^ 2 * p0 ^ 2 * (1 - π) ^ 2 * π ^ (2 * r)) ^ r *
            ((r : ℝ) - 1) ^ ((r - 1) * (r + 1)) := by
        have ep0 : p0 ^ (r + 1 + (r - 1)) = p0 ^ (2 * r) := by congr 1; omega
        have e1m : (1 - π) ^ (r + 1 + (r - 1)) = (1 - π) ^ (2 * r) := by congr 1; omega
        have eπ : π ^ (r * (r + 1) + r * (r - 1)) = π ^ (2 * r * r) := by
          congr 1
          calc r * (r + 1) + r * (r - 1) = r * (r + 1 + (r - 1)) := by ring
            _ = r * (2 * r) := by rw [show r + 1 + (r - 1) = 2 * r by omega]
            _ = 2 * r * r := by ring
        have erm1 : ((r : ℝ) - 1) ^ ((r + 1) * (r - 1)) =
            ((r : ℝ) - 1) ^ ((r - 1) * (r + 1)) := by rw [mul_comm]
        have hrhs : ((r : ℝ) ^ 2 * p0 ^ 2 * (1 - π) ^ 2 * π ^ (2 * r)) ^ r =
            (r : ℝ) ^ (2 * r) * p0 ^ (2 * r) * (1 - π) ^ (2 * r) * π ^ (2 * r * r) := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul ((r : ℝ) - 1), ← pow_mul π, hrhs]
        calc (r : ℝ) ^ (2 * r) * p0 ^ (r + 1) * (1 - π) ^ (r + 1) * π ^ (r * (r + 1)) *
              (((r : ℝ) - 1) ^ ((r + 1) * (r - 1)) * (1 - π) ^ (r - 1) * p0 ^ (r - 1) *
                π ^ (r * (r - 1)))
            = (r : ℝ) ^ (2 * r) * (p0 ^ (r + 1) * p0 ^ (r - 1)) *
                ((1 - π) ^ (r + 1) * (1 - π) ^ (r - 1)) *
                (π ^ (r * (r + 1)) * π ^ (r * (r - 1))) *
                ((r : ℝ) - 1) ^ ((r + 1) * (r - 1)) := by ring
          _ = (r : ℝ) ^ (2 * r) * p0 ^ (r + 1 + (r - 1)) *
                (1 - π) ^ (r + 1 + (r - 1)) * π ^ (r * (r + 1) + r * (r - 1)) *
                ((r : ℝ) - 1) ^ ((r + 1) * (r - 1)) := by
                rw [← pow_add, ← pow_add, ← pow_add]
          _ = _ := by rw [ep0, e1m, eπ, erm1]
      have hR_id : (r : ℝ) ^ (2 * r) * p0 ^ (r + 1) * (1 - π) ^ (r + 1) * π ^ (r * (r + 1)) *
          (D ^ (r + 1) * (r : ℝ) ^ r) ^ (r - 1) =
          (r : ℝ) ^ (r * (r + 1)) * D ^ ((r - 1) * (r + 1)) * (1 - π) ^ (r + 1) *
            p0 ^ (r + 1) * π ^ (r * (r + 1)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have er : (r : ℝ) ^ (2 * r + r * (r - 1)) = (r : ℝ) ^ (r * (r + 1)) := by
          congr 1
          calc 2 * r + r * (r - 1) = r * (2 + (r - 1)) := by ring
            _ = r * (r + 1) := by rw [show 2 + (r - 1) = r + 1 by omega]
        have eD : D ^ ((r + 1) * (r - 1)) = D ^ ((r - 1) * (r + 1)) := by rw [mul_comm]
        calc (r : ℝ) ^ (2 * r) * p0 ^ (r + 1) * (1 - π) ^ (r + 1) * π ^ (r * (r + 1)) *
              (D ^ ((r + 1) * (r - 1)) * (r : ℝ) ^ (r * (r - 1)))
            = ((r : ℝ) ^ (2 * r) * (r : ℝ) ^ (r * (r - 1))) * D ^ ((r + 1) * (r - 1)) *
                (1 - π) ^ (r + 1) * p0 ^ (r + 1) * π ^ (r * (r + 1)) := by ring
          _ = (r : ℝ) ^ (2 * r + r * (r - 1)) * D ^ ((r + 1) * (r - 1)) *
                (1 - π) ^ (r + 1) * p0 ^ (r + 1) * π ^ (r * (r + 1)) := by
                rw [← pow_add]
          _ = _ := by rw [er, eD]
      have hcomp : ((r : ℝ) ^ 2 * p0 ^ 2 * (1 - π) ^ 2 * π ^ (2 * r)) ^ r ≤
          ((r : ℝ) * D * s₀ / ((r : ℝ) - 1)) ^ (r * (r + 1)) := by
        rw [hden_eq, le_div_iff₀ (by positivity)]
        linarith [hmul_thr, hL_id, hR_id]
      rw [mul_comm (r + 1) r]
      exact hcomp.trans hpow_f1

/-- **Remark in §6.6.3** of `arXiv:2406.00831v1`: when $r = 1$ (so $\chi$ is the
$\mathrm{Geometric}(\pi)$ distribution `negativeBinomialMeasure 1 π`), `drawProb = 0` for all valid
$(p_{-1}, p_0, p_1)$, and no phase transition occurs. -/
theorem rem_kappa2_geometric_drawProb_zero {pm1 p0 p1 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
    {π : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1) :
    drawProb (TauCeti.Probability.negativeBinomialMeasure 1 π) pm1 p0 p1 2 1 1 = 0 := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    thm_kappa2_negBinomial hpm1 hp0 hp1 hsum le_rfl hπ0 hπ1]
  have hD : 0 ≤ p1 + π - p1 * π := by
    have : p1 + π - p1 * π = π + p1 * (1 - π) := by ring
    nlinarith [mul_nonneg hp1 (sub_nonneg.mpr hπ1)]
  simp only [Nat.cast_one, sub_self, zero_pow (by decide : 1 + 1 ≠ 0), zero_mul, pow_one, mul_one]
  exact pow_nonneg hD 2

end NegativeBinomialKappa2

end Papers.arxiv_2406_00831
