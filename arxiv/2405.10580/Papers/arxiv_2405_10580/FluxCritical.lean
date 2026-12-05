module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2405_10580.FluxFluctuations

/-!
# Super-Critical Gaussian and Critical Poisson Flux Limits

This module formalizes the super-critical exponential-regime Gaussian asymptotics and the
critical-regime Poisson convergence for the response count `X_{M_N}` of the constant-rate
Hopfield-Ninio kinetic proofreading (KPR) model (`arXiv:2405.10580`, DOI
`10.1137/24m1664861`):

1. Super-critical exponential-regime Gaussian asymptotics under `τ_N / N → 0` (including uniformly
   bounded `τ_N`), alongside counterexamples to the literal piecewise upper bound.
2. Critical-regime Poisson convergence to `poissonMeasure (exp x).toNNReal` for
   `τ_N = τ_c * (1 + x / N * (1 + τ_c))`, alongside a counterexample to the literal parameter `x`.

## Main declarations

* `Papers.arxiv_2405_10580.supercritical_gaussian_criticalTime_eq_one_inconsistent`,
  `Papers.arxiv_2405_10580.supercritical_gaussian_literal_counterexample`,
  `Papers.arxiv_2405_10580.tendsto_responseCount_supercritical_gaussian`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_responseCount_supercritical_gaussian`,
  `Papers.arxiv_2405_10580.tendsto_responseCount_supercritical_gaussian_of_bdd`,
  `Papers.arxiv_2405_10580.exists_supercritical_gaussian_witness`.
* `Papers.arxiv_2405_10580.tendsto_responseCountProbMeasure_poisson_critical`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_responseCount_poisson_critical`,
  `Papers.arxiv_2405_10580.tendsto_responseCountProbMeasure_poisson_critical_exp`,
  `Papers.arxiv_2405_10580.tendstoInDistribution_responseCount_poisson_critical_exp`,
  `Papers.arxiv_2405_10580.exists_critical_poisson_witness`,
  `Papers.arxiv_2405_10580.poisson_limit_literal_counterexample`.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{eq:binom with normal}`: `supercritical_gaussian_criticalTime_eq_one_inconsistent`,
  `supercritical_gaussian_literal_counterexample`, `tendsto_responseCount_supercritical_gaussian`,
  `tendstoInDistribution_responseCount_supercritical_gaussian`,
  `tendsto_responseCount_supercritical_gaussian_of_bdd`,
  `exists_supercritical_gaussian_witness`.
* `\label{eq:binomial poisson}`: `tendsto_responseCountProbMeasure_poisson_critical`,
  `tendstoInDistribution_responseCount_poisson_critical`,
  `tendsto_responseCountProbMeasure_poisson_critical_exp`,
  `tendstoInDistribution_responseCount_poisson_critical_exp`,
  `exists_critical_poisson_witness`,
  `poisson_limit_literal_counterexample`.

## Formalization Notes

* In `\label{eq:binom with normal}`, the literal piecewise bound `τ_N * (1 - τ_c) ≤ 2 * τ_c` when
  `τ_c ≠ 1` and `τ_N ≤ 1` when `τ_c = 1` allows `τ_N = exp N` for `b = log (4 / 3)` (giving limit
  `Measure.dirac 0`, `supercritical_gaussian_literal_counterexample`) and is inconsistent at
  `b = log 2`, `M_N = 2^N` (`supercritical_gaussian_criticalTime_eq_one_inconsistent`); replacing it
  by `τ_N / N → 0` restores the Gaussian limit (`tendsto_responseCount_supercritical_gaussian`).
* In `\label{eq:binomial poisson}`, `lim_{N → ∞} M_N * p(τ_N) = exp x` gives limit
  `Pois(exp x)` rather than the literal `Pois(x)` (`poisson_limit_literal_counterexample`,
  `tendsto_responseCountProbMeasure_poisson_critical_exp`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

/-! ### Section 3: Super-Critical Exponential Regime -/

private lemma tendsto_two_pow_and_log_div :
    Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log ((2 ^ N : ℕ) : ℝ) / N) atTop (𝓝 (Real.log 2)) := by
  refine ⟨by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- At `b = log 2` and `M_N = 2^N`, `criticalTime (2^N) N = 1` for every `N ≥ 1`, so the literal
condition `τ_N ≤ 1` when `τ_c = 1` makes `N * (τ_N - τ_c) / (τ_c * (1 + τ_N)) ≤ 0` and is
inconsistent with `N * (τ_N - τ_c) / (τ_c * (1 + τ_N)) → ∞`. -/
theorem supercritical_gaussian_criticalTime_eq_one_inconsistent :
    let b : ℝ := Real.log 2
    let M : ℕ → ℕ := fun N ↦ 2 ^ N
    0 < b ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      (∀ N : ℕ, 1 ≤ N → criticalTime (M N) N = 1) ∧
      ¬ ∃ τ : ℕ → ℝ,
        (∀ N : ℕ, 1 ≤ N → 0 < τ N ∧ τ N ≤ 1) ∧
        Tendsto (fun N : ℕ ↦
          (N : ℝ) * (τ N - criticalTime (M N) N) /
            (criticalTime (M N) N * (1 + τ N))) atTop atTop := by
  dsimp only
  obtain ⟨hM, hlog⟩ := tendsto_two_pow_and_log_div
  have hcrit : ∀ N : ℕ, 1 ≤ N → criticalTime (2 ^ N) N = 1 := fun N hN ↦ by
    rw [criticalTime_eq_exp_inv (Nat.one_le_pow N 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.exp_log two_pos]
    norm_num
  refine ⟨Real.log_pos one_lt_two, hM, hlog, hcrit, ?_⟩
  rintro ⟨τ, hτ_bdd, hτ_lim⟩
  obtain ⟨N, hgt, hN⟩ := ((hτ_lim.eventually_gt_atTop 0).and (eventually_ge_atTop 1)).exists
  obtain ⟨hτ_pos, hτ_le⟩ := hτ_bdd N hN
  rw [hcrit N hN] at hgt
  linarith [div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (by linarith : τ N - 1 ≤ 0))
    (by linarith : (0 : ℝ) ≤ 1 * (1 + τ N))]

/-- Counterexample to the literal piecewise upper bound in the super-critical exponential-regime
corollary: for `b = log (4 / 3) > 0`, `M_N = ⌈(4 / 3)^N⌉`, and `τ_N = 1 / 2` for `N ≤ 1` and
`exp N` for `N ≥ 2`, all literal hypotheses hold for `N ≥ 1`, yet the normalized response count
converges weakly to `Measure.dirac 0` rather than `gaussianReal 0 1`. -/
theorem supercritical_gaussian_literal_counterexample :
    let b : ℝ := Real.log (4 / 3)
    let M : ℕ → ℕ := fun N ↦ Nat.ceil (((4 : ℝ) / 3) ^ N)
    let τ : ℕ → ℝ := fun N ↦ if N ≤ 1 then (1 / 2 : ℝ) else Real.exp (N : ℝ)
    0 < b ∧ (∀ N : ℕ, 1 ≤ N → 0 < τ N) ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (τ N - criticalTime (M N) N) /
        (criticalTime (M N) N * (1 + τ N))) atTop atTop ∧
      (∀ N : ℕ, 1 ≤ N →
        (criticalTime (M N) N ≠ 1 →
          τ N * (1 - criticalTime (M N) N) ≤ 2 * criticalTime (M N) N) ∧
        (criticalTime (M N) N = 1 → τ N ≤ 1)) ∧
      Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) / √((M N : ℝ) * singleTrialProb (τ N) N)))
        atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) ∧
      ¬ Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) / √((M N : ℝ) * singleTrialProb (τ N) N)))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  dsimp only
  let b : ℝ := Real.log (4 / 3)
  let M : ℕ → ℕ := fun N ↦ Nat.ceil (((4 : ℝ) / 3) ^ N)
  let τ : ℕ → ℝ := fun N ↦ if N ≤ 1 then (1 / 2 : ℝ) else Real.exp (N : ℝ)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hτ_pos : ∀ N : ℕ, 1 ≤ N → 0 < τ N := fun N _ ↦ by
    dsimp only [τ]; split_ifs <;> [norm_num; exact Real.exp_pos _]
  have hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N ↦ Nat.le_ceil _) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hM_gt1_of_ge2 : ∀ {N : ℕ}, 2 ≤ N → 1 < M N := fun {N} hN2 ↦ by
    have hgt : (1 : ℝ) < ((4 : ℝ) / 3) ^ N := one_lt_pow₀ (by norm_num) (by omega)
    exact_mod_cast lt_of_lt_of_le hgt (Nat.le_ceil _)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) := by
    have hup : Tendsto (fun N : ℕ ↦ b + Real.log 2 / (N : ℝ)) atTop (𝓝 b) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hle := Real.log_le_log (by positivity) (Nat.le_ceil (((4 : ℝ) / 3) ^ N))
      rw [Real.log_pow] at hle
      simpa [hNpos.ne'] using div_le_div_of_nonneg_right hle hNpos.le
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hge1 : (1 : ℝ) ≤ ((4 : ℝ) / 3) ^ N := one_le_pow₀ (by norm_num)
      have hlt : (M N : ℝ) < ((4 : ℝ) / 3) ^ N + 1 := Nat.ceil_lt_add_one (by positivity)
      have hle := Real.log_le_log (lt_of_lt_of_le (by positivity) (Nat.le_ceil _))
        (by linarith : (M N : ℝ) ≤ 2 * ((4 : ℝ) / 3) ^ N)
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow] at hle
      have hdiv := div_le_div_of_nonneg_right hle hNpos.le
      rw [add_div, mul_div_cancel_left₀ _ hNpos.ne'] at hdiv; linarith
  have hcrit_lim : Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 3) := by
    have hval : (Real.exp b - 1)⁻¹ = (3 : ℝ) := by
      dsimp only [b]; rw [Real.exp_log (by norm_num)]; norm_num
    exact hval ▸ tendsto_criticalTime_exp hM hb hlog
  have hbound_cond : ∀ N : ℕ, 1 ≤ N →
      (criticalTime (M N) N ≠ 1 →
        τ N * (1 - criticalTime (M N) N) ≤ 2 * criticalTime (M N) N) ∧
      (criticalTime (M N) N = 1 → τ N ≤ 1) := fun N hN ↦ by
    by_cases hN1 : N ≤ 1
    · obtain rfl : N = 1 := le_antisymm hN1 hN
      have hM1 : M 1 = 2 := by
        dsimp only [M, pow_one]
        exact (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
      have hcrit1 : criticalTime (M 1) 1 = 1 := by rw [hM1, criticalTime_def]; norm_num
      have hτ1 : τ 1 = 1 / 2 := by simp [τ]
      rw [hcrit1, hτ1]; exact ⟨fun hne ↦ (hne rfl).elim, fun _ ↦ by norm_num⟩
    · have hN2 : 2 ≤ N := by omega
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlt_add_gen : ∀ m : ℕ, ((4 : ℝ) / 3) ^ (2 + m) + 1 ≤ (2 : ℝ) ^ (2 + m) := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [show 2 + (m + 1) = (2 + m) + 1 by omega, pow_succ', pow_succ']
          linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3) (n := 2 + m)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hN2
      have hM_lt_2N : M N < 2 ^ N := by
        subst hm
        exact_mod_cast lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (hlt_add_gen m)
      have hM_gt1 : 1 < M N := hM_gt1_of_ge2 hN2
      have hcrit_2N : criticalTime (2 ^ N) N = 1 := by
        rw [criticalTime_eq_exp_inv (Nat.one_le_pow N 2 (by norm_num)), Nat.cast_pow,
          Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hNpos.ne', Real.exp_log two_pos]
        norm_num
      have hcrit_gt1 : 1 < criticalTime (M N) N :=
        hcrit_2N ▸ strictAntiOn_criticalTime hN hM_gt1 (lt_trans hM_gt1 hM_lt_2N) hM_lt_2N
      refine ⟨fun _ ↦ ?_, fun _ ↦ by linarith⟩
      have hneg := mul_neg_of_pos_of_neg (hτ_pos N hN) (by linarith : 1 - criticalTime (M N) N < 0)
      linarith
  have hsuper : Tendsto (fun N : ℕ ↦ (N : ℝ) * (τ N - criticalTime (M N) N) /
      (criticalTime (M N) N * (1 + τ N))) atTop atTop := by
    have hτ_inv : Tendsto (fun N : ℕ ↦ (τ N)⁻¹) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_zero.comp
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with N hN; simp [τ, not_le.mpr hN]
    have hnum : Tendsto (fun N : ℕ ↦ 1 - criticalTime (M N) N * (τ N)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hcrit_lim.mul hτ_inv)
    have hden : Tendsto (fun N : ℕ ↦ criticalTime (M N) N * ((τ N)⁻¹ + 1)) atTop (𝓝 3) := by
      simpa using hcrit_lim.mul (hτ_inv.add_const 1)
    have hdiv := hnum.div hden (by norm_num); rw [one_div] at hdiv
    have hfac : Tendsto (fun N : ℕ ↦
        (τ N - criticalTime (M N) N) / (criticalTime (M N) N * (1 + τ N)))
        atTop (𝓝 ((3 : ℝ)⁻¹)) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with N hN
      have hτN : 0 < τ N := hτ_pos N (by omega)
      have hτc_pos : 0 < criticalTime (M N) N := criticalTime_pos (hM_gt1_of_ge2 hN) (by omega)
      have h1τ : 1 + τ N ≠ 0 := by linarith
      have hd_inv : (τ N)⁻¹ + 1 ≠ 0 := by positivity
      change (1 - criticalTime (M N) N * (τ N)⁻¹) / (criticalTime (M N) N * ((τ N)⁻¹ + 1)) = _
      field_simp [hτN.ne', hτc_pos.ne', h1τ, hd_inv]
    exact (tendsto_natCast_atTop_atTop.atTop_mul_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)
      hfac).congr fun N ↦ (mul_div_assoc _ _ _).symm
  have hNM_inv : Tendsto (fun N : ℕ ↦ ((N * M N : ℕ) : ℝ) * (τ N)⁻¹) atTop (𝓝 0) := by
    let r : ℝ := 4 / (3 * Real.exp 1)
    have hr_lt : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by positivity)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hgeom : Tendsto (fun N : ℕ ↦ 2 * (N : ℝ) * r ^ N) atTop (𝓝 0) := by
      have hmul := (tendsto_self_mul_const_pow_of_lt_one (by positivity) hr_lt).const_mul 2
      rw [mul_zero] at hmul; exact hmul.congr fun N ↦ by ring
    refine squeeze_zero_norm' ?_ hgeom
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hτ_eq : τ N = Real.exp (N : ℝ) := by simp [τ, not_le.mpr hN]
    have hge1 : (1 : ℝ) ≤ ((4 : ℝ) / 3) ^ N := one_le_pow₀ (by norm_num)
    have hlt : (M N : ℝ) < ((4 : ℝ) / 3) ^ N + 1 := Nat.ceil_lt_add_one (by positivity)
    have hub_M : (M N : ℝ) ≤ 2 * ((4 : ℝ) / 3) ^ N := by linarith
    rw [Real.norm_of_nonneg (by rw [hτ_eq]; positivity), Nat.cast_mul, hτ_eq]
    have hr_pow : ((4 : ℝ) / 3) ^ N * (Real.exp (N : ℝ))⁻¹ = r ^ N := by
      rw [show Real.exp (N : ℝ) = Real.exp 1 ^ N by rw [← Real.exp_nat_mul, mul_one],
        ← inv_pow, ← mul_pow]; congr 1; dsimp only [r]; field_simp [(Real.exp_pos 1).ne']
    calc (N : ℝ) * (M N : ℝ) * (Real.exp (N : ℝ))⁻¹
        ≤ (N : ℝ) * (2 * ((4 : ℝ) / 3) ^ N) * (Real.exp (N : ℝ))⁻¹ := by gcongr
      _ = 2 * (N : ℝ) * r ^ N := by rw [← hr_pow]; ring
  obtain ⟨hpM_one, hp1, hM_one_sub⟩ := tendsto_self_mass_and_deficit_zero
    ((eventually_gt_atTop 0).mono hτ_pos)
    (Eventually.of_forall fun _ ↦ Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (Nat.le_ceil _)))
    hNM_inv
  let g : ℕ → ℕ → ℝ := fun N k ↦
    ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) / √((M N : ℝ) * singleTrialProb (τ N) N)
  have hgM : Tendsto (fun N : ℕ ↦ g N (M N)) atTop (𝓝 0) := by
    have hdiv0 := hM_one_sub.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (hM.atTop_mul_pos zero_lt_one hp1)))
    rw [mul_zero] at hdiv0
    exact hdiv0.congr fun N ↦ by dsimp only [g, Function.comp_apply, Pi.mul_apply]; ring
  have hdirac := tendsto_standardized_dirac_zero_of_self_mass_one
    ((eventually_gt_atTop 0).mono fun N hN ↦ (hτ_pos N hN).le) hpM_one hgM
  exact ⟨hb, hτ_pos, hM, hlog, hsuper, hbound_cond, hdirac,
    fun hgauss ↦ dirac_zero_ne_gaussianReal_std (tendsto_nhds_unique hdirac hgauss)⟩

/-- Repaired super-critical exponential-regime Gaussian limit in `ProbabilityMeasure` form. -/
theorem tendsto_responseCount_supercritical_gaussian {M : ℕ → ℕ} {τ : ℕ → ℝ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (hτ_pos : ∀ᶠ N : ℕ in atTop, 0 < τ N)
    (hsuper : Tendsto (fun N : ℕ ↦ (N : ℝ) * (τ N - criticalTime (M N) N) /
      (criticalTime (M N) N * (1 + τ N))) atTop atTop)
    (hτ_sublin : Tendsto (fun N : ℕ ↦ τ N / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
      ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) / √((M N : ℝ) * singleTrialProb (τ N) N)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N :=
    (hM.eventually_gt_atTop 1).mono fun _ hMN ↦ Nat.one_lt_cast.mp hMN
  have hcrit_lim := tendsto_criticalTime_exp hM hb hlog
  have hcrit_pos_lim : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  have hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop atTop := by
    have hfac_lim : Tendsto (fun N : ℕ ↦ criticalTime (M N) N / (1 + criticalTime (M N) N))
        atTop (𝓝 ((Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹))) :=
      hcrit_lim.div (tendsto_const_nhds.add hcrit_lim) (by linarith)
    have hlog_Mp : Tendsto (fun N : ℕ ↦ Real.log ((M N : ℝ) * singleTrialProb (τ N) N))
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hsuper.atTop_mul_pos (by positivity) hfac_lim)
      filter_upwards [hMgt, eventually_gt_atTop 0, hτ_pos,
        hsuper.eventually_gt_atTop 0] with N hMN hN hτN hsupN
      set τc := criticalTime (M N) N
      have hτc : 0 < τc := criticalTime_pos hMN hN
      have hM_eq : (M N : ℝ) = (singleTrialProb τc N)⁻¹ :=
        eq_inv_of_mul_eq_one_left (mul_singleTrialProb_criticalTime_eq_one hMN hN)
      let u : ℝ := (τ N - τc) / (τc * (1 + τ N))
      have hu_pos : 0 < u := pos_of_mul_pos_right
        (by simpa [u, mul_div_assoc] using hsupN) (Nat.cast_nonneg N)
      have h1τ : 0 < 1 + τ N := by linarith
      have hbase_eq : ((1 + τc) / τc) * (τ N / (1 + τ N)) = 1 + u := by
        dsimp only [u]; field_simp [hτc.ne', h1τ.ne']; ring
      have hMp_eq : (M N : ℝ) * singleTrialProb (τ N) N = (1 + u) ^ N := by
        rw [hM_eq, singleTrialProb_def, singleTrialProb_def, ← inv_pow, ← mul_pow, inv_div,
          hbase_eq]
      rw [hMp_eq, Real.log_pow]
      have h1u_pos : 0 < 1 + u := by linarith
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv] at hlog_inv
      have hlog_lb : u / (1 + u) ≤ Real.log (1 + u) := by
        have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u_pos.ne']; ring
        linarith
      have h1u_le : 1 + u ≤ (1 + τc) / τc := by
        have h1u_eq : 1 + u = ((1 + τc) * τ N) / (τc * (1 + τ N)) := by
          rw [← hbase_eq]; field_simp [hτc.ne', h1τ.ne']
        rw [h1u_eq, div_le_div_iff₀ (by positivity) hτc]; nlinarith
      have hinv_ge : ((1 + τc) / τc)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ h1u_pos h1u_le
      rw [inv_div] at hinv_ge
      have hdiv_ge : u * (τc / (1 + τc)) ≤ u / (1 + u) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_ge hu_pos.le
      have hstep : u * (τc / (1 + τc)) ≤ Real.log (1 + u) := hdiv_ge.trans hlog_lb
      change ((N : ℝ) * (τ N - τc) / (τc * (1 + τ N))) * (τc / (1 + τc)) ≤
        (N : ℝ) * Real.log (1 + u)
      rw [mul_div_assoc]
      calc ((N : ℝ) * u) * (τc / (1 + τc)) = (N : ℝ) * (u * (τc / (1 + τc))) := by ring
        _ ≤ (N : ℝ) * Real.log (1 + u) := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg N)
    refine (Real.tendsto_exp_atTop.comp hlog_Mp).congr' ?_
    filter_upwards [hMgt, hτ_pos] with N hMN hτN
    exact Real.exp_log (mul_pos (Nat.cast_pos.mpr (by omega)) (singleTrialProb_pos hτN N))
  have hp0 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 0) := by
    have hub : Tendsto (fun N : ℕ ↦ (τ N / N) / (τ N / N + 1)) atTop (𝓝 0) := by
      have h := hτ_sublin.div (hτ_sublin.add_const 1) (by norm_num); rwa [zero_div] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (hτ_pos.mono fun N hτN ↦ singleTrialProb_nonneg hτN.le N) ?_
    filter_upwards [hτ_pos, eventually_gt_atTop 0] with N hτN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hbern : 1 + (N : ℝ) * (τ N)⁻¹ ≤ (1 + (τ N)⁻¹) ^ N :=
      one_add_mul_le_pow (by linarith [inv_pos.mpr hτN]) N
    have hbase : τ N / (1 + τ N) = (1 + (τ N)⁻¹)⁻¹ := by
      have h1 : 1 + τ N ≠ 0 := by linarith
      have hd : 1 + (τ N)⁻¹ ≠ 0 := by positivity
      field_simp [hτN.ne', h1, hd]; ring
    rw [singleTrialProb_def, hbase, inv_pow]
    have halg : (1 + (N : ℝ) * (τ N)⁻¹)⁻¹ = (τ N / N) / (τ N / N + 1) := by
      have hd1 : 1 + (N : ℝ) * (τ N)⁻¹ ≠ 0 := by positivity
      have hd2 : τ N / (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hτN.ne', hNpos.ne', hd1, hd2]
    exact halg ▸ inv_anti₀ (by positivity) hbern
  exact tendsto_responseCount_gaussian_of_singleTrialProb_zero
    (hτ_pos.mono fun _ h ↦ h.le) hMp hp0

/-- Repaired super-critical exponential-regime Gaussian limit in `TendstoInDistribution` form. -/
theorem tendstoInDistribution_responseCount_supercritical_gaussian
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Z : Ω' → ℝ} {M : ℕ → ℕ} {τ : ℕ → ℝ} {b : ℝ}
    (hX : ∀ N, HasLaw (X N) (responseCountMeasure (τ N) N (M N)) (P N))
    (hZ : HasLaw Z (gaussianReal 0 1) P') (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hb : 0 < b) (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (hτ_pos : ∀ᶠ N : ℕ in atTop, 0 < τ N)
    (hsuper : Tendsto (fun N : ℕ ↦
      (N : ℝ) * (τ N - criticalTime (M N) N) /
        (criticalTime (M N) N * (1 + τ N))) atTop atTop)
    (hτ_sublin : Tendsto (fun N : ℕ ↦ τ N / N) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun N ω ↦ ((X N ω : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
        √((M N : ℝ) * singleTrialProb (τ N) N))
      atTop Z P P' :=
  tendstoInDistribution_of_responseCount_map hX hZ
    (tendsto_responseCount_supercritical_gaussian hM hb hlog hτ_pos hsuper hτ_sublin)

/-- Specialization of `tendsto_responseCount_supercritical_gaussian` to uniformly bounded
positive unbinding times `0 < τ_N ≤ C`. -/
theorem tendsto_responseCount_supercritical_gaussian_of_bdd {M : ℕ → ℕ} {τ : ℕ → ℝ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (hτ_bdd : ∃ C > 0, ∀ N : ℕ, 0 < τ N ∧ τ N ≤ C)
    (hsuper : Tendsto (fun N : ℕ ↦
      (N : ℝ) * (τ N - criticalTime (M N) N) /
        (criticalTime (M N) N * (1 + τ N))) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) /
          √((M N : ℝ) * singleTrialProb (τ N) N)))
      atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  obtain ⟨C, _, hC⟩ := hτ_bdd
  have hub : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  exact tendsto_responseCount_supercritical_gaussian hM hb hlog
    (Eventually.of_forall fun N ↦ (hC N).1) hsuper
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun N ↦ div_nonneg (hC N).1.le (Nat.cast_nonneg N))
      (Eventually.of_forall fun N ↦ div_le_div_of_nonneg_right (hC N).2 (Nat.cast_nonneg N)))

/-- Unconditional joint-hypothesis non-vacuity witness for
`tendsto_responseCount_supercritical_gaussian`: taking `M_N = 2^N`, `b = log 2`, and
`τ_N = 1 + N^(-1/2)` satisfies every hypothesis and conclusion of
`tendsto_responseCount_supercritical_gaussian` simultaneously. -/
theorem exists_supercritical_gaussian_witness :
    ∃ (M : ℕ → ℕ) (b : ℝ) (τ : ℕ → ℝ),
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      0 < b ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      (∀ᶠ N : ℕ in atTop, 0 < τ N) ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ) * (τ N - criticalTime (M N) N) /
        (criticalTime (M N) N * (1 + τ N))) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ τ N / N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (responseCountProbMeasure (τ N) N (M N)).map (fun k : ℕ ↦
        ((k : ℝ) - (M N : ℝ) * singleTrialProb (τ N) N) / √((M N : ℝ) * singleTrialProb (τ N) N)))
        atTop (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  let M : ℕ → ℕ := fun N ↦ 2 ^ N
  let b : ℝ := Real.log 2
  let τ : ℕ → ℝ := fun N ↦ 1 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹
  obtain ⟨hM, hlog⟩ := tendsto_two_pow_and_log_div
  have hb : 0 < b := Real.log_pos one_lt_two
  have hτ_pos : ∀ᶠ N : ℕ in atTop, 0 < τ N :=
    Eventually.of_forall fun N ↦ by
      dsimp only [τ]
      linarith [inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 2 : ℝ))]
  have hinv_le : ∀ {N : ℕ}, 1 ≤ N → ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 := fun {N} hN ↦
    inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hN) (by norm_num))
  have hcrit : ∀ {N : ℕ}, 1 ≤ N → criticalTime (M N) N = 1 := fun {N} hN ↦ by
    rw [criticalTime_eq_exp_inv (Nat.one_le_pow N 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.exp_log two_pos]
    norm_num
  have hsuper : Tendsto (fun N : ℕ ↦ (N : ℝ) * (τ N - criticalTime (M N) N) /
      (criticalTime (M N) N * (1 + τ N))) atTop atTop := by
    have hlb : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) / 3) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 3)
    refine tendsto_atTop_mono' atTop ?_ hlb
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpow_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hN_split : (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (N : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹
          = ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [hsq]
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [mul_assoc, mul_inv_cancel₀ hrpow_pos.ne', mul_one]
    have hden_le : 2 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 3 := by linarith [hinv_le hN]
    have hden_pos : 0 < 2 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      linarith [inv_pos.mpr hrpow_pos]
    dsimp only [Function.comp_apply, τ]
    rw [hcrit hN]
    have heq : (N : ℝ) * (1 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ - 1) /
        (1 * (1 + (1 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹))) =
        (N : ℝ) ^ (1 / 2 : ℝ) / (2 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      rw [show 1 + ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ - 1 = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ by ring, hN_split]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hrpow_pos.le hden_pos hden_le
  have hτ_sublin : Tendsto (fun N : ℕ ↦ τ N / N) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ ↦ (2 : ℝ) / N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hτ_pos] with N hτN
      exact div_nonneg hτN.le (Nat.cast_nonneg N)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hτ_le2 : τ N ≤ 2 := by dsimp only [τ]; linarith [hinv_le hN]
      exact div_le_div_of_nonneg_right hτ_le2 (Nat.cast_nonneg N)
  exact ⟨M, b, τ, hM, hb, hlog, hτ_pos, hsuper, hτ_sublin,
    tendsto_responseCount_supercritical_gaussian hM hb hlog hτ_pos hsuper hτ_sublin⟩

/-! ### Section 4: Critical-Regime Poisson Limit -/

private lemma tendsto_probabilityMeasure_nat_of_forall_singleton
    {μs : ℕ → ProbabilityMeasure ℕ} {μ : ProbabilityMeasure ℕ}
    (h : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ (μs N : Measure ℕ).real {k})
      atTop (𝓝 ((μ : Measure ℕ).real {k}))) :
    Tendsto μs atTop (𝓝 μ) := by
  let S : Set (Set ℕ) := {s | ∃ k : ℕ, s = {k}} ∪ {∅}
  have hS : IsPiSystem S := by
    rintro s₁ (⟨k₁, rfl⟩ | rfl) s₂ (⟨k₂, rfl⟩ | rfl) hne
    · obtain ⟨x, hx₁, hx₂⟩ := hne
      obtain rfl : k₁ = k₂ := hx₁.symm.trans hx₂
      simp [S]
    all_goals simp at hne
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun _ _ ↦ MeasurableSet.of_discrete)
    (fun _ _ k hk ↦ ⟨{k}, Or.inl ⟨k, rfl⟩, (isOpen_discrete {k}).mem_nhds rfl,
      Set.singleton_subset_iff.mpr hk⟩) ?_
  rintro s (⟨k, rfl⟩ | rfl)
  · have hnn : Tendsto (fun N : ℕ ↦ ((μs N : Measure ℕ).real {k}).toNNReal)
        atTop (𝓝 (((μ : Measure ℕ).real {k}).toNNReal)) :=
      (continuous_real_toNNReal.tendsto _).comp (h k)
    simpa only [ProbabilityMeasure.toNNReal_measureReal_eq_coeFn] using hnn
  · simp

/-- Repaired critical-regime Poisson limit in `ProbabilityMeasure ℕ` form: whenever `M_N → ∞` and
`τ_N = τ_c * (1 + x / N * (1 + τ_c))` for `x ∈ ℝ`, the response-count law
`responseCountProbMeasure (τ N) N (M N)` converges weakly to `poissonMeasure (exp x).toNNReal`. -/
theorem tendsto_responseCountProbMeasure_poisson_critical {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun N : ℕ ↦
      responseCountProbMeasure
        (criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N)))
        N (M N))
      atTop (𝓝 (poissonMeasure (Real.exp x).toNNReal).toProbabilityMeasure) := by
  let τ : ℕ → ℝ := fun N ↦
    criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N :=
    (hM.eventually_gt_atTop 1).mono fun _ hMN ↦ Nat.one_lt_cast.mp hMN
  have hτ_div : Tendsto (fun N : ℕ ↦ criticalTime (M N) N / N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hM)) ?_ ?_
    · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
      exact div_nonneg (criticalTime_pos hMN hN).le (Nat.cast_nonneg N)
    · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hdiv := div_le_div_of_nonneg_right (criticalTime_le_div_log hMN hN) hNpos.le
      rwa [div_right_comm, div_self hNpos.ne', one_div] at hdiv
  have hfac1 : Tendsto (fun N : ℕ ↦ 1 + x / (N : ℝ) * (1 + criticalTime (M N) N))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ + criticalTime (M N) N / N) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add hτ_div
    have h1add : Tendsto (fun N : ℕ ↦
        (1 : ℝ) + x * ((N : ℝ)⁻¹ + criticalTime (M N) N / N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h0.const_mul x)
    refine h1add.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N _; ring
  have hτ_nn : ∀ᶠ N : ℕ in atTop, 0 ≤ τ N := by
    filter_upwards [hMgt, eventually_gt_atTop 0,
      hfac1.eventually (Ioi_mem_nhds zero_lt_one)] with N hMN hN hpos
    exact mul_nonneg (criticalTime_pos hMN hN).le hpos.le
  have hmulti := tendsto_multiTrialProb_critical hM x
  have htau_eq : ∀ N : ℕ,
      criticalTime (M N) N + criticalTime (M N) N * x * (1 + criticalTime (M N) N) / N =
        τ N := fun N ↦ by dsimp only [τ]; ring
  simp_rw [htau_eq] at hmulti
  have hfail : Tendsto (fun N : ℕ ↦ (1 - singleTrialProb (τ N) N) ^ (M N))
      atTop (𝓝 (Real.exp (-Real.exp x))) := by
    have h := hmulti.const_sub 1; simp only [sub_sub_cancel] at h
    exact h.congr fun N ↦ by rw [multiTrialProb_def]; ring
  have hlog_fail : Tendsto (fun N : ℕ ↦ (M N : ℝ) * Real.log (1 - singleTrialProb (τ N) N))
      atTop (𝓝 (-Real.exp x)) := by
    have h := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hfail
    rw [Real.log_exp] at h
    refine h.congr' ?_
    filter_upwards [hτ_nn] with N _
    change Real.log ((1 - singleTrialProb (τ N) N) ^ (M N)) = _; rw [Real.log_pow]
  have hp0 : Tendsto (fun N : ℕ ↦ singleTrialProb (τ N) N) atTop (𝓝 0) := by
    have hlog0 : Tendsto (fun N : ℕ ↦ Real.log (1 - singleTrialProb (τ N) N)) atTop (𝓝 0) := by
      have hmul := (tendsto_inv_atTop_zero.comp hM).mul hlog_fail; rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hM.eventually_gt_atTop 0] with N hMN
      change ((M N : ℝ))⁻¹ * ((M N : ℝ) * Real.log (1 - singleTrialProb (τ N) N)) = _
      field_simp [hMN.ne']
    have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (1 - singleTrialProb (τ N) N)))
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hlog0
    have hexp1 : Tendsto (fun N : ℕ ↦ 1 - Real.exp (Real.log (1 - singleTrialProb (τ N) N)))
        atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    refine hexp1.congr' ?_
    filter_upwards [hτ_nn, eventually_gt_atTop 0] with N hτN hN
    rw [Real.exp_log (sub_pos.mpr (singleTrialProb_lt_one hτN hN))]; ring
  have hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) * singleTrialProb (τ N) N)
      atTop (𝓝 (Real.exp x)) := by
    have hdlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 - u) / (-u)) (𝓝[≠] 0) (𝓝 1) := by
      have hneg := hdlog.tendsto_slope_zero.neg; rw [neg_neg] at hneg
      exact hneg.congr fun u ↦ by simp only [zero_add, sub_zero, Real.log_one, smul_eq_mul]; ring
    have hrat : Tendsto (fun N : ℕ ↦
        if singleTrialProb (τ N) N = 0 then (1 : ℝ)
        else Real.log (1 - singleTrialProb (τ N) N) / (-singleTrialProb (τ N) N))
        atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds] at hslope ⊢
      intro ε hε
      rcases Metric.mem_nhdsWithin_iff.mp (hslope ε hε) with ⟨δ, hδ, hsub⟩
      filter_upwards [(Metric.tendsto_nhds.mp hp0) δ hδ] with N hN
      by_cases h0 : singleTrialProb (τ N) N = 0
      · simp [h0, hε]
      · simp only [h0, ↓reduceIte]; exact hsub ⟨hN, h0⟩
    have hdiv := hlog_fail.neg.div hrat one_ne_zero; rw [neg_neg, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hlog_fail.eventually_lt_const (neg_lt_zero.mpr (Real.exp_pos x))] with N hlt
    have hp_ne : singleTrialProb (τ N) N ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have hlog_ne : Real.log (1 - singleTrialProb (τ N) N) ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    change -((M N : ℝ) * Real.log (1 - singleTrialProb (τ N) N)) /
      (if singleTrialProb (τ N) N = 0 then 1
       else Real.log (1 - singleTrialProb (τ N) N) / (-singleTrialProb (τ N) N)) = _
    simp only [hp_ne, ↓reduceIte]; field_simp [hp_ne, hlog_ne]
  refine tendsto_probabilityMeasure_nat_of_forall_singleton fun k ↦ ?_
  simp only [coe_responseCountProbMeasure, Measure.coe_toProbabilityMeasure,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ (Real.exp_pos x).le]
  have hdesc : Tendsto (fun N : ℕ ↦
      ((M N).descFactorial k : ℝ) * singleTrialProb (τ N) N ^ k)
      atTop (𝓝 (Real.exp x ^ k)) := by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm0 : Tendsto (fun N : ℕ ↦ (m : ℝ) * singleTrialProb (τ N) N) atTop (𝓝 0) := by
        simpa using hp0.const_mul (m : ℝ)
      have hsub : Tendsto (fun N : ℕ ↦
          (M N : ℝ) * singleTrialProb (τ N) N - (m : ℝ) * singleTrialProb (τ N) N)
          atTop (𝓝 (Real.exp x)) := by simpa using hMp.sub hm0
      have hterm : Tendsto (fun N : ℕ ↦ ((M N - m : ℕ) : ℝ) * singleTrialProb (τ N) N)
          atTop (𝓝 (Real.exp x)) := by
        refine hsub.congr' ?_
        filter_upwards [hM.eventually_ge_atTop (m : ℝ)] with N hMm
        rw [Nat.cast_sub (Nat.cast_le.mp hMm)]; ring
      have hmul := hterm.mul ih; rw [← pow_succ'] at hmul
      exact hmul.congr fun N ↦ by rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']; ring
  have hchoose : Tendsto (fun N : ℕ ↦
      ((M N).choose k : ℝ) * singleTrialProb (τ N) N ^ k)
      atTop (𝓝 (Real.exp x ^ k / (k.factorial : ℝ))) :=
    (hdesc.div_const (k.factorial : ℝ)).congr fun N ↦ by
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hdf : ((M N).descFactorial k : ℝ) = (k.factorial : ℝ) * ((M N).choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (M N) k
      rw [hdf]; field_simp [hfac_ne]
  have htail : Tendsto (fun N : ℕ ↦ (1 - singleTrialProb (τ N) N) ^ (M N - k))
      atTop (𝓝 (Real.exp (-Real.exp x))) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 - singleTrialProb (τ N) N) ^ k) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).pow k
    have h1inv : Tendsto (fun N : ℕ ↦ ((1 - singleTrialProb (τ N) N) ^ k)⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv₀ one_ne_zero
    have hmul := hfail.mul h1inv; rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hM.eventually_ge_atTop (k : ℝ),
      hp0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hMk hp_lt
    rw [← pow_sub₀ _ (by linarith) (Nat.cast_le.mp hMk)]
  have hpmf := htail.mul hchoose
  rw [show Real.exp (-Real.exp x) * (Real.exp x ^ k / (k.factorial : ℝ)) =
    Real.exp (-Real.exp x) * Real.exp x ^ k / (k.factorial : ℝ) by ring] at hpmf
  refine hpmf.congr' ?_
  filter_upwards [hτ_nn] with N hτN
  rw [responseCountMeasure_real_singleton hτN, responseCountMass_def]; ring

/-- Repaired critical-regime Poisson limit in `TendstoInDistribution` form on `ℕ`. -/
theorem tendstoInDistribution_responseCount_poisson_critical
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Y : Ω' → ℕ} {M : ℕ → ℕ} (x : ℝ)
    (hX : ∀ N, HasLaw (X N) (responseCountMeasure
      (criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))) N (M N)) (P N))
    (hY : HasLaw Y (poissonMeasure (Real.exp x).toNNReal) P')
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) :
    TendstoInDistribution X atTop Y P P' := by
  refine ⟨fun N ↦ (hX N).aemeasurable, hY.aemeasurable, ?_⟩
  have hcongr : Tendsto (fun N : ℕ ↦ ((P N).map (X N)).toProbabilityMeasure)
      atTop (𝓝 (poissonMeasure (Real.exp x).toNNReal).toProbabilityMeasure) :=
    (tendsto_responseCountProbMeasure_poisson_critical hM x).congr fun N ↦
      ProbabilityMeasure.toMeasure_injective <| by
        simp only [coe_responseCountProbMeasure, Measure.coe_toProbabilityMeasure]
        exact (hX N).map_eq.symm
  have hYeq : (P'.map Y).toProbabilityMeasure =
      (poissonMeasure (Real.exp x).toNNReal).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hY.map_eq
  rwa [← hYeq] at hcongr

/-- Specialization of `tendsto_responseCountProbMeasure_poisson_critical` to the exponential
trial-count regime `M_N → ∞` and `log (M_N) / N → b > 0`. -/
theorem tendsto_responseCountProbMeasure_poisson_critical_exp {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) ∧
      Tendsto (fun N : ℕ ↦ responseCountProbMeasure
        (criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))) N (M N))
        atTop (𝓝 (poissonMeasure (Real.exp x).toNNReal).toProbabilityMeasure) :=
  ⟨tendsto_criticalTime_exp hM hb hlog, tendsto_responseCountProbMeasure_poisson_critical hM x⟩

/-- Specialization of `tendstoInDistribution_responseCount_poisson_critical` to the exponential
trial-count regime `M_N → ∞` and `log (M_N) / N → b > 0`. -/
theorem tendstoInDistribution_responseCount_poisson_critical_exp
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ N, Ω N → ℕ} {Y : Ω' → ℕ} {M : ℕ → ℕ} {b : ℝ} (x : ℝ)
    (hX : ∀ N, HasLaw (X N) (responseCountMeasure
      (criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))) N (M N)) (P N))
    (hY : HasLaw Y (poissonMeasure (Real.exp x).toNNReal) P')
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) ∧
      TendstoInDistribution X atTop Y P P' :=
  ⟨tendsto_criticalTime_exp hM hb hlog,
    tendstoInDistribution_responseCount_poisson_critical x hX hY hM⟩

/-- Counterexample to the literal `Pois(x)` rate: for `b = log 2`, `M_N = 2^N`, and `x = 1`,
`responseCountProbMeasure (τ N) N (M N)` converges to `poissonMeasure (exp 1).toNNReal` and not
`poissonMeasure 1`. -/
theorem poisson_limit_literal_counterexample :
    let b : ℝ := Real.log 2
    let M : ℕ → ℕ := fun N ↦ 2 ^ N
    let x : ℝ := 1
    let τ : ℕ → ℝ := fun N ↦
      criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))
    0 < b ∧ (∀ N : ℕ, 1 ≤ N → 0 < τ N) ∧
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      Tendsto (fun N : ℕ ↦ responseCountProbMeasure (τ N) N (M N))
        atTop (𝓝 (poissonMeasure (Real.exp 1).toNNReal).toProbabilityMeasure) ∧
      ¬ Tendsto (fun N : ℕ ↦ responseCountProbMeasure (τ N) N (M N))
        atTop (𝓝 (poissonMeasure 1).toProbabilityMeasure) := by
  dsimp only
  obtain ⟨hM, hlog⟩ := tendsto_two_pow_and_log_div
  have hτ_pos : ∀ N : ℕ, 1 ≤ N →
      0 < criticalTime (2 ^ N) N * (1 + (1 : ℝ) / (N : ℝ) * (1 + criticalTime (2 ^ N) N)) := by
    intro N hN
    have hτc : 0 < criticalTime (2 ^ N) N := criticalTime_pos (Nat.one_lt_two_pow (by omega)) hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
  have hpois := tendsto_responseCountProbMeasure_poisson_critical hM 1
  have hne : (poissonMeasure (Real.exp 1).toNNReal).toProbabilityMeasure ≠
      (poissonMeasure 1).toProbabilityMeasure := fun heq ↦ by
    have hmeas : poissonMeasure (Real.exp 1).toNNReal = poissonMeasure 1 :=
      congrArg ProbabilityMeasure.toMeasure heq
    have h0 := congrArg (fun μ : Measure ℕ ↦ μ.real {0}) hmeas
    simp only [poissonMeasure_real_singleton, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, NNReal.coe_one, Real.coe_toNNReal _ (Real.exp_pos 1).le] at h0
    linarith [neg_injective (Real.exp_injective h0), Real.add_one_le_exp (1 : ℝ)]
  exact ⟨Real.log_pos one_lt_two, hτ_pos, hM, hlog, hpois,
    fun h1 ↦ hne (tendsto_nhds_unique hpois h1)⟩

/-- Unconditional joint-hypothesis non-vacuity witness for
`tendsto_responseCountProbMeasure_poisson_critical_exp`: taking `M_N = 2^N`, `b = log 2`, and
`x = 0` satisfies every hypothesis and conclusion of
`tendsto_responseCountProbMeasure_poisson_critical_exp` simultaneously. -/
theorem exists_critical_poisson_witness :
    ∃ (M : ℕ → ℕ) (b x : ℝ),
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      0 < b ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) ∧
      Tendsto (fun N : ℕ ↦ responseCountProbMeasure
        (criticalTime (M N) N * (1 + x / (N : ℝ) * (1 + criticalTime (M N) N))) N (M N))
        atTop (𝓝 (poissonMeasure (Real.exp x).toNNReal).toProbabilityMeasure) := by
  obtain ⟨hM, hlog⟩ := tendsto_two_pow_and_log_div
  have hb : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hcrit, hpois⟩ := tendsto_responseCountProbMeasure_poisson_critical_exp hM hb hlog 0
  exact ⟨fun N ↦ 2 ^ N, Real.log 2, 0, hM, hb, hlog, hcrit, hpois⟩

end Papers.arxiv_2405_10580
