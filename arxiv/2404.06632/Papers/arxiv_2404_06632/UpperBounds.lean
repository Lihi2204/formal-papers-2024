

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v2, https://arxiv.org/abs/2404.06632v2, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06632.GammaBounds
public import Papers.arxiv_2404_06632.UnbalancedBinary

/-!
# Upper Bounds on Relative Entropy Between Sampling Without and With Replacement

This module formalizes Section 2, Theorem 1.1, Remark 2, Proposition 1.2, and the supporting
appendix lemmas of Oliver Johnson, Lampros Gavalakis, and Ioannis Kontoyiannis, *Relative entropy
bounds for sampling with and without replacement* (arXiv:2404.06632v2), polymorphic over any finite
colour alphabet `ι` (`[Fintype ι]`).

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `samplingRelEntropy_eq_gammaFallLog_sub_sum`, `samplingRelEntropy_eq_split`: falling-Gamma
  expectation decomposition of `samplingRelEntropy` and its mean-centered split.
* `stirlingFallApprox_sub_sum_eq`, `gammaFallLog_sub_sum_le`: Stirling approximation cancellation
  identity and upper bound on the mean-evaluated falling-Gamma difference.
* `neg_integral_gammaFallLog_add_le`, `le_sum_mul_sub_mul_sub_two_mul`,
  `sum_mul_sub_mul_sub_two_mul_nonneg`, `sum_hypergeomCenteredMoment_three_nonneg`,
  `sum_polygamma_two_mul_centeredMoment_three_nonpos`, `sum_neg_integral_gammaFallLog_add_le`:
  cubic Taylor bound, elementary cubic-sum minimization, third-moment nonnegativity, tetragamma sum
  bound, and aggregate fluctuation upper bound.
* `samplingRelEntropy_le_main`, `samplingRelEntropy_le_main_invCountSum`,
  `tendsto_samplingRelEntropy_mainBound`, `eventually_samplingRelEntropy_le_asymptotic_add`: main
  count-dependent upper bound on `samplingRelEntropy` and its balanced asymptotic recovery.
* `neg_integral_gammaFallLog_le_of_three_le`, `neg_integral_gammaFallLog_one_eq_zero`,
  `hypergeometricMeasure_real_two_two`, `neg_integral_gammaFallLog_two_eq`,
  `neg_integral_gammaFallLog_le_smallCountBracket`,
  `neg_integral_gammaFallLog_eq_smallCountBracket1_of_le_two`: Newton forward-difference
  expectation bound and small-count consistency identities.
* `gammaFallLog_sub_sub_le`, `neg_integral_gammaFallLog_add_le_alt`,
  `samplingRelEntropy_fin_two_eq_split`, `samplingRelEntropy_fin_two_le_alt`,
  `samplingRelEntropy_fin_two_le_alt_of_three_le`, `samplingRelEntropy_fin_two_le_alt_two`: binary
  alternative upper bound for small category counts (guarded general form, raw-logarithm form for
  `3 ≤ ℓ`, and the `n = 2` boundary case).
* `samplingRelEntropy_fin_two_ten_four_witness`,
  `samplingRelEntropy_fin_two_hundred_thirty_one_witness`,
  `samplingRelEntropy_fin_two_hundred_thirty_three_witness`: concrete non-vacuity and Stam-beating
  comparison witnesses.

## Source correspondence

`main.tex`:
* Equations (29)–(30): `samplingRelEntropy_eq_gammaFallLog_sub_sum`, `samplingRelEntropy_eq_split`.
* Lemma 2.4: `stirlingFallApprox_sub_sum_eq`, `gammaFallLog_sub_sum_le`.
* Lemma A.2: `neg_integral_gammaFallLog_add_le`.
* Lemma 2.5: `le_sum_mul_sub_mul_sub_two_mul`, `sum_mul_sub_mul_sub_two_mul_nonneg`,
  `sum_hypergeomCenteredMoment_three_nonneg`, `sum_polygamma_two_mul_centeredMoment_three_nonpos`,
  `sum_neg_integral_gammaFallLog_add_le`.
* Theorem 1.1 (Equation (11)) and Remark 2: `samplingRelEntropy_le_main`,
  `samplingRelEntropy_le_main_invCountSum`, `tendsto_samplingRelEntropy_mainBound`,
  `eventually_samplingRelEntropy_le_asymptotic_add`.
* Lemma A.4 (Equation (39)) and Remark A.5: `neg_integral_gammaFallLog_le_of_three_le`,
  `neg_integral_gammaFallLog_one_eq_zero`, `hypergeometricMeasure_real_two_two`,
  `neg_integral_gammaFallLog_two_eq`, `neg_integral_gammaFallLog_le_smallCountBracket`,
  `neg_integral_gammaFallLog_eq_smallCountBracket1_of_le_two`.
* Proposition 1.2 and Figure 1: `gammaFallLog_sub_sub_le`, `neg_integral_gammaFallLog_add_le_alt`,
  `samplingRelEntropy_fin_two_eq_split`, `samplingRelEntropy_fin_two_le_alt`,
  `samplingRelEntropy_fin_two_le_alt_of_three_le`, `samplingRelEntropy_fin_two_le_alt_two`, and the
  three comparison witnesses.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2404_06632

/-! ### 1. Relative Entropy Decomposition -/

private lemma log_ratio_multivariateHypergeometric_urnWithReplacement {ι : Type*} [Fintype ι]
    {ℓ s : ι → ℕ} {n k : ℕ} (hn : 1 ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i)
    (hs : ∑ i, s i = k) (hle : ∀ i, s i ≤ ℓ i) :
    Real.log ((multivariateHypergeometricMeasure ℓ k).real {s} /
        (urnWithReplacementMeasure ℓ k).real {s}) =
      gammaFallLog n k - ∑ i : ι, gammaFallLog (ℓ i) (s i) := by
  have hkn : k ≤ n := hs ▸ hℓ ▸ Finset.sum_le_sum fun i _ ↦ hle i
  have hpos_ℓ : 0 < ∑ i, ℓ i := by omega
  rw [multivariateHypergeometricMeasure_real_singleton_eq_multinomial hℓ hs hle,
    urnWithReplacementMeasure_real_singleton hpos_ℓ, ite_eq_left hs]
  have hsum_r : (∑ j : ι, (ℓ j : ℝ)) = n := mod_cast hℓ
  simp_rw [hsum_r]
  have hmn_s : (0 : ℝ) < Nat.multinomial Finset.univ s := mod_cast Nat.multinomial_pos _ _
  have hspec_l : (∏ i : ι, ((ℓ i).factorial : ℝ)) * (Nat.multinomial Finset.univ ℓ : ℝ) =
      (n.factorial : ℝ) := mod_cast (hℓ ▸ Nat.multinomial_spec Finset.univ ℓ)
  have hsub_sum : ∑ i : ι, (ℓ - s) i = n - k := by
    simp only [Pi.sub_apply]; rw [Finset.sum_tsub_distrib _ fun i _ ↦ hle i, hℓ, hs]
  have hspec_ls : (∏ i : ι, (((ℓ i - s i).factorial : ℕ) : ℝ)) *
      (Nat.multinomial Finset.univ (ℓ - s) : ℝ) = ((n - k).factorial : ℝ) :=
    mod_cast (hsub_sum ▸ Nat.multinomial_spec Finset.univ (ℓ - s))
  have hprod_div : ∏ i : ι, ((ℓ i : ℝ) / n) ^ s i = (∏ i : ι, (ℓ i : ℝ) ^ s i) / (n : ℝ) ^ k := by
    simp_rw [div_pow]; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hs]
  have hpf_l : (0 : ℝ) < ∏ i : ι, ((ℓ i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ mod_cast Nat.factorial_pos (ℓ i)
  have hpf_ls : (0 : ℝ) < ∏ i : ι, (((ℓ i - s i).factorial : ℕ) : ℝ) :=
    Finset.prod_pos fun i _ ↦ mod_cast Nat.factorial_pos (ℓ i - s i)
  have hpow_l : (0 : ℝ) < ∏ i : ι, (ℓ i : ℝ) ^ s i :=
    Finset.prod_pos fun i _ ↦ pow_pos (mod_cast hℓ_pos i) (s i)
  have hn_pos : (0 : ℝ) < n := mod_cast hn
  have hnk_fac : (0 : ℝ) < (n - k).factorial := mod_cast Nat.factorial_pos (n - k)
  have hn_fac : (0 : ℝ) < n.factorial := mod_cast Nat.factorial_pos n
  have hfac_i (i : ι) :
      0 < (ℓ i : ℝ) ^ s i * ((ℓ i - s i).factorial : ℝ) / ((ℓ i).factorial : ℝ) :=
    div_pos (mul_pos (pow_pos (mod_cast hℓ_pos i) (s i)) (mod_cast Nat.factorial_pos (ℓ i - s i)))
      (mod_cast Nat.factorial_pos (ℓ i))
  have hratio : ((Nat.multinomial Finset.univ s : ℝ) *
      (Nat.multinomial Finset.univ (ℓ - s) : ℝ) / (Nat.multinomial Finset.univ ℓ : ℝ)) /
      ((Nat.multinomial Finset.univ s : ℝ) * ∏ i : ι, ((ℓ i : ℝ) / n) ^ s i) =
      ((n : ℝ) ^ k * ((n - k).factorial : ℝ) / (n.factorial : ℝ)) /
        ∏ i : ι, ((ℓ i : ℝ) ^ s i * ((ℓ i - s i).factorial : ℝ) / ((ℓ i).factorial : ℝ)) := by
    have h1 : (Nat.multinomial Finset.univ (ℓ - s) : ℝ) =
        ((n - k).factorial : ℝ) / ∏ i : ι, (((ℓ i - s i).factorial : ℕ) : ℝ) :=
      eq_div_of_mul_eq hpf_ls.ne' (by linarith)
    have h2 : (Nat.multinomial Finset.univ ℓ : ℝ) =
        (n.factorial : ℝ) / ∏ i : ι, ((ℓ i).factorial : ℝ) :=
      eq_div_of_mul_eq hpf_l.ne' (by linarith)
    rw [hprod_div, Finset.prod_div_distrib, Finset.prod_mul_distrib, h1, h2]
    field_simp [hmn_s.ne', hpf_ls.ne', hpf_l.ne', hpow_l.ne', (pow_pos hn_pos k).ne', hn_fac.ne']
  rw [hratio, Real.log_div (by positivity) (Finset.prod_pos fun i _ ↦ hfac_i i).ne',
    Real.log_prod fun i _ ↦ (hfac_i i).ne', gammaFallLog_natCast_eq_log_factorial hn hkn]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
    (gammaFallLog_natCast_eq_log_factorial (hℓ_pos i) (hle i)).symm)

/-- Falling-Gamma expectation decomposition of `samplingRelEntropy ℓ k` for `1 ≤ n`, `k ≤ n`,
`∑ i, ℓ i = n`, and positive category counts `1 ≤ ℓ i`. -/
theorem samplingRelEntropy_eq_gammaFallLog_sub_sum {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    samplingRelEntropy ℓ k =
      gammaFallLog n k -
        ∑ i : ι, ∫ s : ℕ, gammaFallLog (ℓ i) s ∂hypergeometricMeasure n (ℓ i) k := by
  classical
  set H := multivariateHypergeometricMeasure ℓ k
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure ℓ (hℓ ▸ hk)
  rw [samplingRelEntropy_eq_sum (hℓ ▸ hk)]
  have hsum_int : ∑ s ∈ Finset.piAntidiag Finset.univ k,
        H.real {s} * Real.log (H.real {s} / (urnWithReplacementMeasure ℓ k).real {s}) =
      ∫ s : ι → ℕ, (gammaFallLog n k - ∑ i : ι, gammaFallLog (ℓ i) (s i)) ∂H := by
    rw [integral_multivariateHypergeometricMeasure]
    refine Finset.sum_congr (by ext x; simp [Finset.mem_piAntidiag]) fun s hs ↦ ?_
    have hs_sum : ∑ i, s i = k := (Finset.mem_piAntidiag.mp hs).1
    have hHs_eq : (multivariateHypergeometricWeight ℓ s).toReal = H.real {s} := by
      simp [H, measureReal_def, hs_sum]
    rw [smul_eq_mul, hHs_eq]
    by_cases hle : ∀ i, s i ≤ ℓ i
    · rw [log_ratio_multivariateHypergeometric_urnWithReplacement hn hℓ hℓ_pos hs_sum hle]
    · push Not at hle; obtain ⟨i, hi⟩ := hle
      have hH0 : H.real {s} = 0 := by
        rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_left hs_sum,
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi]), zero_div]
      simp [hH0]
  rw [hsum_int,
    integral_sub (integrable_const _) (integrable_multivariateHypergeometricMeasure _ _ _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_multivariateHypergeometricMeasure _ _ _]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmarg := hℓ ▸ map_eval_multivariateHypergeometricMeasure ℓ k i
  rw [← hmarg, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]

/-- Mean-centered split of `samplingRelEntropy ℓ k` into a deterministic falling-Gamma sum and a
sum of centered expectation discrepancies for `1 ≤ n`, `k ≤ n`, `∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem samplingRelEntropy_eq_split {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    samplingRelEntropy ℓ k =
      (gammaFallLog n k - ∑ i : ι, gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n)) +
        ∑ i : ι, (-(∫ s : ℕ, gammaFallLog (ℓ i) s ∂hypergeometricMeasure n (ℓ i) k) +
          gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n)) := by
  rw [samplingRelEntropy_eq_gammaFallLog_sub_sum hn hk hℓ hℓ_pos, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-! ### 2. Stirling Sum Identity and Mean-Evaluated Falling-Gamma Bound -/

/-- Exact cancellation identity for
`stirlingFallApprox n k - ∑ i, stirlingFallApprox (ℓ i) (ℓ i * k / n)` when `k < n`,
`∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem stirlingFallApprox_sub_sum_eq {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hk : k < n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    stirlingFallApprox n k - ∑ i : ι, stirlingFallApprox (ℓ i) ((ℓ i : ℝ) * k / n) =
      ((Fintype.card ι : ℝ) - 1) / 2 * log ((n : ℝ) / ((n : ℝ) - k)) +
        (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) * (1 - ∑ i : ι, (n : ℝ) / (ℓ i : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (mod_cast hk)
  have hsum_r : ∑ i : ι, (ℓ i : ℝ) = n := mod_cast hℓ
  have hterm (i : ι) :
      stirlingFallApprox (ℓ i) ((ℓ i : ℝ) * k / n) =
        ((ℓ i : ℝ) * ((n : ℝ) - k) / n + 1 / 2) * log (((n : ℝ) - k) / n) +
          (ℓ i : ℝ) * k / n + (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) * ((n : ℝ) / (ℓ i : ℝ)) := by
    have hli_pos : (0 : ℝ) < ℓ i := mod_cast hℓ_pos i
    have hsub : (ℓ i : ℝ) - (ℓ i : ℝ) * k / n = (ℓ i : ℝ) * ((n : ℝ) - k) / n := by
      field_simp [hn_pos.ne']
    have hdiv : ((ℓ i : ℝ) - (ℓ i : ℝ) * k / n) / (ℓ i : ℝ) = ((n : ℝ) - k) / n := by
      rw [hsub]; field_simp [hn_pos.ne', hli_pos.ne']
    rw [stirlingFallApprox_def, hdiv, hsub]
    field_simp [hn_pos.ne', hnk_pos.ne', hli_pos.ne']; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hsum_r, stirlingFallApprox_def]
  have hlog : log (((n : ℝ) - k) / n) = -log ((n : ℝ) / ((n : ℝ) - k)) := by
    rw [log_div hnk_pos.ne' hn_pos.ne', log_div hn_pos.ne' hnk_pos.ne']; ring
  rw [hlog]; field_simp [hn_pos.ne', hnk_pos.ne']; ring

/-- Upper bound on the deterministic falling-Gamma difference
`gammaFallLog n k - ∑ i, gammaFallLog (ℓ i) (ℓ i * k / n)` for `k < n`, `∑ i, ℓ i = n`, and
`1 ≤ ℓ i`. -/
theorem gammaFallLog_sub_sum_le {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hk : k < n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    gammaFallLog n k - ∑ i : ι, gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n) ≤
      ((Fintype.card ι : ℝ) - 1) / 2 * log ((n : ℝ) / ((n : ℝ) - k)) +
        (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) * (1 - ∑ i : ι, (n : ℝ) / (ℓ i : ℝ)) +
        (1 / 360) * ((n : ℝ) ^ 3 / ((n : ℝ) - k) ^ 3 - 1) * ∑ i : ι, 1 / (ℓ i : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (mod_cast hk)
  have hup : gammaFallLog n k ≤ stirlingFallApprox n k :=
    gammaFallLog_le_stirlingFallApprox (Nat.cast_nonneg k) (mod_cast hk)
  have hlow (i : ι) :
      stirlingFallApprox (ℓ i) ((ℓ i : ℝ) * k / n) - stirlingFallError (ℓ i) ((ℓ i : ℝ) * k / n) ≤
        gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n) := by
    have hli_pos : (0 : ℝ) < ℓ i := mod_cast hℓ_pos i
    refine stirlingFallApprox_sub_error_le_gammaFallLog (by positivity) ?_
    rw [div_lt_iff₀ hn_pos]; nlinarith [show (k : ℝ) < n from mod_cast hk]
  have herr_sum : ∑ i : ι, stirlingFallError (ℓ i) ((ℓ i : ℝ) * k / n) =
      (1 / 360) * ((n : ℝ) ^ 3 / ((n : ℝ) - k) ^ 3 - 1) * ∑ i : ι, 1 / (ℓ i : ℝ) ^ 3 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hli_pos : (0 : ℝ) < ℓ i := mod_cast hℓ_pos i
    rw [stirlingFallError_def, show (ℓ i : ℝ) - (ℓ i : ℝ) * k / n = (ℓ i : ℝ) * ((n : ℝ) - k) / n
      by field_simp [hn_pos.ne']]
    field_simp [hn_pos.ne', hnk_pos.ne', hli_pos.ne']
  have hsum_low : ∑ i : ι, (stirlingFallApprox (ℓ i) ((ℓ i : ℝ) * k / n) -
        stirlingFallError (ℓ i) ((ℓ i : ℝ) * k / n)) ≤
      ∑ i : ι, gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n) :=
    Finset.sum_le_sum fun i _ ↦ hlow i
  rw [Finset.sum_sub_distrib, herr_sum] at hsum_low
  linarith [stirlingFallApprox_sub_sum_eq hk hℓ hℓ_pos]

/-! ### 3. Cubic Taylor Bound, Cubic Sum Minimization, and Fluctuation Upper Bound -/

private lemma integral_mono_hypergeometricMeasure {N K n : ℕ} (hK : K ≤ N) {f g : ℕ → ℝ}
    (hfg : ∀ s ≤ K, f s ≤ g s) :
    ∫ s : ℕ, f s ∂hypergeometricMeasure N K n ≤ ∫ s : ℕ, g s ∂hypergeometricMeasure N K n := by
  rw [integral_hypergeometricMeasure f hK, integral_hypergeometricMeasure g hK]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hw : hypergeometricWeight N K n s = 0
  · simp [hw]
  · simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hfg s ((hypergeometricWeight_ne_zero_iff N K n s).mp hw).1)
      ENNReal.toReal_nonneg

private lemma hypergeomCenteredMoment_zero_sample {N K r : ℕ} (hK : K ≤ N) (hr : 1 ≤ r) :
    hypergeomCenteredMoment N K 0 r = 0 := by
  rw [hypergeomCenteredMoment_def, hypergeometricMeasure_zero_sample hK, integral_dirac]
  simp [zero_pow (by omega : r ≠ 0)]

/-- Cubic Taylor upper bound on the centered falling-Gamma expectation discrepancy
`-(∫ s, gammaFallLog l s ∂H(n, l, k)) + gammaFallLog l (l * k / n)` for `k ≤ n` and
`1 ≤ l ≤ n`. -/
theorem neg_integral_gammaFallLog_add_le {n l k : ℕ}
    (hk : k ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    -(∫ s : ℕ, gammaFallLog l s ∂hypergeometricMeasure n l k) +
        gammaFallLog l ((l : ℝ) * k / n) ≤
      -Real.polygamma 1 ((l : ℝ) * (1 - (k : ℝ) / n) + 1) * (hypergeomCenteredMoment n l k 2 / 2) +
        Real.polygamma 2 ((l : ℝ) * (1 - (k : ℝ) / n) + 1) *
          (hypergeomCenteredMoment n l k 3 / 6) := by
  have hn1 : 1 ≤ n := hl1.trans hln
  have hn_pos : (0 : ℝ) < n := mod_cast hn1
  have hl_pos : (0 : ℝ) < l := mod_cast hl1
  have hkn_le : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (mod_cast hk)
  let _ := isProbabilityMeasure_hypergeometricMeasure hln hk
  set μ_val : ℝ := (l : ℝ) * k / n
  set v : ℝ := (l : ℝ) * (1 - (k : ℝ) / n) + 1
  have hv_eq : v = (l : ℝ) - μ_val + 1 := by
    dsimp only [v, μ_val]; field_simp [hn_pos.ne']
  have hv_pos : 0 < v := by
    have : 0 ≤ (l : ℝ) * (1 - (k : ℝ) / n) := mul_nonneg hl_pos.le (sub_nonneg.mpr hkn_le)
    linarith
  have hμ_le : μ_val ≤ l := by
    dsimp only [μ_val]; rw [div_le_iff₀ hn_pos]
    nlinarith [show (k : ℝ) ≤ n from mod_cast hk]
  have hpt (s : ℕ) (hs : s ≤ l) :
      -gammaFallLog l s + gammaFallLog l μ_val ≤
        (Real.digamma v - Real.log l) * ((s : ℝ) - μ_val) -
          Real.polygamma 1 v * ((s : ℝ) - μ_val) ^ 2 / 2 +
          Real.polygamma 2 v * ((s : ℝ) - μ_val) ^ 3 / 6 := by
    have hu_pos : 0 < (l : ℝ) - s + 1 := by
      have : (s : ℝ) ≤ l := mod_cast hs; linarith
    have hcub := neg_log_Gamma_add_log_Gamma_le_cubic hu_pos hv_pos
    have hdiff : ((l : ℝ) - s + 1) - v = -((s : ℝ) - μ_val) := by rw [hv_eq]; ring
    rw [gammaFallLog_eq_mul_log_add_log_Gamma_sub hl_pos (mod_cast hs),
      gammaFallLog_eq_mul_log_add_log_Gamma_sub hl_pos hμ_le, ← hv_eq]
    rw [hdiff] at hcub; linarith
  have hint_le := integral_mono_hypergeometricMeasure (n := k) hln hpt
  have hi (f : ℕ → ℝ) := integrable_hypergeometricMeasure f n l k
  have hlhs : ∫ s : ℕ, (-gammaFallLog l s + gammaFallLog l μ_val)
        ∂hypergeometricMeasure n l k =
      -(∫ s : ℕ, gammaFallLog l s ∂hypergeometricMeasure n l k) +
        gammaFallLog l μ_val := by
    rw [integral_add (hi fun s ↦ -gammaFallLog l s) (integrable_const _), integral_neg,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hrhs : ∫ s : ℕ, ((Real.digamma v - Real.log l) * ((s : ℝ) - μ_val) -
        Real.polygamma 1 v * ((s : ℝ) - μ_val) ^ 2 / 2 +
        Real.polygamma 2 v * ((s : ℝ) - μ_val) ^ 3 / 6) ∂hypergeometricMeasure n l k =
      (Real.digamma v - Real.log l) * hypergeomCenteredMoment n l k 1 -
        Real.polygamma 1 v * (hypergeomCenteredMoment n l k 2 / 2) +
        Real.polygamma 2 v * (hypergeomCenteredMoment n l k 3 / 6) := by
    have hm_eq (s : ℕ) : (s : ℝ) - μ_val = (s : ℝ) - (k : ℝ) * l / n := by
      dsimp only [μ_val]; ring
    simp_rw [hm_eq]
    rw [integral_add
        (hi fun s ↦ (Real.digamma v - Real.log l) * ((s : ℝ) - (k : ℝ) * l / n) -
          Real.polygamma 1 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 2 / 2)
        (hi fun s ↦ Real.polygamma 2 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 3 / 6),
      integral_sub
        (hi fun s ↦ (Real.digamma v - Real.log l) * ((s : ℝ) - (k : ℝ) * l / n))
        (hi fun s ↦ Real.polygamma 1 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 2 / 2)]
    have h1 : ∫ s : ℕ, (Real.digamma v - Real.log l) * ((s : ℝ) - (k : ℝ) * l / n)
          ∂hypergeometricMeasure n l k =
        (Real.digamma v - Real.log l) * hypergeomCenteredMoment n l k 1 := by
      rw [integral_const_mul, hypergeomCenteredMoment_def]; simp_rw [pow_one]
    have h2 : ∫ s : ℕ, Real.polygamma 1 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 2 / 2
          ∂hypergeometricMeasure n l k =
        Real.polygamma 1 v * (hypergeomCenteredMoment n l k 2 / 2) := by
      rw [show (fun s : ℕ ↦ Real.polygamma 1 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 2 / 2) =
        fun s : ℕ ↦ (Real.polygamma 1 v / 2) * ((s : ℝ) - (k : ℝ) * l / n) ^ 2 by ext s; ring,
        integral_const_mul, ← hypergeomCenteredMoment_def]; ring
    have h3 : ∫ s : ℕ, Real.polygamma 2 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 3 / 6
          ∂hypergeometricMeasure n l k =
        Real.polygamma 2 v * (hypergeomCenteredMoment n l k 3 / 6) := by
      rw [show (fun s : ℕ ↦ Real.polygamma 2 v * ((s : ℝ) - (k : ℝ) * l / n) ^ 3 / 6) =
        fun s : ℕ ↦ (Real.polygamma 2 v / 6) * ((s : ℝ) - (k : ℝ) * l / n) ^ 3 by ext s; ring,
        integral_const_mul, ← hypergeomCenteredMoment_def]; ring
    rw [h1, h2, h3]
  rw [hlhs, hrhs, hypergeomCenteredMoment_one hn1 hk hln, mul_zero, zero_sub] at hint_le
  simpa [neg_mul] using hint_le

private lemma cubic_sum_step_diff (n a b : ℝ) :
    (a * (n - a) * (n - 2 * a) + b * (n - b) * (n - 2 * b)) -
      (1 * (n - 1) * (n - 2 * 1) + (a + b - 1) * (n - (a + b - 1)) * (n - 2 * (a + b - 1))) =
      6 * (n - a - b) * (a - 1) * (b - 1) := by ring

/-- Exact lower bound on the cubic sum `∑ i, ℓ i * (n - ℓ i) * (n - 2 * ℓ i)` achieved at the
maximally unbalanced partition `(1, ..., 1, n - c + 1)`, for `2 ≤ Fintype.card ι`, `∑ i, ℓ i = n`,
and `1 ≤ ℓ i`. -/
theorem le_sum_mul_sub_mul_sub_two_mul {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) *
        (3 * (n : ℝ) - 2 * Fintype.card ι) ≤
      ∑ i : ι, (ℓ i : ℝ) * ((n : ℝ) - ℓ i) * ((n : ℝ) - 2 * ℓ i) := by
  classical
  let f : ℝ → ℝ := fun x ↦ x * ((n : ℝ) - x) * ((n : ℝ) - 2 * x)
  suffices ∀ m : ℕ, ∀ g : ι → ℕ, (Finset.univ.filter fun i : ι ↦ 1 < g i).card = m →
      ∑ i, g i = n → (∀ i, 1 ≤ g i) →
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) *
          (3 * (n : ℝ) - 2 * Fintype.card ι) ≤ ∑ i : ι, f (g i) from
    this _ ℓ rfl hℓ hℓ_pos
  intro m
  induction m with
  | zero =>
    intro g hm hg hg_pos
    have h1 : ∀ i, g i = 1 := fun i ↦ by
      have hnot : i ∉ Finset.univ.filter fun r : ι ↦ 1 < g r := by
        rw [Finset.card_eq_zero.mp hm]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have := hg_pos i; omega
    have hnc : n = Fintype.card ι := by
      rw [← hg, Finset.sum_congr rfl fun i _ ↦ h1 i]; simp
    simp_rw [h1, Nat.cast_one, f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hnc]
    have : ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2) *
        (3 * (Fintype.card ι : ℝ) - 2 * (Fintype.card ι : ℝ)) =
        (Fintype.card ι : ℝ) * (1 * ((Fintype.card ι : ℝ) - 1) *
          ((Fintype.card ι : ℝ) - 2 * 1)) := by ring
    linarith
  | succ m ih =>
    intro g hm hg hg_pos
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hm
      have hother : ∀ i, i ≠ i₀ → g i = 1 := fun i hne ↦ by
        have hnot : i ∉ Finset.univ.filter fun r : ι ↦ 1 < g r := by rw [hi₀]; simp [hne]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have := hg_pos i; omega
      have hcn : Fintype.card ι ≤ n := by
        calc Fintype.card ι = ∑ _ : ι, 1 := by simp
          _ ≤ ∑ i, g i := Finset.sum_le_sum fun i _ ↦ hg_pos i
          _ = n := hg
      have hgi₀ : (g i₀ : ℝ) = (n : ℝ) - (Fintype.card ι : ℝ) + 1 := by
        have hsum := hg ▸ Finset.add_sum_erase Finset.univ g (Finset.mem_univ i₀)
        rw [Finset.sum_congr rfl fun i hi ↦ hother i (Finset.mem_erase.mp hi).1,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          smul_eq_mul, mul_one] at hsum
        have hsum_r : (g i₀ : ℝ) + ((Fintype.card ι - 1 : ℕ) : ℝ) = n := mod_cast hsum
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one] at hsum_r; linarith
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ f (g i)) (Finset.mem_univ i₀),
        Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one, hgi₀]
      dsimp only [f]
      exact le_of_eq (by ring)
    · have hgt1 : 1 < (Finset.univ.filter fun i : ι ↦ 1 < g i).card := by omega
      obtain ⟨i, hi_mem, j, hj_mem, hij⟩ := Finset.one_lt_card.mp hgt1
      have hgi : 1 < g i := (Finset.mem_filter.mp hi_mem).2
      have hgj : 1 < g j := (Finset.mem_filter.mp hj_mem).2
      let g' : ι → ℕ := Function.update (Function.update g i 1) j (g i + g j - 1)
      have hg'i : g' i = 1 := by simp [g', hij]
      have hg'j : g' j = g i + g j - 1 := by simp [g']
      have hg'other : ∀ r, r ≠ i → r ≠ j → g' r = g r := fun r hri hrj ↦ by simp [g', hri, hrj]
      have hg'_pos : ∀ r, 1 ≤ g' r := fun r ↦ by
        by_cases hrj : r = j
        · rw [hrj, hg'j]; omega
        · by_cases hri : r = i
          · rw [hri, hg'i]
          · rw [hg'other r hri hrj]; exact hg_pos r
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hsum_pair (φ : ℕ → ℝ) :
          ∑ r : ι, φ (g r) - ∑ r : ι, φ (g' r) =
            (φ (g i) + φ (g j)) - (φ 1 + φ (g i + g j - 1)) := by
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ φ (g r)) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun r ↦ φ (g r)) hj_er,
          ← Finset.add_sum_erase Finset.univ (fun r ↦ φ (g' r)) (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) (fun r ↦ φ (g' r)) hj_er, hg'i, hg'j]
        have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, φ (g r) =
            ∑ r ∈ (Finset.univ.erase i).erase j, φ (g' r) := Finset.sum_congr rfl fun r hr ↦ by
          obtain ⟨hrj, hri⟩ := Finset.mem_erase.mp hr
          rw [hg'other r (Finset.mem_erase.mp hri).1 hrj]
        linarith
      have hg'_sum : ∑ r, g' r = n := by
        have hs := hsum_pair (fun x ↦ (x : ℝ))
        rw [Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ g i + g j), Nat.cast_add, Nat.cast_one] at hs
        have hgr : (∑ r : ι, (g r : ℝ)) = n := mod_cast hg
        have heq : (∑ r : ι, (g' r : ℝ)) = n := by linarith
        exact_mod_cast heq
      have hfilt : (Finset.univ.filter fun r : ι ↦ 1 < g' r) =
          (Finset.univ.filter fun r : ι ↦ 1 < g r).erase i := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hri : r = i
        · subst hri; simp [hg'i]
        · by_cases hrj : r = j
          · subst hrj; simp [hg'j, hij.symm]; omega
          · simp [hri, hg'other r hri hrj]
      have hcard' : (Finset.univ.filter fun r : ι ↦ 1 < g' r).card = m := by
        rw [hfilt, Finset.card_erase_of_mem hi_mem, hm, Nat.add_sub_cancel]
      have hle_n : g i + g j ≤ n := by
        have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        calc g i + g j = ∑ r ∈ ({i, j} : Finset ι), g r := (Finset.sum_pair hij).symm
          _ ≤ ∑ r : ι, g r := Finset.sum_le_sum_of_subset hsub
          _ = n := hg
      have hstep : 0 ≤ ∑ r : ι, f (g r) - ∑ r : ι, f (g' r) := by
        rw [hsum_pair (fun x ↦ f x), Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ g i + g j),
          Nat.cast_add, Nat.cast_one]
        dsimp only [f]; rw [cubic_sum_step_diff]
        have : (g i : ℝ) + g j ≤ n := mod_cast hle_n
        have : (1 : ℝ) ≤ g i := mod_cast hg_pos i
        have : (1 : ℝ) ≤ g j := mod_cast hg_pos j
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
          (by linarith)
      linarith [ih g' hcard' hg'_sum hg'_pos]

private lemma card_le_of_sum_eq {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n : ℕ}
    (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) : Fintype.card ι ≤ n := by
  simpa [hℓ] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hℓ_pos i

/-- Nonnegativity of `∑ i, ℓ i * (n - ℓ i) * (n - 2 * ℓ i)` for `2 ≤ Fintype.card ι`,
`∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem sum_mul_sub_mul_sub_two_mul_nonneg {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    0 ≤ ∑ i : ι, (ℓ i : ℝ) * ((n : ℝ) - ℓ i) * ((n : ℝ) - 2 * ℓ i) := by
  have hcn : (Fintype.card ι : ℝ) ≤ n := mod_cast card_le_of_sum_eq hℓ hℓ_pos
  have hc2 : (2 : ℝ) ≤ Fintype.card ι := mod_cast hc
  exact (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)).trans
    (le_sum_mul_sub_mul_sub_two_mul hc hℓ hℓ_pos)

/-- Nonnegativity of the sum of third centered hypergeometric moments across all categories for
`2 ≤ Fintype.card ι`, `2 * k ≤ n`, `∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem sum_hypergeomCenteredMoment_three_nonneg {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hk2 : 2 * k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    0 ≤ ∑ i : ι, hypergeomCenteredMoment n (ℓ i) k 3 := by
  have hn2 : 2 ≤ n := hc.trans (card_le_of_sum_eq hℓ hℓ_pos)
  have hli_le (i : ι) : ℓ i ≤ n :=
    hℓ ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ℓ j)) (Finset.mem_univ i)
  rcases Nat.eq_or_lt_of_le hn2 with rfl | hn3
  · have hk_le : k ≤ 1 := by omega
    interval_cases k
    · exact le_of_eq (Finset.sum_eq_zero fun i _ ↦
        hypergeomCenteredMoment_zero_sample (hli_le i) (by omega)).symm
    · exact le_of_eq (Finset.sum_eq_zero fun i _ ↦
        hypergeomCenteredMoment_two_three (hli_le i)).symm
  · have hsum : ∑ i : ι, hypergeomCenteredMoment n (ℓ i) k 3 =
        ((k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) /
          ((n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
        ∑ i : ι, (ℓ i : ℝ) * ((n : ℝ) - ℓ i) * ((n : ℝ) - 2 * ℓ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hypergeomCenteredMoment_three hn3 (by omega) (hli_le i)]; ring
    rw [hsum]
    have hn3_r : (3 : ℝ) ≤ n := mod_cast hn3
    have hk2_r : 2 * (k : ℝ) ≤ n := mod_cast hk2
    have hfac : 0 ≤ (k : ℝ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) /
        ((n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (by linarith))
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
    exact mul_nonneg hfac (sum_mul_sub_mul_sub_two_mul_nonneg hc hℓ hℓ_pos)

/-- Nonpositivity of the tetragamma-weighted third centered moment sum for `2 ≤ Fintype.card ι`,
`2 * k ≤ n`, `∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem sum_polygamma_two_mul_centeredMoment_three_nonpos {ι : Type*} [Fintype ι] {ℓ : ι → ℕ}
    {n k : ℕ} (hc : 2 ≤ Fintype.card ι) (hk2 : 2 * k ≤ n) (hℓ : ∑ i, ℓ i = n)
    (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    ∑ i : ι, Real.polygamma 2 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
        hypergeomCenteredMoment n (ℓ i) k 3 ≤ 0 := by
  have hn2 : 2 ≤ n := hc.trans (card_le_of_sum_eq hℓ hℓ_pos)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ ℓ hne
  have hli_le (i : ι) : ℓ i ≤ n :=
    hℓ ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ℓ j)) (Finset.mem_univ i)
  have h1kn : 0 ≤ 1 - (k : ℝ) / n := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (by omega : k ≤ n)
  have hx_pos (i : ι) : 0 < (ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (ℓ i)) h1kn]
  have hM3_nonneg (i : ι) (hi : i ≠ i₀) : 0 ≤ hypergeomCenteredMoment n (ℓ i) k 3 := by
    classical
    have h2li : 2 * ℓ i ≤ n := by
      have hpair : ℓ i + ℓ i₀ ≤ n := by
        calc ℓ i + ℓ i₀ = ∑ r ∈ ({i, i₀} : Finset ι), ℓ r := (Finset.sum_pair hi).symm
          _ ≤ ∑ r : ι, ℓ r := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = n := hℓ
      have hmax := hi₀_max i (Finset.mem_univ i); omega
    rcases Nat.eq_or_lt_of_le hn2 with rfl | hn3
    · have hk_le : k ≤ 1 := by omega
      interval_cases k
      · exact le_of_eq (hypergeomCenteredMoment_zero_sample (hli_le i) (by omega)).symm
      · exact le_of_eq (hypergeomCenteredMoment_two_three (hli_le i)).symm
    · rw [hypergeomCenteredMoment_three hn3 (by omega) (hli_le i)]
      have : (3 : ℝ) ≤ n := mod_cast hn3
      have : 2 * (k : ℝ) ≤ n := mod_cast hk2
      have : 2 * (ℓ i : ℝ) ≤ n := mod_cast h2li
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg k) (Nat.cast_nonneg _)) (by linarith)) (by linarith)) (by linarith))
        (by linarith)) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
  have hle_i₀ :
      ∑ i : ι, Real.polygamma 2 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
          hypergeomCenteredMoment n (ℓ i) k 3 ≤
        ∑ i : ι, Real.polygamma 2 ((ℓ i₀ : ℝ) * (1 - (k : ℝ) / n) + 1) *
          hypergeomCenteredMoment n (ℓ i) k 3 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · rw [hi]
    · have hmax : (ℓ i : ℝ) ≤ ℓ i₀ := mod_cast hi₀_max i (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_right (strictMonoOn_polygamma_two_Ioi.monotoneOn (hx_pos i)
        (hx_pos i₀) (by nlinarith)) (hM3_nonneg i hi)
  rw [← Finset.mul_sum] at hle_i₀
  exact hle_i₀.trans (mul_nonpos_of_nonpos_of_nonneg
    (polygamma_two_neg (hx_pos i₀)).le
    (sum_hypergeomCenteredMoment_three_nonneg hc hk2 hℓ hℓ_pos))

/-- Upper bound on the aggregate fluctuation sum
`∑ i, (-(∫ s, gammaFallLog (ℓ i) s ∂H(n, ℓ i, k)) + gammaFallLog (ℓ i) (ℓ i * k / n))`
for `2 ≤ Fintype.card ι`, `2 * k ≤ n`, `∑ i, ℓ i = n`, and `1 ≤ ℓ i`. -/
theorem sum_neg_integral_gammaFallLog_add_le {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hk2 : 2 * k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    ∑ i : ι, (-(∫ s : ℕ, gammaFallLog (ℓ i) s ∂hypergeometricMeasure n (ℓ i) k) +
        gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n)) ≤
      -((k : ℝ) * ((Fintype.card ι : ℝ) - 1) / (2 * ((n : ℝ) - 1))) +
        (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) * ∑ i : ι, ((n : ℝ) / (ℓ i : ℝ) - 1) := by
  have hn2 : 2 ≤ n := hc.trans (card_le_of_sum_eq hℓ hℓ_pos)
  have hli_le (i : ι) : ℓ i ≤ n :=
    hℓ ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ℓ j)) (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := mod_cast hn2; linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := mod_cast (by omega : k < n); linarith
  have h1kn_pos : 0 < 1 - (k : ℝ) / n := by
    rw [show 1 - (k : ℝ) / n = ((n : ℝ) - k) / n by field_simp [hn_pos.ne']]
    positivity
  have hstep1 :
      ∑ i : ι, (-(∫ s : ℕ, gammaFallLog (ℓ i) s ∂hypergeometricMeasure n (ℓ i) k) +
          gammaFallLog (ℓ i) ((ℓ i : ℝ) * k / n)) ≤
        ∑ i : ι, (-Real.polygamma 1 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
          (hypergeomCenteredMoment n (ℓ i) k 2 / 2)) +
        (1 / 6 : ℝ) * ∑ i : ι, Real.polygamma 2 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
          hypergeomCenteredMoment n (ℓ i) k 3 := by
    calc _ ≤ ∑ i : ι, (-Real.polygamma 1 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
                (hypergeomCenteredMoment n (ℓ i) k 2 / 2) +
              Real.polygamma 2 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
                (hypergeomCenteredMoment n (ℓ i) k 3 / 6)) :=
          Finset.sum_le_sum fun i _ ↦
            neg_integral_gammaFallLog_add_le (by omega) (hℓ_pos i) (hli_le i)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep2 :
      ∑ i : ι, (-Real.polygamma 1 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
          (hypergeomCenteredMoment n (ℓ i) k 2 / 2)) ≤
        -((k : ℝ) * ((Fintype.card ι : ℝ) - 1) / (2 * ((n : ℝ) - 1))) +
          (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) * ∑ i : ι, ((n : ℝ) / (ℓ i : ℝ) - 1) := by
    have hterm (i : ι) :
        -Real.polygamma 1 ((ℓ i : ℝ) * (1 - (k : ℝ) / n) + 1) *
            (hypergeomCenteredMoment n (ℓ i) k 2 / 2) ≤
          -((k : ℝ) * ((n : ℝ) - ℓ i) / (2 * (n : ℝ) * ((n : ℝ) - 1))) +
            (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) * ((n : ℝ) / (ℓ i : ℝ) - 1) := by
      have hli_pos : (0 : ℝ) < ℓ i := mod_cast hℓ_pos i
      have hx_pos : 0 < (ℓ i : ℝ) * (1 - (k : ℝ) / n) := mul_pos hli_pos h1kn_pos
      have hm2_eq := hypergeomCenteredMoment_two hn2 (by omega : k ≤ n) (hli_le i)
      have hm2_nn : 0 ≤ hypergeomCenteredMoment n (ℓ i) k 2 / 2 := by
        rw [hm2_eq]; have : 0 ≤ (n : ℝ) - ℓ i := sub_nonneg.mpr (mod_cast hli_le i); positivity
      have hpg := mul_le_mul_of_nonneg_right (neg_polygamma_one_add_one_le hx_pos) hm2_nn
      refine hpg.trans_eq ?_
      rw [hm2_eq]
      field_simp [hn_pos.ne', hn1_pos.ne', hnk_pos.ne', hli_pos.ne', h1kn_pos.ne']
      ring
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hsum_r : ∑ i : ι, (ℓ i : ℝ) = n := mod_cast hℓ
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_r]
    field_simp [hn_pos.ne', hn1_pos.ne']
  have hstep3 := mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (sum_polygamma_two_mul_centeredMoment_three_nonpos hc hk2 hℓ hℓ_pos)
  linarith

/-! ### 4. Main Upper Bound and Balanced Asymptotic Recovery -/

/-- Count-dependent upper bound on `samplingRelEntropy ℓ k` for `2 ≤ Fintype.card ι`, `2 * k ≤ n`,
`∑ i, ℓ i = n`, and positive category counts `1 ≤ ℓ i`. -/
theorem samplingRelEntropy_le_main {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hk2 : 2 * k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    samplingRelEntropy ℓ k ≤
      ((Fintype.card ι : ℝ) - 1) / 2 *
          (Real.log ((n : ℝ) / ((n : ℝ) - k)) - (k : ℝ) / ((n : ℝ) - 1)) +
        (k : ℝ) * (2 * (n : ℝ) + 1) / (12 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - k)) *
          ∑ i : ι, (n : ℝ) / (ℓ i : ℝ) +
        (1 / 360) * (1 / ((n : ℝ) - k) ^ 3 - 1 / (n : ℝ) ^ 3) *
          ∑ i : ι, (n : ℝ) ^ 3 / (ℓ i : ℝ) ^ 3 := by
  have hn2 : 2 ≤ n :=
    hc.trans (by simpa [hℓ] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hℓ_pos i)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := mod_cast hn2; linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := mod_cast (by omega : k < n); linarith
  have hsplit := samplingRelEntropy_eq_split (n := n) (k := k) (by omega) (by omega) hℓ hℓ_pos
  have h1 := gammaFallLog_sub_sum_le (by omega : k < n) hℓ hℓ_pos
  have h2 := sum_neg_integral_gammaFallLog_add_le hc hk2 hℓ hℓ_pos
  have hsum_sub : ∑ i : ι, ((n : ℝ) / (ℓ i : ℝ) - 1) =
      (∑ i : ι, (n : ℝ) / (ℓ i : ℝ)) - Fintype.card ι := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcub : (1 / 360 : ℝ) * ((n : ℝ) ^ 3 / ((n : ℝ) - k) ^ 3 - 1) *
        ∑ i : ι, 1 / (ℓ i : ℝ) ^ 3 =
      (1 / 360) * (1 / ((n : ℝ) - k) ^ 3 - 1 / (n : ℝ) ^ 3) *
        ∑ i : ι, (n : ℝ) ^ 3 / (ℓ i : ℝ) ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hli_pos : (0 : ℝ) < ℓ i := mod_cast hℓ_pos i
    field_simp [hn_pos.ne', hnk_pos.ne', hli_pos.ne']
  have hneg : (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) -
      (Fintype.card ι : ℝ) * (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) ≤ 0 := by
    have heq : (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) -
        (Fintype.card ι : ℝ) * (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) =
        -((k : ℝ) * (3 * (Fintype.card ι : ℝ) * n - n + 1) /
          (12 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - k))) := by
      field_simp [hn_pos.ne', hn1_pos.ne', hnk_pos.ne']; ring
    rw [heq, neg_nonpos]
    have hc2 : (2 : ℝ) ≤ Fintype.card ι := mod_cast hc
    have hnum : 0 ≤ 3 * (Fintype.card ι : ℝ) * n - n + 1 := by nlinarith
    positivity
  have hcomb :
      ((Fintype.card ι : ℝ) - 1) / 2 * Real.log ((n : ℝ) / ((n : ℝ) - k)) +
          (k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) * (1 - ∑ i : ι, (n : ℝ) / (ℓ i : ℝ)) +
          (-((k : ℝ) * ((Fintype.card ι : ℝ) - 1) / (2 * ((n : ℝ) - 1))) +
            (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1)) *
              ((∑ i : ι, (n : ℝ) / (ℓ i : ℝ)) - Fintype.card ι)) =
        ((Fintype.card ι : ℝ) - 1) / 2 *
            (Real.log ((n : ℝ) / ((n : ℝ) - k)) - (k : ℝ) / ((n : ℝ) - 1)) +
          (k : ℝ) * (2 * (n : ℝ) + 1) / (12 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - k)) *
            ∑ i : ι, (n : ℝ) / (ℓ i : ℝ) +
          ((k : ℝ) / (12 * (n : ℝ) * ((n : ℝ) - k)) -
            (Fintype.card ι : ℝ) * (k : ℝ) / (4 * ((n : ℝ) - k) * ((n : ℝ) - 1))) := by
    field_simp [hn_pos.ne', hn1_pos.ne', hnk_pos.ne']; ring
  rw [hsum_sub] at h2
  linarith

/-- Count-dependent upper bound on `samplingRelEntropy ℓ k` written in terms of the inverse-count
sums `invCountSum1 ℓ` and `invCountSum3 ℓ`, for `2 ≤ Fintype.card ι`, `2 * k ≤ n`, `∑ i, ℓ i = n`,
and `1 ≤ ℓ i`. -/
theorem samplingRelEntropy_le_main_invCountSum {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hc : 2 ≤ Fintype.card ι) (hk2 : 2 * k ≤ n) (hℓ : ∑ i, ℓ i = n) (hℓ_pos : ∀ i, 1 ≤ ℓ i) :
    samplingRelEntropy ℓ k ≤
      ((Fintype.card ι : ℝ) - 1) / 2 *
          (Real.log ((n : ℝ) / ((n : ℝ) - k)) - (k : ℝ) / ((n : ℝ) - 1)) +
        (k : ℝ) * (2 * (n : ℝ) + 1) / (12 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - k)) *
          invCountSum1 ℓ +
        (1 / 360) * (1 / ((n : ℝ) - k) ^ 3 - 1 / (n : ℝ) ^ 3) * invCountSum3 ℓ := by
  have hsum_r : ∑ j : ι, (ℓ j : ℝ) = n := mod_cast hℓ
  have h1 : invCountSum1 ℓ = ∑ i : ι, (n : ℝ) / (ℓ i : ℝ) := by
    rw [invCountSum1_def]; simp_rw [hsum_r]
  have h3 : invCountSum3 ℓ = ∑ i : ι, (n : ℝ) ^ 3 / (ℓ i : ℝ) ^ 3 := by
    rw [invCountSum3_def]; simp_rw [hsum_r, div_pow]
  rw [h1, h3]
  exact samplingRelEntropy_le_main hc hk2 hℓ hℓ_pos

/-- Asymptotic recovery along balanced urn sequences (`∀ m r, ε * n m ≤ ℓ m r` with `0 < ε`,
`n m → ∞`, `k m / n m → s < 1`): the count-dependent upper bound tends to
`((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s)`. -/
theorem tendsto_samplingRelEntropy_mainBound {ι : Type*} [Fintype ι]
    {n k : ℕ → ℕ} {ℓ : ℕ → ι → ℕ} {s ε : ℝ} (hs : s < 1) (hε : 0 < ε)
    (hn : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop)
    (hk : Tendsto (fun m ↦ (k m : ℝ) / n m) atTop (𝓝 s))
    (hℓ_sum : ∀ m, ∑ r : ι, ℓ m r = n m)
    (hℓ_ge : ∀ m r, ε * (n m : ℝ) ≤ ℓ m r) :
    Tendsto (fun m ↦
      ((Fintype.card ι : ℝ) - 1) / 2 *
          (Real.log ((n m : ℝ) / ((n m : ℝ) - k m)) - (k m : ℝ) / ((n m : ℝ) - 1)) +
        (k m : ℝ) * (2 * (n m : ℝ) + 1) /
          (12 * (n m : ℝ) * ((n m : ℝ) - 1) * ((n m : ℝ) - k m)) * invCountSum1 (ℓ m) +
        (1 / 360) * (1 / ((n m : ℝ) - k m) ^ 3 - 1 / (n m : ℝ) ^ 3) * invCountSum3 (ℓ m))
      atTop (𝓝 (((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s))) := by
  have hinv_n : Tendsto (fun m ↦ (1 : ℝ) / (n m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs
  have h1kn : Tendsto (fun m ↦ 1 - (k m : ℝ) / n m) atTop (𝓝 (1 - s)) :=
    tendsto_const_nhds.sub hk
  have h1n : Tendsto (fun m ↦ 1 - (1 : ℝ) / (n m : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_n
  have h2n : ∀ᶠ m in atTop, (2 : ℝ) ≤ n m := hn.eventually (eventually_ge_atTop 2)
  have hkn_lt : ∀ᶠ m in atTop, (k m : ℝ) / n m < 1 := hk.eventually (gt_mem_nhds hs)
  have hsum_r (m : ℕ) : ∑ j : ι, (ℓ m j : ℝ) = n m := mod_cast hℓ_sum m
  have hS1_le (m : ℕ) : invCountSum1 (ℓ m) ≤ (Fintype.card ι : ℝ) / ε :=
    invCountSum1_le_of_forall_ge hε fun r ↦ by rw [hsum_r]; exact hℓ_ge m r
  have hS3_le (m : ℕ) : invCountSum3 (ℓ m) ≤ (Fintype.card ι : ℝ) / ε ^ 3 :=
    invCountSum3_le_of_forall_ge hε fun r ↦ by rw [hsum_r]; exact hℓ_ge m r
  have hS1_nn (m : ℕ) : 0 ≤ invCountSum1 (ℓ m) := by
    rw [invCountSum1_def]; exact Finset.sum_nonneg fun r _ ↦ by positivity
  have hS3_nn (m : ℕ) : 0 ≤ invCountSum3 (ℓ m) := by
    rw [invCountSum3_def]; exact Finset.sum_nonneg fun r _ ↦ by positivity
  have ht1 : Tendsto (fun m ↦ ((Fintype.card ι : ℝ) - 1) / 2 *
      (Real.log ((n m : ℝ) / ((n m : ℝ) - k m)) - (k m : ℝ) / ((n m : ℝ) - 1)))
      atTop (𝓝 (((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s))) := by
    have hlog : Tendsto (fun m ↦ Real.log ((n m : ℝ) / ((n m : ℝ) - k m))) atTop
        (𝓝 (-Real.log (1 - s))) := by
      have hev : ∀ᶠ m in atTop,
          Real.log ((n m : ℝ) / ((n m : ℝ) - k m)) = -Real.log (1 - (k m : ℝ) / n m) := by
        filter_upwards [h2n, hkn_lt] with m hm2 hmlt
        have hn0 : (0 : ℝ) < n m := by linarith
        have h10 : 0 < 1 - (k m : ℝ) / n m := sub_pos.mpr hmlt
        rw [show (n m : ℝ) / ((n m : ℝ) - k m) = (1 - (k m : ℝ) / n m)⁻¹ by
          field_simp [hn0.ne', h10.ne'], Real.log_inv]
      rw [tendsto_congr' hev]
      exact ((Real.continuousAt_log h1s_pos.ne').tendsto.comp h1kn).neg
    have hrat : Tendsto (fun m ↦ (k m : ℝ) / ((n m : ℝ) - 1)) atTop (𝓝 s) := by
      have hev : ∀ᶠ m in atTop,
          (k m : ℝ) / ((n m : ℝ) - 1) = ((k m : ℝ) / n m) / (1 - (1 : ℝ) / n m) := by
        filter_upwards [h2n] with m hm2
        have hn0 : (n m : ℝ) ≠ 0 := by linarith
        have hn1 : (n m : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hn0, hn1]
      rw [tendsto_congr' hev]
      have hdiv : Tendsto (fun m ↦ ((k m : ℝ) / n m) / (1 - (1 : ℝ) / n m)) atTop (𝓝 (s / 1)) :=
        hk.div h1n one_ne_zero
      simpa only [div_one] using hdiv
    exact (hlog.sub hrat).const_mul _
  have ht2 : Tendsto (fun m ↦
      (k m : ℝ) * (2 * (n m : ℝ) + 1) /
        (12 * (n m : ℝ) * ((n m : ℝ) - 1) * ((n m : ℝ) - k m)) * invCountSum1 (ℓ m))
      atTop (𝓝 0) := by
    let g : ℕ → ℝ := fun m ↦
      ((k m : ℝ) / n m) * (2 + (1 : ℝ) / n m) /
        (12 * (1 - (1 : ℝ) / n m) * (1 - (k m : ℝ) / n m)) * ((1 : ℝ) / n m) *
        ((Fintype.card ι : ℝ) / ε)
    have hg : Tendsto g atTop (𝓝 0) := by
      have hnum := hk.mul ((tendsto_const_nhds (x := (2 : ℝ))).add hinv_n)
      have hden := (h1n.const_mul (12 : ℝ)).mul h1kn
      have hden0 : (12 : ℝ) * 1 * (1 - s) ≠ 0 := by positivity
      simpa [g] using ((hnum.div hden hden0).mul hinv_n).mul_const ((Fintype.card ι : ℝ) / ε)
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [h2n, hkn_lt] with m hm2 hmlt
      have hn_pos : (0 : ℝ) < n m := by linarith
      have : (0 : ℝ) < (n m : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (n m : ℝ) - k m := by linarith [(div_lt_one hn_pos).mp hmlt]
      exact mul_nonneg (by positivity) (hS1_nn m)
    · filter_upwards [h2n, hkn_lt] with m hm2 hmlt
      have hn_pos : (0 : ℝ) < n m := by linarith
      have hn1_pos : (0 : ℝ) < (n m : ℝ) - 1 := by linarith
      have hnk_pos : (0 : ℝ) < (n m : ℝ) - k m := by linarith [(div_lt_one hn_pos).mp hmlt]
      have hrew : (k m : ℝ) * (2 * (n m : ℝ) + 1) /
            (12 * (n m : ℝ) * ((n m : ℝ) - 1) * ((n m : ℝ) - k m)) =
          ((k m : ℝ) / n m) * (2 + (1 : ℝ) / n m) /
            (12 * (1 - (1 : ℝ) / n m) * (1 - (k m : ℝ) / n m)) * ((1 : ℝ) / n m) := by
        field_simp [hn_pos.ne', hn1_pos.ne', hnk_pos.ne']
      rw [hrew]; dsimp only [g]
      exact mul_le_mul_of_nonneg_left (hS1_le m) (by rw [← hrew]; positivity)
  have ht3 : Tendsto (fun m ↦
      (1 / 360) * (1 / ((n m : ℝ) - k m) ^ 3 - 1 / (n m : ℝ) ^ 3) * invCountSum3 (ℓ m))
      atTop (𝓝 0) := by
    let h : ℕ → ℝ := fun m ↦
      (1 / 360) * (1 / (1 - (k m : ℝ) / n m) ^ 3 - 1) * ((1 : ℝ) / n m) ^ 3 *
        ((Fintype.card ι : ℝ) / ε ^ 3)
    have hh : Tendsto h atTop (𝓝 0) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).div (h1kn.pow 3)
        (pow_pos h1s_pos 3).ne').sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (1 / 360 : ℝ)
      simpa [h] using (h1.mul (hinv_n.pow 3)).mul_const ((Fintype.card ι : ℝ) / ε ^ 3)
    refine squeeze_zero' ?_ ?_ hh
    · filter_upwards [h2n, hkn_lt] with m hm2 hmlt
      have hn_pos : (0 : ℝ) < n m := by linarith
      have hnk_pos : (0 : ℝ) < (n m : ℝ) - k m := by linarith [(div_lt_one hn_pos).mp hmlt]
      have hsub_nn : 0 ≤ 1 / ((n m : ℝ) - k m) ^ 3 - 1 / (n m : ℝ) ^ 3 :=
        sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ hnk_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (k m)]) 3))
      exact mul_nonneg (mul_nonneg (by norm_num) hsub_nn) (hS3_nn m)
    · filter_upwards [h2n, hkn_lt] with m hm2 hmlt
      have hn_pos : (0 : ℝ) < n m := by linarith
      have hnk_pos : (0 : ℝ) < (n m : ℝ) - k m := by linarith [(div_lt_one hn_pos).mp hmlt]
      have hrew : (1 / 360 : ℝ) * (1 / ((n m : ℝ) - k m) ^ 3 - 1 / (n m : ℝ) ^ 3) =
          (1 / 360) * (1 / (1 - (k m : ℝ) / n m) ^ 3 - 1) * ((1 : ℝ) / n m) ^ 3 := by
        field_simp [hn_pos.ne', hnk_pos.ne']
      rw [hrew]; dsimp only [h]
      refine mul_le_mul_of_nonneg_left (hS3_le m) ?_
      rw [← hrew]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hnk_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (k m)]) 3)))
  simpa only [add_zero] using (ht1.add ht2).add ht3

/-- Eventual asymptotic upper bound: along balanced urn sequences with `2 ≤ Fintype.card ι` and
eventually `2 * k m ≤ n m`, for every `δ > 0`, eventually
`samplingRelEntropy (ℓ m) (k m) ≤ ((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s) + δ`. -/
theorem eventually_samplingRelEntropy_le_asymptotic_add {ι : Type*} [Fintype ι]
    {n k : ℕ → ℕ} {ℓ : ℕ → ι → ℕ} {s ε δ : ℝ} (hc : 2 ≤ Fintype.card ι) (hε : 0 < ε)
    (hδ : 0 < δ) (hn : Tendsto (fun m ↦ (n m : ℝ)) atTop atTop)
    (hk : Tendsto (fun m ↦ (k m : ℝ) / n m) atTop (𝓝 s))
    (hk2 : ∀ᶠ m in atTop, 2 * k m ≤ n m)
    (hℓ_sum : ∀ m, ∑ r : ι, ℓ m r = n m)
    (hℓ_ge : ∀ m r, ε * (n m : ℝ) ≤ ℓ m r) :
    ∀ᶠ m in atTop, samplingRelEntropy (ℓ m) (k m) ≤
      ((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s) + δ := by
  have hs_le : s ≤ 1 / 2 := by
    refine le_of_tendsto hk ?_
    filter_upwards [hk2, hn.eventually (eventually_gt_atTop (0 : ℝ))] with m hm2 hnpos
    rw [div_le_iff₀ hnpos]
    have : 2 * (k m : ℝ) ≤ n m := mod_cast hm2; linarith
  have ht := tendsto_samplingRelEntropy_mainBound (by linarith : s < 1) hε hn hk hℓ_sum hℓ_ge
  have hlim_ev := ht.eventually (gt_mem_nhds (by linarith :
    ((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s) <
      ((Fintype.card ι : ℝ) - 1) / 2 * (-Real.log (1 - s) - s) + δ))
  have hbig : ∀ᶠ m in atTop, 1 / ε ≤ (n m : ℝ) := hn.eventually (eventually_ge_atTop (1 / ε))
  filter_upwards [hk2, hlim_ev, hbig] with m hm2 hbd hmbig
  have hℓ_pos : ∀ r : ι, 1 ≤ ℓ m r := fun r ↦ by
    have h1 : (1 : ℝ) ≤ ℓ m r := by
      calc (1 : ℝ) = ε * (1 / ε) := by field_simp [hε.ne']
        _ ≤ ε * (n m : ℝ) := mul_le_mul_of_nonneg_left hmbig hε.le
        _ ≤ ℓ m r := hℓ_ge m r
    exact_mod_cast h1
  exact (samplingRelEntropy_le_main_invCountSum hc hm2 (hℓ_sum m) hℓ_pos).trans hbd.le

/-! ### 5. Newton Forward-Difference Expectation Bound and Small-Count Consistency -/

private lemma cast_descFactorial_two (a : ℕ) :
    (a.descFactorial 2 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) := by
  rcases a with _ | a <;> simp [Nat.descFactorial_succ]; ring

private lemma cast_descFactorial_three (a : ℕ) :
    (a.descFactorial 3 : ℝ) = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
  rcases a with _ | _ | a <;> simp [Nat.descFactorial_succ]; ring

/-- Newton forward-difference expectation bound on `-(∫ s, gammaFallLog l s ∂H(n, l, k))` for
`3 ≤ l ≤ n` and `k ≤ n`. -/
theorem neg_integral_gammaFallLog_le_of_three_le {n l k : ℕ}
    (hl3 : 3 ≤ l) (hln : l ≤ n) (hkn : k ≤ n) :
    -(∫ s : ℕ, gammaFallLog l s ∂hypergeometricMeasure n l k) ≤
      (k.descFactorial 2 : ℝ) / (2 * (n.descFactorial 2 : ℝ)) *
          (-(l : ℝ) * ((l : ℝ) - 1) * Real.log ((l : ℝ) / ((l : ℝ) - 1))) +
        (k.descFactorial 3 : ℝ) / (6 * (n.descFactorial 3 : ℝ)) *
          (-(l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) - 2) *
            Real.log (((l : ℝ) - 1) ^ 2 / ((l : ℝ) * ((l : ℝ) - 2)))) := by
  have hmono := integral_mono_hypergeometricMeasure (n := k) hln
    (fun s hs ↦ neg_gammaFallLog_natCast_le_of_three_le hl3 hs)
  have hi (f : ℕ → ℝ) := integrable_hypergeometricMeasure f n l k
  rw [integral_neg] at hmono
  refine hmono.trans_eq ?_
  rw [integral_sub (hi _) (hi _)]
  have h2 : ∫ s : ℕ, -(s.descFactorial 2 : ℝ) / 2 * Real.log ((l : ℝ) / ((l : ℝ) - 1))
        ∂hypergeometricMeasure n l k =
      (-Real.log ((l : ℝ) / ((l : ℝ) - 1)) / 2) *
        ∫ s : ℕ, (s.descFactorial 2 : ℝ) ∂hypergeometricMeasure n l k := by
    rw [← integral_const_mul]; congr 1; ext s; ring
  have h3 : ∫ s : ℕ, (s.descFactorial 3 : ℝ) / 6 *
          Real.log (((l : ℝ) - 1) ^ 2 / ((l : ℝ) * ((l : ℝ) - 2)))
        ∂hypergeometricMeasure n l k =
      (Real.log (((l : ℝ) - 1) ^ 2 / ((l : ℝ) * ((l : ℝ) - 2))) / 6) *
        ∫ s : ℕ, (s.descFactorial 3 : ℝ) ∂hypergeometricMeasure n l k := by
    rw [← integral_const_mul]; congr 1; ext s; ring
  rw [h2, h3, integral_descFactorial_hypergeometricMeasure hln hkn 2,
    integral_descFactorial_hypergeometricMeasure hln hkn 3,
    cast_descFactorial_two l, cast_descFactorial_three l]
  ring

/-- For `l = 1`, `gammaFallLog 1 s` vanishes on `{0, 1}`, so its negated expectation under
`hypergeometricMeasure n 1 k` is zero for all `n` and `k`. -/
theorem neg_integral_gammaFallLog_one_eq_zero (n k : ℕ) :
    -(∫ s : ℕ, gammaFallLog 1 s ∂hypergeometricMeasure n 1 k) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hypergeometricMeasure_eq_zero_of_invalid (by omega)]; simp
  · rw [integral_hypergeometricMeasure _ hn, neg_eq_zero]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hw : hypergeometricWeight n 1 k s = 0
    · simp [hw]
    · have hs1 : s ≤ 1 := ((hypergeometricWeight_ne_zero_iff n 1 k s).mp hw).1
      interval_cases s <;> simp

/-- Exact probability `(hypergeometricMeasure n 2 k).real {2} = k * (k - 1) / (n * (n - 1))`
for `2 ≤ n` and `k ≤ n`. -/
theorem hypergeometricMeasure_real_two_two {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    (hypergeometricMeasure n 2 k).real {2} =
      (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [hypergeometricMeasure_real_singleton hn]
  split_ifs with h2k
  · simp only [Nat.choose_self, Nat.cast_one, one_mul]
    have hnat := Nat.descFactorial_mul_choose h2k n
    have hreal : (k.descFactorial 2 : ℝ) * (n.choose k : ℝ) =
        (n.descFactorial 2 : ℝ) * ((n - 2).choose (k - 2) : ℝ) := mod_cast hnat
    rw [cast_descFactorial_two k, cast_descFactorial_two n] at hreal
    have hcnz : (n.choose k : ℝ) ≠ 0 := mod_cast Nat.choose_ne_zero hk
    have hnnz : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ n := mod_cast hn; nlinarith
    rw [div_eq_div_iff hcnz hnnz]; linarith
  · have hk1 : k ≤ 1 := by omega
    interval_cases k <;> simp

/-- Exact value of `-(∫ s, gammaFallLog 2 s ∂H(n, 2, k))` for `2 ≤ n` and `k ≤ n`. -/
theorem neg_integral_gammaFallLog_two_eq {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) :
    -(∫ s : ℕ, gammaFallLog 2 s ∂hypergeometricMeasure n 2 k) =
      -((k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) * Real.log 2) := by
  rw [integral_hypergeometricMeasure _ hn]; congr 1
  by_cases h2k : 2 ≤ k
  · rw [Finset.sum_eq_single 2]
    · have hmeas : (hypergeometricWeight n 2 k 2).toReal =
          (hypergeometricMeasure n 2 k).real {2} := by
        rw [measureReal_def, hypergeometricMeasure_singleton hn]
      rw [smul_eq_mul, hmeas, hypergeometricMeasure_real_two_two hn hk, Nat.cast_ofNat,
        gammaFallLog_two_two]
    · intro s _ hs2
      by_cases hw : hypergeometricWeight n 2 k s = 0
      · simp [hw]
      · have hs_le : s ≤ 2 := ((hypergeometricWeight_ne_zero_iff n 2 k s).mp hw).1
        have hs1 : s ≤ 1 := by omega
        interval_cases s <;> simp
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · have hzero : ∑ s ∈ Finset.range (k + 1),
        (hypergeometricWeight n 2 k s).toReal • gammaFallLog 2 (s : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs1 : s ≤ 1 := by have := Finset.mem_range.mp hs; omega
      interval_cases s <;> simp
    rw [hzero]
    have hk1 : k ≤ 1 := by omega
    interval_cases k <;> simp

/-- Unified Newton/small-count upper bound on `-(∫ s, gammaFallLog l s ∂H(n, l, k))` using
`smallCountBracket1` and `smallCountBracket2`, valid for all `3 ≤ n`, `1 ≤ l ≤ n`,
and `k ≤ n`. -/
theorem neg_integral_gammaFallLog_le_smallCountBracket {n l k : ℕ}
    (hn : 3 ≤ n) (hl1 : 1 ≤ l) (hln : l ≤ n) (hk : k ≤ n) :
    -(∫ s : ℕ, gammaFallLog l s ∂hypergeometricMeasure n l k) ≤
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1)) * smallCountBracket1 l +
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
          (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * smallCountBracket2 l := by
  rcases Nat.lt_or_ge l 3 with hl3 | hl3
  · interval_cases l
    · rw [Nat.cast_one, neg_integral_gammaFallLog_one_eq_zero, smallCountBracket1_one,
        smallCountBracket2_one]; simp
    · rw [Nat.cast_ofNat, neg_integral_gammaFallLog_two_eq (Nat.le_of_succ_le hn) hk,
        smallCountBracket1_two, smallCountBracket2_two, mul_zero, add_zero]
      exact le_of_eq (by
        have hn_pos : (0 : ℝ) < n := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (3 : ℝ) ≤ n := mod_cast hn; linarith
        field_simp [hn_pos.ne', hn1_pos.ne'])
  · have h := neg_integral_gammaFallLog_le_of_three_le hl3 hln hk
    rw [cast_descFactorial_two k, cast_descFactorial_two n, cast_descFactorial_three k,
      cast_descFactorial_three n, ← smallCountBracket1_of_two_le (by omega),
      ← smallCountBracket2_of_three_le hl3] at h
    convert h using 1; ring

/-- Exact small-count identity for `-(∫ s, gammaFallLog l s ∂H(n, l, k))` when `2 ≤ n`,
`1 ≤ l ≤ 2`, and `k ≤ n`, avoiding any division by `n - 2`. -/
theorem neg_integral_gammaFallLog_eq_smallCountBracket1_of_le_two {n l k : ℕ}
    (hn : 2 ≤ n) (hl1 : 1 ≤ l) (hl2 : l ≤ 2) (hk : k ≤ n) :
    -(∫ s : ℕ, gammaFallLog l s ∂hypergeometricMeasure n l k) =
      (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1)) * smallCountBracket1 l := by
  interval_cases l
  · rw [Nat.cast_one, neg_integral_gammaFallLog_one_eq_zero, smallCountBracket1_one, mul_zero]
  · rw [Nat.cast_ofNat, neg_integral_gammaFallLog_two_eq hn hk, smallCountBracket1_two]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := mod_cast hn; linarith
    field_simp [hn_pos.ne', hn1_pos.ne']

/-! ### 6. Binary Small-Count Alternative Upper Bound -/

/-- Deterministic falling-Gamma difference bound
`gammaFallLog n k - gammaFallLog (n - ℓ) ((n - ℓ) * k / n) ≤ ℓ * ((1 - k / n) * log (1 - k / n) +
k / n)` for `2 * k ≤ n`, `1 ≤ ℓ`, and `2 * ℓ ≤ n`. -/
theorem gammaFallLog_sub_sub_le {n k ℓ : ℕ}
    (hk2 : 2 * k ≤ n) (hℓ_pos : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n) :
    gammaFallLog n k - gammaFallLog ((n - ℓ : ℕ) : ℝ) (((n - ℓ : ℕ) : ℝ) * k / n) ≤
      (ℓ : ℝ) * ((1 - (k : ℝ) / n) * log (1 - (k : ℝ) / n) + (k : ℝ) / n) := by
  have hn2 : 2 ≤ n := by omega
  have hℓn : ℓ ≤ n := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [gammaFallLog_zero_right]
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hnl_pos : (0 : ℝ) < (n : ℝ) - ℓ := by
      have : 2 * (ℓ : ℝ) ≤ n := mod_cast h2ℓ; linarith
    have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
      have : 2 * (k : ℝ) ≤ n := mod_cast hk2; linarith
    have hcast_nl : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn
    rw [hcast_nl]
    have hup : gammaFallLog n k ≤ stirlingFallApprox n k :=
      gammaFallLog_le_stirlingFallApprox (Nat.cast_nonneg k) (mod_cast (by omega : k < n))
    have hlow : stirlingFallApprox ((n : ℝ) - ℓ) (((n : ℝ) - ℓ) * k / n) -
          stirlingFallError ((n : ℝ) - ℓ) (((n : ℝ) - ℓ) * k / n) ≤
        gammaFallLog ((n : ℝ) - ℓ) (((n : ℝ) - ℓ) * k / n) := by
      refine stirlingFallApprox_sub_error_le_gammaFallLog (by positivity) ?_
      rw [div_lt_iff₀ hn_pos]; nlinarith [show (k : ℝ) < n from mod_cast (by omega : k < n)]
    have hdiff_A :
        stirlingFallApprox n k - stirlingFallApprox ((n : ℝ) - ℓ) (((n : ℝ) - ℓ) * k / n) =
          (ℓ : ℝ) * ((1 - (k : ℝ) / n) * log (1 - (k : ℝ) / n) + (k : ℝ) / n) -
            (k : ℝ) * ℓ / (12 * (n : ℝ) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
      have h1 : ((n : ℝ) - k) / n = 1 - (k : ℝ) / n := by field_simp [hn_pos.ne']
      have h2 : ((n : ℝ) - ℓ) - ((n : ℝ) - ℓ) * k / n = ((n : ℝ) - ℓ) * ((n : ℝ) - k) / n := by
        field_simp [hn_pos.ne']
      have h3 : (((n : ℝ) - ℓ) - ((n : ℝ) - ℓ) * k / n) / ((n : ℝ) - ℓ) = 1 - (k : ℝ) / n := by
        rw [h2]; field_simp [hn_pos.ne', hnl_pos.ne']
      rw [stirlingFallApprox_def, stirlingFallApprox_def, h1, h3, h2]
      field_simp [hn_pos.ne', hnl_pos.ne', hnk_pos.ne']; ring
    have herr : stirlingFallError ((n : ℝ) - ℓ) (((n : ℝ) - ℓ) * k / n) ≤
        (k : ℝ) * ℓ / (12 * (n : ℝ) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
      have hsub : ((n : ℝ) - ℓ) - ((n : ℝ) - ℓ) * k / n = ((n : ℝ) - ℓ) * ((n : ℝ) - k) / n := by
        field_simp [hn_pos.ne']
      rw [stirlingFallError_def, hsub]
      have hdrop : (1 / 360 : ℝ) *
            (1 / (((n : ℝ) - ℓ) * ((n : ℝ) - k) / n) ^ 3 - 1 / ((n : ℝ) - ℓ) ^ 3) ≤
          (n : ℝ) ^ 3 / (360 * ((n : ℝ) - ℓ) ^ 3 * ((n : ℝ) - k) ^ 3) := by
        have hpos_sub : 0 ≤ (1 / 360 : ℝ) * (1 / ((n : ℝ) - ℓ) ^ 3) := by positivity
        have heq : (1 / 360 : ℝ) * (1 / (((n : ℝ) - ℓ) * ((n : ℝ) - k) / n) ^ 3) =
            (n : ℝ) ^ 3 / (360 * ((n : ℝ) - ℓ) ^ 3 * ((n : ℝ) - k) ^ 3) := by
          field_simp [hn_pos.ne', hnl_pos.ne', hnk_pos.ne']
        linarith
      refine hdrop.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnl_half : (n : ℝ) / 2 ≤ (n : ℝ) - ℓ := by
        have : 2 * (ℓ : ℝ) ≤ n := mod_cast h2ℓ; linarith
      have hnk_half : (n : ℝ) / 2 ≤ (n : ℝ) - k := by
        have : 2 * (k : ℝ) ≤ n := mod_cast hk2; linarith
      have hkl_ge : (1 : ℝ) ≤ (k : ℝ) * ℓ := by
        have hk1_r : (1 : ℝ) ≤ k := mod_cast hk1
        have hl1_r : (1 : ℝ) ≤ ℓ := mod_cast hℓ_pos
        nlinarith
      have hsq_nl : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - ℓ) ^ 2 := by nlinarith
      have hsq_nk : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - k) ^ 2 := by nlinarith
      have h4 : (n : ℝ) ^ 4 / 16 ≤ ((n : ℝ) - ℓ) ^ 2 * ((n : ℝ) - k) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) - ℓ), sq_nonneg ((n : ℝ) - k)]
      have hprod_pos : 0 < ((n : ℝ) - ℓ) * ((n : ℝ) - k) := mul_pos hnl_pos hnk_pos
      have h12 : 12 * (n : ℝ) ^ 4 ≤ 360 * (((n : ℝ) - ℓ) ^ 2 * ((n : ℝ) - k) ^ 2) := by
        nlinarith [pow_nonneg hn_pos.le 4]
      calc (n : ℝ) ^ 3 * (12 * (n : ℝ) * ((n : ℝ) - ℓ) * ((n : ℝ) - k))
          = (12 * (n : ℝ) ^ 4) * (((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by ring
        _ ≤ (360 * (((n : ℝ) - ℓ) ^ 2 * ((n : ℝ) - k) ^ 2)) *
              (((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by gcongr
        _ = 1 * (360 * ((n : ℝ) - ℓ) ^ 3 * ((n : ℝ) - k) ^ 3) := by ring
        _ ≤ (k : ℝ) * ℓ * (360 * ((n : ℝ) - ℓ) ^ 3 * ((n : ℝ) - k) ^ 3) := by gcongr
    linarith

/-- Fluctuation upper bound for the large-count component `n - ℓ` of a binary urn, valid for
`2 * k ≤ n`, `1 ≤ ℓ`, and `2 * ℓ ≤ n`. -/
theorem neg_integral_gammaFallLog_add_le_alt {n k ℓ : ℕ}
    (hk2 : 2 * k ≤ n) (hℓ_pos : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n) :
    -(∫ s : ℕ, gammaFallLog ((n - ℓ : ℕ) : ℝ) s ∂hypergeometricMeasure n (n - ℓ) k) +
        gammaFallLog ((n - ℓ : ℕ) : ℝ) (((n - ℓ : ℕ) : ℝ) * k / n) ≤
      -((k : ℝ) * ℓ / (2 * (n : ℝ) * ((n : ℝ) - 1))) +
        (k : ℝ) * ℓ / (((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
  have hn2 : 2 ≤ n := by omega
  have hℓn : ℓ ≤ n := by omega
  have hcast_nl : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - ℓ := Nat.cast_sub hℓn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := mod_cast hn2; linarith
  have hnl_pos : (0 : ℝ) < (n : ℝ) - ℓ := by
    have : 2 * (ℓ : ℝ) ≤ n := mod_cast h2ℓ; linarith
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by
    have : 2 * (k : ℝ) ≤ n := mod_cast hk2; linarith
  set x : ℝ := ((n : ℝ) - ℓ) * (1 - (k : ℝ) / n)
  have hx_eq : x = ((n : ℝ) - ℓ) * ((n : ℝ) - k) / n := by
    dsimp only [x]; field_simp [hn_pos.ne']
  have hx_ge_half : 1 / 2 ≤ x := by
    have hnl_half : (n : ℝ) / 2 ≤ (n : ℝ) - ℓ := by
      have : 2 * (ℓ : ℝ) ≤ n := mod_cast h2ℓ; linarith
    have hnk_half : (n : ℝ) / 2 ≤ (n : ℝ) - k := by
      have : 2 * (k : ℝ) ≤ n := mod_cast hk2; linarith
    have hn2_r : (2 : ℝ) ≤ n := mod_cast hn2
    rw [hx_eq, le_div_iff₀ hn_pos]; nlinarith
  have hx_pos : 0 < x := by linarith
  have htaylor := neg_integral_gammaFallLog_add_le (n := n) (l := n - ℓ) (k := k)
    (by omega) (by omega) (by omega)
  rw [hcast_nl] at htaylor ⊢
  have hterm1 : -Real.polygamma 1 (x + 1) * (hypergeomCenteredMoment n (n - ℓ) k 2 / 2) ≤
      -((k : ℝ) * ℓ / (2 * (n : ℝ) * ((n : ℝ) - 1))) +
        (k : ℝ) * ℓ / (4 * ((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
    have hm2 := hypergeomCenteredMoment_two hn2 (by omega : k ≤ n) (Nat.sub_le n ℓ)
    rw [hcast_nl] at hm2
    have hm2_nn : 0 ≤ hypergeomCenteredMoment n (n - ℓ) k 2 / 2 := by
      rw [hm2]; rw [show (n : ℝ) - ((n : ℝ) - ℓ) = ℓ by ring]; positivity
    have hpg := mul_le_mul_of_nonneg_right (neg_polygamma_one_add_one_le hx_pos) hm2_nn
    refine hpg.trans_eq ?_
    rw [hm2, hx_eq]
    field_simp [hn_pos.ne', hn1_pos.ne', hnl_pos.ne', hnk_pos.ne']; ring
  have hterm2 : Real.polygamma 2 (x + 1) * (hypergeomCenteredMoment n (n - ℓ) k 3 / 6) ≤
      3 * ((k : ℝ) * ℓ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
    rcases Nat.eq_or_lt_of_le hn2 with rfl | hn3
    · have hk1 : k ≤ 1 := by omega
      have hM3_zero : hypergeomCenteredMoment 2 (2 - ℓ) k 3 = 0 := by
        interval_cases k
        · exact hypergeomCenteredMoment_zero_sample (Nat.sub_le 2 ℓ) (by omega)
        · exact hypergeomCenteredMoment_two_three (Nat.sub_le 2 ℓ)
      rw [hM3_zero, zero_div, mul_zero]; positivity
    · have hn3_le : 3 ≤ n := hn3
      have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by have : (3 : ℝ) ≤ n := mod_cast hn3_le; linarith
      have hm3 := hypergeomCenteredMoment_three hn3_le (by omega : k ≤ n) (Nat.sub_le n ℓ)
      rw [hcast_nl] at hm3
      have hneg_m3 : -(hypergeomCenteredMoment n (n - ℓ) k 3 / 6) =
          (k : ℝ) * ((n : ℝ) - ℓ) * ((n : ℝ) - k) * ((n : ℝ) - 2 * k) * (ℓ : ℝ) *
            ((n : ℝ) - 2 * ℓ) / (6 * (n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        rw [hm3]; field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne']; ring
      have h2k_nn : 0 ≤ (n : ℝ) - 2 * k := by have : 2 * (k : ℝ) ≤ n := mod_cast hk2; linarith
      have h2l_nn : 0 ≤ (n : ℝ) - 2 * ℓ := by have : 2 * (ℓ : ℝ) ≤ n := mod_cast h2ℓ; linarith
      have hneg_m3_nn : 0 ≤ -(hypergeomCenteredMoment n (n - ℓ) k 3 / 6) := by
        rw [hneg_m3]; positivity
      have hstep_pg : Real.polygamma 2 (x + 1) * (hypergeomCenteredMoment n (n - ℓ) k 3 / 6) ≤
          (1 / x ^ 2) * (-(hypergeomCenteredMoment n (n - ℓ) k 3 / 6)) := by
        have hrew : Real.polygamma 2 (x + 1) * (hypergeomCenteredMoment n (n - ℓ) k 3 / 6) =
            (-Real.polygamma 2 (x + 1)) * (-(hypergeomCenteredMoment n (n - ℓ) k 3 / 6)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (neg_polygamma_two_add_one_le_inv_sq hx_ge_half)
          hneg_m3_nn
      have hsimp : (1 / x ^ 2) * (-(hypergeomCenteredMoment n (n - ℓ) k 3 / 6)) =
          (k : ℝ) * ℓ * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * ℓ)) /
            (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
        rw [hneg_m3, hx_eq]
        field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hnl_pos.ne', hnk_pos.ne']
      have hnum_le : ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * ℓ) ≤ ((n : ℝ) - k) * ((n : ℝ) - ℓ) :=
        mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith [Nat.cast_nonneg (α := ℝ) ℓ]) h2l_nn hnk_pos.le
      have hstep_sixth : (1 / x ^ 2) * (-(hypergeomCenteredMoment n (n - ℓ) k 3 / 6)) ≤
          (k : ℝ) * ℓ / (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        rw [hsimp]
        calc _ ≤ (k : ℝ) * ℓ * (((n : ℝ) - k) * ((n : ℝ) - ℓ)) /
              (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
                gcongr
          _ = _ := by
                field_simp [hn_pos.ne', hn1_pos.ne', hn2_pos.ne', hnl_pos.ne', hnk_pos.ne']
      have hstep_final : (k : ℝ) * ℓ / (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ≤
          3 * ((k : ℝ) * ℓ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn3_r : (3 : ℝ) ≤ n := mod_cast hn3_le
        have hprod_le : ((n : ℝ) - ℓ) * ((n : ℝ) - k) ≤ (n : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) k]
        have hcoeff : 4 * ((n : ℝ) - ℓ) * ((n : ℝ) - k) ≤ 18 * (n : ℝ) * ((n : ℝ) - 2) := by
          nlinarith
        have hkl_nn : 0 ≤ (k : ℝ) * ℓ * ((n : ℝ) - 1) := by positivity
        nlinarith
      exact hstep_pg.trans (hstep_sixth.trans hstep_final)
  have hcombine :
      (k : ℝ) * ℓ / (4 * ((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) +
          3 * ((k : ℝ) * ℓ) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) =
        (k : ℝ) * ℓ / (((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) := by
    field_simp [hn1_pos.ne', hnl_pos.ne', hnk_pos.ne']; ring
  linarith

/-- Asymmetric three-part decomposition of `samplingRelEntropy` on a binary urn `(ℓ, n - ℓ)` for
`k ≤ n` and `1 ≤ ℓ < n`. -/
theorem samplingRelEntropy_fin_two_eq_split {ℓ_vec : Fin 2 → ℕ} {n k ℓ : ℕ}
    (hk : k ≤ n) (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : ℓ < n) (h0 : ℓ_vec 0 = ℓ) (h1 : ℓ_vec 1 = n - ℓ) :
    samplingRelEntropy ℓ_vec k =
      (gammaFallLog n k -
          gammaFallLog ((n - ℓ : ℕ) : ℝ) (((n - ℓ : ℕ) : ℝ) * k / n)) +
        (-(∫ s : ℕ, gammaFallLog ℓ s ∂hypergeometricMeasure n ℓ k)) +
        (-(∫ s : ℕ, gammaFallLog ((n - ℓ : ℕ) : ℝ) s ∂hypergeometricMeasure n (n - ℓ) k) +
          gammaFallLog ((n - ℓ : ℕ) : ℝ) (((n - ℓ : ℕ) : ℝ) * k / n)) := by
  have hsum : ∑ i : Fin 2, ℓ_vec i = n := by rw [Fin.sum_univ_two, h0, h1]; omega
  have hpos : ∀ i : Fin 2, 1 ≤ ℓ_vec i := fun i ↦ by fin_cases i <;> simp [h0, h1] <;> omega
  rw [samplingRelEntropy_eq_gammaFallLog_sub_sum (n := n) (k := k) (by omega) hk hsum hpos,
    Fin.sum_univ_two, h0, h1]
  ring

/-- Small-count alternative upper bound on `samplingRelEntropy ℓ_vec k` on a binary urn `(ℓ, n - ℓ)`
with `3 ≤ n`, `2 * k ≤ n`, `1 ≤ ℓ`, and `2 * ℓ ≤ n`, expressed via `smallCountBracket1` and
`smallCountBracket2`. -/
theorem samplingRelEntropy_fin_two_le_alt {ℓ_vec : Fin 2 → ℕ} {n k ℓ : ℕ}
    (hn : 3 ≤ n) (hk2 : 2 * k ≤ n) (hℓ_pos : 1 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n)
    (h0 : ℓ_vec 0 = ℓ) (h1 : ℓ_vec 1 = n - ℓ) :
    samplingRelEntropy ℓ_vec k ≤
      (ℓ : ℝ) * ((1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n) + (k : ℝ) / n -
          (k : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1))) +
        (k : ℝ) * ℓ / (((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) +
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1)) * smallCountBracket1 ℓ +
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
          (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * smallCountBracket2 ℓ := by
  have hsplit := samplingRelEntropy_fin_two_eq_split (n := n) (k := k) (ℓ := ℓ)
    (by omega) hℓ_pos (by omega) h0 h1
  have h1_bd := gammaFallLog_sub_sub_le hk2 hℓ_pos h2ℓ
  have h2_bd := neg_integral_gammaFallLog_le_smallCountBracket (n := n) (l := ℓ) (k := k)
    hn hℓ_pos (by omega) (by omega)
  have h3_bd := neg_integral_gammaFallLog_add_le_alt hk2 hℓ_pos h2ℓ
  have hmul : (ℓ : ℝ) * ((k : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1))) =
      (k : ℝ) * ℓ / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by ring
  linarith

/-- Raw-logarithm form of the binary small-count upper bound for `3 ≤ ℓ`, `2 * ℓ ≤ n`, and
`2 * k ≤ n`. -/
theorem samplingRelEntropy_fin_two_le_alt_of_three_le {ℓ_vec : Fin 2 → ℕ} {n k ℓ : ℕ}
    (hℓ3 : 3 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n) (hk2 : 2 * k ≤ n)
    (h0 : ℓ_vec 0 = ℓ) (h1 : ℓ_vec 1 = n - ℓ) :
    samplingRelEntropy ℓ_vec k ≤
      (ℓ : ℝ) * ((1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n) + (k : ℝ) / n -
          (k : ℝ) / (2 * (n : ℝ) * ((n : ℝ) - 1))) +
        (k : ℝ) * ℓ / (((n : ℝ) - 1) * ((n : ℝ) - ℓ) * ((n : ℝ) - k)) -
        (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) * ((n : ℝ) - 1)) *
          ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * Real.log ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) -
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) /
          (6 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) *
          ((ℓ : ℝ) * ((ℓ : ℝ) - 1) * ((ℓ : ℝ) - 2) *
            Real.log (((ℓ : ℝ) - 1) ^ 2 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)))) := by
  have h := samplingRelEntropy_fin_two_le_alt (by omega) hk2 (by omega) h2ℓ h0 h1
  rw [smallCountBracket1_of_two_le (by omega),
    smallCountBracket2_of_three_le hℓ3] at h
  linarith

/-- Boundary binary small-count upper bound at `n = 2, k = 1, ℓ = 1` without dividing by `n - 2`. -/
theorem samplingRelEntropy_fin_two_le_alt_two {ℓ_vec : Fin 2 → ℕ}
    (h0 : ℓ_vec 0 = 1) (h1 : ℓ_vec 1 = 1) :
    samplingRelEntropy ℓ_vec 1 ≤
      (1 : ℝ) * ((1 - (1 : ℝ) / 2) * Real.log (1 - (1 : ℝ) / 2) + (1 : ℝ) / 2 -
          (1 : ℝ) / (2 * (2 : ℝ) * ((2 : ℝ) - 1))) +
        (1 : ℝ) * 1 / (((2 : ℝ) - 1) * ((2 : ℝ) - 1) * ((2 : ℝ) - 1)) := by
  have hsplit := samplingRelEntropy_fin_two_eq_split (n := 2) (k := 1) (ℓ := 1)
    (by omega) le_rfl (by omega) h0 (by simpa using h1)
  have h1_bd := gammaFallLog_sub_sub_le (n := 2) (k := 1) (ℓ := 1)
    (by omega) le_rfl (by omega)
  have h2_bd := neg_integral_gammaFallLog_one_eq_zero 2 1
  have h3_bd := neg_integral_gammaFallLog_add_le_alt (n := 2) (k := 1) (ℓ := 1)
    (by omega) le_rfl (by omega)
  norm_num at hsplit h1_bd h2_bd h3_bd ⊢
  linarith

/-! ### 7. Non-Vacuity and Comparison Witnesses -/

/-- Positive non-vacuity and Stam-comparison witness for the main upper bound at
`n = 10, k = 4, ℓ = ![5, 5]`: `0 < samplingRelEntropy ![5, 5] 4`, the main upper bound holds, and
it strictly improves on Stam's bound `4 * 3 / (2 * 9 * 7)`. -/
theorem samplingRelEntropy_fin_two_ten_four_witness :
    0 < samplingRelEntropy ![5, 5] 4 ∧
      samplingRelEntropy ![5, 5] 4 ≤
        (1 / 2 : ℝ) * (Real.log (10 / 6) - 4 / 9) +
          (4 * 21 : ℝ) / (12 * 10 * 9 * 6) * 4 +
          (1 / 360 : ℝ) * (1 / 6 ^ 3 - 1 / 10 ^ 3) * 16 ∧
      (1 / 2 : ℝ) * (Real.log (10 / 6) - 4 / 9) +
          (4 * 21 : ℝ) / (12 * 10 * 9 * 6) * 4 +
          (1 / 360 : ℝ) * (1 / 6 ^ 3 - 1 / 10 ^ 3) * 16 <
        (4 * 3 : ℝ) / (2 * 9 * 7) := by
  have hsum : ∑ i : Fin 2, (![5, 5] : Fin 2 → ℕ) i = 10 := by decide
  have hpos : ∀ i : Fin 2, 1 ≤ (![5, 5] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> decide
  refine ⟨?_, ?_, ?_⟩
  · have hpinsk := sq_measureReal_sub_le_half_samplingRelEntropy (ℓ := ![5, 5]) (k := 4)
      (by rw [hsum]; decide) {![0, 4]}
    have hH : (multivariateHypergeometricMeasure ![5, 5] 4).real {![0, 4]} = 1 / 42 := by
      rw [multivariateHypergeometricMeasure_real_singleton,
        ite_eq_left (by decide : ∑ i : Fin 2, (![0, 4] : Fin 2 → ℕ) i = 4), hsum, Fin.prod_univ_two]
      norm_num [Nat.choose]
    have hB : (urnWithReplacementMeasure ![5, 5] 4).real {![0, 4]} = 1 / 16 := by
      have hmult : Nat.multinomial Finset.univ (![0, 4] : Fin 2 → ℕ) = 1 := by
        have hsp := Nat.multinomial_spec Finset.univ (![0, 4] : Fin 2 → ℕ)
        norm_num [Fin.prod_univ_two, Fin.sum_univ_two, Nat.factorial] at hsp
        omega
      rw [urnWithReplacementMeasure_real_singleton (by rw [hsum]; decide),
        ite_eq_left (by decide : ∑ i : Fin 2, (![0, 4] : Fin 2 → ℕ) i = 4), hmult,
        Fin.prod_univ_two, show (∑ j : Fin 2, ((![5, 5] : Fin 2 → ℕ) j : ℝ)) = 10 by
          rw [Fin.sum_univ_two]; norm_num]
      norm_num
    rw [hH, hB] at hpinsk; norm_num at hpinsk; linarith
  · have hmain := samplingRelEntropy_le_main (ℓ := ![5, 5]) (n := 10) (k := 4)
      (by decide) (by omega) hsum hpos
    norm_num [Fin.sum_univ_two] at hmain ⊢; exact hmain
  · have hexp : (10 / 6 : ℝ) < Real.exp (13 / 25) := by
      have hsum_exp := Real.sum_le_exp_of_nonneg (x := (13 / 25 : ℝ)) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hsum_exp
      norm_num at hsum_exp; linarith
    have hlog : Real.log (10 / 6) < 13 / 25 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
    linarith

/-- Positive non-vacuity and Stam-comparison witness for the binary small-count upper bound at
`n = 100, k = 30, ℓ = ![1, 99]`: `0 < samplingRelEntropy ![1, 99] 30`, the binary small-count bound
holds, and it strictly beats Stam's bound `(30 * 29) / (2 * 99 * 71)`. -/
theorem samplingRelEntropy_fin_two_hundred_thirty_one_witness :
    0 < samplingRelEntropy ![1, 99] 30 ∧
      samplingRelEntropy ![1, 99] 30 ≤
        (7 / 10 : ℝ) * Real.log (7 / 10) + 3 / 10 - 30 / (2 * 100 * 99) + 30 / (99 * 99 * 70) ∧
      (7 / 10 : ℝ) * Real.log (7 / 10) + 3 / 10 - 30 / (2 * 100 * 99) + 30 / (99 * 99 * 70) <
        (30 * 29 : ℝ) / (2 * 99 * 71) := by
  have hlog7_low : -(51 / 140 : ℝ) ≤ Real.log (7 / 10) := by
    have h := log_one_add_le_mul_two_add_div (x := (3 / 7 : ℝ)) (by norm_num)
    norm_num at h
    have hinv : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7) := by rw [← Real.log_inv]; norm_num
    linarith
  have hlog7_up : Real.log (7 / 10) ≤ -(6 / 17 : ℝ) := by
    have h := two_mul_div_two_add_le_log_one_add (x := (3 / 7 : ℝ)) (by norm_num)
    norm_num at h
    have hinv : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7) := by rw [← Real.log_inv]; norm_num
    linarith
  have hlog99_up : Real.log (99 / 100) ≤ -(2 / 199 : ℝ) := by
    have h := two_mul_div_two_add_le_log_one_add (x := (1 / 99 : ℝ)) (by norm_num)
    norm_num at h
    have hinv : Real.log (99 / 100 : ℝ) = -Real.log (100 / 99) := by rw [← Real.log_inv]; norm_num
    linarith
  refine ⟨?_, ?_, by linarith⟩
  · have hex := samplingRelEntropy_fin_two_one (ℓ := ![1, 99]) (n := 100) (k := 30)
      (by omega) (by omega) rfl rfl
    norm_num at hex; linarith
  · have halt := samplingRelEntropy_fin_two_le_alt (ℓ_vec := ![1, 99]) (n := 100) (k := 30) (ℓ := 1)
      (by omega) (by omega) le_rfl (by omega) rfl rfl
    norm_num at halt ⊢; exact halt

/-- Positive non-vacuity and Stam-comparison witness for the raw-logarithm binary small-count bound
at `n = 100, k = 30, ℓ = ![3, 97]`: `0 < samplingRelEntropy ![3, 97] 30`, the raw-logarithm upper
bound holds, and it strictly beats Stam's bound `(30 * 29) / (2 * 99 * 71)`. -/
theorem samplingRelEntropy_fin_two_hundred_thirty_three_witness :
    0 < samplingRelEntropy ![3, 97] 30 ∧
      samplingRelEntropy ![3, 97] 30 ≤
        3 * ((7 / 10 : ℝ) * Real.log (7 / 10) + 3 / 10 - 30 / (2 * 100 * 99)) +
          90 / (99 * 97 * 70) -
          (30 * 29 : ℝ) / (2 * 100 * 99) * (6 * Real.log (3 / 2)) -
          (30 * 29 * 28 : ℝ) / (6 * 100 * 99 * 98) * (6 * Real.log (4 / 3)) ∧
      3 * ((7 / 10 : ℝ) * Real.log (7 / 10) + 3 / 10 - 30 / (2 * 100 * 99)) +
          90 / (99 * 97 * 70) -
          (30 * 29 : ℝ) / (2 * 100 * 99) * (6 * Real.log (3 / 2)) -
          (30 * 29 * 28 : ℝ) / (6 * 100 * 99 * 98) * (6 * Real.log (4 / 3)) <
        (30 * 29 : ℝ) / (2 * 99 * 71) := by
  have hsum : ∑ i : Fin 2, (![3, 97] : Fin 2 → ℕ) i = 100 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hpinsk := sq_measureReal_sub_le_half_samplingRelEntropy (ℓ := ![3, 97]) (k := 30)
      (by rw [hsum]; decide) {![0, 30]}
    have hH : (multivariateHypergeometricMeasure ![3, 97] 30).real {![0, 30]} = 391 / 1155 := by
      rw [multivariateHypergeometricMeasure_real_singleton,
        ite_eq_left (by decide : ∑ i : Fin 2, (![0, 30] : Fin 2 → ℕ) i = 30), hsum,
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
      have h1r : ((99 : ℕ).choose 30 : ℝ) * 100 = ((100 : ℕ).choose 30 : ℝ) * 70 :=
        mod_cast Nat.choose_mul_succ_eq 99 30
      have h2r : ((98 : ℕ).choose 30 : ℝ) * 99 = ((99 : ℕ).choose 30 : ℝ) * 69 :=
        mod_cast Nat.choose_mul_succ_eq 98 30
      have h3r : ((97 : ℕ).choose 30 : ℝ) * 98 = ((98 : ℕ).choose 30 : ℝ) * 68 :=
        mod_cast Nat.choose_mul_succ_eq 97 30
      have hcnz : ((100 : ℕ).choose 30 : ℝ) ≠ 0 := mod_cast Nat.choose_ne_zero (by omega : 30 ≤ 100)
      rw [div_eq_div_iff hcnz (by norm_num)]
      linarith [show ((97 : ℕ).choose 30 : ℝ) * (100 * 99 * 98) =
        ((100 : ℕ).choose 30 : ℝ) * (70 * 69 * 68) by
          calc ((97 : ℕ).choose 30 : ℝ) * (100 * 99 * 98)
              = (((97 : ℕ).choose 30 : ℝ) * 98) * (100 * 99) := by ring
            _ = (((98 : ℕ).choose 30 : ℝ) * 99) * (100 * 68) := by rw [h3r]; ring
            _ = (((99 : ℕ).choose 30 : ℝ) * 100) * (69 * 68) := by rw [h2r]; ring
            _ = _ := by rw [h1r]; ring]
    have hB : (urnWithReplacementMeasure ![3, 97] 30).real {![0, 30]} = (97 / 100 : ℝ) ^ 30 := by
      have hmult : Nat.multinomial Finset.univ (![0, 30] : Fin 2 → ℕ) = 1 := by
        have hsp := Nat.multinomial_spec Finset.univ (![0, 30] : Fin 2 → ℕ)
        simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Nat.factorial_zero, one_mul, zero_add] at hsp
        exact (Nat.mul_eq_left (Nat.factorial_ne_zero 30)).mp hsp
      rw [urnWithReplacementMeasure_real_singleton (by rw [hsum]; decide),
        ite_eq_left (by decide : ∑ i : Fin 2, (![0, 30] : Fin 2 → ℕ) i = 30), hmult,
        Fin.prod_univ_two, show (∑ j : Fin 2, ((![3, 97] : Fin 2 → ℕ) j : ℝ)) = 100 by
          rw [Fin.sum_univ_two]; norm_num]
      norm_num
    have hpow : (391 / 1155 : ℝ) < (97 / 100 : ℝ) ^ 30 := by
      have h10 : (9 / 10 : ℝ) ^ 10 ≤ ((97 / 100 : ℝ) ^ 3) ^ 10 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) 10
      have h30 : ((97 / 100 : ℝ) ^ 3) ^ 10 = (97 / 100 : ℝ) ^ 30 := by ring
      have hnum : (391 / 1155 : ℝ) < (9 / 10 : ℝ) ^ 10 := by norm_num
      linarith
    rw [hH, hB] at hpinsk
    have hpos_sq : 0 < |(391 / 1155 : ℝ) - (97 / 100 : ℝ) ^ 30| ^ 2 :=
      sq_pos_of_pos (abs_pos.mpr (by linarith))
    linarith
  · have halt := samplingRelEntropy_fin_two_le_alt_of_three_le (ℓ_vec := ![3, 97]) (n := 100)
      (k := 30) (ℓ := 3) le_rfl (by omega) (by omega) rfl rfl
    norm_num at halt ⊢; exact halt
  · have hlog7 : Real.log (7 / 10) ≤ -(6 / 17 : ℝ) := by
      have h := two_mul_div_two_add_le_log_one_add (x := (3 / 7 : ℝ)) (by norm_num)
      norm_num at h
      have hinv : Real.log (7 / 10 : ℝ) = -Real.log (10 / 7) := by rw [← Real.log_inv]; norm_num
      linarith
    have hlog32 : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
      have h := two_mul_div_two_add_le_log_one_add (x := (1 / 2 : ℝ)) (by norm_num)
      norm_num at h; exact h
    have hlog43 : (2 / 7 : ℝ) ≤ Real.log (4 / 3) := by
      have h := two_mul_div_two_add_le_log_one_add (x := (1 / 3 : ℝ)) (by norm_num)
      norm_num at h; exact h
    linarith

end Papers.arxiv_2404_06632
