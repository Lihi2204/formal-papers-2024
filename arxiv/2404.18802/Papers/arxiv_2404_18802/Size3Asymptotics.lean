module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size2Asymptotics
public import Papers.arxiv_2404_18802.Size3Enum
public import Papers.arxiv_2404_18802.Size3ClusterEnum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotics for size-3 endhered patterns

This module formalizes all asymptotic formulas stated at the end of Section 2.5 of Biane,
Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`) for the two equidistribution classes of
size-3 endhered patterns:

* Class 1 (`pattern321` and `pattern123`, denoted `c_{n, k}`):
  `c_{n, k} ~ √2 * C_k * (2n)^{n - k} / e^n` as `n → ∞`, where `C_0 = 1` and
  `C_k = ∑_{s = 1}^k C(k - 1, s - 1) / (2^s * s!)` for `k > 0`; equivalently
  `c_{n, k} / (2n - 1)‼ ~ (C_k / 2^k) / n^k`.
* Class 2 (`pattern132`, `pattern213`, `pattern231`, `pattern312`, denoted `d_{n, k}`):
  `d_{n, k} ~ 2^{n - 2k + 1/2} / (k! * e^n) * n^{n - k}` as `n → ∞`; equivalently
  `d_{n, k} / (2n - 1)‼ ~ (1 / (2^{2k} * k!)) / n^k`.

In particular, for every fixed `k ≥ 1`, both `c_{n, k} / (2n - 1)‼ → 0` and
`d_{n, k} / (2n - 1)‼ → 0`, while for `k = 0` both ratios converge to `1`, meaning a large
uniform random perfect matching avoids every size-3 endhered pattern with high probability.

## Main declarations

* `Papers.arxiv_2404_18802.coeffC`: the asymptotic coefficients `C_k`.
* `Papers.arxiv_2404_18802.hasSum_choose_mul_half_pow_div_factorial`,
  `Papers.arxiv_2404_18802.tsum_choose_mul_half_pow_div_factorial`:
  Vandermonde–exponential identity `∑' s ≥ 1, C(k + s - 1, k) * (1/2)^s / s! = exp(1/2) * C_k`.
* `Papers.arxiv_2404_18802.tendsto_patternDist_pattern321_mul_pow_div_doubleFactorial`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern321`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern321_div_doubleFactorial`,
  `Papers.arxiv_2404_18802.tendsto_patternDist_pattern321_div_doubleFactorial`
  (and corresponding `pattern123` theorems): asymptotics for `c_{n, k}`.
* `Papers.arxiv_2404_18802.term132`,
  `Papers.arxiv_2404_18802.term132_succ_le`,
  `Papers.arxiv_2404_18802.sum_term132_tail_le`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern132_term132`:
  domination of the alternating inclusion-exclusion sum for `d_{n, k}` by its leading term.
* `Papers.arxiv_2404_18802.tendsto_patternDist_pattern132_mul_pow_div_doubleFactorial`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern132`,
  `Papers.arxiv_2404_18802.isEquivalent_patternDist_pattern132_div_doubleFactorial`,
  `Papers.arxiv_2404_18802.tendsto_patternDist_pattern132_div_doubleFactorial`
  (and corresponding `pattern213`, `pattern231`, `pattern312` theorems): asymptotics for `d_{n, k}`.

## Source correspondence

* Section 2.5 (asymptotic formulas for `c_{n, k}` and `d_{n, k}` after `\label{table:132}`)

## Formalization Notes

None.
-/

public section

open scoped Nat Topology Asymptotics

namespace Papers.arxiv_2404_18802

section CoefficientsC

/-- Asymptotic coefficient `C_k` for `c_{n, k} = patternDist pattern321 n k`: `C_0 = 1` and
`C_k = ∑_{s = 1}^k C(k - 1, s - 1) / (2^s * s!)` for `k > 0`. -/
noncomputable def coeffC (k : ℕ) : ℝ :=
  if k = 0 then 1
  else ∑ s ∈ Finset.Icc 1 k, (Nat.choose (k - 1) (s - 1) : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ))

/-- Defining equation for `coeffC`. -/
theorem coeffC_def (k : ℕ) :
    coeffC k =
      if k = 0 then 1
      else ∑ s ∈ Finset.Icc 1 k, (Nat.choose (k - 1) (s - 1) : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)) := by
  rfl

/-- Evaluation of `coeffC` at `0`. -/
@[simp]
theorem coeffC_zero : coeffC 0 = 1 := by
  simp [coeffC_def]

/-- Evaluation of `coeffC k` for `k > 0`. -/
theorem coeffC_pos_eq {k : ℕ} (hk : 0 < k) :
    coeffC k =
      ∑ s ∈ Finset.Icc 1 k, (Nat.choose (k - 1) (s - 1) : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)) := by
  simp [coeffC_def, hk.ne']

/-- Every coefficient `coeffC k` is strictly positive. -/
theorem coeffC_pos (k : ℕ) : 0 < coeffC k := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    rw [coeffC_pos_eq hk_pos]
    have h1_le : (Nat.choose (k - 1) (1 - 1) : ℝ) / ((2 : ℝ) ^ 1 * (1 ! : ℝ)) ≤
        ∑ s ∈ Finset.Icc 1 k, (Nat.choose (k - 1) (s - 1) : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)) :=
      Finset.single_le_sum
        (f := fun s : ℕ ↦ (Nat.choose (k - 1) (s - 1) : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)))
        (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hk_pos⟩)
    have h1_pos : (0 : ℝ) < (Nat.choose (k - 1) (1 - 1) : ℝ) / ((2 : ℝ) ^ 1 * (1 ! : ℝ)) := by
      norm_num
    linarith

end CoefficientsC

section SharedHelpers

private theorem doubleFactorial_odd_succ (m : ℕ) :
    (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
  cases m with
  | zero => rfl
  | succ u =>
    have h : 2 * (u + 1 + 1) - 1 = (2 * (u + 1) - 1) + 2 := by omega
    rw [h, Nat.doubleFactorial_add_two]
    have h1 : 2 * (u + 1) - 1 + 2 = 2 * (u + 1) + 1 := by omega
    rw [h1]

private theorem doubleFactorial_odd_add (m t : ℕ) :
    (2 * (m + t) - 1)‼ =
      (∏ j ∈ Finset.range t, (2 * (m + t) - 1 - 2 * j)) * (2 * m - 1)‼ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hadd : m + (t + 1) = (m + t) + 1 := by omega
    rw [hadd, doubleFactorial_odd_succ, ih, Finset.prod_range_succ']
    have h0 : 2 * (m + t + 1) - 1 - 2 * 0 = 2 * (m + t) + 1 := by omega
    have hshift : ∏ j ∈ Finset.range t, (2 * (m + t + 1) - 1 - 2 * (j + 1)) =
        ∏ j ∈ Finset.range t, (2 * (m + t) - 1 - 2 * j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      omega
    rw [h0, hshift]
    ring

private theorem descFactorial_eq_prod_range (m s : ℕ) :
    m.descFactorial s = ∏ i ∈ Finset.range s, (m - i) := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]

private theorem choose_mul_doubleFactorial_div_doubleFactorial (m s : ℕ) :
    (Nat.choose m s : ℝ) * ((2 * m - 1)‼ : ℝ) / ((2 * (m + s) - 1)‼ : ℝ) =
      (1 / (s ! : ℝ)) *
        ∏ i ∈ Finset.range s, ((m - i : ℕ) : ℝ) / ((2 * (m + s) - 1 - 2 * i : ℕ) : ℝ) := by
  have hdesc : s ! * Nat.choose m s = ∏ i ∈ Finset.range s, (m - i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]
  have hdf := doubleFactorial_odd_add m s
  have hdescR : (s ! : ℝ) * (Nat.choose m s : ℝ) = ∏ i ∈ Finset.range s, ((m - i : ℕ) : ℝ) := by
    exact_mod_cast hdesc
  have hdfR : ((2 * (m + s) - 1)‼ : ℝ) =
      (∏ i ∈ Finset.range s, ((2 * (m + s) - 1 - 2 * i : ℕ) : ℝ)) * ((2 * m - 1)‼ : ℝ) := by
    exact_mod_cast hdf
  have hden_ne : ∀ i ∈ Finset.range s, ((2 * (m + s) - 1 - 2 * i : ℕ) : ℝ) ≠ 0 := by
    intro i hi
    have hi_lt : i < s := Finset.mem_range.mp hi
    have hpos : 0 < 2 * (m + s) - 1 - 2 * i := by omega
    positivity
  have hprod_ne : (∏ i ∈ Finset.range s, ((2 * (m + s) - 1 - 2 * i : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden_ne
  have hs_ne : (s ! : ℝ) ≠ 0 := by positivity
  have hm_ne : ((2 * m - 1)‼ : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib, hdfR, ← hdescR]
  field_simp

private theorem pow_mul_doubleFactorial_div_doubleFactorial (n k : ℕ) (hk : k ≤ n) :
    (n : ℝ) ^ k * ((2 * (n - k) - 1)‼ : ℝ) / ((2 * n - 1)‼ : ℝ) =
      ∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ) := by
  have hdf := doubleFactorial_odd_add (n - k) k
  have hnk : n - k + k = n := Nat.sub_add_cancel hk
  rw [hnk] at hdf
  have hdfR : ((2 * n - 1)‼ : ℝ) =
      (∏ j ∈ Finset.range k, ((2 * n - 1 - 2 * j : ℕ) : ℝ)) * ((2 * (n - k) - 1)‼ : ℝ) := by
    exact_mod_cast hdf
  have hden_ne : ∀ j ∈ Finset.range k, ((2 * n - 1 - 2 * j : ℕ) : ℝ) ≠ 0 := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hpos : 0 < 2 * n - 1 - 2 * j := by omega
    positivity
  have hprod_ne : (∏ j ∈ Finset.range k, ((2 * n - 1 - 2 * j : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hden_ne
  have hnk_ne : ((2 * (n - k) - 1)‼ : ℝ) ≠ 0 := by positivity
  have hpow : (∏ _j ∈ Finset.range k, (n : ℝ)) = (n : ℝ) ^ k := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Finset.prod_div_distrib, hpow, hdfR]
  field_simp

private theorem choose_le_two_pow (n r : ℕ) : Nat.choose n r ≤ 2 ^ n := by
  by_cases h : r ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private theorem patternDist_pattern21_le_doubleFactorial (m : ℕ) :
    patternDist pattern21 m 0 ≤ (2 * m - 1)‼ := by
  rw [patternDist_def]
  calc (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * m)) ↦
          occurrenceCount μ pattern21 = 0).card
      ≤ (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * m)))).card :=
        Finset.card_filter_le _ _
    _ = (2 * m - 1)‼ := by rw [Finset.card_univ, card_perfectMatching_fin_two_mul]

private theorem tendsto_nat_sub_div_two_mul_sub (a b : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n - a : ℕ) : ℝ) / ((2 * n - b : ℕ) : ℝ))
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((n - a : ℕ) : ℝ) / ((2 * n - b : ℕ) : ℝ) =
        (1 - (a : ℝ) / (n : ℝ)) / (2 - (b : ℝ) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (max a b + 1)] with n hn
    have hna : a ≤ n := le_trans (le_max_left a b) (by omega)
    have hnb : b ≤ 2 * n := le_trans (le_max_right a b) (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    rw [Nat.cast_sub hna, Nat.cast_sub hnb]
    push_cast
    field_simp
  refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hnum : Filter.Tendsto (fun n : ℕ ↦ 1 - (a : ℝ) / (n : ℝ)) Filter.atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (a : ℝ))
    rw [mul_zero, sub_zero] at h
    exact h.congr fun n ↦ by rw [mul_one_div]
  have hden : Filter.Tendsto (fun n : ℕ ↦ 2 - (b : ℝ) / (n : ℝ)) Filter.atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.const_mul (b : ℝ))
    rw [mul_zero, sub_zero] at h
    exact h.congr fun n ↦ by rw [mul_one_div]
  exact hnum.div hden (by norm_num)

private theorem isEquivalent_div_doubleFactorial_of_tendsto {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (k : ℕ) (htend : Filter.Tendsto (fun n : ℕ ↦ f n * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 c)) :
    (fun n : ℕ ↦ f n / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ c / (n : ℝ) ^ k) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := htend.div_const c
  rw [div_self hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdf : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
  change f n * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ) / c = f n / ((2 * n - 1)‼ : ℝ) / (c / (n : ℝ) ^ k)
  field_simp

private theorem tendsto_div_doubleFactorial_of_tendsto {f : ℕ → ℝ} {c : ℝ} (k : ℕ)
    (htend : Filter.Tendsto (fun n : ℕ ↦ f n * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun n : ℕ ↦ f n / ((2 * n - 1)‼ : ℝ)) Filter.atTop
      (𝓝 (if k = 0 then c else 0)) := by
  by_cases hk : k = 0
  · subst hk
    simpa using htend
  · simp only [hk, ↓reduceIte]
    have hinv0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n : ℝ)) ^ k) Filter.atTop (𝓝 0) := by
      have h := hinv0.pow k
      rwa [zero_pow hk] at h
    have hmul := htend.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdf : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp

private theorem isEquivalent_stirling_mul_const {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (k : ℕ)
    (htend : Filter.Tendsto (fun n : ℕ ↦ f n * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 c)) :
    f ~[Filter.atTop]
      (fun n : ℕ ↦ c * (Real.sqrt 2 * (2 / Real.exp 1) ^ n * (n : ℝ) ^ n) / (n : ℝ) ^ k) := by
  have heq1 : f ~[Filter.atTop] (fun n : ℕ ↦ c * ((2 * n - 1)‼ : ℝ) / (n : ℝ) ^ k) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h := htend.div_const c
    rw [div_self hc.ne'] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdf : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
    change f n * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ) / c =
      f n / (c * ((2 * n - 1)‼ : ℝ) / (n : ℝ) ^ k)
    field_simp
  have hst := isEquivalent_doubleFactorial_stirling
  have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ c)).mul hst
  have hdiv := hmul.div (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ k))
  exact heq1.trans hdiv

private theorem prod_range_le_pow (f : ℕ → ℝ) (c : ℝ) (m : ℕ)
    (h0 : ∀ i < m, 0 ≤ f i) (hc : 0 ≤ c) (hle : ∀ i < m, f i ≤ c) :
    ∏ i ∈ Finset.range m, f i ≤ c ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    refine mul_le_mul (ih (fun i hi ↦ h0 i (by omega)) (fun i hi ↦ hle i (by omega)))
      (hle m (Nat.lt_succ_self m)) (h0 m (Nat.lt_succ_self m)) (pow_nonneg hc m)

private theorem tendsto_prod_range_half (a b : ℕ → ℕ) (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ∏ i ∈ Finset.range m, ((n - a i : ℕ) : ℝ) / ((2 * n - b i : ℕ) : ℝ))
      Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq :
        (fun n : ℕ ↦
          ∏ i ∈ Finset.range (m + 1), ((n - a i : ℕ) : ℝ) / ((2 * n - b i : ℕ) : ℝ)) =
        (fun n : ℕ ↦
          (∏ i ∈ Finset.range m, ((n - a i : ℕ) : ℝ) / ((2 * n - b i : ℕ) : ℝ)) *
            (((n - a m : ℕ) : ℝ) / ((2 * n - b m : ℕ) : ℝ))) := by
      funext n
      exact Finset.prod_range_succ _ m
    rw [heq, pow_succ]
    exact ih.mul (tendsto_nat_sub_div_two_mul_sub (a m) (b m))

end SharedHelpers

section Class1Asymptotics

/-- Vandermonde–exponential `HasSum` identity for `k > 0`:
`∑_{s ≥ 1} C(k + s - 1, k) * (1 / 2)^s / s! = exp(1 / 2) * coeffC k`. -/
theorem hasSum_choose_mul_half_pow_div_factorial {k : ℕ} (hk : 0 < k) :
    HasSum
      (fun s : ℕ ↦
        if 1 ≤ s then (Nat.choose (k + s - 1) k : ℝ) * (1 / 2 : ℝ) ^ s / (s ! : ℝ) else 0)
      (Real.exp (1 / 2) * coeffC k) := by
  let term : ℕ → ℕ → ℝ := fun j s ↦
    if j ≤ s then
      ((Nat.choose (k - 1) (j - 1) : ℝ) / ((2 : ℝ) ^ j * (j ! : ℝ))) *
        ((1 / 2 : ℝ) ^ (s - j) / ((s - j)! : ℝ))
    else 0
  have hsplit : ∀ s : ℕ,
      (if 1 ≤ s then (Nat.choose (k + s - 1) k : ℝ) * (1 / 2 : ℝ) ^ s / (s ! : ℝ) else 0) =
        ∑ j ∈ Finset.Icc 1 k, term j s := by
    intro s
    by_cases hs : 1 ≤ s
    · simp only [hs, ↓reduceIte]
      have hsum_eq : k + s - 1 = s + (k - 1) := by omega
      rw [hsum_eq, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j i ↦ Nat.choose s j * Nat.choose (k - 1) i) k]
      have hsub_icc : Finset.Icc 1 k ⊆ Finset.range (k + 1) := by
        intro j hj
        have := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      have hsum_icc :
          ∑ j ∈ Finset.range (k + 1), Nat.choose s j * Nat.choose (k - 1) (k - j) =
          ∑ j ∈ Finset.Icc 1 k, Nat.choose (k - 1) (j - 1) * Nat.choose s j := by
        rw [← Finset.sum_subset hsub_icc]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_mem := Finset.mem_Icc.mp hj
          have hsymm : Nat.choose (k - 1) (k - j) = Nat.choose (k - 1) (j - 1) := by
            have h := Nat.choose_symm (n := k - 1) (k := k - j) (by omega)
            have hsub : k - 1 - (k - j) = j - 1 := by omega
            rw [hsub] at h
            exact h.symm
          rw [hsymm, mul_comm]
        · intro j hj hni
          have hj_lt := Finset.mem_range.mp hj
          have hj0 : j = 0 := by
            by_contra hne
            exact hni (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          subst hj0
          rw [Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k), mul_zero]
      rw [hsum_icc]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      by_cases hjs : j ≤ s
      · simp only [hjs, ↓reduceIte]
        have hch_fac : (Nat.choose s j : ℝ) * (j ! : ℝ) * ((s - j)! : ℝ) = (s ! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjs
        have hpow : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (s - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjs]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        have hjf : (j ! : ℝ) ≠ 0 := by positivity
        have hsjf : ((s - j)! : ℝ) ≠ 0 := by positivity
        have hsf : (s ! : ℝ) ≠ 0 := by positivity
        rw [hpow, one_div_pow]
        field_simp
        rw [← hch_fac]
        ring
      · simp only [hjs, ↓reduceIte]
        have hch0 : Nat.choose s j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch0]
    · simp only [hs, ↓reduceIte]
      have hs0 : s = 0 := by omega
      subst hs0
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hnot : ¬ (j ≤ 0) := by omega
      simp [term, hnot]
  have hterm_hasSum : ∀ j ∈ Finset.Icc 1 k,
      HasSum (term j)
        (((Nat.choose (k - 1) (j - 1) : ℝ) / ((2 : ℝ) ^ j * (j ! : ℝ))) * Real.exp (1 / 2)) := by
    intro j _
    have hexp : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m / (m ! : ℝ)) (Real.exp (1 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
    have hmul := hexp.mul_left ((Nat.choose (k - 1) (j - 1) : ℝ) / ((2 : ℝ) ^ j * (j ! : ℝ)))
    rw [← hasSum_nat_add_iff' j]
    have hinit : ∑ i ∈ Finset.range j, term j i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : ¬ (j ≤ i) := not_le_of_gt (Finset.mem_range.mp hi)
      simp [term, hij]
    rw [hinit, sub_zero]
    refine hmul.congr_fun fun m ↦ ?_
    dsimp only [term]
    have hle : j ≤ m + j := Nat.le_add_left j m
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
  have hsum := hasSum_sum hterm_hasSum
  have hrhs : ∑ j ∈ Finset.Icc 1 k,
        ((Nat.choose (k - 1) (j - 1) : ℝ) / ((2 : ℝ) ^ j * (j ! : ℝ))) * Real.exp (1 / 2) =
      Real.exp (1 / 2) * coeffC k := by
    rw [← Finset.sum_mul, ← coeffC_pos_eq hk, mul_comm]
  rw [hrhs] at hsum
  exact hsum.congr_fun hsplit

/-- Vandermonde–exponential `tsum` identity for `k > 0`:
`∑' s ≥ 1, C(k + s - 1, k) * (1 / 2)^s / s! = exp(1 / 2) * coeffC k`. -/
theorem tsum_choose_mul_half_pow_div_factorial {k : ℕ} (hk : 0 < k) :
    ∑' s : ℕ,
        (if 1 ≤ s then (Nat.choose (k + s - 1) k : ℝ) * (1 / 2 : ℝ) ^ s / (s ! : ℝ) else 0) =
      Real.exp (1 / 2) * coeffC k :=
  (hasSum_choose_mul_half_pow_div_factorial hk).tsum_eq

private theorem tendsto_patternDist_pattern321_zero_div_doubleFactorial :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern321 n 0 : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 1) := by
  let g : ℕ → ℕ → ℝ := fun n s ↦
    if s ≤ n / 2 then
      (Nat.choose (n - s) s : ℝ) * (patternDist pattern21 (n - s) 0 : ℝ) / ((2 * n - 1)‼ : ℝ)
    else 0
  let lim : ℕ → ℝ := fun s ↦ Real.exp (-(1 : ℝ) / 2) * ((1 / 2 : ℝ) ^ s / (s ! : ℝ))
  have hhasSum : HasSum lim 1 := by
    have hexp : HasSum (fun s : ℕ ↦ (1 / 2 : ℝ) ^ s / (s ! : ℝ)) (Real.exp (1 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
    have hmul := hexp.mul_left (Real.exp (-(1 : ℝ) / 2))
    have h1 : Real.exp (-(1 : ℝ) / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    rwa [h1] at hmul
  have htsum_eq : ∀ᶠ n : ℕ in Filter.atTop,
      (patternDist pattern321 n 0 : ℝ) / ((2 * n - 1)‼ : ℝ) = ∑' s, g n s := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1)) fun s hs ↦ by
      have : ¬ (s ≤ n / 2) := by
        simp only [Finset.mem_range, not_lt] at hs; omega
      simp [g, this]]
    have hsum_real : (patternDist pattern321 n 0 : ℝ) =
        ∑ s ∈ Finset.range (n / 2 + 1),
          (Nat.choose (n - s) s : ℝ) * (patternDist pattern21 (n - s) 0 : ℝ) := by
      exact_mod_cast patternDist_pattern321_zero hn
    rw [hsum_real, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp [g, hs_le]
  have hfactor : ∀ n s : ℕ, 1 ≤ n → s ≤ n / 2 →
      g n s =
        ((patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ)) *
          ((1 / (s ! : ℝ)) *
            ∏ i ∈ Finset.range s, ((n - s - i : ℕ) : ℝ) / ((2 * n - 1 - 2 * i : ℕ) : ℝ)) := by
    intro n s _ hsn
    simp only [g, hsn, ↓reduceIte]
    have hadd : n - s + s = n := by omega
    have hch := choose_mul_doubleFactorial_div_doubleFactorial (n - s) s
    rw [hadd] at hch
    have hne : ((2 * (n - s) - 1)‼ : ℝ) ≠ 0 := by positivity
    calc (Nat.choose (n - s) s : ℝ) * (patternDist pattern21 (n - s) 0 : ℝ) / ((2 * n - 1)‼ : ℝ)
        = ((patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ)) *
            ((Nat.choose (n - s) s : ℝ) * ((2 * (n - s) - 1)‼ : ℝ) / ((2 * n - 1)‼ : ℝ)) := by
          field_simp
      _ = _ := by rw [hch]
  have hbound_sum : Summable fun s : ℕ ↦ (1 / 2 : ℝ) ^ s / (s ! : ℝ) := by
    simpa using (Real.summable_pow_div_factorial (1 / 2 : ℝ))
  have hle : ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℕ, ‖g n s‖ ≤ (1 / 2 : ℝ) ^ s / (s ! : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn s
    by_cases hsn : s ≤ n / 2
    · rw [hfactor n s hn hsn, norm_mul, norm_mul]
      have h0 : 0 ≤ (patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ) := by
        positivity
      have h1 : 0 ≤ (1 / (s ! : ℝ)) := by positivity
      have h2 : 0 ≤ ∏ i ∈ Finset.range s,
          ((n - s - i : ℕ) : ℝ) / ((2 * n - 1 - 2 * i : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
      have hpat : (patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast patternDist_pattern21_le_doubleFactorial (n - s)
      have hprod : ∏ i ∈ Finset.range s,
            ((n - s - i : ℕ) : ℝ) / ((2 * n - 1 - 2 * i : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
        refine prod_range_le_pow _ (1 / 2) s (fun _ _ ↦ by positivity) (by positivity) fun i hi ↦ ?_
        have hden : (0 : ℝ) < ((2 * n - 1 - 2 * i : ℕ) : ℝ) := by
          have : 0 < 2 * n - 1 - 2 * i := by omega
          positivity
        rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 2)]
        have hineq : (n - s - i) * 2 ≤ 2 * n - 1 - 2 * i := by omega
        have hineqR : ((n - s - i : ℕ) : ℝ) * 2 ≤ ((2 * n - 1 - 2 * i : ℕ) : ℝ) := by
          exact_mod_cast hineq
        linarith
      calc ((patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ)) *
            ((1 / (s ! : ℝ)) *
              ∏ i ∈ Finset.range s, ((n - s - i : ℕ) : ℝ) / ((2 * n - 1 - 2 * i : ℕ) : ℝ))
          ≤ 1 * ((1 / (s ! : ℝ)) * (1 / 2 : ℝ) ^ s) := by gcongr
        _ = (1 / 2 : ℝ) ^ s / (s ! : ℝ) := by ring
    · simp only [g, hsn, ↓reduceIte, norm_zero]
      positivity
  have hpoint : ∀ s : ℕ, Filter.Tendsto (fun n ↦ g n s) Filter.atTop (𝓝 (lim s)) := by
    intro s
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        g n s =
          ((patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ)) *
            ((1 / (s ! : ℝ)) *
              ∏ i ∈ Finset.range s,
                ((n - (s + i) : ℕ) : ℝ) / ((2 * n - (1 + 2 * i) : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * s + 1)] with n hn
      rw [hfactor n s (by omega) (by omega)]
      congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : n - s - i = n - (s + i) := by omega
      have h2 : 2 * n - 1 - 2 * i = 2 * n - (1 + 2 * i) := by omega
      rw [h1, h2]
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n - s) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b + s, fun n hn ↦ by omega⟩
    have h21 : Filter.Tendsto
        (fun n : ℕ ↦ (patternDist pattern21 (n - s) 0 : ℝ) / ((2 * (n - s) - 1)‼ : ℝ))
        Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2))) := by
      have h := (tendsto_patternDist_pattern21_div_doubleFactorial 0).comp hshift
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
      exact h
    have hprod : Filter.Tendsto
        (fun n : ℕ ↦
          ∏ i ∈ Finset.range s, ((n - (s + i) : ℕ) : ℝ) / ((2 * n - (1 + 2 * i) : ℕ) : ℝ))
        Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ s)) :=
      tendsto_prod_range_half (fun i ↦ s + i) (fun i ↦ 1 + 2 * i) s
    have hmul := h21.mul (hprod.const_mul (1 / (s ! : ℝ)))
    have hlim_eq : Real.exp (-(1 : ℝ) / 2) * ((1 / (s ! : ℝ)) * (1 / 2 : ℝ) ^ s) = lim s := by
      dsimp only [lim]
      ring
    rwa [hlim_eq] at hmul
  have htend := tendsto_tsum_of_dominated_convergence hbound_sum hpoint hle
  rw [hhasSum.tsum_eq] at htend
  exact htend.congr' (Filter.EventuallyEq.symm htsum_eq)

/-- Key limit for `pattern321`: for every fixed `k : ℕ`,
`c_{n, k} * n^k / (2n - 1)‼ → C_k / 2^k` as `n → ∞`. -/
theorem tendsto_patternDist_pattern321_mul_pow_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ) * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (coeffC k / (2 : ℝ) ^ k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa using tendsto_patternDist_pattern321_zero_div_doubleFactorial
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    let g : ℕ → ℕ → ℝ := fun n s ↦
      if 1 ≤ s ∧ s ≤ (n - k) / 2 then
        (Nat.choose (k + s - 1) k : ℝ) * (Nat.choose (n - k - s) s : ℝ) *
          (patternDist pattern21 (n - k - s) 0 : ℝ) * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ)
      else 0
    let lim : ℕ → ℝ := fun s ↦
      (Real.exp (-(1 : ℝ) / 2) / (2 : ℝ) ^ k) *
        (if 1 ≤ s then (Nat.choose (k + s - 1) k : ℝ) * (1 / 2 : ℝ) ^ s / (s ! : ℝ) else 0)
    have hhasSum : HasSum lim (coeffC k / (2 : ℝ) ^ k) := by
      have h := (hasSum_choose_mul_half_pow_div_factorial hk_pos).mul_left
        (Real.exp (-(1 : ℝ) / 2) / (2 : ℝ) ^ k)
      have hrhs : (Real.exp (-(1 : ℝ) / 2) / (2 : ℝ) ^ k) * (Real.exp (1 / 2) * coeffC k) =
          coeffC k / (2 : ℝ) ^ k := by
        have hexp : Real.exp (-(1 : ℝ) / 2) * Real.exp (1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        calc (Real.exp (-(1 : ℝ) / 2) / (2 : ℝ) ^ k) * (Real.exp (1 / 2) * coeffC k)
            = (Real.exp (-(1 : ℝ) / 2) * Real.exp (1 / 2)) * (coeffC k / (2 : ℝ) ^ k) := by ring
          _ = coeffC k / (2 : ℝ) ^ k := by rw [hexp, one_mul]
      rwa [hrhs] at h
    have htsum_eq : ∀ᶠ n : ℕ in Filter.atTop,
        (patternDist pattern321 n k : ℝ) * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ) = ∑' s, g n s := by
      filter_upwards [Filter.eventually_ge_atTop (2 * k)] with n hn
      have hn_pos : 0 < n := by omega
      rw [tsum_eq_sum (s := Finset.Icc 1 ((n - k) / 2)) fun s hs ↦ by
        have hnot : ¬ (1 ≤ s ∧ s ≤ (n - k) / 2) := by
          simp only [Finset.mem_Icc] at hs; exact hs
        simp [g, hnot]]
      have hsum_real : (patternDist pattern321 n k : ℝ) =
          ∑ s ∈ Finset.Icc 1 ((n - k) / 2),
            (Nat.choose (k + s - 1) k : ℝ) * (Nat.choose (n - k - s) s : ℝ) *
              (patternDist pattern21 (n - k - s) 0 : ℝ) := by
        exact_mod_cast patternDist_pattern321_succ hn_pos hk_pos
      rw [hsum_real, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_mem := Finset.mem_Icc.mp hs
      simp [g, hs_mem.1, hs_mem.2]
    have hfactor : ∀ n s : ℕ, k ≤ n → 1 ≤ s → s ≤ (n - k) / 2 →
        g n s =
          (Nat.choose (k + s - 1) k : ℝ) *
            ((patternDist pattern21 (n - k - s) 0 : ℝ) / ((2 * (n - k - s) - 1)‼ : ℝ)) *
            (∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ)) *
            ((1 / (s ! : ℝ)) *
              ∏ i ∈ Finset.range s,
                ((n - k - s - i : ℕ) : ℝ) / ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ)) := by
      intro n s hkn hs1 hsn
      simp only [g, hs1, hsn, and_self, ↓reduceIte]
      have hadd : n - k - s + s = n - k := by omega
      have hch := choose_mul_doubleFactorial_div_doubleFactorial (n - k - s) s
      rw [hadd] at hch
      have hpow := pow_mul_doubleFactorial_div_doubleFactorial n k hkn
      have hne1 : ((2 * (n - k - s) - 1)‼ : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * (n - k) - 1)‼ : ℝ) ≠ 0 := by positivity
      have hne3 : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
      calc (Nat.choose (k + s - 1) k : ℝ) * (Nat.choose (n - k - s) s : ℝ) *
            (patternDist pattern21 (n - k - s) 0 : ℝ) * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ)
          = (Nat.choose (k + s - 1) k : ℝ) *
              ((patternDist pattern21 (n - k - s) 0 : ℝ) / ((2 * (n - k - s) - 1)‼ : ℝ)) *
              ((n : ℝ) ^ k * ((2 * (n - k) - 1)‼ : ℝ) / ((2 * n - 1)‼ : ℝ)) *
              ((Nat.choose (n - k - s) s : ℝ) * ((2 * (n - k - s) - 1)‼ : ℝ) /
                ((2 * (n - k) - 1)‼ : ℝ)) := by field_simp
        _ = _ := by rw [hch, hpow]
    have hbound_sum : Summable fun s : ℕ ↦ (2 : ℝ) ^ k / (s ! : ℝ) := by
      have h := (Real.summable_pow_div_factorial (1 : ℝ)).mul_left ((2 : ℝ) ^ k)
      simpa [div_eq_mul_inv] using h
    have hle : ∀ᶠ n : ℕ in Filter.atTop, ∀ s : ℕ, ‖g n s‖ ≤ (2 : ℝ) ^ k / (s ! : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * k)] with n hn s
      by_cases hcond : 1 ≤ s ∧ s ≤ (n - k) / 2
      · have hkn : k ≤ n := by omega
        rw [hfactor n s hkn hcond.1 hcond.2, norm_mul, norm_mul, norm_mul]
        have h0 : 0 ≤ (Nat.choose (k + s - 1) k : ℝ) := by positivity
        have h1 : 0 ≤ (patternDist pattern21 (n - k - s) 0 : ℝ) /
            ((2 * (n - k - s) - 1)‼ : ℝ) := by positivity
        have h2 : 0 ≤ ∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ) :=
          Finset.prod_nonneg fun _ _ ↦ by positivity
        have h3 : 0 ≤ (1 / (s ! : ℝ)) * ∏ i ∈ Finset.range s,
            ((n - k - s - i : ℕ) : ℝ) / ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ) :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2,
          Real.norm_of_nonneg h3]
        have hch_le : (Nat.choose (k + s - 1) k : ℝ) ≤ (2 : ℝ) ^ (k + s) := by
          have h1 : Nat.choose (k + s - 1) k ≤ 2 ^ (k + s - 1) :=
            choose_le_two_pow (k + s - 1) k
          have h2 : 2 ^ (k + s - 1) ≤ 2 ^ (k + s) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast h1.trans h2
        have hpat : (patternDist pattern21 (n - k - s) 0 : ℝ) /
            ((2 * (n - k - s) - 1)‼ : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast patternDist_pattern21_le_doubleFactorial (n - k - s)
        have hprod1 : ∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ) ≤ 1 := by
          calc ∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ)
              ≤ (1 : ℝ) ^ k := by
                refine prod_range_le_pow _ 1 k (fun _ _ ↦ by positivity) (by positivity)
                  fun j hj ↦ ?_
                have hpos : 0 < 2 * n - 1 - 2 * j := by omega
                rw [div_le_one (by positivity)]
                exact_mod_cast (by omega : n ≤ 2 * n - 1 - 2 * j)
            _ = 1 := one_pow k
        have hprod2 : ∏ i ∈ Finset.range s,
              ((n - k - s - i : ℕ) : ℝ) / ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ) ≤
            (1 / 2 : ℝ) ^ s := by
          refine prod_range_le_pow _ (1 / 2) s (fun _ _ ↦ by positivity) (by positivity)
            fun i hi ↦ ?_
          have hden : (0 : ℝ) < ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ) := by
            have : 0 < 2 * (n - k) - 1 - 2 * i := by omega
            positivity
          rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < 2)]
          have hs1 := hcond.1
          have hineq : (n - k - s - i) * 2 ≤ 2 * (n - k) - 1 - 2 * i := by omega
          have hineqR : ((n - k - s - i : ℕ) : ℝ) * 2 ≤
              ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ) := by exact_mod_cast hineq
          linarith
        calc (Nat.choose (k + s - 1) k : ℝ) *
              ((patternDist pattern21 (n - k - s) 0 : ℝ) / ((2 * (n - k - s) - 1)‼ : ℝ)) *
              (∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ)) *
              ((1 / (s ! : ℝ)) * ∏ i ∈ Finset.range s,
                ((n - k - s - i : ℕ) : ℝ) / ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ))
            ≤ (2 : ℝ) ^ (k + s) * 1 * 1 * ((1 / (s ! : ℝ)) * (1 / 2 : ℝ) ^ s) := by gcongr
          _ = (2 : ℝ) ^ k / (s ! : ℝ) := by
              rw [pow_add, one_div_pow]
              field_simp
      · simp only [g, hcond, ↓reduceIte, norm_zero]
        positivity
    have hpoint : ∀ s : ℕ, Filter.Tendsto (fun n ↦ g n s) Filter.atTop (𝓝 (lim s)) := by
      intro s
      by_cases hs1 : 1 ≤ s
      · have hev : ∀ᶠ n : ℕ in Filter.atTop,
            g n s =
              (Nat.choose (k + s - 1) k : ℝ) *
                ((patternDist pattern21 (n - k - s) 0 : ℝ) / ((2 * (n - k - s) - 1)‼ : ℝ)) *
                (∏ j ∈ Finset.range k, ((n - 0 : ℕ) : ℝ) / ((2 * n - (1 + 2 * j) : ℕ) : ℝ)) *
                ((1 / (s ! : ℝ)) * ∏ i ∈ Finset.range s,
                  ((n - (k + s + i) : ℕ) : ℝ) / ((2 * n - (2 * k + 1 + 2 * i) : ℕ) : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop (k + 2 * s)] with n hn
          rw [hfactor n s (by omega) hs1 (by omega)]
          have hp1 : ∏ j ∈ Finset.range k, (n : ℝ) / ((2 * n - 1 - 2 * j : ℕ) : ℝ) =
              ∏ j ∈ Finset.range k,
                ((n - 0 : ℕ) : ℝ) / ((2 * n - (1 + 2 * j) : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have h1 : n - 0 = n := by omega
            have h2 : 2 * n - (1 + 2 * j) = 2 * n - 1 - 2 * j := by omega
            rw [h1, h2]
          have hp2 : ∏ i ∈ Finset.range s,
                ((n - k - s - i : ℕ) : ℝ) / ((2 * (n - k) - 1 - 2 * i : ℕ) : ℝ) =
              ∏ i ∈ Finset.range s,
                ((n - (k + s + i) : ℕ) : ℝ) / ((2 * n - (2 * k + 1 + 2 * i) : ℕ) : ℝ) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have h1 : n - k - s - i = n - (k + s + i) := by omega
            have h2 : 2 * (n - k) - 1 - 2 * i = 2 * n - (2 * k + 1 + 2 * i) := by omega
            rw [h1, h2]
          rw [hp1, hp2]
        refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
        have hshift : Filter.Tendsto (fun n : ℕ ↦ n - k - s) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop_atTop]
          exact fun b ↦ ⟨b + k + s, fun n hn ↦ by omega⟩
        have h21 : Filter.Tendsto
            (fun n : ℕ ↦ (patternDist pattern21 (n - k - s) 0 : ℝ) /
              ((2 * (n - k - s) - 1)‼ : ℝ))
            Filter.atTop (𝓝 (Real.exp (-(1 : ℝ) / 2))) := by
          have h := (tendsto_patternDist_pattern21_div_doubleFactorial 0).comp hshift
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
          exact h
        have hprod1 : Filter.Tendsto
            (fun n : ℕ ↦
              ∏ j ∈ Finset.range k, ((n - 0 : ℕ) : ℝ) / ((2 * n - (1 + 2 * j) : ℕ) : ℝ))
            Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ k)) :=
          tendsto_prod_range_half (fun _ ↦ 0) (fun j ↦ 1 + 2 * j) k
        have hprod2 : Filter.Tendsto
            (fun n : ℕ ↦
              ∏ i ∈ Finset.range s,
                ((n - (k + s + i) : ℕ) : ℝ) / ((2 * n - (2 * k + 1 + 2 * i) : ℕ) : ℝ))
            Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ s)) :=
          tendsto_prod_range_half (fun i ↦ k + s + i) (fun i ↦ 2 * k + 1 + 2 * i) s
        have hmul := (((h21.const_mul (Nat.choose (k + s - 1) k : ℝ)).mul hprod1).mul
          (hprod2.const_mul (1 / (s ! : ℝ))))
        have hlim_eq :
            (Nat.choose (k + s - 1) k : ℝ) * Real.exp (-(1 : ℝ) / 2) * (1 / 2 : ℝ) ^ k *
                ((1 / (s ! : ℝ)) * (1 / 2 : ℝ) ^ s) =
              lim s := by
          dsimp only [lim]
          simp only [hs1, ↓reduceIte, one_div_pow]
          ring
        rwa [hlim_eq] at hmul
      · have hs0 : s = 0 := by omega
        subst hs0
        simp [g, lim]
    have htend := tendsto_tsum_of_dominated_convergence hbound_sum hpoint hle
    rw [hhasSum.tsum_eq] at htend
    exact htend.congr' (Filter.EventuallyEq.symm htsum_eq)

/-- Asymptotic formula for `c_{n, k} = patternDist pattern321 n k`: for fixed `k : ℕ`,
`c_{n, k} ~ √2 * coeffC k * (2 * n)^{n - k} / e^n` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern321 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt 2 * coeffC k *
        ((2 * (n : ℝ)) ^ ((n : ℝ) - (k : ℝ)) / Real.exp (n : ℝ))) := by
  have hc_pos : 0 < coeffC k / (2 : ℝ) ^ k := div_pos (coeffC_pos k) (by positivity)
  have hst := isEquivalent_stirling_mul_const hc_pos k
    (tendsto_patternDist_pattern321_mul_pow_div_doubleFactorial k)
  refine hst.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hrpow2 : (2 : ℝ) ^ ((n : ℝ) - (k : ℝ)) = (2 : ℝ) ^ n / (2 : ℝ) ^ k := by
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast]
  have hrpown : (n : ℝ) ^ ((n : ℝ) - (k : ℝ)) = (n : ℝ) ^ n / (n : ℝ) ^ k := by
    rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hn_pos.le, hrpow2, hrpown, div_pow, ← hexp]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hnk : (n : ℝ) ^ k ≠ 0 := by positivity
  have he : (Real.exp 1) ^ n ≠ 0 := by positivity
  field_simp

/-- Asymptotic formula for `patternDist pattern123 n k`: for fixed `k : ℕ`,
`patternDist pattern123 n k ~ √2 * coeffC k * (2 * n)^{n - k} / e^n` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern123 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern123 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt 2 * coeffC k *
        ((2 * (n : ℝ)) ^ ((n : ℝ) - (k : ℝ)) / Real.exp (n : ℝ))) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern123 n k : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ)) := by
    funext n
    rw [← patternDist_size3_class1]
  rw [heq]
  exact isEquivalent_patternDist_pattern321 k

/-- Relative asymptotic for `pattern321`: for fixed `k : ℕ`,
`patternDist pattern321 n k / (2 * n - 1)‼ ~ (coeffC k / 2^k) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern321_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (coeffC k / (2 : ℝ) ^ k) / (n : ℝ) ^ k) :=
  isEquivalent_div_doubleFactorial_of_tendsto (div_pos (coeffC_pos k) (by positivity)) k
    (tendsto_patternDist_pattern321_mul_pow_div_doubleFactorial k)

/-- Relative asymptotic for `pattern123`: for fixed `k : ℕ`,
`patternDist pattern123 n k / (2 * n - 1)‼ ~ (coeffC k / 2^k) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern123_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern123 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (coeffC k / (2 : ℝ) ^ k) / (n : ℝ) ^ k) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern123 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) := by
    funext n
    rw [← patternDist_size3_class1]
  rw [heq]
  exact isEquivalent_patternDist_pattern321_div_doubleFactorial k

/-- High-probability avoidance for `pattern321`:
`patternDist pattern321 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern321_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern321 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  have h := tendsto_div_doubleFactorial_of_tendsto k
    (tendsto_patternDist_pattern321_mul_pow_div_doubleFactorial k)
  have heq : (if k = 0 then coeffC k / (2 : ℝ) ^ k else 0) = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rwa [heq] at h

/-- High-probability avoidance for `pattern123`:
`patternDist pattern123 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern123_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern123 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  simpa only [← patternDist_size3_class1] using
    tendsto_patternDist_pattern321_div_doubleFactorial k

end Class1Asymptotics

section Class2Asymptotics

/-- Magnitude of the `r`-th term in the alternating inclusion-exclusion sum for
`d_{n, k} = patternDist pattern132 n k`: `C(r, k) * C(n - 2r, r) * (2(n - 2r) - 1)‼`. -/
noncomputable def term132 (n k r : ℕ) : ℝ :=
  ((Nat.choose r k * Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ : ℕ) : ℝ)

/-- Defining equation for `term132`. -/
theorem term132_def (n k r : ℕ) :
    term132 n k r =
      ((Nat.choose r k * Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ : ℕ) : ℝ) := by
  rfl

private theorem nat_term132_step_le {n k r : ℕ} (hkr : k ≤ r) (hrn : 3 * (r + 1) ≤ n) :
    (r + 1 - k) * (2 * n - 4 * r - 1) * (2 * n - 4 * r - 3) *
        (Nat.choose (r + 1) k * Nat.choose (n - 2 * (r + 1)) (r + 1) *
          (2 * (n - 2 * (r + 1)) - 1)‼) ≤
      (r + 1) * (n - 3 * r - 2) *
        (Nat.choose r k * Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼) := by
  have h1 : (r + 1 - k) * Nat.choose (r + 1) k = (r + 1) * Nat.choose r k := by
    have h := Nat.choose_mul_succ_eq r k
    linarith
  have h2_eq : Nat.choose (n - 2 * (r + 1)) (r + 1) * (r + 1) =
      Nat.choose (n - 2 * (r + 1)) r * (n - 3 * r - 2) := by
    rw [Nat.choose_succ_right_eq]
    congr 1
    omega
  have h2_le : Nat.choose (n - 2 * (r + 1)) (r + 1) ≤
      (n - 3 * r - 2) * Nat.choose (n - 2 * r) r := by
    calc Nat.choose (n - 2 * (r + 1)) (r + 1)
        ≤ Nat.choose (n - 2 * (r + 1)) (r + 1) * (r + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
      _ = Nat.choose (n - 2 * (r + 1)) r * (n - 3 * r - 2) := h2_eq
      _ = (n - 3 * r - 2) * Nat.choose (n - 2 * (r + 1)) r := mul_comm _ _
      _ ≤ (n - 3 * r - 2) * Nat.choose (n - 2 * r) r := by
          refine Nat.mul_le_mul_left _ ?_
          have hadd : n - 2 * (r + 1) + 2 = n - 2 * r := by omega
          simpa [hadd] using Nat.choose_le_add (n - 2 * (r + 1)) 2 r
  have h3 : (2 * (n - 2 * r) - 1)‼ =
      (2 * n - 4 * r - 1) * (2 * n - 4 * r - 3) * (2 * (n - 2 * (r + 1)) - 1)‼ := by
    have ha : 2 * (n - 2 * r) - 1 = (2 * (n - 2 * (r + 1)) - 1 + 2) + 2 := by omega
    have hb : 2 * (n - 2 * (r + 1)) - 1 + 2 = 2 * n - 4 * r - 3 := by omega
    have hc : 2 * n - 4 * r - 3 + 2 = 2 * n - 4 * r - 1 := by omega
    rw [ha, Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two, hb, hc]
    ring
  calc (r + 1 - k) * (2 * n - 4 * r - 1) * (2 * n - 4 * r - 3) *
        (Nat.choose (r + 1) k * Nat.choose (n - 2 * (r + 1)) (r + 1) *
          (2 * (n - 2 * (r + 1)) - 1)‼)
      = ((r + 1 - k) * Nat.choose (r + 1) k) *
          ((2 * n - 4 * r - 1) * (2 * n - 4 * r - 3) * (2 * (n - 2 * (r + 1)) - 1)‼) *
          Nat.choose (n - 2 * (r + 1)) (r + 1) := by ring
    _ = ((r + 1) * Nat.choose r k) * (2 * (n - 2 * r) - 1)‼ *
          Nat.choose (n - 2 * (r + 1)) (r + 1) := by rw [h1, h3]
    _ ≤ ((r + 1) * Nat.choose r k) * (2 * (n - 2 * r) - 1)‼ *
          ((n - 3 * r - 2) * Nat.choose (n - 2 * r) r) :=
        Nat.mul_le_mul_left _ h2_le
    _ = (r + 1) * (n - 3 * r - 2) *
          (Nat.choose r k * Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼) := by ring

/-- Consecutive-term domination for `term132`: for `k ≤ r` and `3 * (r + 1) ≤ n`,
`term132 n k (r + 1) ≤ (3 * (k + 1) / (2 * n)) * term132 n k r`. -/
theorem term132_succ_le {n k r : ℕ} (hkr : k ≤ r) (hrn : 3 * (r + 1) ≤ n) :
    term132 n k (r + 1) ≤ (3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k r := by
  have hnat : ((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
        ((2 * n - 4 * r - 3 : ℕ) : ℝ) * term132 n k (r + 1) ≤
      ((r + 1 : ℕ) : ℝ) * ((n - 3 * r - 2 : ℕ) : ℝ) * term132 n k r := by
    simp only [term132_def]
    exact_mod_cast nat_term132_step_le hkr hrn
  have h1 : (r + 1 : ℕ) ≤ (k + 1) * (r + 1 - k) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkr
    have hsub : k + t + 1 - k = t + 1 := by omega
    rw [hsub]
    calc k + t + 1 ≤ k * t + k + t + 1 := by omega
      _ = (k + 1) * (t + 1) := by ring
  have h1R : ((r + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((r + 1 - k : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2R : ((n - 3 * r - 2 : ℕ) : ℝ) ≤ ((2 * n - 4 * r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 3 * r - 2 ≤ 2 * n - 4 * r - 1)
  have h3_nat : 2 * n ≤ 3 * (2 * n - 4 * r - 3) := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have h3R : (1 : ℝ) ≤ 3 * ((2 * n - 4 * r - 3 : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast h3_nat
  have hfac_pos : 0 < ((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
      ((2 * n - 4 * r - 3 : ℕ) : ℝ) := by
    have ha : 0 < r + 1 - k := by omega
    have hb : 0 < 2 * n - 4 * r - 1 := by omega
    have hc : 0 < 2 * n - 4 * r - 3 := by omega
    positivity
  have hterm_nonneg : 0 ≤ term132 n k r := by
    simp only [term132_def]
    positivity
  have hchain :
      (((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
          ((2 * n - 4 * r - 3 : ℕ) : ℝ)) * term132 n k (r + 1) ≤
        (((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
            ((2 * n - 4 * r - 3 : ℕ) : ℝ)) *
          ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k r) := by
    calc ((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
          ((2 * n - 4 * r - 3 : ℕ) : ℝ) * term132 n k (r + 1)
        ≤ ((r + 1 : ℕ) : ℝ) * ((n - 3 * r - 2 : ℕ) : ℝ) * term132 n k r := hnat
      _ ≤ (((k : ℝ) + 1) * ((r + 1 - k : ℕ) : ℝ)) *
            ((2 * n - 4 * r - 1 : ℕ) : ℝ) * term132 n k r := by gcongr
      _ ≤ (((k : ℝ) + 1) * ((r + 1 - k : ℕ) : ℝ)) *
            ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
            ((3 * ((2 * n - 4 * r - 3 : ℕ) : ℝ) / (2 * (n : ℝ))) * term132 n k r) := by
          have := mul_le_mul_of_nonneg_right h3R hterm_nonneg
          rw [one_mul] at this
          gcongr
      _ = (((r + 1 - k : ℕ) : ℝ) * ((2 * n - 4 * r - 1 : ℕ) : ℝ) *
              ((2 * n - 4 * r - 3 : ℕ) : ℝ)) *
            ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k r) := by ring
  exact le_of_mul_le_mul_left hchain hfac_pos

private theorem sum_quarter_pow_le (m : ℕ) :
    ∑ t ∈ Finset.range m, (1 / 4 : ℝ) ^ t ≤ 4 / 3 := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hpow : ∑ t ∈ Finset.range m, (1 / 4 : ℝ) ^ (t + 1) =
        (1 / 4 : ℝ) * ∑ t ∈ Finset.range m, (1 / 4 : ℝ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_succ']
    rw [hpow]
    linarith

/-- Tail bound for the alternating sum of `term132`: for `n ≥ 12 * (k + 1)`,
`∑_{r = k + 1}^{⌊n/3⌋} term132 n k r ≤ (2 * (k + 1) / n) * term132 n k k`. -/
theorem sum_term132_tail_le {n k : ℕ} (hn : 12 * (k + 1) ≤ n) :
    ∑ r ∈ Finset.Icc (k + 1) (n / 3), term132 n k r ≤
      (2 * ((k : ℝ) + 1) / (n : ℝ)) * term132 n k k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hq_le : 3 * ((k : ℝ) + 1) / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 12 * (k + 1) ≤ n := hn
    have h1R : 12 * ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hstep : ∀ t : ℕ, 3 * (k + 1 + t) ≤ n →
      term132 n k (k + 1 + t) ≤
        (1 / 4 : ℝ) ^ t * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) := by
    intro t
    induction t with
    | zero =>
      intro ht
      simp only [Nat.add_zero, pow_zero, one_mul]
      exact term132_succ_le le_rfl ht
    | succ t ih =>
      intro ht
      have h1 := term132_succ_le (n := n) (k := k) (r := k + 1 + t) (by omega) ht
      have iht := ih (by omega)
      have hterm_nonneg : 0 ≤ term132 n k (k + 1 + t) := by
        simp only [term132_def]
        positivity
      calc term132 n k (k + 1 + (t + 1))
          ≤ (3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k (k + 1 + t) := h1
        _ ≤ (1 / 4 : ℝ) * term132 n k (k + 1 + t) :=
            mul_le_mul_of_nonneg_right hq_le hterm_nonneg
        _ ≤ (1 / 4 : ℝ) *
              ((1 / 4 : ℝ) ^ t * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k)) := by
            gcongr
        _ = (1 / 4 : ℝ) ^ (t + 1) * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) := by
            rw [pow_succ']
            ring
  have hIcc : Finset.Icc (k + 1) (n / 3) =
      (Finset.range (n / 3 + 1 - (k + 1))).map (addLeftEmbedding (k + 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨r - (k + 1), by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  have hsum_le :
      ∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)), term132 n k (k + 1 + t) ≤
        ∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)),
          (1 / 4 : ℝ) ^ t * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt := Finset.mem_range.mp ht
    exact hstep t (by omega)
  have hterm_nonneg : 0 ≤ term132 n k k := by simp only [term132_def]; positivity
  have hc_nonneg : 0 ≤ (3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k := by positivity
  calc ∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)), term132 n k (addLeftEmbedding (k + 1) t)
      = ∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)), term132 n k (k + 1 + t) := rfl
    _ ≤ ∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)),
          (1 / 4 : ℝ) ^ t * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) := hsum_le
    _ = (∑ t ∈ Finset.range (n / 3 + 1 - (k + 1)), (1 / 4 : ℝ) ^ t) *
          ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) := by rw [← Finset.sum_mul]
    _ ≤ (4 / 3 : ℝ) * ((3 * ((k : ℝ) + 1) / (2 * (n : ℝ))) * term132 n k k) :=
        mul_le_mul_of_nonneg_right (sum_quarter_pow_le _) hc_nonneg
    _ = (2 * ((k : ℝ) + 1) / (n : ℝ)) * term132 n k k := by ring

/-- Leading-term equivalence for `d_{n, k}`: `patternDist pattern132 n k ~ term132 n k k` as
`n → ∞`. -/
theorem isEquivalent_patternDist_pattern132_term132 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ term132 n k k) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(patternDist pattern132 n k : ℝ) / term132 n k k - 1‖ ≤
        2 * ((k : ℝ) + 1) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (12 * (k + 1))] with n hn
    have hk_le : k ≤ n / 3 := by omega
    have hsplit_icc : Finset.Icc k (n / 3) = insert k (Finset.Icc (k + 1) (n / 3)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Icc (k + 1) (n / 3) := by
      simp only [Finset.mem_Icc]
      omega
    have hsum_real : (patternDist pattern132 n k : ℝ) =
        ∑ r ∈ Finset.Icc k (n / 3), (-1 : ℝ) ^ (r - k) * term132 n k r := by
      have hZ := patternDist_pattern132_eq_alternating_sum n k
      have hR : (patternDist pattern132 n k : ℝ) =
          ∑ r ∈ Finset.Icc k (n / 3),
            ((-1 : ℤ) ^ (r - k) * (Nat.choose r k : ℤ) *
              (Nat.choose (n - 2 * r) r : ℤ) * ((2 * (n - 2 * r) - 1)‼ : ℤ) : ℝ) := by
        exact_mod_cast hZ
      rw [hR]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [term132_def]
      push_cast
      ring
    rw [hsplit_icc, Finset.sum_insert hk_not, Nat.sub_self, pow_zero, one_mul] at hsum_real
    have hterm_pos : 0 < term132 n k k := by
      simp only [term132_def, Nat.choose_self, one_mul]
      have hch : 0 < Nat.choose (n - 2 * k) k := Nat.choose_pos (by omega)
      positivity
    rw [Real.norm_eq_abs, hsum_real, add_div, div_self hterm_pos.ne', add_sub_cancel_left]
    have htail_abs :
        |∑ r ∈ Finset.Icc (k + 1) (n / 3), (-1 : ℝ) ^ (r - k) * term132 n k r| ≤
          ∑ r ∈ Finset.Icc (k + 1) (n / 3), term132 n k r := by
      calc |∑ r ∈ Finset.Icc (k + 1) (n / 3), (-1 : ℝ) ^ (r - k) * term132 n k r|
          ≤ ∑ r ∈ Finset.Icc (k + 1) (n / 3), |(-1 : ℝ) ^ (r - k) * term132 n k r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ Finset.Icc (k + 1) (n / 3), term132 n k r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hr_nonneg : 0 ≤ term132 n k r := by simp only [term132_def]; positivity
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hr_nonneg]
    rw [abs_div, abs_of_pos hterm_pos, div_le_iff₀ hterm_pos]
    exact htail_abs.trans (sum_term132_tail_le hn)
  have hzero : Filter.Tendsto (fun n : ℕ ↦ 2 * ((k : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 * ((k : ℝ) + 1))
    rw [mul_zero] at h
    exact h.congr fun n ↦ by rw [mul_one_div]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hzero

/-- Key limit for `pattern132`: for every fixed `k : ℕ`,
`d_{n, k} * n^k / (2n - 1)‼ → 1 / (2^{2k} * k!)` as `n → ∞`. -/
theorem tendsto_patternDist_pattern132_mul_pow_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ)))) := by
  have hterm_tend : Filter.Tendsto
      (fun n : ℕ ↦ term132 n k k * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ)))) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        term132 n k k * (n : ℝ) ^ k / ((2 * n - 1)‼ : ℝ) =
          (1 / (k ! : ℝ)) *
            (∏ j ∈ Finset.range k, ((n - 0 : ℕ) : ℝ) / ((2 * n - (1 + 2 * j) : ℕ) : ℝ)) *
            (∏ i ∈ Finset.range k,
              ((n - (2 * k + i) : ℕ) : ℝ) / ((2 * n - (1 + 2 * (k + i)) : ℕ) : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (3 * k)] with n hn
      have hdesc : (k ! : ℝ) * (Nat.choose (n - 2 * k) k : ℝ) =
          ∏ i ∈ Finset.range k, ((n - (2 * k + i) : ℕ) : ℝ) := by
        have hnat : k ! * Nat.choose (n - 2 * k) k = ∏ i ∈ Finset.range k, (n - (2 * k + i)) := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]
          refine Finset.prod_congr rfl fun i _ ↦ by omega
        exact_mod_cast hnat
      have hdf := doubleFactorial_odd_add (n - 2 * k) (2 * k)
      have hnk : n - 2 * k + 2 * k = n := by omega
      rw [hnk] at hdf
      have hdfR : ((2 * n - 1)‼ : ℝ) =
          (∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - 2 * j : ℕ) : ℝ)) *
            ((2 * (n - 2 * k) - 1)‼ : ℝ) := by
        exact_mod_cast hdf
      have hprod_split :
          (∏ j ∈ Finset.range (2 * k), ((2 * n - 1 - 2 * j : ℕ) : ℝ)) =
            (∏ j ∈ Finset.range k, ((2 * n - (1 + 2 * j) : ℕ) : ℝ)) *
              (∏ i ∈ Finset.range k, ((2 * n - (1 + 2 * (k + i)) : ℕ) : ℝ)) := by
        rw [two_mul k, Finset.prod_range_add]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; omega
        · refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; omega
      have hpow : (∏ _j ∈ Finset.range k, ((n - 0 : ℕ) : ℝ)) = (n : ℝ) ^ k := by
        simp [Finset.prod_const, Finset.card_range]
      have hden1 : (∏ j ∈ Finset.range k, ((2 * n - (1 + 2 * j) : ℕ) : ℝ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
        have hj_lt := Finset.mem_range.mp hj
        have : 0 < 2 * n - (1 + 2 * j) := by omega
        positivity
      have hden2 : (∏ i ∈ Finset.range k, ((2 * n - (1 + 2 * (k + i)) : ℕ) : ℝ)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        have : 0 < 2 * n - (1 + 2 * (k + i)) := by omega
        positivity
      have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
      have hdf_ne : ((2 * (n - 2 * k) - 1)‼ : ℝ) ≠ 0 := by positivity
      have hdf2_ne : ((2 * n - 1)‼ : ℝ) ≠ 0 := by positivity
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib, hpow, ← hdesc]
      simp only [term132_def, Nat.choose_self, one_mul, Nat.cast_mul]
      rw [hdfR, hprod_split]
      field_simp
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) ?_
    have hp1 : Filter.Tendsto
        (fun n : ℕ ↦
          ∏ j ∈ Finset.range k, ((n - 0 : ℕ) : ℝ) / ((2 * n - (1 + 2 * j) : ℕ) : ℝ))
        Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ k)) :=
      tendsto_prod_range_half (fun _ ↦ 0) (fun j ↦ 1 + 2 * j) k
    have hp2 : Filter.Tendsto
        (fun n : ℕ ↦
          ∏ i ∈ Finset.range k,
            ((n - (2 * k + i) : ℕ) : ℝ) / ((2 * n - (1 + 2 * (k + i)) : ℕ) : ℝ))
        Filter.atTop (𝓝 ((1 / 2 : ℝ) ^ k)) :=
      tendsto_prod_range_half (fun i ↦ 2 * k + i) (fun i ↦ 1 + 2 * (k + i)) k
    have hmul := ((hp1.const_mul (1 / (k ! : ℝ))).mul hp2)
    have hlim : (1 / (k ! : ℝ)) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k =
        1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ)) := by
      rw [one_div_pow, two_mul, pow_add]
      ring
    rwa [hlim] at hmul
  have hequiv := isEquivalent_patternDist_pattern132_term132 k
  have hterm_nz : ∀ᶠ n : ℕ in Filter.atTop, term132 n k k ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop (3 * k)] with n hn
    simp only [term132_def, Nat.choose_self, one_mul]
    have hch : 0 < Nat.choose (n - 2 * k) k := Nat.choose_pos (by omega)
    positivity
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / term132 n k k) Filter.atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hterm_nz).mp hequiv
  have hcomb := hratio.mul hterm_tend
  rw [one_mul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hterm_nz] with n hnz
  field_simp

/-- Asymptotic formula for `patternDist pattern132 n k`: for fixed `k : ℕ`,
`patternDist pattern132 n k ~ 2^{n - 2k + 1 / 2} / (k! * e^n) * n^{n - k}` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern132 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ) + 1 / 2) / ((k ! : ℝ) * Real.exp (n : ℝ)) *
          (n : ℝ) ^ ((n : ℝ) - (k : ℝ))) := by
  have hc_pos : 0 < 1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ)) := by positivity
  have hst := isEquivalent_stirling_mul_const hc_pos k
    (tendsto_patternDist_pattern132_mul_pow_div_doubleFactorial k)
  refine hst.congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hrpow2 : (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ) + 1 / 2) =
      ((2 : ℝ) ^ n / (2 : ℝ) ^ (2 * k)) * Real.sqrt 2 := by
    have harg : (n : ℝ) - 2 * (k : ℝ) + 1 / 2 = ((n : ℝ) - (2 * k : ℕ)) + (1 / 2 : ℝ) := by
      push_cast
      ring
    rw [harg, Real.rpow_add (by positivity), Real.rpow_sub (by positivity), Real.rpow_natCast,
      Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hrpown : (n : ℝ) ^ ((n : ℝ) - (k : ℝ)) = (n : ℝ) ^ n / (n : ℝ) ^ k := by
    rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_natCast]
  rw [hrpow2, hrpown, div_pow, ← hexp]
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hnk : (n : ℝ) ^ k ≠ 0 := by positivity
  have he : (Real.exp 1) ^ n ≠ 0 := by positivity
  field_simp

/-- Relative asymptotic for `pattern132`: for fixed `k : ℕ`,
`patternDist pattern132 n k / (2 * n - 1)‼ ~ (1 / (2^{2k} * k!)) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern132_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ))) / (n : ℝ) ^ k) :=
  isEquivalent_div_doubleFactorial_of_tendsto (by positivity) k
    (tendsto_patternDist_pattern132_mul_pow_div_doubleFactorial k)

/-- High-probability avoidance for `pattern132`:
`patternDist pattern132 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern132_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  have h := tendsto_div_doubleFactorial_of_tendsto k
    (tendsto_patternDist_pattern132_mul_pow_div_doubleFactorial k)
  have heq :
      (if k = 0 then 1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ)) else 0) = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rwa [heq] at h

/-- Asymptotic formula for `patternDist pattern213 n k`: for fixed `k : ℕ`,
`patternDist pattern213 n k ~ 2^{n - 2k + 1 / 2} / (k! * e^n) * n^{n - k}` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern213 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern213 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ) + 1 / 2) / ((k ! : ℝ) * Real.exp (n : ℝ)) *
          (n : ℝ) ^ ((n : ℝ) - (k : ℝ))) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern213 n k : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).1]
  rw [heq]
  exact isEquivalent_patternDist_pattern132 k

/-- Asymptotic formula for `patternDist pattern231 n k`: for fixed `k : ℕ`,
`patternDist pattern231 n k ~ 2^{n - 2k + 1 / 2} / (k! * e^n) * n^{n - k}` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern231 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern231 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ) + 1 / 2) / ((k ! : ℝ) * Real.exp (n : ℝ)) *
          (n : ℝ) ^ ((n : ℝ) - (k : ℝ))) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern231 n k : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).2.1]
  rw [heq]
  exact isEquivalent_patternDist_pattern132 k

/-- Asymptotic formula for `patternDist pattern312 n k`: for fixed `k : ℕ`,
`patternDist pattern312 n k ~ 2^{n - 2k + 1 / 2} / (k! * e^n) * n^{n - k}` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern312 (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern312 n k : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        (2 : ℝ) ^ ((n : ℝ) - 2 * (k : ℝ) + 1 / 2) / ((k ! : ℝ) * Real.exp (n : ℝ)) *
          (n : ℝ) ^ ((n : ℝ) - (k : ℝ))) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern312 n k : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).2.2]
  rw [heq]
  exact isEquivalent_patternDist_pattern132 k

/-- Relative asymptotic for `pattern213`: for fixed `k : ℕ`,
`patternDist pattern213 n k / (2 * n - 1)‼ ~ (1 / (2^{2k} * k!)) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern213_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern213 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ))) / (n : ℝ) ^ k) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern213 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).1]
  rw [heq]
  exact isEquivalent_patternDist_pattern132_div_doubleFactorial k

/-- Relative asymptotic for `pattern231`: for fixed `k : ℕ`,
`patternDist pattern231 n k / (2 * n - 1)‼ ~ (1 / (2^{2k} * k!)) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern231_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern231 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ))) / (n : ℝ) ^ k) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern231 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).2.1]
  rw [heq]
  exact isEquivalent_patternDist_pattern132_div_doubleFactorial k

/-- Relative asymptotic for `pattern312`: for fixed `k : ℕ`,
`patternDist pattern312 n k / (2 * n - 1)‼ ~ (1 / (2^{2k} * k!)) / n^k` as `n → ∞`. -/
theorem isEquivalent_patternDist_pattern312_div_doubleFactorial (k : ℕ) :
    (fun n : ℕ ↦ (patternDist pattern312 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / ((2 : ℝ) ^ (2 * k) * (k ! : ℝ))) / (n : ℝ) ^ k) := by
  have heq : (fun n : ℕ ↦ (patternDist pattern312 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) =
      (fun n : ℕ ↦ (patternDist pattern132 n k : ℝ) / ((2 * n - 1)‼ : ℝ)) := by
    funext n
    rw [← (patternDist_size3_class2 n k).2.2]
  rw [heq]
  exact isEquivalent_patternDist_pattern132_div_doubleFactorial k

/-- High-probability avoidance for `pattern213`:
`patternDist pattern213 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern213_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern213 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  simpa only [← (patternDist_size3_class2 _ k).1] using
    tendsto_patternDist_pattern132_div_doubleFactorial k

/-- High-probability avoidance for `pattern231`:
`patternDist pattern231 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern231_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern231 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  simpa only [← (patternDist_size3_class2 _ k).2.1] using
    tendsto_patternDist_pattern132_div_doubleFactorial k

/-- High-probability avoidance for `pattern312`:
`patternDist pattern312 n k / (2 * n - 1)‼ → 1` when `k = 0` and `→ 0` when `k ≥ 1` as
`n → ∞`. -/
theorem tendsto_patternDist_pattern312_div_doubleFactorial (k : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (patternDist pattern312 n k : ℝ) / ((2 * n - 1)‼ : ℝ))
      Filter.atTop (𝓝 (if k = 0 then 1 else 0)) := by
  simpa only [← (patternDist_size3_class2 _ k).2.2] using
    tendsto_patternDist_pattern132_div_doubleFactorial k

end Class2Asymptotics

end Papers.arxiv_2404_18802
