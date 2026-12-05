module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.EpochWindow

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Epoch Remainder and Infinite-Memory Counter Bias (`lem:gammaB`, `lem:biasmall`)

Formalization of Lemmas `lem:gammaB` and `lem:biasmall` (Section 3.3) in Tomer Berg,
Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

- `gammaExpect`, `lem_gammaB_general`, `lem_gammaB`:
  `|E[g(log₂ N_X) + φ(N_X)]| ≤ 10^{-5} + min {1, C · n^{-(c-1)/2 + v_n(1/2)}}`.
- `infCounterExpect`, `centeredInfCounterExpect`, `infCounterExpect_summable`,
  `infCounterExpect_eq`, `lem_biasmall_general`, `lem_biasmall`:
  `|E[C̄_{N_X}^∞] + H(p)| ≤ 10^{-5} + φ_c(n)`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Lemma `lem:gammaB`: Morris Remainder Bound on `E[g(log₂ N_X) + φ(N_X)]` -/

section GammaBound

/-- Expected periodic plus de-Poissonization Morris remainder `E[g(log₂ N_X) + φ(N_X)]`. -/
def gammaExpect {X : Type*} [Fintype X] (M : ℕ) (p : PMF X) : ℝ :=
  ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
    ∑ k ∈ Finset.range m,
      (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
        (k + 1)).toReal *
        (flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ)) + flajoletPhi (k + 1))

lemma gammaExpect_def {X : Type*} [Fintype X] (M : ℕ) (p : PMF X) :
    gammaExpect M p =
      ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ k ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
            (k + 1)).toReal *
            (flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ)) + flajoletPhi (k + 1)) := by
  rfl

lemma sum_windowCount_range_eq_one {m : ℕ} (hm : 1 ≤ m) {px : ℝ}
    (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    ∑ k ∈ Finset.range m, (windowCountPMF m px h0 h1 (k + 1)).toReal = 1 := by
  have hm_eq : m = (m - 1) + 1 := by omega
  calc ∑ k ∈ Finset.range m, (windowCountPMF m px h0 h1 (k + 1)).toReal
      = ∑ k ∈ Finset.range m,
          ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) :=
        Finset.sum_congr rfl fun k hk ↦
          windowCountPMF_toReal_succ hm (Finset.mem_range.mp hk) h0 h1
    _ = ∑ k ∈ Finset.range ((m - 1) + 1),
          px ^ k * (1 - px) ^ (m - 1 - k) * ((m - 1).choose k : ℝ) := by
        rw [← hm_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (px + (1 - px)) ^ (m - 1) := (add_pow px (1 - px) (m - 1)).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma sum_binom_mul_inv_le' {m : ℕ} (hm : 1 ≤ m) {px : ℝ}
    (hpx0 : 0 < px) (hpx1 : px ≤ 1) :
    ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      1 / ((m : ℝ) * px) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) * px ≠ 0 := (mul_pos hm_pos hpx0).ne'
  rw [le_div_iff₀ (mul_pos hm_pos hpx0), Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
        (1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) * px) =
      (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
    intro k _
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hch : (m : ℝ) * ((m - 1).choose k : ℝ) =
        (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : m * (m - 1).choose k = m.choose (k + 1) * (k + 1) := by
        have h := Nat.add_one_mul_choose_eq (m - 1) k
        rwa [Nat.sub_add_cancel hm] at h
      exact_mod_cast hnat
    calc ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
          (1 / ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) * px)
        = (((m : ℝ) * ((m - 1).choose k : ℝ)) / ((k + 1 : ℕ) : ℝ)) *
            (px ^ (k + 1) * (1 - px) ^ (m - (k + 1))) := by
          rw [pow_succ, show m - 1 - k = m - (k + 1) by omega]; ring
      _ = (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
          rw [hch, mul_div_cancel_right₀ _ hk1_ne]; ring
  rw [Finset.sum_congr rfl hterm]
  have hfull : ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j) = 1 := by
    calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j)
        = ∑ j ∈ Finset.range (m + 1), px ^ j * (1 - px) ^ (m - j) * (m.choose j : ℝ) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (px + (1 - px)) ^ m := (add_pow px (1 - px) m).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℝ) * px ^ j * (1 - px) ^ (m - j) =
      (1 - px) ^ m + ∑ k ∈ Finset.range m,
        (m.choose (k + 1) : ℝ) * px ^ (k + 1) * (1 - px) ^ (m - (k + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  linarith [pow_nonneg (sub_nonneg.mpr hpx1) m]

private lemma flajoletPhi_one_le : flajoletPhi 1 ≤ 129 / 100 := by
  rw [flajoletPhi_def, flajoletMean_one]
  simp only [Nat.cast_one, Real.logb_one, zero_add]
  have hmu := flajoletMu_gt
  have hosc := (abs_lt.mp (abs_flajoletOsc_lt 0)).1
  have hpow : (10 : ℝ) ^ (-5 : ℤ) = (1 / 100000 : ℝ) := by norm_num
  rw [hpow] at hosc
  linarith

private lemma flajoletPhi_le_of_two_le {k : ℕ} (hk : 2 ≤ k) : flajoletPhi k ≤ 79 / 100 := by
  have hmu := flajoletMu_gt
  have hpow : (10 : ℝ) ^ (-5 : ℤ) = (1 / 100000 : ℝ) := by norm_num
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [flajoletPhi_def, ← morrisMean_eq_flajoletMean_succ 1, morrisMean_one]
    simp only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    have hosc := (abs_lt.mp (abs_flajoletOsc_lt 1)).1
    rw [hpow] at hosc
    linarith
  · rw [flajoletPhi_def]
    have hmean := flajoletMean_le_logb_succ k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_diff : Real.logb 2 ((k : ℝ) + 1) - Real.logb 2 (k : ℝ) ≤ 1 / 2 := by
      rw [← Real.logb_div (by positivity) hk_pos.ne',
        Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      have hfrac : ((k : ℝ) + 1) / (k : ℝ) ≤ 4 / 3 := by
        have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        rw [div_le_iff₀ hk_pos]; linarith
      have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
        have hp : (4 / 3 : ℝ) ^ (2 : ℕ) ≤ ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul two_pos.le]
          norm_num
        exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hp
      exact hfrac.trans h43
    have hosc := (abs_lt.mp (abs_flajoletOsc_lt (Real.logb 2 (k : ℝ)))).1
    rw [hpow] at hosc
    linarith

private lemma flajoletPhi_succ_le (k : ℕ) :
    flajoletPhi (k + 1) ≤ (79 / 100 : ℝ) + if k = 0 then (1 / 2 : ℝ) else 0 := by
  rcases k with _ | k
  · simp only [zero_add, ↓reduceIte]
    exact flajoletPhi_one_le.trans (by norm_num)
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    exact flajoletPhi_le_of_two_le (by omega)

private lemma tsum_finset_sum_enn {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑ x ∈ s, f x k) = ∑ x ∈ s, ∑' k : ℕ, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]

private lemma prob_windowCount_one_le_third_term {M : ℕ} (hM : 3 ≤ M)
    (cardX : ℝ) (hcard : cardX ≤ (2 : ℝ) ^ (M - 1) - 1) (hcard_pos : 0 < cardX)
    {px : ℝ} (hpx0 : 0 ≤ px) (hpx1 : px ≤ 1) :
    px * ∑' m : ℕ, (clockTimeDist M m).toReal *
      (windowCountPMF m px hpx0 hpx1 1).toReal ≤ (1 / 3 : ℝ) / cardX := by
  rcases eq_or_lt_of_le hpx0 with h0 | hpx_pos
  · subst h0
    simp only [zero_mul]
    positivity
  rcases eq_or_lt_of_le hpx1 with h1 | hpx_lt1
  · have hz : ∀ m : ℕ, (clockTimeDist M m).toReal *
        (windowCountPMF m px hpx0 hpx1 1).toReal = 0 := fun m ↦ by
      rcases lt_or_ge m (M - 1) with hm | hm
      · rw [clockTimeDist_eq_zero_of_lt hm, ENNReal.toReal_zero, zero_mul]
      · have hm1 : 1 ≤ m := by omega
        rw [windowCountPMF_toReal_one hm1 hpx0 hpx1, ← h1, sub_self,
          zero_pow (by omega : m - 1 ≠ 0), mul_zero]
    rw [tsum_congr hz, tsum_zero, mul_zero]; positivity
  · have hq_pos : 0 < 1 - px := sub_pos.mpr hpx_lt1
    have hM1 : 1 ≤ M := by omega
    have hmgf_cond : ∀ k ∈ Finset.Ico 1 M,
        (1 - (2 : ℝ) ^ (-(k : ℤ))) * Real.exp (Real.log (1 - px)) < 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Real.exp_log hq_pos]
      have hk2 : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      nlinarith
    have hmgf := clockTimeDist_mgf hM1 hmgf_cond
    have hprod_eq :
        ∑' m : ℕ, (clockTimeDist M m).toReal * (windowCountPMF m px hpx0 hpx1 1).toReal =
          (1 - px)⁻¹ * ∏ k ∈ Finset.Ico 1 M,
            (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px)))) := by
      have htsum_eq :
          (∑' m : ℕ, (clockTimeDist M m).toReal *
            (windowCountPMF m px hpx0 hpx1 1).toReal) =
            (1 - px)⁻¹ * ∑' m : ℕ, Real.exp (Real.log (1 - px) * m) *
              (clockTimeDist M m).toReal := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        rcases lt_or_ge m (M - 1) with hm | hm
        · rw [clockTimeDist_eq_zero_of_lt hm]; simp
        · have hm1 : 1 ≤ m := by omega
          rw [windowCountPMF_toReal_one hm1 hpx0 hpx1, mul_comm (Real.log (1 - px)) (m : ℝ),
            Real.exp_nat_mul, Real.exp_log hq_pos]
          have hp_eq : (1 - px) ^ m = (1 - px) * (1 - px) ^ (m - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hp_eq]
          field_simp [hq_pos.ne']
      rw [htsum_eq, hmgf.tsum_eq]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_neg, Real.exp_log hq_pos]
      congr 2
      field_simp [hq_pos.ne']; ring
    rw [hprod_eq]
    have hIco_split : Finset.Ico 1 M = insert (M - 1) (Finset.Ico 1 (M - 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot_mem : M - 1 ∉ Finset.Ico 1 (M - 1) := by simp
    have hfac_pos : ∀ k : ℕ, 0 < 1 + (2 : ℝ) ^ k * (px / (1 - px)) := fun k ↦ by positivity
    have hfac_ge_one : ∀ k : ℕ, 1 ≤ 1 + (2 : ℝ) ^ k * (px / (1 - px)) := fun k ↦ by
      linarith [show 0 ≤ (2 : ℝ) ^ k * (px / (1 - px)) by positivity]
    have hfac_le_one : ∀ k : ℕ, 1 / (1 + (2 : ℝ) ^ k * (px / (1 - px))) ≤ 1 := fun k ↦
      div_le_one_of_le₀ (hfac_ge_one k) (hfac_pos k).le
    have hlead : (1 - px)⁻¹ * (1 / (1 + (2 : ℝ) ^ (M - 1) * (px / (1 - px)))) =
        1 / (1 - px + (2 : ℝ) ^ (M - 1) * px) := by
      have hden : 1 - px + (2 : ℝ) ^ (M - 1) * px ≠ 0 := by positivity
      field_simp [hq_pos.ne', hden]
    have hprod_split :
        (1 - px)⁻¹ * (∏ k ∈ Finset.Ico 1 M, (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px))))) =
          (1 / (1 - px + (2 : ℝ) ^ (M - 1) * px)) *
            ∏ k ∈ Finset.Ico 1 (M - 1), (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px)))) := by
      rw [hIco_split, Finset.prod_insert hnot_mem, ← mul_assoc, hlead]
    rw [hprod_split]
    have hsub_le : ∀ k : ℕ, 1 / (1 + (2 : ℝ) ^ k * (px / (1 - px))) ≤
        1 / (1 + (2 : ℝ) ^ k * px) := fun k ↦ by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hdiv : px ≤ px / (1 - px) := le_div_self hpx0 hq_pos (by linarith)
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    rcases eq_or_lt_of_le hM with rfl | hM4
    · have hcard3 : cardX ≤ 3 := by
        calc cardX ≤ (2 : ℝ) ^ (3 - 1) - 1 := hcard
          _ = 3 := by norm_num
      have hIco_eq : Finset.Ico 1 2 = {1} := by decide
      rw [show (3 : ℕ) - 1 = 2 by omega, hIco_eq, Finset.prod_singleton]
      have h2 : (1 / (1 + (2 : ℝ) ^ 1 * (px / (1 - px)))) ≤ 1 / (1 + 2 * px) := by
        simpa using hsub_le 1
      have h1 : (1 / (1 - px + (2 : ℝ) ^ 2 * px)) = 1 / (1 + 3 * px) := by
        congr 1; norm_num; ring
      rw [h1]
      have hprod_le :
          px * ((1 / (1 + 3 * px)) * (1 / (1 + (2 : ℝ) ^ 1 * (px / (1 - px))))) ≤
          px / ((1 + 3 * px) * (1 + 2 * px)) := by
        calc px * ((1 / (1 + 3 * px)) * (1 / (1 + (2 : ℝ) ^ 1 * (px / (1 - px)))))
            ≤ px * ((1 / (1 + 3 * px)) * (1 / (1 + 2 * px))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) hpx0
          _ = px / ((1 + 3 * px) * (1 + 2 * px)) := by
              rw [one_div_mul_one_div, mul_one_div]
      refine hprod_le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have halg : 3 * cardX * px ≤ 9 * px := by nlinarith
      nlinarith [sq_nonneg (1 - 2 * px), sq_nonneg px]
    · have h2M_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ (M - 1) := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (M - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hm2_mem : M - 2 ∈ Finset.Ico 1 (M - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hm3_mem : M - 3 ∈ Finset.Ico 1 (M - 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hne23 : M - 3 ≠ M - 2 := by omega
      have hpair : ({M - 2, M - 3} : Finset ℕ) ⊆ Finset.Ico 1 (M - 1) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      have hprod_two :
          ∏ k ∈ Finset.Ico 1 (M - 1), (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px)))) ≤
            (1 / (1 + (2 : ℝ) ^ (M - 2) * (px / (1 - px)))) *
              (1 / (1 + (2 : ℝ) ^ (M - 3) * (px / (1 - px)))) := by
        have hsub := Finset.prod_le_prod_of_subset_of_le_one₀ hpair
          (fun k _ ↦ by positivity) (fun k _ _ ↦ hfac_le_one k)
        rwa [Finset.prod_pair hne23.symm] at hsub
      set u : ℝ := cardX * px
      have hu0 : 0 ≤ u := by positivity
      have hpow_1 : (2 : ℝ) ^ (M - 1) = 2 * (2 : ℝ) ^ (M - 2) := by
        rw [mul_comm, ← pow_succ, show M - 2 + 1 = M - 1 by omega]
      have hpow_2 : (2 : ℝ) ^ (M - 1) = 4 * (2 : ℝ) ^ (M - 3) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (M - 3) = M - 1 by omega]
      have hf1 : 1 + (7 / 8 : ℝ) * u ≤ 1 - px + (2 : ℝ) ^ (M - 1) * px := by
        have h1 : (7 / 8 : ℝ) * (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ (M - 1) - 1 := by linarith
        have h2 : (7 / 8 : ℝ) * cardX ≤ (2 : ℝ) ^ (M - 1) - 1 := by linarith
        nlinarith
      have hf2 : 1 + (1 / 2 : ℝ) * u ≤ 1 + (2 : ℝ) ^ (M - 2) * px := by
        have h1 : (1 / 2 : ℝ) * cardX ≤ (2 : ℝ) ^ (M - 2) := by linarith
        nlinarith
      have hf3 : 1 + (1 / 4 : ℝ) * u ≤ 1 + (2 : ℝ) ^ (M - 3) * px := by
        have h1 : (1 / 4 : ℝ) * cardX ≤ (2 : ℝ) ^ (M - 3) := by linarith
        nlinarith
      have hprod_bound :
          px * ((1 / (1 - px + (2 : ℝ) ^ (M - 1) * px)) *
            ∏ k ∈ Finset.Ico 1 (M - 1), (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px))))) ≤
            px / ((1 + (7 / 8 : ℝ) * u) * (1 + (1 / 2 : ℝ) * u) *
              (1 + (1 / 4 : ℝ) * u)) := by
        have hA : (1 / (1 - px + (2 : ℝ) ^ (M - 1) * px)) ≤ 1 / (1 + (7 / 8 : ℝ) * u) :=
          one_div_le_one_div_of_le (by positivity) hf1
        have hB : 1 / (1 + (2 : ℝ) ^ (M - 2) * (px / (1 - px))) ≤
            1 / (1 + (1 / 2 : ℝ) * u) :=
          (hsub_le _).trans (one_div_le_one_div_of_le (by positivity) hf2)
        have hC : 1 / (1 + (2 : ℝ) ^ (M - 3) * (px / (1 - px))) ≤
            1 / (1 + (1 / 4 : ℝ) * u) :=
          (hsub_le _).trans (one_div_le_one_div_of_le (by positivity) hf3)
        have hBC : ∏ k ∈ Finset.Ico 1 (M - 1), (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px)))) ≤
            (1 / (1 + (1 / 2 : ℝ) * u)) * (1 / (1 + (1 / 4 : ℝ) * u)) :=
          hprod_two.trans (mul_le_mul hB hC (by positivity) (by positivity))
        calc px * ((1 / (1 - px + (2 : ℝ) ^ (M - 1) * px)) *
              ∏ k ∈ Finset.Ico 1 (M - 1), (1 / (1 + (2 : ℝ) ^ k * (px / (1 - px)))))
            ≤ px * ((1 / (1 + (7 / 8 : ℝ) * u)) *
                ((1 / (1 + (1 / 2 : ℝ) * u)) * (1 / (1 + (1 / 4 : ℝ) * u)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hA hBC (Finset.prod_nonneg fun _ _ ↦ by positivity)
                  (by positivity)) hpx0
          _ = px / ((1 + (7 / 8 : ℝ) * u) * (1 + (1 / 2 : ℝ) * u) *
                (1 + (1 / 4 : ℝ) * u)) := by
              rw [one_div_mul_one_div, one_div_mul_one_div, mul_one_div, mul_assoc]
      refine hprod_bound.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : 3 * u ≤
          (1 + (7 / 8 : ℝ) * u) * (1 + (1 / 2 : ℝ) * u) * (1 + (1 / 4 : ℝ) * u) := by
        have hsq : 0 ≤ (5 * u - 5) ^ 2 := sq_nonneg _
        have hcu : 0 ≤ (7 / 64 : ℝ) * u ^ 3 := by positivity
        nlinarith
      have hmul : 3 * cardX * px = 3 * u := by dsimp [u]; ring
      linarith

private lemma prob_windowCount_one_le_third {X : Type*} [Fintype X] {M : ℕ} (hM : 3 ≤ M)
    (hcard : (Fintype.card X : ℝ) < (2 : ℝ) ^ (M - 1)) (p : PMF X) :
    ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
      (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal ≤
      1 / 3 := by
  have _hne : Nonempty X := PMF.support_nonempty p |>.to_type
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_nat : Fintype.card X < 2 ^ (M - 1) := by exact_mod_cast hcard
  have hcard_le : (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ (M - 1) - 1 := by
    have hsub : (Fintype.card X : ℝ) ≤ ((2 ^ (M - 1) - 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.le_sub_one_of_lt hcard_nat
    rwa [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hsub
  exact (Finset.sum_le_sum fun x _ ↦
    prob_windowCount_one_le_third_term hM (Fintype.card X : ℝ) hcard_le hcard_pos
      ENNReal.toReal_nonneg (toReal_coe_le_one p x)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'])

private lemma bin_inv_sqrt_le {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (hpx0 : 0 < px) (hpx1 : px ≤ 1) :
    ∑ k ∈ Finset.range m,
      (windowCountPMF m px hpx0.le hpx1 (k + 1)).toReal * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      (m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt px := by
  let w : ℕ → ℝ := fun k ↦ (windowCountPMF m px hpx0.le hpx1 (k + 1)).toReal
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ ENNReal.toReal_nonneg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun k ↦ Real.sqrt (w k)) (fun k ↦ Real.sqrt (w k / ((k + 1 : ℕ) : ℝ)))
  have h1 : ∑ k ∈ Finset.range m, Real.sqrt (w k) * Real.sqrt (w k / ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range m, w k * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.sqrt_div (hw0 k), ← mul_div_assoc, ← Real.sqrt_mul (hw0 k),
      Real.sqrt_mul_self (hw0 k), mul_one_div]
  have h2 : ∑ k ∈ Finset.range m, Real.sqrt (w k) ^ 2 = 1 := by
    calc ∑ k ∈ Finset.range m, Real.sqrt (w k) ^ 2
        = ∑ k ∈ Finset.range m, w k :=
          Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hw0 k)
      _ = 1 := sum_windowCount_range_eq_one hm hpx0.le hpx1
  have h3 : ∑ k ∈ Finset.range m, Real.sqrt (w k / ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / ((m : ℝ) * px) := by
    calc ∑ k ∈ Finset.range m, Real.sqrt (w k / ((k + 1 : ℕ) : ℝ)) ^ 2
        = ∑ k ∈ Finset.range m, w k * (1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.sq_sqrt (div_nonneg (hw0 k) (Nat.cast_nonneg _)), mul_one_div]
      _ = ∑ k ∈ Finset.range m, ((m - 1).choose k : ℝ) * px ^ k * (1 - px) ^ (m - 1 - k) *
            (1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          dsimp [w]; rw [windowCountPMF_toReal_succ hm (Finset.mem_range.mp hk) hpx0.le hpx1]
      _ ≤ 1 / ((m : ℝ) * px) := sum_binom_mul_inv_le' hm hpx0 hpx1
  rw [h1, h2, one_mul] at hcs
  have hsqrt_le := Real.sqrt_le_sqrt (hcs.trans h3)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range m, w k * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  rw [Real.sqrt_sq hsum_nn] at hsqrt_le
  refine hsqrt_le.trans_eq ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hm_pos.le,
    Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hpx0).ne']

/-- General form of Lemma `lem:gammaB` for any finite alphabet `X` and `M ≥ 3` with
`|X| < 2^{M - 1}`. -/
theorem lem_gammaB_general {X : Type*} [Fintype X] {M : ℕ} (hM : 3 ≤ M)
    (hcard : (Fintype.card X : ℝ) < (2 : ℝ) ^ (M - 1)) (p : PMF X) :
    |gammaExpect M p| ≤
      (10 : ℝ) ^ (-5 : ℤ) +
        min 1 (2 * (10 : ℝ) ^ 8 * Real.sqrt (Fintype.card X) *
          ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal) := by
  have hsumm_pmf : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have htsum_pmf : ∑' m : ℕ, (clockTimeDist M m).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
      ENNReal.toReal_one]
  have hosc_m_le (x : X) (m : ℕ) :
      ‖(clockTimeDist M m).toReal *
        ∑ k ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
            (k + 1)).toReal * flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))‖ ≤
        (10 : ℝ) ^ (-5 : ℤ) * (clockTimeDist M m).toReal := by
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hinner : |∑ k ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
            (k + 1)).toReal * flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))| ≤
          (10 : ℝ) ^ (-5 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ Finset.range m,
              |(windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
                (k + 1)).toReal * flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))|
            ≤ ∑ k ∈ Finset.range m,
                (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
                  (k + 1)).toReal * (10 : ℝ) ^ (-5 : ℤ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (abs_flajoletOsc_lt _).le ENNReal.toReal_nonneg
          _ = (10 : ℝ) ^ (-5 : ℤ) := by
              rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
      calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal * (10 : ℝ) ^ (-5 : ℤ) :=
            mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
        _ = (10 : ℝ) ^ (-5 : ℤ) * (clockTimeDist M m).toReal := mul_comm _ _
  have hsumm_osc (x : X) : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal *
      ∑ k ∈ Finset.range m,
        (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
          (k + 1)).toReal * flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ)) :=
    Summable.of_norm_bounded (hsumm_pmf.mul_left _) (hosc_m_le x)
  have hsumm_phi (x : X) : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal *
      ∑ k ∈ Finset.range m,
        (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
          (k + 1)).toReal * flajoletPhi (k + 1) := by
    refine (hsumm_pmf.mul_left 8).of_nonneg_of_le (fun m ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (flajoletPhi_nonneg (Nat.succ_pos k)))) fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hinner : ∑ k ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
            (k + 1)).toReal * flajoletPhi (k + 1) ≤ 8 := by
        calc ∑ k ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
                (k + 1)).toReal * flajoletPhi (k + 1)
            ≤ ∑ k ∈ Finset.range m,
                (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
                  (k + 1)).toReal * 8 := by
              refine Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have h8 := (abs_le.mp (abs_flajoletPhi_le_div (Nat.succ_pos k))).2
              exact h8.trans (div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos k))
          _ = 8 := by rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
      calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal * 8 :=
            mul_le_mul_of_nonneg_left hinner ENNReal.toReal_nonneg
        _ = 8 * (clockTimeDist M m).toReal := mul_comm _ _
  let oscE : ℝ := ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
    ∑ k ∈ Finset.range m,
      (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
        (k + 1)).toReal * flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))
  let phiE : ℝ := ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
    ∑ k ∈ Finset.range m,
      (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x)
        (k + 1)).toReal * flajoletPhi (k + 1)
  have hsplit : gammaExpect M p = oscE + phiE := by
    rw [gammaExpect_def]
    dsimp [oscE, phiE]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_add, ← (hsumm_osc x).tsum_add (hsumm_phi x)]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hosc_abs : |oscE| ≤ (10 : ℝ) ^ (-5 : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x : X, |(p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
            ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              (toReal_coe_le_one p x) (k + 1)).toReal *
              flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ x : X, (p x).toReal * (10 : ℝ) ^ (-5 : ℤ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hnorm : Summable fun m : ℕ ↦ ‖(clockTimeDist M m).toReal *
              ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (k + 1)).toReal *
                flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ))‖ :=
            (hsumm_pmf.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hosc_m_le x)
          refine (norm_tsum_le_tsum_norm hnorm).trans ?_
          calc ∑' m : ℕ, ‖(clockTimeDist M m).toReal * _‖
              ≤ ∑' m : ℕ, (10 : ℝ) ^ (-5 : ℤ) * (clockTimeDist M m).toReal :=
                hnorm.tsum_le_tsum (hosc_m_le x) (hsumm_pmf.mul_left _)
            _ = (10 : ℝ) ^ (-5 : ℤ) := by rw [tsum_mul_left, htsum_pmf, mul_one]
      _ = (10 : ℝ) ^ (-5 : ℤ) := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]
  have hphi_nn : 0 ≤ phiE := Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun m ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (flajoletPhi_nonneg (Nat.succ_pos k))))
  have hphi_le_one : phiE ≤ 1 := by
    have hpt : ∀ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (k + 1)).toReal * flajoletPhi (k + 1) ≤
        (79 / 100 : ℝ) * (p x).toReal + (1 / 2 : ℝ) * ((p x).toReal *
          ∑' m : ℕ, (clockTimeDist M m).toReal * (windowCountPMF m (p x).toReal
            ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal) := by
      intro x
      have hsumm1 : Summable fun m : ℕ ↦ (79 / 100 : ℝ) * (clockTimeDist M m).toReal :=
        hsumm_pmf.mul_left _
      have hsumm2 : Summable fun m : ℕ ↦ (1 / 2 : ℝ) * ((clockTimeDist M m).toReal *
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) 1).toReal) :=
        ((hsumm_pmf.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ mul_le_of_le_one_right
          ENNReal.toReal_nonneg (toReal_coe_le_one _ 1)).mul_left _)
      have hinner_le : ∀ m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (k + 1)).toReal * flajoletPhi (k + 1) ≤
          (79 / 100 : ℝ) * (clockTimeDist M m).toReal + (1 / 2 : ℝ) *
            ((clockTimeDist M m).toReal * (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              (toReal_coe_le_one p x) 1).toReal) := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hsum_k : ∑ k ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (k + 1)).toReal * flajoletPhi (k + 1) ≤
              (79 / 100 : ℝ) + (1 / 2 : ℝ) * (windowCountPMF m (p x).toReal
                ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal := by
            calc ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  (toReal_coe_le_one p x) (k + 1)).toReal * flajoletPhi (k + 1)
                ≤ ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    (toReal_coe_le_one p x) (k + 1)).toReal *
                    ((79 / 100 : ℝ) + if k = 0 then (1 / 2 : ℝ) else 0) :=
                  Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (flajoletPhi_succ_le k) ENNReal.toReal_nonneg
              _ = (79 / 100 : ℝ) * ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) (k + 1)).toReal +
                  ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    (toReal_coe_le_one p x) (k + 1)).toReal *
                    (if k = 0 then (1 / 2 : ℝ) else 0) := by
                  simp_rw [mul_add, Finset.sum_add_distrib]
                  rw [← Finset.sum_mul, mul_comm _ (79 / 100 : ℝ)]
              _ = (79 / 100 : ℝ) + (1 / 2 : ℝ) * (windowCountPMF m (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal := by
                  rw [sum_windowCount_range_eq_one hm1, mul_one]
                  congr 1
                  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hk]) (fun h0 ↦ by
                    exfalso; exact h0 (Finset.mem_range.mpr hm1))]
                  simp [mul_comm]
          have hm_le := mul_le_mul_of_nonneg_left hsum_k
            (ENNReal.toReal_nonneg (a := clockTimeDist M m))
          linarith
      have hts := (hsumm_phi x).tsum_le_tsum hinner_le (hsumm1.add hsumm2)
      rw [hsumm1.tsum_add hsumm2, tsum_mul_left, tsum_mul_left, htsum_pmf, mul_one] at hts
      nlinarith [ENNReal.toReal_nonneg (a := p x)]
    calc phiE ≤ ∑ x : X, ((79 / 100 : ℝ) * (p x).toReal + (1 / 2 : ℝ) * ((p x).toReal *
            ∑' m : ℕ, (clockTimeDist M m).toReal * (windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal)) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (79 / 100 : ℝ) * ∑ x : X, (p x).toReal + (1 / 2 : ℝ) * ∑ x : X, (p x).toReal *
            ∑' m : ℕ, (clockTimeDist M m).toReal * (windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) 1).toReal := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (79 / 100 : ℝ) * 1 + (1 / 2 : ℝ) * (1 / 3) := by
          rw [PMF.sum_toReal_eq_one p]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (prob_windowCount_one_le_third hM hcard p) (by norm_num)) _
      _ ≤ 1 := by norm_num
  have hphi_le_asymp : phiE ≤ 2 * (10 : ℝ) ^ 8 * Real.sqrt (Fintype.card X) *
      ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal := by
    have hsumm_half :
        Summable fun m : ℕ ↦ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal := by
      refine hsumm_pmf.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      rcases m with _ | m
      · simp
      · exact mul_le_of_le_one_left ENNReal.toReal_nonneg
          (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_pos m) (by norm_num))
    have hpt : ∀ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (k + 1)).toReal * flajoletPhi (k + 1) ≤
        2 * (10 : ℝ) ^ 8 * Real.sqrt (p x).toReal *
          ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal := by
      intro x
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with h0 | hpx_pos
      · simp only [← h0, zero_mul, Real.sqrt_zero, mul_zero]; rfl
      · have hpx_le1 : (p x).toReal ≤ 1 := toReal_coe_le_one p x
        have hinner_m : ∀ m : ℕ, (p x).toReal * ((clockTimeDist M m).toReal *
            ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1
              (k + 1)).toReal * flajoletPhi (k + 1)) ≤
            2 * (10 : ℝ) ^ 8 * Real.sqrt (p x).toReal *
              ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal) := by
          intro m
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            have hsum_k : ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal
                ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal * flajoletPhi (k + 1) ≤
                (2 * (10 : ℝ) ^ 8) *
                  ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (p x).toReal) := by
              calc ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    hpx_le1 (k + 1)).toReal * flajoletPhi (k + 1)
                  ≤ ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                      hpx_le1 (k + 1)).toReal *
                      ((2 * (10 : ℝ) ^ 8) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
                    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
                      ENNReal.toReal_nonneg
                    have h8 := (abs_le.mp (abs_flajoletPhi_le_div (Nat.succ_pos k))).2
                    have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) :=
                      Real.sqrt_le_self_iff.mpr
                        (Or.inr (by exact_mod_cast Nat.succ_pos k))
                    have hdiv : (8 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
                        (2 * (10 : ℝ) ^ 8) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
                      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                      have h8c : (8 : ℝ) ≤ 2 * (10 : ℝ) ^ 8 := by norm_num
                      exact mul_le_mul h8c hsq (Real.sqrt_nonneg _) (by positivity)
                    exact h8.trans hdiv
                _ = (2 * (10 : ℝ) ^ 8) * ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal
                      ENNReal.toReal_nonneg hpx_le1 (k + 1)).toReal *
                      (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring
                _ ≤ (2 * (10 : ℝ) ^ 8) *
                      ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (p x).toReal) :=
                    mul_le_mul_of_nonneg_left (bin_inv_sqrt_le hm1 hpx_pos hpx_le1)
                      (by positivity)
            have hpx_eq : (p x).toReal / Real.sqrt (p x).toReal = Real.sqrt (p x).toReal :=
              Real.div_sqrt
            calc (p x).toReal * ((clockTimeDist M m).toReal * _)
                ≤ (p x).toReal * ((clockTimeDist M m).toReal *
                    ((2 * (10 : ℝ) ^ 8) *
                      ((m : ℝ) ^ (-(1 / 2 : ℝ)) / Real.sqrt (p x).toReal))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hsum_k ENNReal.toReal_nonneg) hpx_pos.le
              _ = 2 * (10 : ℝ) ^ 8 * ((p x).toReal / Real.sqrt (p x).toReal) *
                    ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal) := by ring
              _ = 2 * (10 : ℝ) ^ 8 * Real.sqrt (p x).toReal *
                    ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal) := by rw [hpx_eq]
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact ((hsumm_phi x).mul_left (p x).toReal).tsum_le_tsum hinner_m
          (hsumm_half.mul_left _)
    have hsqrt_sum : ∑ x : X, Real.sqrt (p x).toReal ≤ Real.sqrt (Fintype.card X) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
        (fun _ ↦ (1 : ℝ)) (fun x ↦ Real.sqrt (p x).toReal)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      have hsq : ∑ x : X, Real.sqrt (p x).toReal ^ 2 = 1 := by
        calc ∑ x : X, Real.sqrt (p x).toReal ^ 2
            = ∑ x : X, (p x).toReal :=
              Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
          _ = 1 := PMF.sum_toReal_eq_one p
      rw [hsq, mul_one] at hcs
      have h1 := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun x _ ↦ Real.sqrt_nonneg _)] at h1
    have htsum_nn : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal :=
      tsum_nonneg fun _ ↦ by positivity
    calc phiE ≤ ∑ x : X, 2 * (10 : ℝ) ^ 8 * Real.sqrt (p x).toReal *
            ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = 2 * (10 : ℝ) ^ 8 * (∑ x : X, Real.sqrt (p x).toReal) *
            ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * (10 : ℝ) ^ 8 * Real.sqrt (Fintype.card X) *
            ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_sum (by positivity)) htsum_nn
  rw [hsplit]
  refine (abs_add_le oscE phiE).trans ?_
  rw [abs_of_nonneg hphi_nn]
  exact add_le_add hosc_abs (le_min hphi_le_one hphi_le_asymp)

/-- Specialized Lemma `lem:gammaB` (`EntropyPaper.tex`,
lines 473–509): for `2 ≤ n`, `1 < c`, and `M = clockStates n c`,
`|gammaExpect M p| ≤ 10^{-5} + min {1, C · n^{-(c-1)/2 + v_n(1/2)}}`. -/
theorem lem_gammaB {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (p : PMF (Fin n)) :
    |gammaExpect (clockStates n c) p| ≤
      (10 : ℝ) ^ (-5 : ℤ) +
        min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2))) := by
  have hM3 : 3 ≤ clockStates n c := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hnc : (2 : ℝ) < (n : ℝ) ^ c := by
      calc (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (n : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt hn1 hc
    have hceil : 2 < Nat.ceil ((n : ℝ) ^ c) :=
      by exact_mod_cast lt_of_lt_of_le hnc (Nat.le_ceil _)
    have hB2 : 2 ≤ clockBits n c := by
      rw [clockBits_def]
      exact (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simpa using hceil)
    rw [clockStates_def]; omega
  have hcard : (Fintype.card (Fin n) : ℝ) < (2 : ℝ) ^ (clockStates n c - 1) := by
    rw [Fintype.card_fin, clockStates_def, Nat.add_sub_cancel]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hnc : (n : ℝ) < (n : ℝ) ^ c := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hn1 hc
    exact hnc.trans_le le_two_pow_clockBits
  refine (lem_gammaB_general hM3 hcard p).trans ?_
  rw [Fintype.card_fin]
  have ⟨_, hexp⟩ := expect_clockTime_neg_rpow hn hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_eq :
      Real.sqrt (n : ℝ) *
          ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * (1 / 2) + morrisV n c (1 / 2))) =
        (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)) := by
    rw [Real.sqrt_eq_rpow]
    calc (n : ℝ) ^ (1 / 2 : ℝ) *
            ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * (1 / 2) + morrisV n c (1 / 2)))
        = (Real.exp 1 + 1) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-c * (1 / 2) + morrisV n c (1 / 2))) := by
          ring
      _ = (Real.exp 1 + 1) * (n : ℝ) ^ (1 / 2 + (-c * (1 / 2) + morrisV n c (1 / 2))) := by
          rw [← Real.rpow_add hn_pos]
      _ = (Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)) := by
          congr 2; ring
  have hconst :
      2 * (10 : ℝ) ^ 8 *
          ((Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2))) =
        psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)) := by
    rw [psiCConst_def]; ring
  have hmin_le :
      2 * (10 : ℝ) ^ 8 * Real.sqrt (n : ℝ) *
          ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist (clockStates n c) m).toReal ≤
        psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)) := by
    calc 2 * (10 : ℝ) ^ 8 * Real.sqrt (n : ℝ) *
          ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist (clockStates n c) m).toReal
        ≤ 2 * (10 : ℝ) ^ 8 * Real.sqrt (n : ℝ) *
            ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * (1 / 2) + morrisV n c (1 / 2))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * (10 : ℝ) ^ 8 * (Real.sqrt (n : ℝ) *
            ((Real.exp 1 + 1) * (n : ℝ) ^ (-c * (1 / 2) + morrisV n c (1 / 2)))) := by ring
      _ = psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)) := by rw [hpow_eq, hconst]
  exact add_le_add_right (min_le_min_left 1 hmin_le) _

end GammaBound

/-! ### 2. Lemma `lem:biasmall`: Infinite-Memory Counter Bias Bound -/

section InfCounterBias

/-- Unconditional expectation `E[C_{N_X}^∞]` of the infinite-memory Morris counter at epoch end. -/
def infCounterExpect {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (infCounterEpochDist M p k).toReal

lemma infCounterExpect_def {X : Type*} (M : ℕ) (p : PMF X) :
    infCounterExpect M p = ∑' k : ℕ, (k : ℝ) * (infCounterEpochDist M p k).toReal := by
  rfl

/-- Centered infinite-memory Morris counter expectation
`E[C̄_{N_X}^∞] = E[C_{N_X}^∞] - μ - E[log₂ N]`. -/
def centeredInfCounterExpect {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  infCounterExpect M p - flajoletMu - clockTimeLogMean M

lemma centeredInfCounterExpect_def {X : Type*} (M : ℕ) (p : PMF X) :
    centeredInfCounterExpect M p = infCounterExpect M p - flajoletMu - clockTimeLogMean M := by
  rfl

lemma flajoletDist_eq_zero_of_lt_step {m k : ℕ} (hk : m < k) : flajoletDist m k = 0 := by
  induction m generalizing k with
  | zero => simp [flajoletDist_zero, PMF.pure_apply, show k ≠ 0 by omega]
  | succ m ih =>
    rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : m < a
    · simp [ih ha]
    · simp [morrisStep_apply, show k ≠ a + 1 by omega, show k ≠ a by omega]

lemma tsum_nat_mul_flajoletDist_enn (j : ℕ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * flajoletDist j k) = ENNReal.ofReal (flajoletMean j) := by
  rw [tsum_eq_sum (s := Finset.range (j + 1)) (fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hk), mul_zero]),
    flajoletMean_def, tsum_eq_sum (s := Finset.range (j + 1)) (fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hk), ENNReal.toReal_zero, mul_zero]),
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]

lemma tsum_k_mul_infCounterEpochDist_enn {X : Type*} [Fintype X] {M : ℕ} (hM : 2 ≤ M)
    (p : PMF X) :
    (∑' k : ℕ, (k : ℝ≥0∞) * infCounterEpochDist M p k) =
      ∑ x : X, p x * ∑' m : ℕ, clockTimeDist M m *
        ∑ j ∈ Finset.range m,
          windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
            ENNReal.ofReal (flajoletMean (j + 1)) := by
  simp_rw [infCounterEpochDist_def, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  rw [tsum_finset_sum_enn]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hl : ∀ k : ℕ, (k : ℝ≥0∞) * (p x * ∑' a : ℕ, epochCountDist M p x a * flajoletDist a k) =
      p x * ((k : ℝ≥0∞) * ((epochCountDist M p x).bind flajoletDist) k) := fun k ↦ by
    rw [← PMF.bind_apply]; exact mul_left_comm _ _ _
  have htsum_eq :
      (∑' k : ℕ, (k : ℝ≥0∞) * (p x * ∑' a : ℕ, epochCountDist M p x a * flajoletDist a k)) =
        p x * ∑' k : ℕ, (k : ℝ≥0∞) * ((epochCountDist M p x).bind flajoletDist) k := by
    rw [tsum_congr hl, ENNReal.tsum_mul_left]
  rw [htsum_eq]
  congr 1
  have h1 : ∀ k : ℕ, (k : ℝ≥0∞) * ((epochCountDist M p x).bind flajoletDist) k =
      ∑' j : ℕ, ∑' m : ℕ, clockTimeDist M m *
        windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
          ((k : ℝ≥0∞) * flajoletDist j k) := fun k ↦ by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [epochCountDist_def, PMF.bind_apply, ← mul_assoc, mul_comm (k : ℝ≥0∞), mul_assoc,
      ← ENNReal.tsum_mul_right]
  simp_rw [h1]
  rw [tsum_comm]
  have hswap2 : (∑' j : ℕ, ∑' k : ℕ, ∑' m : ℕ, clockTimeDist M m *
        windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
          ((k : ℝ≥0∞) * flajoletDist j k)) =
      ∑' m : ℕ, ∑' j : ℕ, clockTimeDist M m *
        (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
          ∑' k : ℕ, (k : ℝ≥0∞) * flajoletDist j k) := by
    have hin : ∀ j : ℕ, (∑' k : ℕ, ∑' m : ℕ, clockTimeDist M m *
          windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
            ((k : ℝ≥0∞) * flajoletDist j k)) =
        ∑' m : ℕ, clockTimeDist M m *
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
            ∑' k : ℕ, (k : ℝ≥0∞) * flajoletDist j k) := fun j ↦ by
      rw [tsum_comm]
      refine tsum_congr fun m ↦ ?_
      simp_rw [mul_assoc]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    simp_rw [hin]
    exact tsum_comm
  rw [hswap2]
  refine tsum_congr fun m ↦ ?_
  rw [ENNReal.tsum_mul_left]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    simp_rw [tsum_nat_mul_flajoletDist_enn]
    rw [tsum_eq_sum (s := Finset.Icc 1 m) (fun j hj ↦ ?_), Finset.mul_sum]
    · refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hj_eq : j - 1 + 1 = j := by omega
        rw [hj_eq]
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      rcases hj with h0 | hgt
      · have hj0 : j = 0 := by omega
        subst hj0; rw [windowCountPMF_zero, zero_mul]
      · have hmax : max 1 m < j := by rw [Nat.max_eq_right hm1]; exact hgt
        rw [windowCountPMF_apply_of_gt _ _ _ hmax, zero_mul]

lemma sum_windowCount_enn_eq_one {m : ℕ} (hm : 1 ≤ m) {px : ℝ} (h0 : 0 ≤ px) (h1 : px ≤ 1) :
    ∑ j ∈ Finset.range m, windowCountPMF m px h0 h1 (j + 1) = 1 := by
  have hs := sum_windowCount_range_eq_one hm h0 h1
  calc ∑ j ∈ Finset.range m, windowCountPMF m px h0 h1 (j + 1)
      = ∑ j ∈ Finset.range m, ENNReal.ofReal (windowCountPMF m px h0 h1 (j + 1)).toReal :=
        Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range m, (windowCountPMF m px h0 h1 (j + 1)).toReal) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).symm
    _ = 1 := by rw [hs, ENNReal.ofReal_one]

lemma infCounterExpect_summable {X : Type*} [Finite X] {M : ℕ} (hM : 2 ≤ M) (p : PMF X) :
    Summable fun k : ℕ ↦ (k : ℝ) * (infCounterEpochDist M p k).toReal := by
  let _ : Fintype X := Fintype.ofFinite X
  have hM1 : 1 ≤ M := by omega
  have htsum_enn :
      (∑' k : ℕ, (k : ℝ≥0∞) * infCounterEpochDist M p k) ≤
        ENNReal.ofReal (clockTimeMean M + 1) := by
    rw [tsum_k_mul_infCounterEpochDist_enn hM p]
    have hmean_le : ∀ (m j : ℕ), j ∈ Finset.range m →
        flajoletMean (j + 1) ≤ (m : ℝ) + 1 := fun m j hj ↦ by
      rw [Finset.mem_range] at hj
      have h1 : flajoletMean (j + 1) ≤ Real.logb 2 (2 * ((j + 1 : ℕ) : ℝ)) :=
        (flajoletMean_le_logb_succ (j + 1)).trans (Real.logb_le_logb_of_le one_lt_two
          (by positivity) (by push_cast; linarith))
      rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at h1
      have hlog_le : Real.logb 2 ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
        have hln : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have hlog : Real.log ((((j + 1 : ℕ) : ℝ) / 2)) ≤ ((j + 1 : ℕ) : ℝ) / 2 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (by norm_num)] at hlog
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        nlinarith [Real.log_two_lt_d9]
      have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      linarith
    have hinner_sum_le : ∀ x : X,
        (∑' m : ℕ, clockTimeDist M m *
          ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (flajoletMean (j + 1))) ≤
          ENNReal.ofReal (clockTimeMean M + 1) := fun x ↦ by
      have hterm_m : ∀ m : ℕ, clockTimeDist M m *
          ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (flajoletMean (j + 1)) ≤
          clockTimeDist M m * ENNReal.ofReal ((m : ℝ) + 1) := fun m ↦ by
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (flajoletMean (j + 1))
              ≤ ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal ((m : ℝ) + 1) :=
                Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hmean_le m j hj))
                    zero_le
            _ = ENNReal.ofReal ((m : ℝ) + 1) := by
                rw [← Finset.sum_mul, sum_windowCount_enn_eq_one hm1, one_mul]
      refine (tsum_le_tsum hterm_m).trans_eq ?_
      have hhs : HasSum (fun m : ℕ ↦ ((m : ℝ) + 1) * (clockTimeDist M m).toReal)
          (clockTimeMean M + 1) := by
        have h1 := clockTimeMean_hasSum hM1
        have h2 := (ENNReal.summable_toReal (by
          rw [(clockTimeDist M).tsum_coe]; exact ENNReal.one_ne_top)).hasSum
        rw [← clockTimeMean_eq hM1] at h1
        rw [show ∑' m : ℕ, (clockTimeDist M m).toReal = 1 from by
          rw [← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
            ENNReal.toReal_one]] at h2
        exact (h1.add h2).congr_fun fun m ↦ by ring
      have heq_of : (∑' m : ℕ, clockTimeDist M m * ENNReal.ofReal ((m : ℝ) + 1)) =
          ∑' m : ℕ, ENNReal.ofReal (((m : ℝ) + 1) * (clockTimeDist M m).toReal) := by
        refine tsum_congr fun m ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (PMF.apply_ne_top _ m),
          mul_comm]
      rw [heq_of, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable,
        hhs.tsum_eq]
    calc ∑ x : X, p x * _ ≤ ∑ x : X, p x * ENNReal.ofReal (clockTimeMean M + 1) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner_sum_le x) zero_le
      _ = (∑ x : X, p x) * ENNReal.ofReal (clockTimeMean M + 1) := (Finset.sum_mul ..).symm
      _ = ENNReal.ofReal (clockTimeMean M + 1) := by
          rw [← tsum_fintype (L := SummationFilter.unconditional X), p.tsum_coe, one_mul]
  have hne_top :
      (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (infCounterEpochDist M p k).toReal)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := clockTimeMean M + 1)) ?_
    refine le_trans (tsum_le_tsum fun k ↦ ?_) htsum_enn
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
  exact (ENNReal.summable_toReal hne_top).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg)

lemma infCounterExpect_eq {X : Type*} [Fintype X] {M : ℕ} (hM : 2 ≤ M) (p : PMF X) :
    infCounterExpect M p =
      clockTimeLogMean M + flajoletMu - shannonEntropyBits p +
        logRatioExpect M p + gammaExpect M p := by
  have hM1 : 1 ≤ M := by omega
  have hsumm_mean : Summable fun m : ℕ ↦ (m : ℝ) * (clockTimeDist M m).toReal :=
    (clockTimeMean_hasSum hM1).summable
  have hsumm_pmf : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have htsum_pmf : ∑' m : ℕ, (clockTimeDist M m).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
      ENNReal.toReal_one]
  have hstep1 : infCounterExpect M p =
      ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1) := by
    have hflaj_nn : ∀ j : ℕ, 0 ≤ flajoletMean (j + 1) := fun j ↦ by
      rw [flajoletMean_def]; exact tsum_nonneg fun k ↦ by positivity
    have hsumm_m : ∀ x : X, Summable fun m : ℕ ↦ (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1) := fun x ↦ by
      refine (hsumm_mean.add hsumm_pmf).of_nonneg_of_le
        (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (hflaj_nn j))) fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hle_j : ∀ j ∈ Finset.range m, flajoletMean (j + 1) ≤ (m : ℝ) + 1 := fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have h1 : flajoletMean (j + 1) ≤ Real.logb 2 (2 * ((j + 1 : ℕ) : ℝ)) :=
            (flajoletMean_le_logb_succ (j + 1)).trans (Real.logb_le_logb_of_le one_lt_two
              (by positivity) (by push_cast; linarith))
          rw [Real.logb_mul two_ne_zero (by positivity),
            Real.logb_self_eq_one one_lt_two] at h1
          have hlog : Real.logb 2 ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
            have hln : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
            have h0 := Real.log_le_sub_one_of_pos (x := ((j + 1 : ℕ) : ℝ) / 2) (by positivity)
            rw [Real.log_div (by positivity) (by norm_num)] at h0
            rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
            nlinarith [Real.log_two_lt_d9]
          have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
          linarith
        have hs_le : ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1) ≤ (m : ℝ) + 1 := by
          calc ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1)
              ≤ ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  (toReal_coe_le_one p x) (j + 1)).toReal * ((m : ℝ) + 1) :=
                Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hle_j j hj)
                  ENNReal.toReal_nonneg
            _ = (m : ℝ) + 1 := by
                rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
        calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal * ((m : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hs_le ENNReal.toReal_nonneg
          _ = (m : ℝ) * (clockTimeDist M m).toReal + (clockTimeDist M m).toReal := by ring
    have hnn_enn :
        (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (infCounterEpochDist M p k).toReal)) =
          ENNReal.ofReal (∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
            ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1)) := by
      have hlhs : (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * (infCounterEpochDist M p k).toReal)) =
          ∑' k : ℕ, (k : ℝ≥0∞) * infCounterEpochDist M p k :=
        tsum_congr fun k ↦ by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
      rw [hlhs, tsum_k_mul_infCounterEpochDist_enn hM p,
        ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (tsum_nonneg fun m ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ ↦
            mul_nonneg ENNReal.toReal_nonneg (hflaj_nn j))))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      congr 1
      symm
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (hflaj_nn j))) (hsumm_m x)]
      refine tsum_congr fun m ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (hflaj_nn j))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    have hto := congrArg ENNReal.toReal hnn_enn
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (tsum_nonneg fun m ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ ↦
          mul_nonneg ENNReal.toReal_nonneg (hflaj_nn j))))] at hto
    rw [infCounterExpect_def, ← hto]
    exact tsum_congr fun k ↦ (ENNReal.toReal_ofReal (by positivity)).symm
  rw [hstep1]
  have hlog_summ : Summable fun m : ℕ ↦ Real.logb 2 (m : ℝ) * (clockTimeDist M m).toReal :=
    clockTimeLogMean_summable hM1
  have hflaj_exp : ∀ j : ℕ, flajoletMean (j + 1) =
      Real.logb 2 ((j + 1 : ℕ) : ℝ) + flajoletMu +
        (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1)) := fun j ↦ by
    rw [flajoletPhi_def]; ring
  have hinner_split : ∀ x : X,
      (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1)).toReal * flajoletMean (j + 1) =
      (p x).toReal * clockTimeLogMean M + (p x).toReal * flajoletMu +
        (p x).toReal * Real.logb 2 (p x).toReal +
        (if (p x).toReal = 0 then 0 else (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (k + 1)).toReal *
            Real.logb 2 (((k + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))) +
        (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
          ∑ k ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (k + 1)).toReal *
            (flajoletOsc (Real.logb 2 ((k + 1 : ℕ) : ℝ)) + flajoletPhi (k + 1)) := by
    intro x
    by_cases hpx0 : (p x).toReal = 0
    · simp [hpx0]
    · have hpx_pos : 0 < (p x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpx0)
      have hpx_le1 : (p x).toReal ≤ 1 := toReal_coe_le_one p x
      have hm_eq : ∀ m : ℕ,
          (clockTimeDist M m).toReal * ∑ j ∈ Finset.range m,
            (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
              flajoletMean (j + 1) =
          Real.logb 2 (m : ℝ) * (clockTimeDist M m).toReal +
            (flajoletMu + Real.logb 2 (p x).toReal) * (clockTimeDist M m).toReal +
            (clockTimeDist M m).toReal * ∑ j ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
                Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) +
            (clockTimeDist M m).toReal * ∑ j ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
                (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1)) := by
        intro m
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hlog_eq : ∀ j ∈ Finset.range m,
              Real.logb 2 ((j + 1 : ℕ) : ℝ) = Real.logb 2 (m : ℝ) + Real.logb 2 (p x).toReal +
                Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) := fun j _ ↦ by
            have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            rw [← Real.logb_mul hm_ne hpx0,
              ← Real.logb_mul (mul_ne_zero hm_ne hpx0) (div_ne_zero hj1 (mul_ne_zero hm_ne hpx0)),
              mul_div_cancel₀ _ (mul_ne_zero hm_ne hpx0)]
          have hsum1 := sum_windowCount_range_eq_one hm1 ENNReal.toReal_nonneg hpx_le1
          have hinner : ∑ j ∈ Finset.range m,
              (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
                flajoletMean (j + 1) =
              Real.logb 2 (m : ℝ) + (flajoletMu + Real.logb 2 (p x).toReal) +
                ∑ j ∈ Finset.range m,
                  (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
                    Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) +
                ∑ j ∈ Finset.range m,
                  (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
                    (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1)) := by
            calc ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1
                  (j + 1)).toReal * flajoletMean (j + 1)
                = ∑ j ∈ Finset.range m,
                    (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1
                      (j + 1)).toReal *
                      ((Real.logb 2 (m : ℝ) + (flajoletMu + Real.logb 2 (p x).toReal)) +
                        Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) +
                        (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1))) := by
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    rw [hflaj_exp j, hlog_eq j hj]; ring
              _ = _ := by
                  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
          rw [hinner]; ring
      have hs1 : Summable fun m : ℕ ↦ Real.logb 2 (m : ℝ) * (clockTimeDist M m).toReal :=
        hlog_summ
      have hs2 : Summable fun m : ℕ ↦
          (flajoletMu + Real.logb 2 (p x).toReal) * (clockTimeDist M m).toReal :=
        hsumm_pmf.mul_left _
      have hs3 : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal * ∑ j ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
            Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal)) := by
        have hdom : Summable fun m : ℕ ↦
            ((m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)|) * (clockTimeDist M m).toReal := by
          have hd1 := hsumm_mean
          have hd2 : Summable fun m : ℕ ↦
              (Real.logb 2 (m : ℝ) + |Real.logb 2 (p x).toReal|) *
                (clockTimeDist M m).toReal := by
            exact (hlog_summ.add (hsumm_pmf.mul_left _)).congr fun m ↦ by ring
          refine (hd1.add hd2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
          · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            have hm_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
              Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0)
            have habs : |Real.logb 2 ((m : ℝ) * (p x).toReal)| ≤
                Real.logb 2 (m : ℝ) + |Real.logb 2 (p x).toReal| := by
              rw [Real.logb_mul hm_ne hpx0]
              exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg hm_nn])
            have hadd := add_le_add_right habs (m : ℝ)
            calc ((m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)|) * (clockTimeDist M m).toReal
                ≤ ((m : ℝ) + (Real.logb 2 (m : ℝ) + |Real.logb 2 (p x).toReal|)) *
                    (clockTimeDist M m).toReal := by
                  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
                  linarith
              _ = (m : ℝ) * (clockTimeDist M m).toReal +
                    (Real.logb 2 (m : ℝ) + |Real.logb 2 (p x).toReal|) *
                      (clockTimeDist M m).toReal := by ring
        refine Summable.of_norm_bounded hdom fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hb : |∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              hpx_le1 (j + 1)).toReal *
              Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))| ≤
              (m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j ∈ Finset.range m, |(windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  hpx_le1 (j + 1)).toReal *
                  Real.logb 2 (((j + 1 : ℕ) : ℝ) / ((m : ℝ) * (p x).toReal))|
                ≤ ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    hpx_le1 (j + 1)).toReal *
                    ((m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)|) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  rw [Real.logb_div (by positivity) (by positivity)]
                  have hj_nn : 0 ≤ Real.logb 2 ((j + 1 : ℕ) : ℝ) :=
                    Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_pos j)
                  have hj_le : Real.logb 2 ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
                    have hlog : Real.logb 2 ((j + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by
                      have hln : (1 / 2 : ℝ) < Real.log 2 :=
                        lt_trans (by norm_num) Real.log_two_gt_d9
                      have h0 := Real.log_le_sub_one_of_pos
                        (x := ((j + 1 : ℕ) : ℝ) / 2) (by positivity)
                      rw [Real.log_div (by positivity) (by norm_num)] at h0
                      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
                      nlinarith [Real.log_two_lt_d9]
                    exact hlog.trans (by exact_mod_cast Finset.mem_range.mp hj)
                  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hj_nn]; linarith)
              _ = (m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)| := by
                  rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
          calc (clockTimeDist M m).toReal * _
              ≤ (clockTimeDist M m).toReal *
                  ((m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)|) :=
                mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
            _ = ((m : ℝ) + |Real.logb 2 ((m : ℝ) * (p x).toReal)|) *
                  (clockTimeDist M m).toReal := mul_comm _ _
      have hs4 : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal * ∑ j ∈ Finset.range m,
          (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg hpx_le1 (j + 1)).toReal *
            (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1)) := by
        refine Summable.of_norm_bounded (hsumm_pmf.mul_left 9) fun m ↦ ?_
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hb : |∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              hpx_le1 (j + 1)).toReal *
              (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1))| ≤ 9 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j ∈ Finset.range m, |(windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  hpx_le1 (j + 1)).toReal *
                  (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)) + flajoletPhi (j + 1))|
                ≤ ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    hpx_le1 (j + 1)).toReal * 9 := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  have hosc := (abs_flajoletOsc_lt (Real.logb 2 ((j + 1 : ℕ) : ℝ))).le
                  have hphi := (abs_flajoletPhi_le_div (Nat.succ_pos j)).trans
                    (div_le_self (by norm_num) (by exact_mod_cast Nat.succ_pos j))
                  have h10 : (10 : ℝ) ^ (-5 : ℤ) ≤ 1 := by norm_num
                  linarith [abs_add_le (flajoletOsc (Real.logb 2 ((j + 1 : ℕ) : ℝ)))
                    (flajoletPhi (j + 1))]
              _ = 9 := by rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
          calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal * 9 :=
                mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg
            _ = 9 * (clockTimeDist M m).toReal := mul_comm _ _
      rw [tsum_congr hm_eq, ((hs1.add hs2).add hs3).tsum_add hs4, (hs1.add hs2).tsum_add hs3,
        hs1.tsum_add hs2, tsum_mul_left, htsum_pmf, mul_one, ← clockTimeLogMean_def]
      simp only [hpx0, ↓reduceIte]
      ring
  simp_rw [hinner_split, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one p,
    one_mul]
  rw [shannonEntropyBits_eq_sum_neg_mul_logb p, ← logRatioExpect_def, ← gammaExpect_def]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

/-- General form of Lemma `lem:biasmall` for any finite alphabet `X` and `M ≥ 3` with
`|X| < 2^{M - 1}`. -/
theorem lem_biasmall_general {X : Type*} [Fintype X] {M : ℕ} (hM : 3 ≤ M)
    (hcard : (Fintype.card X : ℝ) < (2 : ℝ) ^ (M - 1)) (p : PMF X) :
    |centeredInfCounterExpect M p + shannonEntropyBits p| ≤
      (10 : ℝ) ^ (-5 : ℤ) +
        (Fintype.card X : ℝ) * (∑' m : ℕ, (m : ℝ)⁻¹ * (clockTimeDist M m).toReal) +
        min 1 (2 * (10 : ℝ) ^ 8 * Real.sqrt (Fintype.card X) *
          ∑' m : ℕ, (m : ℝ) ^ (-(1 / 2 : ℝ)) * (clockTimeDist M m).toReal) := by
  have heq : centeredInfCounterExpect M p + shannonEntropyBits p =
      logRatioExpect M p + gammaExpect M p := by
    rw [centeredInfCounterExpect_def, infCounterExpect_eq (by omega) p]; ring
  rw [heq]
  have ⟨h0, h1⟩ := lem_smallratio_general (M := M) (by omega) p
  have hg := lem_gammaB_general hM hcard p
  calc |logRatioExpect M p + gammaExpect M p|
      ≤ |logRatioExpect M p| + |gammaExpect M p| := abs_add_le _ _
    _ = logRatioExpect M p + |gammaExpect M p| := by rw [abs_of_nonneg h0]
    _ ≤ _ := by linarith

/-- Specialized Lemma `lem:biasmall` (`EntropyPaper.tex`,
lines 422–444): for `2 ≤ n`, `1 < c`, and `M = clockStates n c`,
`|E[C̄_{N_X}^∞] + H(p)| ≤ 10^{-5} + φ_c(n)`. -/
theorem lem_biasmall {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (p : PMF (Fin n)) :
    |centeredInfCounterExpect (clockStates n c) p + shannonEntropyBits p| ≤
      (10 : ℝ) ^ (-5 : ℤ) +
        ((Real.exp 1 + 1) * (n : ℝ) ^ (-(c - 1) + morrisV n c 1) +
          min 1 (psiCConst * (n : ℝ) ^ (-(c - 1) / 2 + morrisV n c (1 / 2)))) := by
  have hM : 2 ≤ clockStates n c := clockStates_ge_two hn (by linarith)
  have heq : centeredInfCounterExpect (clockStates n c) p + shannonEntropyBits p =
      logRatioExpect (clockStates n c) p + gammaExpect (clockStates n c) p := by
    rw [centeredInfCounterExpect_def, infCounterExpect_eq hM p]; ring
  rw [heq]
  have ⟨h0, h1⟩ := lem_smallratio hn hc p
  have hg := lem_gammaB hn hc p
  calc |logRatioExpect (clockStates n c) p + gammaExpect (clockStates n c) p|
      ≤ |logRatioExpect (clockStates n c) p| + |gammaExpect (clockStates n c) p| := abs_add_le _ _
    _ = logRatioExpect (clockStates n c) p + |gammaExpect (clockStates n c) p| := by
        rw [abs_of_nonneg h0]
    _ ≤ _ := by linarith

end InfCounterBias

end Papers.arxiv_2406_06312

end
