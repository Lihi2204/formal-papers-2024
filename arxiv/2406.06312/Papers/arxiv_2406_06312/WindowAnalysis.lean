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

public import Papers.arxiv_2406_06312.EpochBias

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Window Analysis: Truncated Counter Bias and Bernoulli Readout (`lem:Mor_bias`, `lem:bias_mach`)

Formalization of Lemmas `lem:Mor_bias` and `lem:bias_mach` (Section 3.3 and Appendix C) in
Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`), re-exporting
`EpochWindow` (`lem:smallratio`) and `EpochBias` (`lem:gammaB`, `lem:biasmall`).

## Main Results

- `truncCounterProbLt`, `truncCounterProbLt_gt_one_sub_rpow`, `truncCounterProbLt_gt_half`:
  non-saturation probability `Pr(C_{N_X}^∞ < 2M) > 1 - K^{-c} > 1 / 2`.
- `lem_mor_bias_general`, `lem_mor_bias` (`\label{lem:Mor_bias}`, Appendix C):
  `|E[C_{N_X}^∞] - E[C_{N_X}^∞ | C_{N_X}^∞ < 2M]| ≤ K^{-c} · 100(c log₂ K + 2)/(1 - 0.5 K^{-c})²`.
- `cleanBiasParam`, `entEstOffset`, `lem_bias_mach_general`, `lem_bias_mach`: clean Bernoulli
  bias parameter
  `θ = 1 - E[C_{N_X}^∞ | C_{N_X}^∞ < 2M] / (2M) = a + (H(p) + b) / (2M)` with
  `|b| ≤ 10^{-5} + ψ_c(n)` and `0 < θ < 1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

section TruncatedCounter

/-- Non-saturation probability `Pr(C_{N_X}^∞ < 2M)` over a single clock epoch. -/
def truncCounterProbLt {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  ∑ k ∈ Finset.range (2 * M), (infCounterEpochDist M p k).toReal

lemma truncCounterProbLt_def {X : Type*} (M : ℕ) (p : PMF X) :
    truncCounterProbLt M p =
      ∑ k ∈ Finset.range (2 * M), (infCounterEpochDist M p k).toReal := by
  rfl

/-- Conditioned expectation `E[C_{N_X}^∞ | C_{N_X}^∞ < 2M]` of non-saturating epoch outputs. -/
def truncCounterExpect {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  (∑ k ∈ Finset.range (2 * M), (k : ℝ) * (infCounterEpochDist M p k).toReal) /
    truncCounterProbLt M p

lemma truncCounterExpect_def {X : Type*} (M : ℕ) (p : PMF X) :
    truncCounterExpect M p =
      (∑ k ∈ Finset.range (2 * M), (k : ℝ) * (infCounterEpochDist M p k).toReal) /
        truncCounterProbLt M p := by
  rfl

/-- Centered non-saturating expectation
`E[C̄_{N_X}] = E[C_{N_X}^∞ | C_{N_X}^∞ < 2M] - μ - E[log₂ N]`. -/
def centeredTruncCounterExpect {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  truncCounterExpect M p - flajoletMu - clockTimeLogMean M

lemma centeredTruncCounterExpect_def {X : Type*} (M : ℕ) (p : PMF X) :
    centeredTruncCounterExpect M p =
      truncCounterExpect M p - flajoletMu - clockTimeLogMean M := by
  rfl

private lemma toReal_tsum_pmf_mul_le_one {α : Type*} (q : PMF α) (f : α → ℝ≥0∞)
    (hf : ∀ a, f a ≤ 1) :
    (∑' a : α, q a * f a).toReal = ∑' a : α, (q a).toReal * (f a).toReal := by
  have hne : ∀ a : α, q a * f a ≠ ⊤ := fun a ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top q a) (ne_top_of_le_ne_top ENNReal.one_ne_top (hf a))
  rw [ENNReal.tsum_toReal_eq hne]
  exact tsum_congr fun a ↦ ENNReal.toReal_mul

private lemma flajoletDist_tail_le {L : ℕ} (hL : 1 ≤ L) (nx : ℕ) :
    ∑' k : ℕ, (if L ≤ k then (flajoletDist nx k).toReal else 0) ≤
      (nx : ℝ) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
  induction nx with
  | zero =>
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [flajoletDist_zero, PMF.pure_apply, hk])]
    have h0 : ¬ L ≤ 0 := by omega
    simp [h0]
  | succ nx ih =>
    have hsupp : ∀ (m : ℕ) (f : ℕ → ℝ),
        (∑' k : ℕ, if L ≤ k then f k * (flajoletDist m k).toReal else 0) =
          ∑ k ∈ Finset.range (m + 1), if L ≤ k then f k * (flajoletDist m k).toReal else 0 := by
      intro m f
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hk), ENNReal.toReal_zero, mul_zero,
        ite_self]
    have hsum_eq :
        (∑' k : ℕ, if L ≤ k then (flajoletDist (nx + 1) k).toReal else 0) =
          ∑ s ∈ Finset.range (nx + 1), (flajoletDist nx s).toReal *
            ((if L ≤ s + 1 then (2 : ℝ) ^ (-(s : ℤ)) else 0) +
              (if L ≤ s then 1 - (2 : ℝ) ^ (-(s : ℤ)) else 0)) := by
      have hfin : (∑' k : ℕ, if L ≤ k then (flajoletDist (nx + 1) k).toReal else 0) =
          ∑ k ∈ Finset.range (nx + 2),
            (if L ≤ k then (1 : ℝ) else 0) * (flajoletDist (nx + 1) k).toReal := by
        rw [tsum_eq_sum (s := Finset.range (nx + 2)) (fun k hk ↦ ?_)]
        · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        · rw [Finset.mem_range, not_lt] at hk
          rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hk), ENNReal.toReal_zero,
            ite_self]
      rw [hfin]
      have hstep (k : ℕ) : (flajoletDist (nx + 1) k).toReal =
          ∑ s ∈ Finset.range (nx + 1),
            (flajoletDist nx s).toReal * (morrisStep s k).toReal := by
        rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_sum (s := Finset.range (nx + 1))
          (fun s hs ↦ by
            rw [Finset.mem_range, not_lt] at hs
            rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hs), zero_mul]),
          ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul
      simp_rw [hstep, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      have hpair : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (nx + 2) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hpair (fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [morrisStep_apply, hk.1, hk.2]), Finset.sum_pair (by omega : s ≠ s + 1)]
      have hinv : (((2 : ℝ≥0∞) ^ s)⁻¹).toReal = (2 : ℝ) ^ (-(s : ℤ)) := by
        rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, zpow_neg, zpow_natCast]
      have hsub : (1 - ((2 : ℝ≥0∞) ^ s)⁻¹).toReal = 1 - (2 : ℝ) ^ (-(s : ℤ)) := by
        rw [ENNReal.toReal_sub_of_le (by rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num))
          ENNReal.one_ne_top, ENNReal.toReal_one, hinv]
      simp only [morrisStep_apply, show s ≠ s + 1 by omega, ↓reduceIte, hinv, hsub]
      split_ifs <;> ring
    rw [hsum_eq]
    have hpt : ∀ s ∈ Finset.range (nx + 1),
        (flajoletDist nx s).toReal *
          ((if L ≤ s + 1 then (2 : ℝ) ^ (-(s : ℤ)) else 0) +
            (if L ≤ s then 1 - (2 : ℝ) ^ (-(s : ℤ)) else 0)) ≤
        (flajoletDist nx s).toReal *
          ((2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) + if L ≤ s then 1 else 0) := by
      intro s _
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hs : L ≤ s
      · have hs1 : L ≤ s + 1 := by omega
        simp only [hs, hs1, ↓reduceIte]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) by positivity]
      · by_cases hs1 : L ≤ s + 1
        · have hs_eq : s = L - 1 := by omega
          subst hs_eq
          simp only [hs, hs1, ↓reduceIte, add_zero]
          exact le_rfl
        · simp only [hs, hs1, ↓reduceIte, add_zero]
          positivity
    refine (Finset.sum_le_sum hpt).trans ?_
    have hsum1 : ∑ s ∈ Finset.range (nx + 1), (flajoletDist nx s).toReal = 1 := by
      have hs : ∑ s ∈ Finset.range (nx + 1), flajoletDist nx s = 1 := by
        rw [← (flajoletDist nx).tsum_coe, tsum_eq_sum]
        intro k hk; rw [Finset.mem_range, not_lt] at hk
        exact flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le hk)
      rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hs, ENNReal.toReal_one]
    have hsplit : ∑ s ∈ Finset.range (nx + 1), (flajoletDist nx s).toReal *
        ((2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) + if L ≤ s then 1 else 0) =
        (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) +
          ∑' k : ℕ, if L ≤ k then (flajoletDist nx k).toReal else 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
      congr 1
      have hsub := hsupp nx (fun _ ↦ 1)
      simp only [one_mul] at hsub
      rw [hsub]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hsplit]
    have ih' := ih
    push_cast; linarith

private lemma tsum_finset_sum_enn {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑ x ∈ s, f x k) = ∑ x ∈ s, ∑' k : ℕ, f x k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ih]

lemma infCounterEpochDist_tail_prob_le {X : Type*} [Finite X] {M L : ℕ}
    (hM : 2 ≤ M) (hL : 1 ≤ L) (p : PMF X) :
    ∑' k : ℕ, (if L ≤ k then (infCounterEpochDist M p k).toReal else 0) ≤
      clockTimeMean M * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hM1 : 1 ≤ M := by omega
  have htsum_enn :
      (∑' k : ℕ, if L ≤ k then infCounterEpochDist M p k else 0) =
        ∑ x : X, p x * ∑' m : ℕ, clockTimeDist M m *
          ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (j + 1) *
            ∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0 := by
    simp_rw [infCounterEpochDist_def, PMF.bind_apply, tsum_fintype]
    have hsplit_ite : ∀ k : ℕ,
        (if L ≤ k then ∑ x : X, p x * ∑' a : ℕ, epochCountDist M p x a * flajoletDist a k else 0) =
          ∑ x : X, p x * if L ≤ k then ((epochCountDist M p x).bind flajoletDist) k else 0 := by
      intro k
      split_ifs with hk
      · exact Finset.sum_congr rfl fun x _ ↦ by rw [← PMF.bind_apply]
      · simp
    simp_rw [hsplit_ite]
    rw [tsum_finset_sum_enn]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    simp_rw [PMF.bind_apply, epochCountDist_def, PMF.bind_apply]
    have hrew_k : ∀ k : ℕ,
        (if L ≤ k then ∑' j : ℕ, (∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
          ENNReal.toReal_nonneg (toReal_coe_le_one p x) j) * flajoletDist j k else 0) =
        ∑' m : ℕ, clockTimeDist M m * ∑' j : ℕ, windowCountPMF m (p x).toReal
          ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
          (if L ≤ k then flajoletDist j k else 0) := fun k ↦ by
      split_ifs with hk
      · have hmul : ∀ j : ℕ,
            (∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) j) * flajoletDist j k =
            ∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) j * flajoletDist j k :=
          fun _ ↦ ENNReal.tsum_mul_right.symm
        simp_rw [hmul]
        rw [tsum_comm]
        refine tsum_congr fun m ↦ ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun j ↦ by ring
      · simp
    simp_rw [hrew_k]
    rw [tsum_comm]
    refine tsum_congr fun m ↦ ?_
    rw [ENNReal.tsum_mul_left]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      congr 1
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
      rw [tsum_eq_sum (s := Finset.Icc 1 m) (fun j hj ↦ ?_)]
      · refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          have hj_eq : j - 1 + 1 = j := by omega
          rw [hj_eq]
      · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with h0 | hgt
        · have hj0 : j = 0 := by omega
          subst hj0
          rw [windowCountPMF_zero, zero_mul]
        · have hmax : max 1 m < j := by rw [Nat.max_eq_right hm1]; exact hgt
          rw [windowCountPMF_apply_of_gt _ _ _ hmax, zero_mul]
  have hto_real := congrArg ENNReal.toReal htsum_enn
  have hlhs_eq : (∑' k : ℕ, if L ≤ k then infCounterEpochDist M p k else 0).toReal =
      ∑' k : ℕ, if L ≤ k then (infCounterEpochDist M p k).toReal else 0 := by
    rw [ENNReal.tsum_toReal_eq (fun k ↦ by split_ifs <;> [exact PMF.apply_ne_top _ k; simp])]
    exact tsum_congr fun k ↦ by split_ifs <;> simp
  have hsumm_m : ∀ x : X, Summable fun m : ℕ ↦ (clockTimeDist M m).toReal *
      ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
        (toReal_coe_le_one p x) (j + 1)).toReal *
        ∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0 := fun x ↦ by
    refine (ENNReal.summable_toReal (f := fun m ↦ clockTimeDist M m)
      (by rw [(clockTimeDist M).tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have h1 : ∀ j,
          (∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0) ≤ 1 := fun j ↦ by
        have hs : Summable fun k : ℕ ↦ if L ≤ k then (flajoletDist (j + 1) k).toReal else 0 :=
          (ENNReal.summable_toReal (f := fun k ↦ flajoletDist (j + 1) k)
            (by rw [(flajoletDist (j + 1)).tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
            (fun _ ↦ by split_ifs <;> positivity)
            (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
        calc _ ≤ ∑' k : ℕ, (flajoletDist (j + 1) k).toReal :=
              hs.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
                (ENNReal.summable_toReal (f := fun k ↦ flajoletDist (j + 1) k)
                  (by rw [(flajoletDist (j + 1)).tsum_coe]; exact ENNReal.one_ne_top))
          _ = 1 := by
              rw [← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), PMF.tsum_coe,
                ENNReal.toReal_one]
      calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal *
            ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              (toReal_coe_le_one p x) (j + 1)).toReal * 1 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (h1 j) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        _ = (clockTimeDist M m).toReal := by
            simp_rw [mul_one]; rw [sum_windowCount_range_eq_one hm1, mul_one]
  have hrhs_eq : (∑ x : X, p x * ∑' m : ℕ, clockTimeDist M m *
        ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1) *
          ∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0).toReal =
      ∑ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1)).toReal *
          ∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0 := by
    have hfl_tail_le : ∀ j : ℕ, (∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0) ≤ 1 :=
      fun j ↦ by
        calc (∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0)
            ≤ ∑' k : ℕ, flajoletDist (j + 1) k :=
              tsum_le_tsum fun k ↦ by split_ifs <;> [exact le_rfl; exact zero_le]
          _ = 1 := PMF.tsum_coe _
    have hsum_j_le : ∀ (x : X) (m : ℕ),
        ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1) *
          (∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0) ≤ 1 := fun x m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        calc ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
              (toReal_coe_le_one p x) (j + 1) *
              (∑' k : ℕ, if L ≤ k then flajoletDist (j + 1) k else 0)
            ≤ ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1) * 1 :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfl_tail_le j) zero_le
          _ = 1 := by simp_rw [mul_one]; exact sum_windowCount_enn_eq_one hm1 _ _
    rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by
      refine ne_top_of_le_ne_top (b := 1) ENNReal.one_ne_top ?_
      calc ∑' m : ℕ, clockTimeDist M m * _ ≤ ∑' m : ℕ, clockTimeDist M m * 1 :=
            tsum_le_tsum fun m ↦ mul_le_mul_of_nonneg_left (hsum_j_le x m) zero_le
        _ = 1 := by simp_rw [mul_one]; exact PMF.tsum_coe _))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [toReal_tsum_pmf_mul_le_one _ _ (hsum_j_le x)]
    refine tsum_congr fun m ↦ ?_
    congr 1
    rw [ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hfl_tail_le j)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.tsum_toReal_eq (fun k ↦ by
      split_ifs <;> [exact PMF.apply_ne_top _ k; simp])]
    congr 1
    exact tsum_congr fun k ↦ by split_ifs <;> simp
  rw [hlhs_eq, hrhs_eq] at hto_real
  rw [hto_real]
  have hmean_sum := (clockTimeMean_hasSum hM1).summable
  have hpt : ∀ x : X, (p x).toReal * ∑' m : ℕ, (clockTimeDist M m).toReal *
      ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
        (toReal_coe_le_one p x) (j + 1)).toReal *
        (∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0) ≤
      (p x).toReal * (clockTimeMean M * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ))) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hterm_m : ∀ m : ℕ, (clockTimeDist M m).toReal *
        ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
          (toReal_coe_le_one p x) (j + 1)).toReal *
          (∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0) ≤
        ((m : ℝ) * (clockTimeDist M m).toReal) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hsum_j : ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
            (toReal_coe_le_one p x) (j + 1)).toReal *
            (∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0) ≤
            (m : ℝ) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
          calc ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1)).toReal *
                (∑' k : ℕ, if L ≤ k then (flajoletDist (j + 1) k).toReal else 0)
              ≤ ∑ j ∈ Finset.range m, (windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                  (toReal_coe_le_one p x) (j + 1)).toReal *
                  ((m : ℝ) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ))) := by
                refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg
                have hfl := flajoletDist_tail_le hL (j + 1)
                have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast (Finset.mem_range.mp hj)
                exact hfl.trans (mul_le_mul_of_nonneg_right hjm (by positivity))
            _ = (m : ℝ) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
                rw [← Finset.sum_mul, sum_windowCount_range_eq_one hm1, one_mul]
        calc (clockTimeDist M m).toReal * _ ≤ (clockTimeDist M m).toReal *
              ((m : ℝ) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_left hsum_j ENNReal.toReal_nonneg
          _ = ((m : ℝ) * (clockTimeDist M m).toReal) *
                (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by ring
    calc ∑' m : ℕ, (clockTimeDist M m).toReal * _
        ≤ ∑' m : ℕ, ((m : ℝ) * (clockTimeDist M m).toReal) * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) :=
          (hsumm_m x).tsum_le_tsum hterm_m (hmean_sum.mul_right _)
      _ = clockTimeMean M * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
          rw [tsum_mul_right, ← clockTimeMean_def]
  calc ∑ x : X, (p x).toReal * _ ≤ ∑ x : X, (p x).toReal *
        (clockTimeMean M * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ))) := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = clockTimeMean M * (2 : ℝ) ^ (-((L - 1 : ℕ) : ℤ)) := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one p, one_mul]

/-- For `M = clockStates K c` (`2 ≤ K`, `1 < c`), the non-saturation probability satisfies
`1 - K^{-c} ≤ truncCounterProbLt (clockStates K c) p ≤ 1`. -/
lemma truncCounterProbLt_ge_one_sub_rpow {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    1 - (K : ℝ) ^ (-c) ≤ truncCounterProbLt (clockStates K c) p ∧
      truncCounterProbLt (clockStates K c) p ≤ 1 := by
  set M := clockStates K c
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two hK hc0
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have h2M_ge : 2 * (K : ℝ) ^ c ≤ (2 : ℝ) ^ M := two_pow_clockStates_ge
  have h2M1_ge : (K : ℝ) ^ c ≤ (2 : ℝ) ^ (M - 1) := by
    have h2 : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M)]
    linarith
  have hsumm_pmf : Summable fun k : ℕ ↦ (infCounterEpochDist M p k).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_pmf_one : ∑' k : ℕ, (infCounterEpochDist M p k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ PMF.apply_ne_top _ k), PMF.tsum_coe,
      ENNReal.toReal_one]
  set Pge : ℝ := ∑' k : ℕ, if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0
  have hsumm_ge : Summable fun k : ℕ ↦
      if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0 :=
    hsumm_pmf.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hPge_nn : 0 ≤ Pge := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hPlt_add : truncCounterProbLt M p + Pge = 1 := by
    rw [truncCounterProbLt_def, ← hsum_pmf_one]
    have hsplit1 := hsumm_pmf.sum_add_tsum_nat_add (2 * M)
    have hsplit2 := hsumm_ge.sum_add_tsum_nat_add (2 * M)
    have h0 : ∑ k ∈ Finset.range (2 * M),
        (if 2 * M ≤ k then (infCounterEpochDist M p k).toReal else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [not_le.mpr (Finset.mem_range.mp hk)]
    rw [h0, zero_add] at hsplit2
    have hts : (∑' j : ℕ, (infCounterEpochDist M p (j + 2 * M)).toReal) = Pge := by
      have hsub_eq : (∑' j : ℕ, if 2 * M ≤ j + 2 * M then
          (infCounterEpochDist M p (j + 2 * M)).toReal else 0) = Pge := hsplit2
      rw [← hsub_eq]
      exact tsum_congr fun j ↦ by simp [show 2 * M ≤ j + 2 * M by omega]
    linarith
  have hPge_le : Pge ≤ (K : ℝ) ^ (-c) := by
    have htail := infCounterEpochDist_tail_prob_le hM2 (by omega : 1 ≤ 2 * M) p
    rw [clockTimeMean_eq (by omega : 1 ≤ M)] at htail
    have hpow_le : ((2 : ℝ) ^ M - 2) * (2 : ℝ) ^ (-((2 * M - 1 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      have hsub : (2 : ℝ) ^ M - 2 ≤ (2 : ℝ) ^ M := by linarith
      calc ((2 : ℝ) ^ M - 2) * ((2 : ℝ) ^ (2 * M - 1))⁻¹
          ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (2 * M - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = ((2 : ℝ) ^ (M - 1))⁻¹ := by
            have h2M : (2 : ℝ) ^ (2 * M - 1) = (2 : ℝ) ^ M * (2 : ℝ) ^ (M - 1) := by
              rw [← pow_add]; congr 1; omega
            rw [h2M, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hK_le : (2 : ℝ) ^ (-((M - 1 : ℕ) : ℤ)) ≤ (K : ℝ) ^ (-c) := by
      rw [zpow_neg, zpow_natCast, Real.rpow_neg hK_pos.le]
      exact inv_anti₀ (by positivity) h2M1_ge
    exact htail.trans (hpow_le.trans hK_le)
  exact ⟨by linarith, by linarith⟩

lemma truncCounterProbLt_gt_half {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    1 / 2 < truncCounterProbLt (clockStates K c) p := by
  have ⟨hge, _⟩ := truncCounterProbLt_ge_one_sub_rpow hK hc p
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKc_gt2 : (2 : ℝ) < (K : ℝ) ^ c := by
    have hK1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    calc (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      _ = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (K : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt hK1 hc
  have hK_negc_lt : (K : ℝ) ^ (-c) < 1 / 2 := by
    rw [Real.rpow_neg hK_pos.le]
    simpa using inv_strictAnti₀ (by positivity) hKc_gt2
  linarith

private lemma hasSum_succ_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ) * r ^ l) (1 / (1 - r) ^ 2) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : HasSum (fun l : ℕ ↦ (l : ℝ) * r ^ l) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun l : ℕ ↦ r ^ l) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1
  have hcomb := h1.add h2
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hval : r / (1 - r) ^ 2 + 1 / (1 - r) = 1 / (1 - r) ^ 2 := by
    field_simp; ring
  rw [hval] at hcomb
  exact hcomb.congr_fun fun l ↦ by push_cast; ring

/-- General form of Lemma `lem:Mor_bias` (Appendix C, lines 890–950): for any finite alphabet `X`
and `M = clockStates K c` (`2 ≤ K`, `1 < c`),
`|E[C_{N_X}^∞] - E[C_{N_X}^∞ | C_{N_X}^∞ < 2M]| ≤ K^{-c} · 100(c log₂ K + 2)/(1 - 0.5 K^{-c})²`. -/
theorem lem_mor_bias_general {X : Type*} [Finite X] {K : ℕ} {c : ℝ}
    (hK : 2 ≤ K) (hc : 1 < c) (p : PMF X) :
    |infCounterExpect (clockStates K c) p - truncCounterExpect (clockStates K c) p| ≤
      (K : ℝ) ^ (-c) *
        (100 * (c * Real.logb 2 K + 2) / (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by
  let _ : Fintype X := Fintype.ofFinite X
  set M := clockStates K c
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two hK hc0
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 K + 2 := clockStates_le_logb_add_two hK hc0
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hKc_gt2 : (2 : ℝ) < (K : ℝ) ^ c := by
    have hK1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
    calc (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      _ = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ < (K : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt hK1 hc
  have hK_negc_lt : (K : ℝ) ^ (-c) < 1 / 2 := by
    rw [Real.rpow_neg hK_pos.le]
    simpa using inv_strictAnti₀ (by positivity) hKc_gt2
  have hK_negc_pos : 0 < (K : ℝ) ^ (-c) := Real.rpow_pos_of_pos hK_pos _
  have h2M_ge : 2 * (K : ℝ) ^ c ≤ (2 : ℝ) ^ M := two_pow_clockStates_ge
  have ⟨hPlt_ge_rpow, hPlt_le⟩ := truncCounterProbLt_ge_one_sub_rpow hK hc p
  have hPlt_ge : 1 / 2 < truncCounterProbLt M p := truncCounterProbLt_gt_half hK hc p
  have hPlt_pos : 0 < truncCounterProbLt M p := by linarith
  set Pge : ℝ := 1 - truncCounterProbLt M p
  have hPge_nn : 0 ≤ Pge := by dsimp [Pge]; linarith
  have hPge_le : Pge ≤ (K : ℝ) ^ (-c) := by dsimp [Pge]; linarith
  have hsumm_k := infCounterExpect_summable hM2 p
  have hsumm_pmf : Summable fun k : ℕ ↦ (infCounterEpochDist M p k).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum_pmf_one : ∑' k : ℕ, (infCounterEpochDist M p k).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k ↦ PMF.apply_ne_top _ k), PMF.tsum_coe,
      ENNReal.toReal_one]
  set tailMom : ℝ :=
    ∑' k : ℕ, if 2 * M ≤ k then (k : ℝ) * (infCounterEpochDist M p k).toReal else 0
  have hsumm_tail : Summable fun k : ℕ ↦
      if 2 * M ≤ k then (k : ℝ) * (infCounterEpochDist M p k).toReal else 0 :=
    hsumm_k.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
  have htail_nn : 0 ≤ tailMom := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hE_split :
      infCounterExpect M p = truncCounterProbLt M p * truncCounterExpect M p + tailMom := by
    rw [truncCounterExpect_def, mul_div_cancel₀ _ hPlt_pos.ne', infCounterExpect_def]
    have hsplit2 := hsumm_k.sum_add_tsum_nat_add (2 * M)
    have htail_eq : (∑' j : ℕ, ((j + 2 * M : ℕ) : ℝ) *
        (infCounterEpochDist M p (j + 2 * M)).toReal) = tailMom := by
      have hsplit3 := hsumm_tail.sum_add_tsum_nat_add (2 * M)
      have h0 : ∑ k ∈ Finset.range (2 * M),
          (if 2 * M ≤ k then (k : ℝ) * (infCounterEpochDist M p k).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [not_le.mpr (Finset.mem_range.mp hk)]
      rw [h0, zero_add] at hsplit3
      dsimp only [tailMom]
      rw [← hsplit3]
      exact tsum_congr fun j ↦ by simp [show 2 * M ≤ j + 2 * M by omega]
    linarith
  have htrunc_nn : 0 ≤ truncCounterExpect M p := by
    rw [truncCounterExpect_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) hPlt_pos.le
  have hgap_le : |infCounterExpect M p - truncCounterExpect M p| ≤
      max tailMom (infCounterExpect M p * Pge / truncCounterProbLt M p) := by
    have hlo : infCounterExpect M p - tailMom ≤ truncCounterExpect M p := by
      have h1 : truncCounterProbLt M p * truncCounterExpect M p ≤ truncCounterExpect M p :=
        mul_le_of_le_one_left htrunc_nn hPlt_le
      linarith
    have hhi : truncCounterExpect M p - infCounterExpect M p ≤
        infCounterExpect M p * Pge / truncCounterProbLt M p := by
      have h2 : truncCounterExpect M p ≤ infCounterExpect M p / truncCounterProbLt M p :=
        (le_div_iff₀ hPlt_pos).mpr (by linarith)
      have hdiff : infCounterExpect M p / truncCounterProbLt M p - infCounterExpect M p =
          infCounterExpect M p * Pge / truncCounterProbLt M p := by
        dsimp [Pge]; field_simp [hPlt_pos.ne']
      linarith
    have hneg : -(max tailMom (infCounterExpect M p * Pge / truncCounterProbLt M p)) ≤
        infCounterExpect M p - truncCounterExpect M p := by
      have hm := le_max_right tailMom (infCounterExpect M p * Pge / truncCounterProbLt M p)
      linarith
    have hpos : infCounterExpect M p - truncCounterExpect M p ≤
        max tailMom (infCounterExpect M p * Pge / truncCounterProbLt M p) := by
      have hm := le_max_left tailMom (infCounterExpect M p * Pge / truncCounterProbLt M p)
      linarith
    exact abs_le.mpr ⟨hneg, hpos⟩
  have hEinf_le : infCounterExpect M p ≤ c * Real.logb 2 K + 3 := by
    have h1 : infCounterExpect M p ≤ clockTimeLogMean M + 1 := by
      have hfl_le : ∀ (m j : ℕ), 1 ≤ m → j < m →
          flajoletMean (j + 1) ≤ Real.logb 2 (m : ℝ) + 1 := fun m j hm1 hj ↦ by
        have hfl := flajoletMean_le_logb_succ (j + 1)
        have hjm : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
        have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hlog : Real.logb 2 (((j + 1 : ℕ) : ℝ) + 1) ≤ Real.logb 2 (2 * (m : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) (by push_cast; linarith)
        rw [Real.logb_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
          Real.logb_self_eq_one one_lt_two] at hlog
        linarith
      have hts_enn : (∑' k : ℕ, (k : ℝ≥0∞) * infCounterEpochDist M p k) ≤
          ENNReal.ofReal (clockTimeLogMean M + 1) := by
        rw [tsum_k_mul_infCounterEpochDist_enn hM2 p]
        have hlog_summ := clockTimeLogMean_summable (by omega : 1 ≤ M)
        have hlog_nn : ∀ m : ℕ, 0 ≤ Real.logb 2 (m : ℝ) := fun m ↦ by
          rcases m with _ | m
          · simp
          · exact Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.succ_pos m)
        have hinner_x : ∀ x : X,
            (∑' m : ℕ, clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
              ENNReal.ofReal (flajoletMean (j + 1))) ≤
              ENNReal.ofReal (clockTimeLogMean M + 1) := by
          intro x
          have htm : ∀ m : ℕ, clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m
              (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
              ENNReal.ofReal (flajoletMean (j + 1)) ≤
              clockTimeDist M m * ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) := fun m ↦ by
            rcases eq_or_ne m 0 with rfl | hm0
            · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
            · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              calc ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    (toReal_coe_le_one p x) (j + 1) * ENNReal.ofReal (flajoletMean (j + 1))
                  ≤ ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                      (toReal_coe_le_one p x) (j + 1) *
                        ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) :=
                    Finset.sum_le_sum fun j hj ↦
                      mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
                        (hfl_le m j hm1 (Finset.mem_range.mp hj))) zero_le
                _ = ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1) := by
                    rw [← Finset.sum_mul, sum_windowCount_enn_eq_one hm1, one_mul]
          refine (tsum_le_tsum htm).trans_eq ?_
          have hhs : HasSum
              (fun m : ℕ ↦ (Real.logb 2 (m : ℝ) + 1) * (clockTimeDist M m).toReal)
              (clockTimeLogMean M + 1) := by
            have hcs : Summable fun m : ℕ ↦ (clockTimeDist M m).toReal :=
              ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
            have hc1 : ∑' m : ℕ, (clockTimeDist M m).toReal = 1 := by
              rw [← ENNReal.tsum_toReal_eq (fun m ↦ PMF.apply_ne_top _ m), PMF.tsum_coe,
                ENNReal.toReal_one]
            have hadd := hlog_summ.hasSum.add hcs.hasSum
            rw [← clockTimeLogMean_def, hc1] at hadd
            exact hadd.congr_fun fun m ↦ by ring
          have heq_of :
              (∑' m : ℕ, clockTimeDist M m * ENNReal.ofReal (Real.logb 2 (m : ℝ) + 1)) =
                ∑' m : ℕ, ENNReal.ofReal
                  ((Real.logb 2 (m : ℝ) + 1) * (clockTimeDist M m).toReal) := by
            refine tsum_congr fun m ↦ ?_
            rw [ENNReal.ofReal_mul (by linarith [hlog_nn m]),
              ENNReal.ofReal_toReal (PMF.apply_ne_top _ m), mul_comm]
          rw [heq_of, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg
            (by linarith [hlog_nn m]) ENNReal.toReal_nonneg) hhs.summable, hhs.tsum_eq]
        calc ∑ x : X, p x * _ ≤ ∑ x : X, p x * ENNReal.ofReal (clockTimeLogMean M + 1) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner_x x) zero_le
          _ = ENNReal.ofReal (clockTimeLogMean M + 1) := by
              rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional X),
                PMF.tsum_coe, one_mul]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hts_enn
      rw [ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
        (PMF.apply_ne_top _ k)), ENNReal.toReal_ofReal
        (by linarith [clockTimeLogMean_nonneg (M := M)])] at hto
      rw [infCounterExpect_def]
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hto
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hlogM := clockTimeLogMean_le hM2
    linarith
  have hterm2_le : infCounterExpect M p * Pge / truncCounterProbLt M p ≤
      (K : ℝ) ^ (-c) *
        (100 * (c * Real.logb 2 K + 2) / (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by
    have hEinf_nn : 0 ≤ infCounterExpect M p := by
      rw [infCounterExpect_def]
      exact tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg
    have hlogK_ge1 : 1 ≤ Real.logb 2 (K : ℝ) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hK)
    have hnum_le : 2 * (c * Real.logb 2 K + 3) ≤ 100 * (c * Real.logb 2 K + 2) := by
      nlinarith
    have hden_le : (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by linarith
      have h2 : 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) ≤ 1 := by linarith
      nlinarith
    have hden_pos : 0 < (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 := by
      have h1 : 0 < 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by linarith
      positivity
    calc infCounterExpect M p * Pge / truncCounterProbLt M p
        ≤ (c * Real.logb 2 K + 3) * (K : ℝ) ^ (-c) / (1 / 2) := by
          gcongr
      _ = (K : ℝ) ^ (-c) * (2 * (c * Real.logb 2 K + 3)) := by ring
      _ ≤ (K : ℝ) ^ (-c) * (100 * (c * Real.logb 2 K + 2)) := by gcongr
      _ ≤ (K : ℝ) ^ (-c) * (100 * (c * Real.logb 2 K + 2) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by
          gcongr
          exact le_div_self (by positivity) hden_pos hden_le
  have htail_le : tailMom ≤ (K : ℝ) ^ (-c) *
      (100 * (c * Real.logb 2 K + 2) / (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by
    set q : ℝ := (2 : ℝ) ^ (-(M : ℤ))
    have hq_pos : 0 < q := by positivity
    have hq_le : q ≤ (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by
      dsimp [q]; rw [zpow_neg, zpow_natCast, Real.rpow_neg hK_pos.le]
      calc ((2 : ℝ) ^ M)⁻¹ ≤ (2 * (K : ℝ) ^ c)⁻¹ := inv_anti₀ (by positivity) h2M_ge
        _ = (1 / 2 : ℝ) * ((K : ℝ) ^ c)⁻¹ := by ring
    have hq_lt1 : q < 1 := by linarith
    have halpha_sum : Summable (fun a : ℕ ↦ ((a + 3 : ℕ) : ℝ) * q ^ (a + 2)) ∧
        (∑' a : ℕ, ((a + 3 : ℕ) : ℝ) * q ^ (a + 2)) ≤ 3 * q ^ 2 / (1 - q) ^ 2 := by
      have hs1 := hasSum_succ_mul_geom hq_pos.le hq_lt1
      have hs2 : HasSum (fun a : ℕ ↦ q ^ a) (1 / (1 - q)) := by
        simpa [one_div] using hasSum_geometric_of_lt_one hq_pos.le hq_lt1
      have hcomb : HasSum (fun a : ℕ ↦ ((a + 3 : ℕ) : ℝ) * q ^ (a + 2))
          (q ^ 2 * (1 / (1 - q) ^ 2 + 2 * (1 / (1 - q)))) :=
        ((hs1.add (hs2.mul_left 2)).mul_left (q ^ 2)).congr_fun fun a ↦ by
          rw [pow_add q a 2]; push_cast; ring
      refine ⟨hcomb.summable, ?_⟩
      rw [hcomb.tsum_eq]
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
      have hid : q ^ 2 * (1 / (1 - q) ^ 2 + 2 * (1 / (1 - q))) =
          q ^ 2 * (3 - 2 * q) / (1 - q) ^ 2 := by field_simp; ring
      rw [hid, show 3 * q ^ 2 / (1 - q) ^ 2 = q ^ 2 * 3 / (1 - q) ^ 2 by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show 3 - 2 * q ≤ 3 by linarith) (sq_nonneg q)) (sq_nonneg _)
    set A : ℝ := ∑' a : ℕ, ((a + 3 : ℕ) : ℝ) * q ^ (a + 2)
    have hnx_bound : ∀ nx : ℕ,
        (∑' k : ℕ, if 2 * M ≤ k then (k : ℝ) * (flajoletDist nx k).toReal else 0) ≤
          2 * (nx : ℝ) * (M : ℝ) * A := by
      intro nx
      have hfin : (∑' k : ℕ, if 2 * M ≤ k then (k : ℝ) * (flajoletDist nx k).toReal else 0) =
          ∑ k ∈ Finset.Ico (2 * M) (nx + 1), (k : ℝ) * (flajoletDist nx k).toReal := by
        rw [tsum_eq_sum (s := Finset.Ico (2 * M) (nx + 1)) (fun k hk ↦ ?_)]
        · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).1]
        · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
          rcases hk with h | h
          · simp [not_le.mpr h]
          · rw [flajoletDist_eq_zero_of_lt_step (Nat.lt_of_succ_le h), ENNReal.toReal_zero,
              mul_zero, ite_self]
      rw [hfin]
      have hblock : ∑ k ∈ Finset.Ico (2 * M) (nx + 1), (k : ℝ) * (flajoletDist nx k).toReal ≤
          ∑ a ∈ Finset.range (nx + 1), ((a + 3 : ℕ) : ℝ) * (M : ℝ) *
            ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M), (flajoletDist nx k).toReal := by
        have hpt : ∀ k ∈ Finset.Ico (2 * M) (nx + 1),
            (k : ℝ) * (flajoletDist nx k).toReal ≤
              ∑ a ∈ Finset.range (nx + 1), if (a + 2) * M ≤ k ∧ k < (a + 3) * M then
                ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0 := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          set a := k / M - 2
          have ha_lt : a < nx + 1 := by
            have h1 : k / M ≤ k := Nat.div_le_self k M
            omega
          have ha_bounds : (a + 2) * M ≤ k ∧ k < (a + 3) * M := by
            have hM0 : 0 < M := by omega
            have hdiv := Nat.div_add_mod k M
            rw [mul_comm] at hdiv
            have hmod := Nat.mod_lt k hM0
            have hkm : 2 ≤ k / M := (Nat.le_div_iff_mul_le hM0).mpr (by linarith [hk.1])
            have ha_eq : a + 2 = k / M := by omega
            have ha_eq3 : a + 3 = k / M + 1 := by omega
            have h1 : (a + 2) * M = (k / M) * M := by rw [ha_eq]
            have h2 : (a + 3) * M = (k / M) * M + M := by rw [ha_eq3, Nat.add_mul, one_mul]
            omega
          have hle_single : (k : ℝ) * (flajoletDist nx k).toReal ≤
              if (a + 2) * M ≤ k ∧ k < (a + 3) * M then
                ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0 := by
            simp only [ha_bounds, and_self, ↓reduceIte]
            refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
            have hcast : k ≤ (a + 3) * M := ha_bounds.2.le
            exact_mod_cast hcast
          refine hle_single.trans (Finset.single_le_sum (f := fun b ↦
            if (b + 2) * M ≤ k ∧ k < (b + 3) * M then
              ((b + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_range.mpr ha_lt))
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hsub : ∀ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M),
            (if k ∈ Finset.Ico (2 * M) (nx + 1) then
              ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0) ≤
            ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal := fun k _ ↦ by
          split_ifs
          · exact le_rfl
          · positivity
        have hrew : (∑ k ∈ Finset.Ico (2 * M) (nx + 1),
            if (a + 2) * M ≤ k ∧ k < (a + 3) * M then
              ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0) =
            ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M),
              if k ∈ Finset.Ico (2 * M) (nx + 1) then
                ((a + 3 : ℕ) : ℝ) * (M : ℝ) * (flajoletDist nx k).toReal else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext k; simp [Finset.mem_Ico]; omega) fun _ _ ↦ rfl
        rw [hrew, Finset.mul_sum]
        exact Finset.sum_le_sum hsub
      refine hblock.trans ?_
      have hterm_a : ∀ a ∈ Finset.range (nx + 1),
          ((a + 3 : ℕ) : ℝ) * (M : ℝ) *
            ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M), (flajoletDist nx k).toReal ≤
          2 * (nx : ℝ) * (M : ℝ) * (((a + 3 : ℕ) : ℝ) * q ^ (a + 2)) := by
        intro a _
        have hIco_le :
            ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M), (flajoletDist nx k).toReal ≤
              ∑' k : ℕ, if (a + 2) * M ≤ k then (flajoletDist nx k).toReal else 0 := by
          have hs : Summable fun k : ℕ ↦
              if (a + 2) * M ≤ k then (flajoletDist nx k).toReal else 0 :=
            (ENNReal.summable_toReal (f := fun k ↦ flajoletDist nx k)
              (by rw [(flajoletDist nx).tsum_coe]; exact ENNReal.one_ne_top)).of_nonneg_of_le
              (fun _ ↦ by split_ifs <;> positivity)
              (fun _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
          calc ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M), (flajoletDist nx k).toReal
              = ∑ k ∈ Finset.Ico ((a + 2) * M) ((a + 3) * M),
                  if (a + 2) * M ≤ k then (flajoletDist nx k).toReal else 0 :=
                Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).1]
            _ ≤ ∑' k : ℕ, if (a + 2) * M ≤ k then (flajoletDist nx k).toReal else 0 :=
                hs.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity
        have haM1 : 1 ≤ (a + 2) * M := Nat.mul_pos (Nat.succ_pos _) (by omega)
        have hfl := hIco_le.trans (flajoletDist_tail_le haM1 nx)
        have hq_eq : (2 : ℝ) ^ (-(((a + 2) * M - 1 : ℕ) : ℤ)) = 2 * q ^ (a + 2) := by
          dsimp [q]
          rw [← zpow_natCast, ← zpow_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
          have hcast : (((a + 2) * M - 1 : ℕ) : ℤ) = ((a + 2 : ℕ) : ℤ) * (M : ℤ) - 1 := by
            rw [Nat.cast_sub haM1, Nat.cast_mul, Nat.cast_one]
          linarith
        rw [hq_eq] at hfl
        calc ((a + 3 : ℕ) : ℝ) * (M : ℝ) * _
            ≤ ((a + 3 : ℕ) : ℝ) * (M : ℝ) * ((nx : ℝ) * (2 * q ^ (a + 2))) :=
              mul_le_mul_of_nonneg_left hfl (by positivity)
          _ = 2 * (nx : ℝ) * (M : ℝ) * (((a + 3 : ℕ) : ℝ) * q ^ (a + 2)) := by ring
      calc ∑ a ∈ Finset.range (nx + 1), _ ≤ ∑ a ∈ Finset.range (nx + 1),
            2 * (nx : ℝ) * (M : ℝ) * (((a + 3 : ℕ) : ℝ) * q ^ (a + 2)) :=
          Finset.sum_le_sum hterm_a
        _ = 2 * (nx : ℝ) * (M : ℝ) *
              ∑ a ∈ Finset.range (nx + 1), ((a + 3 : ℕ) : ℝ) * q ^ (a + 2) := by
          rw [Finset.mul_sum]
        _ ≤ 2 * (nx : ℝ) * (M : ℝ) * A := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact halpha_sum.1.sum_le_tsum _ fun _ _ ↦ by positivity
    have htail_m : tailMom ≤ 2 * (M : ℝ) * A * clockTimeMean M := by
      have hts_enn : (∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
          (infCounterEpochDist M p k).toReal) else 0) ≤
          ENNReal.ofReal (2 * (M : ℝ) * A * clockTimeMean M) := by
        have heq_enn : (∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
            (infCounterEpochDist M p k).toReal) else 0) =
            ∑ x : X, p x * ∑' m : ℕ, clockTimeDist M m *
              ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                (toReal_coe_le_one p x) (j + 1) *
                ∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                  (flajoletDist (j + 1) k).toReal) else 0 := by
          simp_rw [infCounterEpochDist_def, PMF.bind_apply, tsum_fintype]
          have hite_x : ∀ k : ℕ, (if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
              (∑ x : X, p x * ∑' a : ℕ, epochCountDist M p x a * flajoletDist a k).toReal)
              else 0) =
              ∑ x : X, p x * if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                (((epochCountDist M p x).bind flajoletDist) k).toReal) else 0 := fun k ↦ by
            split_ifs with hk
            · have hsum_x : (∑ x : X, p x * ∑' a : ℕ, epochCountDist M p x a * flajoletDist a k) =
                  ∑ x : X, p x * ((epochCountDist M p x).bind flajoletDist) k :=
                Finset.sum_congr rfl fun x _ ↦ by rw [← PMF.bind_apply]
              rw [hsum_x, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
                (PMF.apply_ne_top _ _)), Finset.mul_sum,
                ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [ENNReal.toReal_mul, ENNReal.ofReal_mul (Nat.cast_nonneg k),
                ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal (PMF.apply_ne_top p x), ENNReal.ofReal_natCast,
                mul_left_comm (k : ℝ≥0∞) (p x), ENNReal.ofReal_mul (Nat.cast_nonneg k),
                ENNReal.ofReal_natCast]
            · simp
          simp_rw [hite_x]
          rw [tsum_finset_sum_enn]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ENNReal.tsum_mul_left]
          congr 1
          have hrew_k : ∀ k : ℕ,
              (if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                (((epochCountDist M p x).bind flajoletDist) k).toReal) else 0) =
              ∑' m : ℕ, clockTimeDist M m * ∑' j : ℕ, windowCountPMF m (p x).toReal
                ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
                (if 2 * M ≤ k then
                  ENNReal.ofReal ((k : ℝ) * (flajoletDist j k).toReal) else 0) := by
            intro k
            split_ifs with hk
            · have hmul_k : (∑' m : ℕ, clockTimeDist M m * ∑' j : ℕ,
                  windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
                  ENNReal.ofReal ((k : ℝ) * (flajoletDist j k).toReal)) =
                  (k : ℝ≥0∞) * ∑' m : ℕ, clockTimeDist M m * ∑' j : ℕ,
                  windowCountPMF m (p x).toReal ENNReal.toReal_nonneg (toReal_coe_le_one p x) j *
                  flajoletDist j k := by
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun m ↦ ?_
                rw [mul_left_comm (k : ℝ≥0∞) (clockTimeDist M m)]
                congr 1
                rw [← ENNReal.tsum_mul_left]
                refine tsum_congr fun j ↦ ?_
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
                ring
              rw [hmul_k, ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
                ENNReal.ofReal_toReal (PMF.apply_ne_top _ k)]
              congr 1
              rw [PMF.bind_apply, epochCountDist_def]
              simp_rw [PMF.bind_apply]
              have hmul_j : ∀ j : ℕ,
                  (∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) j) * flajoletDist j k =
                  ∑' m : ℕ, clockTimeDist M m * windowCountPMF m (p x).toReal
                    ENNReal.toReal_nonneg (toReal_coe_le_one p x) j * flajoletDist j k :=
                fun _ ↦ ENNReal.tsum_mul_right.symm
              simp_rw [hmul_j]
              rw [tsum_comm]
              refine tsum_congr fun m ↦ ?_
              rw [← ENNReal.tsum_mul_left]
              exact tsum_congr fun j ↦ by ring
            · simp
          simp_rw [hrew_k]
          rw [tsum_comm]
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.tsum_mul_left]
          rcases eq_or_ne m 0 with rfl | hm0
          · rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            congr 1
            rw [tsum_comm]
            simp_rw [ENNReal.tsum_mul_left]
            rw [tsum_eq_sum (s := Finset.Icc 1 m) (fun j hj ↦ ?_)]
            · refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj; rw [Finset.mem_Icc] at hj
                have hj_eq : j - 1 + 1 = j := by omega
                rw [hj_eq]
            · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
              rcases hj with h0 | hgt
              · have hj0 : j = 0 := by omega
                subst hj0
                rw [windowCountPMF_zero, zero_mul]
              · have hmax : max 1 m < j := by rw [Nat.max_eq_right hm1]; exact hgt
                rw [windowCountPMF_apply_of_gt _ _ _ hmax, zero_mul]
        rw [heq_enn]
        have hAnn : 0 ≤ A := tsum_nonneg fun _ ↦ by positivity
        have hinner_x : ∀ x : X,
            (∑' m : ℕ, clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal
              ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
              ∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                (flajoletDist (j + 1) k).toReal) else 0) ≤
              ENNReal.ofReal (2 * (M : ℝ) * A * clockTimeMean M) := by
          intro x
          have htm : ∀ m : ℕ,
              clockTimeDist M m * ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal
                ENNReal.toReal_nonneg (toReal_coe_le_one p x) (j + 1) *
                (∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                  (flajoletDist (j + 1) k).toReal) else 0) ≤
              clockTimeDist M m * ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A) := fun m ↦ by
            by_cases hm0 : m = 0
            · subst hm0; rw [clockTimeDist_eq_zero_of_lt (by omega : 0 < M - 1)]; simp
            · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              have hj_le : ∀ j ∈ Finset.range m,
                  (∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                    (flajoletDist (j + 1) k).toReal) else 0) ≤
                    ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A) := fun j hj ↦ by
                have hfl_summ : Summable fun k : ℕ ↦
                    if 2 * M ≤ k then (k : ℝ) * (flajoletDist (j + 1) k).toReal else 0 := by
                  refine summable_of_ne_finset_zero (s := Finset.range (j + 2)) fun k hk ↦ ?_
                  rw [Finset.mem_range, not_lt] at hk
                  rw [flajoletDist_eq_zero_of_lt_step (by omega : j + 1 < k),
                    ENNReal.toReal_zero, mul_zero, ite_self]
                have hof : (∑' k : ℕ, if 2 * M ≤ k then ENNReal.ofReal ((k : ℝ) *
                    (flajoletDist (j + 1) k).toReal) else 0) =
                    ENNReal.ofReal (∑' k : ℕ, if 2 * M ≤ k then (k : ℝ) *
                      (flajoletDist (j + 1) k).toReal else 0) := by
                  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by split_ifs <;> positivity)
                    hfl_summ]
                  exact tsum_congr fun k ↦ by split_ifs <;> simp
                rw [hof]
                refine ENNReal.ofReal_le_ofReal ((hnx_bound (j + 1)).trans ?_)
                have hjm : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
                  by exact_mod_cast Finset.mem_range.mp hj
                gcongr
              calc ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                    (toReal_coe_le_one p x) (j + 1) * _
                  ≤ ∑ j ∈ Finset.range m, windowCountPMF m (p x).toReal ENNReal.toReal_nonneg
                      (toReal_coe_le_one p x) (j + 1) *
                      ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A) :=
                    Finset.sum_le_sum fun j hj ↦
                      mul_le_mul_of_nonneg_left (hj_le j hj) zero_le
                _ = ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A) := by
                    rw [← Finset.sum_mul, sum_windowCount_enn_eq_one hm1, one_mul]
          refine (tsum_le_tsum htm).trans_eq ?_
          have hhs : HasSum
              (fun m : ℕ ↦ (2 * (m : ℝ) * (M : ℝ) * A) * (clockTimeDist M m).toReal)
              (2 * (M : ℝ) * A * clockTimeMean M) := by
            have h1 := (clockTimeMean_hasSum (by omega : 1 ≤ M)).mul_left (2 * (M : ℝ) * A)
            rw [← clockTimeMean_eq (by omega : 1 ≤ M)] at h1
            exact h1.congr_fun fun m ↦ by ring
          have heq_of :
              (∑' m : ℕ, clockTimeDist M m * ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A)) =
                ∑' m : ℕ, ENNReal.ofReal
                  ((2 * (m : ℝ) * (M : ℝ) * A) * (clockTimeDist M m).toReal) := by
            refine tsum_congr fun m ↦ ?_
            calc clockTimeDist M m * ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A)
                = ENNReal.ofReal (clockTimeDist M m).toReal *
                    ENNReal.ofReal (2 * (m : ℝ) * (M : ℝ) * A) := by
                  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ m)]
              _ = ENNReal.ofReal ((2 * (m : ℝ) * (M : ℝ) * A) * (clockTimeDist M m).toReal) := by
                  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
          rw [heq_of, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhs.summable,
            hhs.tsum_eq]
        calc ∑ x : X, p x * _ ≤
              ∑ x : X, p x * ENNReal.ofReal (2 * (M : ℝ) * A * clockTimeMean M) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hinner_x x) zero_le
          _ = ENNReal.ofReal (2 * (M : ℝ) * A * clockTimeMean M) := by
              rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional X),
                PMF.tsum_coe, one_mul]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hts_enn
      have hmean_nn : 0 ≤ clockTimeMean M := by
        rw [clockTimeMean_eq (by omega : 1 ≤ M)]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
            _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [ENNReal.tsum_toReal_eq (fun k ↦ by split_ifs <;> [exact ENNReal.ofReal_ne_top; simp]),
        ENNReal.toReal_ofReal (by positivity)] at hto
      dsimp [tailMom]
      refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hto
      split_ifs <;> [exact (ENNReal.toReal_ofReal (by positivity)).symm; simp]
    have hA_le : A ≤ 3 * q ^ 2 / (1 - q) ^ 2 := halpha_sum.2
    have hmean_lt : clockTimeMean M ≤ (2 : ℝ) ^ M := by
      rw [clockTimeMean_eq (by omega : 1 ≤ M)]; linarith
    have hmean_nn : 0 ≤ clockTimeMean M := by
      rw [clockTimeMean_eq (by omega : 1 ≤ M)]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hden_le : (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 ≤ (1 - q) ^ 2 := by
      have h1 : 0 < 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by linarith
      have h2 : 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) ≤ 1 - q := by linarith
      nlinarith
    have hden_pos : 0 < (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 := by
      have h1 : 0 < 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by linarith
      positivity
    have hlogK_nn : 0 ≤ Real.logb 2 (K : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ K))
    have hc_log_nn : 0 ≤ c * Real.logb 2 (K : ℝ) + 2 := by positivity
    calc tailMom ≤ 2 * (M : ℝ) * A * clockTimeMean M := htail_m
      _ ≤ 2 * (M : ℝ) * (3 * q ^ 2 / (1 - q) ^ 2) * (2 : ℝ) ^ M := by
          gcongr
      _ = 6 * (M : ℝ) * (q * (q * (2 : ℝ) ^ M)) / (1 - q) ^ 2 := by ring
      _ = 6 * (M : ℝ) * q / (1 - q) ^ 2 := by
          have hq2M : q * (2 : ℝ) ^ M = 1 := by
            dsimp [q]; rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
          rw [hq2M, mul_one]
      _ ≤ 6 * (c * Real.logb 2 K + 2) * ((1 / 2 : ℝ) * (K : ℝ) ^ (-c)) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 := by
          gcongr
      _ = (K : ℝ) ^ (-c) * (3 * (c * Real.logb 2 K + 2) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by ring
      _ ≤ (K : ℝ) ^ (-c) * (100 * (c * Real.logb 2 K + 2) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2) := by
          gcongr; norm_num
  exact hgap_le.trans (max_le htail_le hterm2_le)

/-- Specialized Lemma `lem:Mor_bias` (`EntropyPaper.tex`,
lines 510–515 & Appendix C): for `2 ≤ n`, `1 < c`, and `M = clockStates n c`,
`|E[C_{N_X}^∞] - E[C_{N_X}^∞ | C_{N_X}^∞ < 2M]| ≤ n^{-c} · 100(c log₂ n + 2)/(1 - 0.5 n^{-c})²`. -/
theorem lem_mor_bias {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (p : PMF (Fin n)) :
    |infCounterExpect (clockStates n c) p - truncCounterExpect (clockStates n c) p| ≤
      (n : ℝ) ^ (-c) *
        (100 * (c * Real.logb 2 n + 2) / (1 - (1 / 2 : ℝ) * (n : ℝ) ^ (-c)) ^ 2) :=
  lem_mor_bias_general hn hc p

/-- Non-saturating epoch Bernoulli bias parameter
`θ = E[1 - C_{N_X} / (2M) | C_{N_X}^∞ < 2M]`. -/
def cleanBiasParam {X : Type*} (M : ℕ) (p : PMF X) : ℝ :=
  1 - truncCounterExpect M p / (2 * (M : ℝ))

lemma cleanBiasParam_def {X : Type*} (M : ℕ) (p : PMF X) :
    cleanBiasParam M p = 1 - truncCounterExpect M p / (2 * (M : ℝ)) := by
  rfl

/-- Offset constant `a = 1 - (μ + E[log₂ N]) / (2M)` used in Algorithm 3 (`alg:ent_est`). -/
def entEstOffset (M : ℕ) : ℝ :=
  1 - (flajoletMu + clockTimeLogMean M) / (2 * (M : ℝ))

lemma entEstOffset_def (M : ℕ) :
    entEstOffset M = 1 - (flajoletMu + clockTimeLogMean M) / (2 * (M : ℝ)) := by
  rfl

lemma truncCounterExpect_mem_Icc {X : Type*} {M : ℕ} (hM : 2 ≤ M) (p : PMF X)
    (hPlt : 0 < truncCounterProbLt M p) :
    truncCounterExpect M p ∈ Set.Icc (1 : ℝ) (2 * (M : ℝ) - 1) := by
  rw [truncCounterExpect_def]
  have hlo : truncCounterProbLt M p ≤
      ∑ k ∈ Finset.range (2 * M), (k : ℝ) * (infCounterEpochDist M p k).toReal := by
    rw [truncCounterProbLt_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases k with _ | k
    · simp [infCounterEpochDist_zero hM p]
    · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg hk1
  have hhi : ∑ k ∈ Finset.range (2 * M), (k : ℝ) * (infCounterEpochDist M p k).toReal ≤
      (2 * (M : ℝ) - 1) * truncCounterProbLt M p := by
    rw [truncCounterProbLt_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_le : (k : ℝ) ≤ 2 * (M : ℝ) - 1 := by
      have : k ≤ 2 * M - 1 := by omega
      have hcast : (k : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at hcast
    exact mul_le_mul_of_nonneg_right hk_le ENNReal.toReal_nonneg
  exact ⟨(le_div_iff₀ hPlt).mpr (by linarith), (div_le_iff₀ hPlt).mpr hhi⟩

lemma cleanBiasParam_mem_Icc {X : Type*} {M : ℕ} (hM : 2 ≤ M) (p : PMF X)
    (hPlt : 0 < truncCounterProbLt M p) :
    cleanBiasParam M p ∈ Set.Icc (1 / (2 * (M : ℝ))) (1 - 1 / (2 * (M : ℝ))) := by
  have ⟨hlo, hhi⟩ := truncCounterExpect_mem_Icc hM p hPlt
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  rw [cleanBiasParam_def]
  constructor
  · have h1 : truncCounterExpect M p / (2 * (M : ℝ)) ≤
        (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hhi h2M.le
    have hid : 1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
      field_simp [h2M.ne']; ring
    linarith
  · have h1 : 1 / (2 * (M : ℝ)) ≤ truncCounterExpect M p / (2 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hlo h2M.le
    linarith

lemma cleanBiasParam_pos_and_lt_one {X : Type*} {M : ℕ} (hM : 2 ≤ M) (p : PMF X)
    (hPlt : 0 < truncCounterProbLt M p) :
    0 < cleanBiasParam M p ∧ cleanBiasParam M p < 1 := by
  have ⟨hlo, hhi⟩ := cleanBiasParam_mem_Icc hM p hPlt
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  exact ⟨lt_of_lt_of_le (div_pos zero_lt_one h2M) hlo,
    lt_of_le_of_lt hhi (sub_lt_self 1 (div_pos zero_lt_one h2M))⟩

/-- General Lemma `lem:bias_mach` (`EntropyPaper.tex`,
lines 517–531): `cleanBiasParam M p = entEstOffset M + (H(p) + b) / (2M)` where
`|b| ≤ |centeredInfCounterExpect M p + H(p)| + |infCounterExpect M p - truncCounterExpect M p|`. -/
theorem lem_bias_mach_general {X : Type*} [Fintype X] {M : ℕ} (_hM : 2 ≤ M) (p : PMF X) :
    ∃ b : ℝ,
      cleanBiasParam M p = entEstOffset M + (shannonEntropyBits p + b) / (2 * (M : ℝ)) ∧
        |b| ≤ |centeredInfCounterExpect M p + shannonEntropyBits p| +
          |infCounterExpect M p - truncCounterExpect M p| := by
  rcases eq_or_ne M 0 with rfl | hM0
  · omega
  · refine ⟨-(centeredTruncCounterExpect M p + shannonEntropyBits p), ?_, ?_⟩
    · have h2M : (2 * (M : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hM0)
      rw [cleanBiasParam_def, entEstOffset_def, centeredTruncCounterExpect_def]
      field_simp [h2M]; ring
    · rw [abs_neg]
      have hid : centeredTruncCounterExpect M p + shannonEntropyBits p =
          (centeredInfCounterExpect M p + shannonEntropyBits p) -
            (infCounterExpect M p - truncCounterExpect M p) := by
        rw [centeredTruncCounterExpect_def, centeredInfCounterExpect_def]; ring
      rw [hid]
      exact abs_sub _ _

/-- Specialized Lemma `lem:bias_mach` (`EntropyPaper.tex`,
lines 517–531): for `2 ≤ n`, `1 < c`, `M = clockStates n c`, and any `p : PMF (Fin n)`,
`cleanBiasParam M p = entEstOffset M + (H(p) + b) / (2M)` with `|b| ≤ 10^{-5} + ψ_c(n)` and
`0 < cleanBiasParam M p < 1`. -/
theorem lem_bias_mach {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (p : PMF (Fin n)) :
    0 < cleanBiasParam (clockStates n c) p ∧
      cleanBiasParam (clockStates n c) p < 1 ∧
      ∃ b : ℝ,
        cleanBiasParam (clockStates n c) p =
          entEstOffset (clockStates n c) +
            (shannonEntropyBits p + b) / (2 * (clockStates n c : ℝ)) ∧
        |b| ≤ (10 : ℝ) ^ (-5 : ℤ) + psiC c n := by
  set M := clockStates n c
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hPlt : 0 < truncCounterProbLt M p := by
    linarith [truncCounterProbLt_gt_half hn hc p]
  obtain ⟨hpos, hlt1⟩ := cleanBiasParam_pos_and_lt_one hM2 p hPlt
  obtain ⟨b, hbeq, hble⟩ := lem_bias_mach_general hM2 p
  refine ⟨hpos, hlt1, b, hbeq, ?_⟩
  have h1 := lem_biasmall hn hc p
  have h2 := lem_mor_bias hn hc p
  rw [psiC_def]
  linarith

end TruncatedCounter

end Papers.arxiv_2406_06312

end
