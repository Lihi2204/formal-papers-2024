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

public import Papers.arxiv_2406_06312.MutualInfoTruncation

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mutual Information Bias-Machine Calibration and `ψ_{c,MI}` Asymptotics

Formalization of the bias-machine state count `miBiasStates`, calibration lemmas
`lem_bias_mach_mi` and `lem_bias_mach2_mi`, and asymptotic bounds `psiCMI_isBigO_of_le_four` and
`psiCMI_tendsto_zero` for Algorithm 4 (`alg:mut_est`) in Section 5 of Tomer Berg, Or Ordentlich,
and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Bias-machine calibration (`lem:bias_mach`, `lem:bias_mach2`)**: `miBiasStates`, `miEstOffset`,
  `miBiasParam`, `rawMiEstimate`, `clampedMiEstimate`, `clampedMiEstimate_mem_Icc`,
  `abs_clampedMiEstimate_sub_le`, `psiCMI`, `lem_bias_mach_mi`, `lem_bias_mach2_mi`.
- **Asymptotic order (`L117`, `L783`)**: `psiCMI_isBigO_of_le_four`, `psiCMI_tendsto_zero`,
  `not_psiCMI_isBigO_nine`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

/-! ### 1. Bias-Machine Calibration and Linear Readout (`lem:bias_mach`, `lem:bias_mach2`) -/

section Calibration

/-- Bias-machine state count `S_bias = ⌈36 M² / (β² δ)⌉ + 1` from Algorithm 4 (`alg:mut_est`). -/
def miBiasStates (M : ℕ) (β δ : ℝ) : ℕ :=
  Nat.ceil (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) + 1

lemma miBiasStates_def (M : ℕ) (β δ : ℝ) :
    miBiasStates M β δ = Nat.ceil (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) + 1 := by
  rfl

lemma miBiasStates_pos (M : ℕ) (β δ : ℝ) : 0 < miBiasStates M β δ := by
  rw [miBiasStates_def]; exact Nat.succ_pos _

lemma miBiasStates_ge_two {M : ℕ} (hM : 1 ≤ M) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    2 ≤ miBiasStates M β δ := by
  rw [miBiasStates_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hceil : 1 ≤ Nat.ceil (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ)) := Nat.ceil_pos.mpr (by positivity)
  omega

lemma miBiasStates_sub_one_ge {M : ℕ} (hM : 1 ≤ M) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) ≤ ((miBiasStates M β δ - 1 : ℕ) : ℝ) := by
  rw [miBiasStates_def]
  have _ := hM; have _ := hβ; have _ := hδ
  simpa using Nat.le_ceil (36 * (M : ℝ) ^ 2 / (β ^ 2 * δ))

lemma miBiasStates_le (M : ℕ) {β δ : ℝ} (hδ : 0 ≤ δ) :
    (miBiasStates M β δ : ℝ) ≤ 36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2 := by
  rw [miBiasStates_def, Nat.cast_add, Nat.cast_one]
  have hnn : 0 ≤ 36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) := by positivity
  linarith [Nat.ceil_lt_add_one hnn]

/-- Offset constant `a = 2/3 - (μ + E[log₂ N]) / (6M)` used in Algorithm 4 (`alg:mut_est`). -/
def miEstOffset (M : ℕ) : ℝ :=
  2 / 3 - (flajoletMu + clockTimeLogMean M) / (6 * (M : ℝ))

lemma miEstOffset_def (M : ℕ) :
    miEstOffset M = 2 / 3 - (flajoletMu + clockTimeLogMean M) / (6 * (M : ℝ)) := by
  rfl

/-- Clean non-saturating Bernoulli bias parameter `θ_MI = 2/3 - E[C_MI | max < 2M] / (6M)`. -/
def miBiasParam {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) : ℝ :=
  2 / 3 - miTruncDiffExpect M p / (6 * (M : ℝ))

lemma miBiasParam_def {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : ℕ) (p : PMF (X × Y)) :
    miBiasParam M p = 2 / 3 - miTruncDiffExpect M p / (6 * (M : ℝ)) := by
  rfl

/-- Unclamped linear mutual-information readout `Î_raw(s) = 6M · (p̂(s) - a)` (`alg:mut_est`,
line 718). -/
def rawMiEstimate (M S_bias : ℕ) (s : Fin S_bias) : ℝ :=
  6 * (M : ℝ) * (samaniegoEstimate S_bias s - miEstOffset M)

lemma rawMiEstimate_def (M S_bias : ℕ) (s : Fin S_bias) :
    rawMiEstimate M S_bias s = 6 * (M : ℝ) * (samaniegoEstimate S_bias s - miEstOffset M) := by
  rfl

/-- Clamped mutual-information readout `Î(s) ∈ [0, min(log₂ n, log₂ m)]`. -/
def clampedMiEstimate (n m M S_bias : ℕ) (s : Fin S_bias) : ℝ :=
  max 0 (min (min (Real.logb 2 n) (Real.logb 2 m)) (rawMiEstimate M S_bias s))

lemma clampedMiEstimate_def (n m M S_bias : ℕ) (s : Fin S_bias) :
    clampedMiEstimate n m M S_bias s =
      max 0 (min (min (Real.logb 2 n) (Real.logb 2 m)) (rawMiEstimate M S_bias s)) := by
  rfl

lemma clampedMiEstimate_mem_Icc {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (M S_bias : ℕ)
    (s : Fin S_bias) :
    clampedMiEstimate n m M S_bias s ∈
      Set.Icc (0 : ℝ) (min (Real.logb 2 n) (Real.logb 2 m)) := by
  have hln : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  have hlm : 0 ≤ Real.logb 2 m := Real.logb_nonneg one_lt_two (by exact_mod_cast hm)
  rw [clampedMiEstimate_def]
  exact ⟨le_max_left _ _, max_le (le_min hln hlm) (min_le_left _ _)⟩

lemma abs_clampedMiEstimate_sub_le {n m M S_bias : ℕ} {val : ℝ}
    (hval : val ∈ Set.Icc (0 : ℝ) (min (Real.logb 2 n) (Real.logb 2 m))) (s : Fin S_bias) :
    |clampedMiEstimate n m M S_bias s - val| ≤ |rawMiEstimate M S_bias s - val| := by
  rw [clampedMiEstimate_def]
  set r := rawMiEstimate M S_bias s
  set cap := min (Real.logb 2 n) (Real.logb 2 m)
  rcases le_total r 0 with hr0 | hr0
  · have hcap : 0 ≤ cap := hval.1.trans hval.2
    rw [min_eq_right (hr0.trans hcap), max_eq_left hr0,
      abs_of_nonpos (sub_nonpos.mpr hval.1), abs_of_nonpos (sub_nonpos.mpr (hr0.trans hval.1))]
    linarith
  · rcases le_total r cap with hrL | hrL
    · rw [min_eq_right hrL, max_eq_right hr0]
    · have hcap : 0 ≤ cap := hval.1.trans hval.2
      rw [min_eq_left hrL, max_eq_right hcap,
        abs_of_nonneg (sub_nonneg.mpr hval.2), abs_of_nonneg (sub_nonneg.mpr (hval.2.trans hrL))]
      linarith

lemma miTruncDiffExpect_mem_Icc {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y))
    (hq : 0 < miTruncProbLt M p) :
    miTruncDiffExpect M p ∈ Set.Icc (3 - 2 * (M : ℝ)) (4 * (M : ℝ) - 3) := by
  rw [miTruncDiffExpect_def]
  have hlo : (3 - 2 * (M : ℝ)) * miTruncProbLt M p ≤
      ∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
        ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal := by
    rw [miTruncProbLt_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun kx _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ky _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kxy hkxy ↦ ?_
    by_cases hz : kx = 0 ∨ ky = 0 ∨ kxy = 0
    · rw [miInfEpochDist_zero_coord hM p hz, ENNReal.toReal_zero, mul_zero, mul_zero]
    · push Not at hz
      rw [Finset.mem_range] at hkxy
      have hkx1 : (1 : ℝ) ≤ (kx : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz.1
      have hky1 : (1 : ℝ) ≤ (ky : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz.2.1
      have hkxy_le : (kxy : ℝ) ≤ 2 * (M : ℝ) - 1 := by
        have h1 : kxy ≤ 2 * M - 1 := by omega
        have h2 : (kxy : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] at h2
      refine mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  have hhi :
      (∑ kx ∈ Finset.range (2 * M), ∑ ky ∈ Finset.range (2 * M), ∑ kxy ∈ Finset.range (2 * M),
        ((kx : ℝ) + (ky : ℝ) - (kxy : ℝ)) * (miInfEpochDist M p (kx, ky, kxy)).toReal) ≤
        (4 * (M : ℝ) - 3) * miTruncProbLt M p := by
    rw [miTruncProbLt_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun kx hkx ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ky hky ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun kxy _ ↦ ?_
    by_cases hz : kx = 0 ∨ ky = 0 ∨ kxy = 0
    · rw [miInfEpochDist_zero_coord hM p hz, ENNReal.toReal_zero, mul_zero, mul_zero]
    · push Not at hz
      rw [Finset.mem_range] at hkx hky
      have hkxy1 : (1 : ℝ) ≤ (kxy : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz.2.2
      have hkx_le : (kx : ℝ) ≤ 2 * (M : ℝ) - 1 := by
        have h1 : (kx : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : kx ≤ 2 * M - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] at h1
      have hky_le : (ky : ℝ) ≤ 2 * (M : ℝ) - 1 := by
        have h1 : (ky : ℝ) ≤ ((2 * M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ky ≤ 2 * M - 1)
        rwa [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one] at h1
      refine mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  exact ⟨(le_div_iff₀ hq).mpr hlo, (div_le_iff₀ hq).mpr hhi⟩

lemma miBiasParam_mem_Icc {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y))
    (hq : 0 < miTruncProbLt M p) :
    miBiasParam M p ∈ Set.Icc (1 / (2 * (M : ℝ))) (1 - 1 / (2 * (M : ℝ))) := by
  have ⟨hlo, hhi⟩ := miTruncDiffExpect_mem_Icc hM p hq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h6M : (0 : ℝ) < 6 * (M : ℝ) := by positivity
  rw [miBiasParam_def]
  constructor
  · have h1 : miTruncDiffExpect M p / (6 * (M : ℝ)) ≤ (4 * (M : ℝ) - 3) / (6 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hhi h6M.le
    have hid : 2 / 3 - (4 * (M : ℝ) - 3) / (6 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
      field_simp [hM_pos.ne']; ring
    linarith
  · have h1 : (3 - 2 * (M : ℝ)) / (6 * (M : ℝ)) ≤ miTruncDiffExpect M p / (6 * (M : ℝ)) :=
      div_le_div_of_nonneg_right hlo h6M.le
    have hid : 2 / 3 - (3 - 2 * (M : ℝ)) / (6 * (M : ℝ)) = 1 - 1 / (2 * (M : ℝ)) := by
      field_simp [hM_pos.ne']; ring
    linarith

lemma miBiasParam_pos_and_lt_one {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y] {M : ℕ} (hM : 2 ≤ M) (p : PMF (X × Y))
    (hq : 0 < miTruncProbLt M p) :
    0 < miBiasParam M p ∧ miBiasParam M p < 1 := by
  have ⟨hlo, hhi⟩ := miBiasParam_mem_Icc hM p hq
  have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  exact ⟨lt_of_lt_of_le (div_pos zero_lt_one h2M) hlo,
    lt_of_le_of_lt hhi (sub_lt_self 1 (div_pos zero_lt_one h2M))⟩

/-- Combined mutual-information finite-alphabet bias term `ψ_{c,MI}(n, m)`. -/
def psiCMI (c : ℝ) (n m : ℕ) : ℝ :=
  phiMI c n m +
    ((n * m : ℕ) : ℝ) ^ (-c) *
      (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
        (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2)

lemma psiCMI_def (c : ℝ) (n m : ℕ) :
    psiCMI c n m =
      phiMI c n m +
        ((n * m : ℕ) : ℝ) ^ (-c) *
          (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
            (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2) := by
  rfl

/-- Calibration lemma (`lem:bias_mach` for mutual information, `EntropyPaper.tex` lines 788–790):
for `2 ≤ n`, `2 ≤ m`, `1 < c`, and `M = clockStates (n * m) c`,
`miBiasParam M p = miEstOffset M + (I(X; Y) + b_MI) / (6M)` with
`|b_MI| ≤ 3 · 10^{-5} + ψ_{c,MI}(n, m)`. -/
theorem lem_bias_mach_mi {n m : ℕ} {c : ℝ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hc : 1 < c)
    (p : PMF (Fin n × Fin m)) :
    0 < miBiasParam (clockStates (n * m) c) p ∧
      miBiasParam (clockStates (n * m) c) p < 1 ∧
      ∃ b : ℝ,
        miBiasParam (clockStates (n * m) c) p =
          miEstOffset (clockStates (n * m) c) +
            (mutualInfoBits p + b) / (6 * (clockStates (n * m) c : ℝ)) ∧
        |b| ≤ 3 * (10 : ℝ) ^ (-5 : ℤ) + psiCMI c n m := by
  set M := clockStates (n * m) c
  have hM4 : 4 ≤ M := four_le_clockStates_prod hn hm hc
  have hM2 : 2 ≤ M := by omega
  have hq : 0 < miTruncProbLt M p := by
    linarith [miTruncProbLt_ge_five_eighths hn hm hc p]
  have ⟨hpos, hlt1⟩ := miBiasParam_pos_and_lt_one hM2 p hq
  refine ⟨hpos, hlt1,
    -(miTruncDiffExpect M p - flajoletMu - clockTimeLogMean M + mutualInfoBits p), ?_, ?_⟩
  · have h6M : (6 * (M : ℝ)) ≠ 0 := by positivity
    rw [miBiasParam_def, miEstOffset_def]
    field_simp [h6M]
    ring
  · have hid : -(miTruncDiffExpect M p - flajoletMu - clockTimeLogMean M + mutualInfoBits p) =
        -(centeredInfCounterExpect M (p.map Prod.fst) +
          centeredInfCounterExpect M (p.map Prod.snd) -
          centeredInfCounterExpect M p + mutualInfoBits p) +
          (miInfDiffExpect M p - miTruncDiffExpect M p) := by
      rw [miInfDiffExpect_eq hM2 p, centeredInfCounterExpect_def, centeredInfCounterExpect_def,
        centeredInfCounterExpect_def]
      ring
    have h1 := lem_biasMIsmall hn hm hc p
    have h2 := lem_mor_bias_mi hn hm hc p
    rw [psiCMI_def]
    dsimp only [M] at hid ⊢
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact (add_le_add h1 h2).trans_eq (by ring))

/-- Bias-machine Chebyshev and asymptotic error bound (`lem:bias_mach2` for mutual information,
lines 791–795). -/
theorem lem_bias_mach2_mi {M : ℕ} (hM : 1 ≤ M) {β δ θ I b : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ_eq : θ = miEstOffset M + (I + b) / (6 * (M : ℝ))) :
    (by classical exact ∑ s : Fin (miBiasStates M β δ),
      if |rawMiEstimate M (miBiasStates M β δ) s - (I + b)| > β then
        samaniegoStationary (miBiasStates M β δ) θ s
      else 0) ≤ δ ∧
    Filter.limsup (fun t : ℕ ↦ by
      classical exact ∑ s : Fin (miBiasStates M β δ),
        if |rawMiEstimate M (miBiasStates M β δ) s - (I + b)| > β then
          ((biasEstMachine (miBiasStates M β δ) (miBiasStates_ge_two hM hβ hδ)).stateDist
            (bernoulliPMF θ hθ0 hθ1) t s).toReal
        else 0) Filter.atTop ≤ δ := by
  classical
  set S_b := miBiasStates M β δ
  have hSb2 : 2 ≤ S_b := miBiasStates_ge_two hM hβ hδ
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h6M_pos : (0 : ℝ) < 6 * (M : ℝ) := by positivity
  have hdiff_eq : ∀ s : Fin S_b,
      rawMiEstimate M S_b s - (I + b) = 6 * (M : ℝ) * (samaniegoEstimate S_b s - θ) := fun s ↦ by
    rw [rawMiEstimate_def, hθ_eq]
    field_simp [h6M_pos.ne']
    ring
  have hgt_iff : ∀ s : Fin S_b,
      (|rawMiEstimate M S_b s - (I + b)| > β) ↔
        (|samaniegoEstimate S_b s - θ| > β / (6 * (M : ℝ))) := fun s ↦ by
    rw [hdiff_eq s, abs_mul, abs_of_pos h6M_pos, gt_iff_lt, gt_iff_lt, div_lt_iff₀ h6M_pos]
    constructor <;> intro h <;> linarith
  have hβM : 0 < β / (6 * (M : ℝ)) := div_pos hβ h6M_pos
  have hSb_bound :
      1 / (4 * ((S_b - 1 : ℕ) : ℝ)) ≤ (β / (6 * (M : ℝ))) ^ 2 * δ := by
    have hceil : 36 * (M : ℝ) ^ 2 / (β ^ 2 * δ) ≤ ((S_b - 1 : ℕ) : ℝ) :=
      miBiasStates_sub_one_ge hM hβ hδ
    have hSb_pos : (0 : ℝ) < ((S_b - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : 36 * (M : ℝ) ^ 2 ≤ ((S_b - 1 : ℕ) : ℝ) * (β ^ 2 * δ) :=
      (div_le_iff₀ (by positivity)).mp hceil
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h36eq : (6 * (M : ℝ)) ^ 2 = 36 * (M : ℝ) ^ 2 := by ring
    rw [h36eq]
    have hle_rhs : (M : ℝ) ^ 2 ≤ β ^ 2 / (36 * (M : ℝ) ^ 2) * δ * (4 * ((S_b - 1 : ℕ) : ℝ)) *
        (M : ℝ) ^ 2 := by
      have hid : β ^ 2 / (36 * (M : ℝ) ^ 2) * δ * (4 * ((S_b - 1 : ℕ) : ℝ)) * (M : ℝ) ^ 2 =
          ((S_b - 1 : ℕ) : ℝ) * (β ^ 2 * δ) / 9 := by
        field_simp [hM_pos.ne']; ring
      rw [hid, le_div_iff₀ (by norm_num)]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      nlinarith [sq_nonneg (M : ℝ)]
    exact le_of_mul_le_mul_right (hle_rhs.trans' (by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
      nlinarith)) (sq_pos_of_pos hM_pos)
  have hstat := samaniego_chebyshev_bound hSb2 hθ0 hθ1 hβM hSb_bound
  have hlim := biasEst_limsup_errProb_le hSb2 hθ0 hθ1 hβM hSb_bound
  have hstat_eq :
      (∑ s : Fin S_b, if |rawMiEstimate M S_b s - (I + b)| > β then
        samaniegoStationary S_b θ s else 0) =
      ∑ s : Fin S_b, if |samaniegoEstimate S_b s - θ| > β / (6 * (M : ℝ)) then
        samaniegoStationary S_b θ s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by simp only [hgt_iff s]
  have hlim_eq :
      (fun t : ℕ ↦ ∑ s : Fin S_b, if |rawMiEstimate M S_b s - (I + b)| > β then
        ((biasEstMachine S_b hSb2).stateDist (bernoulliPMF θ hθ0 hθ1) t s).toReal else 0) =
      (fun t : ℕ ↦ ∑ s : Fin S_b, if |samaniegoEstimate S_b s - θ| > β / (6 * (M : ℝ)) then
        ((biasEstMachine S_b hSb2).stateDist (bernoulliPMF θ hθ0 hθ1) t s).toReal else 0) :=
    funext fun t ↦ Finset.sum_congr rfl fun s _ ↦ by simp only [hgt_iff s]
  exact ⟨hstat_eq ▸ hstat, hlim_eq ▸ hlim⟩

end Calibration

/-! ### 2. Asymptotic Order of `ψ_{c,MI}(n, m)` (`L117`, `L783`) -/

section PsiCMIAsymptotics

private lemma rpow_morrisV_eq' {K : ℕ} {c α : ℝ} (hK : 2 ≤ K) (_hc : 0 < c) (_hα : 0 < α) :
    (K : ℝ) ^ morrisV K c α =
      (2 : ℝ) ^ (Real.sqrt (2 * c * α ^ 3 * Real.logb 2 K) + α) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos : 0 < Real.logb 2 K :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < K))
  have hbase : (K : ℝ) = (2 : ℝ) ^ Real.logb 2 K :=
    (Real.rpow_logb zero_lt_two one_lt_two.ne' hK_pos).symm
  conv_lhs => rw [hbase, ← Real.rpow_mul zero_le_two]
  congr 1
  rw [morrisV_def, mul_add, mul_div_cancel₀ _ hlog_pos.ne']
  have hL : Real.logb 2 K * Real.sqrt (2 * c * α ^ 3 / Real.logb 2 K) =
      Real.sqrt (Real.logb 2 K ^ 2 * (2 * c * α ^ 3 / Real.logb 2 K)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlog_pos.le]
  rw [hL]; congr 1; field_simp

private lemma tendsto_logb_atTop' :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (Real.log_pos one_lt_two)

private lemma tendsto_sqrt_logb_atTop' :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.logb 2 (n : ℝ))) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_logb_atTop' (max 0 b ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc b ≤ max 0 b := le_max_right _ _
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left _ _)).symm
      _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt (hN n hn)

private lemma eventually_sqrt_mul_le_linear' {A B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A * Real.sqrt (Real.logb 2 n) + 1 ≤ B * Real.logb 2 n := by
  filter_upwards [tendsto_sqrt_logb_atTop'.eventually_ge_atTop (max 1 ((|A| + 1) / B)),
    eventually_ge_atTop 2] with n hgn hn2
  have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  set t := Real.sqrt (Real.logb 2 (n : ℝ))
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) hgn
  have h2 : (|A| + 1) / B ≤ t := le_trans (le_max_right _ _) hgn
  have h3 : |A| + 1 ≤ t * B := (div_le_iff₀ hB).mp h2
  rw [show Real.logb 2 (n : ℝ) = t ^ 2 from (Real.sq_sqrt hlog_nn).symm]
  have hA : A ≤ |A| := le_abs_self A
  nlinarith

private lemma eventually_single_base_le_one {c : ℝ} (hc1 : 1 < c) :
    ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(c - 1) / 2) ≤ 1 := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_sqrt_mul_le_linear' (A := (1 : ℝ)) (B := (c - 1) / 2) (by linarith)]
    with n hn2 hlin
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbase : (n : ℝ) ^ (-(c - 1) / 2) = (2 : ℝ) ^ ((-(c - 1) / 2) * Real.logb 2 n) := by
    conv_lhs => rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  rw [hbase, ← Real.rpow_add zero_lt_two]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- For `1 < c ≤ 4`,
`ψ_{c,MI}(n, m) = O(min {2^{√(log₂ n)} n^{-(c-1)/2}, 2^{√(log₂ m)} m^{-(c-1)/2}})`
along `Filter.atTop ×ˢ Filter.atTop`, matching Theorem 2 (`L117`, `L783`). -/
theorem psiCMI_isBigO_of_le_four {c : ℝ} (hc1 : 1 < c) (hc4 : c ≤ 4) :
    (fun p : ℕ × ℕ ↦ psiCMI c p.1 p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦
        min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.1) * (p.1 : ℝ) ^ (-(c - 1) / 2))
          ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.2) * (p.2 : ℝ) ^ (-(c - 1) / 2))) := by
  let g1 : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ Real.sqrt (Real.logb 2 k) * (k : ℝ) ^ (-(c - 1) / 2)
  have hc0 : 0 < c := by linarith
  have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
  set M_const : ℝ :=
    (Real.exp 1 + 1) * 2 + 3 * (psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ)) + 2400 * (c + 1)
  refine Asymptotics.IsBigO.of_bound M_const ?_
  have hev_k : ∀ᶠ k : ℕ in atTop,
      2 ≤ k ∧ g1 k ≤ 1 ∧
        (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 k) + 1 / 2) * (k : ℝ) ^ (-(c - 1)) ≤ g1 k ∧
        c * Real.logb 2 k + 2 ≤ (c + 1) * (k : ℝ) ^ ((c + 1) / 2) := by
    filter_upwards [eventually_ge_atTop 2, eventually_single_base_le_one hc1,
      eventually_sqrt_mul_le_linear' (A := Real.sqrt (2 * c)) (B := (c - 1) / 2) (by linarith),
      (tendsto_rpow_atTop (by linarith : 0 < (c + 1) / 2)).comp tendsto_natCast_atTop_atTop
        |>.eventually_ge_atTop (2 : ℝ)] with k hk2 hg1 hlin hrpow
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hterm3 :
        (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 k) + 1 / 2) * (k : ℝ) ^ (-(c - 1)) ≤ g1 k := by
      have hsplit : (k : ℝ) ^ (-(c - 1)) = (k : ℝ) ^ (-(c - 1) / 2) * (k : ℝ) ^ (-(c - 1) / 2) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      have hbase : (k : ℝ) ^ (-(c - 1) / 2) = (2 : ℝ) ^ ((-(c - 1) / 2) * Real.logb 2 k) := by
        conv_lhs => rw [← Real.rpow_logb zero_lt_two one_lt_two.ne' hk_pos,
          ← Real.rpow_mul zero_le_two]
        congr 1; ring
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 k) :=
        Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
      have hpre : (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 k) + 1 / 2) *
          (k : ℝ) ^ (-(c - 1) / 2) ≤ 1 := by
        rw [hbase, ← Real.rpow_add zero_lt_two]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
        rw [Real.sqrt_mul (by positivity)]
        linarith
      calc (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 k) + 1 / 2) * (k : ℝ) ^ (-(c - 1))
          = ((2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 k) + 1 / 2) *
              (k : ℝ) ^ (-(c - 1) / 2)) * (k : ℝ) ^ (-(c - 1) / 2) := by rw [hsplit]; ring
        _ ≤ 1 * (k : ℝ) ^ (-(c - 1) / 2) :=
            mul_le_mul_of_nonneg_right hpre (by positivity)
        _ ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 k) * (k : ℝ) ^ (-(c - 1) / 2) := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h2ge1 (by positivity)
    have hlog_le : Real.logb 2 k ≤ (k : ℝ) ^ ((c + 1) / 2) := by
      have hlog_le_id : Real.logb 2 (k : ℝ) ≤ (k : ℝ) := by
        have hln : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        have h0 := Real.log_le_sub_one_of_pos (x := (k : ℝ) / 2) (by positivity)
        rw [Real.log_div hk_pos.ne' (by norm_num)] at h0
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        nlinarith [Real.log_two_lt_d9]
      have hid_le : (k : ℝ) ≤ (k : ℝ) ^ ((c + 1) / 2) := by
        calc (k : ℝ) = (k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (k : ℝ) ^ ((c + 1) / 2) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
      exact hlog_le_id.trans hid_le
    have hclog : c * Real.logb 2 k + 2 ≤ (c + 1) * (k : ℝ) ^ ((c + 1) / 2) := by
      dsimp at hrpow; nlinarith
    exact ⟨hk2, hg1, hterm3, hclog⟩
  filter_upwards [tendsto_fst.eventually hev_k, tendsto_snd.eventually hev_k]
    with p hp1 hp2
  rcases p with ⟨n, m⟩
  dsimp only at hp1 hp2 ⊢
  obtain ⟨hn2, hg_n1, ht3_n, hlog_n⟩ := hp1
  obtain ⟨hm2, hg_m1, ht3_m, hlog_m⟩ := hp2
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_nm_eq : Real.logb 2 ((n * m : ℕ) : ℝ) = Real.logb 2 n + Real.logb 2 m := by
    push_cast; exact Real.logb_mul hn_pos.ne' hm_pos.ne'
  have hlog_n_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_m_nn : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m))
  have hsqrt_sub : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    fun a b ha hb ↦ Real.sqrt_le_iff.mpr ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  have hT1 : ((n * m : ℕ) : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) ≤ 2 * (g1 n * g1 m) := by
    rw [Real.rpow_add hnm_pos, rpow_morrisV_eq' (by omega) hc0 zero_lt_one, hlog_nm_eq, one_pow,
      mul_one]
    have hsq := hsqrt_sub (2 * c * Real.logb 2 n) (2 * c * Real.logb 2 m)
      (by positivity) (by positivity)
    rw [← mul_add] at hsq
    have hpow2 : (2 : ℝ) ^ (Real.sqrt (2 * c * (Real.logb 2 n + Real.logb 2 m)) + 1) ≤
        2 * ((2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 n) + 1 / 2) *
          (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 m) + 1 / 2)) := by
      have hexp_eq :
          (Real.sqrt (2 * c * Real.logb 2 n) + 1 / 2) +
            (Real.sqrt (2 * c * Real.logb 2 m) + 1 / 2) =
            Real.sqrt (2 * c * Real.logb 2 n) + Real.sqrt (2 * c * Real.logb 2 m) + 1 := by ring
      rw [← Real.rpow_add zero_lt_two, hexp_eq, ← Real.rpow_one_add' zero_le_two (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul_nm : ((n * m : ℕ) : ℝ) ^ (-(c - 1)) =
        (n : ℝ) ^ (-(c - 1)) * (m : ℝ) ^ (-(c - 1)) := by
      push_cast; exact Real.mul_rpow hn_pos.le hm_pos.le
    rw [hmul_nm]
    calc ((n : ℝ) ^ (-(c - 1)) * (m : ℝ) ^ (-(c - 1))) *
          (2 : ℝ) ^ (Real.sqrt (2 * c * (Real.logb 2 n + Real.logb 2 m)) + 1)
        ≤ ((n : ℝ) ^ (-(c - 1)) * (m : ℝ) ^ (-(c - 1))) *
            (2 * ((2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 n) + 1 / 2) *
              (2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 m) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 2 * (((2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 n) + 1 / 2) * (n : ℝ) ^ (-(c - 1))) *
            ((2 : ℝ) ^ (Real.sqrt (2 * c * Real.logb 2 m) + 1 / 2) * (m : ℝ) ^ (-(c - 1)))) := by
          ring
      _ ≤ 2 * (g1 n * g1 m) := mul_le_mul_of_nonneg_left
          (mul_le_mul ht3_n ht3_m (by positivity) (by positivity)) (by norm_num)
  have hT2 : min 1 (psiCConst * ((n * m : ℕ) : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) ≤
      psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ) * (g1 n * g1 m) := by
    refine (min_le_right _ _).trans ?_
    rw [Real.rpow_add hnm_pos, rpow_morrisV_eq' (by omega) hc0 (by norm_num : (0 : ℝ) < 1 / 2),
      Real.rpow_add zero_lt_two, hlog_nm_eq]
    have hsq1 : Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * (Real.logb 2 n + Real.logb 2 m)) ≤
        Real.sqrt (Real.logb 2 n) + Real.sqrt (Real.logb 2 m) := by
      calc Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * (Real.logb 2 n + Real.logb 2 m))
          ≤ Real.sqrt (Real.logb 2 n + Real.logb 2 m) := by
            refine Real.sqrt_le_sqrt ?_
            rw [show 2 * c * (1 / 2 : ℝ) ^ 3 = c / 4 by ring]
            nlinarith
        _ ≤ Real.sqrt (Real.logb 2 n) + Real.sqrt (Real.logb 2 m) :=
            hsqrt_sub _ _ hlog_n_nn hlog_m_nn
    have h2le : (2 : ℝ) ^ Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * (Real.logb 2 n + Real.logb 2 m)) ≤
        (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (2 : ℝ) ^ Real.sqrt (Real.logb 2 m) := by
      rw [← Real.rpow_add zero_lt_two]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq1
    have hmul_nm : ((n * m : ℕ) : ℝ) ^ (-(c - 1) / 2) =
        (n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2) := by
      push_cast; exact Real.mul_rpow hn_pos.le hm_pos.le
    calc psiCConst * (((n * m : ℕ) : ℝ) ^ (-(c - 1) / 2) *
          ((2 : ℝ) ^ Real.sqrt (2 * c * (1 / 2 : ℝ) ^ 3 * (Real.logb 2 n + Real.logb 2 m)) *
            (2 : ℝ) ^ (1 / 2 : ℝ)))
        ≤ psiCConst * ((n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2) *
            (((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (2 : ℝ) ^ Real.sqrt (Real.logb 2 m)) *
              (2 : ℝ) ^ (1 / 2 : ℝ))) := by
          rw [hmul_nm]; gcongr
      _ = psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ) * (g1 n * g1 m) := by dsimp [g1]; ring
  have hnm_ge1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n * m)
  have hnc_le1 : ((n * m : ℕ) : ℝ) ^ (-c) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hnm_ge1 (by linarith)
  have hT3 : ((n * m : ℕ) : ℝ) ^ (-c) *
      (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
        (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2) ≤
      2400 * (c + 1) * (g1 n * g1 m) := by
    have hden : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c) := by linarith
      nlinarith
    have hprod_log : c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2 ≤
        2 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) := by
      rw [hlog_nm_eq]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((c + 1) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((c + 1) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by linarith)
      have h1 : (c * Real.logb 2 n + 2) * (m : ℝ) ^ ((c + 1) / 2) ≤
          (c + 1) * (n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2) := by
        nlinarith [hlog_n]
      have h2 : (c * Real.logb 2 m + 2) * (n : ℝ) ^ ((c + 1) / 2) ≤
          (c + 1) * (n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2) := by
        nlinarith [hlog_m]
      have h3 : c * (Real.logb 2 n + Real.logb 2 m) + 2 ≤
          (c * Real.logb 2 n + 2) * (m : ℝ) ^ ((c + 1) / 2) +
            (c * Real.logb 2 m + 2) * (n : ℝ) ^ ((c + 1) / 2) := by
        have hp1 : 0 ≤ c * Real.logb 2 n + 2 := by positivity
        have hp2 : 0 ≤ c * Real.logb 2 m + 2 := by positivity
        nlinarith
      linarith
    have hdiv_le : 300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2 ≤
        2400 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : 300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) ≤
          600 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) := by
        linarith
      calc 300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2)
          ≤ 600 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) := hmul
        _ = 2400 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) *
              (1 / 4 : ℝ) := by ring
        _ ≤ 2400 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) *
              (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2 :=
            mul_le_mul_of_nonneg_left hden (by positivity)
    have hpow_comb : ((n * m : ℕ) : ℝ) ^ (-c) *
        ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2)) =
        (n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2) := by
      have hmul_nm : ((n * m : ℕ) : ℝ) ^ (-c) = (n : ℝ) ^ (-c) * (m : ℝ) ^ (-c) := by
        push_cast; exact Real.mul_rpow hn_pos.le hm_pos.le
      rw [hmul_nm]
      calc ((n : ℝ) ^ (-c) * (m : ℝ) ^ (-c)) *
            ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2))
          = ((n : ℝ) ^ (-c) * (n : ℝ) ^ ((c + 1) / 2)) *
              ((m : ℝ) ^ (-c) * (m : ℝ) ^ ((c + 1) / 2)) := by ring
        _ = (n : ℝ) ^ (-c + (c + 1) / 2) * (m : ℝ) ^ (-c + (c + 1) / 2) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hm_pos]
        _ = (n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2) := by
            congr 1 <;> congr 1 <;> ring
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 n) :=
      Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (Real.logb 2 m) :=
      Real.one_le_rpow (by norm_num) (Real.sqrt_nonneg _)
    have hle_g : (n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2) ≤ g1 n * g1 m := by
      dsimp only [g1]
      exact mul_le_mul (le_mul_of_one_le_left (by positivity) h2n)
        (le_mul_of_one_le_left (by positivity) h2m) (by positivity) (by positivity)
    calc ((n * m : ℕ) : ℝ) ^ (-c) *
          (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
            (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2)
        ≤ ((n * m : ℕ) : ℝ) ^ (-c) *
            (2400 * (c + 1) * ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2))) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 2400 * (c + 1) * (((n * m : ℕ) : ℝ) ^ (-c) *
            ((n : ℝ) ^ ((c + 1) / 2) * (m : ℝ) ^ ((c + 1) / 2))) := by ring
      _ = 2400 * (c + 1) * ((n : ℝ) ^ (-(c - 1) / 2) * (m : ℝ) ^ (-(c - 1) / 2)) := by
          rw [hpow_comb]
      _ ≤ 2400 * (c + 1) * (g1 n * g1 m) := mul_le_mul_of_nonneg_left hle_g (by positivity)
  have hpsi_nn : 0 ≤ psiCMI c n m := by
    rw [psiCMI_def, phiMI_def]
    have hlog_nm_nn : 0 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two hnm_ge1
    have ht1 : 0 ≤ (Real.exp 1 + 1) * (n * m : ℝ) ^ (-(c - 1) + morrisV (n * m) c 1) := by
      positivity
    have ht2 : 0 ≤ 3 * min 1
        (psiCConst * (n * m : ℝ) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) :=
      mul_nonneg (by norm_num) (le_min zero_le_one (by positivity))
    have ht3 : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-c) *
        (300 * (c * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-c)) ^ 2) := by
      positivity
    linarith
  have hg_nn : 0 ≤ g1 n ∧ 0 ≤ g1 m := ⟨by dsimp [g1]; positivity, by dsimp [g1]; positivity⟩
  have hprod_le_min : g1 n * g1 m ≤ min (g1 n) (g1 m) :=
    le_min (mul_le_of_le_one_right hg_nn.1 hg_m1) (mul_le_of_le_one_left hg_nn.2 hg_n1)
  have hM_nn : 0 ≤ M_const := by positivity
  have hpsi_le : psiCMI c n m ≤ M_const * (g1 n * g1 m) := by
    rw [psiCMI_def, phiMI_def]
    push_cast at hT1 hT2 hT3 ⊢
    have hT1' : (Real.exp 1 + 1) * ((n : ℝ) * (m : ℝ)) ^ (-(c - 1) + morrisV (n * m) c 1) ≤
        (Real.exp 1 + 1) * (2 * (g1 n * g1 m)) :=
      mul_le_mul_of_nonneg_left hT1 (by positivity)
    have hT2' : 3 * min 1
        (psiCConst * ((n : ℝ) * (m : ℝ)) ^ (-(c - 1) / 2 + morrisV (n * m) c (1 / 2))) ≤
        3 * (psiCConst * (2 : ℝ) ^ (1 / 2 : ℝ) * (g1 n * g1 m)) :=
      mul_le_mul_of_nonneg_left hT2 (by norm_num)
    refine ((add_le_add (add_le_add hT1' hT2') hT3)).trans_eq ?_
    dsimp only [M_const]
    ring
  have hg_min_nn : 0 ≤ min (g1 n) (g1 m) := le_min hg_nn.1 hg_nn.2
  rw [Real.norm_of_nonneg hpsi_nn, Real.norm_of_nonneg hg_min_nn]
  exact hpsi_le.trans (mul_le_mul_of_nonneg_left hprod_le_min hM_nn)

/-- For any `c > 1`, `ψ_{c,MI}(n, m) → 0` along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem psiCMI_tendsto_zero {c : ℝ} (hc : 1 < c) :
    Tendsto (fun p : ℕ × ℕ ↦ psiCMI c p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) := by
  have hc0 : 0 < c := by linarith
  have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
  let f : ℕ → ℝ := fun K ↦
    (Real.exp 1 + 1) * (K : ℝ) ^ (-(c - 1) + morrisV K c 1) +
      3 * min 1 (psiCConst * (K : ℝ) ^ (-(c - 1) / 2 + morrisV K c (1 / 2))) +
      (K : ℝ) ^ (-c) * (300 * (c * Real.logb 2 (K : ℝ) + 2) /
        (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2)
  have heq_comp : (fun p : ℕ × ℕ ↦ psiCMI c p.1 p.2) = f ∘ (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
    funext p; dsimp only [Function.comp_def, f]; rw [psiCMI_def, phiMI_def]; push_cast; rfl
  have hmul_atTop : Tendsto (fun p : ℕ × ℕ ↦ p.1 * p.2) (atTop ×ˢ atTop) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop B),
      tendsto_snd.eventually (eventually_ge_atTop 1)] with p hp1 hp2
    calc B ≤ p.1 := hp1
      _ = p.1 * 1 := (mul_one p.1).symm
      _ ≤ p.1 * p.2 := Nat.mul_le_mul_left p.1 hp2
  rw [heq_comp]; refine Tendsto.comp ?_ hmul_atTop
  have hmv : ∀ α : ℝ, Tendsto (fun K : ℕ ↦ morrisV K c α) atTop (𝓝 0) := fun α ↦ by
    have hinv : Tendsto (fun K : ℕ ↦ (Real.logb 2 (K : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_logb_atTop'
    have h1 : Tendsto (fun K : ℕ ↦ Real.sqrt (2 * c * α ^ 3 / Real.logb 2 (K : ℝ)))
        atTop (𝓝 0) := by
      have hs := ((tendsto_const_nhds (x := 2 * c * α ^ 3)).mul hinv).sqrt
      simp only [mul_zero, Real.sqrt_zero] at hs
      exact hs.congr fun K ↦ by rw [div_eq_mul_inv]
    have h2 : Tendsto (fun K : ℕ ↦ α / Real.logb 2 (K : ℝ)) atTop (𝓝 0) := by
      have hm := (tendsto_const_nhds (x := α)).mul hinv; simp only [mul_zero] at hm
      exact hm.congr fun K ↦ by rw [div_eq_mul_inv]
    simpa only [add_zero] using (h1.add h2).congr fun K ↦ (morrisV_def K c α).symm
  have ht1 : Tendsto
      (fun K : ℕ ↦ (Real.exp 1 + 1) * (K : ℝ) ^ (-(c - 1) + morrisV K c 1)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-((c - 1) / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < (c - 1) / 2)).comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-(c - 1) + morrisV K c 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
        (Eventually.of_forall fun _ ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 1,
        (hmv 1).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < (c - 1) / 2))] with K hK1 hm1
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by linarith)
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.exp 1 + 1)).mul h0
  have ht2 : Tendsto
      (fun K : ℕ ↦ 3 * min 1 (psiCConst * (K : ℝ) ^ (-(c - 1) / 2 + morrisV K c (1 / 2))))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun K : ℕ ↦ psiCConst * (K : ℝ) ^ (-((c - 1) / 4))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := psiCConst)).mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < (c - 1) / 4)).comp tendsto_natCast_atTop_atTop)
    have h0 : Tendsto
        (fun K : ℕ ↦ min 1 (psiCConst * (K : ℝ) ^ (-(c - 1) / 2 + morrisV K c (1 / 2))))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
        (Eventually.of_forall fun _ ↦ le_min zero_le_one (by positivity)) ?_
      filter_upwards [eventually_ge_atTop 1,
        (hmv (1 / 2)).eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < (c - 1) / 4))]
        with K hK1 hm2
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK1) (by linarith)) hCpos.le)
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3 : ℝ))).mul h0
  have ht3 : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-c) *
      (300 * (c * Real.logb 2 (K : ℝ) + 2) / (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2))
      atTop (𝓝 0) := by
    set r : ℝ := (c - 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    set C_bd : ℝ := 1200 * (c / (r * Real.log 2) + 2)
    have hbase : Tendsto (fun K : ℕ ↦ C_bd * (K : ℝ) ^ (-((c + 1) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := C_bd)).mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < (c + 1) / 2)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with K hK1
      have hlog_nn : 0 ≤ Real.logb 2 (K : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast hK1)
      positivity
    · filter_upwards [eventually_ge_atTop 2] with K hK2
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have hKnc_le : (K : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (by linarith)
      have hden : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 := by
        have : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c) := by linarith
        nlinarith
      have hlog_le : Real.log (K : ℝ) ≤ (K : ℝ) ^ r / r := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos r)
        rw [Real.log_rpow hK_pos] at h1; rw [le_div_iff₀ hr_pos]; linarith
      have hlogb_le : Real.logb 2 (K : ℝ) ≤ (K : ℝ) ^ r / (r * Real.log 2) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        exact hlog_le.trans_eq (by field_simp)
      have hKr_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ r := Real.one_le_rpow hK_ge1 hr_pos.le
      have hnum : 300 * (c * Real.logb 2 (K : ℝ) + 2) ≤
          300 * (c / (r * Real.log 2) + 2) * (K : ℝ) ^ r := by
        have h1 : c * Real.logb 2 (K : ℝ) ≤ c / (r * Real.log 2) * (K : ℝ) ^ r :=
          (mul_le_mul_of_nonneg_left hlogb_le hc0.le).trans_eq (by ring)
        nlinarith
      have hdiv : 300 * (c * Real.logb 2 (K : ℝ) + 2) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 ≤ C_bd * (K : ℝ) ^ r := by
        rw [div_le_iff₀ (by linarith)]
        calc 300 * (c * Real.logb 2 (K : ℝ) + 2) ≤
              300 * (c / (r * Real.log 2) + 2) * (K : ℝ) ^ r := hnum
          _ = C_bd * (K : ℝ) ^ r * (1 / 4 : ℝ) := by dsimp [C_bd]; ring
          _ ≤ C_bd * (K : ℝ) ^ r * (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2 :=
              mul_le_mul_of_nonneg_left hden (by positivity)
      have hpow_comb : (K : ℝ) ^ (-c) * (K : ℝ) ^ r = (K : ℝ) ^ (-((c + 1) / 2)) := by
        rw [← Real.rpow_add hK_pos]; congr 1; dsimp [r]; ring
      calc (K : ℝ) ^ (-c) * (300 * (c * Real.logb 2 (K : ℝ) + 2) /
            (1 - (1 / 2 : ℝ) * (K : ℝ) ^ (-c)) ^ 2)
          ≤ (K : ℝ) ^ (-c) * (C_bd * (K : ℝ) ^ r) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = C_bd * ((K : ℝ) ^ (-c) * (K : ℝ) ^ r) := by ring
        _ = C_bd * (K : ℝ) ^ (-((c + 1) / 2)) := by rw [hpow_comb]
  dsimp only [f]
  simpa only [add_zero] using (ht1.add ht2).add ht3

/-- Exact erratum witness for Theorem 2 (`L117`, `L783`) at `c = 9`: the claimed asymptotic
`ψ_{c,MI}(n, m) = O(min {2^{√(log₂ n)} n^{-(c-1)/2}, 2^{√(log₂ m)} m^{-(c-1)/2}})` fails when
`c = 9 > 4` along `(n, m) = (2^k, 2^(100 k^2))`, where `(n * m)^{-4 + v_{nm}(1/2)} ≥
2^{11 k + 1/2 - 400 k^2}` while `min(...) ≤ 2^{10 k - 400 k^2}`. -/
theorem not_psiCMI_isBigO_nine :
    ¬ ((fun p : ℕ × ℕ ↦ psiCMI 9 p.1 p.2) =O[atTop ×ˢ atTop]
        (fun p : ℕ × ℕ ↦
          min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.1) * (p.1 : ℝ) ^ (-(9 - 1 : ℝ) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 p.2) * (p.2 : ℝ) ^ (-(9 - 1 : ℝ) / 2)))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  have h2p : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ hk.trans (Nat.lt_two_pow_self).le⟩
  have h100sq : Tendsto (fun k : ℕ ↦ 100 * k ^ 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ hk.trans (by nlinarith)⟩
  have hseq : Tendsto (fun k : ℕ ↦ (2 ^ k, 2 ^ (100 * k ^ 2))) atTop (atTop ×ˢ atTop) :=
    h2p.prodMk (h2p.comp h100sq)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq.eventually hK)
  have hCpos : 0 < psiCConst := by rw [psiCConst_def]; positivity
  set K' : ℝ := max K 0 + 1
  have hK'pos : 0 < K' := by positivity
  set B1 : ℝ := max 0 (Real.logb 2 K')
  set B2 : ℝ := max 0 (Real.logb 2 (K' / (3 * psiCConst)))
  set k : ℕ := max N (max 1 (max (Nat.ceil B1 + 1) (Nat.ceil B2 + 1)))
  have hkN : N ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkB1 : B1 + 1 ≤ (k : ℝ) := by
    have hle : Nat.ceil B1 + 1 ≤ k :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc1 : B1 ≤ Nat.ceil B1 := Nat.le_ceil _
    have hcast : ((Nat.ceil B1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    push_cast at hcast; linarith
  have hkB2 : B2 + 1 ≤ (k : ℝ) := by
    have hle : Nat.ceil B2 + 1 ≤ k :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc2 : B2 ≤ Nat.ceil B2 := Nat.le_ceil _
    have hcast : ((Nat.ceil B2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    push_cast at hcast; linarith
  set n : ℕ := 2 ^ k
  set m : ℕ := 2 ^ (100 * k ^ 2)
  have hn2 : 2 ≤ n := Nat.le_self_pow (by omega : k ≠ 0) 2
  have hm2 : 2 ≤ m := Nat.le_self_pow (by positivity : 100 * k ^ 2 ≠ 0) 2
  have hnm4 : 4 ≤ n * m := by nlinarith
  have hnm2 : 2 ≤ n * m := by omega
  have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  have hm_real : (m : ℝ) = (2 : ℝ) ^ (100 * (k : ℝ) ^ 2) := by
    dsimp [m]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
  have hnm_nat : n * m = 2 ^ (k + 100 * k ^ 2) := by
    dsimp [n, m]; rw [← pow_add]
  have hnm_real : ((n * m : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 100 * (k : ℝ) ^ 2) := by
    rw [hnm_nat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; push_cast; rfl
  have hlognm : Real.logb 2 ((n * m : ℕ) : ℝ) = (k : ℝ) + 100 * (k : ℝ) ^ 2 := by
    rw [hnm_real, Real.logb_rpow zero_lt_two one_lt_two.ne']
  have hsqrt_nm : 10 * (k : ℝ) ≤ Real.sqrt (Real.logb 2 ((n * m : ℕ) : ℝ)) := by
    have hsq : (10 * (k : ℝ)) ^ 2 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) := by
      rw [hlognm]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    calc 10 * (k : ℝ) = Real.sqrt ((10 * (k : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Real.logb 2 ((n * m : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq
  have hmid_ge : (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2) ≤
      ((n * m : ℕ) : ℝ) ^ (-(9 - 1 : ℝ) / 2 + morrisV (n * m) 9 (1 / 2)) := by
    rw [Real.rpow_add hnm_pos, rpow_morrisV_eq' hnm2 (by norm_num : (0 : ℝ) < 9)
      (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsq9 : Real.sqrt (2 * (9 : ℝ) * (1 / 2 : ℝ) ^ 3 * Real.logb 2 ((n * m : ℕ) : ℝ)) =
        (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n * m : ℕ) : ℝ)) := by
      rw [show 2 * (9 : ℝ) * (1 / 2 : ℝ) ^ 3 = (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    rw [hsq9]
    have hbase : ((n * m : ℕ) : ℝ) ^ (-(9 - 1 : ℝ) / 2) =
        (2 : ℝ) ^ (-4 * (k : ℝ) - 400 * (k : ℝ) ^ 2) := by
      rw [hnm_real, ← Real.rpow_mul zero_le_two]
      refine congrArg ((2 : ℝ) ^ ·) ?_; ring
    rw [hbase, ← Real.rpow_add zero_lt_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpsi_ge :
      3 * min 1 (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) ≤
        psiCMI 9 n m := by
    rw [psiCMI_def, phiMI_def]
    have hnm_eq : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
    have hmid_ge' : (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2) ≤
        ((n : ℝ) * (m : ℝ)) ^ (-(9 - 1 : ℝ) / 2 + morrisV (n * m) 9 (1 / 2)) := by
      rwa [← hnm_eq]
    have hmin_ge :
        min 1 (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) ≤
          min 1 (psiCConst * ((n : ℝ) * (m : ℝ)) ^
            (-(9 - 1 : ℝ) / 2 + morrisV (n * m) 9 (1 / 2))) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_left hmid_ge' hCpos.le)
    have ht1 : 0 ≤ (Real.exp 1 + 1) * ((n : ℝ) * (m : ℝ)) ^
        (-(9 - 1 : ℝ) + morrisV (n * m) 9 1) := by positivity
    have hlognm_nn : 0 ≤ Real.logb 2 ((n * m : ℕ) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n * m))
    have ht3 : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(9 : ℝ)) *
        (300 * (9 * Real.logb 2 ((n * m : ℕ) : ℝ) + 2) /
          (1 - (1 / 2 : ℝ) * ((n * m : ℕ) : ℝ) ^ (-(9 : ℝ))) ^ 2) := by positivity
    calc
      3 * min 1 (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2))
          ≤ 3 * min 1 (psiCConst * ((n : ℝ) * (m : ℝ)) ^
              (-(9 - 1 : ℝ) / 2 + morrisV (n * m) 9 (1 / 2))) :=
            mul_le_mul_of_nonneg_left hmin_ge (by norm_num)
      _ ≤ (Real.exp 1 + 1) * ((n : ℝ) * (m : ℝ)) ^ (-(9 - 1 : ℝ) + morrisV (n * m) 9 1) +
            3 * min 1 (psiCConst * ((n : ℝ) * (m : ℝ)) ^
              (-(9 - 1 : ℝ) / 2 + morrisV (n * m) 9 (1 / 2))) :=
            le_add_of_nonneg_left ht1
      _ ≤ _ := le_add_of_nonneg_right ht3
  have hpsi_nn : 0 ≤ psiCMI 9 n m :=
    (mul_nonneg (by norm_num) (le_min zero_le_one (by positivity))).trans hpsi_ge
  have hlogm_eq : Real.logb 2 (m : ℝ) = 100 * (k : ℝ) ^ 2 := by
    rw [hm_real, Real.logb_rpow zero_lt_two one_lt_two.ne']
  have hsqrtm_eq : Real.sqrt (Real.logb 2 (m : ℝ)) = 10 * (k : ℝ) := by
    rw [hlogm_eq, show (100 : ℝ) * (k : ℝ) ^ 2 = (10 * (k : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hg_le :
      min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))
          ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(9 - 1 : ℝ) / 2)) ≤
        (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) := by
    refine (min_le_right _ _).trans_eq ?_
    rw [hsqrtm_eq, hm_real, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
    exact congrArg ((2 : ℝ) ^ ·) (by ring)
  have hg_nn : 0 ≤
      min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))
          ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(9 - 1 : ℝ) / 2)) :=
    le_min (by positivity) (by positivity)
  have hKk := hN k hkN
  dsimp only at hKk
  rw [Real.norm_of_nonneg hpsi_nn, Real.norm_of_nonneg hg_nn] at hKk
  have hKpsi : psiCMI 9 n m ≤ K' * (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) := by
    calc psiCMI 9 n m
        ≤ K * min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(9 - 1 : ℝ) / 2)) := hKk
      _ ≤ K' * min ((2 : ℝ) ^ Real.sqrt (Real.logb 2 n) * (n : ℝ) ^ (-(9 - 1 : ℝ) / 2))
            ((2 : ℝ) ^ Real.sqrt (Real.logb 2 m) * (m : ℝ) ^ (-(9 - 1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp [K']; linarith [le_max_left K 0]) hg_nn
      _ ≤ K' * (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hg_le hK'pos.le
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hlt1 : K' * (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) < 3 := by
    have hB1_ge : Real.logb 2 K' ≤ B1 := le_max_right _ _
    have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hexp_lt : 10 * (k : ℝ) - 400 * (k : ℝ) ^ 2 < -Real.logb 2 K' := by nlinarith
    have hpow : (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) < (2 : ℝ) ^ (-Real.logb 2 K') :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hK'pos] at hpow
    have h1 := mul_lt_mul_of_pos_left hpow hK'pos
    rw [mul_inv_cancel₀ hK'pos.ne'] at h1
    linarith
  have hlt2 : K' * (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) <
      3 * (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) := by
    have hB2_ge : Real.logb 2 (K' / (3 * psiCConst)) ≤ B2 := le_max_right _ _
    have harg_pos : 0 < K' / (3 * psiCConst) := by positivity
    have hexp_lt : -((k : ℝ) + 1 / 2) < -Real.logb 2 (K' / (3 * psiCConst)) := by linarith
    have hpow : (2 : ℝ) ^ (-((k : ℝ) + 1 / 2)) <
        (2 : ℝ) ^ (-Real.logb 2 (K' / (3 * psiCConst))) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
    have hinv : (2 : ℝ) ^ (-Real.logb 2 (K' / (3 * psiCConst))) =
        (K' / (3 * psiCConst))⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' harg_pos]
    rw [hinv] at hpow
    have hsplit : (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) =
        (2 : ℝ) ^ (-((k : ℝ) + 1 / 2)) * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; ring
    rw [hsplit]
    calc K' * ((2 : ℝ) ^ (-((k : ℝ) + 1 / 2)) *
            (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2))
        < K' * ((K' / (3 * psiCConst))⁻¹ *
            (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpow (by positivity)) hK'pos
      _ = 3 * (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) := by
          field_simp [hK'pos.ne', hCpos.ne']
  have hlt_min : K' * (2 : ℝ) ^ (10 * (k : ℝ) - 400 * (k : ℝ) ^ 2) <
      3 * min 1 (psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)) := by
    by_cases hle1 : 1 ≤ psiCConst * (2 : ℝ) ^ (11 * (k : ℝ) + 1 / 2 - 400 * (k : ℝ) ^ 2)
    · rwa [min_eq_left hle1, mul_one]
    · rwa [min_eq_right (le_of_not_ge hle1)]
  linarith

end PsiCMIAsymptotics

end Papers.arxiv_2406_06312

end
