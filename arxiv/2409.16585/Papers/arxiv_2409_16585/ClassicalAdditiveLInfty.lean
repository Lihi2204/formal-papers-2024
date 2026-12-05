module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16585.ClassicalAdditive

import PaperLib.Statistics.HighDimensional.MetricFano
import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Classical Additive Regression: `L^\infty` Minimax Risk (`\widetilde{R}_\infty`)

Asymptotic minimax risk bounds for the classical additive Gaussian regression model
`\widetilde{Y}_i = f(i / n) + w_i` with `w_i ~ N(0, \sigma_n^2)` over the bounded `\beta`-Hölder
class `\Sigma_h(\beta, L)` (`0 < h < 1`) in `L^\infty([0, 1])` under `\sigma_n^2 = O(n^{1 - \eta})`
(`0 < \eta`), formalizing the `\widetilde{R}_\infty` statement of
`\label{mimimax error for the classical additive noise model}` (`\label{eq:addtive:minimax:2}`,
`L184–193`, `L1792–1907`) of `arXiv:2409.16585`.

Reuses `additiveLpeEstimator`, `additiveNoiseCoord`, `hasSubgaussianMGF_additiveNoiseCoord`,
`iIndepFun_additiveNoiseCoord`, `integral_abs_additiveNoiseCoord_le`, `klDiv_additiveSampleMeasure`,
and `additiveMinimaxRiskLInf_ge_rpow_neg` from `Papers.arxiv_2409_16585.ClassicalAdditive`.

## Main declarations

* `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_bounds`: uniform constants `c, C > 0`
  depending only on `h_low, \beta, L, \eta` for all `\sigma_n^2 = O(n^{1 - \eta})` against the
  repaired rate `\max (n ^ (-\beta)) ((\sigma_n^2 \log n / n) ^ (\beta / (2\beta + 1)))`.
* `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_isTheta`: `=Θ[Filter.atTop]` asymptotic rate
  for `\widetilde{R}_\infty`.
* `Papers.arxiv_2409_16585.additiveMinimaxRiskLInf_nonvacuity_witness`: concrete non-vacuity
  witness at `h_low = 1 / 4`, `\beta = 3 / 2`, `L = 1`, `\eta = 1 / 2`, `\sigma_n = n ^ (1 / 8)`.

## Source correspondence & errata

`L184–193` and `L1792–1907` (`\label{eq:addtive:minimax:2}` in
`\label{mimimax error for the classical additive noise model}`) of `arXiv:2409.16585`
(`ex_article_ReviewPhase2.tex`).
Errata repaired (see `Counterexamples.lean`): (1) `h_low < 1` is required on `\Sigma_h(\beta, L)`;
(2) the small-`\sigma` rate in `\label{eq:addtive:minimax:2}` (`L190`) is `n ^ (-\beta)` rather
than `n ^ (-2\beta)`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_16585

/-! ### 1. Grid-Support Overlap and Score Variance Proxy Helpers -/
section ScoreHelpers

private lemma card_filter_gridPoint_sub_div_le {n : ℕ} {h x : ℝ} (hh : 0 < h)
    (hnh : 1 ≤ (n : ℝ) * h) :
    ((Finset.univ.filter fun i : Fin n ↦ |(gridPoint n i - x) / h| ≤ 1).card : ℝ) ≤
      3 * (n : ℝ) * h := by
  have hn_pos : (0 : ℝ) < n := by
    by_contra hn0; linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn0) hh.le]
  set S := Finset.univ.filter fun i : Fin n ↦ |(gridPoint n i - x) / h| ≤ 1
  let a : ℤ := Int.ceil ((n : ℝ) * x - (n : ℝ) * h - 1)
  let b : ℤ := Int.floor ((n : ℝ) * x + (n : ℝ) * h - 1)
  have hmem : ∀ i ∈ S, (i : ℤ) ∈ Finset.Icc a b := fun i hi ↦ by
    have hle := (Finset.mem_filter.mp hi).2
    rw [abs_div, abs_of_pos hh, div_le_one hh, gridPoint_apply, abs_le] at hle
    have h1 := mul_le_mul_of_nonneg_right (by linarith [hle.1] : -h + x ≤ ((i : ℕ) + 1 : ℝ) / n)
      hn_pos.le
    have h2 := mul_le_mul_of_nonneg_right (by linarith [hle.2] : ((i : ℕ) + 1 : ℝ) / n ≤ h + x)
      hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at h1 h2
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast (by linarith :
      (n : ℝ) * x - (n : ℝ) * h - 1 ≤ (i : ℕ))), Int.le_floor.mpr (by exact_mod_cast (by linarith :
      ((i : ℕ) : ℝ) ≤ (n : ℝ) * x + (n : ℝ) * h - 1))⟩
  have hcast_le : (S.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := Nat.cast_le.mpr <|
    Finset.card_le_card_of_injOn (fun i : Fin n ↦ (i : ℤ))
      (fun i hi ↦ by exact_mod_cast hmem i hi)
      fun i _ j _ hEq ↦ Fin.ext (Nat.cast_injective (Int.ofNat.inj hEq))
  rw [Int.card_Icc] at hcast_le
  have hmax : (((b + 1 - a).toNat : ℤ) : ℝ) ≤ max ((b : ℝ) + 1 - (a : ℝ)) 0 := by
    rcases le_total 0 (b + 1 - a) with h0 | h0
    · rw [Int.toNat_of_nonneg h0]; push_cast; exact le_max_left _ _
    · rw [Int.toNat_of_nonpos h0]; push_cast; exact le_max_right _ _
  have hreal_bound : (b : ℝ) + 1 - (a : ℝ) ≤ 3 * (n : ℝ) * h := by
    linarith [Int.floor_le ((n : ℝ) * x + (n : ℝ) * h - 1),
      Int.le_ceil ((n : ℝ) * x - (n : ℝ) * h - 1)]
  have hcast_eq : (((b + 1 - a).toNat : ℕ) : ℝ) = (((b + 1 - a).toNat : ℤ) : ℝ) := rfl
  linarith [max_le hreal_bound (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) * h)]

private lemma sum_equispacedRectScore_sq_le (k n : ℕ) {h : ℝ} (hh : 0 < h)
    (hnh : 1 ≤ (n : ℝ) * h) (x' : ℝ) (r : Fin (k + 1)) :
    ∑ i : Fin n, equispacedRectScore k n h x' i r ^ 2 ≤ 3 / 4 * ((n : ℝ) * h) := by
  set S := Finset.univ.filter fun i : Fin n ↦ |(gridPoint n i - x') / h| ≤ 1
  have hzero : ∀ i : Fin n, i ∉ S → equispacedRectScore k n h x' i r = 0 := fun i hi ↦ by
    have hgt : 1 < |(gridPoint n i - x') / h| := by
      by_contra hle; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
    have hnot : (lpeGridPoint n i - x') / h ∉ Icc (-1 : ℝ) 1 := fun hm ↦ by
      rw [← gridPoint_eq_lpeGridPoint] at hm; exact hgt.not_ge (abs_le.mpr hm)
    rw [equispacedRectScore_apply, rectKernel_apply, Set.indicator_of_notMem hnot, zero_mul]
  have hterm : ∀ i ∈ S, equispacedRectScore k n h x' i r ^ 2 ≤ 1 / 4 := fun i hi ↦ by
    have hle : |(lpeGridPoint n i - x') / h| ≤ 1 := by
      rw [← gridPoint_eq_lpeGridPoint]; exact (Finset.mem_filter.mp hi).2
    have hker : rectKernel ((lpeGridPoint n i - x') / h) = 1 / 2 := by
      rw [rectKernel_apply, Set.indicator_of_mem (abs_le.mp hle)]
    have hbas : |lpeBasisVec k ((lpeGridPoint n i - x') / h) r| ≤ 1 :=
      (abs_lpeBasisVec_le hle r).trans (div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _)
        (Nat.cast_nonneg _))
    rw [equispacedRectScore_apply, hker, mul_pow, ← sq_abs (lpeBasisVec k _ r)]
    have hsq : |lpeBasisVec k ((lpeGridPoint n i - x') / h) r| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (lpeBasisVec k ((lpeGridPoint n i - x') / h) r)]
    linarith
  have hsub : ∑ i : Fin n, equispacedRectScore k n h x' i r ^ 2 =
      ∑ i ∈ S, equispacedRectScore k n h x' i r ^ 2 := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by rw [hzero i hi, sq, mul_zero]
  rw [hsub]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (S.card : ℝ) * (1 / 4) ≤ (3 * (n : ℝ) * h) * (1 / 4) :=
        mul_le_mul_of_nonneg_right (card_filter_gridPoint_sub_div_le hh hnh) (by positivity)
    _ = 3 / 4 * ((n : ℝ) * h) := by ring

end ScoreHelpers

/-! ### 2. Single-Bump Fano `L^\infty` Lower Bound (`L1813–1837`) -/
section LInfLower

private lemma additiveMinimaxRiskLInf_ge_of_delta {h_low β L η : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (hδ_16 : (η / (32 * (2 * β + 1) * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1)) *
        (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)) ≤ 1 / 16)
    (hδ_bd : (η / (32 * (2 * β + 1) * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1)) *
        (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)) ≤
      ((1 - h_low) / bumpSup (basicBump β L)) ^ (1 / β))
    (hnδ : 1 ≤ (n : ℝ) *
      ((η / (32 * (2 * β + 1) * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1)) *
        (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))))
    (hlog_m : (η / (4 * (2 * β + 1))) * Real.log n ≤
      Real.log ((Nat.floor (1 /
        ((η / (32 * (2 * β + 1) * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1)) *
          (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)))) + 1 : ℕ) : ℝ)) :
    ENNReal.ofReal ((bumpCoreIntegral (basicBump β L) / 4) *
        ((η / (32 * (2 * β + 1) * bumpSup (basicBump β L) ^ 2)) ^ (1 / (2 * β + 1))) ^ β *
        (σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) ≤
      additiveMinimaxRiskLInf n σ h_low β L := by
  let φ : ℝ → ℝ := basicBump β L
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_basicBump hL
  have hsup_pos : 0 < bumpSup φ := bumpSup_pos hφ
  have hcore_pos : 0 < bumpCoreIntegral φ := bumpCoreIntegral_pos hφ
  let c₀ : ℝ := (η / (32 * (2 * β + 1) * bumpSup φ ^ 2)) ^ (1 / (2 * β + 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hη (by positivity)) _
  have hc₀_pow : c₀ ^ (2 * β + 1) = η / (32 * (2 * β + 1) * bumpSup φ ^ 2) := by
    dsimp only [c₀]
    rw [← Real.rpow_mul (div_pos hη (by positivity)).le, one_div_mul_cancel (by linarith),
      Real.rpow_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let δ : ℝ := c₀ * (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))
  have hδ_pos : 0 < δ :=
    mul_pos hc₀_pos (Real.rpow_pos_of_pos (div_pos (mul_pos (sq_pos_of_pos hσ) hlogn_pos) hn_pos) _)
  have hδ_pow : δ ^ (2 * β + 1) =
      (η / (32 * (2 * β + 1) * bumpSup φ ^ 2)) * (σ ^ 2 * Real.log n / (n : ℝ)) := by
    dsimp only [δ]
    rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg (by positivity) _), hc₀_pow,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  let m : ℕ := Nat.floor (1 / δ)
  have hinv_ge : 16 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
  have hm16 : 16 ≤ m := Nat.le_floor (by exact_mod_cast hinv_ge)
  have hmδ : (m : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_pos.le).trans_eq
      (one_div_mul_cancel hδ_pos.ne')
  have hsmall : δ ^ β * bumpSup φ ≤ 1 - h_low := by
    have hpow := Real.rpow_le_rpow hδ_pos.le hδ_bd hβ.le
    rw [← Real.rpow_mul (div_pos (sub_pos.mpr hh₁) hsup_pos).le,
      one_div_mul_cancel hβ.ne', Real.rpow_one] at hpow
    calc δ ^ β * bumpSup φ ≤ ((1 - h_low) / bumpSup φ) * bumpSup φ :=
          mul_le_mul_of_nonneg_right hpow hsup_pos.le
      _ = 1 - h_low := div_mul_cancel₀ _ hsup_pos.ne'
  let ν : Fin (m + 1) → ℝ → ℝ := Fin.cons (fun _ ↦ 1) (fun r ↦ singleBumpHypothesis β δ φ r)
  have hν_mem : ∀ k : Fin (m + 1), ν k ∈ boundedHolderClass h_low β L := fun k ↦ by
    cases k using Fin.cases with
    | zero => exact const_one_mem_boundedHolderClass hh₁.le hL.le
    | succ r => exact singleBumpHypothesis_mem_boundedHolderClass hφ hβ hδ_pos hsmall r
  let P : Fin (m + 1) → Measure (Fin n → ℝ) := fun k ↦ additiveSampleMeasure n σ (ν k)
  let θ : Fin (m + 1) → (Fin m → ℝ) := fun k ↦ coreAvgVec m δ (ν k)
  let α : ℝ := (2 * bumpCoreIntegral φ) * δ ^ β
  have hα_nn : 0 ≤ α := by positivity
  have hsep : ∀ j k : Fin (m + 1), j ≠ k → ENNReal.ofReal α ≤ ENNReal.ofReal (dist (θ j) (θ k)) :=
    fun j k hjk ↦ ENNReal.ofReal_le_ofReal
      (dist_coreAvgVec_singleBump_ge hφ hδ_pos (by simp [ν]) (fun r ↦ by simp [ν]) hjk)
  let β_kl : ℝ := (η / (16 * (2 * β + 1))) * Real.log n
  have hβ_nn : 0 ≤ β_kl := by positivity
  have hkl : ∀ k : Fin (m + 1),
      InformationTheory.klDiv (P k) (P 0) ≤ ENNReal.ofReal β_kl := fun k ↦ by
    cases k using Fin.cases with
    | zero => rw [InformationTheory.klDiv_self]; exact zero_le
    | succ r =>
      rw [show P r.succ = additiveSampleMeasure n σ (singleBumpHypothesis β δ φ r) from rfl,
        show P 0 = additiveSampleMeasure n σ (fun _ ↦ 1) from rfl,
        klDiv_additiveSampleMeasure hσ]
      refine ENNReal.ofReal_le_ofReal ?_
      set S := Finset.univ.filter fun i : Fin n ↦ |(gridPoint n i - bumpCenter δ r) / δ| ≤ 1
      have hterm_eq : ∀ i : Fin n,
          (singleBumpHypothesis β δ φ r (gridPoint n i) - 1) ^ 2 =
            rescaledBump β δ φ r (gridPoint n i) ^ 2 := fun i ↦ by
        rw [singleBumpHypothesis_apply]; ring
      have hzero_off : ∀ i : Fin n, i ∉ S → rescaledBump β δ φ r (gridPoint n i) ^ 2 = 0 :=
        fun i hi ↦ by
          have hgt : 1 < |(gridPoint n i - bumpCenter δ r) / δ| := by
            by_contra hle; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
          have hnot : (gridPoint n i - bumpCenter δ r) / δ ∉ Ioo (-1 / 2 : ℝ) (1 / 2) :=
            fun hm ↦ hgt.not_ge (abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩)
          rw [rescaledBump_apply, hφ.2.1 _ hnot, mul_zero, zero_pow two_ne_zero]
      have hterm_bd : ∀ i ∈ S, rescaledBump β δ φ r (gridPoint n i) ^ 2 ≤
          δ ^ (2 * β) * bumpSup φ ^ 2 := fun i _ ↦ by
        have h1 := pow_le_pow_left₀ (rescaledBump_nonneg hφ hδ_pos.le r _)
          (rescaledBump_le hφ hδ_pos.le r (gridPoint n i)) 2
        rwa [mul_pow, ← Real.rpow_natCast (δ ^ β) 2, ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat,
          mul_comm β 2] at h1
      have hsum_le : ∑ i : Fin n, (singleBumpHypothesis β δ φ r (gridPoint n i) - 1) ^ 2 ≤
          (3 * (n : ℝ) * δ) * (δ ^ (2 * β) * bumpSup φ ^ 2) := by
        simp_rw [hterm_eq]
        rw [← Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero_off i hi]
        exact (Finset.sum_le_sum hterm_bd).trans <| by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_filter_gridPoint_sub_div_le hδ_pos hnδ)
            (by positivity)
      calc (1 / (2 * σ ^ 2)) *
            ∑ i : Fin n, (singleBumpHypothesis β δ φ r (gridPoint n i) - 1) ^ 2
          ≤ (1 / (2 * σ ^ 2)) * ((3 * (n : ℝ) * δ) * (δ ^ (2 * β) * bumpSup φ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (3 / 2) * ((n : ℝ) / σ ^ 2) * δ ^ (2 * β + 1) * bumpSup φ ^ 2 := by
            rw [Real.rpow_add_one hδ_pos.ne']; ring
        _ = (3 / 2) * ((n : ℝ) / σ ^ 2) *
              ((η / (32 * (2 * β + 1) * bumpSup φ ^ 2)) * (σ ^ 2 * Real.log n / (n : ℝ))) *
              bumpSup φ ^ 2 := by rw [hδ_pow]
        _ = (3 * η / (64 * (2 * β + 1))) * Real.log n := by
            field_simp [hn_pos.ne', hsup_pos.ne', hσ.ne']; norm_num
        _ ≤ (η / (16 * (2 * β + 1))) * Real.log n := by
            refine mul_le_mul_of_nonneg_right ?_ hlogn_pos.le
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  have hlogmp1_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
  have hlog2_le : Real.log 2 / Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have h4_le : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 1)
    have hlog4 : 2 * Real.log 2 ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      exact h4 ▸ Real.log_le_log (by norm_num) h4_le
    exact (div_le_iff₀ hlogmp1_pos).mpr (by linarith)
  have hβ_le : β_kl / Real.log ((m + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
    have hβ_eq : β_kl = (1 / 4 : ℝ) * ((η / (4 * (2 * β + 1))) * Real.log n) := by
      dsimp only [β_kl]; field_simp; norm_num
    exact (div_le_iff₀ hlogmp1_pos).mpr (by rw [hβ_eq]; linarith [hlog_m])
  have hfrac_le : (β_kl + Real.log 2) / Real.log ((m + 1 : ℕ) : ℝ) ≤ 3 / 4 := by
    rw [add_div]; linarith
  have hrate_eq : α / 8 = (bumpCoreIntegral φ / 4) * c₀ ^ β *
      (σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
    dsimp only [α, δ]
    rw [Real.mul_rpow hc₀_pos.le (Real.rpow_nonneg (by positivity) _)]
    have hrpow : ((σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ β =
        (σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
    rw [hrpow]; ring
  rw [← hrate_eq, additiveMinimaxRiskLInf_def]
  refine le_iInf₂ fun νHat hν ↦ ?_
  let S := ⨆ f ∈ boundedHolderClass h_low β L, lInfRiskOnUnit (additiveSampleMeasure n σ f) νHat f
  let est : (Fin n → ℝ) → (Fin m → ℝ) := fun y ↦ coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x)))
  have hest : Measurable est := measurable_coreAvgVec_clamp m δ hν
  have hmeas_ρ : ∀ k : Fin (m + 1), Measurable fun y : Fin m → ℝ ↦
      ENNReal.ofReal (dist (θ k) y) := fun k ↦
    (continuous_const.dist continuous_id).measurable.ennreal_ofReal
  have hsymm : ∀ x y : Fin m → ℝ, ENNReal.ofReal (dist x y) = ENNReal.ofReal (dist y x) :=
    fun _ _ ↦ by rw [dist_comm]
  have htri : ∀ x y z : Fin m → ℝ,
      ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal (dist x y) + ENNReal.ofReal (dist y z) :=
    fun x y z ↦ (ENNReal.ofReal_le_ofReal (dist_triangle x y z)).trans_eq
      (ENNReal.ofReal_add dist_nonneg dist_nonneg)
  have hfano := fano_fin_anchor_det_max_erisk_ge (r := m + 1) (by omega) hsymm htri hmeas_ρ
    hα_nn hβ_nn hsep (P 0) hkl hest
  have hmin_ge : ENNReal.ofReal (α / 8) ≤
      ENNReal.ofReal ((α / 2) * max (1 - (β_kl + Real.log 2) / Real.log ((m + 1 : ℕ) : ℝ)) 0) :=
    ENNReal.ofReal_le_ofReal (by
      have hmax : (1 / 4 : ℝ) ≤ max (1 - (β_kl + Real.log 2) / Real.log ((m + 1 : ℕ) : ℝ)) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      calc α / 8 = (α / 2) * (1 / 4) := by ring
        _ ≤ (α / 2) * max (1 - (β_kl + Real.log 2) / Real.log ((m + 1 : ℕ) : ℝ)) 0 :=
            mul_le_mul_of_nonneg_left hmax (by positivity))
  have hsup_le : ⨆ k : Fin (m + 1), ∫⁻ y, ENNReal.ofReal (dist (θ k) (est y)) ∂(P k) ≤ S :=
    iSup_le fun k ↦ by
      have hνk_bd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ν k x ∧ ν k x ≤ 1 := fun x hx ↦
        ⟨hh₀.le.trans ((hν_mem k).2 x hx).1, ((hν_mem k).2 x hx).2⟩
      have hνk_meas : AEStronglyMeasurable (ν k) (volume.restrict (Icc (0 : ℝ) 1)) :=
        (hν_mem k).1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
      have hk_le : lInfRiskOnUnit (P k) νHat (ν k) ≤ S :=
        le_iSup₂ (f := fun f (_ : f ∈ boundedHolderClass h_low β L) ↦
          lInfRiskOnUnit (additiveSampleMeasure n σ f) νHat f) (ν k) (hν_mem k)
      calc ∫⁻ y, ENNReal.ofReal (dist (θ k) (est y)) ∂(P k)
          = ∫⁻ y, ENNReal.ofReal (dist (est y) (θ k)) ∂(P k) :=
              lintegral_congr fun y ↦ by rw [dist_comm]
        _ ≤ ∫⁻ y, eLpNorm (fun x ↦ νHat y x - ν k x) ⊤ (volume.restrict (Icc (0 : ℝ) 1))
              ∂(P k) :=
              lintegral_mono fun y ↦ dist_coreAvgVec_clamp_le_eLpNorm hδ_pos hmδ hν
                hνk_meas hνk_bd y
        _ = lInfRiskOnUnit (P k) νHat (ν k) := (lInfRiskOnUnit_def (P k) νHat (ν k)).symm
        _ ≤ S := hk_le
  exact hmin_ge.trans (hfano.trans hsup_le)

private lemma eventually_const_mul_rpow_neg_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in Filter.atTop, a * (n : ℝ) ^ (-b) ≤ 1 := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-b)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (inv_pos.mpr ha))] with n hn
  calc a * (n : ℝ) ^ (-b) ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left hn.le ha.le
    _ = 1 := mul_inv_cancel₀ ha.ne'

private lemma eventually_log_le_mul_rpow {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ≤ ε * (n : ℝ) ^ η := by
  have h1 := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop hη).bound hε)
  filter_upwards [h1, eventually_ge_atTop 1] with n hn_bd hn1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  simpa only [Real.norm_of_nonneg (Real.log_natCast_nonneg n),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] using hn_bd

private lemma additiveMinimaxRiskLInf_ge_of_rpow_bound {h_low β L η : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η) :
    ∃ c > 0, ∀ C_σ : ℝ, 0 < C_σ → ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ σ : ℝ,
      σ ^ 2 ≤ C_σ * (n : ℝ) ^ (1 - η) →
      ENNReal.ofReal (c * max ((n : ℝ) ^ (-β))
          ((σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)))) ≤
        additiveMinimaxRiskLInf n σ h_low β L := by
  obtain ⟨c₁, hc₁, hlb₁⟩ := additiveMinimaxRiskLInf_ge_rpow_neg hh₁ hβ hL
  let φ : ℝ → ℝ := basicBump β L
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_basicBump hL
  have hsup_pos : 0 < bumpSup φ := bumpSup_pos hφ
  have hcore_pos : 0 < bumpCoreIntegral φ := bumpCoreIntegral_pos hφ
  let c₀ : ℝ := (η / (32 * (2 * β + 1) * bumpSup φ ^ 2)) ^ (1 / (2 * β + 1))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (div_pos hη (by positivity)) _
  let c_noise : ℝ := (bumpCoreIntegral φ / 4) * c₀ ^ β
  have hc_noise_pos : 0 < c_noise := by positivity
  let c : ℝ := min c₁ (min c_noise (c₁ * c₀ ^ β))
  have hc_pos : 0 < c := lt_min hc₁ (lt_min hc_noise_pos (by positivity))
  refine ⟨c, hc_pos, fun C_σ hC_σ ↦ ?_⟩
  let c_star : ℝ := min (1 / 16) (((1 - h_low) / bumpSup φ) ^ (1 / β))
  have hc_star_pos : 0 < c_star :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hh₁) hsup_pos) _)
  have hlim_η : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall_δ : 0 < (c_star / c₀) ^ (2 * β + 1) / C_σ := by positivity
  have hev_δ : ∀ᶠ n : ℕ in atTop, Real.log n / (n : ℝ) ^ η < (c_star / c₀) ^ (2 * β + 1) / C_σ := by
    filter_upwards [hlim_η.eventually (gt_mem_nhds hsmall_δ), eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg n)
      (Real.rpow_nonneg hn_pos.le _))] using hn
  have hev_log : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) := by
    simpa only [one_mul] using eventually_log_le_mul_rpow (half_pos hη) zero_lt_one
  let K_m : ℝ := c₀ * C_σ ^ (1 / (2 * β + 1))
  have hK_m_pos : 0 < K_m := mul_pos hc₀_pos (Real.rpow_pos_of_pos hC_σ _)
  have hev_m : ∀ᶠ n : ℕ in atTop, K_m ≤ (n : ℝ) ^ (η / (4 * (2 * β + 1))) := by
    have hlim_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (η / (4 * (2 * β + 1)))) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact hlim_top.eventually (eventually_ge_atTop K_m)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hev_δ.and (hev_log.and (hev_m.and (eventually_ge_atTop 2))))
  refine ⟨N₁, (hN₁ N₁ le_rfl).2.2.2, fun n hn σ hσ_bd ↦ ?_⟩
  obtain ⟨hδ_lim, hlog_le, hm_lim, hn2⟩ := hN₁ n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h1 : ENNReal.ofReal (c * (n : ℝ) ^ (-β)) ≤ additiveMinimaxRiskLInf n σ h_low β L :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hn_pos.le _))).trans (hlb₁ n hn1 σ)
  let B_n : ℝ := (σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))
  have h2 : ENNReal.ofReal (c * B_n) ≤ additiveMinimaxRiskLInf n σ h_low β L := by
    let δ : ℝ := c₀ * (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))
    by_cases h_small : (n : ℝ) * δ < 1
    · have hδ_lt : (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)) ≤ (c₀ * (n : ℝ))⁻¹ := by
        have h1' : δ ≤ (n : ℝ)⁻¹ := by
          rw [← one_div]; exact (le_div_iff₀' hn_pos).mpr h_small.le
        calc (σ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))
            = c₀⁻¹ * δ := by dsimp only [δ]; field_simp [hc₀_pos.ne']
          _ ≤ c₀⁻¹ * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hc₀_pos.le)
          _ = (c₀ * (n : ℝ))⁻¹ := (mul_inv _ _).symm.trans (by rw [mul_comm])
      have hBn_le : B_n ≤ c₀ ^ (-β) * (n : ℝ) ^ (-β) := by
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hδ_lt hβ.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div,
          Real.inv_rpow (by positivity), Real.mul_rpow hc₀_pos.le hn_pos.le, mul_inv,
          ← Real.rpow_neg hc₀_pos.le, ← Real.rpow_neg hn_pos.le] at hr
        exact hr
      calc ENNReal.ofReal (c * B_n)
          ≤ ENNReal.ofReal ((c₁ * c₀ ^ β) * (c₀ ^ (-β) * (n : ℝ) ^ (-β))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
              hBn_le (Real.rpow_nonneg (by positivity) _) (by positivity))
        _ = ENNReal.ofReal (c₁ * (n : ℝ) ^ (-β)) := by
            congr 1; rw [Real.rpow_neg hc₀_pos.le]
            field_simp [(Real.rpow_pos_of_pos hc₀_pos _).ne']
        _ ≤ additiveMinimaxRiskLInf n σ h_low β L := hlb₁ n hn1 σ
    · have hnδ : 1 ≤ (n : ℝ) * δ := not_lt.mp h_small
      have hσ_ne : σ ≠ 0 := fun h0 ↦ by
        subst h0
        have h0' : (0 : ℝ) ^ (1 / (2 * β + 1)) = 0 := Real.zero_rpow (by positivity)
        simp only [δ, sq, mul_zero, zero_mul, zero_div] at hnδ
        rw [h0', mul_zero, mul_zero] at hnδ
        linarith
      have hσ_sq_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ_ne
      have hσ_pos : 0 < |σ| := abs_pos.mpr hσ_ne
      have hrate_le_bd : σ ^ 2 * Real.log n / (n : ℝ) ≤ (c_star / c₀) ^ (2 * β + 1) := by
        calc σ ^ 2 * Real.log n / (n : ℝ)
            ≤ (C_σ * (n : ℝ) ^ (1 - η)) * Real.log n / (n : ℝ) := by gcongr
          _ = C_σ * (Real.log n / (n : ℝ) ^ η) := by
              rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
          _ ≤ C_σ * ((c_star / c₀) ^ (2 * β + 1) / C_σ) :=
              mul_le_mul_of_nonneg_left hδ_lim.le hC_σ.le
          _ = (c_star / c₀) ^ (2 * β + 1) := mul_div_cancel₀ _ hC_σ.ne'
      have hδ_le_star : δ ≤ c_star := by
        have h1' :=
          Real.rpow_le_rpow (by positivity) hrate_le_bd (by positivity : 0 ≤ 1 / (2 * β + 1))
        rw [← Real.rpow_mul (div_pos hc_star_pos hc₀_pos).le, mul_one_div_cancel (by linarith),
          Real.rpow_one] at h1'
        calc δ ≤ c₀ * (c_star / c₀) := mul_le_mul_of_nonneg_left h1' hc₀_pos.le
          _ = c_star := mul_div_cancel₀ _ hc₀_pos.ne'
      have hδ_16 : δ ≤ 1 / 16 := hδ_le_star.trans (min_le_left _ _)
      have hδ_bd : δ ≤ ((1 - h_low) / bumpSup φ) ^ (1 / β) := hδ_le_star.trans (min_le_right _ _)
      have hδ_upper : δ ≤ K_m * (n : ℝ) ^ (-(η / (2 * (2 * β + 1)))) := by
        have hdiv_le : σ ^ 2 * Real.log n / (n : ℝ) ≤ C_σ * (n : ℝ) ^ (-(η / 2)) := calc
          σ ^ 2 * Real.log n / (n : ℝ) ≤ C_σ * (Real.log n / (n : ℝ) ^ η) := by
            have h1' : σ ^ 2 * Real.log n / (n : ℝ) ≤
                (C_σ * (n : ℝ) ^ (1 - η)) * Real.log n / (n : ℝ) := by gcongr
            refine h1'.trans_eq ?_
            rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
          _ ≤ C_σ * ((n : ℝ) ^ (η / 2) / (n : ℝ) ^ η) := by gcongr
          _ = C_σ * (n : ℝ) ^ (-(η / 2)) := by
              rw [← Real.rpow_sub hn_pos, show η / 2 - η = -(η / 2) by ring]
        have hr := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ 1 / (2 * β + 1))
        have hexp : -(η / 2) * (1 / (2 * β + 1)) = -(η / (2 * (2 * β + 1))) := by
          field_simp
        rw [Real.mul_rpow hC_σ.le (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, hexp] at hr
        calc δ ≤ c₀ * (C_σ ^ (1 / (2 * β + 1)) * (n : ℝ) ^ (-(η / (2 * (2 * β + 1))))) :=
              mul_le_mul_of_nonneg_left hr hc₀_pos.le
          _ = K_m * (n : ℝ) ^ (-(η / (2 * (2 * β + 1)))) := by ring
      have hm_ge_pow : (n : ℝ) ^ (η / (4 * (2 * β + 1))) ≤
          ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by
        have hlt : 1 / δ < ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by
          push_cast; exact Nat.lt_floor_add_one (1 / δ)
        have hδ_pos : 0 < δ :=
          mul_pos hc₀_pos (Real.rpow_pos_of_pos (div_pos (mul_pos hσ_sq_pos hlogn_pos) hn_pos) _)
        have h1_div : (n : ℝ) ^ (η / (4 * (2 * β + 1))) ≤ 1 / δ := by
          have hpow1 : (n : ℝ) ^ (η / (4 * (2 * β + 1))) * (n : ℝ) ^ (η / (4 * (2 * β + 1))) =
              (n : ℝ) ^ (η / (2 * (2 * β + 1))) := by
            rw [← Real.rpow_add hn_pos]; congr 1; field_simp; ring
          have hinv1 : K_m⁻¹ * (n : ℝ) ^ (η / (2 * (2 * β + 1))) ≤ 1 / δ := by
            calc K_m⁻¹ * (n : ℝ) ^ (η / (2 * (2 * β + 1)))
                = (K_m * (n : ℝ) ^ (-(η / (2 * (2 * β + 1)))))⁻¹ := by
                  rw [Real.rpow_neg hn_pos.le, mul_inv K_m, inv_inv]
              _ ≤ δ⁻¹ := inv_anti₀ hδ_pos hδ_upper
              _ = 1 / δ := (one_div δ).symm
          calc (n : ℝ) ^ (η / (4 * (2 * β + 1)))
              = (n : ℝ) ^ (η / (4 * (2 * β + 1))) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) ^ (η / (4 * (2 * β + 1))) *
                  (K_m⁻¹ * (n : ℝ) ^ (η / (4 * (2 * β + 1)))) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
                exact (le_inv_mul_iff₀ hK_m_pos).mpr (by linarith [mul_one K_m])
            _ = K_m⁻¹ * ((n : ℝ) ^ (η / (4 * (2 * β + 1))) *
                  (n : ℝ) ^ (η / (4 * (2 * β + 1)))) := by ring
            _ = K_m⁻¹ * (n : ℝ) ^ (η / (2 * (2 * β + 1))) := by rw [hpow1]
            _ ≤ 1 / δ := hinv1
        exact h1_div.trans hlt.le
      have hlog_m : (η / (4 * (2 * β + 1))) * Real.log n ≤
          Real.log ((Nat.floor (1 / δ) + 1 : ℕ) : ℝ) := by
        have h1' := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hm_ge_pow
        rwa [Real.log_rpow hn_pos] at h1'
      have h_abs_eq : |σ| ^ 2 = σ ^ 2 := sq_abs σ
      have hge_abs := additiveMinimaxRiskLInf_ge_of_delta hh₀ hh₁ hβ hL hη hn2 hσ_pos
        (by simpa only [h_abs_eq] using hδ_16) (by simpa only [h_abs_eq] using hδ_bd)
        (by simpa only [h_abs_eq] using hnδ) (by simpa only [h_abs_eq] using hlog_m)
      rw [h_abs_eq, ← additiveMinimaxRiskLInf_eq_abs] at hge_abs
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hge_abs
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (Real.rpow_nonneg (by positivity) _)
  rw [mul_max_of_nonneg _ _ hc_pos.le]
  dsimp only [B_n] at h2
  rcases le_total (c * (n : ℝ) ^ (-β))
      (c * (σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) with hle | hle
  · rw [max_eq_right hle]; exact h2
  · rw [max_eq_left hle]; exact h1

end LInfLower

/-! ### 3. Discretized Local Polynomial `L^\infty` Upper Bound (`L1839–1907`) -/
section LInfUpper

private lemma lInfRiskOnUnit_additiveLpeEstimator_le {β L : ℝ} (hβ : 0 < β)
    {n M : ℕ} (hn : 2 ≤ n) (hM : 1 ≤ M) {σ h : ℝ} (hh₀ : 0 < h) (hh₁ : h ≤ 1 / 2)
    (hnh : lpeMinEffectiveSample (Real.holderOrder β) ≤ (n : ℝ) * h) (hnh1 : 1 ≤ (n : ℝ) * h)
    {f : ℝ → ℝ} (hf : f ∈ holderClass β L) :
    lInfRiskOnUnit (additiveSampleMeasure n σ f)
        (additiveLpeEstimator (Real.holderOrder β) n h) f ≤
      ENNReal.ofReal ((lpeWeightBound (Real.holderOrder β) * max L 1 /
          ((Real.holderOrder β).factorial : ℝ)) * h ^ β +
        ((lpeEigenLower (Real.holderOrder β))⁻¹ * Real.sqrt ((Real.holderOrder β : ℝ) + 1) *
            Real.sqrt (3 / 2)) * |σ| *
          Real.sqrt (Real.log (2 * ((Real.holderOrder β : ℝ) + 1) * (4 * n + 2 * M + 10)) /
            ((n : ℝ) * h)) +
        (lpeEigenLower (Real.holderOrder β))⁻¹ * |σ| / ((M : ℝ) * h ^ 2)) := by
  set k : ℕ := Real.holderOrder β
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnh_pos : 0 < (n : ℝ) * h := by positivity
  have hlam_pos : 0 < lpeEigenLower k := lpeEigenLower_pos k
  let C_bias : ℝ := lpeWeightBound k * max L 1 / (k.factorial : ℝ)
  have hC_bias_nn : 0 ≤ C_bias :=
    div_nonneg (mul_nonneg (lpeWeightBound_pos k).le (le_trans zero_le_one (le_max_right L 1)))
      (Nat.cast_nonneg _)
  obtain ⟨T, _, hT_ne, hT_card, hT_approx⟩ :=
    exists_finset_equispacedRectScore_approx k (n := n) (M := M) hM hh₀
  let J : Finset (ℝ × Fin (k + 1)) := T ×ˢ Finset.univ
  have hJne : J.Nonempty := hT_ne.product Finset.univ_nonempty
  let P := additiveSampleMeasure n σ f
  let X : ℝ × Fin (k + 1) → (Fin n → ℝ) → ℝ :=
    fun p y ↦ ∑ i : Fin n, additiveNoiseCoord n f i y * equispacedRectScore k n h p.1 i p.2
  let c_sg : ℝ≥0 := NNReal.mk (3 / 4 * ((n : ℝ) * h) * σ ^ 2) (by positivity)
  have hX_sg : ∀ p ∈ J, HasSubgaussianMGF (X p) c_sg P := fun p _ ↦ by
    have hind : iIndepFun (fun i y ↦ equispacedRectScore k n h p.1 i p.2 *
        additiveNoiseCoord n f i y) P :=
      (iIndepFun_additiveNoiseCoord n σ f).comp
        (fun i t ↦ equispacedRectScore k n h p.1 i p.2 * t)
        (fun _ ↦ measurable_const.mul measurable_id)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind
      (c := fun i ↦ NNReal.mk (equispacedRectScore k n h p.1 i p.2 ^ 2) (sq_nonneg _) *
        NNReal.mk (σ ^ 2) (sq_nonneg _))
      (s := Finset.univ) fun i _ ↦ (hasSubgaussianMGF_additiveNoiseCoord n σ f i).const_mul _
    have hsum_congr : HasSubgaussianMGF (X p)
        (∑ i : Fin n, NNReal.mk (equispacedRectScore k n h p.1 i p.2 ^ 2) (sq_nonneg _) *
          NNReal.mk (σ ^ 2) (sq_nonneg _)) P :=
      hsum.congr (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    refine hsum_congr.mono (NNReal.coe_le_coe.mp ?_)
    have hcoe : ((∑ i : Fin n, NNReal.mk (equispacedRectScore k n h p.1 i p.2 ^ 2) (sq_nonneg _) *
        NNReal.mk (σ ^ 2) (sq_nonneg _) : ℝ≥0) : ℝ) =
        (∑ i : Fin n, equispacedRectScore k n h p.1 i p.2 ^ 2) * σ ^ 2 := by
      push_cast; rw [Finset.sum_mul]
    rw [hcoe]
    exact mul_le_mul_of_nonneg_right (sum_equispacedRectScore_sq_le k n hh₀ hnh1 p.1 p.2)
      (sq_nonneg σ)
  let Z : (Fin n → ℝ) → ℝ := fun y ↦ J.sup' hJne (fun p ↦ |X p y|)
  let Sabs : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, |additiveNoiseCoord n f i y|
  let a₂ : ℝ := (lpeEigenLower k)⁻¹ / ((n : ℝ) * h) * Real.sqrt ((k : ℝ) + 1)
  let a₃ : ℝ := (lpeEigenLower k)⁻¹ / ((n : ℝ) * h) * (1 / ((M : ℝ) * h))
  let g : (Fin n → ℝ) → ℝ := fun y ↦ C_bias * h ^ β + a₂ * Z y + a₃ * Sabs y
  have hZ_int : Integrable Z P := integrable_sup'_abs_of_hasSubgaussianMGF hJne hX_sg
  have hSabs_int : Integrable Sabs P := integrable_finsetSum Finset.univ fun i _ ↦
    (hasSubgaussianMGF_additiveNoiseCoord n σ f i).integrable.abs
  have hg_int : Integrable g P :=
    ((integrable_const _).add (hZ_int.const_mul a₂)).add (hSabs_int.const_mul a₃)
  have hg_nn : ∀ y : Fin n → ℝ, 0 ≤ g y := fun y ↦ by
    obtain ⟨p₀, hp₀⟩ := hJne
    have hZ_nn : 0 ≤ Z y := (abs_nonneg _).trans (Finset.le_sup' (fun p ↦ |X p y|) hp₀)
    have hS_nn : 0 ≤ Sabs y := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have ha₂_nn : 0 ≤ a₂ := by dsimp [a₂]; positivity
    have ha₃_nn : 0 ≤ a₃ := by dsimp [a₃]; positivity
    exact add_nonneg (add_nonneg (mul_nonneg hC_bias_nn (Real.rpow_nonneg hh₀.le _))
      (mul_nonneg ha₂_nn hZ_nn)) (mul_nonneg ha₃_nn hS_nn)
  have hf' : Real.IsBetaHolderOn β L 0 1 f := mem_holderClass_iff.mp hf
  have hpt_bound : ∀ y : Fin n → ℝ,
      eLpNorm (fun x ↦ additiveLpeEstimator k n h y x - f x) ⊤
        (volume.restrict (Icc (0 : ℝ) 1)) ≤ ENNReal.ofReal (g y) := fun y ↦ by
    have hfa := hf'.contDiffOn.continuousOn.aestronglyMeasurable (μ := volume) measurableSet_Icc
    have hye : AEStronglyMeasurable (fun x ↦ additiveLpeEstimator k n h y x - f x)
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      ((measurable_additiveLpeEstimator k n h).comp
        measurable_prodMk_left).aestronglyMeasurable.sub hfa
    rw [eLpNorm_exponent_top hye]
    refine eLpNormEssSup_le_of_ae_eNorm_bound
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
    have hbias_x : |∑ i : Fin n, f (gridPoint n i) * equispacedRectWeight k n h x i - f x| ≤
        C_bias * h ^ β := by
      have h1 := abs_sum_mul_equispacedRectWeight_sub_le_of_isBetaHolderOn hβ hf' hn1 hh₀ hh₁ hnh hx
      have heq : ∑ i : Fin n, f (gridPoint n i) * equispacedRectWeight k n h x i =
          ∑ i : Fin n, f (lpeGridPoint n i) * equispacedRectWeight k n h x i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [gridPoint_eq_lpeGridPoint]
      rw [heq]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh₀.le _))
      have hL_nn : 0 ≤ L := hf'.nonneg_const zero_lt_one
      have hwb_nn : 0 ≤ lpeWeightBound k := (lpeWeightBound_pos k).le
      dsimp only [C_bias]; gcongr; exact le_max_left L 1
    have hdiff_id : additiveLpeEstimator k n h y x - f x =
        (∑ i : Fin n, additiveNoiseCoord n f i y * equispacedRectWeight k n h x i) +
          (∑ i : Fin n, f (gridPoint n i) * equispacedRectWeight k n h x i - f x) := by
      have hsum : ∑ i : Fin n, (additiveNoiseCoord n f i y * equispacedRectWeight k n h x i +
          f (gridPoint n i) * equispacedRectWeight k n h x i) =
          ∑ i : Fin n, y i * equispacedRectWeight k n h x i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [additiveNoiseCoord_apply]; ring
      rw [additiveLpeEstimator_apply, localPolynomialEstimator_apply, ← hsum,
        Finset.sum_add_distrib]
      ring
    obtain ⟨x', hx', _, hscore_x⟩ := hT_approx x hx
    have hwt_le := abs_sum_mul_equispacedRectWeight_le_norm_sum_equispacedRectScore hn1 hh₀
      hh₁ hnh hx (fun i ↦ additiveNoiseCoord n f i y)
    have hnorm_split :
        ‖∑ i : Fin n, additiveNoiseCoord n f i y • equispacedRectScore k n h x i‖ ≤
          ‖∑ i : Fin n, additiveNoiseCoord n f i y • equispacedRectScore k n h x' i‖ +
            (1 / ((M : ℝ) * h)) * Sabs y := by
      have heq : (∑ i : Fin n, additiveNoiseCoord n f i y • equispacedRectScore k n h x i) =
          (∑ i : Fin n, additiveNoiseCoord n f i y • equispacedRectScore k n h x' i) +
            ∑ i : Fin n, additiveNoiseCoord n f i y •
              (equispacedRectScore k n h x i - equispacedRectScore k n h x' i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, add_sub_cancel]
      have htail_norm :
          ‖∑ i : Fin n, additiveNoiseCoord n f i y •
            (equispacedRectScore k n h x i - equispacedRectScore k n h x' i)‖ ≤
            (1 / ((M : ℝ) * h)) * Sabs y := by
        refine (norm_sum_le _ _).trans ?_
        dsimp [Sabs]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm (1 / ((M : ℝ) * h))]
        exact mul_le_mul_of_nonneg_left (hscore_x i) (abs_nonneg _)
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add le_rfl htail_norm)
    let v : EuclideanSpace ℝ (Fin (k + 1)) :=
      ∑ i : Fin n, additiveNoiseCoord n f i y • equispacedRectScore k n h x' i
    have hv_norm : ‖v‖ ≤ Real.sqrt ((k : ℝ) + 1) * Z y := by
      have hcoord : ∀ r : Fin (k + 1), |v r| ≤ Z y := fun r ↦ by
        have hv_r : v r = X (x', r) y := by
          dsimp only [v, X]; simp [smul_eq_mul]
        rw [hv_r]
        exact Finset.le_sup' (fun p ↦ |X p y|) (Finset.mem_product.mpr ⟨hx', Finset.mem_univ r⟩)
      have hsq_le : ‖v‖ ^ 2 ≤ ((k : ℝ) + 1) * Z y ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc ∑ r : Fin (k + 1), v r ^ 2
            ≤ ∑ _ : Fin (k + 1), Z y ^ 2 := Finset.sum_le_sum fun r _ ↦ by
              rw [← sq_abs (v r)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord r) 2
          _ = ((k : ℝ) + 1) * Z y ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hZ_nn : 0 ≤ Z y := (abs_nonneg _).trans (hcoord 0)
      have hrt := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (by positivity), Real.sqrt_sq hZ_nn] at hrt
    have hstoch : |∑ i : Fin n, additiveNoiseCoord n f i y * equispacedRectWeight k n h x i| ≤
        a₂ * Z y + a₃ * Sabs y := by
      refine hwt_le.trans ((mul_le_mul_of_nonneg_left (hnorm_split.trans
        (add_le_add hv_norm le_rfl)) (by positivity)).trans_eq ?_)
      dsimp only [a₂, a₃]; ring
    rw [hdiff_id]
    exact (abs_add_le _ _).trans (by linarith)
  have hrisk := lInfRiskOnUnit_le_of_integrable hg_int (ae_of_all _ hg_nn) (ae_of_all _ hpt_bound)
  have hZ_exp := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hJne hX_sg
  have hSabs_exp : ∫ y, Sabs y ∂P ≤ (n : ℝ) * |σ| := by
    rw [show ∫ y, Sabs y ∂P = ∑ i : Fin n, ∫ y, |additiveNoiseCoord n f i y| ∂P from
      integral_finsetSum Finset.univ fun i _ ↦
        (hasSubgaussianMGF_additiveNoiseCoord n σ f i).integrable.abs]
    calc ∑ i : Fin n, ∫ y, |additiveNoiseCoord n f i y| ∂P
        ≤ ∑ _ : Fin n, |σ| := Finset.sum_le_sum fun i _ ↦ integral_abs_additiveNoiseCoord_le n σ f i
      _ = (n : ℝ) * |σ| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlin : ∫ y, g y ∂P = C_bias * h ^ β + a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P := by
    have haZ := hZ_int.const_mul a₂
    have haS := hSabs_int.const_mul a₃
    have h1 := (integrable_const (C_bias * h ^ β)).add haZ
    calc ∫ y, (C_bias * h ^ β + a₂ * Z y + a₃ * Sabs y) ∂P
        = (∫ y, (C_bias * h ^ β + a₂ * Z y) ∂P) + ∫ y, a₃ * Sabs y ∂P :=
            integral_add h1 haS
      _ = (∫ _ : Fin n → ℝ, C_bias * h ^ β ∂P) + (∫ y, a₂ * Z y ∂P) +
            (∫ y, a₃ * Sabs y ∂P) := by rw [integral_add (integrable_const _) haZ]
      _ = C_bias * h ^ β + a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
              integral_const_mul]
  have hcard_le : (2 : ℝ) * (J.card : ℝ) ≤
      2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10) := by
    have hJ : (J.card : ℝ) = (T.card : ℝ) * ((k : ℝ) + 1) := by
      simp only [J, Finset.card_product, Finset.card_univ, Fintype.card_fin]; push_cast; ring
    have hT : (T.card : ℝ) ≤ 4 * (n : ℝ) + 2 * (M : ℝ) + 10 := by exact_mod_cast hT_card
    rw [hJ]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
  have hJ_pos : (0 : ℝ) < 2 * (J.card : ℝ) := by
    have : 1 ≤ J.card := hJne.card_pos
    exact_mod_cast (by omega : 0 < 2 * J.card)
  have hlog_card : Real.log (2 * (J.card : ℝ)) ≤
      Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) :=
    Real.log_le_log hJ_pos hcard_le
  have hZ_bd : Real.sqrt (2 * (c_sg : ℝ) * Real.log (2 * (J.card : ℝ))) ≤
      Real.sqrt (3 / 2) * (Real.sqrt ((n : ℝ) * h) * |σ| *
        Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)))) := by
    have hlog_nn : 0 ≤ Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) :=
      Real.log_nonneg (by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn,
        show (1 : ℝ) ≤ M by exact_mod_cast hM])
    have hprod_eq :
        2 * (c_sg : ℝ) * Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) =
          (3 / 2) * (((n : ℝ) * h) * (σ ^ 2 *
            Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)))) := by
      change 2 * (3 / 4 * ((n : ℝ) * h) * σ ^ 2) * _ = _
      ring
    calc Real.sqrt (2 * (c_sg : ℝ) * Real.log (2 * (J.card : ℝ)))
        ≤ Real.sqrt (2 * (c_sg : ℝ) *
            Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10))) := by gcongr
      _ = Real.sqrt (3 / 2) * Real.sqrt (((n : ℝ) * h) * (σ ^ 2 *
            Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)))) := by
            rw [hprod_eq, Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (3 / 2) * (Real.sqrt ((n : ℝ) * h) * (|σ| *
            Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10))))) := by
            rw [Real.sqrt_mul hnh_pos.le, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs]
      _ = Real.sqrt (3 / 2) * (Real.sqrt ((n : ℝ) * h) * |σ| *
            Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)))) := by ring
  have ha₂_eq : a₂ * (Real.sqrt (3 / 2) * (Real.sqrt ((n : ℝ) * h) * |σ| *
      Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10))))) =
      ((lpeEigenLower k)⁻¹ * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (3 / 2)) * |σ| *
        Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) /
          ((n : ℝ) * h)) := by
    have hlog_nn : 0 ≤ Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) :=
      Real.log_nonneg (by nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn,
        show (1 : ℝ) ≤ M by exact_mod_cast hM])
    rw [Real.sqrt_div hlog_nn]
    dsimp only [a₂]
    field_simp [hnh_pos.ne', (Real.sqrt_pos.mpr hnh_pos).ne']
    rw [Real.sq_sqrt hnh_pos.le]
  have ha₃_eq : a₃ * ((n : ℝ) * |σ|) = (lpeEigenLower k)⁻¹ * |σ| / ((M : ℝ) * h ^ 2) := by
    dsimp only [a₃]; field_simp [hn_pos.ne', hh₀.ne', hM_pos.ne']
  have ha₂_nn : 0 ≤ a₂ := by dsimp [a₂]; positivity
  have ha₃_nn : 0 ≤ a₃ := by dsimp [a₃]; positivity
  have hg_exp : ∫ y, g y ∂P ≤ C_bias * h ^ β +
      ((lpeEigenLower k)⁻¹ * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (3 / 2)) * |σ| *
        Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10)) /
          ((n : ℝ) * h)) +
      (lpeEigenLower k)⁻¹ * |σ| / ((M : ℝ) * h ^ 2) := by
    rw [hlin]
    calc C_bias * h ^ β + a₂ * ∫ y, Z y ∂P + a₃ * ∫ y, Sabs y ∂P
        ≤ C_bias * h ^ β + a₂ * (Real.sqrt (3 / 2) * (Real.sqrt ((n : ℝ) * h) * |σ| *
            Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * (M : ℝ) + 10))))) +
            a₃ * ((n : ℝ) * |σ|) := by
          gcongr; exact hZ_exp.trans hZ_bd
      _ = _ := by rw [ha₂_eq, ha₃_eq]
  exact hrisk.trans (ENNReal.ofReal_le_ofReal hg_exp)

private lemma additiveMinimaxRiskLInf_le_of_rpow_bound {h_low β L η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) :
    ∃ C > 0, ∀ C_σ : ℝ, 0 < C_σ → ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n → ∀ σ : ℝ,
      σ ^ 2 ≤ C_σ * (n : ℝ) ^ (1 - η) →
      additiveMinimaxRiskLInf n σ h_low β L ≤
        ENNReal.ofReal (C * max ((n : ℝ) ^ (-β))
          ((σ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)))) := by
  set k : ℕ := Real.holderOrder β
  set c_lpe : ℝ := max 1 (lpeMinEffectiveSample k)
  have hc_pos : 0 < c_lpe := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let p : ℕ := Nat.ceil β + 4
  have hp4 : 4 ≤ p := Nat.le_add_left 4 _
  have hβ_le_p : β + 4 ≤ (p : ℝ) := by
    have : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    dsimp [p]; push_cast; linarith
  let C_bias : ℝ := lpeWeightBound k * max L 1 / (k.factorial : ℝ)
  let C_log : ℝ := Real.log (32 * ((k : ℝ) + 1)) / Real.log 2 + (p : ℝ)
  let C_var : ℝ := (lpeEigenLower k)⁻¹ * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (3 / 2)
  let C_rem : ℝ := (lpeEigenLower k)⁻¹
  have hC_var_nn : 0 ≤ C_var := mul_nonneg (mul_nonneg (inv_nonneg.mpr (lpeEigenLower_pos k).le)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hC_rem_nn : 0 ≤ C_rem := inv_nonneg.mpr (lpeEigenLower_pos k).le
  have hC_log_pos : 0 < C_log := by
    have h1 : (1 : ℝ) ≤ 32 * ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) ≤ k by exact_mod_cast Nat.zero_le k]
    have h2 : 0 ≤ Real.log (32 * ((k : ℝ) + 1)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg h1) (Real.log_pos one_lt_two).le
    dsimp only [C_log]
    linarith [show (0 : ℝ) < p by exact_mod_cast (by omega : 0 < p)]
  let C : ℝ := C_bias * c_lpe ^ β + C_var * Real.sqrt (C_log / c_lpe) + 1
  have hC_pos : 0 < C := by
    have hCb : 0 < C_bias := div_pos (mul_pos (lpeWeightBound_pos k)
      (lt_of_lt_of_le zero_lt_one (le_max_right L 1)))
      (Nat.cast_pos.mpr (Nat.factorial_pos k))
    have hCv : 0 ≤ C_var := mul_nonneg (mul_nonneg (inv_nonneg.mpr (lpeEigenLower_pos k).le)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hCb.le (Real.rpow_nonneg hc_pos.le _))
      (mul_nonneg hCv (Real.sqrt_nonneg _))) zero_lt_one
  refine ⟨C, hC_pos, fun C_σ hC_σ ↦ ?_⟩
  have hlim_η : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ η) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsmall_h : 0 < (1 / (2 * c_lpe)) ^ (2 * β + 1) / C_σ := by positivity
  have hev_h : ∀ᶠ n : ℕ in atTop,
      Real.log n / (n : ℝ) ^ η ≤ (1 / (2 * c_lpe)) ^ (2 * β + 1) / C_σ := by
    filter_upwards [hlim_η.eventually (gt_mem_nhds hsmall_h)] with n hn
    exact hn.le
  let N_lpe : ℕ := max 2 (Nat.ceil (2 * c_lpe))
  have hev_rem1 := eventually_const_mul_rpow_neg_le_one
    (mul_pos (inv_pos.mpr (lpeEigenLower_pos k)) (Real.sqrt_pos.mpr hC_σ))
    (by norm_num : (0 : ℝ) < 3 / 2)
  have hev_rem2 := eventually_const_mul_rpow_neg_le_one
    (div_pos (inv_pos.mpr (lpeEigenLower_pos k)) (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)))
    (by norm_num : (0 : ℝ) < 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_h.and (hev_rem1.and (hev_rem2.and
    (eventually_ge_atTop N_lpe))))
  refine ⟨N₁, (le_max_left 2 _).trans (hN₁ N₁ le_rfl).2.2.2, fun n hn σ hσ_bd ↦ ?_⟩
  obtain ⟨hh_lim, hrem1, hrem2, hn_lpe⟩ := hN₁ n hn
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn_lpe
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hlog_card_le :
      Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * ((n ^ p : ℕ) : ℝ) + 10)) ≤
        C_log * Real.log n := by
    have hn_le_np : (n : ℝ) ≤ ((n ^ p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega : p ≠ 0) n
    have h1_le_np : (1 : ℝ) ≤ ((n ^ p : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow p n hn1
    have h_inner : 2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * ((n ^ p : ℕ) : ℝ) + 10) ≤
        32 * ((k : ℝ) + 1) * (n : ℝ) ^ p := by
      have hpow : ((n ^ p : ℕ) : ℝ) = (n : ℝ) ^ p := by push_cast; rfl
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
    have hlog_le := Real.log_le_log (by positivity) h_inner
    conv_rhs at hlog_le => rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hdiv : Real.log (32 * ((k : ℝ) + 1)) ≤
        (Real.log (32 * ((k : ℝ) + 1)) / Real.log 2) * Real.log n := by
      have h32 : (1 : ℝ) ≤ 32 * ((k : ℝ) + 1) := by
        linarith [show (0 : ℝ) ≤ k by exact_mod_cast Nat.zero_le k]
      calc Real.log (32 * ((k : ℝ) + 1))
          = (Real.log (32 * ((k : ℝ) + 1)) / Real.log 2) * Real.log 2 :=
              (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm
        _ ≤ (Real.log (32 * ((k : ℝ) + 1)) / Real.log 2) * Real.log n :=
              mul_le_mul_of_nonneg_left hlog2_le
                (div_nonneg (Real.log_nonneg h32) (Real.log_pos one_lt_two).le)
    calc Real.log (2 * ((k : ℝ) + 1) * (4 * (n : ℝ) + 2 * ((n ^ p : ℕ) : ℝ) + 10))
        ≤ Real.log (32 * ((k : ℝ) + 1)) + (p : ℝ) * Real.log n := hlog_le
      _ ≤ (Real.log (32 * ((k : ℝ) + 1)) / Real.log 2) * Real.log n + (p : ℝ) * Real.log n :=
          add_le_add hdiv le_rfl
      _ = C_log * Real.log n := by dsimp only [C_log]; ring
  let σ_star : ℝ := (n : ℝ) ^ (-β) / Real.sqrt (Real.log n)
  have hσ_star_pos : 0 < σ_star :=
    div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.sqrt_pos.mpr hlogn_pos)
  have hσ_star_sq_eq : σ_star ^ 2 * Real.log n / (n : ℝ) = (n : ℝ) ^ (-(2 * β + 1)) := by
    dsimp only [σ_star]
    rw [div_pow, Real.sq_sqrt hlogn_pos.le, div_mul_cancel₀ _ hlogn_pos.ne',
      ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
      div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hσ_star_rate : (σ_star ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) = (n : ℝ) ^ (-β) := by
    have hexp : -(2 * β + 1) * (β / (2 * β + 1)) = -β := by
      field_simp [(by linarith : 2 * β + 1 ≠ 0)]
    rw [hσ_star_sq_eq, ← Real.rpow_mul hn_pos.le, hexp]
  have h_large_sigma : ∀ {τ : ℝ}, σ_star ≤ τ →
      (τ ^ 2 * Real.log n / (n : ℝ) ≤ (1 / (2 * c_lpe)) ^ (2 * β + 1)) →
      (C_rem * τ / (((n ^ p : ℕ) : ℝ) *
        (c_lpe * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2) ≤ (n : ℝ) ^ (-β)) →
      additiveMinimaxRiskLInf n τ h_low β L ≤
        ENNReal.ofReal (C * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
    fun {τ} hτ hτ_h hτ_rem ↦ by
      have hτ_pos : 0 < τ := hσ_star_pos.trans_le hτ
      let h : ℝ := c_lpe * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))
      have hh_pos : 0 < h := mul_pos hc_pos (Real.rpow_pos_of_pos
        (div_pos (mul_pos (sq_pos_of_pos hτ_pos) hlogn_pos) hn_pos) _)
      have hh₁ : h ≤ 1 / 2 := by
        have hpow := Real.rpow_le_rpow (by positivity) hτ_h (by positivity : 0 ≤ 1 / (2 * β + 1))
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith),
          Real.rpow_one] at hpow
        calc h ≤ c_lpe * (1 / (2 * c_lpe)) := mul_le_mul_of_nonneg_left hpow hc_pos.le
          _ = 1 / 2 := by field_simp [hc_pos.ne']
      have hc_le_nh : c_lpe ≤ (n : ℝ) * h := by
        have hτ_sq : (n : ℝ) ^ (-(2 * β + 1)) ≤ τ ^ 2 * Real.log n / (n : ℝ) := by
          have h1' : σ_star ^ 2 * Real.log n / (n : ℝ) ≤ τ ^ 2 * Real.log n / (n : ℝ) := by
            have := pow_le_pow_left₀ hσ_star_pos.le hτ 2; gcongr
          exact hσ_star_sq_eq ▸ h1'
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hτ_sq
          (by positivity : 0 ≤ 1 / (2 * β + 1))
        rw [← Real.rpow_mul hn_pos.le, neg_mul, mul_one_div_cancel (by linarith : 2 * β + 1 ≠ 0),
          Real.rpow_neg_one] at hrpow
        calc c_lpe = (n : ℝ) * (c_lpe * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow hc_pos.le) hn_pos.le
      have hnh1 : 1 ≤ (n : ℝ) * h := (le_max_left 1 _).trans hc_le_nh
      have hnh : lpeMinEffectiveSample k ≤ (n : ℝ) * h := (le_max_right 1 _).trans hc_le_nh
      have hBn_ge : (n : ℝ) ^ (-β) ≤ (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
        have := pow_le_pow_left₀ hσ_star_pos.le hτ 2
        have h1' : σ_star ^ 2 * Real.log n / (n : ℝ) ≤ τ ^ 2 * Real.log n / (n : ℝ) := by gcongr
        have hr := Real.rpow_le_rpow (by positivity) h1' (by positivity : 0 ≤ β / (2 * β + 1))
        rwa [hσ_star_rate] at hr
      have h_est_all : ∀ f ∈ boundedHolderClass h_low β L,
          lInfRiskOnUnit (additiveSampleMeasure n τ f) (additiveLpeEstimator k n h) f ≤
            ENNReal.ofReal (C * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
        fun f hf ↦ by
          have hf_h := boundedHolderClass_subset_holderClass h_low β L hf
          have h_est := lInfRiskOnUnit_additiveLpeEstimator_le (L := L) hβ hn2
            (Nat.one_le_pow p n hn1) (σ := τ) hh_pos hh₁ hnh hnh1 hf_h
          refine h_est.trans (ENNReal.ofReal_le_ofReal ?_)
          rw [abs_of_pos hτ_pos]
          have hbias_term : C_bias * h ^ β =
              (C_bias * c_lpe ^ β) * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
            dsimp only [h]
            rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity), one_div_mul_eq_div]; ring
          have hvar_term : C_var * τ *
              Real.sqrt (Real.log (2 * ((k : ℝ) + 1) * (4 * n + 2 * (n ^ p : ℕ) + 10)) /
                ((n : ℝ) * h)) ≤
              (C_var * Real.sqrt (C_log / c_lpe)) *
                (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
            have hbase : 0 < τ ^ 2 * Real.log n / (n : ℝ) :=
              div_pos (mul_pos (sq_pos_of_pos hτ_pos) hlogn_pos) hn_pos
            have hlog_rt : Real.sqrt (Real.log (2 * ((k : ℝ) + 1) *
                  (4 * n + 2 * (n ^ p : ℕ) + 10)) / ((n : ℝ) * h)) ≤
                Real.sqrt (C_log * Real.log n / ((n : ℝ) * h)) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_card_le (by positivity))
            have hvar_eq : τ * Real.sqrt (C_log * Real.log n / ((n : ℝ) * h)) =
                Real.sqrt (C_log / c_lpe) *
                  (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
              have hsub : (1 : ℝ) - 1 / (2 * β + 1) = 2 * β / (2 * β + 1) := by
                field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
              have hprod : τ ^ 2 * (C_log * Real.log n / ((n : ℝ) * h)) =
                  (C_log / c_lpe) * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
                calc τ ^ 2 * (C_log * Real.log n / ((n : ℝ) * h))
                    = (C_log / c_lpe) * ((τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 : ℝ) *
                        ((τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)))⁻¹) := by
                          dsimp only [h]; rw [Real.rpow_one]; ring
                  _ = (C_log / c_lpe) * ((τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 : ℝ) *
                        (τ ^ 2 * Real.log n / (n : ℝ)) ^ (-(1 / (2 * β + 1)))) := by
                          rw [Real.rpow_neg hbase.le]
                  _ = (C_log / c_lpe) * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (1 - 1 / (2 * β + 1)) := by
                          rw [← Real.rpow_add hbase, sub_eq_add_neg]
                  _ = (C_log / c_lpe) * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
                          rw [hsub]
              have hsqrt_pow : Real.sqrt ((τ ^ 2 * Real.log n / (n : ℝ)) ^ (2 * β / (2 * β + 1))) =
                  (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le]; congr 1; ring
              calc τ * Real.sqrt (C_log * Real.log n / ((n : ℝ) * h))
                  = Real.sqrt (τ ^ 2) * Real.sqrt (C_log * Real.log n / ((n : ℝ) * h)) := by
                      rw [Real.sqrt_sq hτ_pos.le]
                _ = Real.sqrt (τ ^ 2 * (C_log * Real.log n / ((n : ℝ) * h))) :=
                      (Real.sqrt_mul (sq_nonneg τ) _).symm
                _ = Real.sqrt (C_log / c_lpe) *
                      Real.sqrt ((τ ^ 2 * Real.log n / (n : ℝ)) ^ (2 * β / (2 * β + 1))) := by
                      rw [hprod, Real.sqrt_mul (div_pos hC_log_pos hc_pos).le]
                _ = Real.sqrt (C_log / c_lpe) *
                      (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by rw [hsqrt_pow]
            calc C_var * τ * Real.sqrt (Real.log (2 * ((k : ℝ) + 1) *
                    (4 * n + 2 * (n ^ p : ℕ) + 10)) / ((n : ℝ) * h))
                ≤ C_var * (τ * Real.sqrt (C_log * Real.log n / ((n : ℝ) * h))) := by
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hlog_rt hτ_pos.le) hC_var_nn
              _ = (C_var * Real.sqrt (C_log / c_lpe)) *
                    (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
                    rw [hvar_eq]; dsimp only [C_var]; ring
          have hrem_term : C_rem * τ / (((n ^ p : ℕ) : ℝ) * h ^ 2) ≤
              1 * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
            rw [one_mul]; exact hτ_rem.trans hBn_ge
          calc C_bias * h ^ β + C_var * τ * Real.sqrt (Real.log (2 * ((k : ℝ) + 1) *
                  (4 * n + 2 * (n ^ p : ℕ) + 10)) / ((n : ℝ) * h)) +
                  C_rem * τ / (((n ^ p : ℕ) : ℝ) * h ^ 2)
              ≤ (C_bias * c_lpe ^ β) * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) +
                  (C_var * Real.sqrt (C_log / c_lpe)) *
                    (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) +
                  1 * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) :=
                    add_le_add (add_le_add hbias_term.le hvar_term) hrem_term
            _ = C * (τ ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)) := by
                  dsimp only [C]; ring
      exact (additiveMinimaxRiskLInf_def n τ h_low β L).symm ▸
        iInf₂_le_of_le (additiveLpeEstimator k n h) (measurable_additiveLpeEstimator k n h)
          (iSup₂_le h_est_all)
  rw [additiveMinimaxRiskLInf_eq_abs]
  by_cases hσ_ge : σ_star ≤ |σ|
  · have h_h_bd : |σ| ^ 2 * Real.log n / (n : ℝ) ≤ (1 / (2 * c_lpe)) ^ (2 * β + 1) := by
      calc |σ| ^ 2 * Real.log n / (n : ℝ)
          = σ ^ 2 * Real.log n / (n : ℝ) := by rw [sq_abs]
        _ ≤ (C_σ * (n : ℝ) ^ (1 - η)) * Real.log n / (n : ℝ) := by gcongr
        _ = C_σ * (Real.log n / (n : ℝ) ^ η) := by
            rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
        _ ≤ C_σ * ((1 / (2 * c_lpe)) ^ (2 * β + 1) / C_σ) :=
            mul_le_mul_of_nonneg_left hh_lim hC_σ.le
        _ = (1 / (2 * c_lpe)) ^ (2 * β + 1) := mul_div_cancel₀ _ hC_σ.ne'
    have h_rem_bd : C_rem * |σ| / (((n ^ p : ℕ) : ℝ) *
        (c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2) ≤ (n : ℝ) ^ (-β) := by
      have h_nh_ge : (1 : ℝ) ≤ (n : ℝ) *
          (c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) := by
        have h1' : (n : ℝ) ^ (-(2 * β + 1)) ≤ |σ| ^ 2 * Real.log n / (n : ℝ) := by
          have := pow_le_pow_left₀ hσ_star_pos.le hσ_ge 2
          exact hσ_star_sq_eq ▸ (by gcongr : σ_star ^ 2 * Real.log n / (n : ℝ) ≤ _)
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) h1'
          (by positivity : 0 ≤ 1 / (2 * β + 1))
        rw [← Real.rpow_mul hn_pos.le, neg_mul, mul_one_div_cancel (by linarith : 2 * β + 1 ≠ 0),
          Real.rpow_neg_one] at hr
        calc (1 : ℝ) ≤ c_lpe := le_max_left _ _
          _ = (n : ℝ) * (c_lpe * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hc_pos.le) hn_pos.le
      have hh_ge_inv : (n : ℝ)⁻¹ ≤ c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)) :=
        (inv_le_iff_one_le_mul₀ hn_pos).mpr (h_nh_ge.trans_eq (mul_comm _ _))
      have h_abs_le : |σ| ≤ Real.sqrt C_σ * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        have h1_le : (n : ℝ) ^ (1 - η) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
        rw [Real.rpow_one] at h1_le
        have hsq_le : |σ| ^ 2 ≤ C_σ * (n : ℝ) := by
          rw [sq_abs]; exact hσ_bd.trans (mul_le_mul_of_nonneg_left h1_le hC_σ.le)
        have hrt := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq (abs_nonneg σ), Real.sqrt_mul hC_σ.le, Real.sqrt_eq_rpow (n : ℝ)] at hrt
        exact hrt
      have h_inv_h2 : ((c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2)⁻¹ ≤
          (n : ℝ) ^ (2 : ℝ) := by
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hn_pos.le) hh_ge_inv 2
        rw [inv_pow] at hsq
        have hinv := inv_anti₀ (by positivity) hsq
        rwa [inv_inv, ← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat] at hinv
      have h_np_eq : (((n ^ p : ℕ) : ℝ))⁻¹ = (n : ℝ) ^ (-(p : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_neg hn_pos.le]
      have h_prod_bd : C_rem * |σ| * (((n ^ p : ℕ) : ℝ)⁻¹ *
            ((c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2)⁻¹) ≤
          C_rem * (Real.sqrt C_σ * (n : ℝ) ^ (1 / 2 : ℝ)) *
            ((n : ℝ) ^ (-(p : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := by
        rw [h_np_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h_abs_le hC_rem_nn)
          (mul_le_mul_of_nonneg_left h_inv_h2 (Real.rpow_nonneg hn_pos.le _))
          (by positivity) (mul_nonneg hC_rem_nn (by positivity))
      calc C_rem * |σ| / (((n ^ p : ℕ) : ℝ) *
              (c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2)
          = C_rem * |σ| * (((n ^ p : ℕ) : ℝ)⁻¹ *
              ((c_lpe * (|σ| ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
        _ ≤ C_rem * (Real.sqrt C_σ * (n : ℝ) ^ (1 / 2 : ℝ)) *
              ((n : ℝ) ^ (-(p : ℝ)) * (n : ℝ) ^ (2 : ℝ)) := h_prod_bd
        _ = (C_rem * Real.sqrt C_σ) *
              ((n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (-(p : ℝ)) * (n : ℝ) ^ (2 : ℝ))) := by ring
        _ = (C_rem * Real.sqrt C_σ) * (n : ℝ) ^ (5 / 2 - (p : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 2; ring
        _ ≤ (C_rem * Real.sqrt C_σ) * (n : ℝ) ^ (-β - 3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
              (by linarith)) (mul_nonneg hC_rem_nn (Real.sqrt_nonneg _))
        _ = (C_rem * Real.sqrt C_σ * (n : ℝ) ^ (-(3 / 2 : ℝ))) * (n : ℝ) ^ (-β) := by
            rw [show (-β - 3 / 2 : ℝ) = -(3 / 2 : ℝ) + (-β) by ring, Real.rpow_add hn_pos]; ring
        _ ≤ 1 * (n : ℝ) ^ (-β) := mul_le_mul_of_nonneg_right hrem1 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-β) := one_mul _
    refine (h_large_sigma hσ_ge h_h_bd h_rem_bd).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le
  · have hσ_lt : |σ| ≤ σ_star := (not_le.mp hσ_ge).le
    have h_h_bd : σ_star ^ 2 * Real.log n / (n : ℝ) ≤ (1 / (2 * c_lpe)) ^ (2 * β + 1) := by
      have hn_ge_2c : 2 * c_lpe ≤ (n : ℝ) :=
        (Nat.le_ceil (2 * c_lpe)).trans (by exact_mod_cast (le_max_right 2 _).trans hn_lpe)
      have h1' : (n : ℝ)⁻¹ ≤ 1 / (2 * c_lpe) := by
        rw [one_div]; exact inv_anti₀ (by positivity) hn_ge_2c
      have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le) h1' (by positivity : 0 ≤ 2 * β + 1)
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le, neg_one_mul] at hpow
      exact hσ_star_sq_eq.symm ▸ hpow
    have h_rem_bd : C_rem * σ_star / (((n ^ p : ℕ) : ℝ) *
        (c_lpe * (σ_star ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2) ≤
        (n : ℝ) ^ (-β) := by
      have hh_eq : c_lpe * (σ_star ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1)) =
          c_lpe * (n : ℝ)⁻¹ := by
        rw [hσ_star_sq_eq, ← Real.rpow_mul hn_pos.le, neg_mul,
          mul_one_div_cancel (by linarith : 2 * β + 1 ≠ 0), Real.rpow_neg_one]
      have hh_ge_inv : (n : ℝ)⁻¹ ≤ c_lpe * (n : ℝ)⁻¹ :=
        le_mul_of_one_le_left (inv_nonneg.mpr hn_pos.le) (le_max_left 1 _)
      have h_inv_h2 : ((c_lpe * (n : ℝ)⁻¹) ^ 2)⁻¹ ≤ (n : ℝ) ^ (2 : ℝ) := by
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hn_pos.le) hh_ge_inv 2
        rw [inv_pow] at hsq
        have hinv := inv_anti₀ (by positivity) hsq
        rwa [inv_inv, ← Real.rpow_natCast (n : ℝ) 2, Nat.cast_ofNat] at hinv
      have h_np_le : (((n ^ p : ℕ) : ℝ))⁻¹ ≤ (n : ℝ) ^ (-4 : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by linarith [show (4 : ℝ) ≤ p by exact_mod_cast hp4])
      have hσ_star_le : σ_star ≤ (n : ℝ) ^ (-β) / Real.sqrt (Real.log 2) := by
        dsimp only [σ_star]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _)
          (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)) (Real.sqrt_le_sqrt hlog2_le)
      calc C_rem * σ_star / (((n ^ p : ℕ) : ℝ) *
              (c_lpe * (σ_star ^ 2 * Real.log n / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ 2)
          = C_rem * σ_star * (((n ^ p : ℕ) : ℝ)⁻¹ * ((c_lpe * (n : ℝ)⁻¹) ^ 2)⁻¹) := by
            rw [hh_eq, div_eq_mul_inv, mul_inv]
        _ ≤ C_rem * ((n : ℝ) ^ (-β) / Real.sqrt (Real.log 2)) *
              ((n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (2 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hσ_star_le hC_rem_nn)
              (mul_le_mul h_np_le h_inv_h2 (by positivity) (Real.rpow_nonneg hn_pos.le _))
              (by positivity) (mul_nonneg hC_rem_nn (by positivity))
        _ = (C_rem / Real.sqrt (Real.log 2)) * (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-β) := by
            rw [← Real.rpow_add hn_pos, show (-4 + 2 : ℝ) = -2 by ring]; ring
        _ ≤ 1 * (n : ℝ) ^ (-β) := mul_le_mul_of_nonneg_right hrem2 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-β) := one_mul _
    have hmono := additiveMinimaxRiskLInf_mono (n := n) (h_low := h_low) (β := β) (L := L)
      (abs_nonneg σ) hσ_lt
    have h_at := h_large_sigma le_rfl h_h_bd h_rem_bd
    rw [hσ_star_rate] at h_at
    exact hmono.trans (h_at.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le)))

end LInfUpper

/-! ### 4. Main `L^\infty` Minimax Theorems and Non-Vacuity Witness (`L184–193`) -/
section MainTheorems

/-- **Classical additive `L^\infty` minimax risk bounds**: for `0 < h_low < 1`, `0 < β`,
`0 < L`, and `0 < η`, there exist constants `c, C > 0` depending only on `h_low, β, L, η` such
that for every noise sequence `σ : ℕ → ℝ` satisfying `σ_n^2 = O(n^{1 - η})`, eventually as
`n → ∞`,
`c * max (n ^ (-β)) ((σ n ^ 2 * Real.log n / n) ^ (β / (2 * β + 1))) ≤
  (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
C * max (n ^ (-β)) ((σ n ^ 2 * Real.log n / n) ^ (β / (2 * β + 1)))`. -/
theorem additiveMinimaxRiskLInf_bounds {h_low β L η : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η) :
    ∃ c > 0, ∃ C > 0, ∀ (σ : ℕ → ℝ),
      ((fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) →
      ∀ᶠ (n : ℕ) in Filter.atTop,
        c * max ((n : ℝ) ^ (-β))
            ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) ≤
          (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal ∧
        (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal ≤
          C * max ((n : ℝ) ^ (-β))
            ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) := by
  obtain ⟨c, hc, hlb⟩ := additiveMinimaxRiskLInf_ge_of_rpow_bound hh₀ hh₁ hβ hL hη
  obtain ⟨C, hC, hub⟩ := additiveMinimaxRiskLInf_le_of_rpow_bound (h_low := h_low) (L := L) hβ hη
  refine ⟨c, hc, C, hC, fun σ hσ ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hbd⟩ := hσ.exists_pos
  obtain ⟨N_lo, _, h_lo⟩ := hlb C₀ hC₀_pos
  obtain ⟨N_hi, _, h_hi⟩ := hub C₀ hC₀_pos
  filter_upwards [hbd.bound, eventually_ge_atTop (max N_lo N_hi)] with n hn_bd hn_ge
  have hn_lo : N_lo ≤ n := (le_max_left _ _).trans hn_ge
  have hn_hi : N_hi ≤ n := (le_max_right _ _).trans hn_ge
  have hσ_le : σ n ^ 2 ≤ C₀ * (n : ℝ) ^ (1 - η) := by
    rwa [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn_bd
  have hne_top : additiveMinimaxRiskLInf n (σ n) h_low β L ≠ ⊤ :=
    ((additiveMinimaxRiskLInf_le_one n (σ n) hh₀.le).trans_lt ENNReal.one_lt_top).ne
  have hrate_nn : 0 ≤ max ((n : ℝ) ^ (-β))
      ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
    le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  refine ⟨?_, ?_⟩
  · exact (ENNReal.toReal_ofReal (mul_nonneg hc.le hrate_nn)).symm.trans_le
      (ENNReal.toReal_mono hne_top (h_lo n hn_lo (σ n) hσ_le))
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_hi n hn_hi (σ n) hσ_le)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hrate_nn))

/-- **Asymptotic `Θ` rate for classical additive `L^\infty` minimax risk**: when
`σ_n^2 = O(n^{1 - η})` (`0 < η`),
`(additiveMinimaxRiskLInf n (σ n) h_low β L).toReal =Θ[atTop]
  max (n ^ (-β)) ((σ n ^ 2 * Real.log n / n) ^ (β / (2 * β + 1)))`. -/
theorem additiveMinimaxRiskLInf_isTheta {h_low β L η : ℝ}
    (hh₀ : 0 < h_low) (hh₁ : h_low < 1) (hβ : 0 < β) (hL : 0 < L) (hη : 0 < η)
    {σ : ℕ → ℝ}
    (hσ : (fun n : ℕ ↦ σ n ^ 2) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - η))) :
    (fun n : ℕ ↦ (additiveMinimaxRiskLInf n (σ n) h_low β L).toReal) =Θ[Filter.atTop]
      (fun n : ℕ ↦ max ((n : ℝ) ^ (-β))
        ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1)))) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := additiveMinimaxRiskLInf_bounds hh₀ hh₁ hβ hL hη
  have hev := hbd σ hσ
  refine ⟨IsBigOWith.isBigO (c := C) (IsBigOWith.of_bound ?_),
      IsBigOWith.isBigO (c := c⁻¹) (IsBigOWith.of_bound ?_)⟩
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn _
    have hrate_nn : 0 ≤ max ((n : ℝ) ^ (-β))
        ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
      le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrate_nn]
    exact hn.2
  · filter_upwards [hev, eventually_ge_atTop 1] with n hn _
    have hrate_nn : 0 ≤ max ((n : ℝ) ^ (-β))
        ((σ n ^ 2 * Real.log n / (n : ℝ)) ^ (β / (2 * β + 1))) :=
      le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Real.norm_of_nonneg hrate_nn, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (le_inv_mul_iff₀ hc).mpr (by linarith [hn.1])

/-- Concrete intended-domain non-vacuity witness for `R̃_∞` at `h_low = 1 / 4`, `β = 3 / 2`,
`L = 1`, `η = 1 / 2`, and `σ n = (n : ℝ) ^ (1 / 8 : ℝ)`: exhibits a non-constant element of
`boundedHolderClass (1 / 4) (3 / 2) 1`, verifies `σ_n^2 = O(n^{1 - η})`, establishes positivity of
the repaired rate for all `n ≥ 1`, and instantiates `additiveMinimaxRiskLInf_bounds` and
`additiveMinimaxRiskLInf_isTheta`. -/
theorem additiveMinimaxRiskLInf_nonvacuity_witness :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (linearHolderWitness ∈ boundedHolderClass (1 / 4) (3 / 2) 1 ∧
        linearHolderWitness 0 ≠ linearHolderWitness 1) ∧
      ((fun n : ℕ ↦ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 < max ((n : ℝ) ^ (-(3 / 2 : ℝ)))
          ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * Real.log n / (n : ℝ)) ^
            ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) ∧
      (∃ c > 0, ∃ C > 0, ∀ᶠ (n : ℕ) in Filter.atTop,
        c * max ((n : ℝ) ^ (-(3 / 2 : ℝ)))
            ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * Real.log n / (n : ℝ)) ^
              ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))) ≤
          (additiveMinimaxRiskLInf n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal ∧
        (additiveMinimaxRiskLInf n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal ≤
          C * max ((n : ℝ) ^ (-(3 / 2 : ℝ)))
            ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * Real.log n / (n : ℝ)) ^
              ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1)))) ∧
      ((fun n : ℕ ↦
          (additiveMinimaxRiskLInf n ((n : ℝ) ^ (1 / 8 : ℝ)) (1 / 4) (3 / 2) 1).toReal)
        =Θ[Filter.atTop]
        (fun n : ℕ ↦ max ((n : ℝ) ^ (-(3 / 2 : ℝ)))
          ((((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 * Real.log n / (n : ℝ)) ^
            ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) + 1))))) := by
  have hh₀ : (0 : ℝ) < 1 / 4 := by norm_num
  have hh₁ : (1 / 4 : ℝ) < 1 := by norm_num
  have hβ : (0 : ℝ) < 3 / 2 := by norm_num
  have hL : (0 : ℝ) < 1 := by norm_num
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hη₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let σ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 8 : ℝ)
  have hσ : (fun n : ℕ ↦ σ₀ n ^ 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    refine IsBigOWith.isBigO (c := 1)
      (IsBigOWith.of_bound (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul,
      ← Real.rpow_natCast (σ₀ n) 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  obtain ⟨c, hc, C, hC, hbd⟩ := additiveMinimaxRiskLInf_bounds hh₀ hh₁ hβ hL hη
  have hbd' := hbd σ₀ hσ
  have hth := additiveMinimaxRiskLInf_isTheta hh₀ hh₁ hβ hL hη hσ
  refine ⟨hh₀, hh₁, hβ, hL, hη, hη₁, linearHolderWitness_mem_boundedHolderClass, hσ,
    fun n hn ↦ ?_, ⟨c, hc, C, hC, hbd'⟩, hth⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (le_max_left _ _)

end MainTheorems

end Papers.arxiv_2409_16585

end
