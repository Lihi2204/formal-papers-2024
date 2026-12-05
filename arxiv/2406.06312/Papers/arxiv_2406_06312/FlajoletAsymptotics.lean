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

public import Papers.arxiv_2406_06312.FlajoletPeriodic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flajolet's Asymptotic Expansion and Error Bounds for the Morris Counter

Formalization of Flajolet's finite-`m` expectation asymptotics for both the
`0`-started (`flajoletMean`) and `1`-started (`morrisMean`) infinite-state Morris approximate
counters in Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy
and Mutual Information* (`EntropyPaper.tex`, `arXiv:2406.06312`).

Combining the exponential-moment identity `E[2^{C_m}] = m + 1` with Jensen's inequality yields
`flajoletMean m ≤ log₂ (m + 1)`. Decomposing the de-Poissonization remainder `flajoletPhi m` into
three nonnegative series bounded via dyadic Laplace integrals proves `0 ≤ flajoletPhi m ≤ 8 / m`
for all `1 ≤ m` and `|flajoletPhi m| ≤ 1` for all `2 ≤ m`, establishing Theorem 4 (`thm:morris`)
for `2 ≤ m` (`thm_morris`) and for the `1`-started counter for `3 ≤ m` (`thm_morris_startOne`),
together with exact counterexamples at the degenerate small-`m` boundary points `m = 1` and `m = 2`.

## Main declarations

* `Papers.arxiv_2406_06312.flajoletMean_le_logb_succ`: `flajoletMean m ≤ Real.logb 2 (m + 1)`.
* `Papers.arxiv_2406_06312.morrisMean_three`: exact value `morrisMean 3 = 139 / 64`.
* `Papers.arxiv_2406_06312.flajoletPhi`, `Papers.arxiv_2406_06312.flajoletPhi_eq_add`,
  `Papers.arxiv_2406_06312.flajoletPhi_nonneg`,
  `Papers.arxiv_2406_06312.abs_flajoletPhi_le_one`,
  `Papers.arxiv_2406_06312.abs_flajoletPhi_le_div`: de-Poissonization error `φ(m)` and its
  positivity, unit bound (`2 ≤ m`), and `8 / m` decay (`1 ≤ m`).
* `Papers.arxiv_2406_06312.thm_morris`: Theorem 4 (`thm:morris`) for `flajoletMean` (`2 ≤ m`).
* `Papers.arxiv_2406_06312.morrisPhi`, `Papers.arxiv_2406_06312.abs_morrisPhi_le_div`,
  `Papers.arxiv_2406_06312.thm_morris_startOne`: Theorem 4 (`thm:morris`) for the
  `1`-started counter `morrisMean` (`3 ≤ m`).
* `Papers.arxiv_2406_06312.not_morris_bound_at_one`,
  `Papers.arxiv_2406_06312.not_morrisStartOne_bound_at_one`,
  `Papers.arxiv_2406_06312.not_morrisStartOne_bound_at_two`: small-`m` boundary counterexamples.

## Source correspondence

Source file: `EntropyPaper.tex` (`arXiv:2406.06312`):

* Section 2.2 (Theorem 4, `thm:morris`, L203–213): `flajoletPhi`, `morrisPhi`, `thm_morris`,
  `thm_morris_startOne`.

## Formalization Notes

* Theorem 4 (`thm:morris`, L203–213, `arXiv:2406.06312`): the explicit error bound
  `|φ(m)| ≤ min {1, 2^{√(16 log₂ m)} * (log₂ m)^{9/2} / (2 m)}` vanishes at `m = 1` because
  `log₂ 1 = 0`, whereas `flajoletPhi 1 > 1.24 > 0` (`not_morris_bound_at_one`) and
  `morrisPhi 1 > 1.74 > 0` (`not_morrisStartOne_bound_at_one`). Under the `1`-started convention of
  Figure 1 (`fig:morris`), `morrisMean 2 = 15 / 8` also gives `morrisPhi 2 > 1.12 > 1`, violating
  the `≤ 1` cap at `m = 2` (`not_morrisStartOne_bound_at_two`). The exact bound holds for all
  `2 ≤ m` on Flajolet's `0`-started counter (`thm_morris`) and for all `3 ≤ m` on the `1`-started
  counter (`thm_morris_startOne`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory Set

namespace Papers.arxiv_2406_06312

section ExponentialMomentBound

private lemma flajoletDist_eq_zero_of_lt' {m k : ℕ} (hk : m < k) : flajoletDist m k = 0 := by
  induction m generalizing k with
  | zero => simp [flajoletDist_zero, PMF.pure_apply, show k ≠ 0 by omega]
  | succ m ih =>
    rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : m < a
    · simp [ih ha]
    · simp [morrisStep_apply, show k ≠ a + 1 by omega, show k ≠ a by omega]

private lemma sum_range_flajoletDist_toReal (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (flajoletDist m k).toReal = 1 := by
  have hsum1 : ∑ k ∈ Finset.range (m + 1), flajoletDist m k = 1 := by
    rw [← (flajoletDist m).tsum_coe, tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    exact flajoletDist_eq_zero_of_lt' (Nat.lt_of_succ_le hk)
  rw [← ENNReal.toReal_sum (fun k _ ↦ PMF.apply_ne_top _ _), hsum1, ENNReal.toReal_one]

private lemma flajoletDist_succ_sum_toReal (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2), f k * (flajoletDist (m + 1) k).toReal =
      ∑ s ∈ Finset.range (m + 1), (flajoletDist m s).toReal *
        ((2 : ℝ) ^ (-(s : ℤ)) * f (s + 1) + (1 - (2 : ℝ) ^ (-(s : ℤ))) * f s) := by
  have hstep (k : ℕ) :
      (flajoletDist (m + 1) k).toReal =
        ∑ s ∈ Finset.range (m + 1),
          (flajoletDist m s).toReal * (morrisStep s k).toReal := by
    rw [flajoletDist_succ, PMF.bind_apply]
    have hfin : (∑' s : ℕ, flajoletDist m s * morrisStep s k) =
        ∑ s ∈ Finset.range (m + 1), flajoletDist m s * morrisStep s k := by
      refine tsum_eq_sum fun s hs ↦ ?_
      rw [Finset.mem_range, not_lt] at hs
      rw [flajoletDist_eq_zero_of_lt' (Nat.lt_of_succ_le hs), zero_mul]
    rw [hfin, ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul
  simp_rw [hstep, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  have hpair : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]; omega
  rw [← Finset.sum_subset hpair (fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [morrisStep_apply, hk.1, hk.2]),
    Finset.sum_pair (by omega : s ≠ s + 1)]
  have hinv_le : ((2 : ℝ≥0∞) ^ s)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
  have hinv_real : (((2 : ℝ≥0∞) ^ s)⁻¹).toReal = (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, zpow_neg, zpow_natCast]
  have hsub_real : (1 - ((2 : ℝ≥0∞) ^ s)⁻¹).toReal = 1 - (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one, hinv_real]
  simp only [morrisStep_apply, show s ≠ s + 1 by omega, ↓reduceIte, hinv_real, hsub_real]
  ring

/-- Unbiased exponential moment `E[2^{C_m}] = m + 1` for Flajolet's `0`-started counter. -/
private lemma sum_two_pow_mul_flajoletDist (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * (flajoletDist m k).toReal = (m : ℝ) + 1 := by
  induction m with
  | zero => simp [flajoletDist_zero]
  | succ m ih =>
    rw [flajoletDist_succ_sum_toReal m (fun k ↦ (2 : ℝ) ^ k)]
    have hinner :
        ∀ s ∈ Finset.range (m + 1),
          (flajoletDist m s).toReal *
            ((2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (s + 1) +
              (1 - (2 : ℝ) ^ (-(s : ℤ))) * (2 : ℝ) ^ s) =
          (2 : ℝ) ^ s * (flajoletDist m s).toReal + (flajoletDist m s).toReal := by
      intro s _
      have hp : (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ s = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
      calc (flajoletDist m s).toReal *
            ((2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (s + 1) +
              (1 - (2 : ℝ) ^ (-(s : ℤ))) * (2 : ℝ) ^ s)
          = (flajoletDist m s).toReal *
              (2 * ((2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ s) + (2 : ℝ) ^ s -
                (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ s) := by rw [pow_succ]; ring
        _ = (2 : ℝ) ^ s * (flajoletDist m s).toReal + (flajoletDist m s).toReal := by
            rw [hp]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, sum_range_flajoletDist_toReal]
    push_cast; ring

/-- Jensen upper bound `flajoletMean m ≤ log₂ (m + 1)` from `E[2^{C_m}] = m + 1`. -/
theorem flajoletMean_le_logb_succ (m : ℕ) : flajoletMean m ≤ Real.logb 2 (m + 1) := by
  have hmean : flajoletMean m =
      ∑ k ∈ Finset.range (m + 1), (flajoletDist m k).toReal * (k : ℝ) := by
    rw [flajoletMean_def, tsum_eq_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [flajoletDist_eq_zero_of_lt' (Nat.lt_of_succ_le hk), ENNReal.toReal_zero, mul_zero]
  have hconv : ConvexOn ℝ univ (fun x : ℝ ↦ (2 : ℝ) ^ x) := convexOn_rpow_left two_pos
  have hjensen := hconv.map_sum_le
    (t := Finset.range (m + 1))
    (w := fun k ↦ (flajoletDist m k).toReal)
    (p := fun k ↦ (k : ℝ))
    (fun k _ ↦ ENNReal.toReal_nonneg)
    (sum_range_flajoletDist_toReal m)
    (fun _ _ ↦ mem_univ _)
  simp only [smul_eq_mul, Real.rpow_natCast] at hjensen
  rw [← hmean] at hjensen
  have hrhs :
      ∑ i ∈ Finset.range (m + 1), (flajoletDist m i).toReal * (2 : ℝ) ^ i = (m : ℝ) + 1 := by
    rw [← sum_two_pow_mul_flajoletDist m]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hrhs] at hjensen
  exact (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mpr hjensen

/-- Exact rational value `morrisMean 3 = 139 / 64` (i.e., `flajoletMean 4 = 139 / 64`). -/
theorem morrisMean_three : morrisMean 3 = 139 / 64 := by
  rw [morrisMean_eq_flajoletMean_succ]
  have hmean (n : ℕ) : flajoletMean n =
      ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (flajoletDist n k).toReal := by
    rw [flajoletMean_def, tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [flajoletDist_eq_zero_of_lt' (Nat.lt_of_succ_le hk), ENNReal.toReal_zero, mul_zero]
  have hstep (n : ℕ) (f : ℕ → ℝ) :
      ∑ k ∈ Finset.range (n + 2), f k * (flajoletDist (n + 1) k).toReal =
        ∑ s ∈ Finset.range (n + 1),
          ((2 : ℝ) ^ (-(s : ℤ)) * f (s + 1) + (1 - (2 : ℝ) ^ (-(s : ℤ))) * f s) *
            (flajoletDist n s).toReal := by
    rw [flajoletDist_succ_sum_toReal]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [hmean 4, hstep 3, hstep 2, hstep 1, hstep 0]
  simp [flajoletDist_zero]
  norm_num

end ExponentialMomentBound

section DePoissonization

/-- Flajolet's de-Poissonization error term
`φ(m) = E[C_m] - (log₂ m + μ + g(log₂ m))` for the `0`-started Morris counter. -/
def flajoletPhi (m : ℕ) : ℝ :=
  flajoletMean m - (Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m))

theorem flajoletPhi_def (m : ℕ) :
    flajoletPhi m =
      flajoletMean m - (Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m)) := by rfl

/-- First de-Poissonization remainder `∑_{r=0}^∞ (Q_∞ / Q_r) * (e^{-m 2^{-r}} - (1 - 2^{-r})^m)`. -/
def flajoletRemBinom (m : ℕ) : ℝ :=
  ∑' r : ℕ, (qProdInf / qProd r) *
    (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m)

theorem flajoletRemBinom_def (m : ℕ) :
    flajoletRemBinom m =
      ∑' r : ℕ, (qProdInf / qProd r) *
        (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m) := by rfl

/-- Second de-Poissonization remainder `∑_{r=0}^∞ (1 - Q_∞ / Q_r) * e^{-m 2^{-r}}`. -/
def flajoletRemQProd (m : ℕ) : ℝ :=
  ∑' r : ℕ, (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))

theorem flajoletRemQProd_def (m : ℕ) :
    flajoletRemQProd m =
      ∑' r : ℕ, (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by rfl

/-- Third (Poisson tail) remainder `∑_{k=0}^∞ e^{-m 2^{k+1}}`. -/
def flajoletRemTail (m : ℕ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(m : ℝ) * (2 : ℝ) ^ (k + 1 : ℤ))

theorem flajoletRemTail_def (m : ℕ) :
    flajoletRemTail m =
      ∑' k : ℕ, Real.exp (-(m : ℝ) * (2 : ℝ) ^ (k + 1 : ℤ)) := by rfl

private lemma one_sub_pow_le_exp_neg_mul (m r : ℕ) :
    (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m ≤ Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by
  have hu_le : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have h1 : 1 - (2 : ℝ) ^ (-(r : ℤ)) ≤ Real.exp (-(2 : ℝ) ^ (-(r : ℤ))) := by
    linarith [Real.add_one_le_exp (-(2 : ℝ) ^ (-(r : ℤ)))]
  calc (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m
      ≤ (Real.exp (-(2 : ℝ) ^ (-(r : ℤ)))) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma summable_flajoletRemBinom (m : ℕ) :
    Summable fun r : ℕ ↦ (qProdInf / qProd r) *
      (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m) := by
  refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg
      (div_nonneg qProdInf_pos.le (qProd_pos r).le)
      (sub_nonneg.mpr (one_sub_pow_le_exp_neg_mul m r)))
    (fun r ↦ ?_) ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (m : ℝ))
  have hq : qProdInf / qProd r ≤ 1 := div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le
  set u : ℝ := (2 : ℝ) ^ (-(r : ℤ))
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hbern : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) m
    simpa only [sub_eq_add_neg, mul_neg] using h
  have hexp_le : Real.exp (-(m : ℝ) * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hpow : u = (1 / 2 : ℝ) ^ r := by
    dsimp [u]; rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
  have hdiff : Real.exp (-(m : ℝ) * u) - (1 - u) ^ m ≤ (m : ℝ) * (1 / 2 : ℝ) ^ r := by
    rw [← hpow]; linarith
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (one_sub_pow_le_exp_neg_mul m r)) hq).trans hdiff

private lemma summable_flajoletRemQProd (m : ℕ) :
    Summable fun r : ℕ ↦
      (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by
  refine Summable.of_nonneg_of_le (fun r ↦ mul_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
      (Real.exp_pos _).le)
    (fun r ↦ mul_le_of_le_one_right
      (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
      (Real.exp_le_one_iff.mpr (by
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m),
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(r : ℤ)))])))
    summable_one_sub_qProdInf_div_qProd

/-- Exact decomposition
`flajoletPhi m = flajoletRemBinom m + flajoletRemQProd m + flajoletRemTail m` for `1 ≤ m`. -/
theorem flajoletPhi_eq_add {m : ℕ} (hm : 1 ≤ m) :
    flajoletPhi m = flajoletRemBinom m + flajoletRemQProd m + flajoletRemTail m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [flajoletPhi_def, flajoletMean_eq_sum, flajoletMu_eq_tsum_qProd, flajoletOsc_def,
    Real.rpow_logb two_pos (by norm_num) hm_pos, flajoletPoisson_def]
  unfold flajoletRemBinom flajoletRemQProd flajoletRemTail
  have hs_head := summable_flajoletPoisson_head (m : ℝ)
  have hs_q := summable_one_sub_qProdInf_div_qProd
  have hs_b := summable_flajoletRemBinom m
  have hs_rq := summable_flajoletRemQProd m
  have hcomb :
      (∑' r : ℕ, (qProdInf / qProd r) * (1 - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m)) =
        (∑' r : ℕ, (1 - Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))))) -
          (∑' r : ℕ, (1 - qProdInf / qProd r)) +
          (∑' r : ℕ, (qProdInf / qProd r) *
            (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m)) +
          ∑' r : ℕ, (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by
    rw [← hs_head.tsum_sub hs_q, ← (hs_head.sub hs_q).tsum_add hs_b,
      ← ((hs_head.sub hs_q).add hs_b).tsum_add hs_rq]
    exact tsum_congr fun r ↦ by ring
  linarith

/-- Nonnegativity `0 ≤ flajoletPhi m` for all `1 ≤ m`. -/
theorem flajoletPhi_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ flajoletPhi m := by
  rw [flajoletPhi_eq_add hm]
  have h1 : 0 ≤ flajoletRemBinom m :=
    tsum_nonneg fun r ↦ mul_nonneg (div_nonneg qProdInf_pos.le (qProd_pos r).le)
      (sub_nonneg.mpr (one_sub_pow_le_exp_neg_mul m r))
  have h2 : 0 ≤ flajoletRemQProd m :=
    tsum_nonneg fun r ↦ mul_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
      (Real.exp_pos _).le
  have h3 : 0 ≤ flajoletRemTail m := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  linarith

/-- Unit bound `|flajoletPhi m| ≤ 1` for all `2 ≤ m`. -/
theorem abs_flajoletPhi_le_one {m : ℕ} (hm : 2 ≤ m) : |flajoletPhi m| ≤ 1 := by
  have hm1 : 1 ≤ m := by omega
  rw [abs_of_nonneg (flajoletPhi_nonneg hm1), flajoletPhi_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hle_mean := flajoletMean_le_logb_succ m
  have hlog_diff : Real.logb 2 ((m : ℝ) + 1) - Real.logb 2 (m : ℝ) ≤ 3 / 5 := by
    rw [← Real.logb_div (by positivity) hm_pos.ne',
      Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    have hfrac : ((m : ℝ) + 1) / (m : ℝ) ≤ 3 / 2 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]; linarith
    have h32 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 : ℝ) := by
      have hp : ((3 / 2 : ℝ) ^ (5 : ℕ)) ≤ ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 5 : ℝ)), ← Real.rpow_mul two_pos.le]
        norm_num
      exact le_of_pow_le_pow_left₀ (by omega : 5 ≠ 0) (by positivity) hp
    exact hfrac.trans h32
  have hmu := flajoletMu_gt
  have hosc : -(1 / 100000 : ℝ) < flajoletOsc (Real.logb 2 m) := by
    have h := (abs_lt.mp (abs_flajoletOsc_lt (Real.logb 2 m))).1
    exact lt_of_le_of_lt (by norm_num) h
  linarith

private lemma exp_neg_sub_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) * Real.exp (x + x ^ 2)
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) u,
      HasDerivAt g (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t + t ^ 2))
        ((1 + 2 * x) * Real.exp (x + x ^ 2)) x := by
      have hp1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa [pow_one] using hasDerivAt_pow 2 x
      simpa [mul_comm] using (hp1.add hp2).exp
    refine (hd1.mul hd2).congr_deriv ?_
    ring
  have hmono : MonotoneOn g (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact mul_nonneg (mul_nonneg hx.1.le (by linarith [hx.2, hu1])) (Real.exp_pos _).le
  have h1 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at h1
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u - u ^ 2)).le
  have hrhs : g u * Real.exp (-u - u ^ 2) = 1 - u := by
    dsimp [g]
    rw [mul_assoc, ← Real.exp_add, show u + u ^ 2 + (-u - u ^ 2) = 0 by ring,
      Real.exp_zero, mul_one]
  linarith

private lemma dyadic_sub_union :
    (⋃ r : ℕ, Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ)))) = Ioc 0 1 := by
  ext t
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨r, h1, h2⟩
    exact ⟨lt_trans (by positivity) h1,
      h2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩
  · rintro ⟨ht0, ht1⟩
    let r : ℕ := ⌊-Real.logb 2 t⌋₊
    refine ⟨r, ?_, ?_⟩
    · have hlt : -Real.logb 2 t < (r : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [← Real.rpow_intCast, ← Real.lt_logb_iff_rpow_lt one_lt_two ht0]
      push_cast; linarith
    · have hnn : 0 ≤ -Real.logb 2 t :=
        neg_nonneg.mpr ((Real.logb_nonpos_iff one_lt_two ht0).mpr ht1)
      have hle : (r : ℝ) ≤ -Real.logb 2 t := Nat.floor_le hnn
      rw [← Real.rpow_intCast, ← Real.logb_le_iff_le_rpow one_lt_two ht0]
      push_cast; linarith

private lemma dyadic_sub_subset_Ioc_zero_one (r : ℕ) :
    Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))) ⊆ Ioc 0 1 := by
  rw [← dyadic_sub_union]
  exact subset_iUnion (fun n : ℕ ↦ Ioc ((2 : ℝ) ^ (-(n : ℤ) - 1)) ((2 : ℝ) ^ (-(n : ℤ)))) r

private lemma pairwise_disjoint_dyadic_sub :
    Pairwise (Function.onFun Disjoint fun r : ℕ ↦
      Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ)))) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff]
  rintro t ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show -(j : ℤ) ≤ -(i : ℤ) - 1 by omega)
    linarith
  · have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show -(i : ℤ) ≤ -(j : ℤ) - 1 by omega)
    linarith

private lemma setIntegral_const_Ioc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _ in Ioc a b, c = (b - a) * c := by
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]

private lemma flajoletRemTail_le {m : ℕ} (hm : 1 ≤ m) :
    flajoletRemTail m ≤ 1 / (2 * (m : ℝ)) := by
  unfold flajoletRemTail
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hterm (k : ℕ) :
      Real.exp (-(m : ℝ) * (2 : ℝ) ^ (k + 1 : ℤ)) ≤
        Real.exp (-2 * (m : ℝ)) * (Real.exp (-2 * (m : ℝ))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk : 2 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1 : ℤ) := by
      rw [show (k + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ']
      have hber := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) k
      have h1 : 1 + (k : ℝ) * 1 ≤ (2 : ℝ) ^ k := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hber
      linarith
    nlinarith
  have hr_lt : Real.exp (-2 * (m : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := (summable_flajoletPoisson_tail hm_pos).tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt] at hsum
  refine hsum.trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
  have hexp2m : 1 + 2 * (m : ℝ) ≤ Real.exp (2 * (m : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (m : ℝ))]
  have hprod : Real.exp (-2 * (m : ℝ)) * Real.exp (2 * (m : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-2 * (m : ℝ))]

private lemma flajoletRemQProd_le {m : ℕ} (hm : 1 ≤ m) :
    flajoletRemQProd m ≤ 2 / (m : ℝ) := by
  unfold flajoletRemQProd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hint_01 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(m : ℝ) * t)) (Ioc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hterm (r : ℕ) :
      (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤
        2 * ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
          Real.exp (-(m : ℝ) * t) := by
    have hq := one_sub_qProdInf_div_qProd_le r
    have hle_end : (2 : ℝ) ^ (-(r : ℤ) - 1) ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hlen : (2 : ℝ) ^ (-(r : ℤ)) =
        2 * ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ) - 1)) := by
      rw [zpow_sub₀ (by norm_num), zpow_one]; ring
    have hconst_le :
        ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ) - 1)) *
            Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤
          ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
            Real.exp (-(m : ℝ) * t) := by
      have hle_pt : ∀ᵐ t ∂volume.restrict
          (Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ)))),
          Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤ Real.exp (-(m : ℝ) * t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have hc := integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
        (hint_01.mono_set (dyadic_sub_subset_Ioc_zero_one r)) hle_pt
      rwa [setIntegral_const_Ioc hle_end] at hc
    have hstep1 :
        (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ≤
          2 * (((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ) - 1)) *
            Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))) := by
      calc (1 - qProdInf / qProd r) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
          ≤ (2 : ℝ) ^ (-(r : ℤ)) * Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) :=
            mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
        _ = (2 * ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ) - 1))) *
              Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by rw [← hlen]
        _ = 2 * (((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(r : ℤ) - 1)) *
              Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))) := by ring
    exact hstep1.trans (mul_le_mul_of_nonneg_left hconst_le zero_le_two)
  have hunion_eq :
      (∑' r : ℕ, ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
        Real.exp (-(m : ℝ) * t)) =
      ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(m : ℝ) * t) := by
    rw [← dyadic_sub_union,
      integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_sub
        (by rw [dyadic_sub_union]; exact hint_01)]
  have hsum_int : Summable fun r : ℕ ↦
      ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
        Real.exp (-(m : ℝ) * t) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (fun r ↦ ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hle_end : (2 : ℝ) ^ (-(r : ℤ) - 1) ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hc : ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
        Real.exp (-(m : ℝ) * t) ≤
        ∫ _ in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))), (1 : ℝ) := by
      refine integral_mono_ae (hint_01.mono_set (dyadic_sub_subset_Ioc_zero_one r))
        (integrableOn_const measure_Ioc_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := lt_trans (by positivity) ht.1
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    rw [setIntegral_const_Ioc hle_end, mul_one] at hc
    have hpow : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
      rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
    have hneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ) - 1) := by positivity
    linarith
  have h1 := (summable_flajoletRemQProd m).tsum_le_tsum hterm (hsum_int.mul_left 2)
  rw [tsum_mul_left, hunion_eq] at h1
  have heval : ∫ t in Ioc (0 : ℝ) 1, Real.exp (-(m : ℝ) * t) =
      (1 - Real.exp (-(m : ℝ))) / (m : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-(m : ℝ) * x) / (m : ℝ))
          (Real.exp (-(m : ℝ) * t)) t := by
      intro t _
      have hp : HasDerivAt (fun x : ℝ ↦ -(m : ℝ) * x) (-(m : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(m : ℝ))
      refine (hp.exp.neg.div_const (m : ℝ)).congr_deriv ?_
      field_simp [hm_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp; ring
  rw [heval] at h1
  refine h1.trans ?_
  have hexp_pos : 0 < Real.exp (-(m : ℝ)) := Real.exp_pos _
  rw [mul_div_assoc', div_le_div_iff₀ hm_pos hm_pos]
  nlinarith

private lemma flajoletRemBinom_le {m : ℕ} (hm : 1 ≤ m) :
    flajoletRemBinom m ≤ 5 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  unfold flajoletRemBinom
  rw [(summable_flajoletRemBinom m).tsum_eq_zero_add]
  have hm_ne : m ≠ 0 := by omega
  have hr0 : (qProdInf / qProd 0) *
      (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ))) -
        (1 - (2 : ℝ) ^ (-((0 : ℕ) : ℤ))) ^ m) ≤
      1 / (m : ℝ) := by
    simp only [qProd_zero, div_one, Int.ofNat_zero, neg_zero, zpow_zero, mul_one, sub_self,
      zero_pow hm_ne, sub_zero]
    have hq : qProdInf ≤ 1 := by simpa using qProdInf_le 0
    have hexp : Real.exp (-(m : ℝ)) ≤ 1 / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have h1 : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(m : ℝ))).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hq).trans hexp
  have hint_01 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(m : ℝ) * t)) (Ioc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hterm_succ (r : ℕ) :
      (qProdInf / qProd (r + 1)) *
        (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) -
          (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ m) ≤
      4 * (m : ℝ) * ∫ t in Ioc ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ) - 1))
        ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))), t * Real.exp (-(m : ℝ) * t) := by
    set u : ℝ := (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))
    have hu_pos : 0 < u := by positivity
    have hu_half : u ≤ 1 / 2 := by
      dsimp [u]
      have hle : (-((r + 1 : ℕ) : ℤ)) ≤ (-1 : ℤ) := by omega
      exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle).trans_eq (by norm_num)
    have hq : qProdInf / qProd (r + 1) ≤ 1 :=
      div_le_one_of_le₀ (qProdInf_le (r + 1)) (qProd_pos (r + 1)).le
    have hpow_ge : Real.exp (-(m : ℝ) * u - (m : ℝ) * u ^ 2) ≤ (1 - u) ^ m := by
      calc Real.exp (-(m : ℝ) * u - (m : ℝ) * u ^ 2)
          = (Real.exp (-u - u ^ 2)) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 - u) ^ m :=
            pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_sq_le_one_sub hu_pos.le hu_half) m
    have hdiff_le : Real.exp (-(m : ℝ) * u) - (1 - u) ^ m ≤
        (m : ℝ) * u ^ 2 * Real.exp (-(m : ℝ) * u) := by
      have h1 : 1 - (m : ℝ) * u ^ 2 ≤ Real.exp (-(m : ℝ) * u ^ 2) := by
        linarith [Real.add_one_le_exp (-(m : ℝ) * u ^ 2)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(m : ℝ) * u)).le
      rw [← Real.exp_add, show -(m : ℝ) * u + -(m : ℝ) * u ^ 2 =
        -(m : ℝ) * u - (m : ℝ) * u ^ 2 by ring] at h2
      linarith
    have hu_div2 : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ) - 1) = u / 2 := by
      dsimp [u]; rw [zpow_sub₀ (by norm_num), zpow_one]
    have hsub_01 : Ioc (u / 2) u ⊆ Ioc 0 1 := fun t ht ↦
      ⟨lt_trans (by positivity) ht.1, by linarith [ht.2]⟩
    have hint_u : u ^ 2 * Real.exp (-(m : ℝ) * u) ≤
        4 * ∫ t in Ioc (u / 2) u, t * Real.exp (-(m : ℝ) * t) := by
      have hle_pt : ∀ᵐ t ∂volume.restrict (Ioc (u / 2) u),
          (u / 2) * Real.exp (-(m : ℝ) * u) ≤ t * Real.exp (-(m : ℝ) * t) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_le_mul ht.1.le (Real.exp_le_exp.mpr (by nlinarith [ht.2]))
          (Real.exp_pos _).le (lt_trans (by positivity) ht.1).le
      have hc := integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
        (hint_01.mono_set hsub_01) hle_pt
      rw [setIntegral_const_Ioc (by linarith : u / 2 ≤ u)] at hc
      linarith
    rw [hu_div2]
    calc (qProdInf / qProd (r + 1)) * (Real.exp (-(m : ℝ) * u) - (1 - u) ^ m)
        ≤ Real.exp (-(m : ℝ) * u) - (1 - u) ^ m :=
          mul_le_of_le_one_left (sub_nonneg.mpr (one_sub_pow_le_exp_neg_mul m (r + 1))) hq
      _ ≤ (m : ℝ) * (u ^ 2 * Real.exp (-(m : ℝ) * u)) := by linarith
      _ ≤ (m : ℝ) * (4 * ∫ t in Ioc (u / 2) u, t * Real.exp (-(m : ℝ) * t)) := by gcongr
      _ = 4 * (m : ℝ) * ∫ t in Ioc (u / 2) u, t * Real.exp (-(m : ℝ) * t) := by ring
  let J : ℕ → ℝ := fun r ↦
    ∫ t in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))),
      t * Real.exp (-(m : ℝ) * t)
  have hsum_int_all : Summable J := by
    refine Summable.of_nonneg_of_le
      (fun r ↦ setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        mul_nonneg (lt_trans (by positivity) ht.1).le (Real.exp_pos _).le)
      (fun r ↦ ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hle_end : (2 : ℝ) ^ (-(r : ℤ) - 1) ≤ (2 : ℝ) ^ (-(r : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hc : J r ≤ ∫ _ in Ioc ((2 : ℝ) ^ (-(r : ℤ) - 1)) ((2 : ℝ) ^ (-(r : ℤ))), (1 : ℝ) := by
      refine integral_mono_ae (hint_01.mono_set (dyadic_sub_subset_Ioc_zero_one r))
        (integrableOn_const measure_Ioc_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := lt_trans (by positivity) ht.1
      have ht1 : t ≤ 1 := ht.2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
      exact (mul_le_of_le_one_right ht0.le (Real.exp_le_one_iff.mpr (by nlinarith))).trans ht1
    rw [setIntegral_const_Ioc hle_end, mul_one] at hc
    have hpow : (2 : ℝ) ^ (-(r : ℤ)) = (1 / 2 : ℝ) ^ r := by
      rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
    have hneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r : ℤ) - 1) := by positivity
    linarith
  have hsum_int_succ : Summable (fun r : ℕ ↦ J (r + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_int_all
  have htail_le :
      (∑' r : ℕ, (qProdInf / qProd (r + 1)) *
        (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) -
          (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ m)) ≤
      4 * (m : ℝ) * ∫ t in Ioc (0 : ℝ) 1, t * Real.exp (-(m : ℝ) * t) := by
    have h1 := ((summable_nat_add_iff 1).mpr (summable_flajoletRemBinom m)).tsum_le_tsum
      hterm_succ (hsum_int_succ.mul_left (4 * (m : ℝ)))
    rw [tsum_mul_left] at h1
    have hsucc_le_all : (∑' r : ℕ, J (r + 1)) ≤ ∑' r : ℕ, J r := by
      have hsplit := hsum_int_all.tsum_eq_zero_add
      have h0_nn : 0 ≤ J 0 :=
        setIntegral_nonneg measurableSet_Ioc fun t ht ↦
          mul_nonneg (lt_trans (by positivity) ht.1).le (Real.exp_pos _).le
      linarith
    have hunion : (∑' r : ℕ, J r) = ∫ t in Ioc (0 : ℝ) 1, t * Real.exp (-(m : ℝ) * t) := by
      dsimp [J]
      rw [← dyadic_sub_union,
        integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_dyadic_sub
          (by rw [dyadic_sub_union]; exact hint_01)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hsucc_le_all.trans_eq hunion) (by positivity))
  have heval_01 : ∫ t in Ioc (0 : ℝ) 1, t * Real.exp (-(m : ℝ) * t) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let P : ℝ → ℝ := fun x ↦ -((m : ℝ) * x + 1) / (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * x)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (t * Real.exp (-(m : ℝ) * t)) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ ↦ -((m : ℝ) * x + 1) / (m : ℝ) ^ 2)
          (-(m : ℝ) / (m : ℝ) ^ 2) t := by
        have hp : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x + 1) (m : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (m : ℝ)).add_const 1
        simpa using hp.neg.div_const ((m : ℝ) ^ 2)
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(m : ℝ) * x))
          (-(m : ℝ) * Real.exp (-(m : ℝ) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-(m : ℝ))).exp
      refine (hd1.mul hd2).congr_deriv ?_
      field_simp [hm_pos.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hP0 : P 0 = -(1 / (m : ℝ) ^ 2) := by
      change -((m : ℝ) * 0 + 1) / (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * 0) = -(1 / (m : ℝ) ^ 2)
      simp [neg_div]
    have hP1 : P 1 ≤ 0 := by
      change -((m : ℝ) * 1 + 1) / (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) * 1) ≤ 0
      rw [neg_div, neg_mul, neg_nonpos]
      positivity
    linarith
  have htail_final :
      (∑' r : ℕ, (qProdInf / qProd (r + 1)) *
        (Real.exp (-(m : ℝ) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) -
          (1 - (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ^ m)) ≤ 4 / (m : ℝ) := by
    calc _ ≤ 4 * (m : ℝ) * (1 / (m : ℝ) ^ 2) :=
          htail_le.trans (mul_le_mul_of_nonneg_left heval_01 (by positivity))
      _ = 4 / (m : ℝ) := by field_simp [hm_pos.ne']
  have h5 : (1 : ℝ) / (m : ℝ) + 4 / (m : ℝ) = 5 / (m : ℝ) := by ring
  linarith

/-- Explicit `O(1 / m)` bound `|flajoletPhi m| ≤ 8 / m` for all `1 ≤ m`. -/
theorem abs_flajoletPhi_le_div {m : ℕ} (hm : 1 ≤ m) :
    |flajoletPhi m| ≤ 8 / (m : ℝ) := by
  rw [abs_of_nonneg (flajoletPhi_nonneg hm), flajoletPhi_eq_add hm]
  have h1 := flajoletRemBinom_le hm
  have h2 := flajoletRemQProd_le hm
  have h3 := flajoletRemTail_le hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h3' : 1 / (2 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
  have h8 : (5 : ℝ) / (m : ℝ) + 2 / (m : ℝ) + 1 / (m : ℝ) = 8 / (m : ℝ) := by ring
  linarith

/-- Theorem 4 (`thm:morris`) for Flajolet's `0`-started Morris counter (`2 ≤ m`). -/
theorem thm_morris {m : ℕ} (hm : 2 ≤ m) :
    flajoletMean m = Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m) + flajoletPhi m ∧
      |flajoletPhi m| ≤
        min 1 ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 m) *
          (Real.logb 2 m) ^ (9 / 2 : ℝ) / (2 * m)) := by
  refine ⟨by rw [flajoletPhi_def]; ring, le_min (abs_flajoletPhi_le_one hm) ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_ge : 1 ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hm_pos, Real.rpow_one]
    exact_mod_cast hm
  have hsqrt : 4 ≤ Real.sqrt (16 * Real.logb 2 (m : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hpow2 : (16 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
  have hlog_pow : (1 : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) :=
    Real.one_le_rpow hlog_ge (by norm_num)
  have hnum : (16 : ℝ) ≤
      (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) *
        (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) := by
    nlinarith
  calc |flajoletPhi m| ≤ 8 / (m : ℝ) := abs_flajoletPhi_le_div hm1
    _ = 16 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
    _ ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) *
          (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right hnum (by positivity)

end DePoissonization

section StartOneMorris

/-- Asymptotic error term `φ₁(m) = E[C_m^{(1)}] - (log₂ m + μ + g(log₂ m))` for the `1`-started
Morris counter `morrisMean m = flajoletMean (m + 1)` (Figure 1, `fig:morris`). -/
def morrisPhi (m : ℕ) : ℝ :=
  morrisMean m - (Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m))

theorem morrisPhi_def (m : ℕ) :
    morrisPhi m =
      morrisMean m - (Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m)) := by rfl

theorem morrisPhi_eq_flajoletPhi_succ (m : ℕ) :
    morrisPhi m =
      flajoletPhi (m + 1) + (Real.logb 2 (m + 1 : ℕ) - Real.logb 2 m) +
        (flajoletOsc (Real.logb 2 (m + 1 : ℕ)) - flajoletOsc (Real.logb 2 m)) := by
  rw [morrisPhi_def, morrisMean_eq_flajoletMean_succ, flajoletPhi_def]
  ring

/-- Nonnegativity `0 ≤ morrisPhi m` for all `1 ≤ m`. -/
theorem morrisPhi_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ morrisPhi m := by
  rw [morrisPhi_eq_flajoletPhi_succ]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) - Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_div (by positivity) hm_pos.ne']
    refine Real.logb_nonneg one_lt_two ?_
    rw [one_le_div hm_pos]; push_cast; linarith
  have hlip := abs_flajoletOsc_sub_le (Real.logb 2 (m + 1 : ℕ)) (Real.logb 2 m)
  rw [abs_of_nonneg hlog_nn] at hlip
  have hosc_lb := (abs_le.mp hlip).1
  have hphi := flajoletPhi_nonneg (show 1 ≤ m + 1 by omega)
  have h10 : (10 : ℝ) ^ (-4 : ℤ) ≤ 1 := by norm_num
  nlinarith

/-- Explicit `O(1 / m)` bound `|morrisPhi m| ≤ 11 / m` for all `1 ≤ m`. -/
theorem abs_morrisPhi_le_div {m : ℕ} (hm : 1 ≤ m) :
    |morrisPhi m| ≤ 11 / (m : ℝ) := by
  rw [abs_of_nonneg (morrisPhi_nonneg hm), morrisPhi_eq_flajoletPhi_succ]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.logb 2 ((m + 1 : ℕ) : ℝ) - Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_div (by positivity) hm_pos.ne']
    refine Real.logb_nonneg one_lt_two ?_
    rw [one_le_div hm_pos]; push_cast; linarith
  have hlog_ub : Real.logb 2 ((m + 1 : ℕ) : ℝ) - Real.logb 2 (m : ℝ) ≤ 2 / (m : ℝ) := by
    rw [← Real.logb_div (by positivity) hm_pos.ne', Real.logb]
    have hlog_le : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (x := ((m + 1 : ℕ) : ℝ) / (m : ℝ)) (by positivity)
      have hsimp : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
        push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have hln_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hln_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    calc Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) / Real.log 2
        ≤ (1 / (m : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hln_pos.le
      _ ≤ (1 / (m : ℝ)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hln_gt.le
      _ = 2 / (m : ℝ) := by field_simp [hm_pos.ne']
  have hlip := abs_flajoletOsc_sub_le (Real.logb 2 (m + 1 : ℕ)) (Real.logb 2 m)
  rw [abs_of_nonneg hlog_nn] at hlip
  have hosc_ub : flajoletOsc (Real.logb 2 (m + 1 : ℕ)) - flajoletOsc (Real.logb 2 m) ≤
      1 / (m : ℝ) := by
    have h1 := (abs_le.mp hlip).2
    have h10 : (10 : ℝ) ^ (-4 : ℤ) ≤ 1 / 2 := by norm_num
    have h2 : (10 : ℝ) ^ (-4 : ℤ) * (Real.logb 2 ((m + 1 : ℕ) : ℝ) - Real.logb 2 (m : ℝ)) ≤
        (1 / 2 : ℝ) * (2 / (m : ℝ)) := mul_le_mul h10 hlog_ub hlog_nn (by norm_num)
    exact h1.trans (h2.trans_eq (by ring))
  have hphi_ub : flajoletPhi (m + 1) ≤ 8 / (m : ℝ) := by
    have h1 := (abs_le.mp (abs_flajoletPhi_le_div (show 1 ≤ m + 1 by omega))).2
    have h2 : 8 / ((m + 1 : ℕ) : ℝ) ≤ 8 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hm_pos (by push_cast; linarith)
    exact h1.trans h2
  have h11 : (8 : ℝ) / (m : ℝ) + 2 / (m : ℝ) + 1 / (m : ℝ) = 11 / (m : ℝ) := by ring
  linarith

/-- Theorem 4 (`thm:morris`) for the `1`-started Morris counter (`3 ≤ m`). -/
theorem thm_morris_startOne {m : ℕ} (hm : 3 ≤ m) :
    morrisMean m = Real.logb 2 m + flajoletMu + flajoletOsc (Real.logb 2 m) + morrisPhi m ∧
      |morrisPhi m| ≤
        min 1 ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 m) *
          (Real.logb 2 m) ^ (9 / 2 : ℝ) / (2 * m)) := by
  refine ⟨by rw [morrisPhi_def]; ring, le_min ?_ ?_⟩
  · have hm1 : 1 ≤ m := by omega
    rw [abs_of_nonneg (morrisPhi_nonneg hm1), morrisPhi_def]
    have hmu := flajoletMu_gt
    have hosc : -(1 / 100000 : ℝ) < flajoletOsc (Real.logb 2 m) :=
      lt_of_le_of_lt (by norm_num) (abs_lt.mp (abs_flajoletOsc_lt (Real.logb 2 m))).1
    rcases eq_or_lt_of_le hm with rfl | hm4
    · rw [morrisMean_three]
      have hlog3 : (3 / 2 : ℝ) ≤ Real.logb 2 (3 : ℕ) := by
        rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
        have hp : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ ((3 : ℕ) : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul two_pos.le]
          norm_num
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) hp
      linarith
    · rw [morrisMean_eq_flajoletMean_succ]
      have hle_mean := flajoletMean_le_logb_succ (m + 1)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog_diff : Real.logb 2 (((m + 1 : ℕ) : ℝ) + 1) - Real.logb 2 (m : ℝ) ≤ 3 / 5 := by
        rw [← Real.logb_div (by positivity) hm_pos.ne',
          Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
        have hfrac : (((m + 1 : ℕ) : ℝ) + 1) / (m : ℝ) ≤ 3 / 2 := by
          have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          rw [div_le_iff₀ hm_pos]; push_cast; linarith
        have h32 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 : ℝ) := by
          have hp : ((3 / 2 : ℝ) ^ (5 : ℕ)) ≤ ((2 : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 5 : ℝ)), ← Real.rpow_mul two_pos.le]
            norm_num
          exact le_of_pow_le_pow_left₀ (by omega : 5 ≠ 0) (by positivity) hp
        exact hfrac.trans h32
      linarith
  · have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlog_ge : (3 / 2 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two hm_pos]
      have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
        have hp : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul two_pos.le]
          norm_num
        exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (by positivity) hp
      exact h23.trans (by exact_mod_cast hm)
    have hsqrt : 4 ≤ Real.sqrt (16 * Real.logb 2 (m : ℝ)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hpow2 : (16 : ℝ) ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt
    have hlog_pow : (5 : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) := by
      have h1 : ((3 / 2 : ℝ) ^ (4 : ℝ)) ≤ (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) := by
        calc (3 / 2 : ℝ) ^ (4 : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ (4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
          _ ≤ (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (5 : ℝ) ≤ (3 / 2 : ℝ) ^ (4 : ℝ) := by norm_num
      exact h2.trans h1
    have hnum : (22 : ℝ) ≤
        (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) *
          (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) := by
      nlinarith
    calc |morrisPhi m| ≤ 11 / (m : ℝ) := abs_morrisPhi_le_div hm1
      _ = 22 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
      _ ≤ (2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 (m : ℝ)) *
            (Real.logb 2 (m : ℝ)) ^ (9 / 2 : ℝ) / (2 * (m : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)

end StartOneMorris

section SmallMCounterexamples

/-- Erratum witness for Theorem 4 (`thm:morris`) at `m = 1` (`0`-started counter): the stated RHS
vanishes because `log₂ 1 = 0`, whereas `flajoletPhi 1 > 1.24 > 0`. -/
theorem not_morris_bound_at_one :
    ¬ (|flajoletPhi 1| ≤
        min 1 ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 1) *
          (Real.logb 2 1) ^ (9 / 2 : ℝ) / (2 * 1))) := by
  intro h
  have hrhs : min (1 : ℝ) ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 1) *
      (Real.logb 2 1) ^ (9 / 2 : ℝ) / (2 * 1)) = 0 := by
    simp [Real.logb_one, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  rw [hrhs] at h
  have hphi : 1 < flajoletPhi 1 := by
    rw [flajoletPhi_def, flajoletMean_one]
    simp only [Nat.cast_one, Real.logb_one, zero_add]
    have hmu := flajoletMu_lt
    have hosc : flajoletOsc 0 < 1 / 100000 :=
      lt_of_lt_of_le (abs_lt.mp (abs_flajoletOsc_lt 0)).2 (by norm_num)
    linarith
  have hle : flajoletPhi 1 ≤ 0 := (abs_le.mp h).2
  linarith

/-- Erratum witness for Theorem 4 (`thm:morris`) at `m = 1` (`1`-started counter): the stated RHS
vanishes because `log₂ 1 = 0`, whereas `morrisPhi 1 > 1.74 > 0`. -/
theorem not_morrisStartOne_bound_at_one :
    ¬ (|morrisPhi 1| ≤
        min 1 ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 1) *
          (Real.logb 2 1) ^ (9 / 2 : ℝ) / (2 * 1))) := by
  intro h
  have hrhs : min (1 : ℝ) ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 1) *
      (Real.logb 2 1) ^ (9 / 2 : ℝ) / (2 * 1)) = 0 := by
    simp [Real.logb_one, Real.zero_rpow (by norm_num : (9 / 2 : ℝ) ≠ 0)]
  rw [hrhs] at h
  have hphi : 1 < morrisPhi 1 := by
    rw [morrisPhi_def, morrisMean_one]
    simp only [Nat.cast_one, Real.logb_one, zero_add]
    have hmu := flajoletMu_lt
    have hosc : flajoletOsc 0 < 1 / 100000 :=
      lt_of_lt_of_le (abs_lt.mp (abs_flajoletOsc_lt 0)).2 (by norm_num)
    linarith
  have hle : morrisPhi 1 ≤ 0 := (abs_le.mp h).2
  linarith

/-- Erratum witness for Theorem 4 (`thm:morris`) at `m = 2` (`1`-started counter):
`morrisMean 2 = 15 / 8` implies `morrisPhi 2 > 1.12 > 1 ≥ min 1 ...`. -/
theorem not_morrisStartOne_bound_at_two :
    ¬ (|morrisPhi 2| ≤
        min 1 ((2 : ℝ) ^ Real.sqrt (16 * Real.logb 2 2) *
          (Real.logb 2 2) ^ (9 / 2 : ℝ) / (2 * 2))) := by
  intro h
  have h1 : |morrisPhi 2| ≤ 1 := h.trans (min_le_left _ _)
  have hphi : 1 < morrisPhi 2 := by
    rw [morrisPhi_def, morrisMean_two]
    simp only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    have hmu := flajoletMu_lt
    have hosc : flajoletOsc 1 < 1 / 100000 :=
      lt_of_lt_of_le (abs_lt.mp (abs_flajoletOsc_lt 1)).2 (by norm_num)
    linarith
  have hle : morrisPhi 2 ≤ 1 := (abs_le.mp h1).2
  linarith

end SmallMCounterexamples

end Papers.arxiv_2406_06312

end
