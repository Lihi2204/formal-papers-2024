module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16359.MarkovChainErgodic
public import PaperLib.Probability.MarkovChain.LazyKernel
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
public import TauCeti.Probability.MarkovChain.Recurrence

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Asymptotic Variance of Ergodic Averages and Appendix A Errata Witnesses

Formalization of Lemma A.12 (`\label{lemmaMarkovchainerror}`, finite-sample and asymptotic
variance of Markov chain ergodic averages via lag autocovariances and integrated autocorrelation
time), together with compiled counterexamples for the omitted positive-recurrence hypotheses in
Appendix A.5 and the return-probability equality in the Appendix A.3 definition of transience.

## Main declarations

* `stationaryAutocov`, `stationaryAutocorr`, `ergodicAverageVarianceScaled`,
  `integratedAutocorrelationTime`.
* `stationaryAutocov_shift`, `stationaryAutocov_eq_natAbs`,
  `stationary_ergodicAverage_variance_eq`, `stationary_ergodicAverage_variance_eq_autocorr`,
  `tendsto_ergodicAverageVarianceScaled` (Lemma A.12).
* `lazySymmIntegerWalk`, `isPhiIrreducible_lazySymmIntegerWalk`,
  `isAperiodicGeneral_lazySymmIntegerWalk`, `isHarrisRecurrent_lazySymmIntegerWalk`,
  `no_invariant_probMeasure_lazySymmIntegerWalk`, `no_limit_probMeasure_lazySymmIntegerWalk`.
* `biasedIntegerWalk`, `biasedIntegerWalk_isTransient`, `biasedIntegerWalk_returnProb_pos`.

## Source correspondence

Appendix A, Sections A.3, A.5, and A.6 (`booksamp.tex`, `arXiv:2405.16359v1`): Lemma A.12
(`lemmaMarkovchainerror`, L4796–4818), Appendix A.5 limit theorems (L4704–4726), and
Appendix A.3 definition of transience (L4538–4543).
See `README.md#formalization-notes` for full details on the three counterexamples formalized
below.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_16359

@[expose] public section

/-! ### Lemma A.12: Variance of Ergodic Averages and Integrated Autocorrelation Time -/

section AsymptoticVariance

variable {E : Type*} [MeasurableSpace E]

/-- Lag-$k$ autocovariance $\gamma_k = \mathrm{Cov}_\pi(h(X_0), h(X_k))$ of a stationary Markov
chain with initial distribution $\pi$ and transition kernel $\kappa$. -/
noncomputable def stationaryAutocov (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    (h : E → ℝ) (k : ℕ) : ℝ :=
  covariance (fun ω : ℕ → E ↦ h (ω 0)) (fun ω : ℕ → E ↦ h (ω k)) (markovChainLaw π κ)

/-- Unfolding lemma for `stationaryAutocov`. -/
theorem stationaryAutocov_def (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    (h : E → ℝ) (k : ℕ) :
    stationaryAutocov κ π h k =
      covariance (fun ω : ℕ → E ↦ h (ω 0)) (fun ω : ℕ → E ↦ h (ω k)) (markovChainLaw π κ) := rfl

/-- Lag-$k$ autocorrelation $\rho_k = \gamma_k / \gamma_0$ of a stationary Markov chain. -/
noncomputable def stationaryAutocorr (κ : Kernel E E) [IsMarkovKernel κ] (π : Measure E)
    (h : E → ℝ) (k : ℕ) : ℝ :=
  stationaryAutocov κ π h k / stationaryAutocov κ π h 0

/-- Scaled variance $N \cdot \mathrm{Var}_\pi\bigl(N^{-1} \sum_{n=1}^N h(X_n)\bigr)$ of the
Markov chain ergodic average (denoted $\tau_N^2$ in Appendix A.6). -/
noncomputable def ergodicAverageVarianceScaled (κ : Kernel E E) [IsMarkovKernel κ]
    (π : Measure E) (h : E → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * variance (fun ω : ℕ → E ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)))
    (markovChainLaw π κ)

/-- Asymptotic variance $\tau^2 = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k$ of the ergodic average
(equal to $\sigma^2 (1 + 2 \sum_{k=1}^\infty \rho_k)$ when $\sigma^2 = \gamma_0 > 0$). -/
noncomputable def integratedAutocorrelationTime (κ : Kernel E E) [IsMarkovKernel κ]
    (π : Measure E) (h : E → ℝ) : ℝ :=
  stationaryAutocov κ π h 0 + 2 * ∑' k : ℕ, stationaryAutocov κ π h (k + 1)

/-- Unfolding lemma for `integratedAutocorrelationTime`. -/
theorem integratedAutocorrelationTime_def (κ : Kernel E E) [IsMarkovKernel κ]
    (π : Measure E) (h : E → ℝ) :
    integratedAutocorrelationTime κ π h =
      stationaryAutocov κ π h 0 + 2 * ∑' k : ℕ, stationaryAutocov κ π h (k + 1) := rfl

/-- Coordinate $X_n$ of a stationary Markov chain has law $\pi$. -/
private lemma hasLaw_eval_stationary {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    (hinv : κ.Invariant π) (n : ℕ) :
    HasLaw (fun ω : ℕ → E ↦ ω n) π (markovChainLaw π κ) :=
  ⟨(measurable_pi_apply n).aemeasurable, by
    rw [Measure.markovChainLaw_map_eval, hinv.pow_comp n]⟩

/-- Shift invariance of pairwise covariances for a stationary Markov chain. -/
theorem stationaryAutocov_shift {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ} (hh : MemLp h 2 π)
    {i j : ℕ} (hij : i ≤ j) :
    covariance (fun ω : ℕ → E ↦ h (ω i)) (fun ω : ℕ → E ↦ h (ω j)) (markovChainLaw π κ) =
      stationaryAutocov κ π h (j - i) := by
  have hmap : (markovChainLaw π κ).map (shift E)^[i] = markovChainLaw π κ := by
    rw [Measure.markovChainLaw_map_shift_iterate π κ i, hinv.pow_comp i]
  have h0m : AEStronglyMeasurable (fun ω : ℕ → E ↦ h (ω 0)) (markovChainLaw π κ) :=
    ((hasLaw_eval_stationary hinv 0).memLp_fun_comp hh).aestronglyMeasurable
  have hkm : AEStronglyMeasurable (fun ω : ℕ → E ↦ h (ω (j - i))) (markovChainLaw π κ) :=
    ((hasLaw_eval_stationary hinv (j - i)).memLp_fun_comp hh).aestronglyMeasurable
  have hcov := covariance_map (μ := markovChainLaw π κ) (X := fun ω : ℕ → E ↦ h (ω 0))
    (Y := fun ω : ℕ → E ↦ h (ω (j - i))) (Z := (shift E)^[i])
    (hmap.symm ▸ h0m) (hmap.symm ▸ hkm) (measurable_shift_iterate i).aemeasurable
  rw [hmap] at hcov
  rw [stationaryAutocov, hcov]
  congr 1
  · funext ω; simp [shift_iterate_apply]
  · funext ω; simp [shift_iterate_apply, Nat.sub_add_cancel hij]

/-- Symmetry of stationary lag-$k$ covariance:
$\mathrm{Cov}_\pi(h(X_i), h(X_j)) = \gamma_{|j - i|}$. -/
theorem stationaryAutocov_eq_natAbs {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ} (hh : MemLp h 2 π) (i j : ℕ) :
    covariance (fun ω : ℕ → E ↦ h (ω i)) (fun ω : ℕ → E ↦ h (ω j)) (markovChainLaw π κ) =
      stationaryAutocov κ π h (Int.natAbs ((j : ℤ) - i)) := by
  rcases le_total i j with hij | hji
  · rw [stationaryAutocov_shift hinv hh hij, show Int.natAbs ((j : ℤ) - i) = j - i by omega]
  · rw [covariance_comm, stationaryAutocov_shift hinv hh hji,
      show Int.natAbs ((j : ℤ) - i) = i - j by omega]

/-- **Lemma A.12 (`lemmaMarkovchainerror`, Appendix A.6)**: Finite-sample variance formula for
ergodic averages of a stationary Markov chain:
$$N \cdot \mathrm{Var}_\pi\Bigl(\frac{1}{N} \sum_{n=1}^N h(X_n)\Bigr)
  = \gamma_0 + 2 \sum_{k=1}^{N-1} \frac{N - k}{N} \gamma_k.$$ -/
theorem stationary_ergodicAverage_variance_eq {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ} (hh : MemLp h 2 π)
    {N : ℕ} (hN : 0 < N) :
    ergodicAverageVarianceScaled κ π h N =
      stationaryAutocov κ π h 0 +
        2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℝ) / (N : ℝ)) * stationaryAutocov κ π h k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ergodicAverageVarianceScaled]
  have hfun : (fun ω : ℕ → E ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1))) =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ n ∈ Finset.range N, fun ω' : ℕ → E ↦ h (ω' (n + 1))) ω :=
    funext fun ω ↦ by simp
  rw [hfun, variance_const_mul,
    variance_sum' (fun n _ ↦ (hasLaw_eval_stationary hinv (n + 1)).memLp_fun_comp hh)]
  have hcov_pair : ∀ i j : ℕ,
      covariance (fun ω : ℕ → E ↦ h (ω (i + 1))) (fun ω : ℕ → E ↦ h (ω (j + 1)))
        (markovChainLaw π κ) = stationaryAutocov κ π h (Int.natAbs ((j : ℤ) - i)) := fun i j ↦ by
    rw [stationaryAutocov_eq_natAbs hinv hh (i + 1) (j + 1)]
    congr 1; omega
  simp_rw [hcov_pair]
  have hdouble :
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          stationaryAutocov κ π h (Int.natAbs ((j : ℤ) - i)) =
        (N : ℝ) * stationaryAutocov κ π h 0 +
          2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℝ) * stationaryAutocov κ π h k) := by
    let γ : ℕ → ℝ := stationaryAutocov κ π h
    have hsplit : ∀ i ∈ Finset.range N,
        ∑ j ∈ Finset.range N, γ (Int.natAbs ((j : ℤ) - i)) =
          γ 0 + (∑ j ∈ Finset.Ico (i + 1) N, γ (j - i)) +
            ∑ j ∈ Finset.range i, γ (i - j) := fun i hi ↦ by
      have hiN : i < N := Finset.mem_range.mp hi
      have hunion : Finset.range N =
          Finset.range i ∪ ({i} ∪ Finset.Ico (i + 1) N) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
        omega
      have hd1 : Disjoint (Finset.range i) ({i} ∪ Finset.Ico (i + 1) N) := by
        rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_range] at hj
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
      have hd2 : Disjoint ({i} : Finset ℕ) (Finset.Ico (i + 1) N) := by
        rw [Finset.disjoint_left]; intro j hj; simp only [Finset.mem_singleton] at hj
        simp only [Finset.mem_Ico]; omega
      rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have h0 : Int.natAbs ((i : ℤ) - i) = 0 := by omega
      have hhi : ∑ j ∈ Finset.Ico (i + 1) N, γ (Int.natAbs ((j : ℤ) - i)) =
          ∑ j ∈ Finset.Ico (i + 1) N, γ (j - i) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := (Finset.mem_Ico.mp hj).1; congr 1; omega
      have hlo : ∑ j ∈ Finset.range i, γ (Int.natAbs ((j : ℤ) - i)) =
          ∑ j ∈ Finset.range i, γ (i - j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj; congr 1; omega
      rw [h0, hhi, hlo]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hupper : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico (i + 1) N, γ (j - i) =
        ∑ k ∈ Finset.Ico 1 N, (N - k : ℝ) * γ k := by
      have hrew : ∀ i ∈ Finset.range N,
          ∑ j ∈ Finset.Ico (i + 1) N, γ (j - i) =
            ∑ k ∈ Finset.Ico 1 N, if i + k < N then γ k else 0 := fun i hi ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun j _ ↦ j - i) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_Ico, Finset.mem_filter] at hj ⊢; omega
        · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · simp only [Finset.mem_filter, Finset.mem_Ico] at hk
          exact ⟨i + k, Finset.mem_Ico.mpr ⟨by omega, hk.2⟩, by omega⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < N := (Finset.mem_Ico.mp hk).2
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range N).filter (fun i ↦ i + k < N) = Finset.range (N - k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range, Nat.cast_sub hk_lt.le]
    have hlower : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, γ (i - j) =
        ∑ k ∈ Finset.Ico 1 N, (N - k : ℝ) * γ k := by
      have hswap : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range i, γ (i - j) =
          ∑ j ∈ Finset.range N, ∑ i ∈ Finset.Ico (j + 1) N, γ (i - j) := by
        have h1 : ∀ i ∈ Finset.range N,
            ∑ j ∈ Finset.range i, γ (i - j) =
              ∑ j ∈ Finset.range N, if j < i then γ (i - j) else 0 :=
          fun i hi ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
            have := Finset.mem_range.mp hi; omega
        have h2 : ∀ j ∈ Finset.range N,
            ∑ i ∈ Finset.Ico (j + 1) N, γ (i - j) =
              ∑ i ∈ Finset.range N, if j < i then γ (i - j) else 0 :=
          fun j _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm,
          Finset.sum_congr rfl fun j hj ↦ (h2 j hj).symm]
      exact hswap.trans hupper
    rw [hupper, hlower]; ring
  rw [hdouble]
  have hsum_div : ∑ k ∈ Finset.Ico 1 N, ((N - k : ℝ) / (N : ℝ)) * stationaryAutocov κ π h k =
      (∑ k ∈ Finset.Ico 1 N, (N - k : ℝ) * stationaryAutocov κ π h k) / (N : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_div]; field_simp [hN_ne]

/-- Autocorrelation form of Lemma A.12: when $\sigma^2 = \gamma_0 \neq 0$,
$\tau_N^2 = \sigma^2 \bigl(1 + 2 \sum_{k=1}^{N-1} \frac{N - k}{N} \rho_k\bigr)$. -/
theorem stationary_ergodicAverage_variance_eq_autocorr {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ} (hh : MemLp h 2 π)
    {N : ℕ} (hN : 0 < N) (hσ : stationaryAutocov κ π h 0 ≠ 0) :
    ergodicAverageVarianceScaled κ π h N =
      stationaryAutocov κ π h 0 *
        (1 + 2 * ∑ k ∈ Finset.Ico 1 N, ((N - k : ℝ) / (N : ℝ)) * stationaryAutocorr κ π h k) := by
  rw [stationary_ergodicAverage_variance_eq hinv hh hN]
  simp only [stationaryAutocorr]
  rw [mul_add, mul_one, mul_left_comm (stationaryAutocov κ π h 0) 2]
  congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hσ]

/-- **Lemma A.12 (asymptotic limit, Appendix A.6)**: When the autocovariance series is absolutely
summable, the scaled ergodic-average variance converges to the integrated autocorrelation variance
$\tau^2 = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k$. -/
theorem tendsto_ergodicAverageVarianceScaled {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E}
    [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ} (hh : MemLp h 2 π)
    (hsum : Summable fun k : ℕ ↦ |stationaryAutocov κ π h (k + 1)|) :
    Tendsto (ergodicAverageVarianceScaled κ π h) atTop
      (𝓝 (integratedAutocorrelationTime κ π h)) := by
  let f : ℕ → ℕ → ℝ := fun N k ↦
    if k + 1 < N then (((N : ℝ) - (k + 1 : ℕ)) / (N : ℝ)) * stationaryAutocov κ π h (k + 1) else 0
  have htsum_eq : ∀ N : ℕ, 0 < N →
      ∑' k : ℕ, f N k =
        ∑ k ∈ Finset.Ico 1 N, ((N - k : ℝ) / (N : ℝ)) * stationaryAutocov κ π h k := fun N _ ↦ by
    rw [tsum_eq_sum (s := Finset.range (N - 1)) fun k hk ↦ by
      simp only [Finset.mem_range, not_lt] at hk; simp [f, show ¬ (k + 1 < N) by omega]]
    refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ hEq ↦ by omega)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · simp only [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · simp only [Finset.mem_Ico] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · simp only [Finset.mem_range] at hk
      simp only [f, show k + 1 < N by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have htend_tsum : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f N k) atTop
      (𝓝 (∑' k : ℕ, stationaryAutocov κ π h (k + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun k ↦ ?_) ?_
    · have h1 : Tendsto (fun N : ℕ ↦ ((1 : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
          stationaryAutocov κ π h (k + 1)) atTop (𝓝 (stationaryAutocov κ π h (k + 1))) := by
        have hdiv : Tendsto (fun N : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa only [sub_zero, one_mul] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const
            (stationaryAutocov κ π h (k + 1))
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (k + 1)] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [f, hN, ↓reduceIte]; field_simp [hN_ne]
    · refine eventually_atTop.mpr ⟨1, fun N hN k ↦ ?_⟩
      simp only [Real.norm_eq_abs, f]
      split_ifs with hk
      · rw [abs_mul, abs_of_nonneg (div_nonneg (by
            have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk.le
            linarith) (Nat.cast_nonneg N))]
        have hle1 : ((N : ℝ) - (k + 1 : ℕ)) / (N : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr hN)]; linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
        exact mul_le_of_le_one_left (abs_nonneg _) hle1
      · simp [abs_nonneg]
  have hmain : Tendsto (fun N : ℕ ↦ stationaryAutocov κ π h 0 + 2 * ∑' k : ℕ, f N k) atTop
      (𝓝 (integratedAutocorrelationTime κ π h)) :=
    tendsto_const_nhds.add (htend_tsum.const_mul 2)
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [htsum_eq N hN, stationary_ergodicAverage_variance_eq hinv hh hN]

end AsymptoticVariance

/-! ### Source Discrepancy Witnesses (Appendix A.5 and Appendix A.3) -/

section ErrataWitnesses

/-- The lazy symmetric random walk on $\mathbb{Z}$ with staying probability $1/2$ and step
probabilities $1/4$ to $x \pm 1$. -/
noncomputable def lazySymmIntegerWalk : Kernel ℤ ℤ :=
  (integerWalk ⟨1 / 2, by norm_num, by norm_num⟩).stdLazyKernel

instance instIsMarkovKernelLazySymmIntegerWalk : IsMarkovKernel lazySymmIntegerWalk := by
  unfold lazySymmIntegerWalk; infer_instance

/-- `lazySymmIntegerWalk` is counting-measure irreducible (`IsPhiIrreducible`). -/
theorem isPhiIrreducible_lazySymmIntegerWalk :
    IsPhiIrreducible lazySymmIntegerWalk Measure.count := by
  have hirr_base : Kernel.IsIrreducible Measure.count
      (integerWalk ⟨1 / 2, by norm_num, by norm_num⟩) :=
    (integerWalk_isIrreducible_iff _).mpr ⟨by norm_num, by norm_num⟩
  have hirr : Kernel.IsIrreducible Measure.count lazySymmIntegerWalk :=
    Kernel.isIrreducible_count_stdLazyKernel_iff _ |>.mpr hirr_base
  refine ⟨fun h0 ↦ ?_, fun A hA hpos x ↦ ?_⟩
  · have := congrArg (fun μ : Measure ℤ ↦ μ {0}) h0; simp at this
  · obtain ⟨n, hn⟩ := hirr.irreducible hA hpos x
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨1, Nat.zero_lt_one, ?_⟩
      rw [pow_zero, show (1 : Kernel ℤ ℤ) = Kernel.id from rfl, Kernel.id_apply,
        Measure.dirac_apply' _ hA] at hn
      have hxA : x ∈ A := by
        by_contra hx; rw [Set.indicator_of_notMem hx] at hn; exact lt_irrefl _ hn
      rw [pow_one, lazySymmIntegerWalk, Kernel.stdLazyKernel_apply_set]
      have h1 : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) * Measure.dirac x A := by
        rw [Measure.dirac_apply' _ hA, Set.indicator_of_mem hxA, Pi.one_apply, mul_one]
        exact ENNReal.div_pos one_ne_zero (by norm_num)
      exact lt_of_lt_of_le h1 le_self_add
    · exact ⟨n, hn_pos, hn⟩

/-- `lazySymmIntegerWalk` is aperiodic (`Kernel.IsAperiodicGeneral`). -/
theorem isAperiodicGeneral_lazySymmIntegerWalk : lazySymmIntegerWalk.IsAperiodicGeneral :=
  Kernel.isAperiodicGeneral_of_forall_singleton_pos fun x ↦
    Kernel.lazyKernel_apply_singleton_self_pos _ (by norm_num) x

/-- Split off the $m = 0$ term of an $\mathbb{R}_{\ge 0}^\infty$-valued series over $\mathbb{N}$. -/
private lemma tsum_ennreal_eq_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, f m = f 0 + ∑' m : ℕ, f (m + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
  · cases n with
    | zero => simp
    | succ n => rw [Finset.sum_range_succ']; exact le_iSup_of_le n (by rw [add_comm])
  · exact le_iSup_of_le (n + 1) (by rw [Finset.sum_range_succ', add_comm])

/-- Shift the starting index of a tail $\mathbb{R}_{\ge 0}^\infty$-valued series over
$\mathbb{N}$. -/
private lemma tsum_ennreal_ite_ge (k : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (if k ≤ n then g n else 0) = ∑' m : ℕ, g (k + m) := by
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, (if k ≤ n then g n else 0) =
      ∑ m ∈ Finset.range (N - k), g (k + m) := fun N ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun n _ ↦ n - k) (fun n hn ↦ ?_) (fun n₁ h₁ n₂ h₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun n hn ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
    · simp only [Finset.mem_filter] at h₁ h₂; omega
    · simp only [Finset.mem_range] at hm
      exact ⟨k + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · simp only [Finset.mem_filter] at hn; congr 1; omega
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun N ↦ le_iSup_of_le (N - k) (hrange N).le)
    (iSup_le fun M ↦ le_iSup_of_le (k + M) (by rw [hrange, Nat.add_sub_cancel_left]))

/-- Lower bound $\sum_{m=0}^\infty \binom{k+m}{k} 2^{-(k+m)} \ge 1$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
private lemma one_le_tsum_choose_half (k : ℕ) :
    (1 : ℝ≥0∞) ≤ ∑' m : ℕ, (((k + m).choose k : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (k + m) := by
  let term : ℕ → ℕ → ℝ≥0∞ :=
    fun j m ↦ (((j + m).choose j : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (j + m)
  let S : ℕ → ℝ≥0∞ := fun j ↦ ∑' m : ℕ, term j m
  suffices hS : ∀ j : ℕ, 1 ≤ S j from hS k
  intro j
  induction j with
  | zero =>
    have h0 : S 0 = ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m := by
      refine tsum_congr fun m ↦ ?_; simp [term]
    rw [h0, ENNReal.tsum_geometric]
    have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
      ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm
    rw [h12, one_div, inv_inv]; exact one_le_two
  | succ j ih =>
    have hsplit_j : S j = (1 / 2 : ℝ≥0∞) ^ j + ∑' m : ℕ, term j (m + 1) := by
      simpa only [S, term, add_zero, Nat.choose_self, Nat.cast_one, one_mul] using
        tsum_ennreal_eq_zero_add (term j)
    have hsplit_succ : S (j + 1) = (1 / 2 : ℝ≥0∞) ^ (j + 1) + ∑' m : ℕ, term (j + 1) (m + 1) := by
      simpa only [S, term, add_zero, Nat.choose_self, Nat.cast_one, one_mul] using
        tsum_ennreal_eq_zero_add (term (j + 1))
    have hpascal : ∀ m : ℕ,
        term (j + 1) (m + 1) = (1 / 2 : ℝ≥0∞) * term j (m + 1) + (1 / 2 : ℝ≥0∞) * term (j + 1) m :=
      fun m ↦ by
        simp only [term]
        have hch : (j + 1 + (m + 1)).choose (j + 1) =
            (j + (m + 1)).choose j + (j + 1 + m).choose (j + 1) := by
          rw [show j + 1 + (m + 1) = (j + m + 1) + 1 by omega,
            show j + (m + 1) = j + m + 1 by omega, show j + 1 + m = j + m + 1 by omega]
          exact Nat.choose_succ_succ (j + m + 1) j
        rw [hch, Nat.cast_add, add_mul]
        congr 1
        · rw [show j + 1 + (m + 1) = (j + (m + 1)) + 1 by omega, pow_succ']; ring
        · rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by omega, pow_succ']; ring
    have hrec : S (j + 1) = (1 / 2 : ℝ≥0∞) * S j + (1 / 2 : ℝ≥0∞) * S (j + 1) := by
      conv_lhs => rw [hsplit_succ]
      simp_rw [hpascal]
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← add_assoc, hsplit_j,
        mul_add, pow_succ']
    by_cases htop : S (j + 1) = ⊤
    · rw [htop]; exact le_top
    · have hhalf : (1 / 2 : ℝ≥0∞) * S (j + 1) + (1 / 2 : ℝ≥0∞) * S (j + 1) = S (j + 1) := by
        rw [← add_mul, ENNReal.add_halves, one_mul]
      have heq : (1 / 2 : ℝ≥0∞) * S (j + 1) = (1 / 2 : ℝ≥0∞) * S j :=
        (ENNReal.add_left_inj (ENNReal.mul_ne_top (by norm_num) htop)).mp (hhalf.trans hrec)
      have hSj : S (j + 1) = S j :=
        (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp heq
      rw [hSj]; exact ih

/-- `lazySymmIntegerWalk` is Harris recurrent with respect to counting measure on $\mathbb{Z}$. -/
theorem isHarrisRecurrent_lazySymmIntegerWalk :
    lazySymmIntegerWalk.IsHarrisRecurrent Measure.count := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let κ₀ : Kernel ℤ ℤ := integerWalk p
  have hrec0 : κ₀.IsRecurrent (0 : ℤ) :=
    (integerWalk_isRecurrent_iff p 0).mpr rfl
  have htsum0 : ∑' k : ℕ, (κ₀ ^ k) (0 : ℤ) {0} = ⊤ :=
    (Kernel.isRecurrent_iff_tsum_eq_top).mp hrec0
  have hrec_lazy : lazySymmIntegerWalk.IsRecurrent (0 : ℤ) := by
    rw [Kernel.isRecurrent_iff_tsum_eq_top]
    have hge :
        ∑' k : ℕ, (κ₀ ^ k) (0 : ℤ) {0} ≤ ∑' n : ℕ, (lazySymmIntegerWalk ^ n) (0 : ℤ) {0} := by
      have hrew : ∑' n : ℕ, (lazySymmIntegerWalk ^ n) (0 : ℤ) {0} =
          ∑' n : ℕ, ∑' k : ℕ,
            (if k ≤ n then (1 / 2 : ℝ≥0∞) ^ n * (n.choose k : ℝ≥0∞) * (κ₀ ^ k) (0 : ℤ) {0}
              else 0) := by
        refine tsum_congr fun n ↦ ?_
        have hlazy_n : (lazySymmIntegerWalk ^ n) (0 : ℤ) {0} =
            (1 / 2 : ℝ≥0∞) ^ n *
              ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) * (κ₀ ^ k) (0 : ℤ) {0} :=
          Kernel.stdLazyKernel_pow_apply_set κ₀ n 0 {0}
        rw [hlazy_n, Finset.mul_sum,
          tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
            simp only [Finset.mem_range, not_lt] at hk; simp [show ¬ k ≤ n by omega]]
        refine Finset.sum_congr rfl fun k hk ↦ by
          simp only [Finset.mem_range] at hk
          simp [show k ≤ n by omega, mul_assoc]
      rw [hrew, tsum_comm]
      refine tsum_le_tsum fun k ↦ ?_
      have hshift : (∑' n : ℕ, if k ≤ n then
            (1 / 2 : ℝ≥0∞) ^ n * (n.choose k : ℝ≥0∞) * (κ₀ ^ k) (0 : ℤ) {0} else 0) =
          (∑' m : ℕ, (((k + m).choose k : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (k + m)) *
            (κ₀ ^ k) (0 : ℤ) {0} := by
        rw [tsum_ennreal_ite_ge k, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun m ↦ by ring
      rw [hshift]
      exact le_mul_of_one_le_left' (one_le_tsum_choose_half k)
    exact top_unique (htsum0 ▸ hge)
  have hirr : Kernel.IsIrreducible Measure.count lazySymmIntegerWalk :=
    isPhiIrreducible_lazySymmIntegerWalk.isIrreducible
  rw [Kernel.isHarrisRecurrent_iff]
  intro x A hA hApos
  obtain ⟨y, hyA⟩ : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hApos
    exact lt_irrefl _ hApos
  have hae := hrec_lazy.ae_forall_infinite_setOf_eq (Measure.dirac x)
  have hfreq_ae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) lazySymmIntegerWalk,
      ∃ᶠ n in atTop, ω n ∈ A := by
    filter_upwards [hae] with ω hω
    refine Filter.frequently_atTop.mpr fun m ↦ ?_
    obtain ⟨n, hn_eq, hn_ge⟩ := (hω y).exists_gt m
    exact ⟨n, hn_ge.le, by rw [hn_eq]; exact hyA⟩
  have hEm : MeasurableSet {ω : ℕ → ℤ | ∃ᶠ n in atTop, ω n ∈ A} := by
    rw [show {ω : ℕ → ℤ | ∃ᶠ n in atTop, ω n ∈ A} =
        ⋂ m : ℕ, ⋃ n ≥ m, (fun ω : ℕ → ℤ ↦ ω n) ⁻¹' A by
      ext ω; simp [Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)
  exact (prob_compl_eq_zero_iff hEm).mp (ae_iff.mp hfreq_ae)

/-- `lazySymmIntegerWalk` is $\delta_0$-irreducible with respect to the probability measure
$\delta_0 = \mathrm{Measure.dirac}\;0$ on $\mathbb{Z}$. -/
theorem isPhiIrreducible_dirac_lazySymmIntegerWalk :
    IsPhiIrreducible lazySymmIntegerWalk (Measure.dirac (0 : ℤ)) := by
  refine ⟨IsProbabilityMeasure.ne_zero _, fun A hA hpos x ↦ ?_⟩
  have h0A : (0 : ℤ) ∈ A := by
    by_contra h0
    rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0] at hpos
    exact lt_irrefl _ hpos
  have hcount : 0 < Measure.count A :=
    lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.mpr h0A))
  exact isPhiIrreducible_lazySymmIntegerWalk.2 hA hcount x

/-- `lazySymmIntegerWalk` is Harris recurrent with respect to the probability measure
$\delta_0 = \mathrm{Measure.dirac}\;0$ on $\mathbb{Z}$ (literally matching the probability-measure
reference $\nu$ in Appendix A.5, Definition "Harris Recurrence"). -/
theorem isHarrisRecurrent_dirac_lazySymmIntegerWalk :
    lazySymmIntegerWalk.IsHarrisRecurrent (Measure.dirac (0 : ℤ)) := by
  rw [Kernel.isHarrisRecurrent_iff]
  intro x A hA hpos
  have h0A : (0 : ℤ) ∈ A := by
    by_contra h0
    rw [Measure.dirac_apply' _ hA, Set.indicator_of_notMem h0] at hpos
    exact lt_irrefl _ hpos
  have hcount : 0 < Measure.count A :=
    lt_of_lt_of_le (by simp) (measure_mono (Set.singleton_subset_iff.mpr h0A))
  exact Kernel.isHarrisRecurrent_iff.mp isHarrisRecurrent_lazySymmIntegerWalk x hA hcount

/-- `lazySymmIntegerWalk` admits no invariant probability measure on $\mathbb{Z}$. -/
theorem no_invariant_probMeasure_lazySymmIntegerWalk :
    ¬ ∃ (π : Measure ℤ) (_ : IsProbabilityMeasure π), lazySymmIntegerWalk.Invariant π := by
  rintro ⟨π, hprob, hinv⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hinv₀ : (integerWalk p).Invariant π :=
    (Kernel.invariant_stdLazyKernel_iff (κ := integerWalk p) (μ := π)).mp hinv
  have hharm : ∀ k : ℤ,
      π.real {k} = (1 / 2 : ℝ) * π.real {k - 1} + (1 / 2 : ℝ) * π.real {k + 1} := by
    intro k
    have hk := congrArg (fun μ : Measure ℤ ↦ μ {k}) hinv₀
    rw [Measure.bind_apply (measurableSet_singleton k) (Kernel.aemeasurable _),
      lintegral_countable'] at hk
    have hsupp : ∀ y : ℤ, y ≠ k - 1 → y ≠ k + 1 →
        integerWalk p y {k} = 0 := fun y h1 h2 ↦ by
      rw [integerWalk_apply]
      have hn1 : k ≠ y + 1 := by omega
      have hn2 : k ≠ y - 1 := by omega
      simp [bernoulliMeasure, hn1, hn2]
    rw [tsum_eq_sum (s := ({k - 1, k + 1} : Finset ℤ)) fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [hsupp y hy.1 hy.2]] at hk
    have hne : k - 1 ≠ k + 1 := by omega
    rw [Finset.sum_pair hne] at hk
    have hstep1 : integerWalk p (k - 1) {k} = ENNReal.ofReal (1 / 2) := by
      simpa [sub_add_cancel, p] using integerWalk_apply_add_one p (k - 1)
    have hstep2 : integerWalk p (k + 1) {k} = ENNReal.ofReal (1 / 2) := by
      have h := integerWalk_apply_sub_one p (k + 1)
      have hsub : k + 1 - 1 = k := by omega
      have h12 : (1 : ℝ) - (p : ℝ) = 1 / 2 := by norm_num [p]
      rwa [hsub, h12] at h
    rw [hstep1, hstep2] at hk
    have hto := congrArg ENNReal.toReal hk
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
    simpa [measureReal_def] using hto.symm
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), π.real {k} ≤ 1 := fun n ↦ by
    have h1 : (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), π {k}) ≤ π univ := by
      rw [← measure_biUnion_finset (fun i _ j _ hij ↦ disjoint_singleton.mpr hij)
        (fun _ _ ↦ measurableSet_singleton _)]
      exact measure_mono (subset_univ _)
    rw [measure_univ] at h1
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at h2
  have hdiff : ∀ k : ℤ, π.real {k + 1} - π.real {k} = π.real {k} - π.real {k - 1} := fun k ↦ by
    linarith [hharm k]
  let d : ℝ := π.real {1} - π.real {0}
  have hstep_d : ∀ k : ℤ, π.real {k + 1} - π.real {k} = d := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp [d]
    | succ n ih =>
      have h := hdiff ((n : ℤ) + 1)
      rw [add_sub_cancel_right] at h
      exact h.trans ih
    | pred n ih =>
      have h := hdiff (-(n : ℤ))
      have heq1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      rw [heq1]; linarith
  have hlin : ∀ k : ℤ, π.real {k} = π.real {0} + (k : ℝ) * d := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have hs := hstep_d (n : ℤ)
      push_cast at ih ⊢; linarith
    | pred n ih =>
      have hs := hstep_d (-(n : ℤ) - 1)
      have heq1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
      rw [heq1] at hs
      push_cast at ih ⊢; linarith
  have hd0 : d = 0 := by
    by_contra hdne
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_gt (π.real {0} / (-d))
      have hneg : π.real {(n : ℤ)} < 0 := by
        rw [hlin (n : ℤ)]; push_cast
        nlinarith [(div_lt_iff₀ (by linarith : 0 < -d)).mp hn]
      exact not_lt_of_ge measureReal_nonneg hneg
    · obtain ⟨n, hn⟩ := exists_nat_gt (π.real {0} / d)
      have hneg : π.real {-(n : ℤ)} < 0 := by
        rw [hlin (-(n : ℤ))]; push_cast
        nlinarith [(div_lt_iff₀ hgt).mp hn]
      exact not_lt_of_ge measureReal_nonneg hneg
  have hconst : ∀ k : ℤ, π.real {k} = π.real {0} := fun k ↦ by rw [hlin k, hd0, mul_zero, add_zero]
  have h0_zero : π.real {0} = 0 := by
    by_contra hne
    have hpos : 0 < π.real {0} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / π.real {0})
    have hsum := hsum_le n
    simp_rw [hconst] at hsum
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul] at hsum
    have hcard : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
    rw [hcard] at hsum
    have hgt1 : 1 < (n : ℝ) * π.real {0} := (div_lt_iff₀ hpos).mp hn
    push_cast at hsum; nlinarith
  have hzero_all : ∀ k : ℤ, π {k} = 0 := fun k ↦
    (ENNReal.toReal_eq_zero_iff (π {k})).mp (by rw [← measureReal_def, hconst k, h0_zero])
      |>.resolve_right (measure_ne_top _ _)
  have huniv0 : π univ = 0 := by
    rw [show (univ : Set ℤ) = ⋃ k : ℤ, {k} by ext k; simp]
    exact measure_iUnion_null hzero_all
  exact absurd (measure_univ.symm.trans huniv0) one_ne_zero

/-- **Counterexample to unguarded Theorems A.7 and A.8 (`booksamp.tex:4704-4726`)**:
`lazySymmIntegerWalk` is $\varphi$-irreducible, aperiodic, and Harris recurrent, yet admits no
probability measure $\pi$ on $\mathbb{Z}$ with $\pi$-a.e. total-variation convergence. -/
theorem no_limit_probMeasure_lazySymmIntegerWalk :
    ¬ ∃ (π : Measure ℤ) (_ : IsProbabilityMeasure π),
      ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ probTvDist ((lazySymmIntegerWalk ^ n) x) π) atTop (𝓝 0) := by
  rintro ⟨π, hprob, htv⟩
  refine no_invariant_probMeasure_lazySymmIntegerWalk ⟨π, hprob, ?_⟩
  have htv' :
      ∀ᵐ x ∂π, Tendsto (fun n : ℕ ↦ tvDist ((lazySymmIntegerWalk ^ n) x) π) atTop (𝓝 0) := by
    filter_upwards [htv] with x hx
    simpa [probTvDist_def] using hx.const_mul 2
  have hcomp := ProbabilityTheory.tendsto_tvDist_pow_comp_of_ae_tendsto htv'
  have hcomp_prob :
      Tendsto (fun n : ℕ ↦ probTvDist ((lazySymmIntegerWalk ^ n) ∘ₘ π) π) atTop (𝓝 0) := by
    simpa [probTvDist_def] using hcomp.const_mul (1 / 2 : ℝ)
  have hbd_prob : ∀ (μ ν : Measure ℤ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (B : Set ℤ), |μ.real B - ν.real B| ≤ 1 := fun μ ν _ _ B ↦ by
    have h1 : μ.real B ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h2 : ν.real B ≤ 1 := by
      rw [measureReal_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    exact abs_sub_le_iff.mpr ⟨by linarith [measureReal_nonneg (μ := ν) (s := B)],
      by linarith [measureReal_nonneg (μ := μ) (s := B)]⟩
  ext A hA
  have ht1 :
      Tendsto (fun n : ℕ ↦ ((lazySymmIntegerWalk ^ n) ∘ₘ π).real A) atTop (𝓝 (π.real A)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcomp_prob
    rw [Real.norm_eq_abs, probTvDist_eq_sSup_measurableSet]
    exact le_csSup ⟨1, by rintro _ ⟨B, _, rfl⟩; exact hbd_prob _ _ B⟩ ⟨A, hA, rfl⟩
  have ht2 : Tendsto (fun n : ℕ ↦ ((lazySymmIntegerWalk ^ (n + 1)) ∘ₘ π).real A) atTop
      (𝓝 ((lazySymmIntegerWalk ∘ₘ π).real A)) := by
    have hstep : ∀ n : ℕ, ((lazySymmIntegerWalk ^ (n + 1)) ∘ₘ π).real A =
        ((lazySymmIntegerWalk ∘ₘ ((lazySymmIntegerWalk ^ n) ∘ₘ π))).real A := fun n ↦ by
      rw [Measure.comp_assoc,
        show lazySymmIntegerWalk ^ (n + 1) = lazySymmIntegerWalk ∘ₖ (lazySymmIntegerWalk ^ n) by
          rw [show n + 1 = 1 + n by omega, Kernel.pow_add, pow_one]]
    have hcomp_one : Tendsto (fun n : ℕ ↦
        probTvDist (lazySymmIntegerWalk ∘ₘ ((lazySymmIntegerWalk ^ n) ∘ₘ π))
          (lazySymmIntegerWalk ∘ₘ π)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (fun n ↦ ?_) hcomp_prob
      rw [probTvDist_def, probTvDist_def]
      exact mul_le_mul_of_nonneg_left
        (ProbabilityTheory.tvDist_comp_le lazySymmIntegerWalk (by simp)) (by positivity)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcomp_one
    rw [hstep n, Real.norm_eq_abs, probTvDist_eq_sSup_measurableSet]
    exact le_csSup ⟨1, by rintro _ ⟨B, _, rfl⟩; exact hbd_prob _ _ B⟩ ⟨A, hA, rfl⟩
  have heq_r : (lazySymmIntegerWalk ∘ₘ π).real A = π.real A :=
    tendsto_nhds_unique ht2 (ht1.comp (tendsto_add_atTop_nat 1))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_r

/-- Biased random walk on $\mathbb{Z}$ moving $+1$ with probability $2/3$ and $-1$ with
probability $1/3$. -/
noncomputable def biasedIntegerWalk : Kernel ℤ ℤ :=
  integerWalk ⟨2 / 3, by norm_num, by norm_num⟩

instance instIsMarkovKernelBiasedIntegerWalk : IsMarkovKernel biasedIntegerWalk := by
  unfold biasedIntegerWalk; infer_instance

/-- `biasedIntegerWalk` is transient at $0$. -/
theorem biasedIntegerWalk_isTransient : biasedIntegerWalk.IsTransient (0 : ℤ) :=
  (integerWalk_isTransient_iff _ 0).mpr (by norm_num)

/-- **Counterexample to the Appendix A.3 transience definition (`booksamp.tex:4538-4543`)**:
`biasedIntegerWalk` is transient, yet its return probability to $0$ is at least $4/9 > 0$ (in
particular, strictly positive rather than $0$). -/
theorem biasedIntegerWalk_returnProb_pos :
    ENNReal.ofReal (4 / 9) ≤
      markovChainLaw (Measure.dirac (0 : ℤ)) biasedIntegerWalk
        {ω : ℕ → ℤ | hittingAfter (fun n ω ↦ ω n) ({0} : Set ℤ) 1 ω ≠ ⊤} ∧
    0 < markovChainLaw (Measure.dirac (0 : ℤ)) biasedIntegerWalk
        {ω : ℕ → ℤ | hittingAfter (fun n ω ↦ ω n) ({0} : Set ℤ) 1 ω ≠ ⊤} := by
  let S2 : Set (ℕ → ℤ) := {ω : ℕ → ℤ | ω 2 = 0}
  have hsub : S2 ⊆ {ω : ℕ → ℤ | hittingAfter (fun n ω ↦ ω n) ({0} : Set ℤ) 1 ω ≠ ⊤} := by
    intro ω hω
    have hle : hittingAfter (fun n ω ↦ ω n) ({0} : Set ℤ) 1 ω ≤ 2 :=
      hittingAfter_le_of_mem (by norm_num : 1 ≤ 2) hω
    exact ne_top_of_le_ne_top (by simp) hle
  have h2 : markovChainLaw (Measure.dirac (0 : ℤ)) biasedIntegerWalk S2 =
      ENNReal.ofReal (4 / 9) := by
    have hS2 : S2 = (fun ω : ℕ → ℤ ↦ ω 2) ⁻¹' ({0} : Set ℤ) := rfl
    rw [hS2, ← Measure.map_apply (measurable_pi_apply 2) (measurableSet_singleton 0),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
    have heven := integerWalk_pow_even_apply_self
      ⟨2 / 3, by norm_num, by norm_num⟩ 1 (0 : ℤ)
    norm_num [biasedIntegerWalk] at heven ⊢
    exact heven
  have hge : ENNReal.ofReal (4 / 9) ≤
      markovChainLaw (Measure.dirac (0 : ℤ)) biasedIntegerWalk
        {ω : ℕ → ℤ | hittingAfter (fun n ω ↦ ω n) ({0} : Set ℤ) 1 ω ≠ ⊤} :=
    h2 ▸ measure_mono hsub
  exact ⟨hge, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hge⟩

end ErrataWitnesses

end

end Papers.arxiv_2405_16359
