module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00571.WordGFSeries

/-!
# Exact Distribution and Generating Functions of Unified Multi-State Runs

This module establishes the main exact-distribution theorems of Section 2 of `arXiv:2410.00571v1`:
1. Analytic rational generating functions `rightEndGeneralGF`, `rightEndGeneralCompGF`,
   `rightEndUnifiedGF`, `rightEndUnifiedCompGF`, `generalRunDoubleGF`, and `unifiedRunDoubleGF` for
   general `(ℓ, kOpt)`-runs (`1 ≤ m` for right-end series, `2 ≤ m` for double GFs) and the
   specializations to two-state, unified, at-least, exact, at-most, and unbounded-last runs.
2. Initial conditions and exact PGF, PMF, and non-central moment recurrences summed over all $2^m$
   subsets of `Fin m` (`subsetDeg` / `subsetWeight`).
3. Canonical multi-state probability space corollaries instantiated on `multiStateIIDMeasure`.

## Main declarations

* `Papers.«arxiv-2410.00571».rightEndGeneralGF_eq`,
  `Papers.«arxiv-2410.00571».rightEndGeneralCompGF_eq`,
  `Papers.«arxiv-2410.00571».rightEndUnifiedGF_eq`,
  `Papers.«arxiv-2410.00571».rightEndUnifiedCompGF_eq`,
  `Papers.«arxiv-2410.00571».rightEndAtLeastGF_eq`,
  `Papers.«arxiv-2410.00571».rightEndAtLeastCompGF_eq`: analytic rational generating functions for
  right-end run events and complements.
* `Papers.«arxiv-2410.00571».generalRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».unifiedRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».twoStateUnifiedRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».twoStateAtLeastRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».twoStateExactRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».twoStateAtMostRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».twoStateBoundedUnboundedRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».atLeastRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».exactRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».atMostRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».unboundedLastRunDoubleGF_eq`: analytic rational double generating
  functions for unified runs and all named special cases.
* `Papers.«arxiv-2410.00571».unifiedRunPGF_eq_one_of_lt`,
  `Papers.«arxiv-2410.00571».unifiedRunPMF_zero_zero`,
  `Papers.«arxiv-2410.00571».unifiedRunPMF_zero_of_lt`,
  `Papers.«arxiv-2410.00571».unifiedRunPMF_eq_zero_of_pos_of_lt`,
  `Papers.«arxiv-2410.00571».unifiedRunMoment_zero`,
  `Papers.«arxiv-2410.00571».unifiedRunMoment_eq_zero_of_pos_of_lt`,
  `Papers.«arxiv-2410.00571».unifiedRunPGF_recurrence`,
  `Papers.«arxiv-2410.00571».unifiedRunPMF_recurrence`,
  `Papers.«arxiv-2410.00571».unifiedRunMoment_recurrence`: initial conditions and exact PGF, PMF,
  and moment recurrences.
* `Papers.«arxiv-2410.00571».multiStateIID_unifiedRunDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».multiStateIID_rightEndUnifiedGF_eq`,
  `Papers.«arxiv-2410.00571».multiStateIID_unifiedRunPGF_recurrence`,
  `Papers.«arxiv-2410.00571».multiStateIID_unifiedRunPMF_recurrence`,
  `Papers.«arxiv-2410.00571».multiStateIID_unifiedRunMoment_recurrence`: canonical IID
  specializations.

## Source correspondence

* Section 2 (`\label{11:dgf}`, `\label{11:th1}`, `\label{11:dgf1}`, `\label{11:eq2}`,
  `\label{11:eq3}`, `\label{11:eq4}`, `\label{11:eq5}`, `\label{11:th2}`, `\label{11:eq12}`,
  `\label{11:th3}`, `\label{11:cor1}`, `\label{11:eq21}`, `\label{11:cor2}`, `\label{11:41}`,
  `\label{11:cor3}` of `arXiv:2410.00571v1`).
-/

public section

namespace Papers.arxiv_2410_00571

open MeasureTheory ProbabilityTheory

/-! ### Part 1: Analytic Right-End and Double Generating Functions on Arbitrary IID Spaces -/

section AnalyticGF

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma abs_rightEnd_coeff_le_one {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    |PowerSeries.coeff n (rightEndGeneralGFSeries μ m ℓ kOpt ξ)| ≤ 1 := by
  rw [coeff_rightEndGeneralGFSeries, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma abs_rightEndComp_coeff_le_one {m : ℕ} (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    |PowerSeries.coeff n (rightEndGeneralCompGFSeries μ m ℓ kOpt ξ)| ≤ 1 := by
  rw [coeff_rightEndGeneralCompGFSeries]
  split_ifs
  · simp
  · rw [abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma abs_generalRunPGF_le {m : ℕ} {ξ : ℕ → Ω → Fin m} (hmeas : ∀ t, Measurable (ξ t))
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) (n : ℕ) (w : ℝ) :
    |generalRunPGF μ m ℓ kOpt ξ n w| ≤ (max 1 |w|) ^ n := by
  rw [generalRunPGF_eq_integral μ ℓ kOpt hmeas n w]
  calc
    |∫ ω, w ^ generalRunRV m ℓ kOpt ξ n ω ∂μ|
        ≤ ∫ ω, |w ^ generalRunRV m ℓ kOpt ξ n ω| ∂μ :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _, (max 1 |w|) ^ n ∂μ := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
        · exact Filter.Eventually.of_forall fun ω ↦ abs_nonneg _
        · filter_upwards with ω
          rw [abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg w) (le_max_right 1 |w|) _).trans
            (pow_le_pow_right₀ (le_max_left 1 |w|) (generalRunRV_le m ℓ kOpt ξ n ω))
    _ = (max 1 |w|) ^ n := by simp

private lemma summable_generalRunDoubleGF {m : ℕ} {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    Summable (fun n ↦ PowerSeries.coeff n (generalRunDoubleGFSeries μ m ℓ kOpt ξ w) * z ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one
    (mul_nonneg (le_trans zero_le_one (le_max_left 1 |w|)) (abs_nonneg z)) hwz) fun n ↦ ?_
  rw [coeff_generalRunDoubleGFSeries, Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (abs_generalRunPGF_le μ hmeas ℓ kOpt n w)
    (pow_nonneg (abs_nonneg z) n)

private lemma eval_rightEndDenPoly_ne_zero {m : ℕ} {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t))
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {z : ℝ} (hz : |z| < 1) :
    (rightEndDenPoly m p).eval z ≠ 0 := by
  rw [eval_rightEndDenPoly, sum_prob_eq_one_of_iid μ hmeas hprob, one_mul]
  refine mul_ne_zero (sub_ne_zero.mpr ?_)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr ?_)
  · linarith [(abs_lt.mp hz).2]
  · have hp0 : 0 ≤ p i := prob_nonneg_of_iid μ hprob i
    have hp1 : p i ≤ 1 := prob_le_one_of_iid μ hprob i
    have hlt : |p i * z| < 1 := by
      rw [abs_mul, abs_of_nonneg hp0]
      nlinarith [abs_nonneg z, (abs_lt.mp hz).1, (abs_lt.mp hz).2]
    linarith [(abs_lt.mp hlt).2]

private lemma eval_internalFactorPoly_pos {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {z : ℝ} (hz : |z| < 1) :
    0 < (internalFactorPoly m p).eval z := by
  rw [eval_internalFactorPoly]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hp0 : 0 ≤ p i := prob_nonneg_of_iid μ hprob i
  have hp1 : p i ≤ 1 := prob_le_one_of_iid μ hprob i
  have hlt : |p i * z| < 1 := by
    rw [abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg z, (abs_lt.mp hz).1, (abs_lt.mp hz).2]
  linarith [(abs_lt.mp hlt).2]

private lemma eval_generalDoubleGFDenPoly_ne_zero {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) {w z : ℝ}
    (hwz : max 1 |w| * |z| < 1) :
    (generalDoubleGFDenPoly m p ℓ kOpt w).eval z ≠ 0 := by
  have hz : |z| < 1 := by
    nlinarith [le_max_left 1 |w|, abs_nonneg z]
  have hser : (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries *
        generalRunDoubleGFSeries μ m ℓ kOpt ξ w =
      (internalFactorPoly m p).toPowerSeries := by
    rw [generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob, mul_comm]
    exact wordDoubleGFSeries_mul_den_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk w
  have hmul := tsum_coeff_mul_eval_eq_of_poly_mul hser
    (summable_generalRunDoubleGF μ hmeas ℓ kOpt hwz)
  have hpos : 0 < (internalFactorPoly m p).eval z := eval_internalFactorPoly_pos μ hprob hz
  intro hzero
  rw [hzero, mul_zero] at hmul
  exact hpos.ne' hmul.symm

/-- Right-end generating function $Y_m(z) = \sum_{n=0}^\infty P(E_n) z^n$ for a general
`(ℓ, kOpt)`-run (`1 ≤ m`) equals `generalRunProdPoly / rightEndDenPoly` for `|z| < 1`. -/
theorem rightEndGeneralGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) {z : ℝ} (hz : |z| < 1) :
    rightEndGeneralGF μ m ℓ kOpt ξ z =
      (generalRunProdPoly m p ℓ kOpt).eval z / (rightEndDenPoly m p).eval z := by
  have hser : (rightEndDenPoly m p).toPowerSeries * rightEndGeneralGFSeries μ m ℓ kOpt ξ =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    rw [rightEndGeneralGFSeries_eq_wordRightEndGFSeries μ hmeas hindep hprob,
      wordRightEndGFSeries_eq hm p hℓ hℓk, mul_comm, mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero m p),
      mul_one]
  have hsum : Summable (fun n ↦
      PowerSeries.coeff n (rightEndGeneralGFSeries μ m ℓ kOpt ξ) * z ^ n) :=
    summable_coeff_mul_pow_of_le_const ⟨1, abs_rightEnd_coeff_le_one μ ℓ kOpt ξ⟩ hz
  have heval := tsum_coeff_eq_div_of_poly_mul hser hsum
    (eval_rightEndDenPoly_ne_zero μ hmeas hprob hz)
  simpa [rightEndGeneralGF_def] using heval

/-- Complement right-end generating function $N_m(z) = \sum_{n=1}^\infty P(E_n^c) z^n$ for a
general `(ℓ, kOpt)`-run (`1 ≤ m`) equals
`(z * ∏_{i=2}^m (1 - p_i z) - generalRunProdPoly) / rightEndDenPoly` for `|z| < 1`. -/
theorem rightEndGeneralCompGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) {z : ℝ} (hz : |z| < 1) :
    rightEndGeneralCompGF μ m ℓ kOpt ξ z =
      (z * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z)) -
        (generalRunProdPoly m p ℓ kOpt).eval z) / (rightEndDenPoly m p).eval z := by
  have hser : (rightEndDenPoly m p).toPowerSeries * rightEndGeneralCompGFSeries μ m ℓ kOpt ξ =
      (Polynomial.C (∑ i : Fin m, p i) * Polynomial.X *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (1 - Polynomial.C (p i) * Polynomial.X)) -
        generalRunProdPoly m p ℓ kOpt).toPowerSeries := by
    rw [rightEndGeneralCompGFSeries_eq_wordRightEndCompGFSeries μ hmeas hindep hprob,
      wordRightEndCompGFSeries_eq hm p hℓ hℓk, mul_comm, mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero m p),
      mul_one]
  have hsum : Summable (fun n ↦
      PowerSeries.coeff n (rightEndGeneralCompGFSeries μ m ℓ kOpt ξ) * z ^ n) :=
    summable_coeff_mul_pow_of_le_const ⟨1, abs_rightEndComp_coeff_le_one μ ℓ kOpt ξ⟩ hz
  have heval := tsum_coeff_eq_div_of_poly_mul hser hsum
    (eval_rightEndDenPoly_ne_zero μ hmeas hprob hz)
  have hps : ∑ i : Fin m, p i = 1 := sum_prob_eq_one_of_iid μ hmeas hprob
  have hnum : (Polynomial.C (∑ i : Fin m, p i) * Polynomial.X *
        (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
          (1 - Polynomial.C (p i) * Polynomial.X)) -
        generalRunProdPoly m p ℓ kOpt).eval z =
      z * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z)) -
        (generalRunProdPoly m p ℓ kOpt).eval z := by
    simp [hps, Polynomial.eval_prod]
  rw [hnum] at heval
  simpa [rightEndGeneralCompGF_def] using heval

/-- Right-end generating function $Y_m(z)$ for a unified `(ℓ, k)`-run (`1 ≤ m`) for `|z| < 1`. -/
theorem rightEndUnifiedGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {z : ℝ} (hz : |z| < 1) :
    rightEndUnifiedGF μ m ℓ k ξ z =
      (runProdPoly m p ℓ k).eval z / (rightEndDenPoly m p).eval z := by
  simpa [rightEndUnifiedGF_def] using
    rightEndGeneralGF_eq μ hm hmeas hindep hprob hℓ
      (kOpt := fun i ↦ some (k i)) (fun i k' hk' ↦ by cases hk'; exact hℓk i) hz

/-- Complement right-end generating function $N_m(z)$ for a unified `(ℓ, k)`-run (`1 ≤ m`) for
`|z| < 1`. -/
theorem rightEndUnifiedCompGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {z : ℝ} (hz : |z| < 1) :
    rightEndUnifiedCompGF μ m ℓ k ξ z =
      (z * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z)) -
        (runProdPoly m p ℓ k).eval z) / (rightEndDenPoly m p).eval z := by
  simpa [rightEndUnifiedCompGF_def] using
    rightEndGeneralCompGF_eq μ hm hmeas hindep hprob hℓ
      (kOpt := fun i ↦ some (k i)) (fun i k' hk' ↦ by cases hk'; exact hℓk i) hz

/-- Right-end generating function $Y_m(z)$ for an at-least `(ℓ_1, ..., ℓ_m)`-run (`kOpt ≡ none`,
`1 ≤ m`) for `|z| < 1`. -/
theorem rightEndAtLeastGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {z : ℝ} (hz : |z| < 1) :
    rightEndGeneralGF μ m ℓ (fun _ ↦ none) ξ z =
      (∏ i : Fin m, (p i * z) ^ ℓ i) / (rightEndDenPoly m p).eval z := by
  rw [rightEndGeneralGF_eq μ hm hmeas hindep hprob hℓ (fun _ _ h ↦ by simp at h) hz,
    eval_generalRunProdPoly]

/-- Complement right-end generating function $N_m(z)$ for an at-least `(ℓ_1, ..., ℓ_m)`-run
(`kOpt ≡ none`, `1 ≤ m`) for `|z| < 1`. -/
theorem rightEndAtLeastCompGF_eq {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {z : ℝ} (hz : |z| < 1) :
    rightEndGeneralCompGF μ m ℓ (fun _ ↦ none) ξ z =
      (z * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z)) -
        ∏ i : Fin m, (p i * z) ^ ℓ i) / (rightEndDenPoly m p).eval z := by
  rw [rightEndGeneralCompGF_eq μ hm hmeas hindep hprob hℓ (fun _ _ h ↦ by simp at h) hz,
    eval_generalRunProdPoly]

/-- Analytic double generating function identity for a general `(ℓ, kOpt)`-run (`2 ≤ m`): whenever
`max 1 |w| * |z| < 1`, `generalRunDoubleGF` equals `internalFactorPoly / generalDoubleGFDenPoly`.
-/
theorem generalRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) {w z : ℝ}
    (hwz : max 1 |w| * |z| < 1) :
    generalRunDoubleGF μ m ℓ kOpt ξ w z =
      (internalFactorPoly m p).eval z / (generalDoubleGFDenPoly m p ℓ kOpt w).eval z := by
  have hser : (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries *
        generalRunDoubleGFSeries μ m ℓ kOpt ξ w =
      (internalFactorPoly m p).toPowerSeries := by
    rw [generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob, mul_comm]
    exact wordDoubleGFSeries_mul_den_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk w
  have heval := tsum_coeff_eq_div_of_poly_mul hser
    (summable_generalRunDoubleGF μ hmeas ℓ kOpt hwz)
    (eval_generalDoubleGFDenPoly_ne_zero μ hm hmeas hindep hprob hℓ hℓk hwz)
  simpa [generalRunDoubleGF_def] using heval

/-- Analytic double generating function $\Phi_m(w, z)$ of a unified `(ℓ, k)`-run (`2 ≤ m`) for
`max 1 |w| * |z| < 1`:
$$\Phi_m(w, z) = \frac{\prod_{i=2}^{m-1}(1 - p_i z)}{(1 - z)\prod_{i=2}^{m-1}(1 - p_i z) -
  (w - 1)\prod_{i=1}^m ((p_i z)^{\ell_i} - (p_i z)^{k_i + 1})}.$$ -/
theorem unifiedRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ m ℓ k ξ w z =
      (internalFactorPoly m p).eval z / (doubleGFDenPoly m p ℓ k w).eval z := by
  simpa [unifiedRunDoubleGF_def] using
    generalRunDoubleGF_eq μ hm hmeas hindep hprob hℓ
      (kOpt := fun i ↦ some (k i)) (fun i k' hk' ↦ by cases hk'; exact hℓk i) hwz

private lemma eval_internalFactorPoly_two (p : Fin 2 → ℝ) (z : ℝ) :
    (internalFactorPoly 2 p).eval z = 1 := by
  rw [eval_internalFactorPoly]
  exact Finset.prod_eq_one fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega

/-- Two-state (`m = 2`) double generating function of a unified `((ℓ 0, ℓ 1), (k 0, k 1))`-run
for `max 1 |w| * |z| < 1`. -/
theorem twoStateUnifiedRunDoubleGF_eq {ξ : ℕ → Ω → Fin 2} {p : Fin 2 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin 2 → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ 2 ℓ k ξ w z =
      1 / (1 - z - (w - 1) * ((p 0 * z) ^ ℓ 0 - (p 0 * z) ^ (k 0 + 1)) *
        ((p 1 * z) ^ ℓ 1 - (p 1 * z) ^ (k 1 + 1))) := by
  have hden_eq : (doubleGFDenPoly 2 p ℓ k w).eval z =
      1 - z - (w - 1) * ((p 0 * z) ^ ℓ 0 - (p 0 * z) ^ (k 0 + 1)) *
        ((p 1 * z) ^ ℓ 1 - (p 1 * z) ^ (k 1 + 1)) := by
    rw [eval_doubleGFDenPoly]
    have hfilt : (Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1 ∧ i.1 + 1 < 2)) = ∅ := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.prod_empty, mul_one, Fin.prod_univ_two]; ring
  rw [unifiedRunDoubleGF_eq μ le_rfl hmeas hindep hprob hℓ hℓk hwz, eval_internalFactorPoly_two,
    hden_eq]

/-- Analytic double generating function for the at-least `(ℓ_1, ..., ℓ_m)`-run (`kOpt ≡ none`) when
`2 ≤ m` and `max 1 |w| * |z| < 1`. -/
theorem atLeastRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    generalRunDoubleGF μ m ℓ (fun _ ↦ none) ξ w z =
      (internalFactorPoly m p).eval z /
        ((1 - z) * (internalFactorPoly m p).eval z - (w - 1) * ∏ i : Fin m, (p i * z) ^ ℓ i) := by
  have hden_eq : (generalDoubleGFDenPoly m p ℓ (fun _ ↦ none) w).eval z =
      (1 - z) * (internalFactorPoly m p).eval z - (w - 1) * ∏ i : Fin m, (p i * z) ^ ℓ i := by
    simp [generalDoubleGFDenPoly_def]
  rw [generalRunDoubleGF_eq μ hm hmeas hindep hprob hℓ (fun _ _ h ↦ by simp at h) hwz, hden_eq]

/-- Analytic double generating function for the exact `(k_1, ..., k_m)`-run (`ℓ = k`) when `2 ≤ m`
and `max 1 |w| * |z| < 1`. -/
theorem exactRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {k : Fin m → ℕ}
    (hk : ∀ i, 1 ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ m k k ξ w z =
      (internalFactorPoly m p).eval z /
        ((1 - z) * (internalFactorPoly m p).eval z -
          (w - 1) * ∏ i : Fin m, ((p i * z) ^ k i * (1 - p i * z))) := by
  have hprod : ∏ i : Fin m, ((p i * z) ^ k i - (p i * z) ^ (k i + 1)) =
      ∏ i : Fin m, ((p i * z) ^ k i * (1 - p i * z)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  have hden_eq : (doubleGFDenPoly m p k k w).eval z =
      (1 - z) * (internalFactorPoly m p).eval z -
        (w - 1) * ∏ i : Fin m, ((p i * z) ^ k i * (1 - p i * z)) := by
    rw [← hprod, doubleGFDenPoly_def]
    simp
  rw [unifiedRunDoubleGF_eq μ hm hmeas hindep hprob hk (fun _ ↦ le_rfl) hwz, hden_eq]

/-- Analytic double generating function for the at-most `(k_1, ..., k_m)`-run (`ℓ ≡ 1`, `1 ≤ k i`)
when `2 ≤ m` and `max 1 |w| * |z| < 1`. -/
theorem atMostRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {k : Fin m → ℕ}
    (hk : ∀ i, 1 ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ m (fun _ ↦ 1) k ξ w z =
      (internalFactorPoly m p).eval z /
        ((1 - z) * (internalFactorPoly m p).eval z -
          (w - 1) * ∏ i : Fin m, (p i * z * (1 - (p i * z) ^ k i))) := by
  have hprod : ∏ i : Fin m, (p i * z - (p i * z) ^ (k i + 1)) =
      ∏ i : Fin m, (p i * z * (1 - (p i * z) ^ k i)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ]; ring
  have hden_eq : (doubleGFDenPoly m p (fun _ ↦ 1) k w).eval z =
      (1 - z) * (internalFactorPoly m p).eval z -
        (w - 1) * ∏ i : Fin m, (p i * z * (1 - (p i * z) ^ k i)) := by
    rw [← hprod, doubleGFDenPoly_def]
    simp
  rw [unifiedRunDoubleGF_eq μ hm hmeas hindep hprob (fun _ ↦ le_rfl) hk hwz, hden_eq]

/-- Two-state (`m = 2`) double generating function for the at-least `(ℓ 0, ℓ 1)`-run
(`kOpt ≡ none`) for `max 1 |w| * |z| < 1`. -/
theorem twoStateAtLeastRunDoubleGF_eq {ξ : ℕ → Ω → Fin 2} {p : Fin 2 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin 2 → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    generalRunDoubleGF μ 2 ℓ (fun _ ↦ none) ξ w z =
      1 / (1 - z - (w - 1) * (p 0 * z) ^ ℓ 0 * (p 1 * z) ^ ℓ 1) := by
  rw [atLeastRunDoubleGF_eq μ le_rfl hmeas hindep hprob hℓ hwz, eval_internalFactorPoly_two,
    Fin.prod_univ_two]
  ring_nf

/-- Two-state (`m = 2`) double generating function for the exact `(k 0, k 1)`-run (`ℓ = k`) for
`max 1 |w| * |z| < 1`. -/
theorem twoStateExactRunDoubleGF_eq {ξ : ℕ → Ω → Fin 2} {p : Fin 2 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {k : Fin 2 → ℕ}
    (hk : ∀ i, 1 ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ 2 k k ξ w z =
      1 / (1 - z - (w - 1) * (1 - p 0 * z) * (1 - p 1 * z) *
        (p 0 * z) ^ k 0 * (p 1 * z) ^ k 1) := by
  rw [exactRunDoubleGF_eq μ le_rfl hmeas hindep hprob hk hwz, eval_internalFactorPoly_two,
    Fin.prod_univ_two]
  congr 1; ring

/-- Two-state (`m = 2`) double generating function for the at-most `(k 0, k 1)`-run (`ℓ ≡ 1`) for
`max 1 |w| * |z| < 1`. -/
theorem twoStateAtMostRunDoubleGF_eq {ξ : ℕ → Ω → Fin 2} {p : Fin 2 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {k : Fin 2 → ℕ}
    (hk : ∀ i, 1 ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ 2 (fun _ ↦ 1) k ξ w z =
      1 / (1 - z - (w - 1) * (p 0 * z) * (p 1 * z) *
        (1 - (p 0 * z) ^ k 0) * (1 - (p 1 * z) ^ k 1)) := by
  rw [atMostRunDoubleGF_eq μ le_rfl hmeas hindep hprob hk hwz, eval_internalFactorPoly_two,
    Fin.prod_univ_two]
  congr 1; ring

/-- Two-state (`m = 2`) double generating function for a bounded first block `ℓ 0 ≤ r 0 ≤ k₀`
followed by an unbounded second block `ℓ 1 ≤ r 1` (`kOpt = ![some k₀, none]`) for
`max 1 |w| * |z| < 1`. -/
theorem twoStateBoundedUnboundedRunDoubleGF_eq {ξ : ℕ → Ω → Fin 2} {p : Fin 2 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin 2 → ℕ} {k₀ : ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ℓ 0 ≤ k₀) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    generalRunDoubleGF μ 2 ℓ ![some k₀, none] ξ w z =
      1 / (1 - z - (w - 1) * (p 0 * z) ^ ℓ 0 * (p 1 * z) ^ ℓ 1 *
        (1 - (p 0 * z) ^ (k₀ - ℓ 0 + 1))) := by
  have hℓk_opt : ∀ (i : Fin 2) (k : ℕ), (![some k₀, none] : Fin 2 → Option ℕ) i = some k →
      ℓ i ≤ k := by
    intro i k
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro hk0
      simp only [Matrix.cons_val_zero, Option.some.injEq] at hk0
      exact hk0 ▸ hℓk
    · intro hk1
      rw [Fin.eq_zero j] at hk1
      simp at hk1
  rw [generalRunDoubleGF_eq μ le_rfl hmeas hindep hprob hℓ hℓk_opt hwz,
    eval_internalFactorPoly_two]
  congr 1
  rw [eval_generalDoubleGFDenPoly]
  have hfilt : (Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ i.1 ∧ i.1 + 1 < 2)) = ∅ := by
    ext i; fin_cases i <;> simp
  have hpow : (p 0 * z) ^ (k₀ + 1) = (p 0 * z) ^ ℓ 0 * (p 0 * z) ^ (k₀ - ℓ 0 + 1) := by
    rw [← pow_add, show ℓ 0 + (k₀ - ℓ 0 + 1) = k₀ + 1 by omega]
  rw [hfilt, Finset.prod_empty, mul_one, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpow]
  ring

/-- Analytic double generating function for a multi-state run (`2 ≤ m`) with bounded first `m - 1`
blocks and unbounded last block (`unboundedLastOpt k`) for `max 1 |w| * |z| < 1`. -/
theorem unboundedLastRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    generalRunDoubleGF μ m ℓ (unboundedLastOpt k) ξ w z =
      (internalFactorPoly m p).eval z /
        (generalDoubleGFDenPoly m p ℓ (unboundedLastOpt k) w).eval z :=
  generalRunDoubleGF_eq μ hm hmeas hindep hprob hℓ
    (fun i k' hk' ↦ by
      by_cases hi : i.1 + 1 < m
      · rw [unboundedLastOpt_of_lt k hi, Option.some.injEq] at hk'
        subst hk'; exact hℓk i
      · simp [unboundedLastOpt_of_not_lt k hi] at hk')
    hwz

/-! ### Part 2: Exact Recursions for PGFs, PMFs, and Moments -/

end AnalyticGF

section InitialConditions

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Initial condition for PMF: `unifiedRunPMF μ m ℓ k ξ n s = 0` when `s > 0` and `n < ∑ i, ℓ i`. -/
theorem unifiedRunPMF_eq_zero_of_pos_of_lt {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n s : ℕ} (hs : 0 < s) (hn : n < ∑ i : Fin m, ℓ i) :
    unifiedRunPMF μ m ℓ k ξ n s = 0 := by
  have hemp : ({ω : Ω | generalRunRV m ℓ (fun i ↦ some (k i)) ξ n ω = s} : Set Ω) = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have h0 := generalRunWordCount_eq_zero_of_lt (ℓ := ℓ) (fun i ↦ some (k i))
      (w := prefixWord ξ n ω) (by simpa [length_prefixWord] using hn)
    rw [generalRunRV_def, h0]
    omega
  rw [unifiedRunPMF_def, generalRunPMF_def, hemp, measureReal_empty]

/-- Initial condition for moments: `unifiedRunMoment μ m ℓ k ξ n r = 0` when `1 ≤ r` and
`n < ∑ i, ℓ i`. -/
theorem unifiedRunMoment_eq_zero_of_pos_of_lt {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n r : ℕ} (hr : 1 ≤ r) (hn : n < ∑ i : Fin m, ℓ i) :
    unifiedRunMoment μ m ℓ k ξ n r = 0 := by
  have h0 : ∀ ω : Ω, (unifiedRunRV m ℓ k ξ n ω : ℝ) ^ r = 0 := fun ω ↦ by
    have hc := generalRunWordCount_eq_zero_of_lt (ℓ := ℓ) (fun i ↦ some (k i))
      (w := prefixWord ξ n ω) (by simpa [length_prefixWord] using hn)
    rw [unifiedRunRV_def, unifiedRunWordCount_def, hc]
    simp [show r ≠ 0 by omega]
  simp [unifiedRunMoment_def, h0]

end InitialConditions

section Recurrences

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Initial condition for PGF: `unifiedRunPGF μ m ℓ k ξ n w = 1` when `n < ∑ i, ℓ i`. -/
theorem unifiedRunPGF_eq_one_of_lt {m : ℕ} {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) {ℓ k : Fin m → ℕ} {n : ℕ} (hn : n < ∑ i : Fin m, ℓ i)
    (w : ℝ) : unifiedRunPGF μ m ℓ k ξ n w = 1 := by
  rw [unifiedRunPGF_def, generalRunPGF_eq_integral μ ℓ (fun i ↦ some (k i)) hmeas n w]
  have h0 : ∀ ω : Ω, generalRunRV m ℓ (fun i ↦ some (k i)) ξ n ω = 0 := fun ω ↦ by
    rw [generalRunRV_def]
    exact generalRunWordCount_eq_zero_of_lt (fun i ↦ some (k i))
      (by simpa [length_prefixWord] using hn)
  simp [h0]

/-- Initial condition for PMF: `unifiedRunPMF μ m ℓ k ξ 0 0 = 1`. -/
theorem unifiedRunPMF_zero_zero {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) :
    unifiedRunPMF μ m ℓ k ξ 0 0 = 1 := by
  have huniv : ({ω : Ω | generalRunRV m ℓ (fun i ↦ some (k i)) ξ 0 ω = 0} : Set Ω) = Set.univ := by
    ext ω; simp [generalRunRV_def]
  rw [unifiedRunPMF_def, generalRunPMF_def, huniv, probReal_univ]

/-- Initial condition for PMF: `unifiedRunPMF μ m ℓ k ξ n 0 = 1` when `n < ∑ i, ℓ i`. -/
theorem unifiedRunPMF_zero_of_lt {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n : ℕ} (hn : n < ∑ i : Fin m, ℓ i) :
    unifiedRunPMF μ m ℓ k ξ n 0 = 1 := by
  have huniv : ({ω : Ω | generalRunRV m ℓ (fun i ↦ some (k i)) ξ n ω = 0} : Set Ω) = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, generalRunRV_def]
    exact generalRunWordCount_eq_zero_of_lt (fun i ↦ some (k i))
      (by simpa [length_prefixWord] using hn)
  rw [unifiedRunPMF_def, generalRunPMF_def, huniv, probReal_univ]

/-- Initial condition for moments: `unifiedRunMoment μ m ℓ k ξ n 0 = 1`. -/
theorem unifiedRunMoment_zero {m : ℕ} (ℓ k : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    unifiedRunMoment μ m ℓ k ξ n 0 = 1 := by
  simp [unifiedRunMoment_def]

/-- Exact recurrence for the probability generating function $\phi_{m,n}(w)$ of a unified
`(ℓ, k)`-run (`2 ≤ m`) for `n ≥ m - 1`, summing over all subsets $S \subseteq \mathrm{Fin}\ m$ with
`subsetDeg ℓ k S ≤ n`. -/
theorem unifiedRunPGF_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n : ℕ} (hn : m - 1 ≤ n) (w : ℝ) :
    unifiedRunPGF μ m ℓ k ξ n w +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunPGF μ m ℓ k ξ (n - j) w) -
        alphaCoeff m p (m - 2) * unifiedRunPGF μ m ℓ k ξ (n - (m - 1)) w =
      (w - 1) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S * unifiedRunPGF μ m ℓ k ξ (n - subsetDeg ℓ k S) w := by
  set Φ := unifiedRunDoubleGFSeries μ m ℓ k ξ w
  have hmul : (doubleGFDenPoly m p ℓ k w).toPowerSeries * Φ =
      (internalFactorPoly m p).toPowerSeries := by
    have hΦ : Φ = generalRunDoubleGFSeries μ m ℓ (fun i ↦ some (k i)) ξ w :=
      unifiedRunDoubleGFSeries_def μ m ℓ k ξ w
    rw [hΦ, generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob, mul_comm]
    exact wordDoubleGFSeries_unified_mul_den_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ hℓk w
  have hcoeff := congrArg (PowerSeries.coeff n) hmul
  rw [doubleGFDenPoly_def, Polynomial.coe_sub, sub_mul, Polynomial.coe_mul (Polynomial.C _),
    mul_assoc, Polynomial.coe_C, map_sub, PowerSeries.coeff_C_mul,
    coeff_one_sub_X_mul_internalFactorPoly_toPowerSeries_mul p hm Φ hn,
    coeff_runProdPoly_toPowerSeries_mul, Polynomial.coeff_coe] at hcoeff
  have hint0 : (internalFactorPoly m p).coeff n = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_internalFactorPoly_le m p).trans_lt (by omega))
  rw [hint0] at hcoeff
  simp only [Φ, coeff_unifiedRunDoubleGFSeries] at hcoeff
  linear_combination hcoeff

/-- Exact PMF recurrence for `unifiedRunPMF μ m ℓ k ξ n s` (`2 ≤ m`, `n ≥ m - 1`), summing over all
subsets $S \subseteq \mathrm{Fin}\ m$ with `subsetDeg ℓ k S ≤ n`. -/
theorem unifiedRunPMF_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n : ℕ} (hn : m - 1 ≤ n) (s : ℕ) :
    unifiedRunPMF μ m ℓ k ξ n s +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunPMF μ m ℓ k ξ (n - j) s) -
        alphaCoeff m p (m - 2) * unifiedRunPMF μ m ℓ k ξ (n - (m - 1)) s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          ((if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ (n - subsetDeg ℓ k S) (s - 1)) -
            unifiedRunPMF μ m ℓ k ξ (n - subsetDeg ℓ k S) s) := by
  let pgfPoly : ℕ → Polynomial ℝ := fun t ↦
    ∑ r ∈ Finset.range (t + 1), Polynomial.monomial r (unifiedRunPMF μ m ℓ k ξ t r)
  have hpgf_eval : ∀ t (w : ℝ), (pgfPoly t).eval w = unifiedRunPGF μ m ℓ k ξ t w := fun t w ↦ by
    rw [unifiedRunPGF_def, generalRunPGF_eq_sum_range]
    simp [pgfPoly, Polynomial.eval_finsetSum, unifiedRunPMF_def]
  have hpgf_coeff : ∀ t r, (pgfPoly t).coeff r = unifiedRunPMF μ m ℓ k ξ t r := fun t r ↦ by
    simp only [pgfPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hrt : r ≤ t
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [hbr]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrt)) hnot
    · have hgt : t < r := Nat.lt_of_not_ge hrt
      rw [Finset.sum_eq_zero, unifiedRunPMF_def,
        generalRunPMF_eq_zero_of_gt μ m ℓ (fun i ↦ some (k i)) ξ hgt]
      intro b hb; simp only [Finset.mem_range] at hb; simp [show b ≠ r by omega]
  have hpoly_eq :
      pgfPoly n +
          (∑ j ∈ Finset.Icc 1 (m - 2),
            Polynomial.C (alphaCoeff m p j - alphaCoeff m p (j - 1)) * pgfPoly (n - j)) -
          Polynomial.C (alphaCoeff m p (m - 2)) * pgfPoly (n - (m - 1)) =
        (Polynomial.X - 1) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
            Polynomial.C (subsetWeight p ℓ k S) * pgfPoly (n - subsetDeg ℓ k S) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun w _ ↦ ?_)
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      hpgf_eval]
    exact unifiedRunPGF_recurrence μ hm hmeas hindep hprob hℓ hℓk hn w
  have hcoeff := congrArg (fun P : Polynomial ℝ ↦ P.coeff s) hpoly_eq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, hpgf_coeff, Finset.mul_sum] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc, mul_comm (Polynomial.X - 1) (Polynomial.C _), mul_assoc,
    Polynomial.coeff_C_mul, sub_mul, one_mul, Polynomial.coeff_sub]
  rcases s with _ | s'
  · simp [hpgf_coeff]
  · simp [Polynomial.coeff_X_mul, hpgf_coeff]

private lemma unifiedRunMoment_recurrence_aux {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n : ℕ} (hn : m - 1 ≤ n) :
    ∀ r : ℕ, 1 ≤ r →
      unifiedRunMoment μ m ℓ k ξ n r +
          (∑ j ∈ Finset.Icc 1 (m - 2),
            (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunMoment μ m ℓ k ξ (n - j) r) -
          alphaCoeff m p (m - 2) * unifiedRunMoment μ m ℓ k ξ (n - (m - 1)) r =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
          subsetWeight p ℓ k S *
            ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
              unifiedRunMoment μ m ℓ k ξ (n - subsetDeg ℓ k S) u := by
  intro r _
  have hlin : ∀ (t : ℕ),
      (∑ s_pmf ∈ Finset.range (t + 1), unifiedRunPMF μ m ℓ k ξ t s_pmf *
          (((s_pmf : ℝ) + 1) ^ r - (s_pmf : ℝ) ^ r)) =
        ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) * unifiedRunMoment μ m ℓ k ξ t u := fun t ↦ by
    have hbin : ∀ a : ℕ, ((a : ℝ) + 1) ^ r - (a : ℝ) ^ r =
        ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) * (a : ℝ) ^ u := fun a ↦ by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
        mul_one]
      have hsub : ∑ u ∈ Finset.range r, (a : ℝ) ^ u * 1 ^ (r - u) * (Nat.choose r u : ℝ) =
          ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) * (a : ℝ) ^ u :=
        Finset.sum_congr rfl fun u _ ↦ by simp [mul_comm]
      linarith [hsub]
    simp_rw [hbin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [unifiedRunMoment_eq_sum_pmf μ ℓ k hmeas t u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s_pmf _ ↦ by ring
  let lhs : ℕ → ℝ := fun s ↦
    unifiedRunPMF μ m ℓ k ξ n s +
      (∑ j ∈ Finset.Icc 1 (m - 2),
        (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunPMF μ m ℓ k ξ (n - j) s) -
      alphaCoeff m p (m - 2) * unifiedRunPMF μ m ℓ k ξ (n - (m - 1)) s
  have hpmf_step : ∀ s, lhs s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          ((if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ (n - subsetDeg ℓ k S) (s - 1)) -
            unifiedRunPMF μ m ℓ k ξ (n - subsetDeg ℓ k S) s) :=
    unifiedRunPMF_recurrence μ hm hmeas hindep hprob hℓ hℓk hn
  have hsum_lhs : ∑ s ∈ Finset.range (n + 1), lhs s * (s : ℝ) ^ r =
      unifiedRunMoment μ m ℓ k ξ n r +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunMoment μ m ℓ k ξ (n - j) r) -
        alphaCoeff m p (m - 2) * unifiedRunMoment μ m ℓ k ξ (n - (m - 1)) r := by
    have hmom_ext : ∀ t, t ≤ n →
        ∑ s ∈ Finset.range (n + 1), unifiedRunPMF μ m ℓ k ξ t s * (s : ℝ) ^ r =
          unifiedRunMoment μ m ℓ k ξ t r := fun t ht ↦ by
      rw [unifiedRunMoment_eq_sum_pmf μ ℓ k hmeas t r]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ht))]
      · refine Finset.sum_congr rfl fun s _ ↦ by ring
      · intro s _ hnot
        rw [Finset.mem_range, not_lt] at hnot
        rw [unifiedRunPMF_def, generalRunPMF_eq_zero_of_gt μ m ℓ (fun i ↦ some (k i)) ξ hnot,
          zero_mul]
    have hsplit_lhs : ∑ s ∈ Finset.range (n + 1), lhs s * (s : ℝ) ^ r =
        (∑ s ∈ Finset.range (n + 1), unifiedRunPMF μ m ℓ k ξ n s * (s : ℝ) ^ r) +
          (∑ s ∈ Finset.range (n + 1),
            (∑ j ∈ Finset.Icc 1 (m - 2),
              (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunPMF μ m ℓ k ξ (n - j) s) *
            (s : ℝ) ^ r) -
          ∑ s ∈ Finset.range (n + 1),
            (alphaCoeff m p (m - 2) * unifiedRunPMF μ m ℓ k ξ (n - (m - 1)) s) * (s : ℝ) ^ r := by
      simp only [lhs, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hj_eq : ∑ s ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.Icc 1 (m - 2),
            (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunPMF μ m ℓ k ξ (n - j) s) *
          (s : ℝ) ^ r =
        ∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunMoment μ m ℓ k ξ (n - j) r := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hmom_ext (n - j) (Nat.sub_le n j)]
    have hlast_eq : ∑ s ∈ Finset.range (n + 1),
          (alphaCoeff m p (m - 2) * unifiedRunPMF μ m ℓ k ξ (n - (m - 1)) s) * (s : ℝ) ^ r =
        alphaCoeff m p (m - 2) * unifiedRunMoment μ m ℓ k ξ (n - (m - 1)) r := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hmom_ext (n - (m - 1)) (Nat.sub_le n (m - 1))]
    rw [hsplit_lhs, hmom_ext n le_rfl, hj_eq, hlast_eq]
  rw [← hsum_lhs]
  simp_rw [hpmf_step, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_le : subsetDeg ℓ k S ≤ n := (Finset.mem_filter.mp hS).2
  set t := n - subsetDeg ℓ k S
  have ht_pos : 1 ≤ subsetDeg ℓ k S := by
    have hm1 : 1 ≤ ∑ i : Fin m, ℓ i := by
      calc
        1 ≤ ℓ ⟨0, by omega⟩ := hℓ _
        _ ≤ ∑ i : Fin m, ℓ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    exact hm1.trans (le_subsetDeg hℓk S)
  have ht_lt : t < n := by omega
  have hshift :
      ∑ s ∈ Finset.range (n + 1),
          (subsetWeight p ℓ k S *
            ((if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ t (s - 1)) -
              unifiedRunPMF μ m ℓ k ξ t s)) * (s : ℝ) ^ r =
        subsetWeight p ℓ k S *
          ∑ s_pmf ∈ Finset.range (t + 1),
            unifiedRunPMF μ m ℓ k ξ t s_pmf * (((s_pmf : ℝ) + 1) ^ r - (s_pmf : ℝ) ^ r) := by
    have hsplit : ∑ s ∈ Finset.range (n + 1),
          (subsetWeight p ℓ k S *
            ((if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ t (s - 1)) -
              unifiedRunPMF μ m ℓ k ξ t s)) * (s : ℝ) ^ r =
        subsetWeight p ℓ k S *
          ((∑ s ∈ Finset.range (n + 1),
              (if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ t (s - 1)) * (s : ℝ) ^ r) -
            (∑ s ∈ Finset.range (n + 1), unifiedRunPMF μ m ℓ k ξ t s * (s : ℝ) ^ r)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit]
    congr 1
    have hsum1 : ∑ s ∈ Finset.range (n + 1),
          (if s = 0 then 0 else unifiedRunPMF μ m ℓ k ξ t (s - 1)) * (s : ℝ) ^ r =
        ∑ a ∈ Finset.range n, unifiedRunPMF μ m ℓ k ξ t a * ((a : ℝ) + 1) ^ r := by
      rw [Finset.sum_range_succ']
      simp [Nat.cast_add, Nat.cast_one]
    have htrim1 : ∑ a ∈ Finset.range n, unifiedRunPMF μ m ℓ k ξ t a * ((a : ℝ) + 1) ^ r =
        ∑ a ∈ Finset.range (t + 1), unifiedRunPMF μ m ℓ k ξ t a * ((a : ℝ) + 1) ^ r := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ n))]
      intro a _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [unifiedRunPMF_def, generalRunPMF_eq_zero_of_gt μ m ℓ (fun i ↦ some (k i)) ξ hnot,
        zero_mul]
    have htrim2 : ∑ s ∈ Finset.range (n + 1), unifiedRunPMF μ m ℓ k ξ t s * (s : ℝ) ^ r =
        ∑ a ∈ Finset.range (t + 1), unifiedRunPMF μ m ℓ k ξ t a * (a : ℝ) ^ r := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ht_lt.le))]
      intro a _ hnot
      rw [Finset.mem_range, not_lt] at hnot
      rw [unifiedRunPMF_def, generalRunPMF_eq_zero_of_gt μ m ℓ (fun i ↦ some (k i)) ξ hnot,
        zero_mul]
    rw [hsum1, htrim1, htrim2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hshift, hlin t]

/-- Exact moment recurrence for `unifiedRunMoment μ m ℓ k ξ n r` (`2 ≤ m`, `r ≥ 1`, `n ≥ m - 1`),
relating the `r`-th non-central moment to lower-order moments on shifted prefixes
`n - subsetDeg ℓ k S` across all subsets $S \subseteq \mathrm{Fin}\ m$. -/
theorem unifiedRunMoment_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n r : ℕ} (hr : 1 ≤ r) (hn : m - 1 ≤ n) :
    unifiedRunMoment μ m ℓ k ξ n r +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * unifiedRunMoment μ m ℓ k ξ (n - j) r) -
        alphaCoeff m p (m - 2) * unifiedRunMoment μ m ℓ k ξ (n - (m - 1)) r =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
            unifiedRunMoment μ m ℓ k ξ (n - subsetDeg ℓ k S) u :=
  unifiedRunMoment_recurrence_aux μ hm hmeas hindep hprob hℓ hℓk hn r hr

end Recurrences

/-! ### Part 3: Canonical Multi-State IID Probability Space Specializations -/

section CanonicalIID

/-- Specialization of `rightEndUnifiedGF_eq` to the canonical infinite IID multi-state space
`(ℕ → Fin m, multiStateIIDMeasure p hp_nonneg hp_sum)`. -/
theorem multiStateIID_rightEndUnifiedGF_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {z : ℝ} (hz : |z| < 1) :
    rightEndUnifiedGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) z =
      (runProdPoly m p ℓ k).eval z / (rightEndDenPoly m p).eval z :=
  rightEndUnifiedGF_eq (multiStateIIDMeasure p hp_nonneg hp_sum) hm measurable_multiStateCoord
    (iIndepFun_multiStateCoord p hp_nonneg hp_sum)
    (measureReal_multiStateCoord_eq p hp_nonneg hp_sum) hℓ hℓk hz

/-- Specialization of `unifiedRunDoubleGF_eq` to the canonical infinite IID multi-state space
`(ℕ → Fin m, multiStateIIDMeasure p hp_nonneg hp_sum)`. -/
theorem multiStateIID_unifiedRunDoubleGF_eq {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) w z =
      (internalFactorPoly m p).eval z / (doubleGFDenPoly m p ℓ k w).eval z :=
  unifiedRunDoubleGF_eq (multiStateIIDMeasure p hp_nonneg hp_sum) hm measurable_multiStateCoord
    (iIndepFun_multiStateCoord p hp_nonneg hp_sum)
    (measureReal_multiStateCoord_eq p hp_nonneg hp_sum) hℓ hℓk hwz

/-- Specialization of `unifiedRunPGF_recurrence` to the canonical infinite IID multi-state space.
-/
theorem multiStateIID_unifiedRunPGF_recurrence {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n : ℕ} (hn : m - 1 ≤ n) (w : ℝ) :
    unifiedRunPGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) n w +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
            unifiedRunPGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) (n - j)
              w) -
        alphaCoeff m p (m - 2) *
          unifiedRunPGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
            (n - (m - 1)) w =
      (w - 1) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          unifiedRunPGF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
            (n - subsetDeg ℓ k S) w :=
  unifiedRunPGF_recurrence (multiStateIIDMeasure p hp_nonneg hp_sum) hm measurable_multiStateCoord
    (iIndepFun_multiStateCoord p hp_nonneg hp_sum)
    (measureReal_multiStateCoord_eq p hp_nonneg hp_sum) hℓ hℓk hn w

/-- Specialization of `unifiedRunPMF_recurrence` to the canonical infinite IID multi-state space.
-/
theorem multiStateIID_unifiedRunPMF_recurrence {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n : ℕ} (hn : m - 1 ≤ n) (s : ℕ) :
    unifiedRunPMF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) n s +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
            unifiedRunPMF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) (n - j)
              s) -
        alphaCoeff m p (m - 2) *
          unifiedRunPMF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
            (n - (m - 1)) s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          ((if s = 0 then 0 else
              unifiedRunPMF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
                (n - subsetDeg ℓ k S) (s - 1)) -
            unifiedRunPMF (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
              (n - subsetDeg ℓ k S) s) :=
  unifiedRunPMF_recurrence (multiStateIIDMeasure p hp_nonneg hp_sum) hm measurable_multiStateCoord
    (iIndepFun_multiStateCoord p hp_nonneg hp_sum)
    (measureReal_multiStateCoord_eq p hp_nonneg hp_sum) hℓ hℓk hn s

/-- Specialization of `unifiedRunMoment_recurrence` to the canonical infinite IID multi-state
space. -/
theorem multiStateIID_unifiedRunMoment_recurrence {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) {ℓ k : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) {n r : ℕ} (hr : 1 ≤ r) (hn : m - 1 ≤ n) :
    unifiedRunMoment (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t) n r +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
            unifiedRunMoment (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
              (n - j) r) -
        alphaCoeff m p (m - 2) *
          unifiedRunMoment (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
            (n - (m - 1)) r =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ k S ≤ n),
        subsetWeight p ℓ k S *
          ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
            unifiedRunMoment (multiStateIIDMeasure p hp_nonneg hp_sum) m ℓ k (fun t ω ↦ ω t)
              (n - subsetDeg ℓ k S) u :=
  unifiedRunMoment_recurrence (multiStateIIDMeasure p hp_nonneg hp_sum) hm
    measurable_multiStateCoord (iIndepFun_multiStateCoord p hp_nonneg hp_sum)
    (measureReal_multiStateCoord_eq p hp_nonneg hp_sum) hℓ hℓk hr hn

end CanonicalIID

end Papers.arxiv_2410_00571
