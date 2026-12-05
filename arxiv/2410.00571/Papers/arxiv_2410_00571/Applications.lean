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

public import Papers.arxiv_2410_00571.ExactDistribution

/-!
# Limit Transitions, Recurrence Witnesses, and DNA Frequent-Pattern Applications

This module completes the Section 2 limit and recurrence analysis and formalizes Section 4 of
`arXiv:2410.00571v1`:
1. Rigorous analytic $k_i \to \infty$ limit theorems (`tendsto_unifiedRunDoubleGF_atLeast`,
   `tendsto_rightEndUnifiedGF_atLeast`, `tendsto_rightEndUnifiedCompGF_atLeast`) showing that
   unified-run double and right-end generating functions converge pointwise to the corresponding
   at-least-run generating functions as every upper bound $K_N(i) \to \infty$.
2. Single-monomial specialization `generalRunProdPoly_none` and exact one-term PGF, PMF, and
   non-central moment recurrences (`atLeastRunPGF_recurrence`, `atLeastRunPMF_recurrence`,
   `atLeastRunMoment_recurrence`) in the unbounded upper-cap regime (`kOpt ≡ none`).
3. Genuine-carrier probability-space counterexamples (`paperCor26_counterexample`,
   `paperCor27_counterexample`, `paperCor28_counterexample`) on `fairTwoStateMeasure`
   (`m = 2`, $p_1 = p_2 = 1/2$, $\ell_1 = k_1 = \ell_2 = k_2 = 1$, $n = 3$) confirming that
   intermediate subsets of `Fin m` contribute non-canceling terms to the finite-$k_i$ PGF, PMF,
   and moment recurrences.
4. Section 4 application to DNA frequent patterns (`dnaProbs`, `dnaAccgtLengths`,
   `dnaAccgtDoubleGF_eq`, `unifiedRunWordCount_dnaAccgt_eq_ten_iff`, `dnaAccgtPMF_50_10_eq`,
   `dnaAccgtPMF_50_10_lt_and_ne_table`) establishing the double generating function for exact
   `"ACCGT"` runs and the exact probability $(9 / 12500)^{10}$ of $10$ occurrences in length $50$.

## Main declarations

* `Papers.«arxiv-2410.00571».tendsto_unifiedRunDoubleGF_atLeast`,
  `Papers.«arxiv-2410.00571».tendsto_rightEndUnifiedGF_atLeast`,
  `Papers.«arxiv-2410.00571».tendsto_rightEndUnifiedCompGF_atLeast`: rigorous $k_i \to \infty$
  convergence of unified generating functions to at-least generating functions.
* `Papers.«arxiv-2410.00571».generalRunProdPoly_none`,
  `Papers.«arxiv-2410.00571».atLeastRunMoment`,
  `Papers.«arxiv-2410.00571».atLeastRunPGF_recurrence`,
  `Papers.«arxiv-2410.00571».atLeastRunPMF_recurrence`,
  `Papers.«arxiv-2410.00571».atLeastRunMoment_recurrence`: single-monomial product identity and
  one-term recurrences for at-least multi-state runs.
* `Papers.«arxiv-2410.00571».fairTwoStateProbs`, `Papers.«arxiv-2410.00571».fairTwoStateMeasure`,
  `Papers.«arxiv-2410.00571».paperCor26_counterexample`,
  `Papers.«arxiv-2410.00571».paperCor27_counterexample`,
  `Papers.«arxiv-2410.00571».paperCor28_counterexample`: genuine-carrier evaluation and recurrence
  discrepancy witnesses at `m = 2`, `n = 3`.
* `Papers.«arxiv-2410.00571».dnaProbs`, `Papers.«arxiv-2410.00571».dnaAccgtLengths`,
  `Papers.«arxiv-2410.00571».dnaAccgtGeneralDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».dnaAccgtDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».multiStateIID_dnaAccgtDoubleGF_eq`,
  `Papers.«arxiv-2410.00571».accgtWord`, `Papers.«arxiv-2410.00571».tenAccgtWord`,
  `Papers.«arxiv-2410.00571».unifiedRunWordCount_dnaAccgt_eq_ten_iff`,
  `Papers.«arxiv-2410.00571».dnaAccgtPMF_50_10_eq`,
  `Papers.«arxiv-2410.00571».multiStateIID_dnaAccgtPMF_50_10_eq`,
  `Papers.«arxiv-2410.00571».dnaAccgtPMF_50_10_lt_and_ne_table`: DNA `"ACCGT"` frequent-pattern
  generating function, combinatorial uniqueness at $(n, r) = (50, 10)$, and exact probability
  evaluation.

## Source correspondence

* Section 1 (`\label{11:sec1}`) and Section 2 (`\label{11:sec2}`, `\label{11:cor1}`,
  `\label{11:cor3}` of `arXiv:2410.00571v1`): $k_i \to \infty$ reductions and PGF, PMF, and moment
  recurrences.
* Section 4 (`\label{11:sec4}`, Eq. `\label{11:exp1}` of `arXiv:2410.00571v1`): DNA frequent
  pattern `"ACCGT"` (`(1, 2, 1, 1)`-run with exact occurrences) and length-`50` probability table.
-/

public section

namespace Papers.arxiv_2410_00571

open MeasureTheory ProbabilityTheory

/-! ### Part 1: Analytic $k_i \to \infty$ Limit Theorems -/

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∏ i ∈ s, f i N) Filter.atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section AtLeastLimits

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma abs_prob_mul_lt_one {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {z : ℝ} (hz : |z| < 1) (i : Fin m) :
    |p i * z| < 1 := by
  have hp0 : 0 ≤ p i := prob_nonneg_of_iid μ hprob i
  have hp1 : p i ≤ 1 := prob_le_one_of_iid μ hprob i
  rw [abs_mul, abs_of_nonneg hp0]
  nlinarith [abs_nonneg z, (abs_lt.mp hz).1, (abs_lt.mp hz).2]

private lemma tendsto_eval_runProdPoly_atLeast {m : ℕ} {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) (ℓ : Fin m → ℕ)
    {K : ℕ → Fin m → ℕ} (hK : ∀ i, Filter.Tendsto (fun N ↦ K N i) Filter.atTop Filter.atTop)
    {z : ℝ} (hz : |z| < 1) :
    Filter.Tendsto (fun N ↦ (runProdPoly m p ℓ (K N)).eval z) Filter.atTop
      (nhds (∏ i : Fin m, (p i * z) ^ ℓ i)) := by
  simp only [eval_runProdPoly]
  refine tendsto_prod_finset Finset.univ fun i _ ↦ ?_
  have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (p i * z) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_prob_mul_lt_one μ hprob hz i)
  have hsucc : Filter.Tendsto (fun N ↦ (p i * z) ^ (K N i + 1)) Filter.atTop (nhds 0) := by
    simp_rw [pow_succ]
    simpa using (hpow0.comp (hK i)).mul_const (p i * z)
  simpa using tendsto_const_nhds.sub hsucc

private lemma atLeastDoubleGF_den_ne_zero {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    (1 - z) * (internalFactorPoly m p).eval z - (w - 1) * ∏ i : Fin m, (p i * z) ^ ℓ i ≠ 0 := by
  have hz : |z| < 1 := by nlinarith [le_max_left 1 |w|, abs_nonneg z]
  have hint_pos : 0 < (internalFactorPoly m p).eval z := by
    rw [eval_internalFactorPoly]
    refine Finset.prod_pos fun i _ ↦ ?_
    linarith [(abs_lt.mp (abs_prob_mul_lt_one μ hprob hz i)).2]
  have hsum : Summable (fun n ↦
      PowerSeries.coeff n (generalRunDoubleGFSeries μ m ℓ (fun _ ↦ none) ξ w) * z ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one
      (mul_nonneg (le_trans zero_le_one (le_max_left 1 |w|)) (abs_nonneg z)) hwz) fun n ↦ ?_
    rw [coeff_generalRunDoubleGFSeries, Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg z) n)
    rw [generalRunPGF_eq_integral μ ℓ (fun _ ↦ none) hmeas n w]
    calc
      |∫ ω, w ^ generalRunRV m ℓ (fun _ ↦ none) ξ n ω ∂μ|
          ≤ ∫ ω, |w ^ generalRunRV m ℓ (fun _ ↦ none) ξ n ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (max 1 |w|) ^ n ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) ?_
          filter_upwards with ω
          rw [abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg w) (le_max_right 1 |w|) _).trans
            (pow_le_pow_right₀ (le_max_left 1 |w|) (generalRunRV_le m ℓ (fun _ ↦ none) ξ n ω))
      _ = (max 1 |w|) ^ n := by simp
  have hser : (generalDoubleGFDenPoly m p ℓ (fun _ ↦ none) w).toPowerSeries *
        generalRunDoubleGFSeries μ m ℓ (fun _ ↦ none) ξ w =
      (internalFactorPoly m p).toPowerSeries := by
    rw [generalRunDoubleGFSeries_eq_wordDoubleGFSeries μ hmeas hindep hprob, mul_comm]
    exact wordDoubleGFSeries_mul_den_eq hm (sum_prob_eq_one_of_iid μ hmeas hprob) hℓ
      (fun _ _ h ↦ by simp at h) w
  have hmul := tsum_coeff_mul_eval_eq_of_poly_mul hser hsum
  have hden_eq : (generalDoubleGFDenPoly m p ℓ (fun _ ↦ none) w).eval z =
      (1 - z) * (internalFactorPoly m p).eval z - (w - 1) * ∏ i : Fin m, (p i * z) ^ ℓ i := by
    simp [generalDoubleGFDenPoly_def]
  rw [hden_eq] at hmul
  intro hzero
  rw [hzero, mul_zero] at hmul
  exact hint_pos.ne' hmul.symm

/-- Pointwise convergence of `unifiedRunDoubleGF` to `generalRunDoubleGF μ m ℓ (fun _ ↦ none)` as
every upper-bound coordinate `K N i` tends to infinity on `max 1 |w| * |z| < 1`. -/
theorem tendsto_unifiedRunDoubleGF_atLeast {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {K : ℕ → Fin m → ℕ} (hℓK : ∀ N i, ℓ i ≤ K N i)
    (hK : ∀ i, Filter.Tendsto (fun N ↦ K N i) Filter.atTop Filter.atTop) {w z : ℝ}
    (hwz : max 1 |w| * |z| < 1) :
    Filter.Tendsto (fun N ↦ unifiedRunDoubleGF μ m ℓ (K N) ξ w z) Filter.atTop
      (nhds (generalRunDoubleGF μ m ℓ (fun _ ↦ none) ξ w z)) := by
  have hz : |z| < 1 := by nlinarith [le_max_left 1 |w|, abs_nonneg z]
  have hfn : (fun N ↦ unifiedRunDoubleGF μ m ℓ (K N) ξ w z) = fun N ↦
      (internalFactorPoly m p).eval z / ((1 - z) * (internalFactorPoly m p).eval z -
        (w - 1) * (runProdPoly m p ℓ (K N)).eval z) := by
    ext N; rw [unifiedRunDoubleGF_eq μ hm hmeas hindep hprob hℓ (hℓK N) hwz, doubleGFDenPoly_def]
    simp
  rw [hfn, atLeastRunDoubleGF_eq μ hm hmeas hindep hprob hℓ hwz]
  exact tendsto_const_nhds.div
    (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_eval_runProdPoly_atLeast μ hprob ℓ hK hz)))
    (atLeastDoubleGF_den_ne_zero μ hm hmeas hindep hprob hℓ hwz)

/-- Pointwise convergence of `rightEndUnifiedGF` to `rightEndGeneralGF μ m ℓ (fun _ ↦ none)` as
`K N i → ∞` on the open unit disk `|z| < 1`. -/
theorem tendsto_rightEndUnifiedGF_atLeast {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {K : ℕ → Fin m → ℕ} (hℓK : ∀ N i, ℓ i ≤ K N i)
    (hK : ∀ i, Filter.Tendsto (fun N ↦ K N i) Filter.atTop Filter.atTop) {z : ℝ} (hz : |z| < 1) :
    Filter.Tendsto (fun N ↦ rightEndUnifiedGF μ m ℓ (K N) ξ z) Filter.atTop
      (nhds (rightEndGeneralGF μ m ℓ (fun _ ↦ none) ξ z)) := by
  have hfn : (fun N ↦ rightEndUnifiedGF μ m ℓ (K N) ξ z) =
      fun N ↦ (runProdPoly m p ℓ (K N)).eval z / (rightEndDenPoly m p).eval z :=
    funext fun N ↦ rightEndUnifiedGF_eq μ hm hmeas hindep hprob hℓ (hℓK N) hz
  rw [hfn, rightEndAtLeastGF_eq μ hm hmeas hindep hprob hℓ hz]
  exact (tendsto_eval_runProdPoly_atLeast μ hprob ℓ hK hz).div_const _

/-- Pointwise convergence of `rightEndUnifiedCompGF` to
`rightEndGeneralCompGF μ m ℓ (fun _ ↦ none)` as `K N i → ∞` on `|z| < 1`. -/
theorem tendsto_rightEndUnifiedCompGF_atLeast {m : ℕ} (hm : 1 ≤ m) {ξ : ℕ → Ω → Fin m}
    {p : Fin m → ℝ} (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    {K : ℕ → Fin m → ℕ} (hℓK : ∀ N i, ℓ i ≤ K N i)
    (hK : ∀ i, Filter.Tendsto (fun N ↦ K N i) Filter.atTop Filter.atTop) {z : ℝ} (hz : |z| < 1) :
    Filter.Tendsto (fun N ↦ rightEndUnifiedCompGF μ m ℓ (K N) ξ z) Filter.atTop
      (nhds (rightEndGeneralCompGF μ m ℓ (fun _ ↦ none) ξ z)) := by
  have hfn : (fun N ↦ rightEndUnifiedCompGF μ m ℓ (K N) ξ z) =
      fun N ↦ (z * (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1), (1 - p i * z)) -
        (runProdPoly m p ℓ (K N)).eval z) / (rightEndDenPoly m p).eval z :=
    funext fun N ↦ rightEndUnifiedCompGF_eq μ hm hmeas hindep hprob hℓ (hℓK N) hz
  rw [hfn, rightEndAtLeastCompGF_eq μ hm hmeas hindep hprob hℓ hz]
  exact (tendsto_const_nhds.sub (tendsto_eval_runProdPoly_atLeast μ hprob ℓ hK hz)).div_const _

end AtLeastLimits

/-! ### Part 2: Single-Monomial At-Least Specializations of PGF, PMF, and Moment Recurrences -/

private lemma finset_prod_monomial {ι : Type*} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, Polynomial.monomial (d i) (c i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      Polynomial.monomial_mul_monomial]

/-- When all upper bounds are `none`, `generalRunProdPoly` collapses to the single monomial
`Polynomial.monomial (∑ i, ℓ i) (∏ i, p i ^ ℓ i)`. -/
@[simp]
theorem generalRunProdPoly_none (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ) :
    generalRunProdPoly m p ℓ (fun _ ↦ none) =
      Polynomial.monomial (∑ i : Fin m, ℓ i) (∏ i : Fin m, p i ^ ℓ i) := by
  rw [generalRunProdPoly_def]
  simp only [generalBlockPoly_none]
  exact finset_prod_monomial Finset.univ ℓ (fun i ↦ p i ^ ℓ i)

/-- Non-central `r`-th moment `∫ ω, (atLeastRunRV m ℓ ξ n ω : ℝ) ^ r ∂μ` of the at-least
`(ℓ_1, ..., ℓ_m)`-run count in `n` trials. -/
noncomputable def atLeastRunMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) : ℝ :=
  ∫ ω, ((atLeastRunRV m ℓ ξ n ω : ℝ) ^ r) ∂μ
theorem atLeastRunMoment_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n r : ℕ) :
    atLeastRunMoment μ m ℓ ξ n r = ∫ ω, ((atLeastRunRV m ℓ ξ n ω : ℝ) ^ r) ∂μ := by rfl

section AtLeastInitial

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

private lemma generalRunPMF_none_eq_unified_of_le {m : ℕ} (ℓ K : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) {t : ℕ} (ht : ∀ i, t ≤ K i) (s : ℕ) :
    generalRunPMF μ m ℓ (fun _ ↦ none) ξ t s = unifiedRunPMF μ m ℓ K ξ t s := by
  rw [unifiedRunPMF_def, generalRunPMF_def, generalRunPMF_def]; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, generalRunRV_def, ← unifiedRunWordCount_def]
  rw [generalRunWordCount_eq_unified_of_length_le
    (fun i _ ↦ by simpa [length_prefixWord] using ht i) (fun _ _ h ↦ by simp at h)]

private lemma generalRunPGF_none_eq_unified_of_le {m : ℕ} (ℓ K : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) {t : ℕ} (ht : ∀ i, t ≤ K i) (w : ℝ) :
    generalRunPGF μ m ℓ (fun _ ↦ none) ξ t w = unifiedRunPGF μ m ℓ K ξ t w := by
  rw [unifiedRunPGF_def, generalRunPGF_def, generalRunPGF_def]
  simp_rw [generalRunPMF_none_eq_unified_of_le μ ℓ K ξ ht, unifiedRunPMF_def]

private lemma atLeastRunMoment_eq_unified_of_le {m : ℕ} (ℓ K : Fin m → ℕ)
    (ξ : ℕ → Ω → Fin m) {t : ℕ} (ht : ∀ i, t ≤ K i) (r : ℕ) :
    atLeastRunMoment μ m ℓ ξ t r = unifiedRunMoment μ m ℓ K ξ t r := by
  rw [atLeastRunMoment_def, unifiedRunMoment_def]; congr 1 with ω
  rw [atLeastRunRV_def, atLeastRunWordCount_def, unifiedRunRV_def,
    generalRunWordCount_eq_unified_of_length_le
      (fun i _ ↦ by simpa [length_prefixWord] using ht i) (fun _ _ h ↦ by simp at h)]

/-- For `1 ≤ r` and `n < ∑ i, ℓ i`, `atLeastRunMoment μ m ℓ ξ n r = 0`. -/
theorem atLeastRunMoment_eq_zero_of_pos_of_lt {m : ℕ} (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n r : ℕ} (hr : 1 ≤ r) (hn : n < ∑ i : Fin m, ℓ i) :
    atLeastRunMoment μ m ℓ ξ n r = 0 :=
  (atLeastRunMoment_eq_unified_of_le μ ℓ (fun i ↦ max (ℓ i) n) ξ
    (fun i ↦ le_max_right (ℓ i) n) r).trans
    (unifiedRunMoment_eq_zero_of_pos_of_lt μ ℓ (fun i ↦ max (ℓ i) n) ξ hr hn)

/-- For `0 < s` and `n < ∑ i, ℓ i`, `generalRunPMF μ m ℓ (fun _ ↦ none) ξ n s = 0`. -/
theorem atLeastRunPMF_eq_zero_of_pos_of_lt {m : ℕ} (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n s : ℕ} (hs : 0 < s) (hn : n < ∑ i : Fin m, ℓ i) :
    generalRunPMF μ m ℓ (fun _ ↦ none) ξ n s = 0 :=
  (generalRunPMF_none_eq_unified_of_le μ ℓ (fun i ↦ max (ℓ i) n) ξ
    (fun i ↦ le_max_right (ℓ i) n) s).trans
    (unifiedRunPMF_eq_zero_of_pos_of_lt μ ℓ (fun i ↦ max (ℓ i) n) ξ hs hn)

end AtLeastInitial

section AtLeastRecurrences

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma filter_subsetDeg_max_eq_singleton_empty {m : ℕ} {ℓ : Fin m → ℕ} {n : ℕ}
    (hn : ∑ i : Fin m, ℓ i ≤ n) :
    Finset.univ.filter (fun S : Finset (Fin m) ↦ subsetDeg ℓ (fun i ↦ max (ℓ i) n) S ≤ n) =
      {∅} := by
  ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hle ↦ ?_, fun hS ↦ by subst hS; simpa using hn⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hi₀_le := Finset.single_le_sum (f := fun i ↦ max (ℓ i) n + 1) (fun _ _ ↦ Nat.zero_le _) hi₀
  have hmax : n ≤ max (ℓ i₀) n := le_max_right _ _
  rw [subsetDeg_def] at hle; omega

private lemma sub_one_le_of_sum_le {m : ℕ} {ℓ : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) {n : ℕ}
    (hn : ∑ i : Fin m, ℓ i ≤ n) : m - 1 ≤ n := by
  have hm_le : m ≤ ∑ i : Fin m, ℓ i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hℓ i
  omega

/-- Zeroth moment initial condition `atLeastRunMoment μ m ℓ ξ n 0 = 1`. -/
@[simp]
theorem atLeastRunMoment_zero {m : ℕ} (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m) (n : ℕ) :
    atLeastRunMoment μ m ℓ ξ n 0 = 1 := by simp [atLeastRunMoment_def]

/-- Initial condition `generalRunPGF μ m ℓ (fun _ ↦ none) ξ n w = 1` when `n < ∑ i, ℓ i`. -/
theorem atLeastRunPGF_eq_one_of_lt {m : ℕ} {ξ : ℕ → Ω → Fin m}
    (hmeas : ∀ t, Measurable (ξ t)) {ℓ : Fin m → ℕ} {n : ℕ} (hn : n < ∑ i : Fin m, ℓ i)
    (w : ℝ) : generalRunPGF μ m ℓ (fun _ ↦ none) ξ n w = 1 :=
  (generalRunPGF_none_eq_unified_of_le μ ℓ (fun i ↦ max (ℓ i) n) ξ
    (fun i ↦ le_max_right (ℓ i) n) w).trans (unifiedRunPGF_eq_one_of_lt μ hmeas hn w)

/-- Initial condition `generalRunPMF μ m ℓ (fun _ ↦ none) ξ n 0 = 1` when `n < ∑ i, ℓ i`. -/
theorem atLeastRunPMF_zero_of_lt {m : ℕ} (ℓ : Fin m → ℕ) (ξ : ℕ → Ω → Fin m)
    {n : ℕ} (hn : n < ∑ i : Fin m, ℓ i) :
    generalRunPMF μ m ℓ (fun _ ↦ none) ξ n 0 = 1 :=
  (generalRunPMF_none_eq_unified_of_le μ ℓ (fun i ↦ max (ℓ i) n) ξ
    (fun i ↦ le_max_right (ℓ i) n) 0).trans
    (unifiedRunPMF_zero_of_lt μ ℓ (fun i ↦ max (ℓ i) n) ξ hn)

private lemma recurrence_lhs_congr {m n : ℕ} (p : Fin m → ℝ) {F G : ℕ → ℝ}
    (hFG : ∀ t ≤ n, F t = G t) :
    F n + (∑ j ∈ Finset.Icc 1 (m - 2),
        (alphaCoeff m p j - alphaCoeff m p (j - 1)) * F (n - j)) -
      alphaCoeff m p (m - 2) * F (n - (m - 1)) =
    G n + (∑ j ∈ Finset.Icc 1 (m - 2),
        (alphaCoeff m p j - alphaCoeff m p (j - 1)) * G (n - j)) -
      alphaCoeff m p (m - 2) * G (n - (m - 1)) := by
  rw [hFG n le_rfl, hFG (n - (m - 1)) (Nat.sub_le _ _)]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hFG (n - j) (Nat.sub_le _ _)]

/-- One-term PGF recurrence for the at-least `(ℓ_1, ..., ℓ_m)`-run (`kOpt ≡ none`, `2 ≤ m`) when
`∑ i, ℓ i ≤ n`. -/
theorem atLeastRunPGF_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {n : ℕ} (hn : ∑ i : Fin m, ℓ i ≤ n) (w : ℝ) :
    generalRunPGF μ m ℓ (fun _ ↦ none) ξ n w +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
            generalRunPGF μ m ℓ (fun _ ↦ none) ξ (n - j) w) -
        alphaCoeff m p (m - 2) * generalRunPGF μ m ℓ (fun _ ↦ none) ξ (n - (m - 1)) w =
      (w - 1) * (∏ i : Fin m, p i ^ ℓ i) *
        generalRunPGF μ m ℓ (fun _ ↦ none) ξ (n - ∑ i : Fin m, ℓ i) w := by
  let K : Fin m → ℕ := fun i ↦ max (ℓ i) n
  have hK : ∀ t ≤ n, ∀ i, t ≤ K i := fun t ht i ↦ ht.trans (le_max_right (ℓ i) n)
  have hrec := unifiedRunPGF_recurrence μ hm hmeas hindep hprob hℓ
    (fun i ↦ le_max_left (ℓ i) n) (sub_one_le_of_sum_le hℓ hn) w
  rw [filter_subsetDeg_max_eq_singleton_empty hn, Finset.sum_singleton, subsetDeg_empty,
    subsetWeight_empty] at hrec
  rw [recurrence_lhs_congr p (G := fun t ↦ unifiedRunPGF μ m ℓ K ξ t w)
      (fun t ht ↦ generalRunPGF_none_eq_unified_of_le μ ℓ K ξ (hK t ht) w),
    generalRunPGF_none_eq_unified_of_le μ ℓ K ξ (hK (n - ∑ i, ℓ i) (Nat.sub_le _ _)) w,
    hrec, mul_assoc]

/-- One-term PMF recurrence for the at-least `(ℓ_1, ..., ℓ_m)`-run (`kOpt ≡ none`, `2 ≤ m`) when
`∑ i, ℓ i ≤ n`. -/
theorem atLeastRunPMF_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {n : ℕ} (hn : ∑ i : Fin m, ℓ i ≤ n) (s : ℕ) :
    generalRunPMF μ m ℓ (fun _ ↦ none) ξ n s +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) *
            generalRunPMF μ m ℓ (fun _ ↦ none) ξ (n - j) s) -
        alphaCoeff m p (m - 2) * generalRunPMF μ m ℓ (fun _ ↦ none) ξ (n - (m - 1)) s =
      (∏ i : Fin m, p i ^ ℓ i) *
        ((if s = 0 then 0 else
            generalRunPMF μ m ℓ (fun _ ↦ none) ξ (n - ∑ i : Fin m, ℓ i) (s - 1)) -
          generalRunPMF μ m ℓ (fun _ ↦ none) ξ (n - ∑ i : Fin m, ℓ i) s) := by
  let K : Fin m → ℕ := fun i ↦ max (ℓ i) n
  have hK : ∀ t ≤ n, ∀ i, t ≤ K i := fun t ht i ↦ ht.trans (le_max_right (ℓ i) n)
  have hrec := unifiedRunPMF_recurrence μ hm hmeas hindep hprob hℓ
    (fun i ↦ le_max_left (ℓ i) n) (sub_one_le_of_sum_le hℓ hn) s
  rw [filter_subsetDeg_max_eq_singleton_empty hn, Finset.sum_singleton, subsetDeg_empty,
    subsetWeight_empty] at hrec
  have hprev_eq : (if s = 0 then 0 else
        generalRunPMF μ m ℓ (fun _ ↦ none) ξ (n - ∑ i : Fin m, ℓ i) (s - 1)) =
      if s = 0 then 0 else unifiedRunPMF μ m ℓ K ξ (n - ∑ i : Fin m, ℓ i) (s - 1) := by
    split_ifs with hs0
    · rfl
    · exact generalRunPMF_none_eq_unified_of_le μ ℓ K ξ (hK (n - ∑ i, ℓ i) (Nat.sub_le _ _)) (s - 1)
  rw [recurrence_lhs_congr p (G := fun t ↦ unifiedRunPMF μ m ℓ K ξ t s)
      (fun t ht ↦ generalRunPMF_none_eq_unified_of_le μ ℓ K ξ (hK t ht) s),
    generalRunPMF_none_eq_unified_of_le μ ℓ K ξ (hK (n - ∑ i, ℓ i) (Nat.sub_le _ _)) s,
    hprev_eq, hrec]

/-- One-term moment recurrence for `atLeastRunMoment` (`2 ≤ m`, `1 ≤ r`, `∑ i, ℓ i ≤ n`). -/
theorem atLeastRunMoment_recurrence {m : ℕ} (hm : 2 ≤ m) {ξ : ℕ → Ω → Fin m} {p : Fin m → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {ℓ : Fin m → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) {n r : ℕ} (hr : 1 ≤ r) (hn : ∑ i : Fin m, ℓ i ≤ n) :
    atLeastRunMoment μ m ℓ ξ n r +
        (∑ j ∈ Finset.Icc 1 (m - 2),
          (alphaCoeff m p j - alphaCoeff m p (j - 1)) * atLeastRunMoment μ m ℓ ξ (n - j) r) -
        alphaCoeff m p (m - 2) * atLeastRunMoment μ m ℓ ξ (n - (m - 1)) r =
      (∏ i : Fin m, p i ^ ℓ i) *
        ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
          atLeastRunMoment μ m ℓ ξ (n - ∑ i : Fin m, ℓ i) u := by
  let K : Fin m → ℕ := fun i ↦ max (ℓ i) n
  have hK : ∀ t ≤ n, ∀ i, t ≤ K i := fun t ht i ↦ ht.trans (le_max_right (ℓ i) n)
  have hrec := unifiedRunMoment_recurrence μ hm hmeas hindep hprob hℓ
    (fun i ↦ le_max_left (ℓ i) n) hr (sub_one_le_of_sum_le hℓ hn)
  rw [filter_subsetDeg_max_eq_singleton_empty hn, Finset.sum_singleton, subsetDeg_empty,
    subsetWeight_empty] at hrec
  have hrhs_eq : (∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
        atLeastRunMoment μ m ℓ ξ (n - ∑ i : Fin m, ℓ i) u) =
      ∑ u ∈ Finset.range r, (Nat.choose r u : ℝ) *
        unifiedRunMoment μ m ℓ K ξ (n - ∑ i : Fin m, ℓ i) u :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [atLeastRunMoment_eq_unified_of_le μ ℓ K ξ (hK (n - ∑ i, ℓ i) (Nat.sub_le _ _)) u]
  rw [recurrence_lhs_congr p (G := fun t ↦ unifiedRunMoment μ m ℓ K ξ t r)
      (fun t ht ↦ atLeastRunMoment_eq_unified_of_le μ ℓ K ξ (hK t ht) r), hrhs_eq, hrec]

end AtLeastRecurrences

/-! ### Part 3: Genuine-Carrier Counterexamples to Two-Term Finite-$k_i$ Recurrences -/

/-- Fair two-state probability vector `![1 / 2, 1 / 2]`. -/
noncomputable def fairTwoStateProbs : Fin 2 → ℝ := ![1 / 2, 1 / 2]
theorem fairTwoStateProbs_def : fairTwoStateProbs = ![1 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem fairTwoStateProbs_zero : fairTwoStateProbs 0 = 1 / 2 := by rfl
@[simp, grind =] theorem fairTwoStateProbs_one : fairTwoStateProbs 1 = 1 / 2 := by rfl

/-- Both coordinates of `fairTwoStateProbs` are strictly positive. -/
theorem fairTwoStateProbs_pos (i : Fin 2) : 0 < fairTwoStateProbs i := by
  fin_cases i <;> norm_num [fairTwoStateProbs_def]

/-- Both coordinates of `fairTwoStateProbs` are nonnegative. -/
theorem fairTwoStateProbs_nonneg (i : Fin 2) : 0 ≤ fairTwoStateProbs i :=
  (fairTwoStateProbs_pos i).le

/-- The entries of `fairTwoStateProbs` sum to `1`. -/
theorem sum_fairTwoStateProbs : ∑ i : Fin 2, fairTwoStateProbs i = 1 := by
  rw [Fin.sum_univ_two]; norm_num

/-- Canonical infinite IID probability measure on `ℕ → Fin 2` with fair probabilities `1 / 2`. -/
noncomputable def fairTwoStateMeasure : Measure (ℕ → Fin 2) :=
  multiStateIIDMeasure fairTwoStateProbs fairTwoStateProbs_nonneg sum_fairTwoStateProbs
theorem fairTwoStateMeasure_def :
    fairTwoStateMeasure =
      multiStateIIDMeasure fairTwoStateProbs fairTwoStateProbs_nonneg sum_fairTwoStateProbs := by
  rfl

/-- `fairTwoStateMeasure` is a probability measure on `ℕ → Fin 2`. -/
instance instIsProbabilityMeasureFairTwoStateMeasure :
    IsProbabilityMeasure fairTwoStateMeasure := by
  rw [fairTwoStateMeasure_def]; infer_instance

private lemma univ_finset_fin_two :
    (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
  ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

private lemma sum_subsets_fin_two (f : Finset (Fin 2) → ℝ) :
    ∑ S : Finset (Fin 2), f S = f ∅ + f {0} + f {1} + f {0, 1} := by
  rw [univ_finset_fin_two, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

private lemma compl_fin_two :
    ({0}ᶜ : Finset (Fin 2)) = {1} ∧ ({1}ᶜ : Finset (Fin 2)) = {0} ∧
      ({0, 1}ᶜ : Finset (Fin 2)) = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> decide)

private lemma subsetDeg_one_one :
    subsetDeg (m := 2) ![1, 1] ![1, 1] ∅ = 2 ∧
      subsetDeg (m := 2) ![1, 1] ![1, 1] {0} = 3 ∧
      subsetDeg (m := 2) ![1, 1] ![1, 1] {1} = 3 ∧
      subsetDeg (m := 2) ![1, 1] ![1, 1] {0, 1} = 4 := by
  obtain ⟨hc0, hc1, hc01⟩ := compl_fin_two
  refine ⟨by simp [Fin.sum_univ_two], ?_, ?_, ?_⟩
  · rw [subsetDeg_def, hc0]; simp
  · rw [subsetDeg_def, hc1]; simp
  · rw [subsetDeg_def, hc01, Finset.sum_empty, zero_add, Finset.sum_pair (by decide)]; simp

private lemma subsetWeight_fair_one_one :
    subsetWeight fairTwoStateProbs ![1, 1] ![1, 1] ∅ = 1 / 4 ∧
      subsetWeight fairTwoStateProbs ![1, 1] ![1, 1] {0} = -(1 / 8) ∧
      subsetWeight fairTwoStateProbs ![1, 1] ![1, 1] {1} = -(1 / 8) ∧
      subsetWeight fairTwoStateProbs ![1, 1] ![1, 1] {0, 1} = 1 / 16 := by
  obtain ⟨hc0, hc1, hc01⟩ := compl_fin_two
  refine ⟨by rw [subsetWeight_empty, Fin.prod_univ_two]; norm_num,
    by rw [subsetWeight_def, hc0]; simp; norm_num,
    by rw [subsetWeight_def, hc1]; simp; norm_num, ?_⟩
  rw [subsetWeight_def, hc01, Finset.prod_empty, mul_one, Finset.card_pair (by decide),
    Finset.prod_pair (by decide)]; norm_num

private lemma one_le_one_one : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := by
  intro i; fin_cases i <;> decide

private lemma fairTwoState_pmf_step {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    let f := unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t)
    f n s - f (n - 1) s =
      (if 2 ≤ n then (1 / 4 : ℝ) * ((if s = 0 then 0 else f (n - 2) (s - 1)) - f (n - 2) s)
        else 0) +
      (if 3 ≤ n then -(1 / 8 : ℝ) * ((if s = 0 then 0 else f (n - 3) (s - 1)) - f (n - 3) s)
        else 0) +
      (if 3 ≤ n then -(1 / 8 : ℝ) * ((if s = 0 then 0 else f (n - 3) (s - 1)) - f (n - 3) s)
        else 0) +
      (if 4 ≤ n then (1 / 16 : ℝ) * ((if s = 0 then 0 else f (n - 4) (s - 1)) - f (n - 4) s)
        else 0) := by
  have hrec := multiStateIID_unifiedRunPMF_recurrence (m := 2) le_rfl fairTwoStateProbs
    fairTwoStateProbs_nonneg sum_fairTwoStateProbs one_le_one_one (fun _ ↦ le_rfl) (n := n) hn s
  rw [← fairTwoStateMeasure_def, Finset.sum_filter, sum_subsets_fin_two] at hrec
  obtain ⟨hd0, hd1, hd2, hd3⟩ := subsetDeg_one_one
  obtain ⟨hw0, hw1, hw2, hw3⟩ := subsetWeight_fair_one_one
  simpa only [show Finset.Icc 1 (2 - 2) = ∅ by decide, Finset.sum_empty, add_zero,
    show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl, alphaCoeff_zero, one_mul,
    hd0, hd1, hd2, hd3, hw0, hw1, hw2, hw3] using hrec

private lemma fairTwoState_moment_step {n : ℕ} (hn : 1 ≤ n) :
    let μf := unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t)
    μf n 1 - μf (n - 1) 1 =
      (if 2 ≤ n then (1 / 4 : ℝ) * μf (n - 2) 0 else 0) +
      (if 3 ≤ n then -(1 / 8 : ℝ) * μf (n - 3) 0 else 0) +
      (if 3 ≤ n then -(1 / 8 : ℝ) * μf (n - 3) 0 else 0) +
      (if 4 ≤ n then (1 / 16 : ℝ) * μf (n - 4) 0 else 0) := by
  have hrec := multiStateIID_unifiedRunMoment_recurrence (m := 2) le_rfl fairTwoStateProbs
    fairTwoStateProbs_nonneg sum_fairTwoStateProbs one_le_one_one (fun _ ↦ le_rfl)
    (n := n) (r := 1) le_rfl hn
  rw [← fairTwoStateMeasure_def, Finset.sum_filter, sum_subsets_fin_two] at hrec
  obtain ⟨hd0, hd1, hd2, hd3⟩ := subsetDeg_one_one
  obtain ⟨hw0, hw1, hw2, hw3⟩ := subsetWeight_fair_one_one
  simpa only [show Finset.Icc 1 (2 - 2) = ∅ by decide, Finset.sum_empty, add_zero,
    show 2 - 2 = 0 by rfl, show 2 - 1 = 1 by rfl, alphaCoeff_zero, one_mul,
    hd0, hd1, hd2, hd3, hw0, hw1, hw2, hw3,
    Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one] using hrec

/-- Exact value `unifiedRunPMF` at `(n, s) = (1, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPMF_one_zero :
    unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 0 = 1 :=
  unifiedRunPMF_zero_of_lt fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
    (by rw [Fin.sum_univ_two]; decide)

/-- Exact value `unifiedRunPMF` at `(n, s) = (2, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPMF_two_zero :
    unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 2 0 = 3 / 4 := by
  have h := fairTwoState_pmf_step (n := 2) (by decide) 0
  have hp0 := unifiedRunPMF_zero_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
  dsimp only at h; rw [fairTwoState_unifiedRunPMF_one_zero, hp0] at h; norm_num at h; linarith

/-- Exact value `unifiedRunPMF` at `(n, s) = (3, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPMF_three_zero :
    unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 0 = 3 / 4 := by
  have h := fairTwoState_pmf_step (n := 3) (by decide) 0
  have hp0 := unifiedRunPMF_zero_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
  dsimp only at h
  rw [fairTwoState_unifiedRunPMF_two_zero, fairTwoState_unifiedRunPMF_one_zero, hp0] at h
  norm_num at h; linarith

/-- Exact value `unifiedRunPMF` at `(n, s) = (3, 1)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPMF_three_one :
    unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 1 = 1 / 4 := by
  have hp00 := unifiedRunPMF_zero_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
  have hp01 : unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 0 1 = 0 :=
    unifiedRunPMF_eq_zero_of_pos_of_lt fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
      Nat.zero_lt_one (by rw [Fin.sum_univ_two]; decide)
  have hp11 : unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 1 = 0 :=
    unifiedRunPMF_eq_zero_of_pos_of_lt fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
      Nat.zero_lt_one (by rw [Fin.sum_univ_two]; decide)
  have hp21 : unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 2 1 = 1 / 4 := by
    have h2 := fairTwoState_pmf_step (n := 2) (by decide) 1
    dsimp only at h2; rw [hp11, hp00, hp01] at h2; norm_num at h2; linarith
  have h3 := fairTwoState_pmf_step (n := 3) (by decide) 1
  dsimp only at h3; rw [hp21, fairTwoState_unifiedRunPMF_one_zero, hp11, hp00, hp01] at h3
  norm_num at h3; linarith

/-- Exact value `unifiedRunPGF` at `(n, w) = (1, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPGF_one_zero :
    unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 0 = 1 :=
  unifiedRunPGF_eq_one_of_lt fairTwoStateMeasure measurable_multiStateCoord
    (by rw [Fin.sum_univ_two]; decide) 0

/-- Exact value `unifiedRunPGF` at `(n, w) = (2, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPGF_two_zero :
    unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 2 0 = 3 / 4 := by
  rw [unifiedRunPGF_def, generalRunPGF_eq_sum_range, Finset.sum_range_succ']
  simp [← unifiedRunPMF_def, zero_pow (Nat.succ_ne_zero _), fairTwoState_unifiedRunPMF_two_zero]

/-- Exact value `unifiedRunPGF` at `(n, w) = (3, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunPGF_three_zero :
    unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 0 = 3 / 4 := by
  rw [unifiedRunPGF_def, generalRunPGF_eq_sum_range, Finset.sum_range_succ']
  simp [← unifiedRunPMF_def, zero_pow (Nat.succ_ne_zero _), fairTwoState_unifiedRunPMF_three_zero]

/-- Exact value `unifiedRunMoment` at `(n, r) = (1, 0)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunMoment_one_zero :
    unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 0 = 1 :=
  unifiedRunMoment_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1

/-- Exact value `unifiedRunMoment` at `(n, r) = (2, 1)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunMoment_two_one :
    unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 2 1 = 1 / 4 := by
  have h := fairTwoState_moment_step (n := 2) (by decide)
  have hm11 : unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 1 1 = 0 :=
    unifiedRunMoment_eq_zero_of_pos_of_lt fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t)
      le_rfl (by rw [Fin.sum_univ_two]; decide)
  have hm00 := unifiedRunMoment_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t) 0
  dsimp only at h; rw [hm11, hm00] at h; norm_num at h; linarith

/-- Exact value `unifiedRunMoment` at `(n, r) = (3, 1)` on `fairTwoStateMeasure`. -/
theorem fairTwoState_unifiedRunMoment_three_one :
    unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun t ω ↦ ω t) 3 1 = 1 / 4 := by
  have h := fairTwoState_moment_step (n := 3) (by decide)
  have hm00 := unifiedRunMoment_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun t ω ↦ ω t) 0
  dsimp only at h
  rw [fairTwoState_unifiedRunMoment_two_one, fairTwoState_unifiedRunMoment_one_zero, hm00] at h
  norm_num at h; linarith

private lemma fairTwoState_recurrence_lhs_three (F : ℕ → ℝ) :
    F 3 + (∑ j ∈ Finset.Icc 1 (2 - 2),
        (alphaCoeff 2 fairTwoStateProbs j - alphaCoeff 2 fairTwoStateProbs (j - 1)) * F (3 - j)) -
      alphaCoeff 2 fairTwoStateProbs (2 - 2) * F (3 - 2 + 1) = F 3 - F 2 := by simp

private lemma fairTwoState_prod_pow_eq :
    (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) = 1 / 4 ∧
      (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) = 1 / 16 ∧
      (∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) = 2 := by
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    fairTwoStateProbs_zero, fairTwoStateProbs_one]
  norm_num

/-- Genuine-carrier counterexample to the two-term PGF recurrence formula at `m = 2`,
`p = ![1 / 2, 1 / 2]`, `ℓ = k = ![1, 1]`, `n = 3` (`n ≥ ℓ = 2`, `k + m = 4`), and `w = 0`: the
left-hand side $\phi_{2,3}(0) - \phi_{2,2}(0)$ equals `0`, whereas the two-term right-hand side
equals `-1 / 4 ≠ 0` under zero convention for negative indices and `-3 / 16 ≠ 0` under truncated
`ℕ` subtraction `3 - 4 = 0`. -/
theorem paperCor26_counterexample :
    let ϕ := fun t ↦ unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) t 0
    let lhs := ϕ 3 +
      (∑ j ∈ Finset.Icc 1 (2 - 2),
        (alphaCoeff 2 fairTwoStateProbs j - alphaCoeff 2 fairTwoStateProbs (j - 1)) * ϕ (3 - j)) -
      alphaCoeff 2 fairTwoStateProbs (2 - 2) * ϕ (3 - 2 + 1)
    let rhsZero := ((0 : ℝ) - 1) * (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        ϕ (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) -
      ((0 : ℝ) - 1) * (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) * 0
    let rhsTrunc := ((0 : ℝ) - 1) * (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        ϕ (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) -
      ((0 : ℝ) - 1) * (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) *
        ϕ (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i - 2)
    lhs = 0 ∧ rhsZero = -(1 / 4 : ℝ) ∧ lhs ≠ rhsZero ∧
      rhsTrunc = -(3 / 16 : ℝ) ∧ lhs ≠ rhsTrunc := by
  obtain ⟨hp1, hp2, hs2⟩ := fairTwoState_prod_pow_eq
  have h0 : unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) 0 0 = 1 :=
    unifiedRunPGF_eq_one_of_lt fairTwoStateMeasure measurable_multiStateCoord (by simp [hs2]) 0
  dsimp only
  rw [fairTwoState_recurrence_lhs_three
      (fun t ↦ unifiedRunPGF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) t 0),
    hp1, hp2, hs2, show 3 - 2 = 1 by rfl, show 1 - 2 = 0 by rfl,
    fairTwoState_unifiedRunPGF_three_zero, fairTwoState_unifiedRunPGF_two_zero,
    fairTwoState_unifiedRunPGF_one_zero, h0]
  norm_num

/-- Genuine-carrier counterexample to the two-term PMF recurrence formula at `m = 2`,
`p = ![1 / 2, 1 / 2]`, `ℓ = k = ![1, 1]`, `n = 3`, and `s = 0`: the left-hand side
$p_{2,3}(0) - p_{2,2}(0)$ equals `0`, whereas the two-term right-hand side equals `-1 / 4 ≠ 0`
under zero convention for negative indices and `-3 / 16 ≠ 0` under truncated `ℕ` subtraction. -/
theorem paperCor27_counterexample :
    let pmf := fun t ↦ unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) t 0
    let lhs := pmf 3 +
      (∑ j ∈ Finset.Icc 1 (2 - 2),
        (alphaCoeff 2 fairTwoStateProbs j - alphaCoeff 2 fairTwoStateProbs (j - 1)) * pmf (3 - j)) -
      alphaCoeff 2 fairTwoStateProbs (2 - 2) * pmf (3 - 2 + 1)
    let rhsZero := (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        (0 - pmf (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i)) -
      (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) * 0
    let rhsTrunc := (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        (0 - pmf (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i)) -
      (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) *
        (0 - pmf (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i - 2))
    lhs = 0 ∧ rhsZero = -(1 / 4 : ℝ) ∧ lhs ≠ rhsZero ∧
      rhsTrunc = -(3 / 16 : ℝ) ∧ lhs ≠ rhsTrunc := by
  obtain ⟨hp1, hp2, hs2⟩ := fairTwoState_prod_pow_eq
  have h0 : unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) 0 0 = 1 :=
    unifiedRunPMF_zero_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun s ω ↦ ω s)
  dsimp only
  rw [fairTwoState_recurrence_lhs_three
      (fun t ↦ unifiedRunPMF fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) t 0),
    hp1, hp2, hs2, show 3 - 2 = 1 by rfl, show 1 - 2 = 0 by rfl,
    fairTwoState_unifiedRunPMF_three_zero, fairTwoState_unifiedRunPMF_two_zero,
    fairTwoState_unifiedRunPMF_one_zero, h0]
  norm_num

/-- Genuine-carrier counterexample to the two-term moment recurrence formula at `m = 2`,
`p = ![1 / 2, 1 / 2]`, `ℓ = k = ![1, 1]`, `n = 3`, and `r = 1`: the left-hand side
$\mu_{2,3,1} - \mu_{2,2,1}$ equals `0`, whereas the two-term right-hand side equals `1 / 4 ≠ 0`
under zero convention for negative indices and `3 / 16 ≠ 0` under truncated `ℕ` subtraction. -/
theorem paperCor28_counterexample :
    let mom := unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s)
    let lhs := mom 3 1 +
      (∑ j ∈ Finset.Icc 1 (2 - 2),
        (alphaCoeff 2 fairTwoStateProbs j - alphaCoeff 2 fairTwoStateProbs (j - 1)) *
          mom (3 - j) 1) -
      alphaCoeff 2 fairTwoStateProbs (2 - 2) * mom (3 - 2 + 1) 1
    let rhsZero := (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        (∑ u ∈ Finset.range 1, (Nat.choose 1 u : ℝ) *
          mom (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) u) -
      (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) * 0
    let rhsTrunc := (∏ i : Fin 2, fairTwoStateProbs i ^ (![1, 1] : Fin 2 → ℕ) i) *
        (∑ u ∈ Finset.range 1, (Nat.choose 1 u : ℝ) *
          mom (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i) u) -
      (∏ i : Fin 2, fairTwoStateProbs i ^ ((![1, 1] : Fin 2 → ℕ) i + 1)) *
        (∑ u ∈ Finset.range 1, (Nat.choose 1 u : ℝ) *
          mom (3 - ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i - 2) u)
    lhs = 0 ∧ rhsZero = (1 / 4 : ℝ) ∧ lhs ≠ rhsZero ∧
      rhsTrunc = (3 / 16 : ℝ) ∧ lhs ≠ rhsTrunc := by
  obtain ⟨hp1, hp2, hs2⟩ := fairTwoState_prod_pow_eq
  have hm00 : unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) 0 0 = 1 :=
    unifiedRunMoment_zero fairTwoStateMeasure ![1, 1] ![1, 1] (fun s ω ↦ ω s) 0
  dsimp only
  rw [fairTwoState_recurrence_lhs_three
    (fun t ↦ unifiedRunMoment fairTwoStateMeasure 2 ![1, 1] ![1, 1] (fun s ω ↦ ω s) t 1)]
  simp only [hp1, hp2, hs2, show 3 - 2 = 1 by rfl, show 1 - 2 = 0 by rfl, Finset.range_one,
    Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    fairTwoState_unifiedRunMoment_three_one, fairTwoState_unifiedRunMoment_two_one,
    fairTwoState_unifiedRunMoment_one_zero, hm00]
  norm_num

/-! ### Part 4: Application to DNA Frequent Patterns (`"ACCGT"`) -/

/-- Four-nucleotide probability vector `![1 / 10, 3 / 10, 2 / 10, 4 / 10]` for `(A, C, G, T)`. -/
noncomputable def dnaProbs : Fin 4 → ℝ := ![1 / 10, 3 / 10, 2 / 10, 4 / 10]
theorem dnaProbs_def : dnaProbs = ![1 / 10, 3 / 10, 2 / 10, 4 / 10] := by rfl

/-- Every coordinate of `dnaProbs` is strictly positive. -/
theorem dnaProbs_pos (i : Fin 4) : 0 < dnaProbs i := by
  fin_cases i <;> norm_num [dnaProbs_def]

/-- Every coordinate of `dnaProbs` is nonnegative. -/
theorem dnaProbs_nonneg (i : Fin 4) : 0 ≤ dnaProbs i :=
  (dnaProbs_pos i).le

/-- The nucleotide probabilities in `dnaProbs` sum to `1`. -/
@[simp]
theorem sum_dnaProbs : ∑ i : Fin 4, dnaProbs i = 1 := by
  rw [Fin.sum_univ_four, dnaProbs_def]; norm_num

/-- Run-length vector `![1, 2, 1, 1]` encoding the exact 5-letter DNA pattern `"ACCGT"`. -/
def dnaAccgtLengths : Fin 4 → ℕ := ![1, 2, 1, 1]
theorem dnaAccgtLengths_def : dnaAccgtLengths = ![1, 2, 1, 1] := by rfl

/-- Every block length in `dnaAccgtLengths` is at least `1`. -/
theorem one_le_dnaAccgtLengths (i : Fin 4) : 1 ≤ dnaAccgtLengths i := by
  fin_cases i <;> decide

/-- The block lengths in `dnaAccgtLengths` sum to `5`. -/
@[simp]
theorem sum_dnaAccgtLengths : ∑ i : Fin 4, dnaAccgtLengths i = 5 := by
  rw [Fin.sum_univ_four]; rfl

private lemma eval_internalFactorPoly_four (p : Fin 4 → ℝ) (z : ℝ) :
    (internalFactorPoly 4 p).eval z = (1 - p 1 * z) * (1 - p 2 * z) := by
  have hfilt : (Finset.univ.filter (fun i : Fin 4 ↦ 1 ≤ i.1 ∧ i.1 + 1 < 4)) = {1, 2} := by
    ext i; fin_cases i <;> decide
  rw [eval_internalFactorPoly, hfilt, Finset.prod_pair (by decide)]

/-- Double generating function $\Phi_4(w, z)$ for exact occurrences of the `"ACCGT"` pattern
(`dnaAccgtLengths = ![1, 2, 1, 1]`) on any 4-state IID probability space with state probabilities
`p : Fin 4 → ℝ` when `max 1 |w| * |z| < 1`. -/
theorem dnaAccgtGeneralDoubleGF_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Fin 4} {p : Fin 4 → ℝ}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = p j) {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ 4 dnaAccgtLengths dnaAccgtLengths ξ w z =
      ((1 - p 1 * z) * (1 - p 2 * z)) /
        ((1 - z) * (1 - p 1 * z) * (1 - p 2 * z) -
          (w - 1) * ∏ i : Fin 4,
            ((p i * z) ^ dnaAccgtLengths i * (1 - p i * z))) := by
  rw [exactRunDoubleGF_eq μ (by decide) hmeas hindep hprob one_le_dnaAccgtLengths hwz,
    eval_internalFactorPoly_four, ← mul_assoc (1 - z)]

/-- Double generating function $\Phi_4(w, z)$ for exact occurrences of `"ACCGT"` with nucleotide
probabilities `dnaProbs = ![1 / 10, 3 / 10, 2 / 10, 4 / 10]` on any 4-state IID probability space
when `max 1 |w| * |z| < 1`. -/
theorem dnaAccgtDoubleGF_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Fin 4}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = dnaProbs j) {w z : ℝ}
    (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF μ 4 dnaAccgtLengths dnaAccgtLengths ξ w z =
      ((1 - (3 / 10) * z) * (1 - (2 / 10) * z)) /
        ((1 - z) * (1 - (3 / 10) * z) * (1 - (2 / 10) * z) -
          (w - 1) * ∏ i : Fin 4,
            ((dnaProbs i * z) ^ dnaAccgtLengths i * (1 - dnaProbs i * z))) := by
  have hp1 : dnaProbs 1 = 3 / 10 := by rfl
  have hp2 : dnaProbs 2 = 2 / 10 := by rfl
  rw [dnaAccgtGeneralDoubleGF_eq μ hmeas hindep hprob hwz, hp1, hp2]

/-- Canonical `multiStateIIDMeasure` specialization of `dnaAccgtDoubleGF_eq`. -/
theorem multiStateIID_dnaAccgtDoubleGF_eq {w z : ℝ} (hwz : max 1 |w| * |z| < 1) :
    unifiedRunDoubleGF (multiStateIIDMeasure dnaProbs dnaProbs_nonneg sum_dnaProbs)
        4 dnaAccgtLengths dnaAccgtLengths (fun t ω ↦ ω t) w z =
      ((1 - (3 / 10) * z) * (1 - (2 / 10) * z)) /
        ((1 - z) * (1 - (3 / 10) * z) * (1 - (2 / 10) * z) -
          (w - 1) * ∏ i : Fin 4,
            ((dnaProbs i * z) ^ dnaAccgtLengths i * (1 - dnaProbs i * z))) :=
  dnaAccgtDoubleGF_eq (multiStateIIDMeasure dnaProbs dnaProbs_nonneg sum_dnaProbs)
    measurable_multiStateCoord (iIndepFun_multiStateCoord dnaProbs dnaProbs_nonneg sum_dnaProbs)
    (measureReal_multiStateCoord_eq dnaProbs dnaProbs_nonneg sum_dnaProbs) hwz

/-- The 5-nucleotide word `[0, 1, 1, 2, 3]` representing `"ACCGT"` in `Fin 4`. -/
def accgtWord : List (Fin 4) := [0, 1, 1, 2, 3]
theorem accgtWord_def : accgtWord = [0, 1, 1, 2, 3] := by rfl
@[simp, grind =] theorem length_accgtWord : accgtWord.length = 5 := by rfl

/-- The 50-nucleotide word formed by concatenating `10` consecutive copies of `accgtWord`. -/
def tenAccgtWord : List (Fin 4) := (List.replicate 10 accgtWord).flatten
theorem tenAccgtWord_def : tenAccgtWord = (List.replicate 10 accgtWord).flatten := by rfl
@[simp, grind =] theorem length_tenAccgtWord : tenAccgtWord.length = 50 := by decide

private def accgtBlocks : List (Fin 4 × ℕ) := [(0, 1), (1, 2), (2, 1), (3, 1)]
private def tenAccgtBlocks : List (Fin 4 × ℕ) := (List.replicate 10 accgtBlocks).flatten

private lemma isGeneralRunWindow_dnaAccgt_eq {slice : List (Fin 4 × ℕ)} :
    isGeneralRunWindow 4 dnaAccgtLengths (fun i ↦ some (dnaAccgtLengths i)) slice =
      decide (slice = accgtBlocks) := by
  rw [Bool.eq_iff_iff, isGeneralRunWindow_eq_true_iff, decide_eq_true_eq]
  refine ⟨fun ⟨hlen, hall⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, fun q ↦ ?_⟩⟩
  · have hget : ∀ q : Fin 4, slice[q.1]? = some (q, dnaAccgtLengths q) := fun q ↦ by
      obtain ⟨r, hr, hb⟩ := hall q
      rw [inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
      exact (Nat.le_antisymm hb.2 hb.1) ▸ hr
    have h0 := hget 0; have h1 := hget 1; have h2 := hget 2; have h3 := hget 3
    match slice, hlen with
    | [p0, p1, p2, p3], _ =>
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 by rfl,
        show (3 : Fin 4).1 = 3 by rfl, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]; rfl
  · fin_cases q <;> exact ⟨_, rfl, by simp [dnaAccgtLengths]⟩

private lemma runBlocks_tenAccgtWord : runBlocks tenAccgtWord = tenAccgtBlocks :=
  (eq_runBlocks_of_isChain_pos (bs := tenAccgtBlocks) (w := tenAccgtWord)
    (by decide) (by decide) rfl).symm

private lemma sum_le_and_eq_replicate_accgtBlocks :
    ∀ (r : ℕ) (idxs : List ℕ) (bs : List (Fin 4 × ℕ)), idxs.length = r →
      (∀ p ∈ bs, 1 ≤ p.2) → idxs.Pairwise (fun b₁ b₂ ↦ b₁ + 4 ≤ b₂) →
      (∀ b ∈ idxs, b + 4 ≤ bs.length ∧ (bs.drop b).take 4 = accgtBlocks) →
      5 * r ≤ (bs.map Prod.snd).sum ∧
        ((bs.map Prod.snd).sum ≤ 5 * r → bs = (List.replicate r accgtBlocks).flatten)
  | 0, _, bs, _, hpos, _, _ => by
    refine ⟨by simp, fun hsum ↦ ?_⟩
    cases bs with
    | nil => rfl
    | cons p _ =>
      have hp := hpos p List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, Nat.mul_zero] at hsum; omega
  | r + 1, [], _, hlen, _, _, _ => by simp at hlen
  | r + 1, b :: rest, bs, hlen, hpos, hgap, hvalid => by
    have hrest_r : rest.length = r := by simp only [List.length_cons] at hlen; omega
    obtain ⟨hb_le, hgap_rest⟩ := List.pairwise_cons.mp hgap
    obtain ⟨hb_len, hb_win⟩ := hvalid b List.mem_cons_self
    have hbs_split : bs = bs.take b ++ (bs.drop b).take 4 ++ bs.drop (b + 4) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    set bs' := bs.drop (b + 4)
    set rest' := rest.map (fun b' ↦ b' - (b + 4))
    have hpos' : ∀ p ∈ bs', 1 ≤ p.2 := fun p hp ↦ hpos p (List.mem_of_mem_drop hp)
    have hgap' : rest'.Pairwise (fun x₁ x₂ ↦ x₁ + 4 ≤ x₂) :=
      List.pairwise_map.mpr (hgap_rest.imp_of_mem fun {b₁ _} hb₁ _ _ ↦ by
        have := hb_le b₁ hb₁; omega)
    have hvalid' : ∀ x ∈ rest', x + 4 ≤ bs'.length ∧ (bs'.drop x).take 4 = accgtBlocks := by
      intro x hx; rcases List.mem_map.mp hx with ⟨b', hb', rfl⟩
      have hb'_min : b + 4 ≤ b' := hb_le b' hb'
      obtain ⟨hb'_len, hb'_win⟩ := hvalid b' (List.mem_cons_of_mem _ hb')
      refine ⟨by simp [bs']; omega, ?_⟩
      dsimp only [bs']; rw [List.drop_drop, show b + 4 + (b' - (b + 4)) = b' by omega, hb'_win]
    obtain ⟨hlo', heq'⟩ := sum_le_and_eq_replicate_accgtBlocks r rest' bs'
      (by simp [rest', hrest_r]) hpos' hgap' hvalid'
    have hsum_split :
        (bs.map Prod.snd).sum = ((bs.take b).map Prod.snd).sum + 5 + (bs'.map Prod.snd).sum := by
      have h5 : (accgtBlocks.map Prod.snd).sum = 5 := by decide
      conv_lhs => rw [hbs_split]
      rw [hb_win, List.map_append, List.map_append, List.sum_append, List.sum_append, h5]
    refine ⟨by omega, fun hhi ↦ ?_⟩
    have hpre_zero : ((bs.take b).map Prod.snd).sum = 0 := by omega
    have htake_nil : bs.take b = [] := by
      cases htake : bs.take b with
      | nil => rfl
      | cons p _ =>
        have hp : 1 ≤ p.2 := hpos p (List.mem_of_mem_take (htake ▸ List.mem_cons_self))
        rw [htake] at hpre_zero; simp only [List.map_cons, List.sum_cons] at hpre_zero; omega
    rw [hbs_split, htake_nil, hb_win, heq' (by omega), List.nil_append, List.replicate_succ,
      List.flatten_cons]

/-- Among all 4-state words `u` of length `50`, `unifiedRunWordCount` for exact `"ACCGT"` runs
(`dnaAccgtLengths = ![1, 2, 1, 1]`) equals `10` if and only if `u = tenAccgtWord`. -/
theorem unifiedRunWordCount_dnaAccgt_eq_ten_iff {u : List (Fin 4)} (hu : u.length = 50) :
    unifiedRunWordCount 4 dnaAccgtLengths dnaAccgtLengths u = 10 ↔ u = tenAccgtWord := by
  refine ⟨fun hcnt ↦ ?_, fun h ↦ ?_⟩
  · rw [unifiedRunWordCount_def, generalRunWordCount_def] at hcnt
    set bs := runBlocks u
    set idxs := (List.range bs.length).filter fun b ↦
      decide (b + 4 ≤ bs.length) &&
        isGeneralRunWindow 4 dnaAccgtLengths (fun i ↦ some (dnaAccgtLengths i))
          ((bs.drop b).take 4)
    have hlt_pair : idxs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hgap : idxs.Pairwise (fun b₁ b₂ ↦ b₁ + 4 ≤ b₂) :=
      hlt_pair.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hlt ↦ by
        simp only [idxs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hb₁ hb₂
        exact add_le_of_isGeneralRunWindow_lt hb₁.2.2 hb₂.2.2 hlt
    have hvalid : ∀ b ∈ idxs, b + 4 ≤ bs.length ∧ (bs.drop b).take 4 = accgtBlocks := by
      intro b hb
      simp only [idxs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        isGeneralRunWindow_dnaAccgt_eq] at hb
      exact hb.2
    have hbs_sum : (bs.map Prod.snd).sum = 50 := (sum_snd_runBlocks u).trans hu
    have hbs_eq : bs = tenAccgtBlocks :=
      (sum_le_and_eq_replicate_accgtBlocks 10 idxs bs hcnt
        (fun _ hp ↦ pos_snd_of_mem_runBlocks hp) hgap hvalid).2 (hbs_sum ▸ le_rfl)
    rw [← flatMap_runBlocks u]
    change bs.flatMap (fun p ↦ List.replicate p.2 p.1) = tenAccgtWord
    rw [hbs_eq]
    rfl
  · subst h
    rw [unifiedRunWordCount_def, generalRunWordCount_def, runBlocks_tenAccgtWord]
    simp_rw [isGeneralRunWindow_dnaAccgt_eq]
    decide

private lemma prod_map_flatten_replicate {α : Type*} (w : List α) (f : α → ℝ) :
    ∀ n : ℕ, (((List.replicate n w).flatten).map f).prod = ((w.map f).prod) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
      prod_map_flatten_replicate w f n, pow_succ']

/-- Exact closed-form probability `(9 / 12500) ^ 10` of observing `10` exact `"ACCGT"` runs in `50`
independent trials with nucleotide probabilities `dnaProbs = ![1 / 10, 3 / 10, 2 / 10, 4 / 10]`. -/
theorem dnaAccgtPMF_50_10_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Fin 4}
    (hmeas : ∀ t, Measurable (ξ t)) (hindep : iIndepFun ξ μ)
    (hprob : ∀ t j, μ.real {ω | ξ t ω = j} = dnaProbs j) :
    unifiedRunPMF μ 4 dnaAccgtLengths dnaAccgtLengths ξ 50 10 = (9 / 12500 : ℝ) ^ 10 := by
  rw [unifiedRunPMF_def, generalRunPMF_def]
  have hpred : ({ω : Ω | generalRunRV 4 dnaAccgtLengths (fun i ↦ some (dnaAccgtLengths i))
        ξ 50 ω = 10} : Set Ω) =
      {ω : Ω | unifiedRunWordCount 4 dnaAccgtLengths dnaAccgtLengths (prefixWord ξ 50 ω) = 10} := by
    ext ω; simp [generalRunRV_def, unifiedRunWordCount_def]
  rw [hpred, measureReal_prefixWord_pred μ hmeas hindep hprob 50
    (fun u ↦ unifiedRunWordCount 4 dnaAccgtLengths dnaAccgtLengths u = 10)]
  have hfilt : (wordsOfLength 4 50).filter
      (fun u ↦ unifiedRunWordCount 4 dnaAccgtLengths dnaAccgtLengths u = 10) = {tenAccgtWord} := by
    ext u
    simp only [Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hu, hcnt⟩ ↦ (unifiedRunWordCount_dnaAccgt_eq_ten_iff hu).mp hcnt,
      fun hu ↦ by subst hu; exact ⟨length_tenAccgtWord,
        (unifiedRunWordCount_dnaAccgt_eq_ten_iff length_tenAccgtWord).mpr rfl⟩⟩
  rw [hfilt, Finset.sum_singleton, tenAccgtWord_def, prod_map_flatten_replicate]
  congr 1
  simp only [accgtWord_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    dnaProbs_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Canonical `multiStateIIDMeasure` specialization of `dnaAccgtPMF_50_10_eq`. -/
theorem multiStateIID_dnaAccgtPMF_50_10_eq :
    unifiedRunPMF (multiStateIIDMeasure dnaProbs dnaProbs_nonneg sum_dnaProbs)
      4 dnaAccgtLengths dnaAccgtLengths (fun t ω ↦ ω t) 50 10 = (9 / 12500 : ℝ) ^ 10 :=
  dnaAccgtPMF_50_10_eq (multiStateIIDMeasure dnaProbs dnaProbs_nonneg sum_dnaProbs)
    measurable_multiStateCoord (iIndepFun_multiStateCoord dnaProbs dnaProbs_nonneg sum_dnaProbs)
    (measureReal_multiStateCoord_eq dnaProbs dnaProbs_nonneg sum_dnaProbs)

/-- Numerical bound and discrepancy witness for `(9 / 12500) ^ 10`: the exact probability is
strictly below `10 ^ (-31 : ℤ)` and differs from the value `6.34034 * 10 ^ (-27 : ℤ)` printed in
the Section 4 table. -/
theorem dnaAccgtPMF_50_10_lt_and_ne_table :
    (9 / 12500 : ℝ) ^ 10 < (10 : ℝ) ^ (-31 : ℤ) ∧
      (9 / 12500 : ℝ) ^ 10 ≠ 6.34034 * (10 : ℝ) ^ (-27 : ℤ) := by
  norm_num

end Papers.arxiv_2410_00571
