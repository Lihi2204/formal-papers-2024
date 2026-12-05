module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiayue Wang, Ben Boukai, "Early Detection
   of Treatment's Side Effect: A Sequential Approach", arXiv:2401.13760 (v1),
   https://arxiv.org/abs/2401.13760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13760.SequentialTest

/-!
# Exact Finite-Sample Moments and Variance of the Post-Test Estimator

Formalizes under standard Lean axioms the indicator decomposition, measurability, $L^q$
integrability, and exact finite-sample first moment, second moment, and variance of the post-test
proportion estimator $\hat{\theta}_{M^*}$ for Jiayue Wang and Ben Boukai, *Early Detection of
Treatment's Side Effect: A Sequential Approach* (`arXiv:2401.13760v1`).

## Main results

* `Papers.arxiv_2401_13760.postTestEstimator_eq_add_indicator`,
  `Papers.arxiv_2401_13760.measurable_postTestEstimator`,
  `Papers.arxiv_2401_13760.memLp_postTestEstimator`: indicator representation, measurability, and
  uniform $L^q$-boundedness of $\hat{\theta}_{M^*}$.
* `Papers.arxiv_2401_13760.integral_nonstopped_postTestEstimator`,
  `Papers.arxiv_2401_13760.measureReal_partialSum_pred_le_eq_one_sub_regularizedIncompleteBeta`,
  `Papers.arxiv_2401_13760.integral_stopped_postTestEstimator`,
  `Papers.arxiv_2401_13760.integral_postTestEstimator`: exact finite-sample first-moment
  formulas $E_\theta(\hat{\theta}_{M^*})$.
* `Papers.arxiv_2401_13760.integral_factorial_partialSum_le`,
  `Papers.arxiv_2401_13760.integral_sq_nonstopped_postTestEstimator`,
  `Papers.arxiv_2401_13760.integral_sq_stopped_postTestEstimator`,
  `Papers.arxiv_2401_13760.integral_sq_postTestEstimator`,
  `Papers.arxiv_2401_13760.variance_postTestEstimator`: exact finite-sample second moment and
  variance $\mathrm{Var}_\theta(\hat{\theta}_{M^*})$, together with the incomplete-beta evaluation
  of $P_\theta(S_{N - 2} \le k - 2)$.

## Source correspondence

* `1-d_c.tex:567-605` (Equations `(26)`–`(32)`): post-test proportion estimator
  $\hat{\theta}_{M^*}$, truncated binomial first and second factorial moments, stopped negative
  binomial reciprocal sums, and exact finite-sample variance of $\hat{\theta}_{M^*}$.
-/

public section

namespace Papers.arxiv_2401_13760

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

/-- Indicator-sum representation of the post-test estimator
$\hat{\theta}_{M^*} = \frac{S_N}{N} \mathbf{1}[S_N \le k] +
\frac{k + 1}{M_k} \mathbf{1}[M_k \le N]$. -/
theorem postTestEstimator_eq_add_indicator (N k : ℕ) (ω : ℕ → ℕ) :
    postTestEstimator N k ω =
      ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω +
        ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω' : ℝ)) ω := by
  classical
  rw [postTestEstimator_eq_add_ite]
  simp [Set.indicator_apply]

/-- Measurability of the post-test proportion estimator $\hat{\theta}_{M^*}$. -/
@[fun_prop]
theorem measurable_postTestEstimator (N k : ℕ) : Measurable (postTestEstimator N k) := by
  rw [funext (postTestEstimator_eq_add_indicator N k)]
  have hm1 : Measurable fun ω : ℕ → ℕ ↦ (partialSum N ω : ℝ) / (N : ℝ) := by fun_prop
  have hm2 : Measurable fun ω : ℕ → ℕ ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω : ℝ) := by
    fun_prop
  exact (hm1.indicator (measurableSet_le (measurable_partialSum N) measurable_const)).add
    (hm2.indicator (measurableSet_stopsBy N k))

/-- Boundedness implies $L^q$-integrability of the post-test estimator $\hat{\theta}_{M^*}$. -/
theorem memLp_postTestEstimator (N k : ℕ) (θ : ℝ) (q : ℝ≥0∞) :
    MemLp (postTestEstimator N k) q (bernoulliSeqMeasure θ) := by
  refine MemLp.of_bound (measurable_postTestEstimator N k).aestronglyMeasurable
    ((k : ℝ) / (N : ℝ) + 1) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [postTestEstimator_eq_add_indicator]
  have h1_nn : 0 ≤ ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
      (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
  have h2_nn : 0 ≤ ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
      (fun ω' ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω' : ℝ)) ω :=
    Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
  have h1_le : ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
      (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω ≤ (k : ℝ) / (N : ℝ) := by
    by_cases hle : partialSum N ω ≤ k
    · rw [Set.indicator_of_mem hle]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg N)
    · rw [Set.indicator_of_notMem hle]; positivity
  have h2_le : ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
      (fun ω' ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω' : ℝ)) ω ≤ 1 := by
    by_cases h : stopsBy N k ω
    · rw [Set.indicator_of_mem h]
      exact div_le_one_of_le₀
        (by exact_mod_cast (lt_stoppingTime_and_le_partialSum_of_hitsThreshold
          (stopsBy_iff.mp h).1).1)
        (Nat.cast_nonneg _)
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg h1_nn h2_nn)]
  exact add_le_add h1_le h2_le

/-- Integrability of $\hat{\theta}_{M^*}$ under $P_\theta$. -/
theorem integrable_postTestEstimator (N k : ℕ) (θ : ℝ) :
    Integrable (postTestEstimator N k) (bernoulliSeqMeasure θ) :=
  memLp_one_iff_integrable.mp (memLp_postTestEstimator N k θ 1)

/-- Integrability of $\hat{\theta}_{M^*}^2$ under $P_\theta$. -/
theorem integrable_sq_postTestEstimator (N k : ℕ) (θ : ℝ) :
    Integrable (fun ω ↦ (postTestEstimator N k ω) ^ 2) (bernoulliSeqMeasure θ) :=
  (memLp_postTestEstimator N k θ 2).integrable_sq

private lemma integrable_nonstopped_comp (N k : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    Integrable (({ω : ℕ → ℕ | partialSum N ω ≤ k}).indicator (fun ω ↦ g (partialSum N ω)))
      (bernoulliSeqMeasure θ) := by
  have heq : ({ω : ℕ → ℕ | partialSum N ω ≤ k}).indicator (fun ω ↦ g (partialSum N ω)) =
      (fun j : ℕ ↦ if j ≤ k then g j else 0) ∘ partialSum N := by
    ext ω; simp [Set.indicator_apply]
  rw [heq]
  have hbin : Integrable (fun j : ℕ ↦ if j ≤ k then g j else 0) Bin(N, clampUnitInterval θ) :=
    ProbabilityTheory.integrable_binomial _
  rw [← (hasLaw_partialSum θ N).map_eq] at hbin
  exact (integrable_map_measure hbin.aestronglyMeasurable
    (measurable_partialSum N).aemeasurable).mp hbin

private lemma integral_partialSum_comp (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (g : ℕ → ℝ) :
    ∫ ω, g (partialSum n ω) ∂bernoulliSeqMeasure θ =
      ∑ j ∈ Finset.Iic n, ((n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j)) * g j := by
  have hmap := integral_map (μ := bernoulliSeqMeasure θ) (measurable_partialSum n).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable
  rw [(hasLaw_partialSum θ n).map_eq] at hmap
  rw [← hmap, ProbabilityTheory.integral_binomial, coe_clampUnitInterval_of_mem_Icc hθ]
  simp [smul_eq_mul]

private lemma integral_partialSum_mul_pred {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ℕ → ℝ) :
    ∫ ω, (partialSum n ω : ℝ) * h (partialSum n ω - 1) ∂bernoulliSeqMeasure θ =
      (n : ℝ) * θ * ∫ ω, h (partialSum (n - 1) ω) ∂bernoulliSeqMeasure θ := by
  rw [integral_partialSum_comp n hθ (fun j ↦ (j : ℝ) * h (j - 1)),
    show Finset.Iic n = insert 0 (Finset.Icc 1 n) by
      ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  have hbij : ∑ j ∈ Finset.Icc 1 n,
        ((n.choose j : ℝ) * θ ^ j * (1 - θ) ^ (n - j)) * ((j : ℝ) * h (j - 1)) =
      ∑ i ∈ Finset.Iic (n - 1),
        ((n.choose (i + 1) : ℝ) * θ ^ (i + 1) * (1 - θ) ^ (n - (i + 1))) *
          (((i + 1 : ℕ) : ℝ) * h i) := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; have := Finset.mem_Icc.mp hj; exact Finset.mem_Iic.mpr (by omega)
    · intro i hi; have := Finset.mem_Iic.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj; have := Finset.mem_Icc.mp hj; omega
    · intro _ _; omega
    · intro j hj; have := Finset.mem_Icc.mp hj; rw [Nat.sub_add_cancel (by omega)]
  have hcongr : ∑ i ∈ Finset.Iic (n - 1),
        ((n.choose (i + 1) : ℝ) * θ ^ (i + 1) * (1 - θ) ^ (n - (i + 1))) *
          (((i + 1 : ℕ) : ℝ) * h i) =
      ∑ i ∈ Finset.Iic (n - 1), ((n : ℝ) * θ) *
          ((((n - 1).choose i : ℝ) * θ ^ i * (1 - θ) ^ ((n - 1) - i)) * h i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc : (n : ℝ) * ((n - 1).choose i : ℝ) =
        (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [show n - 1 + 1 = n by omega] using
        Nat.add_one_mul_choose_eq (n - 1) i)
    rw [show n - (i + 1) = (n - 1) - i by omega, pow_succ]
    linear_combination -(θ ^ i * θ * (1 - θ) ^ (n - 1 - i) * h i) * hc
  rw [hbij, hcongr, ← Finset.mul_sum, ← integral_partialSum_comp (n - 1) hθ h]

/-- First-moment decomposition
$E_\theta(\hat{\theta}_{M^*}) = E_\theta(\frac{S_N}{N}\mathbf{1}[S_N \le k]) +
E_\theta(\frac{k + 1}{M_k}\mathbf{1}[M_k \le N])$. -/
theorem integral_postTestEstimator_eq_add (N k : ℕ) (θ : ℝ) :
    ∫ ω, postTestEstimator N k ω ∂bernoulliSeqMeasure θ =
      (∫ ω, ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω ∂bernoulliSeqMeasure θ) +
        (∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω' : ℝ)) ω ∂bernoulliSeqMeasure θ) := by
  simp_rw [postTestEstimator_eq_add_indicator N k]
  exact integral_add (integrable_nonstopped_comp N k θ (fun j ↦ (j : ℝ) / (N : ℝ)))
    (integrable_indicator_stopsBy_comp N k θ (fun j ↦ ((k + 1 : ℕ) : ℝ) / (j : ℝ)))

/-- Truncated binomial first moment
$E_\theta(\frac{S_N}{N}\mathbf{1}[S_N \le k]) = \theta P_\theta(S_{N - 1} \le k - 1)$ for
$1 \le N$ and $\theta \in [0, 1]$, guarding `ℕ` subtraction via integer comparison. -/
theorem integral_nonstopped_postTestEstimator {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ ω, ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
        (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω ∂bernoulliSeqMeasure θ =
      θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} := by
  let h : ℕ → ℝ := fun i ↦ if (i : ℤ) ≤ (k : ℤ) - 1 then 1 / (N : ℝ) else 0
  have hpt : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
        (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω) =
      fun ω ↦ (partialSum N ω : ℝ) * h (partialSum N ω - 1) := by
    ext ω; dsimp [h]
    by_cases hz : partialSum N ω = 0
    · by_cases hle : partialSum N ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, hz, Nat.cast_zero, zero_div, zero_mul]
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem, hz, Nat.cast_zero, zero_mul]
    · have hiff : partialSum N ω ≤ k ↔ ((partialSum N ω - 1 : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by omega
      by_cases hle : partialSum N ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp hle)).elim]
        ring
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem,
          ite_eq_right_iff.mpr fun hm ↦ (hle (hiff.mpr hm)).elim, mul_zero]
  have hind : (fun ω : ℕ → ℕ ↦ h (partialSum (N - 1) ω)) =
      fun ω ↦ (1 / (N : ℝ)) *
        ({ω' : ℕ → ℕ | (partialSum (N - 1) ω' : ℤ) ≤ (k : ℤ) - 1}).indicator 1 ω := by
    ext ω; dsimp [h]; simp [Set.indicator_apply]
  have hmeas_z : MeasurableSet {ω : ℕ → ℕ | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} :=
    measurableSet_le (by fun_prop : Measurable fun ω : ℕ → ℕ ↦ (partialSum (N - 1) ω : ℤ))
      measurable_const
  rw [hpt, integral_partialSum_mul_pred hN hθ h, hind, integral_const_mul,
    integral_indicator_one hmeas_z]
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  field_simp [hN_ne]

private lemma measureReal_partialSum_int_le_eq_one_sub_beta {n r : ℕ} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hrn : r ≤ n + 1) :
    (bernoulliSeqMeasure θ).real {ω | (partialSum n ω : ℤ) ≤ (r : ℤ) - 1} =
      1 - TauCeti.regularizedIncompleteBeta (r : ℝ) ((n + 1 : ℝ) - r) θ := by
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : {ω : ℕ → ℕ | (partialSum n ω : ℤ) ≤ ((0 : ℕ) : ℤ) - 1} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega
    rw [hemp, measureReal_empty, Nat.cast_zero, sub_zero,
      TauCeti.regularizedIncompleteBeta_zero_left (by positivity) hθ.1, sub_self]
  · have hcompl : {ω : ℕ → ℕ | (partialSum n ω : ℤ) ≤ (r : ℤ) - 1} =
        ({ω : ℕ → ℕ | r ≤ partialSum n ω})ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; omega
    rw [hcompl, probReal_compl_eq_one_sub
        (measurableSet_le measurable_const (measurable_partialSum n)),
      (hasLaw_partialSum θ n).measureReal_eq (p := fun j : ℕ ↦ r ≤ j) .of_discrete,
      TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta,
      coe_clampUnitInterval_of_mem_Icc hθ]
    congr 2; linarith [show (r : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hrn]

/-- Regularized incomplete-beta evaluation
$P_\theta(S_{N - 1} \le k - 1) = 1 - \mathcal{I}_\theta(k, N - k)$ for $1 \le N$, $k \le N$, and
$\theta \in [0, 1]$. -/
theorem measureReal_partialSum_pred_le_eq_one_sub_regularizedIncompleteBeta {N k : ℕ}
    (hN : 1 ≤ N) (hkN : k ≤ N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} =
      1 - TauCeti.regularizedIncompleteBeta (k : ℝ) ((N : ℝ) - k) θ := by
  simpa [Nat.cast_sub hN] using
    measureReal_partialSum_int_le_eq_one_sub_beta hθ (show k ≤ (N - 1) + 1 by omega)

/-- Stopped inverse first moment
$E_\theta(\frac{k + 1}{M_k}\mathbf{1}[M_k \le N]) =
(k + 1) \sum_{j = k + 1}^N \frac{1}{j} P_\theta(M_k = j)$. -/
theorem integral_stopped_postTestEstimator (N k : ℕ) (θ : ℝ) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ ((k + 1 : ℕ) : ℝ) / (stoppingTime k ω' : ℝ)) ω ∂bernoulliSeqMeasure θ =
      ((k + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (k + 1) N,
          (1 / (j : ℝ)) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} := by
  rw [integral_indicator_stopsBy_comp (g := fun j ↦ ((k + 1 : ℕ) : ℝ) / (j : ℝ)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Combined exact first moment of the post-test estimator $\hat{\theta}_{M^*}$ for $1 \le N$ and
$\theta \in [0, 1]$. -/
theorem integral_postTestEstimator {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ ω, postTestEstimator N k ω ∂bernoulliSeqMeasure θ =
      θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} +
        ((k + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc (k + 1) N,
            (1 / (j : ℝ)) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} := by
  rw [integral_postTestEstimator_eq_add, integral_nonstopped_postTestEstimator hN k hθ,
    integral_stopped_postTestEstimator]

/-- Second-moment decomposition
$E_\theta(\hat{\theta}_{M^*}^2) = E_\theta(\frac{S_N^2}{N^2}\mathbf{1}[S_N \le k]) +
E_\theta(\frac{(k + 1)^2}{M_k^2}\mathbf{1}[M_k \le N])$, using $P_\theta$-a.e. disjointness of
$\{S_N \le k\}$ and $\{M_k \le N\}$. -/
theorem integral_sq_postTestEstimator_eq_add (N k : ℕ) (θ : ℝ) :
    ∫ ω, (postTestEstimator N k ω) ^ 2 ∂bernoulliSeqMeasure θ =
      (∫ ω, ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum N ω' : ℝ) ^ 2 / (N : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ) +
        (∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / (stoppingTime k ω' : ℝ) ^ 2) ω
          ∂bernoulliSeqMeasure θ) := by
  have hae : (fun ω : ℕ → ℕ ↦ (postTestEstimator N k ω) ^ 2) =ᵐ[bernoulliSeqMeasure θ]
      fun ω ↦ ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum N ω' : ℝ) ^ 2 / (N : ℝ) ^ 2) ω +
        ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
          (fun ω' ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / (stoppingTime k ω' : ℝ) ^ 2) ω := by
    filter_upwards [ae_stopsBy_iff_lt_partialSum N k θ] with ω hiff
    rw [postTestEstimator_eq_add_indicator]
    by_cases hstop : stopsBy N k ω
    · have hnotle : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} :=
        fun hle ↦ (not_le.mpr (hiff.mp hstop)) hle
      have hmem : ω ∈ {ω' : ℕ → ℕ | stopsBy N k ω'} := hstop
      rw [Set.indicator_of_notMem hnotle, Set.indicator_of_notMem hnotle,
        Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; ring
    · have hle : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} :=
        not_lt.mp fun hlt ↦ hstop (hiff.mpr hlt)
      have hnmem : ω ∉ {ω' : ℕ → ℕ | stopsBy N k ω'} := hstop
      rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle,
        Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem]; ring
  rw [integral_congr_ae hae]
  exact integral_add
    (integrable_nonstopped_comp N k θ (fun j ↦ (j : ℝ) ^ 2 / (N : ℝ) ^ 2))
    (integrable_indicator_stopsBy_comp N k θ (fun j ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / (j : ℝ) ^ 2))

/-- Truncated second factorial moment of $S_N \sim \mathcal{B}(N, \theta)$:
$E_\theta(S_N(S_N - 1)\mathbf{1}[S_N \le k]) = N(N - 1)\theta^2 P_\theta(S_{N - 2} \le k - 2)$
for $2 \le N$ and $\theta \in [0, 1]$. -/
theorem integral_factorial_partialSum_le {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ ω, ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
        (fun ω' ↦ (partialSum N ω' : ℝ) * ((partialSum N ω' : ℝ) - 1)) ω
        ∂bernoulliSeqMeasure θ =
      (N : ℝ) * ((N : ℝ) - 1) * θ ^ 2 *
        (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} := by
  let h₁ : ℕ → ℝ := fun i ↦ if (i : ℤ) ≤ (k : ℤ) - 1 then (i : ℝ) else 0
  let h₂ : ℕ → ℝ := fun i ↦ if (i : ℤ) ≤ (k : ℤ) - 2 then 1 else 0
  have hpt₁ : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
        (fun ω' ↦ (partialSum N ω' : ℝ) * ((partialSum N ω' : ℝ) - 1)) ω) =
      fun ω ↦ (partialSum N ω : ℝ) * h₁ (partialSum N ω - 1) := by
    ext ω; dsimp [h₁]
    by_cases hz : partialSum N ω = 0
    · by_cases hle : partialSum N ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, hz]; simp
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem, hz]; simp
    · have hiff : partialSum N ω ≤ k ↔ ((partialSum N ω - 1 : ℕ) : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hsub : ((partialSum N ω - 1 : ℕ) : ℝ) = (partialSum N ω : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      by_cases hle : partialSum N ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp hle)).elim, hsub]
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem,
          ite_eq_right_iff.mpr fun hm ↦ (hle (hiff.mpr hm)).elim, mul_zero]
  have hpt₂ : (fun ω : ℕ → ℕ ↦ h₁ (partialSum (N - 1) ω)) =
      fun ω ↦ (partialSum (N - 1) ω : ℝ) * h₂ (partialSum (N - 1) ω - 1) := by
    ext ω; dsimp [h₁, h₂]
    by_cases hz : partialSum (N - 1) ω = 0
    · rw [hz]; simp
    · have hiff : (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1 ↔
          ((partialSum (N - 1) ω - 1 : ℕ) : ℤ) ≤ (k : ℤ) - 2 := by omega
      by_cases hle : (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hle).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn (hiff.mp hle)).elim, mul_one]
      · rw [ite_eq_right_iff.mpr fun hm ↦ (hle hm).elim,
          ite_eq_right_iff.mpr fun hm ↦ (hle (hiff.mpr hm)).elim, mul_zero]
  have hind : (fun ω : ℕ → ℕ ↦ h₂ (partialSum (N - 1 - 1) ω)) =
      ({ω : ℕ → ℕ | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2}).indicator 1 := by
    ext ω; dsimp [h₂]; simp [Set.indicator_apply, show N - 1 - 1 = N - 2 by omega]
  have hmeas_z : MeasurableSet {ω : ℕ → ℕ | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} :=
    measurableSet_le (by fun_prop : Measurable fun ω : ℕ → ℕ ↦ (partialSum (N - 2) ω : ℤ))
      measurable_const
  rw [hpt₁, integral_partialSum_mul_pred (by omega : 1 ≤ N) hθ h₁, hpt₂,
    integral_partialSum_mul_pred (by omega : 1 ≤ N - 1) hθ h₂, hind,
    integral_indicator_one hmeas_z, Nat.cast_sub (by omega), Nat.cast_one]
  ring

/-- Truncated binomial second moment
$E_\theta(\frac{S_N^2}{N^2}\mathbf{1}[S_N \le k]) =
\frac{(N - 1)\theta^2 P_\theta(S_{N - 2} \le k - 2)}{N} +
\frac{\theta P_\theta(S_{N - 1} \le k - 1)}{N}$ for $1 \le N$ and $\theta \in [0, 1]$. -/
theorem integral_sq_nonstopped_postTestEstimator {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ ω, ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
        (fun ω' ↦ (partialSum N ω' : ℝ) ^ 2 / (N : ℝ) ^ 2) ω ∂bernoulliSeqMeasure θ =
      ((N : ℝ) - 1) * θ ^ 2 *
          (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} / (N : ℝ) +
        θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} /
          (N : ℝ) := by
  by_cases hN2 : 2 ≤ N
  · have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hpt : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum N ω' : ℝ) ^ 2 / (N : ℝ) ^ 2) ω) =
        fun ω ↦ (1 / (N : ℝ) ^ 2) * ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
            (fun ω' ↦ (partialSum N ω' : ℝ) * ((partialSum N ω' : ℝ) - 1)) ω +
          (1 / (N : ℝ)) * ({ω' : ℕ → ℕ | partialSum N ω' ≤ k}).indicator
            (fun ω' ↦ (partialSum N ω' : ℝ) / (N : ℝ)) ω := by
      ext ω
      by_cases hle : partialSum N ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        field_simp [hN_ne]; ring
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum N ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem,
          Set.indicator_of_notMem hnmem]; ring
    rw [hpt, integral_add
        ((integrable_nonstopped_comp N k θ
          (fun j ↦ (j : ℝ) * ((j : ℝ) - 1))).const_mul (1 / (N : ℝ) ^ 2))
        ((integrable_nonstopped_comp N k θ
          (fun j ↦ (j : ℝ) / (N : ℝ))).const_mul (1 / (N : ℝ))),
      integral_const_mul, integral_const_mul, integral_factorial_partialSum_le hN2 k hθ,
      integral_nonstopped_postTestEstimator hN k hθ]
    field_simp [hN_ne]
  · have hN1 : N = 1 := by omega
    subst hN1
    have hae : (fun ω : ℕ → ℕ ↦ ({ω' : ℕ → ℕ | partialSum 1 ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum 1 ω' : ℝ) ^ 2 / ((1 : ℕ) : ℝ) ^ 2) ω) =ᵐ[bernoulliSeqMeasure θ]
        fun ω ↦ ({ω' : ℕ → ℕ | partialSum 1 ω' ≤ k}).indicator
          (fun ω' ↦ (partialSum 1 ω' : ℝ) / ((1 : ℕ) : ℝ)) ω := by
      filter_upwards [ae_partialSum_le θ 1] with ω hle1
      have h01 : partialSum 1 ω = 0 ∨ partialSum 1 ω = 1 := by omega
      by_cases hle : partialSum 1 ω ≤ k
      · have hmem : ω ∈ {ω' : ℕ → ℕ | partialSum 1 ω' ≤ k} := hle
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        rcases h01 with hval | hval <;> rw [hval] <;> norm_num
      · have hnmem : ω ∉ {ω' : ℕ → ℕ | partialSum 1 ω' ≤ k} := hle
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnmem]
    rw [integral_congr_ae hae, integral_nonstopped_postTestEstimator le_rfl k hθ]
    simp

/-- Regularized incomplete-beta evaluation
$P_\theta(S_{N - 2} \le k - 2) = 1 - \mathcal{I}_\theta(k - 1, N - k)$ for $2 \le N$, $1 \le k$,
$k \le N$, and $\theta \in [0, 1]$. -/
theorem measureReal_partialSum_sub_two_le_eq_one_sub_regularizedIncompleteBeta {N k : ℕ}
    (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} =
      1 - TauCeti.regularizedIncompleteBeta ((k : ℝ) - 1) ((N : ℝ) - k) θ := by
  have h := measureReal_partialSum_int_le_eq_one_sub_beta (n := N - 2) (r := k - 1) hθ
    (by omega)
  have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
  have hsub2 : ((N - 2 : ℕ) : ℝ) + 1 - ((k - 1 : ℕ) : ℝ) = (N : ℝ) - k := by
    rw [Nat.cast_sub hN, hsub1]; norm_num; ring
  have hset : {ω : ℕ → ℕ | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} =
      {ω : ℕ → ℕ | (partialSum (N - 2) ω : ℤ) ≤ ((k - 1 : ℕ) : ℤ) - 1} := by
    ext ω; simp only [mem_ofPred_eq]; omega
  rw [hset, h, hsub1, ← hsub1, hsub2]

/-- Stopped inverse second moment
$E_\theta(\frac{(k + 1)^2}{M_k^2}\mathbf{1}[M_k \le N]) =
(k + 1)^2 \sum_{j = k + 1}^N \frac{1}{j^2} P_\theta(M_k = j)$. -/
theorem integral_sq_stopped_postTestEstimator (N k : ℕ) (θ : ℝ) :
    ∫ ω, ({ω' : ℕ → ℕ | stopsBy N k ω'}).indicator
        (fun ω' ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / (stoppingTime k ω' : ℝ) ^ 2) ω
        ∂bernoulliSeqMeasure θ =
      ((k + 1 : ℕ) : ℝ) ^ 2 *
        ∑ j ∈ Finset.Icc (k + 1) N,
          (1 / (j : ℝ) ^ 2) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} := by
  rw [integral_indicator_stopsBy_comp (g := fun j ↦ ((k + 1 : ℕ) : ℝ) ^ 2 / (j : ℝ) ^ 2),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Combined exact second moment of the post-test estimator $\hat{\theta}_{M^*}$ for $1 \le N$ and
$\theta \in [0, 1]$. -/
theorem integral_sq_postTestEstimator {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    ∫ ω, (postTestEstimator N k ω) ^ 2 ∂bernoulliSeqMeasure θ =
      ((N : ℝ) - 1) * θ ^ 2 *
          (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} / (N : ℝ) +
        θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} /
          (N : ℝ) +
        ((k + 1 : ℕ) : ℝ) ^ 2 *
          ∑ j ∈ Finset.Icc (k + 1) N,
            (1 / (j : ℝ) ^ 2) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j} := by
  rw [integral_sq_postTestEstimator_eq_add, integral_sq_nonstopped_postTestEstimator hN k hθ,
    integral_sq_stopped_postTestEstimator]

/-- Combined exact finite-sample variance of the post-test estimator $\hat{\theta}_{M^*}$ for
$1 \le N$ and $\theta \in [0, 1]$. -/
theorem variance_postTestEstimator {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Var[postTestEstimator N k; bernoulliSeqMeasure θ] =
      (((N : ℝ) - 1) * θ ^ 2 *
            (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 2) ω : ℤ) ≤ (k : ℤ) - 2} /
            (N : ℝ) +
          θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} /
            (N : ℝ) +
          ((k + 1 : ℕ) : ℝ) ^ 2 *
            ∑ j ∈ Finset.Icc (k + 1) N,
              (1 / (j : ℝ) ^ 2) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j}) -
        (θ * (bernoulliSeqMeasure θ).real {ω | (partialSum (N - 1) ω : ℤ) ≤ (k : ℤ) - 1} +
          ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.Icc (k + 1) N,
              (1 / (j : ℝ)) * (bernoulliSeqMeasure θ).real {ω | stoppingTime k ω = j}) ^ 2 := by
  rw [variance_eq_sub (memLp_postTestEstimator N k θ 2)]
  change (∫ ω, (postTestEstimator N k ω) ^ 2 ∂bernoulliSeqMeasure θ) -
      (∫ ω, postTestEstimator N k ω ∂bernoulliSeqMeasure θ) ^ 2 = _
  rw [integral_sq_postTestEstimator hN k hθ, integral_postTestEstimator hN k hθ]

end Papers.arxiv_2401_13760
