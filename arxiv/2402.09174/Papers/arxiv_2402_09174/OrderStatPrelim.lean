module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09174.Defs
public import TauCeti.Probability.Cdf

/-!
# Order Statistics of Independent Non-Identical Random Variables: Theorems 2.1 and 2.2

Formalizes the distribution theory and stochastic comparison results for order statistics of
independent non-identical random variables from Section 2 (Theorems 2.1 and 2.2,
`manuscript_revised__1_.tex`, lines 100–107) and Section 3.2 (equations `\label{eq2}` and
`\label{eq3}`, lines 294–300) of Amarjit Kundu, Shovan Chowdhury, and Bidhan Modok,
*"Stochastic Comparisons of Random Extremes from Non-Identical Random Variables"*
(`arXiv:2402.09174`):

- Probability-measure instances for `orderStatMeasure`, `minOrderStatMeasure`, and
  `maxOrderStatMeasure`.
- Exact product formulas for the sample-minimum survival function
  $\bar F_{1:n}(x) = \prod_{i=1}^n \bar F_i(x)$ (`survivalFun_minOrderStatMeasure`) and the
  sample-maximum cumulative distribution function $F_{n:n}(x) = \prod_{i=1}^n F_i(x)$
  (`cdf_maxOrderStatMeasure`).
- Exact Poisson-binomial cylinder decomposition for the cumulative distribution function and
  survival function of the general $k$-th order statistic $X_{(k:m)}$ (`poissonBinomPMF`,
  `poissonBinomTail`, `cdf_orderStatMeasure`, `survivalFun_orderStatMeasure`).
- Algebraic recursion, log-concavity, and coordinatewise ratio monotonicity of `poissonBinomTail`.
- **Theorem 2.1 (`\label{theo11}`, lines 100–103)**: For independent random variables
  $X_1, \dots, X_m$, $X_{(k:m-1)} \ge_{hr} X_{(k:m)}$ for $1 \le k \le m - 1$
  (`theorem2_1_orderStat_hazardRateLe`), together with its multi-step minimum corollary
  $X_{1:n_1} \ge_{hr} X_{1:n_2}$ for $1 \le n_1 \le n_2$ (`minOrderStatMeasure_hazardRateLe_of_le`)
  and the $RR_2$ kernel property of $(n, x) \mapsto \bar F_{1:n}(x)$
  (`isRR2KernelOn_survivalFun_minOrderStatMeasure`).
- **Theorem 2.2 (`\label{theo12}`, lines 104–107)**: For independent random variables
  $X_1, \dots, X_m$, $X_{(k-1:m-1)} \le_{rh} X_{(k:m)}$ for $2 \le k \le m$
  (`theorem2_2_orderStat_revHazardRateLe`), together with its multi-step maximum corollary
  $X_{n_1:n_1} \le_{rh} X_{n_2:n_2}$ for $1 \le n_1 \le n_2$
  (`maxOrderStatMeasure_revHazardRateLe_of_le`) and the $TP_2$ kernel property of
  $(n, x) \mapsto F_{n:n}(x)$ (`isTP2KernelOn_cdf_maxOrderStatMeasure`).
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ## Probability-Measure Instances and Sample Extremes Formulas -/

/-- For $1 \le k \le m$, the law `orderStatMeasure μ m k` of the $k$-th order statistic $X_{(k:m)}$
of independent probability measures is a probability measure. -/
theorem isProbabilityMeasure_orderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    IsProbabilityMeasure (orderStatMeasure μ m k) := by
  rw [orderStatMeasure_of_bounds μ hk1 hkm]
  have hmeas : Measurable (fun x : Fin m → ℝ ↦
      TauCeti.orderStatistic ⟨k - 1, by omega⟩ x) := TauCeti.measurable_orderStatistic _
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- For $1 \le n$, the law `minOrderStatMeasure μ n` of the sample minimum $X_{1:n}$ is a
probability measure. -/
theorem isProbabilityMeasure_minOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (minOrderStatMeasure μ n) := by
  rw [minOrderStatMeasure_def]
  exact isProbabilityMeasure_orderStatMeasure μ le_rfl hn

/-- For $1 \le n$, the law `maxOrderStatMeasure μ n` of the sample maximum $X_{n:n}$ is a
probability measure. -/
theorem isProbabilityMeasure_maxOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (maxOrderStatMeasure μ n) := by
  rw [maxOrderStatMeasure_def]
  exact isProbabilityMeasure_orderStatMeasure μ hn le_rfl

/-- Survival function of the sample minimum $X_{1:n} = \min\{X_1, \dots, X_n\}$ of independent
non-identical random variables (`manuscript_revised__1_.tex`, line 294):
$\bar F_{1:n}(x) = \prod_{i=1}^n \bar F_{X_i}(x)$. -/
theorem survivalFun_minOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    survivalFun (minOrderStatMeasure μ n) x = ∏ i : Fin n, survivalFun (μ i) x := by
  rw [minOrderStatMeasure_def, orderStatMeasure_of_bounds μ le_rfl hn]
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hzero : (fun z : Fin n → ℝ ↦ TauCeti.orderStatistic ⟨1 - 1, by omega⟩ z) =
      fun z ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ z i := by
    ext z
    have hidx : (⟨1 - 1, by omega⟩ : Fin n) = 0 := by ext; simp
    rw [hidx, TauCeti.orderStatistic_zero]
  rw [hzero]
  have hi : iIndepFun (fun i (y : Fin n → ℝ) ↦ y i) (Measure.pi fun i : Fin n ↦ μ i) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n,
      HasLaw (fun y : Fin n → ℝ ↦ y i) (μ i) (Measure.pi fun i : Fin n ↦ μ i) :=
    fun i ↦ (measurePreserving_eval (fun i : Fin n ↦ μ i) i).hasLaw
  exact survivalFun_min_indep hi hlaw x

/-- Cumulative distribution function of the sample maximum $X_{n:n} = \max\{X_1, \dots, X_n\}$ of
independent non-identical random variables (`manuscript_revised__1_.tex`, line 294):
$F_{n:n}(x) = \prod_{i=1}^n F_{X_i}(x)$. -/
theorem cdf_maxOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    cdf (maxOrderStatMeasure μ n) x = ∏ i : Fin n, cdf (μ i) x := by
  rcases n with _ | m
  · omega
  · rw [maxOrderStatMeasure_def, orderStatMeasure_of_bounds μ hn le_rfl]
    have hlast : (fun z : Fin (m + 1) → ℝ ↦
        TauCeti.orderStatistic ⟨(m + 1) - 1, by omega⟩ z) =
        fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i := by
      ext z
      have hidx : (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
      rw [hidx, TauCeti.orderStatistic_last]
    rw [hlast]
    have hi : iIndepFun (fun i (y : Fin (m + 1) → ℝ) ↦ y i)
        (Measure.pi fun i : Fin (m + 1) ↦ μ i) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw : ∀ i : Fin (m + 1),
        HasLaw (fun y : Fin (m + 1) → ℝ ↦ y i) (μ i)
          (Measure.pi fun i : Fin (m + 1) ↦ μ i) :=
      fun i ↦ (measurePreserving_eval (fun i : Fin (m + 1) ↦ μ i) i).hasLaw
    exact TauCeti.Probability.cdf_max_indep hi hlaw x

/-! ## Poisson-Binomial Exact-Count and Tail Polynomials -/

/-- The Poisson-binomial exact-count polynomial
$E_{j,m}(p) = \sum_{|A| = j} \prod_{i \in A} p_i \prod_{i \notin A} (1 - p_i)$ for $m$ independent
Bernoulli trials with success probabilities $p_0, \dots, p_{m-1}$. -/
def poissonBinomPMF (m j : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ A.card = j),
    ∏ i : Fin m, if i ∈ A then p i else 1 - p i

theorem poissonBinomPMF_def (m j : ℕ) (p : Fin m → ℝ) :
    poissonBinomPMF m j p =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ A.card = j),
        ∏ i : Fin m, if i ∈ A then p i else 1 - p i := by rfl

/-- The Poisson-binomial upper-tail polynomial
$H_{r,m}(p) = \sum_{j=r}^m E_{j,m}(p)$ expressing the probability of at least $r$ successes among
$m$ independent Bernoulli trials with success probabilities $p_0, \dots, p_{m-1}$. -/
def poissonBinomTail (m r : ℕ) (p : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r m, poissonBinomPMF m j p

theorem poissonBinomTail_def (m r : ℕ) (p : Fin m → ℝ) :
    poissonBinomTail m r p = ∑ j ∈ Finset.Icc r m, poissonBinomPMF m j p := by rfl

private theorem poissonBinomPMF_eq_zero_of_lt {m j : ℕ} (h : m < j) (p : Fin m → ℝ) :
    poissonBinomPMF m j p = 0 := by
  rw [poissonBinomPMF_def]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  rw [Finset.mem_filter] at hA
  have hle : A.card ≤ m := by simpa using A.card_le_univ
  omega

private theorem poissonBinomTail_eq_zero_of_lt {m r : ℕ} (h : m < r) (p : Fin m → ℝ) :
    poissonBinomTail m r p = 0 := by
  rw [poissonBinomTail_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

@[simp]
theorem poissonBinomPMF_zero_zero (p : Fin 0 → ℝ) : poissonBinomPMF 0 0 p = 1 := by
  rw [poissonBinomPMF_def]
  have hfilter : Finset.univ.filter (fun A : Finset (Fin 0) ↦ A.card = 0) = {∅} := by
    ext A
    rcases Finset.eq_empty_of_isEmpty A with rfl
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.card_empty, Finset.mem_singleton,
      and_self]
  rw [hfilter, Finset.sum_singleton]
  exact Fintype.prod_empty _

theorem poissonBinomPMF_nonneg {m : ℕ} (j : ℕ) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ poissonBinomPMF m j p := by
  rw [poissonBinomPMF_def]
  refine Finset.sum_nonneg fun A _ ↦ Finset.prod_nonneg fun i _ ↦ ?_
  by_cases hi : i ∈ A
  · simp [hi, (hp i).1]
  · simp [hi]; linarith [(hp i).2]

theorem poissonBinomTail_nonneg {m : ℕ} (r : ℕ) {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ poissonBinomTail m r p := by
  rw [poissonBinomTail_def]
  exact Finset.sum_nonneg fun j _ ↦ poissonBinomPMF_nonneg j hp

/-- One-step tail decomposition $H_{r,m}(p) = E_{r,m}(p) + H_{r+1,m}(p)$ for all
$r \in \mathbb{N}$. -/
theorem poissonBinomTail_eq_add_succ (m r : ℕ) (p : Fin m → ℝ) :
    poissonBinomTail m r p = poissonBinomPMF m r p + poissonBinomTail m (r + 1) p := by
  by_cases hrm : r ≤ m
  · rw [poissonBinomTail_def, poissonBinomTail_def, ← Finset.insert_Icc_add_one_left_eq_Icc hrm,
      Finset.sum_insert (by simp)]
  · have hgt : m < r := lt_of_not_ge hrm
    rw [poissonBinomTail_eq_zero_of_lt hgt, poissonBinomPMF_eq_zero_of_lt hgt,
      poissonBinomTail_eq_zero_of_lt (by omega), add_zero]

theorem poissonBinomTail_antitone {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    Antitone (fun r ↦ poissonBinomTail m r p) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [poissonBinomTail_eq_add_succ m r p]
  linarith [poissonBinomPMF_nonneg r hp]

/-! ## Cylinder Decomposition for the CDF of $X_{(k:m)}$ -/

private def orderStatCylinder (m : ℕ) (x : ℝ) (A : Finset (Fin m)) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i : Fin m ↦ if i ∈ A then Set.Iic x else Set.Ioi x

private theorem mem_orderStatCylinder_iff {m : ℕ} {x : ℝ} {A : Finset (Fin m)}
    {z : Fin m → ℝ} :
    z ∈ orderStatCylinder m x A ↔ Finset.univ.filter (fun i : Fin m ↦ z i ≤ x) = A := by
  simp only [orderStatCylinder, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · specialize h i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, Set.mem_Iic] at h
      exact ⟨fun _ ↦ hi, fun _ ↦ h⟩
    · simp only [hi, ↓reduceIte, Set.mem_Ioi] at h
      exact ⟨fun hle ↦ (not_le_of_gt h hle).elim, fun h' ↦ (hi h').elim⟩
  · specialize h i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, Set.mem_Iic]
      exact h.mpr hi
    · simp only [hi, ↓reduceIte, Set.mem_Ioi]
      exact lt_of_not_ge (mt h.mp hi)

private theorem pairwiseDisjoint_orderStatCylinder (m : ℕ) (x : ℝ)
    (S : Finset (Finset (Fin m))) :
    (S : Set (Finset (Fin m))).PairwiseDisjoint (orderStatCylinder m x) := by
  intro A _ B _ hAB
  rw [Function.onFun, Set.disjoint_left]
  intro z hzA hzB
  rw [mem_orderStatCylinder_iff] at hzA hzB
  exact hAB (hzA.symm.trans hzB)

private theorem measurableSet_orderStatCylinder (m : ℕ) (x : ℝ) (A : Finset (Fin m)) :
    MeasurableSet (orderStatCylinder m x A) := by
  refine MeasurableSet.univ_pi fun i ↦ ?_
  by_cases hi : i ∈ A
  · simp [hi, measurableSet_Iic]
  · simp [hi, measurableSet_Ioi]

private theorem measureReal_pi_orderStatCylinder (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) (x : ℝ) (A : Finset (Fin m)) :
    (Measure.pi fun i : Fin m ↦ μ i).real (orderStatCylinder m x A) =
      ∏ i : Fin m, if i ∈ A then cdf (μ i) x else 1 - cdf (μ i) x := by
  rw [measureReal_def, orderStatCylinder, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ A
  · simp [hi, cdf_eq_real, measureReal_def]
  · simp [hi, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Exact Poisson-binomial tail formula for the cumulative distribution function of the $k$-th
order statistic $X_{(k:m)}$ of independent non-identical random variables:
$F_{(k:m)}(x) = \sum_{j=k}^m \sum_{|A|=j} \prod_{i \in A} F_{X_i}(x)
\prod_{i \notin A} \bar F_{X_i}(x)$. -/
theorem cdf_orderStatMeasure (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    cdf (orderStatMeasure μ m k) x =
      poissonBinomTail m k (fun i : Fin m ↦ cdf (μ i) x) := by
  rw [orderStatMeasure_of_bounds μ hk1 hkm]
  have hmeas : Measurable (fun z : Fin m → ℝ ↦
      TauCeti.orderStatistic ⟨k - 1, by omega⟩ z) := TauCeti.measurable_orderStatistic _
  rw [Measure.cdf_map (Measure.pi fun i : Fin m ↦ μ i) _ hmeas.aemeasurable x]
  change (Measure.pi fun i : Fin m ↦ μ i).real
      (TauCeti.orderStatistic ⟨k - 1, by omega⟩ ⁻¹' Set.Iic x) = _
  rw [TauCeti.preimage_orderStatistic_Iic]
  have hset : {z : Fin m → ℝ | (⟨k - 1, by omega⟩ : Fin m).val <
        (Finset.univ.filter (fun i : Fin m ↦ z i ≤ x)).card} =
      ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin m) ↦ k ≤ A.card),
        orderStatCylinder m x A := by
    ext z
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_orderStatCylinder_iff]
    constructor
    · intro hlt
      change k - 1 < (Finset.univ.filter (fun i : Fin m ↦ z i ≤ x)).card at hlt
      refine ⟨Finset.univ.filter (fun i : Fin m ↦ z i ≤ x), ?_, rfl⟩
      omega
    · rintro ⟨A, hkA, rfl⟩
      change k - 1 < (Finset.univ.filter (fun i : Fin m ↦ z i ≤ x)).card
      omega
  rw [hset, measureReal_biUnion_finset
    (pairwiseDisjoint_orderStatCylinder m x _)
    (fun A _ ↦ measurableSet_orderStatCylinder m x A)]
  simp_rw [measureReal_pi_orderStatCylinder μ m x]
  rw [poissonBinomTail_def]
  simp_rw [poissonBinomPMF_def]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hkA ↦ ⟨A.card, ⟨hkA, by simpa using A.card_le_univ⟩, rfl⟩, ?_⟩
    rintro ⟨j, ⟨hkj, _⟩, rfl⟩
    exact hkj
  · intro j₁ _ j₂ _ hj
    rw [Function.onFun, Finset.disjoint_left]
    intro A hA1 hA2
    rw [Finset.mem_filter] at hA1 hA2
    exact hj (hA1.2.symm.trans hA2.2)

/-! ## Algebraic Recursion for `poissonBinomPMF` and `poissonBinomTail` -/

/-- Exact recursion for `poissonBinomPMF (n + 1) j p` obtained by conditioning on whether
`Fin.last n ∈ A`. -/
theorem poissonBinomPMF_succ (n j : ℕ) (p : Fin (n + 1) → ℝ) :
    poissonBinomPMF (n + 1) j p =
      (1 - p (Fin.last n)) * poissonBinomPMF n j (p ∘ Fin.castSucc) +
        p (Fin.last n) *
          (if j = 0 then 0 else poissonBinomPMF n (j - 1) (p ∘ Fin.castSucc)) := by
  let S := Finset.univ.filter (fun A : Finset (Fin (n + 1)) ↦ A.card = j)
  rw [poissonBinomPMF_def,
    ← Finset.sum_filter_add_sum_filter_not S (fun A : Finset (Fin (n + 1)) ↦ Fin.last n ∈ A),
    add_comm]
  congr 1
  · rw [poissonBinomPMF_def, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun B _ ↦ B.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map,
        Finset.mem_map, Fin.castSuccEmb_apply] at hB ⊢
      refine ⟨hB, ?_⟩
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    · intro B₁ _ B₂ _ hEq
      exact Finset.map_injective Fin.castSuccEmb hEq
    · intro A hA
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ Fin.castSucc i ∈ A)
      have hBA : B.map Fin.castSuccEmb = A := by
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, hA.2, iff_false, not_exists, not_and]
          intro i _
          exact Fin.castSucc_ne_last i
        · intro i
          simp [B]
      refine ⟨B, ?_, hBA⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.card_map Fin.castSuccEmb, hBA, hA.1]
    · intro B _
      rw [Fin.prod_univ_castSucc]
      have hlast : Fin.last n ∉ B.map Fin.castSuccEmb := by
        rw [Finset.mem_map]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      simp only [hlast, ↓reduceIte, mul_comm (1 - p (Fin.last n))]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Function.comp_apply]
  · split_ifs with hj0
    · subst hj0
      rw [mul_zero]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero] at hA
      have hA1 := hA.1
      subst hA1
      exact (Finset.notMem_empty _ hA.2).elim
    · rw [poissonBinomPMF_def, Finset.mul_sum]
      symm
      refine Finset.sum_bij
        (fun B _ ↦ insert (Fin.last n) (B.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
      · intro B hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
        have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
          rw [Finset.mem_map]
          rintro ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.card_insert_of_notMem hnot, Finset.card_map, hB,
          Finset.mem_insert_self, and_true]
        omega
      · intro B₁ _ B₂ _ hEq
        ext i
        have hmem : Fin.castSucc i ∈ insert (Fin.last n) (B₁.map Fin.castSuccEmb) ↔
            Fin.castSucc i ∈ insert (Fin.last n) (B₂.map Fin.castSuccEmb) := by
          rw [hEq]
        simpa [Fin.castSucc_ne_last] using hmem
      · intro A hA
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ Fin.castSucc i ∈ A)
        have hnot : Fin.last n ∉ B.map Fin.castSuccEmb := by
          rw [Finset.mem_map]
          rintro ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        have hBA : insert (Fin.last n) (B.map Fin.castSuccEmb) = A := by
          ext x
          refine Fin.lastCases ?_ ?_ x
          · simp [hA.2]
          · intro i
            simp [B, Fin.castSucc_ne_last]
        refine ⟨B, ?_, hBA⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcard : (insert (Fin.last n) (B.map Fin.castSuccEmb)).card = B.card + 1 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        rw [hBA, hA.1] at hcard
        omega
      · intro B _
        rw [Fin.prod_univ_castSucc]
        simp only [Finset.mem_insert_self, ↓reduceIte, mul_comm (p (Fin.last n))]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Function.comp_apply, Fin.castSucc_ne_last]

/-- Exact recursion for `poissonBinomTail (n + 1) r p` for $r \ge 1$. -/
theorem poissonBinomTail_succ (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (p : Fin (n + 1) → ℝ) :
    poissonBinomTail (n + 1) r p =
      (1 - p (Fin.last n)) * poissonBinomTail n r (p ∘ Fin.castSucc) +
        p (Fin.last n) * poissonBinomTail n (r - 1) (p ∘ Fin.castSucc) := by
  let q := p ∘ Fin.castSucc
  have hsplit : poissonBinomTail (n + 1) r p =
      (1 - p (Fin.last n)) * (∑ j ∈ Finset.Icc r (n + 1), poissonBinomPMF n j q) +
        p (Fin.last n) * (∑ j ∈ Finset.Icc r (n + 1), poissonBinomPMF n (j - 1) q) := by
    rw [poissonBinomTail_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by omega
    rw [poissonBinomPMF_succ n j p, ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]
  rw [hsplit]
  congr 2
  · by_cases hrn : r ≤ n + 1
    · rw [← Finset.insert_Icc_right_eq_Icc_add_one hrn,
        Finset.sum_insert (by simp), poissonBinomPMF_eq_zero_of_lt (lt_add_one n),
        zero_add, poissonBinomTail_def]
    · rw [Finset.Icc_eq_empty hrn, Finset.sum_empty,
        poissonBinomTail_eq_zero_of_lt (by omega)]
  · rw [poissonBinomTail_def]
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨k + 1, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · intro _ _
      rfl

@[simp]
theorem poissonBinomTail_zero (n : ℕ) (p : Fin n → ℝ) :
    poissonBinomTail n 0 p = 1 := by
  induction n with
  | zero =>
    rw [poissonBinomTail_def, Finset.Icc_self, Finset.sum_singleton, poissonBinomPMF_zero_zero]
  | succ n ih =>
    rw [poissonBinomTail_eq_add_succ (n + 1) 0 p, poissonBinomPMF_succ n 0 p]
    simp only [↓reduceIte, mul_zero, add_zero]
    rw [poissonBinomTail_succ n le_rfl p, Nat.sub_self, ih (p ∘ Fin.castSucc)]
    have h1 := poissonBinomTail_eq_add_succ n 0 (p ∘ Fin.castSucc)
    rw [ih (p ∘ Fin.castSucc)] at h1
    change (1 - p (Fin.last n)) * poissonBinomPMF n 0 (p ∘ Fin.castSucc) +
        ((1 - p (Fin.last n)) * poissonBinomTail n (0 + 1) (p ∘ Fin.castSucc) +
          p (Fin.last n) * 1) = 1
    calc (1 - p (Fin.last n)) * poissonBinomPMF n 0 (p ∘ Fin.castSucc) +
          ((1 - p (Fin.last n)) * poissonBinomTail n (0 + 1) (p ∘ Fin.castSucc) +
            p (Fin.last n) * 1)
        = (1 - p (Fin.last n)) *
            (poissonBinomPMF n 0 (p ∘ Fin.castSucc) +
              poissonBinomTail n (0 + 1) (p ∘ Fin.castSucc)) +
            p (Fin.last n) * 1 := by ring
      _ = (1 - p (Fin.last n)) * 1 + p (Fin.last n) * 1 := by rw [← h1]
      _ = 1 := by ring

theorem poissonBinomTail_le_one {n : ℕ} (r : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    poissonBinomTail n r p ≤ 1 := by
  calc poissonBinomTail n r p
      ≤ poissonBinomTail n 0 p := poissonBinomTail_antitone hp (Nat.zero_le r)
    _ = 1 := poissonBinomTail_zero n p

/-- Complement duality for `poissonBinomTail`: for $0 \le k \le n + 1$,
$H_{k,n}(p) + H_{n+1-k,n}(1 - p) = 1$. -/
theorem poissonBinomTail_add_compl (n : ℕ) {k : ℕ} (hkn : k ≤ n + 1) (p : Fin n → ℝ) :
    poissonBinomTail n k p + poissonBinomTail n (n + 1 - k) (fun i ↦ 1 - p i) = 1 := by
  induction n generalizing k with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hkn with rfl | rfl
    · rw [poissonBinomTail_zero, poissonBinomTail_eq_zero_of_lt (by omega), add_zero]
    · rw [poissonBinomTail_eq_zero_of_lt (by omega), Nat.sub_self, poissonBinomTail_zero,
        zero_add]
  | succ n ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [poissonBinomTail_zero, Nat.sub_zero, poissonBinomTail_eq_zero_of_lt (by omega),
        add_zero]
    by_cases hktop : k = n + 2
    · subst hktop
      rw [poissonBinomTail_eq_zero_of_lt (by omega), Nat.sub_self, poissonBinomTail_zero,
        zero_add]
    have hk1 : 1 ≤ k := by omega
    have hkr : 1 ≤ n + 2 - k := by omega
    let q : Fin (n + 1) → ℝ := fun i ↦ 1 - p i
    change poissonBinomTail (n + 1) k p + poissonBinomTail (n + 1) (n + 2 - k) q = 1
    rw [poissonBinomTail_succ n hk1 p, poissonBinomTail_succ n hkr q]
    have hq_last : q (Fin.last n) = 1 - p (Fin.last n) := rfl
    have hq_cast : q ∘ Fin.castSucc = fun i : Fin n ↦ 1 - (p ∘ Fin.castSucc) i := rfl
    have hsub1 : n + 2 - k - 1 = n + 1 - k := by omega
    have hsub2 : n + 2 - k = n + 1 - (k - 1) := by omega
    rw [hq_last, hq_cast, hsub1, hsub2]
    have ih1 := ih (k := k) (by omega) (p ∘ Fin.castSucc)
    have ih2 := ih (k := k - 1) (by omega) (p ∘ Fin.castSucc)
    calc (1 - p (Fin.last n)) * poissonBinomTail n k (p ∘ Fin.castSucc) +
          p (Fin.last n) * poissonBinomTail n (k - 1) (p ∘ Fin.castSucc) +
          ((1 - (1 - p (Fin.last n))) *
              poissonBinomTail n (n + 1 - (k - 1)) (fun i ↦ 1 - (p ∘ Fin.castSucc) i) +
            (1 - p (Fin.last n)) *
              poissonBinomTail n (n + 1 - k) (fun i ↦ 1 - (p ∘ Fin.castSucc) i))
        = (1 - p (Fin.last n)) *
            (poissonBinomTail n k (p ∘ Fin.castSucc) +
              poissonBinomTail n (n + 1 - k) (fun i ↦ 1 - (p ∘ Fin.castSucc) i)) +
          p (Fin.last n) *
            (poissonBinomTail n (k - 1) (p ∘ Fin.castSucc) +
              poissonBinomTail n (n + 1 - (k - 1)) (fun i ↦ 1 - (p ∘ Fin.castSucc) i)) := by ring
      _ = (1 - p (Fin.last n)) * 1 + p (Fin.last n) * 1 := by rw [ih1, ih2]
      _ = 1 := by ring

/-- Exact Poisson-binomial tail formula for the survival function of the $k$-th order statistic
$X_{(k:m)}$ of independent non-identical random variables:
$\bar F_{(k:m)}(x) = \sum_{j=m-k+1}^m \sum_{|A|=j} \prod_{i \in A} \bar F_{X_i}(x)
\prod_{i \notin A} F_{X_i}(x)$. -/
theorem survivalFun_orderStatMeasure (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    survivalFun (orderStatMeasure μ m k) x =
      poissonBinomTail m (m - k + 1) (fun i : Fin m ↦ survivalFun (μ i) x) := by
  rw [survivalFun_def, cdf_orderStatMeasure μ hk1 hkm x]
  have hcompl := poissonBinomTail_add_compl m (k := k) (by omega) (fun i : Fin m ↦ cdf (μ i) x)
  have hsub : m + 1 - k = m - k + 1 := by omega
  rw [hsub] at hcompl
  have hfun : (fun i : Fin m ↦ 1 - cdf (μ i) x) = fun i : Fin m ↦ survivalFun (μ i) x := by
    ext i
    exact (survivalFun_def (μ i) x).symm
  rw [hfun] at hcompl
  linarith

/-! ## Log-Concavity and Coordinatewise Ratio Monotonicity of `poissonBinomTail` -/

private theorem antitone_ratio_of_succ {u v : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hz : ∀ k, v k = 0 → u (k + 1) = 0)
    (hstep : ∀ k, u (k + 1) * v k ≤ v (k + 1) * u k) :
    ∀ ⦃a b : ℕ⦄, a ≤ b → u b * v a ≤ v b * u a := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    linarith
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · have ih' := ih hle
      have hsb := hstep b
      rcases eq_or_lt_of_le (hv b) with hvb0 | hvb_pos
      · have hub1 : u (b + 1) = 0 := hz b hvb0.symm
        rw [hub1, zero_mul]
        exact mul_nonneg (hv (b + 1)) (hu a)
      · have h1 : (u (b + 1) * v a) * v b ≤ (v (b + 1) * u b) * v a := by
          calc (u (b + 1) * v a) * v b
              = (u (b + 1) * v b) * v a := by ring
            _ ≤ (v (b + 1) * u b) * v a := mul_le_mul_of_nonneg_right hsb (hv a)
        have h2 : (v (b + 1) * u b) * v a ≤ (v (b + 1) * u a) * v b := by
          calc (v (b + 1) * u b) * v a
              = v (b + 1) * (u b * v a) := by ring
            _ ≤ v (b + 1) * (v b * u a) := mul_le_mul_of_nonneg_left ih' (hv (b + 1))
            _ = (v (b + 1) * u a) * v b := by ring
        exact le_of_mul_le_mul_right (le_trans h1 h2) hvb_pos
    · linarith

/-- Log-concavity of the Poisson-binomial tail polynomial $r \mapsto H_{r,n}(p)$: for
$p \in [0, 1]^n$ and $a \le b$, $H_{b+1,n}(p) H_{a,n}(p) \le H_{b,n}(p) H_{a+1,n}(p)$. -/
theorem poissonBinomTail_logConcave {n : ℕ} {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ ⦃a b : ℕ⦄, a ≤ b →
      poissonBinomTail n (b + 1) p * poissonBinomTail n a p ≤
        poissonBinomTail n b p * poissonBinomTail n (a + 1) p := by
  induction n with
  | zero =>
    intro a b _
    rw [poissonBinomTail_eq_zero_of_lt (Nat.zero_lt_succ b), zero_mul]
    exact mul_nonneg (poissonBinomTail_nonneg b hp) (poissonBinomTail_nonneg (a + 1) hp)
  | succ n ih =>
    let q : Fin n → ℝ := p ∘ Fin.castSucc
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i ↦ hp (Fin.castSucc i)
    have ihq := ih hq
    let x : ℝ := p (Fin.last n)
    have hx0 : 0 ≤ x := (hp (Fin.last n)).1
    have hx1 : 0 ≤ 1 - x := by linarith [(hp (Fin.last n)).2]
    refine antitone_ratio_of_succ
      (u := fun k ↦ poissonBinomTail (n + 1) (k + 1) p)
      (v := fun k ↦ poissonBinomTail (n + 1) k p)
      (fun k ↦ poissonBinomTail_nonneg (k + 1) hp)
      (fun k ↦ poissonBinomTail_nonneg k hp)
      (fun k hvk ↦ ?_)
      (fun k ↦ ?_)
    · have hle : poissonBinomTail (n + 1) (k + 2) p ≤ poissonBinomTail (n + 1) k p :=
        poissonBinomTail_antitone hp (by omega)
      have hnn : 0 ≤ poissonBinomTail (n + 1) (k + 2) p :=
        poissonBinomTail_nonneg (k + 2) hp
      linarith
    · rcases k with _ | c
      · rw [poissonBinomTail_zero (n + 1) p,
          poissonBinomTail_succ n (by omega : 1 ≤ 1) p,
          poissonBinomTail_succ n (by omega : 1 ≤ 2) p]
        change ((1 - x) * poissonBinomTail n 2 q + x * poissonBinomTail n 1 q) * 1 ≤
          ((1 - x) * poissonBinomTail n 1 q + x * poissonBinomTail n 0 q) *
            ((1 - x) * poissonBinomTail n 1 q + x * poissonBinomTail n 0 q)
        have h0 : poissonBinomTail n 0 q = 1 := poissonBinomTail_zero n q
        have hstep0 : poissonBinomTail n 2 q * poissonBinomTail n 0 q ≤
            poissonBinomTail n 1 q * poissonBinomTail n 1 q := ihq (Nat.zero_le 1)
        have hanti1 : poissonBinomTail n 2 q ≤ poissonBinomTail n 1 q :=
          poissonBinomTail_antitone hq (by omega)
        have hanti0 : poissonBinomTail n 1 q ≤ poissonBinomTail n 0 q :=
          poissonBinomTail_antitone hq (by omega)
        rw [h0] at hstep0 hanti0 ⊢
        have hdiff :
            ((1 - x) * poissonBinomTail n 1 q + x * 1) *
              ((1 - x) * poissonBinomTail n 1 q + x * 1) -
              ((1 - x) * poissonBinomTail n 2 q + x * poissonBinomTail n 1 q) * 1 =
            (1 - x) ^ 2 * (poissonBinomTail n 1 q * poissonBinomTail n 1 q -
                poissonBinomTail n 2 q * 1) +
              (1 - x) * x * (poissonBinomTail n 1 q - poissonBinomTail n 2 q) +
              x ^ 2 * (1 - poissonBinomTail n 1 q) := by ring
        have hterm1 : 0 ≤ (1 - x) ^ 2 * (poissonBinomTail n 1 q * poissonBinomTail n 1 q -
            poissonBinomTail n 2 q * 1) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have hterm2 : 0 ≤ (1 - x) * x * (poissonBinomTail n 1 q - poissonBinomTail n 2 q) :=
          mul_nonneg (mul_nonneg hx1 hx0) (by linarith)
        have hterm3 : 0 ≤ x ^ 2 * (1 - poissonBinomTail n 1 q) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      · rw [poissonBinomTail_succ n (by omega : 1 ≤ c + 1) p,
          poissonBinomTail_succ n (by omega : 1 ≤ c + 2) p,
          poissonBinomTail_succ n (by omega : 1 ≤ c + 3) p]
        change ((1 - x) * poissonBinomTail n (c + 3) q + x * poissonBinomTail n (c + 2) q) *
            ((1 - x) * poissonBinomTail n (c + 1) q + x * poissonBinomTail n c q) ≤
          ((1 - x) * poissonBinomTail n (c + 2) q + x * poissonBinomTail n (c + 1) q) *
            ((1 - x) * poissonBinomTail n (c + 2) q + x * poissonBinomTail n (c + 1) q)
        have h1 : poissonBinomTail n (c + 3) q * poissonBinomTail n (c + 1) q ≤
            poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 2) q :=
          ihq (Nat.le_succ (c + 1))
        have h2 : poissonBinomTail n (c + 3) q * poissonBinomTail n c q ≤
            poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 1) q :=
          ihq (by omega : c ≤ c + 2)
        have h3 : poissonBinomTail n (c + 2) q * poissonBinomTail n c q ≤
            poissonBinomTail n (c + 1) q * poissonBinomTail n (c + 1) q :=
          ihq (Nat.le_succ c)
        have hdiff :
            ((1 - x) * poissonBinomTail n (c + 2) q + x * poissonBinomTail n (c + 1) q) *
              ((1 - x) * poissonBinomTail n (c + 2) q + x * poissonBinomTail n (c + 1) q) -
            ((1 - x) * poissonBinomTail n (c + 3) q + x * poissonBinomTail n (c + 2) q) *
              ((1 - x) * poissonBinomTail n (c + 1) q + x * poissonBinomTail n c q) =
            (1 - x) ^ 2 * (poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 2) q -
                poissonBinomTail n (c + 3) q * poissonBinomTail n (c + 1) q) +
              (1 - x) * x * (poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 1) q -
                poissonBinomTail n (c + 3) q * poissonBinomTail n c q) +
              x ^ 2 * (poissonBinomTail n (c + 1) q * poissonBinomTail n (c + 1) q -
                poissonBinomTail n (c + 2) q * poissonBinomTail n c q) := by ring
        have hterm1 : 0 ≤ (1 - x) ^ 2 *
            (poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 2) q -
              poissonBinomTail n (c + 3) q * poissonBinomTail n (c + 1) q) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have hterm2 : 0 ≤ (1 - x) * x *
            (poissonBinomTail n (c + 2) q * poissonBinomTail n (c + 1) q -
              poissonBinomTail n (c + 3) q * poissonBinomTail n c q) :=
          mul_nonneg (mul_nonneg hx1 hx0) (by linarith)
        have hterm3 : 0 ≤ x ^ 2 *
            (poissonBinomTail n (c + 1) q * poissonBinomTail n (c + 1) q -
              poissonBinomTail n (c + 2) q * poissonBinomTail n c q) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        linarith

/-- Coordinatewise monotonicity of `poissonBinomTail n r p` for $p_i \le q_i$ in $[0, 1]$. -/
theorem poissonBinomTail_mono {n : ℕ} (r : ℕ) {p q : Fin n → ℝ}
    (hpq : ∀ i, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1) :
    poissonBinomTail n r p ≤ poissonBinomTail n r q := by
  induction n generalizing r with
  | zero =>
    rcases r with _ | r
    · simp
    · simp [poissonBinomTail_eq_zero_of_lt (Nat.zero_lt_succ r)]
  | succ n ih =>
    rcases r with _ | c
    · simp
    · rw [poissonBinomTail_succ n (Nat.succ_pos c) p,
        poissonBinomTail_succ n (Nat.succ_pos c) q]
      let p' := p ∘ Fin.castSucc
      let q' := q ∘ Fin.castSucc
      have hpq' : ∀ i, 0 ≤ p' i ∧ p' i ≤ q' i ∧ q' i ≤ 1 := fun i ↦ hpq (Fin.castSucc i)
      have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 :=
        fun i ↦ ⟨(hpq' i).1, le_trans (hpq' i).2.1 (hpq' i).2.2⟩
      have ih1 : poissonBinomTail n (c + 1) p' ≤ poissonBinomTail n (c + 1) q' := ih (c + 1) hpq'
      have ih0 : poissonBinomTail n c p' ≤ poissonBinomTail n c q' := ih c hpq'
      have hanti : poissonBinomTail n (c + 1) p' ≤ poissonBinomTail n c p' :=
        poissonBinomTail_antitone hp' (Nat.le_succ c)
      have hlast := hpq (Fin.last n)
      have hstep1 :
          (1 - p (Fin.last n)) * poissonBinomTail n (c + 1) p' +
            p (Fin.last n) * poissonBinomTail n c p' ≤
          (1 - q (Fin.last n)) * poissonBinomTail n (c + 1) p' +
            q (Fin.last n) * poissonBinomTail n c p' := by
        have : ((1 - q (Fin.last n)) * poissonBinomTail n (c + 1) p' +
              q (Fin.last n) * poissonBinomTail n c p') -
            ((1 - p (Fin.last n)) * poissonBinomTail n (c + 1) p' +
              p (Fin.last n) * poissonBinomTail n c p') =
            (q (Fin.last n) - p (Fin.last n)) *
              (poissonBinomTail n c p' - poissonBinomTail n (c + 1) p') := by ring
        have hprod : 0 ≤ (q (Fin.last n) - p (Fin.last n)) *
            (poissonBinomTail n c p' - poissonBinomTail n (c + 1) p') :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hstep2 :
          (1 - q (Fin.last n)) * poissonBinomTail n (c + 1) p' +
            q (Fin.last n) * poissonBinomTail n c p' ≤
          (1 - q (Fin.last n)) * poissonBinomTail n (c + 1) q' +
            q (Fin.last n) * poissonBinomTail n c q' := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left ih1 (by linarith))
          (mul_le_mul_of_nonneg_left ih0 (by linarith))
      exact le_trans hstep1 hstep2

/-- Coordinatewise ratio monotonicity ($TP_2$ property) of `poissonBinomTail`: for
$0 \le p_i \le q_i \le 1$ and $a \le b$,
$H_{b,n}(p) H_{a,n}(q) \le H_{b,n}(q) H_{a,n}(p)$. -/
theorem poissonBinomTail_mul_le_of_le {n : ℕ} {p q : Fin n → ℝ}
    (hpq : ∀ i, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1) :
    ∀ ⦃a b : ℕ⦄, a ≤ b →
      poissonBinomTail n b p * poissonBinomTail n a q ≤
        poissonBinomTail n b q * poissonBinomTail n a p := by
  induction n with
  | zero =>
    intro a b hab
    rcases b with _ | b
    · have ha : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha
      linarith
    · rw [poissonBinomTail_eq_zero_of_lt (Nat.zero_lt_succ b),
        poissonBinomTail_eq_zero_of_lt (Nat.zero_lt_succ b), zero_mul, zero_mul]
  | succ n ih =>
    let p' : Fin n → ℝ := p ∘ Fin.castSucc
    let q' : Fin n → ℝ := q ∘ Fin.castSucc
    have hpq' : ∀ i, 0 ≤ p' i ∧ p' i ≤ q' i ∧ q' i ≤ 1 := fun i ↦ hpq (Fin.castSucc i)
    have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ ⟨(hpq i).1, le_trans (hpq i).2.1 (hpq i).2.2⟩
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i ↦ ⟨le_trans (hpq i).1 (hpq i).2.1, (hpq i).2.2⟩
    have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i ↦ hp (Fin.castSucc i)
    have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := fun i ↦ hq (Fin.castSucc i)
    have ih' := ih hpq'
    let x : ℝ := p (Fin.last n)
    let y : ℝ := q (Fin.last n)
    have hxy := hpq (Fin.last n)
    refine antitone_ratio_of_succ
      (u := fun k ↦ poissonBinomTail (n + 1) k p)
      (v := fun k ↦ poissonBinomTail (n + 1) k q)
      (fun k ↦ poissonBinomTail_nonneg k hp)
      (fun k ↦ poissonBinomTail_nonneg k hq)
      (fun k hvk ↦ ?_)
      (fun k ↦ ?_)
    · have h1 : poissonBinomTail (n + 1) (k + 1) p ≤ poissonBinomTail (n + 1) (k + 1) q :=
        poissonBinomTail_mono (k + 1) hpq
      have h2 : poissonBinomTail (n + 1) (k + 1) q ≤ poissonBinomTail (n + 1) k q :=
        poissonBinomTail_antitone hq (Nat.le_succ k)
      have hnn : 0 ≤ poissonBinomTail (n + 1) (k + 1) p :=
        poissonBinomTail_nonneg (k + 1) hp
      linarith
    · rcases k with _ | c
      · rw [poissonBinomTail_zero (n + 1) p, poissonBinomTail_zero (n + 1) q, mul_one, mul_one]
        exact poissonBinomTail_mono 1 hpq
      · rw [poissonBinomTail_succ n (by omega : 1 ≤ c + 1) p,
          poissonBinomTail_succ n (by omega : 1 ≤ c + 2) p,
          poissonBinomTail_succ n (by omega : 1 ≤ c + 1) q,
          poissonBinomTail_succ n (by omega : 1 ≤ c + 2) q]
        let U2 := (1 - x) * poissonBinomTail n (c + 2) p' + x * poissonBinomTail n (c + 1) p'
        let U1 := (1 - x) * poissonBinomTail n (c + 1) p' + x * poissonBinomTail n c p'
        let W2 := (1 - x) * poissonBinomTail n (c + 2) q' + x * poissonBinomTail n (c + 1) q'
        let W1 := (1 - x) * poissonBinomTail n (c + 1) q' + x * poissonBinomTail n c q'
        let V2 := (1 - y) * poissonBinomTail n (c + 2) q' + y * poissonBinomTail n (c + 1) q'
        let V1 := (1 - y) * poissonBinomTail n (c + 1) q' + y * poissonBinomTail n c q'
        change U2 * V1 ≤ V2 * U1
        have hUW : U2 * W1 ≤ W2 * U1 := by
          have h1 : poissonBinomTail n (c + 2) p' * poissonBinomTail n (c + 1) q' ≤
              poissonBinomTail n (c + 2) q' * poissonBinomTail n (c + 1) p' :=
            ih' (Nat.le_succ (c + 1))
          have h2 : poissonBinomTail n (c + 2) p' * poissonBinomTail n c q' ≤
              poissonBinomTail n (c + 2) q' * poissonBinomTail n c p' :=
            ih' (by omega : c ≤ c + 2)
          have h3 : poissonBinomTail n (c + 1) p' * poissonBinomTail n c q' ≤
              poissonBinomTail n (c + 1) q' * poissonBinomTail n c p' :=
            ih' (Nat.le_succ c)
          have hdiff : W2 * U1 - U2 * W1 =
              (1 - x) ^ 2 * (poissonBinomTail n (c + 2) q' * poissonBinomTail n (c + 1) p' -
                  poissonBinomTail n (c + 2) p' * poissonBinomTail n (c + 1) q') +
                (1 - x) * x * (poissonBinomTail n (c + 2) q' * poissonBinomTail n c p' -
                  poissonBinomTail n (c + 2) p' * poissonBinomTail n c q') +
                x ^ 2 * (poissonBinomTail n (c + 1) q' * poissonBinomTail n c p' -
                  poissonBinomTail n (c + 1) p' * poissonBinomTail n c q') := by
            dsimp [U2, U1, W2, W1]; ring
          have ht1 : 0 ≤ (1 - x) ^ 2 *
              (poissonBinomTail n (c + 2) q' * poissonBinomTail n (c + 1) p' -
                poissonBinomTail n (c + 2) p' * poissonBinomTail n (c + 1) q') :=
            mul_nonneg (sq_nonneg _) (by linarith)
          have ht2 : 0 ≤ (1 - x) * x *
              (poissonBinomTail n (c + 2) q' * poissonBinomTail n c p' -
                poissonBinomTail n (c + 2) p' * poissonBinomTail n c q') :=
            mul_nonneg (mul_nonneg (by linarith) hxy.1) (by linarith)
          have ht3 : 0 ≤ x ^ 2 *
              (poissonBinomTail n (c + 1) q' * poissonBinomTail n c p' -
                poissonBinomTail n (c + 1) p' * poissonBinomTail n c q') :=
            mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have hWV : W2 * V1 ≤ V2 * W1 := by
          have hlc : poissonBinomTail n (c + 2) q' * poissonBinomTail n c q' ≤
              poissonBinomTail n (c + 1) q' * poissonBinomTail n (c + 1) q' :=
            poissonBinomTail_logConcave hq' (Nat.le_succ c)
          have hdiff : V2 * W1 - W2 * V1 =
              (y - x) * (poissonBinomTail n (c + 1) q' * poissonBinomTail n (c + 1) q' -
                poissonBinomTail n (c + 2) q' * poissonBinomTail n c q') := by
            dsimp [W2, W1, V2, V1]; ring
          have ht : 0 ≤ (y - x) *
              (poissonBinomTail n (c + 1) q' * poissonBinomTail n (c + 1) q' -
                poissonBinomTail n (c + 2) q' * poissonBinomTail n c q') :=
            mul_nonneg (by linarith) (by linarith)
          linarith
        have hW1_nn : 0 ≤ W1 :=
          add_nonneg
            (mul_nonneg (by linarith) (poissonBinomTail_nonneg (c + 1) hq'))
            (mul_nonneg hxy.1 (poissonBinomTail_nonneg c hq'))
        have hU1_nn : 0 ≤ U1 :=
          add_nonneg
            (mul_nonneg (by linarith) (poissonBinomTail_nonneg (c + 1) hp'))
            (mul_nonneg hxy.1 (poissonBinomTail_nonneg c hp'))
        have hV1_nn : 0 ≤ V1 :=
          add_nonneg
            (mul_nonneg (by linarith) (poissonBinomTail_nonneg (c + 1) hq'))
            (mul_nonneg (le_trans hxy.1 hxy.2.1) (poissonBinomTail_nonneg c hq'))
        have hV2_nn : 0 ≤ V2 :=
          add_nonneg
            (mul_nonneg (by linarith) (poissonBinomTail_nonneg (c + 2) hq'))
            (mul_nonneg (le_trans hxy.1 hxy.2.1) (poissonBinomTail_nonneg (c + 1) hq'))
        rcases eq_or_lt_of_le hW1_nn with hW1_0 | hW1_pos
        · have hU2_le_W1 : U2 ≤ W1 := by
            dsimp [U2, W1]
            refine add_le_add
              (mul_le_mul_of_nonneg_left ?_ (by linarith))
              (mul_le_mul_of_nonneg_left ?_ hxy.1)
            · exact le_trans
                (poissonBinomTail_antitone hp' (Nat.le_succ (c + 1)))
                (poissonBinomTail_mono (c + 1) hpq')
            · exact le_trans
                (poissonBinomTail_antitone hp' (Nat.le_succ c))
                (poissonBinomTail_mono c hpq')
          have hU2_nn : 0 ≤ U2 :=
            add_nonneg
              (mul_nonneg (by linarith) (poissonBinomTail_nonneg (c + 2) hp'))
              (mul_nonneg hxy.1 (poissonBinomTail_nonneg (c + 1) hp'))
          have hU2_0 : U2 = 0 := by linarith
          rw [hU2_0, zero_mul]
          exact mul_nonneg hV2_nn hU1_nn
        · have h1 : (U2 * V1) * W1 ≤ (W2 * U1) * V1 := by
            calc (U2 * V1) * W1 = (U2 * W1) * V1 := by ring
              _ ≤ (W2 * U1) * V1 := mul_le_mul_of_nonneg_right hUW hV1_nn
          have h2 : (W2 * U1) * V1 ≤ (V2 * U1) * W1 := by
            calc (W2 * U1) * V1 = (W2 * V1) * U1 := by ring
              _ ≤ (V2 * W1) * U1 := mul_le_mul_of_nonneg_right hWV hU1_nn
              _ = (V2 * U1) * W1 := by ring
          exact le_of_mul_le_mul_right (le_trans h1 h2) hW1_pos

/-- Cross-sample-size ratio inequality for `poissonBinomTail`: for $0 \le p_i \le q_i \le 1$ on
`Fin (n + 1)` and $1 \le r$,
$H_{r,n+1}(p) H_{r-1,n}(q_{\le n}) \le H_{r,n+1}(q) H_{r-1,n}(p_{\le n})$. -/
theorem poissonBinomTail_succ_mul_le (n : ℕ) {r : ℕ} (hr : 1 ≤ r)
    {p q : Fin (n + 1) → ℝ} (hpq : ∀ i, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1) :
    poissonBinomTail (n + 1) r p * poissonBinomTail n (r - 1) (q ∘ Fin.castSucc) ≤
      poissonBinomTail (n + 1) r q * poissonBinomTail n (r - 1) (p ∘ Fin.castSucc) := by
  let p' : Fin n → ℝ := p ∘ Fin.castSucc
  let q' : Fin n → ℝ := q ∘ Fin.castSucc
  have hpq' : ∀ i, 0 ≤ p' i ∧ p' i ≤ q' i ∧ q' i ≤ 1 := fun i ↦ hpq (Fin.castSucc i)
  have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 :=
    fun i ↦ ⟨(hpq' i).1, le_trans (hpq' i).2.1 (hpq' i).2.2⟩
  have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 :=
    fun i ↦ ⟨le_trans (hpq' i).1 (hpq' i).2.1, (hpq' i).2.2⟩
  have hlast := hpq (Fin.last n)
  rw [poissonBinomTail_succ n hr p, poissonBinomTail_succ n hr q]
  change ((1 - p (Fin.last n)) * poissonBinomTail n r p' +
        p (Fin.last n) * poissonBinomTail n (r - 1) p') *
      poissonBinomTail n (r - 1) q' ≤
    ((1 - q (Fin.last n)) * poissonBinomTail n r q' +
        q (Fin.last n) * poissonBinomTail n (r - 1) q') *
      poissonBinomTail n (r - 1) p'
  have hanti : poissonBinomTail n r p' ≤ poissonBinomTail n (r - 1) p' :=
    poissonBinomTail_antitone hp' (by omega)
  have hstep1 :
      (1 - p (Fin.last n)) * poissonBinomTail n r p' +
        p (Fin.last n) * poissonBinomTail n (r - 1) p' ≤
      (1 - q (Fin.last n)) * poissonBinomTail n r p' +
        q (Fin.last n) * poissonBinomTail n (r - 1) p' := by
    have : ((1 - q (Fin.last n)) * poissonBinomTail n r p' +
          q (Fin.last n) * poissonBinomTail n (r - 1) p') -
        ((1 - p (Fin.last n)) * poissonBinomTail n r p' +
          p (Fin.last n) * poissonBinomTail n (r - 1) p') =
        (q (Fin.last n) - p (Fin.last n)) *
          (poissonBinomTail n (r - 1) p' - poissonBinomTail n r p') := by ring
    have hprod : 0 ≤ (q (Fin.last n) - p (Fin.last n)) *
        (poissonBinomTail n (r - 1) p' - poissonBinomTail n r p') :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hmul : poissonBinomTail n r p' * poissonBinomTail n (r - 1) q' ≤
      poissonBinomTail n r q' * poissonBinomTail n (r - 1) p' :=
    poissonBinomTail_mul_le_of_le hpq' (by omega : r - 1 ≤ r)
  calc ((1 - p (Fin.last n)) * poissonBinomTail n r p' +
        p (Fin.last n) * poissonBinomTail n (r - 1) p') *
      poissonBinomTail n (r - 1) q'
      ≤ ((1 - q (Fin.last n)) * poissonBinomTail n r p' +
          q (Fin.last n) * poissonBinomTail n (r - 1) p') *
        poissonBinomTail n (r - 1) q' :=
        mul_le_mul_of_nonneg_right hstep1 (poissonBinomTail_nonneg (r - 1) hq')
    _ = (1 - q (Fin.last n)) * (poissonBinomTail n r p' * poissonBinomTail n (r - 1) q') +
          q (Fin.last n) * (poissonBinomTail n (r - 1) q' * poissonBinomTail n (r - 1) p') := by
        ring
    _ ≤ (1 - q (Fin.last n)) * (poissonBinomTail n r q' * poissonBinomTail n (r - 1) p') +
          q (Fin.last n) * (poissonBinomTail n (r - 1) q' * poissonBinomTail n (r - 1) p') := by
        refine add_le_add_left
          (mul_le_mul_of_nonneg_left hmul (by linarith)) _
    _ = ((1 - q (Fin.last n)) * poissonBinomTail n r q' +
          q (Fin.last n) * poissonBinomTail n (r - 1) q') *
        poissonBinomTail n (r - 1) p' := by ring

/-! ## Theorem 2.1 and Theorem 2.2 -/

/-- Pointwise cross-multiplied survival inequality for $X_{(k:m)}$ and $X_{(k:m-1)}$ on all of
$\mathbb{R}$ (underlying Theorem 2.1, lines 100–103). -/
theorem survivalFun_orderStatMeasure_mul_le (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1)
    {s t : ℝ} (hst : s ≤ t) :
    survivalFun (orderStatMeasure μ m k) t *
      survivalFun (orderStatMeasure μ (m - 1) k) s ≤
    survivalFun (orderStatMeasure μ m k) s *
      survivalFun (orderStatMeasure μ (m - 1) k) t := by
  rcases m with _ | n
  · omega
  · simp only [Nat.add_sub_cancel] at hkm ⊢
    rw [survivalFun_orderStatMeasure μ hk1 (by omega : k ≤ n + 1) t,
      survivalFun_orderStatMeasure μ hk1 (by omega : k ≤ n + 1) s,
      survivalFun_orderStatMeasure μ hk1 hkm s,
      survivalFun_orderStatMeasure μ hk1 hkm t]
    let r := n + 1 - k + 1
    have hr : 1 ≤ r := by omega
    have hr_sub : r - 1 = n - k + 1 := by omega
    let p : Fin (n + 1) → ℝ := fun i ↦ survivalFun (μ i) t
    let q : Fin (n + 1) → ℝ := fun i ↦ survivalFun (μ i) s
    have hpq : ∀ i, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1 := fun i ↦
      ⟨survivalFun_nonneg (μ i) t,
       antitone_survivalFun (μ i) hst,
       survivalFun_le_one (μ i) s⟩
    have h := poissonBinomTail_succ_mul_le n hr hpq
    rw [hr_sub] at h
    exact h

/-- **Theorem 2.1 (`\label{theo11}`, `manuscript_revised__1_.tex`, lines 100–103)**:
Let $X_1, X_2, \dots, X_m$ be independent random variables. Then
$X_{(k:m-1)} \ge_{hr} X_{(k:m)}$ for $1 \le k \le m - 1$. -/
theorem theorem2_1_orderStat_hazardRateLe (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    HazardRateLe (orderStatMeasure μ m k) (orderStatMeasure μ (m - 1) k) := by
  rw [hazardRateLe_iff]
  intro s t _ hst
  exact survivalFun_orderStatMeasure_mul_le μ hk1 hkm hst

/-- By Theorem 2.1, $(n, x) \mapsto \bar F_{1:n}(x)$ is Reverse Regular of order 2 ($RR_2$) on
$\mathcal{N}^+ \times \mathbb{R}$. -/
theorem isRR2KernelOn_survivalFun_minOrderStatMeasure_univ (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsRR2KernelOn (fun n x ↦ survivalFun (minOrderStatMeasure μ n) x) posNatSet Set.univ := by
  rw [isRR2KernelOn_iff]
  intro n₁ hn₁ n₂ hn₂ hle s _ t _ hst
  clear hn₂
  rw [mem_posNatSet] at hn₁
  induction n₂, hle using Nat.le_induction with
  | base => linarith
  | succ m hnm ih =>
    have hstep :
        survivalFun (minOrderStatMeasure μ (m + 1)) t *
          survivalFun (minOrderStatMeasure μ m) s ≤
        survivalFun (minOrderStatMeasure μ (m + 1)) s *
          survivalFun (minOrderStatMeasure μ m) t := by
      simpa [minOrderStatMeasure_def] using
        survivalFun_orderStatMeasure_mul_le μ (m := m + 1) (k := 1) le_rfl (by omega) hst
    have hm_nn : 0 ≤ survivalFun (minOrderStatMeasure μ m) s :=
      survivalFun_nonneg _ s
    rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
    · have h_m1_0 : survivalFun (minOrderStatMeasure μ (m + 1)) t = 0 := by
        have hanti : survivalFun (minOrderStatMeasure μ (m + 1)) t ≤
            survivalFun (minOrderStatMeasure μ (m + 1)) s :=
          antitone_survivalFun _ hst
        have h_m1_le_m : survivalFun (minOrderStatMeasure μ (m + 1)) s ≤
            survivalFun (minOrderStatMeasure μ m) s := by
          rw [survivalFun_minOrderStatMeasure μ (by omega : 1 ≤ m + 1) s,
            survivalFun_minOrderStatMeasure μ (by omega : 1 ≤ m) s,
            Fin.prod_univ_castSucc]
          have hlast_le : survivalFun (μ (Fin.last m)) s ≤ 1 := survivalFun_le_one _ s
          have hprod_nn : 0 ≤ ∏ i : Fin m, survivalFun (μ (Fin.castSucc i)) s :=
            Finset.prod_nonneg fun i _ ↦ survivalFun_nonneg _ s
          exact mul_le_of_le_one_right hprod_nn hlast_le
        have hnn : 0 ≤ survivalFun (minOrderStatMeasure μ (m + 1)) t :=
          survivalFun_nonneg _ t
        linarith
      rw [h_m1_0, mul_zero]
      exact mul_nonneg (survivalFun_nonneg _ s) (survivalFun_nonneg _ t)
    · have h1 :
          (survivalFun (minOrderStatMeasure μ n₁) s *
            survivalFun (minOrderStatMeasure μ (m + 1)) t) *
          survivalFun (minOrderStatMeasure μ m) s ≤
          (survivalFun (minOrderStatMeasure μ (m + 1)) s *
            survivalFun (minOrderStatMeasure μ n₁) t) *
          survivalFun (minOrderStatMeasure μ m) s := by
        calc (survivalFun (minOrderStatMeasure μ n₁) s *
              survivalFun (minOrderStatMeasure μ (m + 1)) t) *
            survivalFun (minOrderStatMeasure μ m) s
            = survivalFun (minOrderStatMeasure μ n₁) s *
              (survivalFun (minOrderStatMeasure μ (m + 1)) t *
                survivalFun (minOrderStatMeasure μ m) s) := by ring
          _ ≤ survivalFun (minOrderStatMeasure μ n₁) s *
              (survivalFun (minOrderStatMeasure μ (m + 1)) s *
                survivalFun (minOrderStatMeasure μ m) t) :=
              mul_le_mul_of_nonneg_left hstep (survivalFun_nonneg _ s)
          _ = survivalFun (minOrderStatMeasure μ (m + 1)) s *
              (survivalFun (minOrderStatMeasure μ n₁) s *
                survivalFun (minOrderStatMeasure μ m) t) := by ring
          _ ≤ survivalFun (minOrderStatMeasure μ (m + 1)) s *
              (survivalFun (minOrderStatMeasure μ m) s *
                survivalFun (minOrderStatMeasure μ n₁) t) :=
              mul_le_mul_of_nonneg_left ih (survivalFun_nonneg _ s)
          _ = (survivalFun (minOrderStatMeasure μ (m + 1)) s *
                survivalFun (minOrderStatMeasure μ n₁) t) *
              survivalFun (minOrderStatMeasure μ m) s := by ring
      exact le_of_mul_le_mul_right h1 hm_pos

/-- Multi-step minimum corollary of Theorem 2.1 (used in Theorem 3.1 line 321 and Theorem 3.2
line 361): for $1 \le n_1 \le n_2$, $X_{1:n_1} \ge_{hr} X_{1:n_2}$. -/
theorem minOrderStatMeasure_hazardRateLe_of_le (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    HazardRateLe (minOrderStatMeasure μ n₂) (minOrderStatMeasure μ n₁) := by
  rw [hazardRateLe_iff]
  intro s t _ hst
  have h := isRR2KernelOn_iff.mp (isRR2KernelOn_survivalFun_minOrderStatMeasure_univ μ)
    (mem_posNatSet.mpr hn₁) (mem_posNatSet.mpr (le_trans hn₁ hle)) hle trivial trivial hst
  linarith

/-- By Theorem 2.1, $(n, x) \mapsto \bar F_{1:n}(x)$ is Reverse Regular of order 2 ($RR_2$) on
$\mathcal{N}^+ \times [0, \infty)$ (`manuscript_revised__1_.tex`, line 321). -/
theorem isRR2KernelOn_survivalFun_minOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsRR2KernelOn (fun n x ↦ survivalFun (minOrderStatMeasure μ n) x) posNatSet (Set.Ici 0) := by
  rw [isRR2KernelOn_iff]
  intro n₁ hn₁ n₂ hn₂ hle s _ t _ hst
  exact isRR2KernelOn_iff.mp (isRR2KernelOn_survivalFun_minOrderStatMeasure_univ μ)
    hn₁ hn₂ hle trivial trivial hst

/-- **Theorem 2.2 (`\label{theo12}`, `manuscript_revised__1_.tex`, lines 104–107)**:
Let $X_1, X_2, \dots, X_m$ be independent random variables. Then
$X_{(k-1:m-1)} \le_{rh} X_{(k:m)}$ for $2 \le k \le m$. -/
theorem theorem2_2_orderStat_revHazardRateLe (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m) :
    RevHazardRateLe (orderStatMeasure μ (m - 1) (k - 1)) (orderStatMeasure μ m k) := by
  rcases m with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    rw [revHazardRateLe_iff]
    intro s t hst
    rw [cdf_orderStatMeasure μ (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) t,
      cdf_orderStatMeasure μ (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n) s,
      cdf_orderStatMeasure μ (by omega : 1 ≤ k) hkm s,
      cdf_orderStatMeasure μ (by omega : 1 ≤ k) hkm t]
    let p : Fin (n + 1) → ℝ := fun i ↦ cdf (μ i) s
    let q : Fin (n + 1) → ℝ := fun i ↦ cdf (μ i) t
    have hpq : ∀ i, 0 ≤ p i ∧ p i ≤ q i ∧ q i ≤ 1 := fun i ↦
      ⟨cdf_nonneg (μ i) s,
       monotone_cdf (μ i) hst,
       cdf_le_one (μ i) t⟩
    have h := poissonBinomTail_succ_mul_le n (r := k) (by omega) hpq
    change poissonBinomTail (n + 1) k (fun i ↦ cdf (μ i) s) *
        poissonBinomTail n (k - 1) (fun i ↦ cdf (μ i) t) ≤
      poissonBinomTail (n + 1) k (fun i ↦ cdf (μ i) t) *
        poissonBinomTail n (k - 1) (fun i ↦ cdf (μ i) s) at h
    linarith

/-- Multi-step maximum corollary of Theorem 2.2 (used in Remark 3.2 lines 372–374):
for $1 \le n_1 \le n_2$, $X_{n_1:n_1} \le_{rh} X_{n_2:n_2}$. -/
theorem maxOrderStatMeasure_revHazardRateLe_of_le (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    RevHazardRateLe (maxOrderStatMeasure μ n₁) (maxOrderStatMeasure μ n₂) := by
  induction n₂, hle using Nat.le_induction with
  | base => exact revHazardRateLe_refl _
  | succ m hnm ih =>
    have hstep : RevHazardRateLe (maxOrderStatMeasure μ m) (maxOrderStatMeasure μ (m + 1)) := by
      simpa [maxOrderStatMeasure_def] using
        theorem2_2_orderStat_revHazardRateLe μ (m := m + 1) (k := m + 1) (by omega) le_rfl
    exact revHazardRateLe_trans ih hstep

/-- By Theorem 2.2, $(n, x) \mapsto F_{n:n}(x)$ is Totally Positive of order 2 ($TP_2$) on
$\mathcal{N}^+ \times \mathbb{R}$. -/
theorem isTP2KernelOn_cdf_maxOrderStatMeasure_univ (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsTP2KernelOn (fun n x ↦ cdf (maxOrderStatMeasure μ n) x) posNatSet Set.univ := by
  rw [isTP2KernelOn_iff]
  intro n₁ hn₁ n₂ _ hle s _ t _ hst
  rw [mem_posNatSet] at hn₁
  have hrh := maxOrderStatMeasure_revHazardRateLe_of_le μ hn₁ hle
  rw [revHazardRateLe_iff] at hrh
  have h := hrh hst
  linarith

/-- By Theorem 2.2, $(n, x) \mapsto F_{n:n}(x)$ is Totally Positive of order 2 ($TP_2$) on
$\mathcal{N}^+ \times [0, \infty)$ (`manuscript_revised__1_.tex`, lines 372–374). -/
theorem isTP2KernelOn_cdf_maxOrderStatMeasure (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsTP2KernelOn (fun n x ↦ cdf (maxOrderStatMeasure μ n) x) posNatSet (Set.Ici 0) := by
  rw [isTP2KernelOn_iff]
  intro n₁ hn₁ n₂ hn₂ hle s _ t _ hst
  exact isTP2KernelOn_iff.mp (isTP2KernelOn_cdf_maxOrderStatMeasure_univ μ)
    hn₁ hn₂ hle trivial trivial hst

end Papers.arxiv_2402_09174
