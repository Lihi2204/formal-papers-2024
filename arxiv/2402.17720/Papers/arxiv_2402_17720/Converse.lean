module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17720.Defs
public import PaperLib.Probability.Decision.OnlineRegret.CoverBinaryPrediction
public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.OriginReturns
public import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Converse Lower Bound for Instance-Optimal Binary Prediction

Formalizes the binary prediction converse hardness theory of Siddhartha Banerjee, Alankrita Bhatt,
and Christina Lee Yu, *The SMART approach to instance-optimal online learning*
(`arXiv:2402.17720v1`), under standard Lean axioms (`converse_arxiv.tex`, `appendix_arxiv.tex`,
`introduction_arxiv.tex`):

- Cover's achievability (`dyadicCompletionAvg_eq_integral_tail`, `cover_achievable_loss_iff`,
  `cover_realizing_predictor_of_balance_stability`) and finite-horizon converse
  (`converseDenominator`, `converseRatioLowerBound`, `one_le_converseRatioLowerBound`,
  `converse_competitive_ratio_ge`, `converse_competitive_ratio_ge_of_isBinaryInstanceOptimal`).
- Lead-change probabilities and parity (`leadChangeProb`, `leadChangeProb_even_eq`,
  `leadChangeProb_odd_eq`, `converseDenominator_two_mul_add_two`,
  `converseRatioLowerBound_two_mul_add_two`).
- Stirling power-ratio and local Gaussian bounds (`stirlingPowerRatio`,
  `log_stirlingPowerRatio_bounds`, `counterexample_prop2_printed_exponent`,
  `leadChangeProb_ratio_bounds`, `leadChangeProb_ratio_bounds_of_pos`,
  `counterexample_lemma5_small_C`), documenting the `-k^2 / (2 n^2)` exponent typo and small-`C`
  threshold condition in `appendix_arxiv.tex`.
- Asymptotic lower bound and `1.43` hardness (`smartConverseConst`, `smartConverseConst_gt_14335`,
  `smartConverseConst_lt_14337`, `tendsto_converseRatioLowerBound`,
  `liminf_competitive_ratio_ge_smartConverseConst`,
  `tendsto_competitive_ratio_ge_smartConverseConst`, `exists_seq_regret_ge_143`).
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators ENNReal NNReal Real
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open Real (exp log pi_pos pi_ne_zero exp_pos exp_zero log_mul log_div log_pow log_sqrt log_exp
  sq_sqrt sqrt_sq sqrt_pos sqrt_nonneg sqrt_mul sqrt_div)

/-! ### Cover's Achievability Theorem and Finite-Horizon Converse -/

section FiniteConverse

/-- Conditional fair-Bernoulli expectation formula for `ProbabilityTheory.dyadicCompletionAvg`:
averaging over completions of the first `t` coordinates of `y` equals integrating against the
fair-Bernoulli product measure over coordinates from `t` onward. -/
theorem dyadicCompletionAvg_eq_integral_tail {n : ℕ} (φ : (Fin n → Bool) → ℝ) (t : ℕ) (y : Fin n →
    Bool) {p : unitInterval} (hp : (p : ℝ) = 1 / 2) : dyadicCompletionAvg φ t y = ∫ ε, φ (fun s :
    Fin n ↦ if s.1 < t then y s else ε s) ∂Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false
    p) := by
  classical rw [dyadicCompletionAvg_def, integral_pi_bernoulliMeasure_half_eq hp]
  let e₁ : (Fin n → Bool) ≃ ({s : Fin n // s.1 < t} → Bool) × ({s : Fin n // ¬ s.1 < t} → Bool) :=
    { toFun := fun ε ↦ (fun s ↦ ε s.1, fun s ↦ ε s.1)
      invFun := fun q s ↦ if h : s.1 < t then q.1 ⟨s, h⟩ else q.2 ⟨s, h⟩
      left_inv := fun ε ↦ by ext s; by_cases h : s.1 < t <;> simp [h]
      right_inv := fun q ↦ by ext s <;> simp [s.2] }
  have hsum_lhs : (∑ ε ∈ (univ : Finset (Fin n → Bool)).filter
      (fun η ↦ ∀ s : Fin n, s.1 < t → η s = y s), φ ε) =
      ∑ b : {s : Fin n // ¬ s.1 < t} → Bool, φ (fun s ↦ if h : s.1 < t then y s else b ⟨s, h⟩) :=
    (sum_bij (fun b _ s ↦ if h : s.1 < t then y s else b ⟨s, h⟩)
      (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, fun s hs ↦ by simp [hs]⟩)
      (fun _ _ _ _ h ↦ by ext s; simpa [s.2] using congrFun h s.1)
      (fun η hη ↦ ⟨fun s ↦ η s.1, mem_univ _, by
        ext s; by_cases hs : s.1 < t <;> simp [hs, (mem_filter.mp hη).2]⟩) (fun _ _ ↦ rfl)).symm
  have hsum_rhs : (∑ ε : Fin n → Bool, φ (fun s : Fin n ↦ if s.1 < t then y s else ε s)) = (2 : ℝ)
      ^ Fintype.card {s : Fin n // s.1 < t} * ∑ b : {s : Fin n // ¬ s.1 < t} → Bool, φ (fun s ↦ if
      h : s.1 < t then y s else b ⟨s, h⟩) := by
    rw [Fintype.sum_equiv e₁ (fun ε ↦ φ (fun s : Fin n ↦ if s.1 < t then y s else ε s))
      (fun q ↦ φ (fun s ↦ if h : s.1 < t then y s else q.2 ⟨s, h⟩)) fun ε ↦
        congrArg φ (funext fun s ↦ by by_cases h : s.1 < t <;> simp [h, e₁]),
      Fintype.sum_prod_type]
    simp_rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  have hcard : Fintype.card {s : Fin n // s.1 < t} = min t n := by
    rw [Fintype.card_subtype, ← card_range (min t n)]; exact card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ mem_range.mpr (lt_min (mem_filter.mp hs).2 s.2)) (fun _ _ _ _ h ↦ Fin.ext h)
      fun j hj ↦ ⟨⟨j, (mem_range.mp hj).trans_le (Nat.min_le_right t n)⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_range.mp hj).trans_le (Nat.min_le_left t n)⟩, rfl⟩
  rw [hsum_lhs, hsum_rhs, hcard, ← mul_assoc]; congr 1
  rw [show (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n - min t n) * (2 : ℝ)⁻¹ ^ min t n by
    rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_right t n)],
    mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]

/-- Cover's characterization of achievable binary loss profiles via fair-Bernoulli expectations:
`φ` is achievable iff its fair-Bernoulli expectation is `n / 2` and every conditional completion
difference has magnitude at most `1`. -/
theorem cover_achievable_loss_iff {n : ℕ} {φ : (Fin n → Bool) → ℝ} {p : unitInterval} (hp : (p :
    ℝ) = 1 / 2) : IsAchievableBinaryLoss φ ↔ (∫ ε, φ ε ∂Measure.pi (fun _ : Fin n ↦
    bernoulliMeasure true false p) = (n : ℝ) / 2) ∧ ∀ (t : Fin n) (y : Fin n → Bool),
    |dyadicCompletionAvg φ (t.1 + 1) (Function.update y t false) - dyadicCompletionAvg φ (t.1 + 1)
    (Function.update y t true)| ≤ 1 := by
  rw [isAchievableBinaryLoss_iff, integral_pi_bernoulliMeasure_half_eq hp]

/-- Explicit realization in Cover's characterization: when `φ` has fair-Bernoulli expectation `n /
2` and unit-bounded conditional completion differences, `coverRealizingPredictor φ` is causal,
`[0, 1]`-valued, and achieves cumulative loss `φ y` for every `y`. -/
theorem cover_realizing_predictor_of_balance_stability {n : ℕ} {φ : (Fin n → Bool) → ℝ} {p :
    unitInterval} (hp : (p : ℝ) = 1 / 2) (havg : ∫ ε, φ ε ∂Measure.pi (fun _ : Fin n ↦
    bernoulliMeasure true false p) = (n : ℝ) / 2) (hlip : ∀ (t : Fin n) (y : Fin n → Bool),
    |dyadicCompletionAvg φ (t.1 + 1) (Function.update y t false) - dyadicCompletionAvg φ (t.1 + 1)
    (Function.update y t true)| ≤ 1) : IsCausalSchedule (coverRealizingPredictor φ) ∧ (∀ t y,
    coverRealizingPredictor φ t y ∈ Set.Icc 0 1) ∧ ∀ y, binaryPredLoss (coverRealizingPredictor φ)
    y = φ y := by
  rw [integral_pi_bernoulliMeasure_half_eq hp] at havg
  exact binaryPredLoss_coverRealizingPredictor havg hlip

/-- Fair-Bernoulli expectation of `min ((1 / 2) * c(ε^{n - 1})) (coverMinimaxRegret n)`. -/
noncomputable def converseDenominator (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool,
    min ((1 / 2 : ℝ) * (binaryLeadChanges ε (n - 1) : ℝ)) (coverMinimaxRegret n)
lemma converseDenominator_def (n : ℕ) :
    converseDenominator n = (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool,
      min ((1 / 2 : ℝ) * (binaryLeadChanges ε (n - 1) : ℝ)) (coverMinimaxRegret n) := by rfl

/-- Finite-horizon lower bound `coverMinimaxRegret n / converseDenominator n` on the competitive
ratio of any causal `[0, 1]`-valued binary predictor. -/
noncomputable def converseRatioLowerBound (n : ℕ) : ℝ :=
  coverMinimaxRegret n / converseDenominator n
lemma converseRatioLowerBound_def (n : ℕ) :
    converseRatioLowerBound n = coverMinimaxRegret n / converseDenominator n := by rfl

private lemma dyadic_avg_const (n : ℕ) (c : ℝ) : (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, c = c := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow,
    one_mul]

/-- Lower bound `1 / 2 ≤ converseDenominator n` for `1 ≤ n`. -/
lemma half_le_converseDenominator {n : ℕ} (hn : 1 ≤ n) : 1 / 2 ≤ converseDenominator n := by
  rw [converseDenominator_def]
  calc (1 / 2 : ℝ) = (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, (1 / 2 : ℝ) :=
        (dyadic_avg_const n (1 / 2)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ ↦ le_min (by
        have h1 : (1 : ℝ) ≤ (binaryLeadChanges ε (n - 1) : ℝ) := by
          exact_mod_cast one_le_binaryLeadChanges ε (n - 1)
        linarith) (coverMinimaxRegret_ge_half hn)) (by positivity)

/-- Positivity `0 < converseDenominator n` for `1 ≤ n`. -/
lemma converseDenominator_pos {n : ℕ} (hn : 1 ≤ n) : 0 < converseDenominator n :=
  lt_of_lt_of_le (by norm_num) (half_le_converseDenominator hn)

/-- Upper bound `converseDenominator n ≤ coverMinimaxRegret n`. -/
lemma converseDenominator_le_coverMinimaxRegret (n : ℕ) : converseDenominator n ≤
    coverMinimaxRegret n := by
  rw [converseDenominator_def]
  calc _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, coverMinimaxRegret n :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ min_le_right _ _) (by positivity)
    _ = coverMinimaxRegret n := dyadic_avg_const n (coverMinimaxRegret n)

/-- For every horizon `1 ≤ n`, `1 ≤ converseRatioLowerBound n`. -/
theorem one_le_converseRatioLowerBound {n : ℕ} (hn : 1 ≤ n) : 1 ≤ converseRatioLowerBound n :=
  (one_le_div (converseDenominator_pos hn)).mpr (converseDenominator_le_coverMinimaxRegret n)

/-- Finite-horizon converse inequality: any causal `[0, 1]`-valued predictor achieving competitive
ratio `γ` against `min (binaryFTL n) (coverBinaryPredictor n)` satisfies `converseRatioLowerBound
n ≤ γ`. -/
theorem converse_competitive_ratio_ge {n : ℕ} (hn : 1 ≤ n) {alg : Fin n → (Fin n → Bool) → ℝ} (ha
    : IsCausalSchedule alg) (hIcc : ∀ t y, alg t y ∈ Set.Icc 0 1) {γ : ℝ} (hγ : ∀ y : Fin n →
    Bool, binaryPredRegret alg y ≤ γ * min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret
    (coverBinaryPredictor n) y)) : converseRatioLowerBound n ≤ γ := by
  rw [converseRatioLowerBound_def, div_le_iff₀ (converseDenominator_pos hn),
    ← avg_binaryPredRegret_eq_coverMinimaxRegret ha hIcc, converseDenominator_def]
  calc (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, binaryPredRegret alg y
      ≤ (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, γ *
          min ((1 / 2 : ℝ) * (binaryLeadChanges y (n - 1) : ℝ)) (coverMinimaxRegret n) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ by
          simpa [binaryPredRegret_binaryFTL_eq_half_leadChanges hn y,
            binaryPredRegret_coverBinaryPredictor n y] using hγ y) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

/-- Corollary of `converse_competitive_ratio_ge` for `IsBinaryInstanceOptimal`. -/
theorem converse_competitive_ratio_ge_of_isBinaryInstanceOptimal {n : ℕ} (hn : 1 ≤ n)
    {alg : Fin n → (Fin n → Bool) → ℝ} (ha : IsCausalSchedule alg)
    (hIcc : ∀ t y, alg t y ∈ Set.Icc 0 1) {γ : ℝ} (hopt : IsBinaryInstanceOptimal alg γ) :
    converseRatioLowerBound n ≤ γ :=
  converse_competitive_ratio_ge hn ha hIcc ((isBinaryInstanceOptimal_def alg γ ▸ hopt).2)

end FiniteConverse

/-! ### Exact Lead-Change Probabilities and Parity Reduction -/

section LeadChangeProb

/-- Fair-Bernoulli probability `p_{n,k} := P(c(ε^n) = k + 1)` of `k` positive return times. -/
noncomputable def leadChangeProb (n k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real
    {ε | binaryLeadChanges ε n = k + 1}
lemma leadChangeProb_def (n k : ℕ) : leadChangeProb n k =
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real
      {ε | binaryLeadChanges ε n = k + 1} := by rfl

/-- Dyadic sum expression for `leadChangeProb n k`. -/
lemma leadChangeProb_eq_dyadic_sum (n k : ℕ) : leadChangeProb n k = (2 : ℝ)⁻¹ ^ n * ∑ _ε : Fin n →
    Bool with binaryLeadChanges _ε n = k + 1, (1 : ℝ) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ := Measure.pi (fun _ : Fin n ↦ bernoulliMeasure true false p)
  have hind : μ.real {ε | binaryLeadChanges ε n = k + 1} = ∫ ε, ({ε : Fin n → Bool |
      binaryLeadChanges ε n = k + 1}).indicator 1 ε ∂μ := by
    simpa [smul_eq_mul, mul_one] using
      (integral_indicator_one (μ := μ) MeasurableSet.of_discrete).symm
  rw [leadChangeProb_def, show (⟨1 / 2, by norm_num⟩ : unitInterval) = p from rfl, hind,
    integral_pi_bernoulliMeasure_half_eq (p := p) rfl, sum_filter]
  exact congrArg _ (sum_congr rfl fun ε _ ↦ by simp [Set.indicator])

/-- Exact binomial formula at even horizons: `p_{n,k} = 2^{-(n - k)} * choose (n - k) (n / 2)`. -/
theorem leadChangeProb_even_eq {n : ℕ} (hn : Even n) {k : ℕ} (hk : k ≤ n) : leadChangeProb n k =
    (1 / (2 : ℝ) ^ (n - k)) * (Nat.choose (n - k) (n / 2) : ℝ) := by
  rw [leadChangeProb_def, show ({ε : Fin n → Bool | binaryLeadChanges ε n = k + 1}) =
      {ε : Fin n → Bool | originVisitCount ε = k + 1} by ext ε; simp [binaryLeadChanges_self]]
  exact measureReal_originVisitCount_even hn hk (p := ⟨1 / 2, by norm_num⟩) rfl

/-- Odd-horizon parity invariance: `p_{2 m + 1, k} = p_{2 m, k}` for all `m, k : ℕ`. -/
theorem leadChangeProb_odd_eq (m k : ℕ) : leadChangeProb (2 * m + 1) k = leadChangeProb (2 * m) k
    := by
  rw [leadChangeProb_def, leadChangeProb_def,
    show {ε : Fin (2 * m + 1) → Bool | binaryLeadChanges ε (2 * m + 1) = k + 1} =
      {ε | originVisitCount ε = k + 1} by ext ε; simp [binaryLeadChanges_self],
    show {ε : Fin (2 * m) → Bool | binaryLeadChanges ε (2 * m) = k + 1} =
      {ε | originVisitCount ε = k + 1} by ext ε; simp [binaryLeadChanges_self]]
  exact measureReal_originVisitCount_two_mul_add_one m (k + 1) ⟨1 / 2, by norm_num⟩

private lemma dyadic_avg_castSucc (N : ℕ) (F : (Fin N → Bool) → ℝ) : (2 : ℝ)⁻¹ ^ (N + 1) * ∑ ε :
    Fin (N + 1) → Bool, F (fun i : Fin N ↦ ε i.castSucc) = (2 : ℝ)⁻¹ ^ N * ∑ η : Fin N → Bool, F η
    := by
  let e : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
    { toFun := fun ε ↦ (fun i ↦ ε i.castSucc, ε (Fin.last N))
      invFun := fun q ↦ Fin.snoc (α := fun _ ↦ Bool) q.1 q.2
      left_inv := fun ε ↦ Fin.snoc_init_self ε
      right_inv := fun q ↦ Prod.ext (funext fun i ↦ by simp [Fin.snoc_castSucc]) (by simp) }
  rw [Fintype.sum_equiv e (fun ε ↦ F (fun i : Fin N ↦ ε i.castSucc)) (fun q ↦ F q.1)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp_rw [show ∀ η : Fin N → Bool, (∑ _ : Bool, F η) = 2 * F η from fun _ ↦ by simp,
    ← mul_sum]; rw [pow_succ']; ring
private lemma converseDenominator_succ_eq_originVisit (N : ℕ) : converseDenominator (N + 1) = (2 :
    ℝ)⁻¹ ^ N * ∑ η : Fin N → Bool, min ((1 / 2 : ℝ) * (originVisitCount η : ℝ))
    (coverMinimaxRegret (N + 1)) := by
  rw [converseDenominator_def, Nat.add_sub_cancel, show (∑ ε : Fin (N + 1) → Bool,
      min ((1 / 2 : ℝ) * (binaryLeadChanges ε N : ℝ)) (coverMinimaxRegret (N + 1))) =
      ∑ ε : Fin (N + 1) → Bool, min ((1 / 2 : ℝ) *
        (originVisitCount (fun i : Fin N ↦ ε i.castSucc) : ℝ)) (coverMinimaxRegret (N + 1)) from
    sum_congr rfl fun ε _ ↦ by
      rw [binaryLeadChanges_eq_originVisitCount_prefix ε (Nat.le_succ N)]; rfl]
  exact dyadic_avg_castSucc N
    (fun η ↦ min ((1 / 2 : ℝ) * (originVisitCount η : ℝ)) (coverMinimaxRegret (N + 1)))

/-- Even-to-odd horizon reduction for `converseDenominator`: `2 * m + 2` equals `2 * m + 1`. -/
theorem converseDenominator_two_mul_add_two (m : ℕ) : converseDenominator (2 * m + 2) =
    converseDenominator (2 * m + 1) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, converseDenominator_succ_eq_originVisit,
    converseDenominator_succ_eq_originVisit, coverMinimaxRegret_two_mul_add_two m,
    ← dyadic_avg_castSucc (2 * m) (fun η ↦
      min ((1 / 2 : ℝ) * (originVisitCount η : ℝ)) (coverMinimaxRegret (2 * m + 1)))]
  exact congrArg _ (sum_congr rfl fun η _ ↦ by rw [originVisitCount_two_mul_add_one])

/-- Even-to-odd horizon reduction for `converseRatioLowerBound` at `2 * m + 2`. -/
theorem converseRatioLowerBound_two_mul_add_two (m : ℕ) : converseRatioLowerBound (2 * m + 2) =
    converseRatioLowerBound (2 * m + 1) := by
  rw [converseRatioLowerBound_def, converseRatioLowerBound_def,
    coverMinimaxRegret_two_mul_add_two m, converseDenominator_two_mul_add_two m]

private lemma sum_dyadic_leadChange {N : ℕ} (g : ℕ → ℝ) : (2 : ℝ)⁻¹ ^ N * ∑ η : Fin N → Bool, g
    (originVisitCount η) = ∑ k ∈ range (N + 1), g (k + 1) * leadChangeProb N k := by
  have hfib : (∑ η : Fin N → Bool, g (originVisitCount η)) = ∑ k ∈ range (N + 1), ∑ _ε : Fin N →
      Bool with binaryLeadChanges _ε N = k + 1, g (k + 1) := by
    rw [← sum_fiberwise_of_maps_to (g := fun ε : Fin N → Bool ↦ binaryLeadChanges ε N - 1)
      (s := univ) (t := range (N + 1)) (f := fun η ↦ g (originVisitCount η))]
    · refine sum_congr rfl fun k _ ↦ sum_congr ?_ fun η hη ↦ ?_
      · ext ε; simp only [mem_filter, mem_univ, true_and]
        have := one_le_binaryLeadChanges ε N; omega
      · have h1 := one_le_binaryLeadChanges η N; have hf := (mem_filter.mp hη).2
        rw [show originVisitCount η = k + 1 by rw [← binaryLeadChanges_self]; omega]
    · intro ε _; rw [mem_range, binaryLeadChanges_self]
      have := originVisitCount_le_half_add_one ε; omega
  rw [hfib, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
  rw [leadChangeProb_eq_dyadic_sum, sum_const, nsmul_eq_mul, sum_const, nsmul_eq_mul]; ring
private lemma converseDenominator_succ_eq_three_terms {N : ℕ} (h2f : 2 * coverMinimaxRegret (N +
    1) ≤ (N + 1 : ℝ)) : converseDenominator (N + 1) / coverMinimaxRegret (N + 1) = (∑ k ∈ range
    (Nat.floor (2 * coverMinimaxRegret (N + 1))), (k : ℝ) * leadChangeProb N k) / (2 *
    coverMinimaxRegret (N + 1)) + (1 - ∑ k ∈ range (Nat.floor (2 * coverMinimaxRegret (N + 1))),
    leadChangeProb N k) + (∑ k ∈ range (Nat.floor (2 * coverMinimaxRegret (N + 1))),
    leadChangeProb N k) / (2 * coverMinimaxRegret (N + 1)) := by
  set f := coverMinimaxRegret (N + 1); set M := Nat.floor (2 * f)
  have hf_pos : 0 < f := lt_of_lt_of_le (by norm_num) (coverMinimaxRegret_ge_half (by omega))
  have hM_le : M ≤ N + 1 := (by exact_mod_cast (Nat.floor_le (by positivity)).trans h2f)
  have hconv : converseDenominator (N + 1) = (1 / 2 : ℝ) * ∑ k ∈ range (N + 1), min ((k : ℝ) + 1)
      (2 * f) * leadChangeProb N k := by
    rw [converseDenominator_succ_eq_originVisit, show (∑ η : Fin N → Bool,
        min ((1 / 2 : ℝ) * (originVisitCount η : ℝ)) f) =
        (1 / 2 : ℝ) * ∑ η : Fin N → Bool, min (originVisitCount η : ℝ) (2 * f) by
      rw [mul_sum]; exact sum_congr rfl fun η _ ↦ by
        rw [mul_min_of_nonneg _ _ (by norm_num), show (1 / 2 : ℝ) * (2 * f) = f by ring],
      ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ N) (1 / 2), mul_assoc,
      sum_dyadic_leadChange (fun m ↦ min (m : ℝ) (2 * f))]; simp [Nat.cast_add, Nat.cast_one]
  have hhead : ∑ k ∈ range M, min ((k : ℝ) + 1) (2 * f) * leadChangeProb N k =
      ∑ k ∈ range M, ((k : ℝ) + 1) * leadChangeProb N k := sum_congr rfl fun k hk ↦ by
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := (by exact_mod_cast mem_range.mp hk)
    rw [min_eq_left (by push_cast at hk1; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * f)])]
  have htail : ∑ k ∈ Ico M (N + 1), min ((k : ℝ) + 1) (2 * f) * leadChangeProb N k = 2 * f * ∑ k ∈
      Ico M (N + 1), leadChangeProb N k := by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_; have hk_ge : (M + 1 : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (mem_Ico.mp hk).1 1
    rw [min_eq_right (by linarith [Nat.lt_floor_add_one (2 * f)])]
  have htot : ∑ k ∈ range (N + 1), leadChangeProb N k = 1 := by
    have h := sum_dyadic_leadChange (N := N) (fun _ ↦ 1)
    simp only [one_mul] at h; rw [← h, dyadic_avg_const]
  rw [← sum_range_add_sum_Ico (fun k ↦ leadChangeProb N k) hM_le] at htot
  rw [hconv, ← sum_range_add_sum_Ico
    (fun k ↦ min ((k : ℝ) + 1) (2 * f) * leadChangeProb N k) hM_le, hhead, htail,
    show ∑ k ∈ Ico M (N + 1), leadChangeProb N k = 1 - ∑ k ∈ range M, leadChangeProb N k by
      linarith, show ∑ k ∈ range M, ((k : ℝ) + 1) * leadChangeProb N k =
      (∑ k ∈ range M, (k : ℝ) * leadChangeProb N k) + ∑ k ∈ range M, leadChangeProb N k by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
  field_simp [hf_pos.ne']; ring

end LeadChangeProb

/-! ### Stirling Power-Ratio Estimate and Counterexample -/

section StirlingPowerRatio

/-- Power ratio `T = (1 - k / n)^(n - k) / (1 - 2 k / n)^(n / 2 - k)` in the Stirling expansion of
`leadChangeProb n k`. -/
noncomputable def stirlingPowerRatio (n k : ℕ) : ℝ :=
  (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) / (1 - 2 * (k : ℝ) / (n : ℝ)) ^ (n / 2 - k)
lemma stirlingPowerRatio_def (n k : ℕ) : stirlingPowerRatio n k =
    (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) / (1 - 2 * (k : ℝ) / (n : ℝ)) ^ (n / 2 - k) := by rfl

private lemma nonpos_on_Icc_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ interior (Set.Icc 0 b), f' t ≤ 0) : ∀ t ∈ Set.Icc 0 b, f t ≤ 0 := fun t ht ↦ by
  simpa [hf0] using (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b)
    (fun s hs' ↦ (hd s hs').continuousAt.continuousWithinAt)
    (fun s hs' ↦ (hd s (interior_subset hs')).hasDerivWithinAt) hs) ⟨le_rfl, hb⟩ ht ht.1
private lemma nonneg_on_Icc_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 b, HasDerivAt f (f' t) t)
    (hs : ∀ t ∈ interior (Set.Icc 0 b), 0 ≤ f' t) : ∀ t ∈ Set.Icc 0 b, 0 ≤ f t := fun t ht ↦ by
  simpa [hf0] using (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (fun s hs' ↦ (hd s hs').continuousAt.continuousWithinAt)
    (fun s hs' ↦ (hd s (interior_subset hs')).hasDerivWithinAt) hs) ⟨le_rfl, hb⟩ ht ht.1
private lemma stirling_taylor_fun_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) : -(4 / 3 : ℝ) *
    x ^ 3 ≤ (1 - x) * log (1 - x) - (1 / 2 - x) * log (1 - 2 * x) + x ^ 2 / 2 ∧ (1 - x) * log (1 -
    x) - (1 / 2 - x) * log (1 - 2 * x) + x ^ 2 / 2 ≤ 0 := by
  let g₁ : ℝ → ℝ := fun t ↦ log (1 - 2 * t) - log (1 - t) + t
  let g : ℝ → ℝ := fun t ↦ (1 - t) * log (1 - t) - (1 / 2 - t) * log (1 - 2 * t) + t ^ 2 / 2
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt g₁ (-t * (3 - 2 * t) / ((1 - t) * (1 - 2 * t))) t := fun t ht ↦ by
    have ht1 : (1 - t : ℝ) ≠ 0 := (by linarith [ht.1, ht.2])
    have ht2 : (1 - 2 * t : ℝ) ≠ 0 := (by linarith [ht.1, ht.2])
    have d1 := (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)).log
      ht2).congr_deriv (show (0 - 2 * 1) / (1 - 2 * t) = -2 / (1 - 2 * t) by ring)
    have d2 := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log
      ht1).congr_deriv (show (0 - 1) / (1 - t) = -1 / (1 - t) by ring)
    exact ((d1.fun_sub d2).fun_add (hasDerivAt_id' t)).congr_deriv
      (by field_simp [ht1, ht2]; ring)
  have hg₁_le := nonpos_on_Icc_of_deriv (by norm_num) (by dsimp [g₁]; simp) hg₁_deriv
    fun t ht ↦ by
      rcases interior_subset ht with ⟨ht0, ht14⟩
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)
  have hh₁_ge := nonneg_on_Icc_of_deriv (f' := fun t ↦ -t * (3 - 2 * t) /
      ((1 - t) * (1 - 2 * t)) + 8 * t) (by norm_num) (by dsimp [g₁]; simp)
    (fun t ht ↦ (hg₁_deriv t ht).fun_add
      (((hasDerivAt_pow 2 t).const_mul 4).congr_deriv (by ring))) fun t ht ↦ by
      rcases interior_subset ht with ⟨ht0, ht14⟩
      have hden : 3 / 8 ≤ (1 - t) * (1 - 2 * t) := (by nlinarith)
      have hdiv : t * (3 - 2 * t) / ((1 - t) * (1 - 2 * t)) ≤ 8 * t :=
        (div_le_iff₀ (by linarith)).mpr (by nlinarith)
      linarith [show -t * (3 - 2 * t) / ((1 - t) * (1 - 2 * t)) =
        -(t * (3 - 2 * t) / ((1 - t) * (1 - 2 * t))) by ring]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4), HasDerivAt g (g₁ t) t := fun t ht ↦ by
    have ht1 : (1 - t : ℝ) ≠ 0 := (by linarith [ht.1, ht.2])
    have ht2 : (1 - 2 * t : ℝ) ≠ 0 := (by linarith [ht.1, ht.2])
    have dl1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have dl2 := (hasDerivAt_const t (1 / 2 : ℝ)).fun_sub (hasDerivAt_id' t)
    have dl2' := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul 2)
    have d1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * log (1 - s)) (-log (1 - t) - 1) t :=
      (dl1.fun_mul (dl1.log ht1)).congr_deriv (by field_simp [ht1]; ring)
    have d2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 - s) * log (1 - 2 * s)) (-log (1 - 2 * t) - 1) t :=
      (dl2.fun_mul (dl2'.log ht2)).congr_deriv (by field_simp [ht2]; ring)
    exact ((d1.fun_sub d2).fun_add (((hasDerivAt_pow 2 t).div_const 2).congr_deriv
      (by ring))).congr_deriv (by dsimp only [g₁]; ring)
  have h1 := nonneg_on_Icc_of_deriv (f' := fun t ↦ g₁ t + 4 * t ^ 2) (by norm_num)
    (by dsimp [g]; simp) (fun t ht ↦ (hg_deriv t ht).fun_add
      (((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)).congr_deriv (by ring)))
    (fun t ht ↦ hh₁_ge t (interior_subset ht)) x ⟨hx0, hx1⟩
  have h2 := nonpos_on_Icc_of_deriv (by norm_num) (by dsimp [g]; simp) hg_deriv
    (fun t ht ↦ hg₁_le t (interior_subset ht)) x ⟨hx0, hx1⟩
  dsimp only [g] at h1 h2; exact ⟨by linarith, h2⟩

/-- Sharp logarithmic estimate for `stirlingPowerRatio n k`: for `0 < C`, `16 * C^2 ≤ n`, `Even
n`, and `k ≤ C * √n`, `-k^2 / (2 n) - (4 / 3) * k^3 / n^2 ≤ log (stirlingPowerRatio n k) ≤ -k^2 /
(2 n)`. -/
theorem log_stirlingPowerRatio_bounds {C : ℝ} (hC : 0 < C) {n k : ℕ} (hnC : (16 : ℝ) * C ^ 2 ≤ (n
    : ℝ)) (heven : Even n) (hk : (k : ℝ) ≤ C * √n) : -(k : ℝ) ^ 2 / (2 * (n : ℝ)) - (4 / 3 : ℝ) *
    (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ log (stirlingPowerRatio n k) ∧ log (stirlingPowerRatio n k) ≤ -(k
    : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnC
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hk_sq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    rw [mul_pow, sq_sqrt hn_pos.le] at h1; nlinarith
  have hk_le_n4 : (k : ℝ) ≤ (n : ℝ) / 4 := by
    nlinarith [show (k : ℝ) ^ 2 ≤ ((n : ℝ) / 4) ^ 2 by linarith, Nat.cast_nonneg (α := ℝ) k]
  have h2k_le_half : k ≤ n / 2 := by
    obtain ⟨m, rfl⟩ := heven
    have hnat : 4 * k ≤ m + m := by exact_mod_cast (by linarith : (4 : ℝ) * k ≤ ((m + m : ℕ) : ℝ))
    omega
  set x : ℝ := (k : ℝ) / (n : ℝ)
  have hx1 : x ≤ 1 / 4 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have h1x : 0 < 1 - x := (by linarith [show 0 ≤ x by positivity])
  have h12x : 0 < 1 - 2 * x := (by linarith)
  have hlog_eq : log (stirlingPowerRatio n k) = (n : ℝ) * ((1 - x) * log (1 - x) - (1 / 2 - x) *
      log (1 - 2 * x)) := by
    rw [stirlingPowerRatio_def, show 2 * (k : ℝ) / (n : ℝ) = 2 * x by dsimp only [x]; ring]
    change log ((1 - x) ^ (n - k) / (1 - 2 * x) ^ (n / 2 - k)) = _
    rw [log_div (pow_pos h1x _).ne' (pow_pos h12x _).ne', log_pow, log_pow]
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - x) := by
      rw [Nat.cast_sub (h2k_le_half.trans (Nat.div_le_self n 2))]
      dsimp only [x]; field_simp [hn_pos.ne']
    have hn2k : ((n / 2 - k : ℕ) : ℝ) = (n : ℝ) * (1 / 2 - x) := by
      rw [Nat.cast_sub h2k_le_half]; obtain ⟨m, rfl⟩ := heven
      have hm0 : (m : ℝ) ≠ 0 := (by exact_mod_cast (by omega : m ≠ 0))
      rw [show (m + m) / 2 = m by omega]; dsimp only [x]; push_cast; field_simp [hm0]; ring
    rw [hnk, hn2k]; ring
  obtain ⟨hg_lo, hg_hi⟩ := stirling_taylor_fun_bounds (by positivity) hx1
  have hscale_lo := mul_le_mul_of_nonneg_left hg_lo hn_pos.le
  have hscale_hi := mul_le_mul_of_nonneg_left hg_hi hn_pos.le
  have hmul_eq : (n : ℝ) * ((1 - x) * log (1 - x) - (1 / 2 - x) * log (1 - 2 * x) + x ^ 2 / 2) =
      log (stirlingPowerRatio n k) + (k : ℝ) ^ 2 / (2 * (n : ℝ)) := by
    rw [hlog_eq]; dsimp only [x]; field_simp [hn_pos.ne']
  have hcub_eq : (n : ℝ) * (-(4 / 3 : ℝ) * x ^ 3) =
      -((4 / 3 : ℝ) * (k : ℝ) ^ 3 / (n : ℝ) ^ 2) := by dsimp only [x]; field_simp [hn_pos.ne']
  rw [hmul_eq, hcub_eq] at hscale_lo; rw [hmul_eq, mul_zero] at hscale_hi
  rw [neg_div]; exact ⟨by linarith, by linarith⟩

/-- Explicit counterexample to the misprinted exponent `-k^2 / (2 n^2)` in `arXiv:2402.17720v1`:
at `C = 1`, `n = 100`, `k = 1`, for every `c ≤ 15`, `log (stirlingPowerRatio 100 1) < -1^2 / (2 *
100^2) - c * 1^3 / 100^2`. -/
theorem counterexample_prop2_printed_exponent {c : ℝ} (hc : c ≤ 15) : log (stirlingPowerRatio 100
    1) < -(1 : ℝ) ^ 2 / (2 * (100 : ℝ) ^ 2) - c * (1 : ℝ) ^ 3 / (100 : ℝ) ^ 2 := by
  have hk : ((1 : ℕ) : ℝ) ≤ (1 : ℝ) * √100 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
  have hbd := (log_stirlingPowerRatio_bounds (C := 1) one_pos (n := 100) (by norm_num)
    ⟨50, rfl⟩ hk).2
  norm_num at hbd; linarith

end StirlingPowerRatio

/-! ### Non-Asymptotic Local Density Bounds for Lead Changes -/

section LeadChangeAsymptotics

private noncomputable abbrev stirlingRem (a : ℕ) : ℝ := log (Stirling.stirlingSeq a / √π)
private noncomputable abbrev localGauss (n k : ℕ) : ℝ :=
  √(2 / ((n : ℝ) * π)) * exp (-(k : ℝ) ^ 2 / (2 * (n : ℝ)))
private lemma log_factorial_stirling {a : ℕ} (ha : 1 ≤ a) : log (Nat.factorial a : ℝ) =
    stirlingRem a + (1 / 2 : ℝ) * log (2 * π * (a : ℝ)) + (a : ℝ) * log (a : ℝ) - (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hst_pos : 0 < Stirling.stirlingSeq a := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ha; exact Stirling.stirlingSeq'_pos j
  rw [stirlingRem, log_div hst_pos.ne' (sqrt_pos.mpr pi_pos).ne',
    Stirling.log_stirlingSeq_formula a, log_sqrt pi_pos.le, log_mul (by norm_num) ha_pos.ne',
    log_mul (by positivity) ha_pos.ne', log_mul (by norm_num) pi_pos.ne',
    log_div ha_pos.ne' (exp_pos 1).ne', log_exp]; ring
private lemma leadChangeProb_pos_of_lt {n k : ℕ} (heven : Even n) (hn : 1 ≤ n) (h2k : 2 * k < n) :
    0 < leadChangeProb n k := by
  rw [leadChangeProb_even_eq heven (by omega)]
  have := Nat.choose_pos (by obtain ⟨m, rfl⟩ := heven; omega : n / 2 ≤ n - k); positivity
private lemma gaussian_pref_pos {n k : ℕ} (hn : 1 ≤ n) : 0 < localGauss n k := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact mul_pos (sqrt_pos.mpr (by positivity)) (exp_pos _)
private lemma log_leadChangeProb_div_gaussian_eq {n k : ℕ} (heven : Even n) (hn : 1 ≤ n) (h2k : 2
    * k < n) : log (leadChangeProb n k / localGauss n k) = (1 / 2 : ℝ) * log ((1 - (k : ℝ) / n) /
    (1 - 2 * (k : ℝ) / n)) + (log (stirlingPowerRatio n k) + (k : ℝ) ^ 2 / (2 * (n : ℝ))) +
    (stirlingRem (n - k) - stirlingRem (n / 2) - stirlingRem (n / 2 - k)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; obtain ⟨m, hm⟩ := heven
  have ha_ge : 1 ≤ n - k := (by omega); have hb_ge : 1 ≤ n / 2 := (by omega)
  have hc_ge : 1 ≤ n / 2 - k := (by omega)
  have hch_real : (Nat.choose (n - k) (n / 2) : ℝ) = (Nat.factorial (n - k) : ℝ) / ((Nat.factorial
      (n / 2) : ℝ) * (Nat.factorial (n / 2 - k) : ℝ)) := by
    have hsub : (n - k) - (n / 2) = n / 2 - k := (by omega); rw [eq_div_iff (by positivity)]
    exact_mod_cast (by simpa [hsub, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (show n / 2 ≤ n - k by omega) :
      Nat.choose (n - k) (n / 2) * (Nat.factorial (n / 2) * Nat.factorial (n / 2 - k)) =
        Nat.factorial (n - k))
  have hb_real : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rw [hm, show (m + m) / 2 = m by omega]; push_cast; ring
  have h1x : 0 < 1 - (k : ℝ) / n :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : k < n)))
  have h12x : 0 < 1 - 2 * (k : ℝ) / n :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast h2k))
  have hlog_a : log ((n - k : ℕ) : ℝ) = log (n : ℝ) + log (1 - (k : ℝ) / n) := by
    rw [show ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - (k : ℝ) / n) by
      rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne'], log_mul hn_pos.ne' h1x.ne']
  have hlog_b : log ((n / 2 : ℕ) : ℝ) = log (n : ℝ) - log 2 := by
    rw [hb_real, log_div hn_pos.ne' two_ne_zero]
  have hlog_c : log ((n / 2 - k : ℕ) : ℝ) = log (n : ℝ) - log 2 + log (1 - 2 * (k : ℝ) / n) := by
    rw [show ((n / 2 - k : ℕ) : ℝ) = (n : ℝ) / 2 * (1 - 2 * (k : ℝ) / n) by
      rw [Nat.cast_sub (by omega : k ≤ n / 2), hb_real]; field_simp [hn_pos.ne'],
      log_mul (by positivity) h12x.ne', log_div hn_pos.ne' two_ne_zero]
  let A : ℝ := ((n - k : ℕ) : ℝ); let B : ℝ := ((n / 2 : ℕ) : ℝ)
  let C₀ : ℝ := ((n / 2 - k : ℕ) : ℝ)
  have hpow_part : -A * log 2 + A * log A - B * log B - C₀ * log C₀ - (A - B - C₀) = log
      (stirlingPowerRatio n k) := by
    dsimp only [A, B, C₀]
    rw [stirlingPowerRatio_def, log_div (pow_pos h1x _).ne' (pow_pos h12x _).ne', log_pow,
      log_pow, hlog_a, hlog_b, hlog_c, show ((n - k : ℕ) : ℝ) =
        ((n / 2 : ℕ) : ℝ) + ((n / 2 - k : ℕ) : ℝ) by exact_mod_cast (by omega)]; ring
  have hsqrt_part : (1 / 2 : ℝ) * (log (2 * π * A) - log (2 * π * B) - log (2 * π * C₀)) = log √(2
      / ((n : ℝ) * π)) + (1 / 2 : ℝ) * log ((1 - (k : ℝ) / n) / (1 - 2 * (k : ℝ) / n)) := by
    dsimp only [A, B, C₀]
    rw [log_sqrt (by positivity), log_div two_ne_zero (mul_pos hn_pos pi_pos).ne',
      log_mul hn_pos.ne' pi_pos.ne', log_div h1x.ne' h12x.ne',
      log_mul (by positivity) (Nat.cast_pos.mpr ha_ge).ne',
      log_mul (by positivity) (Nat.cast_pos.mpr hb_ge).ne',
      log_mul (by positivity) (Nat.cast_pos.mpr hc_ge).ne',
      log_mul two_ne_zero pi_pos.ne', hlog_a, hlog_b, hlog_c]; ring
  rw [log_div (leadChangeProb_pos_of_lt ⟨m, hm⟩ hn h2k).ne' (gaussian_pref_pos hn).ne',
    log_mul (sqrt_pos.mpr (by positivity)).ne' (exp_pos _).ne', log_exp,
    leadChangeProb_even_eq ⟨m, hm⟩ (by omega), one_div, hch_real,
    log_mul (by positivity) (by positivity), Real.log_inv, log_pow,
    log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_factorial_stirling ha_ge, log_factorial_stirling hb_ge, log_factorial_stirling hc_ge]
  dsimp only [A, B, C₀] at hpow_part hsqrt_part; linear_combination hpow_part + hsqrt_part
private lemma leadChangeProb_geom_prep {C : ℝ} (hC : 0 < C) {n k : ℕ} (hnC : (32 : ℝ) * C ^ 2 ≤ (n
    : ℝ)) (hk : (k : ℝ) ≤ C * √n) : 1 ≤ n ∧ (k : ℝ) ≤ 3 / 16 * (n : ℝ) ∧ 2 * k < n ∧ (5 / 8 : ℝ) *
    (n : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) ∧ (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) ∧ (2 : ℝ) * C / √n
    < 1 / 2 := by
  have hn_pos_r : (0 : ℝ) < n := (by nlinarith [sq_pos_of_pos hC])
  have hn1 : 1 ≤ n := (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos_r))
  have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 32 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    rw [mul_pow, sq_sqrt hn_pos_r.le] at h1; nlinarith
  have hk_le : (k : ℝ) ≤ 3 / 16 * (n : ℝ) := by
    nlinarith [show (k : ℝ) ^ 2 ≤ (3 / 16 * (n : ℝ)) ^ 2 by nlinarith, Nat.cast_nonneg (α := ℝ) k]
  have h2k_lt : 2 * k < n := (by exact_mod_cast (by push_cast; linarith : ((2 * k : ℕ) : ℝ) < n))
  have hC_lt : 2 * C / √n < 1 / 2 := by
    rw [div_lt_iff₀ (sqrt_pos.mpr hn_pos_r)]; have hrt : 4 * C < √n := by
      rw [← sqrt_sq (by positivity : 0 ≤ 4 * C)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hC])
    linarith
  exact ⟨hn1, hk_le, h2k_lt, by rw [Nat.cast_sub h2k_lt.le]; push_cast; linarith,
    by rw [Nat.cast_sub (by omega : k ≤ n)]; linarith, hC_lt⟩
private lemma stirling_remainder_and_cubic {C : ℝ} (hC : 0 < C) {n k : ℕ} (heven : Even n) (hnC :
    (32 : ℝ) * C ^ 2 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) : -(4 / 3 : ℝ) * C ^ 3 / √n ≤ log
    (stirlingPowerRatio n k) + (k : ℝ) ^ 2 / (2 * (n : ℝ)) ∧ 0 ≤ stirlingRem (n - k) ∧ stirlingRem
    (n / 2) ≤ 1 / (6 * (n : ℝ)) ∧ stirlingRem (n / 2 - k) ≤ 1 / (6 * ((n - 2 * k : ℕ) : ℝ)) := by
  obtain ⟨hn1, _, h2k_lt, _, _, _⟩ := leadChangeProb_geom_prep hC hnC hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have hT_lo := (log_stirlingPowerRatio_bounds hC (by nlinarith [sq_pos_of_pos hC]) heven hk).1
  have hk3_le : (k : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ C ^ 3 / √n := by
    have hk3 : (k : ℝ) ^ 3 ≤ C ^ 3 * (√n) ^ 3 := by
      simpa [mul_pow] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk 3
    rw [div_le_div_iff₀ (pow_pos hn_pos 2) hsqrt_pos]
    calc (k : ℝ) ^ 3 * √n ≤ (C ^ 3 * (√n) ^ 3) * √n := mul_le_mul_of_nonneg_right hk3 hsqrt_pos.le
      _ = C ^ 3 * (√n * √n) ^ 2 := by ring
      _ = C ^ 3 * (n : ℝ) ^ 2 := by rw [Real.mul_self_sqrt hn_pos.le]
  obtain ⟨m, hm⟩ := heven
  have hb_eq : (12 * ((n / 2 : ℕ) : ℝ)) = 6 * (n : ℝ) := by
    rw [hm, show (m + m) / 2 = m by omega]; push_cast; ring
  have hc_eq : (12 * ((n / 2 - k : ℕ) : ℝ)) = 6 * ((n - 2 * k : ℕ) : ℝ) := by
    rw [show n / 2 - k = m - k by rw [hm]; omega, show n - 2 * k = 2 * (m - k) by rw [hm]; omega]
    push_cast; ring
  refine ⟨?_, Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega),
    hb_eq ▸ Stirling.log_stirlingSeq_div_sqrt_pi_le (by omega : 1 ≤ n / 2),
    hc_eq ▸ Stirling.log_stirlingSeq_div_sqrt_pi_le (by omega : 1 ≤ n / 2 - k)⟩
  rw [neg_div] at hT_lo
  linarith [mul_le_mul_of_nonneg_left hk3_le (by norm_num : (0 : ℝ) ≤ 4 / 3),
    show -(4 / 3 : ℝ) * C ^ 3 / √n = -((4 / 3 : ℝ) * (C ^ 3 / √n)) by ring,
    show (4 / 3 : ℝ) * ((k : ℝ) ^ 3 / (n : ℝ) ^ 2) =
      (4 / 3 : ℝ) * (k : ℝ) ^ 3 / (n : ℝ) ^ 2 by ring]
private lemma leadChangeProb_upper_core {C : ℝ} (hC : 0 < C) {n k : ℕ} (heven : Even n) (hnC : (32
    : ℝ) * C ^ 2 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) (hrobb : 1 / (9 * (n : ℝ)) ≤ 16 * C ^ 3 / √n)
    : leadChangeProb n k / localGauss n k ≤ √((1 - C / √n) / (1 - 2 * C / √n)) * exp (16 * C ^ 3 /
    √n) := by
  obtain ⟨hn1, _, h2k_lt, _, hnk_ge, h2C_lt⟩ := leadChangeProb_geom_prep hC hnC hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √n := sqrt_pos.mpr hn_pos
  have hT_hi := (log_stirlingPowerRatio_bounds hC (by nlinarith [sq_pos_of_pos hC]) heven hk).2
  obtain ⟨m, hm⟩ := heven
  have hS_hi : stirlingRem (n - k) - stirlingRem (n / 2) - stirlingRem (n / 2 - k) ≤ 16 * C ^ 3 /
      √n := by
    linarith [Stirling.log_stirlingSeq_div_sqrt_pi_le (by omega : 1 ≤ n - k),
      Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega : 1 ≤ n / 2),
      Stirling.log_stirlingSeq_div_sqrt_pi_nonneg (by omega : 1 ≤ n / 2 - k),
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 9 * n)
        (by linarith : (9 : ℝ) * n ≤ 12 * ((n - k : ℕ) : ℝ))]
  set u : ℝ := (k : ℝ) / n; set v : ℝ := C / √n
  have huv : u ≤ v := by
    rw [div_le_div_iff₀ hn_pos hsqrt_pos]
    calc (k : ℝ) * √n ≤ (C * √n) * √n := mul_le_mul_of_nonneg_right hk hsqrt_pos.le
      _ = C * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  have h2v : 2 * v < 1 / 2 := by
    rw [show 2 * v = 2 * C / √n by dsimp only [v]; ring]; exact h2C_lt
  have h1v : 0 < 1 - v := (by linarith [div_pos hC hsqrt_pos])
  have h12v : 0 < 1 - 2 * v := (by linarith)
  have h1u : 0 < 1 - u := (by linarith [div_nonneg (Nat.cast_nonneg k) hn_pos.le])
  have h12u : 0 < 1 - 2 * u := (by linarith)
  have hratio_le : (1 - u) / (1 - 2 * u) ≤ (1 - v) / (1 - 2 * v) := by
    rw [div_le_div_iff₀ h12u h12v]
    linarith [show (1 - u) * (1 - 2 * v) - (1 - v) * (1 - 2 * u) = u - v by ring]
  have hsqrt_ratio : (1 / 2 : ℝ) * log ((1 - u) / (1 - 2 * u)) ≤ log √((1 - v) / (1 - 2 * v))
      := by
    rw [log_sqrt (div_nonneg h1v.le h12v.le), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos h1u h12u) hratio_le) (by norm_num)
  have hlog_le : log (leadChangeProb n k / localGauss n k) ≤ log (√((1 - v) / (1 - 2 * v)) * exp
      (16 * C ^ 3 / √n)) := by
    rw [neg_div] at hT_hi; rw [log_leadChangeProb_div_gaussian_eq ⟨m, hm⟩ hn1 h2k_lt,
      log_mul (sqrt_pos.mpr (div_pos h1v h12v)).ne' (exp_pos _).ne', log_exp]
    dsimp only [u, v] at hsqrt_ratio ⊢
    rw [show 2 * (k : ℝ) / (n : ℝ) = 2 * ((k : ℝ) / (n : ℝ)) by ring]; linarith
  have hres := (Real.log_le_log_iff
    (div_pos (leadChangeProb_pos_of_lt ⟨m, hm⟩ hn1 h2k_lt) (gaussian_pref_pos hn1))
    (mul_pos (sqrt_pos.mpr (div_pos h1v h12v)) (exp_pos _))).mp hlog_le
  dsimp only [v] at hres; rwa [show 2 * (C / √n) = 2 * C / √n by ring] at hres
private lemma leadChangeProb_lower_of_log_tail {C : ℝ} (hC : 0 < C) {n k : ℕ} (heven : Even n)
    (hnC : (32 : ℝ) * C ^ 2 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) (hrem : -(16 * C ^ 3 / √n) ≤ (log
    (stirlingPowerRatio n k) + (k : ℝ) ^ 2 / (2 * (n : ℝ))) + (stirlingRem (n - k) - stirlingRem
    (n / 2) - stirlingRem (n / 2 - k))) : exp (-16 * C ^ 3 / √n) ≤ leadChangeProb n k / localGauss
    n k := by
  obtain ⟨hn1, _, h2k_lt, _, _, _⟩ := leadChangeProb_geom_prep hC hnC hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; set u : ℝ := (k : ℝ) / n
  have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg k) hn_pos.le; have h12u : 0 < 1 - 2 * u := by
    rw [sub_pos, show 2 * u = ((2 * k : ℕ) : ℝ) / n by dsimp only [u]; push_cast; ring,
      div_lt_one hn_pos]; exact_mod_cast h2k_lt
  have hsqrt_nn : 0 ≤ (1 / 2 : ℝ) * log ((1 - u) / (1 - 2 * u)) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div h12u).mpr (by linarith)))
  have hlog_ge : log (exp (-16 * C ^ 3 / √n)) ≤ log (leadChangeProb n k / localGauss n k) := by
    rw [log_exp, log_leadChangeProb_div_gaussian_eq heven hn1 h2k_lt,
      show -16 * C ^ 3 / √n = -(16 * C ^ 3 / √n) by ring,
      show 2 * (k : ℝ) / (n : ℝ) = 2 * ((k : ℝ) / (n : ℝ)) by ring]
    dsimp only [u] at hsqrt_nn; linarith
  exact (Real.log_le_log_iff (exp_pos _)
    (div_pos (leadChangeProb_pos_of_lt heven hn1 h2k_lt) (gaussian_pref_pos hn1))).mp hlog_ge
private lemma stirling_robb_sum_le {n k : ℕ} (hn : 1 ≤ n) (hn2k : (5 / 8 : ℝ) * (n : ℝ) ≤ ((n - 2
    * k : ℕ) : ℝ)) : 1 / (6 * (n : ℝ)) + 1 / (6 * ((n - 2 * k : ℕ) : ℝ)) ≤ (13 / 30 : ℝ) * (1 / (n
    : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 6 * ((5 / 8 : ℝ) * n))
      (by nlinarith : 6 * ((5 / 8 : ℝ) * (n : ℝ)) ≤ 6 * ((n - 2 * k : ℕ) : ℝ)),
    show 1 / (6 * ((5 / 8 : ℝ) * (n : ℝ))) = (4 / 15 : ℝ) * (1 / (n : ℝ)) by ring,
    show 1 / (6 * (n : ℝ)) = (1 / 6 : ℝ) * (1 / (n : ℝ)) by ring]
private lemma leadChangeProb_lower_tail_ge_quarter {C : ℝ} (hC : 1 / 4 ≤ C) {n k : ℕ} (heven :
    Even n) (hnC : (32 : ℝ) * C ^ 2 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) : -(16 * C ^ 3 / √n) ≤ (log
    (stirlingPowerRatio n k) + (k : ℝ) ^ 2 / (2 * (n : ℝ))) + (stirlingRem (n - k) - stirlingRem
    (n / 2) - stirlingRem (n / 2 - k)) := by
  have hC_pos : 0 < C := (by linarith)
  obtain ⟨hn1, _, _, hn2k, _, _⟩ := leadChangeProb_geom_prep hC_pos hnC hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < √n := sqrt_pos.mpr hn_pos
  obtain ⟨hT_lo, hSa, hSb, hSc⟩ := stirling_remainder_and_cubic hC_pos heven hnC hk
  obtain ⟨m, hm⟩ := heven; have hm_ge : 1 ≤ m := by omega
  rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm3
  · have hn_eq2 : n = 2 := by omega
    have hC_eq : C = 1 / 4 := by nlinarith [show (32 : ℝ) * C ^ 2 ≤ 2 by simpa [hn_eq2] using hnC]
    have hrt2 : √2 < 2 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hn_eq2, hC_eq] at hk; norm_num at hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    have h6_lt : (1 / 6 : ℝ) ≤ 16 * C ^ 3 / √n := by
      rw [hC_eq, hn_eq2, Nat.cast_ofNat, show 16 * (1 / 4 : ℝ) ^ 3 / √2 = 1 / (4 * √2) by ring,
        one_div_le_one_div (by positivity) (by positivity)]
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hn_eq2] at h6_lt hSa hSb hSc ⊢; rw [hk0] at hSa hSc ⊢
    norm_num [stirlingPowerRatio_def, Real.log_one] at h6_lt hSa hSb hSc ⊢; linarith
  · have hn_eq4 : n = 4 := by omega
    have hC_lt : C < 1 / 2 := by nlinarith [show (32 : ℝ) * C ^ 2 ≤ 4 by simpa [hn_eq4] using hnC]
    have hrt4 : √((4 : ℕ) : ℝ) = 2 := by
      rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hn_eq4, hrt4] at hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    have h12_lt : (1 / 12 : ℝ) ≤ 16 * C ^ 3 / √n := by rw [hn_eq4, hrt4]; nlinarith [sq_nonneg C]
    rw [hn_eq4] at h12_lt hSa hSb hSc ⊢; rw [hk0] at hSa hSc ⊢
    norm_num [stirlingPowerRatio_def, Real.log_one] at h12_lt hSa hSb hSc ⊢; linarith
  · have hrobb_n := stirling_robb_sum_le hn1 hn2k
    have hC3 : (1 / 64 : ℝ) ≤ C ^ 3 := (by nlinarith [sq_nonneg C])
    have hnum : (13 : ℝ) * 48 ≤ 30 * 11 * √6 := by
      nlinarith [show (624 : ℝ) ^ 2 ≤ (330 : ℝ) ^ 2 * 6 by norm_num,
        sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sqrt_nonneg 6]
    have hrt6 : √6 ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 6 ≤ n))
    have hprod : 13 ≤ (44 / 3 : ℝ) * C ^ 3 * (30 * √n) := (by nlinarith)
    have hmain : (13 / 30 : ℝ) * (1 / (n : ℝ)) ≤ (44 / 3 : ℝ) * C ^ 3 / √n := by
      rw [mul_one_div, show (13 / 30 : ℝ) / (n : ℝ) = 13 / (30 * (n : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) hsqrt_pos]
      calc 13 * √n ≤ (44 / 3 : ℝ) * C ^ 3 * (30 * √n) * √n :=
            mul_le_mul_of_nonneg_right hprod hsqrt_pos.le
        _ = (44 / 3 : ℝ) * C ^ 3 * (30 * (n : ℝ)) := by
            rw [mul_assoc _ (30 * _) _, mul_assoc 30, Real.mul_self_sqrt hn_pos.le]
    linarith [show -(16 * C ^ 3 / √n) = -(4 / 3 : ℝ) * C ^ 3 / √n - (44 / 3 : ℝ) * C ^ 3 / √n by
      ring]

/-- Non-asymptotic local Gaussian bounds for `leadChangeProb n k` whenever `1 / 4 ≤ C`, `Even n`,
`32 * C^2 ≤ n`, and `k ≤ C * √n`. -/
theorem leadChangeProb_ratio_bounds {C : ℝ} (hC : 1 / 4 ≤ C) {n k : ℕ} (heven : Even n) (hnC : (32
    : ℝ) * C ^ 2 ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) : exp (-16 * C ^ 3 / √n) ≤ leadChangeProb n k
    / (√(2 / ((n : ℝ) * π)) * exp (-(k : ℝ) ^ 2 / (2 * (n : ℝ)))) ∧ leadChangeProb n k / (√(2 /
    ((n : ℝ) * π)) * exp (-(k : ℝ) ^ 2 / (2 * (n : ℝ)))) ≤ √((1 - C / √n) / (1 - 2 * C / √n)) *
    exp (16 * C ^ 3 / √n) := by
  have hC_pos : 0 < C := (by linarith)
  obtain ⟨hn1, _, _, _, _, _⟩ := leadChangeProb_geom_prep hC_pos hnC hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hrobb_ub : 1 / (9 * (n : ℝ)) ≤ 16 * C ^ 3 / √n := by
    have hn2 : (2 : ℝ) ≤ n := (by obtain ⟨m, rfl⟩ := heven; exact_mod_cast (by omega : 2 ≤ m + m))
    have hrt2 : (1 : ℝ) < √n := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    rw [div_le_div_iff₀ (by positivity) (sqrt_pos.mpr hn_pos)]
    nlinarith [show (1 / 64 : ℝ) ≤ C ^ 3 by nlinarith [sq_nonneg C], Real.mul_self_sqrt hn_pos.le]
  exact ⟨leadChangeProb_lower_of_log_tail hC_pos heven hnC hk
      (leadChangeProb_lower_tail_ge_quarter hC heven hnC hk),
    leadChangeProb_upper_core hC_pos heven hnC hk hrobb_ub⟩

/-- Non-asymptotic local Gaussian bounds for `leadChangeProb n k` for arbitrary `0 < C` whenever
`Even n`, `max (32 * C^2) (1 / (4 * C^6)) ≤ n`, and `k ≤ C * √n`. -/
theorem leadChangeProb_ratio_bounds_of_pos {C : ℝ} (hC : 0 < C) {n k : ℕ} (heven : Even n) (hnC :
    max ((32 : ℝ) * C ^ 2) (1 / (4 * C ^ 6)) ≤ (n : ℝ)) (hk : (k : ℝ) ≤ C * √n) : exp (-16 * C ^ 3
    / √n) ≤ leadChangeProb n k / (√(2 / ((n : ℝ) * π)) * exp (-(k : ℝ) ^ 2 / (2 * (n : ℝ)))) ∧
    leadChangeProb n k / (√(2 / ((n : ℝ) * π)) * exp (-(k : ℝ) ^ 2 / (2 * (n : ℝ)))) ≤ √((1 - C /
    √n) / (1 - 2 * C / √n)) * exp (16 * C ^ 3 / √n) := by
  have hn32 : (32 : ℝ) * C ^ 2 ≤ (n : ℝ) := (le_max_left _ _).trans hnC
  have hn6 : 1 / (4 * C ^ 6) ≤ (n : ℝ) := (le_max_right _ _).trans hnC
  obtain ⟨hn1, _, _, hn2k, _, _⟩ := leadChangeProb_geom_prep hC hn32 hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hinv_n : 1 / (n : ℝ) ≤ 2 * C ^ 3 / √n := by
    have h1 : 1 ≤ 4 * C ^ 6 * (n : ℝ) := (by rw [div_le_iff₀ (by positivity)] at hn6; linarith)
    have h2 : 1 ≤ 2 * C ^ 3 * √n := by
      have hsq : 1 ≤ (2 * C ^ 3 * √n) ^ 2 := by
        calc (1 : ℝ) ≤ 4 * C ^ 6 * (n : ℝ) := h1
          _ = (2 * C ^ 3 * √n) ^ 2 := by rw [mul_pow, sq_sqrt hn_pos.le]; ring
      nlinarith [show 0 < 2 * C ^ 3 * √n by positivity]
    rw [div_le_div_iff₀ hn_pos (sqrt_pos.mpr hn_pos), one_mul]
    calc √n ≤ (2 * C ^ 3 * √n) * √n := le_mul_of_one_le_left (sqrt_nonneg n) h2
      _ = 2 * C ^ 3 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
  have hC3_nn : 0 ≤ C ^ 3 / √n := (by positivity)
  have hrobb_ub : 1 / (9 * (n : ℝ)) ≤ 16 * C ^ 3 / √n := by
    have h19 : 1 / (9 * (n : ℝ)) ≤ (1 / 9 : ℝ) * (2 * C ^ 3 / √n) := by
      rw [show 1 / (9 * (n : ℝ)) = (1 / 9 : ℝ) * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hinv_n (by norm_num)
    linarith [show (1 / 9 : ℝ) * (2 * C ^ 3 / √n) = (2 / 9 : ℝ) * (C ^ 3 / √n) by ring,
      show 16 * C ^ 3 / √n = 16 * (C ^ 3 / √n) by ring]
  refine ⟨leadChangeProb_lower_of_log_tail hC heven hn32 hk ?_,
    leadChangeProb_upper_core hC heven hn32 hk hrobb_ub⟩
  obtain ⟨hT_lo, hSa, hSb, hSc⟩ := stirling_remainder_and_cubic hC heven hn32 hk
  have hsum_n := stirling_robb_sum_le hn1 hn2k
  have hrem_n : (13 / 30 : ℝ) * (1 / (n : ℝ)) ≤ (13 / 15 : ℝ) * C ^ 3 / √n := by
    calc (13 / 30 : ℝ) * (1 / (n : ℝ)) ≤ (13 / 30 : ℝ) * (2 * C ^ 3 / √n) :=
          mul_le_mul_of_nonneg_left hinv_n (by norm_num)
      _ = (13 / 15 : ℝ) * C ^ 3 / √n := by ring
  linarith [show -(16 * C ^ 3 / √n) = -16 * (C ^ 3 / √n) by ring,
    show -(4 / 3 : ℝ) * C ^ 3 / √n = -(4 / 3 : ℝ) * (C ^ 3 / √n) by ring,
    show (13 / 15 : ℝ) * C ^ 3 / √n = (13 / 15 : ℝ) * (C ^ 3 / √n) by ring]

/-- Counterexample showing that for small `C = 1 / 10` at `n = 2`, `k = 0` (`32 * C^2 ≤ 2`, `0 ≤ C
* √2`), the asymptotic lower ratio fails because `√π / 2 < exp (-16 * (1 / 10)^3 / √2)`. -/
theorem counterexample_lemma5_small_C : (0 : ℝ) < 1 / 10 ∧ Even 2 ∧ (32 : ℝ) * (1 / 10 : ℝ) ^ 2 ≤
    (2 : ℝ) ∧ ((0 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * √2 ∧ leadChangeProb 2 0 / (√(2 / ((2 : ℝ) * π)) * exp
    (-((0 : ℕ) : ℝ) ^ 2 / (2 * (2 : ℝ)))) < exp (-16 * (1 / 10 : ℝ) ^ 3 / √2) := by
  refine ⟨by norm_num, ⟨1, rfl⟩, by norm_num, by rw [Nat.cast_zero]; positivity, ?_⟩
  have hp20 : leadChangeProb 2 0 = 1 / 2 := by
    rw [leadChangeProb_even_eq ⟨1, rfl⟩ (by omega)]; norm_num [Nat.choose]
  have hpi : √π < (9 / 5 : ℝ) := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
    exact Real.sqrt_lt_sqrt pi_pos.le (by linarith [Real.pi_lt_d6])
  have hrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hexp := Real.add_one_le_exp (-16 * (1 / 10 : ℝ) ^ 3 / √2)
  have hdiv : 16 * (1 / 10 : ℝ) ^ 3 / √2 < 16 / 1000 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  rw [hp20, Nat.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one,
    show √(2 / ((2 : ℝ) * π)) = (√π)⁻¹ by
      rw [show (2 / ((2 : ℝ) * π) : ℝ) = π⁻¹ by field_simp, Real.sqrt_inv], div_inv_eq_mul]
  linarith [show -16 * (1 / 10 : ℝ) ^ 3 / √2 = -(16 * (1 / 10 : ℝ) ^ 3 / √2) by ring]

end LeadChangeAsymptotics

/-! ### Asymptotic Lower Bound, Numerical Brackets, and Hardness -/

section ConverseLimit

/-- Asymptotic binary instance-optimality lower bound constant `(1 - exp (-1 / π) + 2 * Q(√(2 /
π)))⁻¹ ≈ 1.43356`. -/
noncomputable def smartConverseConst : ℝ := (1 - exp (-1 / π) + 2 * gaussianQ √(2 / π))⁻¹
lemma smartConverseConst_def :
    smartConverseConst = (1 - exp (-1 / π) + 2 * gaussianQ √(2 / π))⁻¹ := by rfl

private noncomputable def altExpSum (N : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range N, (-z) ^ j / (Nat.factorial j : ℝ)
private lemma hasDerivAt_altExpSum (N : ℕ) (z : ℝ) : HasDerivAt (altExpSum (N + 1)) (-altExpSum N
    z) z := by
  have hd : ∀ j ∈ range (N + 1), HasDerivAt (fun t : ℝ ↦ (-t) ^ j / (Nat.factorial j : ℝ))
      (if j = 0 then 0 else -((-z) ^ (j - 1) / (Nat.factorial (j - 1) : ℝ))) z := fun j _ ↦ by
    cases j with
    | zero => simpa using hasDerivAt_const z (1 : ℝ)
    | succ m =>
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := (by positivity)
      have hf0 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hval : ((m + 1 : ℕ) : ℝ) * (-z) ^ m * (-1) / (Nat.factorial (m + 1) : ℝ) = -((-z) ^ m /
          (Nat.factorial m : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hm0, hf0]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact (((hasDerivAt_id' z).neg.pow (m + 1)).div_const _).congr_deriv (by simpa using hval)
  have hsum_eq : (∑ j ∈ range (N + 1), if j = 0 then (0 : ℝ) else -((-z) ^ (j - 1) /
      (Nat.factorial (j - 1) : ℝ))) = -altExpSum N z := by
    rw [sum_range_succ', ite_eq_left rfl, add_zero]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, sum_neg_distrib]; rfl
  exact hsum_eq ▸ HasDerivAt.fun_sum hd
private lemma altExpSum_even_odd_bounds : ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → altExpSum (2 * k) z ≤ exp (-z)
    ∧ exp (-z) ≤ altExpSum (2 * k + 1) z := by
  intro k; induction k with
  | zero =>
    intro z _; simp only [altExpSum, mul_zero, sum_range_zero, zero_add, sum_range_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨(exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ k ih =>
    intro z hz; have h0 : ∀ N, exp (-0) - altExpSum (N + 1) 0 = 0 := fun N ↦ by
      rw [neg_zero, exp_zero, altExpSum, sum_range_succ']; simp
    have hstep1 : ∀ t : ℝ, 0 ≤ t → altExpSum (2 * k + 2) t ≤ exp (-t) := fun t ht0 ↦ by
      have hge := nonneg_on_Icc_of_deriv ht0 (h0 _) (fun s _ ↦ by
          simpa [sub_eq_add_neg] using
            (hasDerivAt_id' s).neg.exp.fun_sub (hasDerivAt_altExpSum (2 * k + 1) s))
        (fun s hs ↦ by linarith [(ih s (interior_subset hs).1).2]) t ⟨ht0, le_rfl⟩; linarith
    have hstep2 : exp (-z) ≤ altExpSum (2 * k + 3) z := by
      have hle := nonpos_on_Icc_of_deriv hz (h0 _) (fun s _ ↦ by
          simpa [sub_eq_add_neg] using
            (hasDerivAt_id' s).neg.exp.fun_sub (hasDerivAt_altExpSum (2 * k + 2) s))
        (fun s hs ↦ by linarith [hstep1 s (interior_subset hs).1]) z ⟨hz, le_rfl⟩; linarith
    exact ⟨by simpa [Nat.mul_add] using hstep1 z hz, by simpa [Nat.mul_add] using hstep2⟩
private lemma intervalIntegral_sum_range {a b : ℝ} (N : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous
    (f j)) : (∫ u in a..b, ∑ j ∈ range N, f j u) = ∑ j ∈ range N, ∫ u in a..b, f j u := by
  have hc : ∀ m, Continuous (fun u ↦ ∑ j ∈ range m, f j u) := fun m ↦ by
    induction m with
    | zero => simpa using continuous_const
    | succ i hi =>
      exact (show (fun u ↦ ∑ j ∈ range (i + 1), f j u) = (fun u ↦ ∑ j ∈ range i, f j u) + f i by
        ext u; simp [sum_range_succ]) ▸ hi.add (hf i)
  induction N with
  | zero => simp
  | succ k ih =>
    simp_rw [sum_range_succ]; rw [intervalIntegral.integral_add ((hc k).intervalIntegrable a b)
      ((hf k).intervalIntegrable a b), ih]
private lemma integral_altExpSum_half_sq (N : ℕ) : 2 * (√(2 * π))⁻¹ * (∫ u in (0 : ℝ)..√(2 / π),
    altExpSum N (u ^ 2 / 2)) = ∑ j ∈ range N, (-1 : ℝ) ^ j * (2 / ((Nat.factorial j : ℝ) * (2 * j
    + 1))) * (1 / π) ^ (j + 1) := by
  let a : ℝ := √(2 / π); have ha_sq : a ^ 2 = 2 / π := sq_sqrt (by positivity)
  have hint : (∫ u in (0 : ℝ)..a, altExpSum N (u ^ 2 / 2)) = ∑ j ∈ range N, ∫ u in (0 : ℝ)..a,
      (-(u ^ 2 / 2)) ^ j / (Nat.factorial j : ℝ) := by
    simp_rw [altExpSum]; exact intervalIntegral_sum_range N _ fun j ↦ by fun_prop
  have hterm : ∀ j : ℕ, (∫ u in (0 : ℝ)..a, (-(u ^ 2 / 2)) ^ j / (Nat.factorial j : ℝ)) =
      a * (-1 : ℝ) ^ j / ((Nat.factorial j : ℝ) * (2 * j + 1)) * (1 / π) ^ j := fun j ↦ by
    have hfun : (fun u : ℝ ↦ (-(u ^ 2 / 2)) ^ j / (Nat.factorial j : ℝ)) = fun u : ℝ ↦ ((-1 : ℝ) ^
        j / ((2 : ℝ) ^ j * (Nat.factorial j : ℝ))) * u ^ (2 * j) := by
      ext u; rw [neg_eq_neg_one_mul (u ^ 2 / 2), mul_pow, div_pow, ← pow_mul]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
      show a ^ (2 * j + 1) = a * (2 : ℝ) ^ j * (1 / π) ^ j by
        rw [pow_succ', pow_mul, ha_sq, div_pow]; ring]
    have hf0 : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hf0, pow_ne_zero j two_ne_zero, show (2 : ℝ) * j + 1 ≠ 0 by positivity]
    push_cast; ring
  have hpref : 2 * (√(2 * π))⁻¹ * a = 2 * (1 / π) := by
    have h1 : (√(2 * π))⁻¹ * a = 1 / π := by
      rw [inv_mul_eq_div, div_eq_div_iff (sqrt_pos.mpr (by positivity)).ne' pi_ne_zero]
      have hsq1 : (a * π) ^ 2 = (1 * √(2 * π)) ^ 2 := by
        rw [mul_pow, ha_sq, one_mul, sq_sqrt (by positivity)]; field_simp [pi_ne_zero]
      nlinarith [show 0 ≤ a * π by positivity, show 0 ≤ 1 * √(2 * π) by positivity]
    rw [mul_assoc, h1]
  rw [hint]; simp_rw [hterm, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * (√(2 * π))⁻¹ *
      (a * (-1 : ℝ) ^ j / ((Nat.factorial j : ℝ) * (2 * j + 1)) * (1 / π) ^ j) =
      (2 * (√(2 * π))⁻¹ * a) * ((-1 : ℝ) ^ j / ((Nat.factorial j : ℝ) * (2 * j + 1))) *
        (1 / π) ^ j by ring, hpref, pow_succ]; ring
private noncomputable abbrev altTerm (w : ℕ → ℝ) (a b : ℝ) (s j : ℕ) : ℝ :=
  if j % 2 = 0 then w j * a ^ (j + s) else -(w j * b ^ (j + s))
private lemma alt_poly_bounds {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (N : ℕ) {p_lo p p_hi : ℝ} (hp0 : 0 ≤
    p_lo) (hp1 : p_lo ≤ p) (hp2 : p ≤ p_hi) (s : ℕ) : (∑ j ∈ range N, altTerm w p_lo p_hi s j) ≤ ∑
    j ∈ range N, (-1 : ℝ) ^ j * w j * p ^ (j + s) ∧ ∑ j ∈ range N, (-1 : ℝ) ^ j * w j * p ^ (j +
    s) ≤ ∑ j ∈ range N, altTerm w p_hi p_lo s j := by
  have hterm : ∀ j, altTerm w p_lo p_hi s j ≤ (-1 : ℝ) ^ j * w j * p ^ (j + s) ∧
      (-1 : ℝ) ^ j * w j * p ^ (j + s) ≤ altTerm w p_hi p_lo s j := fun j ↦ by
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · simp only [altTerm, Nat.mul_mod_right, ↓reduceIte, pow_mul, neg_one_sq, one_pow, one_mul]
      exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp1 _) (hw _),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp0.trans hp1) hp2 _) (hw _)⟩
    · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      simp only [altTerm, hmod, ↓reduceIte, hneg, neg_mul, one_mul]
      have hle := pow_le_pow_left₀ (hp0.trans hp1) hp2 (2 * k + 1 + s)
      exact ⟨neg_le_neg (mul_le_mul_of_nonneg_left hle (hw _)),
        neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0 hp1 _) (hw _))⟩
  exact ⟨sum_le_sum fun j _ ↦ (hterm j).1, sum_le_sum fun j _ ↦ (hterm j).2⟩
private lemma eval_alt_exp6 (a b : ℝ) : (∑ j ∈ range 6, altTerm (fun j ↦ 1 / j.factorial) a b 0 j)
    = 1 - b + a ^ 2 / 2 - b ^ 3 / 6 + a ^ 4 / 24 - b ^ 5 / 120 := by
  simp only [altTerm, sum_range_succ, sum_range_zero, zero_add, Nat.factorial]; norm_num; ring
private lemma eval_alt_exp7 (a b : ℝ) : (∑ j ∈ range 7, altTerm (fun j ↦ 1 / j.factorial) a b 0 j)
    = 1 - b + a ^ 2 / 2 - b ^ 3 / 6 + a ^ 4 / 24 - b ^ 5 / 120 + a ^ 6 / 720 := by
  simp only [altTerm, sum_range_succ, sum_range_zero, zero_add, Nat.factorial]; norm_num; ring
private lemma eval_alt_int6 (a b : ℝ) : (∑ j ∈ range 6, altTerm (fun j ↦ 2 / ((j.factorial : ℝ) *
    (2 * j + 1))) a b 1 j) = 2 * a - 2 / 3 * b ^ 2 + 1 / 5 * a ^ 3 - 1 / 21 * b ^ 4 + 1 / 108 * a
    ^ 5 - 1 / 660 * b ^ 6 := by
  simp only [altTerm, sum_range_succ, sum_range_zero, zero_add, Nat.factorial]; norm_num; ring
private lemma eval_alt_int7 (a b : ℝ) : (∑ j ∈ range 7, altTerm (fun j ↦ 2 / ((j.factorial : ℝ) *
    (2 * j + 1))) a b 1 j) = 2 * a - 2 / 3 * b ^ 2 + 1 / 5 * a ^ 3 - 1 / 21 * b ^ 4 + 1 / 108 * a
    ^ 5 - 1 / 660 * b ^ 6 + 1 / 4680 * a ^ 7 := by
  simp only [altTerm, sum_range_succ, sum_range_zero, zero_add, Nat.factorial]; norm_num; ring
private lemma smartConverseDenom_bounds : let D := 1 - exp (-1 / π) + 2 * gaussianQ √(2 / π);
    (1 / 1.4337 : ℝ) < D ∧ D < (1 / 1.4335 : ℝ) := by
  intro D; let pLo : ℝ := 3183 / 10000; let pHi : ℝ := 31831 / 100000; let a : ℝ := √(2 / π)
  have hp_lo : pLo ≤ 1 / π := by
    dsimp only [pLo]; rw [le_one_div (by norm_num) pi_pos]; linarith [Real.pi_lt_d6]
  have hp_hi : 1 / π ≤ pHi := by
    dsimp only [pHi]; rw [one_div_le pi_pos (by norm_num)]; linarith [Real.pi_gt_d6]
  have hexp_bds := altExpSum_even_odd_bounds 3 (1 / π) (by positivity)
  have hc_alt : ∀ N, Continuous (fun u : ℝ ↦ altExpSum N (u ^ 2 / 2)) := fun N ↦ by
    simp_rw [altExpSum]; fun_prop
  have hce : Continuous (fun u : ℝ ↦ exp (-u ^ 2 / 2)) := (by fun_prop)
  have hint_bds : (∫ u in 0..a, altExpSum 6 (u ^ 2 / 2)) ≤ ∫ u in 0..a, exp (-u ^ 2 / 2) ∧
      (∫ u in 0..a, exp (-u ^ 2 / 2)) ≤ ∫ u in 0..a, altExpSum 7 (u ^ 2 / 2) :=
    ⟨intervalIntegral.integral_mono_on (sqrt_nonneg _) ((hc_alt 6).intervalIntegrable _ _)
        (hce.intervalIntegrable _ _) fun u _ ↦ by
          simpa [neg_div] using (altExpSum_even_odd_bounds 3 (u ^ 2 / 2) (by positivity)).1,
      intervalIntegral.integral_mono_on (sqrt_nonneg _) (hce.intervalIntegrable _ _)
        ((hc_alt 7).intervalIntegrable _ _) fun u _ ↦ by
          simpa [neg_div] using (altExpSum_even_odd_bounds 3 (u ^ 2 / 2) (by positivity)).2⟩
  have hD_rewrite : D = 2 - exp (-1 / π) - 2 * (√(2 * π))⁻¹ * ∫ u in 0..a, exp (-u ^ 2 / 2) :=
    by dsimp only [D, a]; rw [gaussianQ_eq_half_sub_intervalIntegral]; ring
  have halt_eq : ∀ N, altExpSum N (1 / π) = ∑ j ∈ range N,
      (-1 : ℝ) ^ j * (1 / (j.factorial : ℝ)) * (1 / π) ^ (j + 0) := fun N ↦
    sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul (1 / π), mul_pow, add_zero]; ring
  have hE_lo := (alt_poly_bounds (w := fun j ↦ 1 / (j.factorial : ℝ))
    (fun _ ↦ by positivity) 6 (by norm_num) hp_lo hp_hi 0).1
  have hE_hi := (alt_poly_bounds (w := fun j ↦ 1 / (j.factorial : ℝ))
    (fun _ ↦ by positivity) 7 (by norm_num) hp_lo hp_hi 0).2
  have hI_lo := (alt_poly_bounds (w := fun j ↦ 2 / ((j.factorial : ℝ) * (2 * j + 1)))
    (fun _ ↦ by positivity) 6 (by norm_num) hp_lo hp_hi 1).1
  have hI_hi := (alt_poly_bounds (w := fun j ↦ 2 / ((j.factorial : ℝ) * (2 * j + 1)))
    (fun _ ↦ by positivity) 7 (by norm_num) hp_lo hp_hi 1).2
  rw [← halt_eq 6, eval_alt_exp6] at hE_lo; rw [← halt_eq 7, eval_alt_exp7] at hE_hi
  rw [← integral_altExpSum_half_sq 6, eval_alt_int6] at hI_lo
  rw [← integral_altExpSum_half_sq 7, eval_alt_int7] at hI_hi
  have hI_bd1 := mul_le_mul_of_nonneg_left hint_bds.1 (by positivity : 0 ≤ 2 * (√(2 * π))⁻¹)
  have hI_bd2 := mul_le_mul_of_nonneg_left hint_bds.2 (by positivity : 0 ≤ 2 * (√(2 * π))⁻¹)
  have hD_lo_rat : (1 / 1.4337 : ℝ) <
      2 - (1 - pLo + pHi ^ 2 / 2 - pLo ^ 3 / 6 + pHi ^ 4 / 24 - pLo ^ 5 / 120 + pHi ^ 6 / 720) -
        (2 * pHi - 2 / 3 * pLo ^ 2 + 1 / 5 * pHi ^ 3 - 1 / 21 * pLo ^ 4 + 1 / 108 * pHi ^ 5 -
          1 / 660 * pLo ^ 6 + 1 / 4680 * pHi ^ 7) := (by dsimp only [pLo, pHi]; norm_num)
  have hD_hi_rat : 2 - (1 - pHi + pLo ^ 2 / 2 - pHi ^ 3 / 6 + pLo ^ 4 / 24 - pHi ^ 5 / 120) -
        (2 * pLo - 2 / 3 * pHi ^ 2 + 1 / 5 * pLo ^ 3 - 1 / 21 * pHi ^ 4 + 1 / 108 * pLo ^ 5 -
          1 / 660 * pHi ^ 6) < (1 / 1.4335 : ℝ) := (by dsimp only [pLo, pHi]; norm_num)
  rw [hD_rewrite]; dsimp only [a] at hI_bd1 hI_bd2
  have hE1 : exp (-1 / π) ≤ altExpSum 7 (1 / π) := (by simpa [neg_div] using hexp_bds.2)
  have hE2 : altExpSum 6 (1 / π) ≤ exp (-1 / π) := (by simpa [neg_div] using hexp_bds.1)
  exact ⟨by linarith, by linarith⟩

/-- Strict numerical lower bound `1.4335 < smartConverseConst`. -/
theorem smartConverseConst_gt_14335 : (1.4335 : ℝ) < smartConverseConst := by
  obtain ⟨hlo, hhi⟩ := smartConverseDenom_bounds
  rw [smartConverseConst_def, ← one_div, lt_one_div (by norm_num) (lt_trans (by norm_num) hlo)]
  exact hhi

/-- Strict numerical upper bound `smartConverseConst < 1.4337`. -/
theorem smartConverseConst_lt_14337 : smartConverseConst < (1.4337 : ℝ) := by
  obtain ⟨hlo, _⟩ := smartConverseDenom_bounds
  rw [smartConverseConst_def, ← one_div, one_div_lt (lt_trans (by norm_num) hlo) (by norm_num)]
  exact hlo

private lemma sum_unit_integrals {h : ℝ → ℝ} (hc : Continuous h) (L : ℕ) : (∑ k ∈ range L, ∫ x in
    (k : ℝ)..((k : ℝ) + 1), h x) = ∫ x in (0 : ℝ)..(L : ℝ), h x := by
  simpa [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using
    intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := fun k : ℕ ↦ (k : ℝ))
      (n := L) fun k _ ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using hc.intervalIntegrable (k : ℝ) ((k : ℝ) + 1)
private lemma sum_riemann_mono {h : ℝ → ℝ} (hc : Continuous h) {M : ℕ} (hM : 1 ≤ M) (hm :
    MonotoneOn h (Set.Icc 0 (M : ℝ))) : (∫ x in (0 : ℝ)..((M - 1 : ℕ) : ℝ), h x) ≤ ∑ k ∈ range (M
    - 1), h ((k : ℝ) + 1) ∧ ∑ k ∈ range M, h (k : ℝ) ≤ ∫ x in (0 : ℝ)..(M : ℝ), h x := by
  have hle : ∀ k ∈ range M, h k ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), h x := fun k hk ↦ by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := (by exact_mod_cast mem_range.mp hk); push_cast at h1
    simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using
      intervalIntegral.integral_mono_on (μ := volume) (by linarith : (k : ℝ) ≤ k + 1)
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun x hx ↦
          hm ⟨Nat.cast_nonneg k, by linarith⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩ hx.1
  have hge : ∀ k ∈ range (M - 1), ∫ x in (k : ℝ)..(k + 1 : ℝ), h x ≤ h (k + 1 : ℝ) :=
    fun k hk ↦ by
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by have := mem_range.mp hk; omega : k + 1 ≤ M)
    push_cast at h1
    simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using
      intervalIntegral.integral_mono_on (μ := volume) (by linarith : (k : ℝ) ≤ k + 1)
        (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx ↦
          hm ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith, by linarith⟩ hx.2
  exact ⟨(sum_unit_integrals hc (M - 1)).symm ▸ sum_le_sum hge,
    (sum_unit_integrals hc M) ▸ sum_le_sum hle⟩
private lemma sum_weighted_exp_sandwich {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) (hMN : (M : ℝ) ≤
    √N) : (N : ℝ) * (1 - exp (-((M - 1 : ℕ) : ℝ) ^ 2 / (2 * (N : ℝ)))) ≤ ∑ k ∈ range M, (k : ℝ) *
    exp (-(k : ℝ) ^ 2 / (2 * (N : ℝ))) ∧ ∑ k ∈ range M, (k : ℝ) * exp (-(k : ℝ) ^ 2 / (2 * (N :
    ℝ))) ≤ (N : ℝ) * (1 - exp (-(M : ℝ) ^ 2 / (2 * (N : ℝ)))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ → ℝ := fun x ↦ x * exp (-x ^ 2 / (2 * (N : ℝ)))
  have hcont : Continuous h := (by fun_prop)
  have hsq : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * (N : ℝ))) (-x / (N : ℝ)) x :=
    fun x ↦ (((hasDerivAt_pow 2 x).neg).div_const (2 * (N : ℝ))).congr_deriv
      (by field_simp [hN_pos.ne']; ring)
  have h_deriv : ∀ x : ℝ,
      HasDerivAt h ((1 - x ^ 2 / (N : ℝ)) * exp (-x ^ 2 / (2 * (N : ℝ)))) x := fun x ↦
    ((hasDerivAt_id' x).fun_mul (hsq x).exp).congr_deriv (by field_simp [hN_pos.ne']; ring)
  have h_mono : MonotoneOn h (Set.Icc 0 (M : ℝ)) :=
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 √N)
      (fun x _ ↦ (h_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (h_deriv x).hasDerivWithinAt) fun x hx ↦ by
        rcases interior_subset hx with ⟨hx0, hxN⟩; have hx2 : x ^ 2 ≤ (N : ℝ) := by
          have := pow_le_pow_left₀ hx0 hxN 2; rwa [sq_sqrt hN_pos.le] at this
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one hN_pos).mpr hx2)) (exp_pos _).le).mono
      (Set.Icc_subset_Icc_right hMN)
  have h_int : ∀ b : ℝ,
      (∫ x in (0 : ℝ)..b, h x) = (N : ℝ) * (1 - exp (-b ^ 2 / (2 * (N : ℝ)))) := fun b ↦ by
    let F : ℝ → ℝ := fun x ↦ -(N : ℝ) * exp (-x ^ 2 / (2 * (N : ℝ)))
    have hF : ∀ x ∈ Set.uIcc 0 b, HasDerivAt F (h x) x := fun x _ ↦
      ((hsq x).exp.const_mul (-(N : ℝ))).congr_deriv (by dsimp only [h]; field_simp [hN_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _)]
    simp [F]; ring
  obtain ⟨hlo, hhi⟩ := sum_riemann_mono hcont hM h_mono
  have hsum_shift : ∑ k ∈ range (M - 1), h ((k : ℝ) + 1) = ∑ k ∈ range M, h (k : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
    rw [Nat.add_sub_cancel, sum_range_succ' (fun k : ℕ ↦ h (k : ℝ)) m]; simp [h]
  rw [h_int, hsum_shift] at hlo; rw [h_int] at hhi; exact ⟨hlo, hhi⟩
private lemma sum_exp_sandwich {N : ℕ} (hN : 1 ≤ N) (M : ℕ) : (∫ x in (0 : ℝ)..(M : ℝ), exp (-x ^
    2 / (2 * (N : ℝ)))) ≤ ∑ k ∈ range M, exp (-(k : ℝ) ^ 2 / (2 * (N : ℝ))) ∧ ∑ k ∈ range M, exp
    (-(k : ℝ) ^ 2 / (2 * (N : ℝ))) ≤ 1 + ∫ x in (0 : ℝ)..(M : ℝ), exp (-x ^ 2 / (2 * (N : ℝ)))
    := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ → ℝ := fun x ↦ exp (-x ^ 2 / (2 * (N : ℝ)))
  have hcont : Continuous h := (by fun_prop)
  have h_anti : AntitoneOn h (Set.Ici 0) := fun a ha b _ hab ↦ by
    dsimp only [h]; apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (by positivity)
  have hlo : ∀ k ∈ range M, ∫ x in (k : ℝ)..(k + 1 : ℝ), h x ≤ h (k : ℝ) := fun k _ ↦ by
    simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using
      intervalIntegral.integral_mono_on (μ := volume) (by linarith : (k : ℝ) ≤ k + 1)
        (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx ↦
          h_anti (Set.mem_Ici.mpr (Nat.cast_nonneg k))
            (Set.mem_Ici.mpr ((Nat.cast_nonneg k).trans hx.1)) hx.1
  refine ⟨sum_unit_integrals hcont M ▸ sum_le_sum hlo, ?_⟩
  cases M with
  | zero => simp
  | succ m =>
    have hhi : ∀ k ∈ range m, h ((k : ℝ) + 1) ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), h x := fun k _ ↦ by
      simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using
        intervalIntegral.integral_mono_on (μ := volume) (by linarith : (k : ℝ) ≤ k + 1)
          (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) fun x hx ↦
            h_anti (Set.mem_Ici.mpr ((Nat.cast_nonneg k).trans hx.1))
              (Set.mem_Ici.mpr (by positivity)) hx.2
    have hsum_shift : ∑ k ∈ range (m + 1), h (k : ℝ) = 1 + ∑ k ∈ range m, h ((k : ℝ) + 1) := by
      rw [sum_range_succ' (fun k : ℕ ↦ h (k : ℝ)) m]; simp [h, add_comm]
    have hnn : 0 ≤ ∫ x in (m : ℝ)..((m : ℝ) + 1), h x :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ ↦ (exp_pos _).le
    have hm_int : ∫ x in (0 : ℝ)..(m : ℝ), h x ≤ ∫ x in (0 : ℝ)..((m + 1 : ℕ) : ℝ), h x := by
      rw [← sum_unit_integrals hcont m, ← sum_unit_integrals hcont (m + 1), sum_range_succ]
      linarith
    linarith [sum_le_sum hhi, sum_unit_integrals hcont m]
private lemma two_mul_coverMinimaxRegret_lt_sqrt {N : ℕ} (hN : 128 ≤ N) : 2 * coverMinimaxRegret
    (N + 1) < √N := by
  have h1 := (abs_le.mp (abs_coverMinimaxRegret_sub_sqrt_le (N + 1))).2
  have h2 : 2 * √(((N + 1 : ℕ) : ℝ) / (2 * π)) = √(2 * ((N + 1 : ℕ) : ℝ) / π) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      sq_sqrt (by positivity)]; field_simp [pi_ne_zero]
  have h1_lt : √(2 * ((N + 1 : ℕ) : ℝ) / π) < (5 / 6 : ℝ) * √N := by
    rw [show (5 / 6 : ℝ) * √N = √((25 / 36 : ℝ) * (N : ℝ)) by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6), ← sqrt_mul (by norm_num)]; ring_nf]
    apply Real.sqrt_lt_sqrt (by positivity); have hN_r : (128 : ℝ) ≤ N := by exact_mod_cast hN
    have h2pi : 2 * ((N + 1 : ℕ) : ℝ) / π < (2 / 3 : ℝ) * ((N : ℝ) + 1) := by
      rw [div_lt_iff₀ (by linarith [Real.pi_gt_three]),
        show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 by push_cast; ring]; nlinarith [Real.pi_gt_three]
    linarith
  have hrt : (3 : ℝ) < √N := by
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 9 < N))
  linarith
private abbrev evenR (m : ℕ) : ℝ := ((2 * m : ℕ) : ℝ)
private noncomputable abbrev covTwo (m : ℕ) : ℝ := 2 * coverMinimaxRegret (2 * m + 1)
private noncomputable abbrev covFloor (m : ℕ) : ℕ := Nat.floor (covTwo m)
private noncomputable abbrev gaussPref (n : ℕ) : ℝ := √(2 / ((n : ℝ) * π))
private lemma integral_exp_scaled_eq_gaussianQ {N : ℕ} (hN : 1 ≤ N) (M : ℕ) : gaussPref N * (∫ x
    in (0 : ℝ)..(M : ℝ), exp (-x ^ 2 / (2 * (N : ℝ)))) = 1 - 2 * gaussianQ ((M : ℝ) / √N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := √N; have hc_ne : c ≠ 0 := (sqrt_pos.mpr hN_pos).ne'
  have hsub : (∫ x in (0 : ℝ)..(M : ℝ), exp (-x ^ 2 / (2 * (N : ℝ)))) = c * ∫ u in (0 : ℝ)..((M :
      ℝ) / c), exp (-u ^ 2 / 2) := by
    have hchg := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ exp (-x ^ 2 / (2 * (N : ℝ)))) hc_ne (a := (0 : ℝ)) (b := (M : ℝ) / c)
    simp only [mul_zero, mul_div_cancel₀ _ hc_ne] at hchg
    have hfun : (fun x : ℝ ↦ exp (-(c * x) ^ 2 / (2 * (N : ℝ)))) = fun x : ℝ ↦ exp (-x ^ 2 / 2)
        := by
      ext x; rw [mul_pow, sq_sqrt hN_pos.le]; congr 1; field_simp [hN_pos.ne']
    rw [hfun] at hchg; rw [hchg, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hpref : gaussPref N * c = 2 * (√(2 * π))⁻¹ := by
    have hs2 : √(2 * π) * √(2 / π) = 2 := by
      rw [← sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp [pi_ne_zero],
        sqrt_sq (by norm_num)]
    rw [gaussPref, show c = √N from rfl, ← sqrt_mul (by positivity),
      show (2 / ((N : ℝ) * π)) * (N : ℝ) = 2 / π by field_simp [hN_pos.ne'],
      eq_comm, mul_inv_eq_iff_eq_mul₀ (sqrt_pos.mpr (by positivity)).ne', mul_comm]
    exact hs2.symm
  rw [hsub, ← mul_assoc, hpref, gaussianQ_eq_half_sub_intervalIntegral]; ring
private lemma tendsto_one_sub_exp_sq {b : ℕ → ℝ} (hb : Tendsto (fun m : ℕ ↦ b m / √(evenR m))
    atTop (nhds √(2 / π))) : Tendsto (fun m ↦ 1 - exp (-(b m) ^ 2 / (2 * evenR m))) atTop (nhds (1
    - exp (-1 / π))) := by
  have harg : Tendsto (fun m : ℕ ↦ -((b m / √(evenR m)) ^ 2) / 2)
      atTop (nhds (-((√(2 / π)) ^ 2) / 2)) := ((hb.pow 2).neg).div_const 2
  rw [show -((√(2 / π)) ^ 2) / 2 = -1 / π by rw [sq_sqrt (by positivity)]; ring] at harg
  have hexp : Tendsto (fun m : ℕ ↦ 1 - exp (-((b m / √(evenR m)) ^ 2) / 2))
      atTop (nhds (1 - exp (-1 / π))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.continuous_exp.continuousAt.tendsto.comp harg)
  refine hexp.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < evenR m := (by positivity)
  dsimp only; congr 2; rw [div_pow, sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
private lemma leadChangeProb_band_bounds {m k : ℕ} (hm : 64 ≤ m) (hk : (k : ℝ) ≤ covFloor m) :
    let G := gaussPref (2 * m) * exp (-(k : ℝ) ^ 2 / (2 * evenR m));
    exp (-128 / √(evenR m)) * G ≤ leadChangeProb (2 * m) k ∧ leadChangeProb (2 * m) k ≤
      √((1 - 2 / √(evenR m)) / (1 - 4 / √(evenR m))) * exp (128 / √(evenR m)) * G := by
  intro G; have hN128 : 128 ≤ 2 * m := by omega
  have hf_nn : 0 ≤ covTwo m := by
    have := coverMinimaxRegret_ge_half (n := 2 * m + 1) (by omega); dsimp only [covTwo]; linarith
  have hkC : (k : ℝ) ≤ 2 * √(evenR m) := by
    linarith [(Nat.floor_le hf_nn).trans (two_mul_coverMinimaxRegret_lt_sqrt hN128).le,
      sqrt_nonneg (evenR m)]
  have hbds := leadChangeProb_ratio_bounds (C := 2) (by norm_num) ⟨m, by omega⟩
    (by exact_mod_cast hN128) hkC
  have hG_pos : 0 < G := mul_pos (sqrt_pos.mpr (by positivity)) (exp_pos _)
  refine ⟨(le_div_iff₀ hG_pos).mp ?_, (div_le_iff₀ hG_pos).mp ?_⟩
  · rw [show (-128 : ℝ) = -16 * 2 ^ 3 by norm_num]; exact hbds.1
  · rw [show (4 : ℝ) = 2 * 2 by norm_num, show (128 : ℝ) = 16 * 2 ^ 3 by norm_num]; exact hbds.2
private lemma one_le_two_cover_odd {m : ℕ} : 1 ≤ covTwo m := by
  have := coverMinimaxRegret_ge_half (n := 2 * m + 1) (by omega); dsimp only [covTwo]; linarith
private lemma le_of_ring {a b c d : ℝ} (h : b ≤ c) (h1 : a = b) (h2 : c = d) : a ≤ d := by
  linarith
private lemma tendsto_two_cover_div_sqrt : Tendsto (fun m : ℕ ↦ covTwo m / √(evenR m)) atTop (nhds
    √(2 / π)) := by
  have hN_tend : Tendsto evenR atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hf_sqrt : Tendsto (fun m : ℕ ↦ covTwo m / √(2 * (evenR m + 1) / π)) atTop (nhds 1) := by
    have hsub := tendsto_coverMinimaxRegret_div_sqrt.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop)
    refine hsub.congr fun m ↦ ?_
    have hrt : √(2 * (evenR m + 1) / π) = 2 * √(((2 * m + 1 : ℕ) : ℝ) / (2 * π)) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
        sq_sqrt (by positivity)]; push_cast; field_simp [pi_ne_zero]
    dsimp only [Function.comp_apply, covTwo]; rw [hrt]; ring
  have hratio_N : Tendsto (fun m : ℕ ↦ √(evenR m) / √(evenR m + 1)) atTop (nhds 1) := by
    have hinv1 : Tendsto (fun m : ℕ ↦ (1 + (evenR m)⁻¹)⁻¹) atTop (nhds 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hN_tend.inv_tendsto_atTop).inv₀
        (by norm_num); rwa [add_zero, inv_one] at h
    have hdiv : Tendsto (fun m : ℕ ↦ evenR m / (evenR m + 1)) atTop (nhds 1) :=
      hinv1.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ by
        have hm0 : evenR m ≠ 0 := (by positivity); dsimp only; field_simp [hm0]⟩)
    have hdiv_sqrt : Tendsto (fun m : ℕ ↦ √(evenR m / (evenR m + 1))) atTop (nhds 1) := by
      have h := hdiv.sqrt; rwa [Real.sqrt_one] at h
    exact hdiv_sqrt.congr fun m ↦ sqrt_div (Nat.cast_nonneg _) _
  have hprod : Tendsto (fun m : ℕ ↦ (covTwo m / √(2 * (evenR m + 1) / π)) * (√(evenR m) / √(evenR
      m + 1))⁻¹ * √(2 / π)) atTop (nhds √(2 / π)) := by
    have h := (hf_sqrt.mul (hratio_N.inv₀ one_ne_zero)).mul (tendsto_const_nhds (x := √(2 / π)))
    rwa [inv_one, mul_one, one_mul] at h
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hN1_pos : 0 < evenR m + 1 := (by positivity); have hN_pos : 0 < evenR m := by positivity
  dsimp only; rw [show √(2 * (evenR m + 1) / π) = √(2 / π) * √(evenR m + 1) by
    rw [← sqrt_mul (by positivity)]; congr 1; ring]
  field_simp [hN1_pos.ne', hN_pos.ne', (sqrt_pos.mpr (by positivity : 0 < 2 / π)).ne']
private lemma tendsto_gaussian_weighted_odd (hinv_sqrt : Tendsto (fun m : ℕ ↦ 1 / √(evenR m))
    atTop (nhds 0)) (hM_div : Tendsto (fun m : ℕ ↦ (covFloor m : ℝ) / √(evenR m)) atTop (nhds √(2
    / π))) : Tendsto (fun m : ℕ ↦ (gaussPref (2 * m) * ∑ k ∈ range (covFloor m), (k : ℝ) * exp
    (-(k : ℝ) ^ 2 / (2 * evenR m))) / covTwo m) atTop (nhds (1 - exp (-1 / π))) := by
  have hM1_sub : Tendsto (fun m : ℕ ↦ (covFloor m : ℝ) / √(evenR m) - 1 / √(evenR m))
      atTop (nhds √(2 / π)) := by have h := hM_div.sub hinv_sqrt; rwa [sub_zero] at h
  have hM1_div : Tendsto (fun m : ℕ ↦ ((covFloor m - 1 : ℕ) : ℝ) / √(evenR m))
      atTop (nhds √(2 / π)) := hM1_sub.congr' (eventually_atTop.mpr ⟨64, fun m _ ↦ by
      have hge : 1 ≤ covFloor m := Nat.succ_le_of_lt (Nat.floor_pos.mpr one_le_two_cover_odd)
      dsimp only; rw [Nat.cast_sub hge, Nat.cast_one, sub_div]⟩)
  have hpre : Tendsto (fun m : ℕ ↦ evenR m * gaussPref (2 * m) / covTwo m) atTop (nhds 1) := by
    have hdiv := (tendsto_const_nhds (x := √(2 / π))).div tendsto_two_cover_div_sqrt
      (sqrt_pos.mpr (by positivity)).ne'
    rw [div_self (sqrt_pos.mpr (by positivity)).ne'] at hdiv
    refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    have hN_pos : 0 < evenR m := (by positivity)
    have hrt : evenR m * gaussPref (2 * m) = √(2 / π) * √(evenR m) := by
      have hsq : (evenR m * gaussPref (2 * m)) ^ 2 = (√(2 / π) * √(evenR m)) ^ 2 := by
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
          sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
      nlinarith [show 0 ≤ evenR m * gaussPref (2 * m) by positivity,
        show 0 ≤ √(2 / π) * √(evenR m) by positivity]
    change √(2 / π) / (covTwo m / √(evenR m)) = _; dsimp only; rw [hrt, div_div_eq_mul_div]
  have hexp_M := tendsto_one_sub_exp_sq (b := fun m ↦ (covFloor m : ℝ)) hM_div
  have hexp_M1 := tendsto_one_sub_exp_sq (b := fun m ↦ ((covFloor m - 1 : ℕ) : ℝ)) hM1_div
  have hlo := hpre.mul hexp_M1; rw [one_mul] at hlo
  have hhi := hpre.mul hexp_M; rw [one_mul] at hhi
  have hsw : ∀ m, 64 ≤ m → (evenR m * gaussPref (2 * m) / covTwo m) *
        (1 - exp (-((covFloor m - 1 : ℕ) : ℝ) ^ 2 / (2 * evenR m))) ≤
        (gaussPref (2 * m) * ∑ k ∈ range (covFloor m),
          (k : ℝ) * exp (-(k : ℝ) ^ 2 / (2 * evenR m))) / covTwo m ∧
      (gaussPref (2 * m) * ∑ k ∈ range (covFloor m),
          (k : ℝ) * exp (-(k : ℝ) ^ 2 / (2 * evenR m))) / covTwo m ≤
        (evenR m * gaussPref (2 * m) / covTwo m) *
          (1 - exp (-(covFloor m : ℝ) ^ 2 / (2 * evenR m))) := fun m hm ↦ by
    have hpos := lt_of_lt_of_le zero_lt_one (one_le_two_cover_odd (m := m))
    have hM1 : 1 ≤ covFloor m := Nat.succ_le_of_lt (Nat.floor_pos.mpr one_le_two_cover_odd)
    have hMN : (covFloor m : ℝ) ≤ √(evenR m) :=
      (Nat.floor_le hpos.le).trans (two_mul_coverMinimaxRegret_lt_sqrt (by omega)).le
    have hfac_nn : 0 ≤ gaussPref (2 * m) / covTwo m := (by positivity)
    obtain ⟨hs1, hs2⟩ := sum_weighted_exp_sandwich (by omega) hM1 hMN
    exact ⟨le_of_ring (mul_le_mul_of_nonneg_left hs1 hfac_nn) (by ring) (by ring),
      le_of_ring (mul_le_mul_of_nonneg_left hs2 hfac_nn) (by ring) (by ring)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_atTop.mpr ⟨64, fun m hm ↦ (hsw m hm).1⟩)
    (eventually_atTop.mpr ⟨64, fun m hm ↦ (hsw m hm).2⟩)
private lemma tendsto_L_U_odd (hinv_sqrt : Tendsto (fun m : ℕ ↦ 1 / √(evenR m)) atTop (nhds 0)) :
    Tendsto (fun m : ℕ ↦ exp (-128 / √(evenR m))) atTop (nhds 1) ∧ Tendsto (fun m : ℕ ↦ √((1 - 2 /
    √(evenR m)) / (1 - 4 / √(evenR m))) * exp (128 / √(evenR m))) atTop (nhds 1) := by
  have hmul_c : ∀ c : ℝ, Tendsto (fun m : ℕ ↦ c / √(evenR m)) atTop (nhds 0) := fun c ↦ by
    have h : Tendsto (fun m : ℕ ↦ c / √(evenR m)) atTop (nhds (c * 0)) :=
      (hinv_sqrt.const_mul c).congr fun _ ↦ by ring
    rwa [mul_zero] at h
  have hL : Tendsto (fun m : ℕ ↦ exp (-128 / √(evenR m))) atTop (nhds 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hmul_c (-128)); rwa [exp_zero] at h
  have h1_sub : ∀ c : ℝ, Tendsto (fun m : ℕ ↦ 1 - c / √(evenR m)) atTop (nhds 1) := fun c ↦ by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hmul_c c); rwa [sub_zero] at h
  have hrat : Tendsto (fun m ↦ (1 - 2 / √(evenR m)) / (1 - 4 / √(evenR m))) atTop (nhds 1) := by
    have h := (h1_sub 2).div (h1_sub 4) one_ne_zero; rwa [div_one] at h
  have hrt : Tendsto (fun m ↦ √((1 - 2 / √(evenR m)) / (1 - 4 / √(evenR m)))) atTop (nhds 1) :=
    by have h := hrat.sqrt; rwa [Real.sqrt_one] at h
  have hexp : Tendsto (fun m : ℕ ↦ exp (128 / √(evenR m))) atTop (nhds 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp (hmul_c 128); rwa [exp_zero] at h
  refine ⟨hL, ?_⟩; have h := hrt.mul hexp; rwa [one_mul] at h
private lemma tendsto_sandwich_one {L U G T : ℕ → ℝ} {c : ℝ} (hL : Tendsto L atTop (nhds 1)) (hU :
    Tendsto U atTop (nhds 1)) (hG : Tendsto G atTop (nhds c)) (hlo : ∀ m, 64 ≤ m → L m * G m ≤ T
    m) (hhi : ∀ m, 64 ≤ m → T m ≤ U m * G m) : Tendsto T atTop (nhds c) := by
  have h1 := hL.mul hG; rw [one_mul] at h1; have h2 := hU.mul hG; rw [one_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    (eventually_atTop.mpr ⟨64, hlo⟩) (eventually_atTop.mpr ⟨64, hhi⟩)
private lemma tendsto_converseInv_odd : Tendsto (fun m : ℕ ↦ converseDenominator (2 * m + 1) /
    coverMinimaxRegret (2 * m + 1)) atTop (nhds (1 - exp (-1 / π) + 2 * gaussianQ √(2 / π))) := by
  let L : ℕ → ℝ := fun m ↦ exp (-128 / √(evenR m))
  let U : ℕ → ℝ := fun m ↦ √((1 - 2 / √(evenR m)) / (1 - 4 / √(evenR m))) * exp (128 / √(evenR m))
  let G1 : ℕ → ℝ := fun m ↦ (gaussPref (2 * m) * ∑ k ∈ range (covFloor m),
      (k : ℝ) * exp (-(k : ℝ) ^ 2 / (2 * evenR m))) / covTwo m
  let G2 : ℕ → ℝ := fun m ↦ gaussPref (2 * m) *
      ∑ k ∈ range (covFloor m), exp (-(k : ℝ) ^ 2 / (2 * evenR m))
  let T1 : ℕ → ℝ := fun m ↦ (∑ k ∈ range (covFloor m), (k : ℝ) * leadChangeProb (2 * m) k) /
      covTwo m
  let T2 : ℕ → ℝ := fun m ↦ ∑ k ∈ range (covFloor m), leadChangeProb (2 * m) k
  have hsqrtN_tend : Tendsto (fun m : ℕ ↦ √(evenR m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩))
  have hinv_sqrt : Tendsto (fun m : ℕ ↦ 1 / √(evenR m)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrtN_tend
  obtain ⟨hL_tend, hU_tend⟩ := tendsto_L_U_odd hinv_sqrt
  have hcov_nn : ∀ m, 0 ≤ covTwo m := fun _ ↦ (lt_of_lt_of_le zero_lt_one one_le_two_cover_odd).le
  have hM_div : Tendsto (fun m : ℕ ↦ (covFloor m : ℝ) / √(evenR m)) atTop (nhds √(2 / π)) := by
    have hdiff := tendsto_two_cover_div_sqrt.sub hinv_sqrt; rw [sub_zero] at hdiff
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hdiff.congr' (eventually_atTop.mpr ⟨1, fun _ _ ↦ (sub_div _ _ _).symm⟩))
      tendsto_two_cover_div_sqrt (eventually_atTop.mpr ⟨1, fun m _ ↦
        div_le_div_of_nonneg_right (Nat.sub_one_lt_floor _).le (sqrt_nonneg _)⟩)
      (eventually_atTop.mpr ⟨1, fun m _ ↦
        div_le_div_of_nonneg_right (Nat.floor_le (hcov_nn m)) (sqrt_nonneg _)⟩)
  have hG1_tend := tendsto_gaussian_weighted_odd hinv_sqrt hM_div
  have hG2_tend : Tendsto G2 atTop (nhds (1 - 2 * gaussianQ √(2 / π))) := by
    have hI_tend : Tendsto (fun m : ℕ ↦ 1 - 2 * gaussianQ ((covFloor m : ℝ) / √(evenR m)))
        atTop (nhds (1 - 2 * gaussianQ √(2 / π))) := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((continuous_gaussianQ.continuousAt.tendsto.comp hM_div).const_mul 2)
    have h0_tend : Tendsto (fun m : ℕ ↦ gaussPref (2 * m)) atTop (nhds 0) := by
      have hmul := hinv_sqrt.const_mul √(2 / π); rw [mul_zero] at hmul
      refine hmul.congr' (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩); dsimp only [gaussPref, evenR]
      rw [one_div, ← Real.sqrt_inv, ← sqrt_mul (by positivity)]; congr 1; ring
    have hI_add := hI_tend.add h0_tend; rw [add_zero] at hI_add
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hI_tend hI_add
      (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
    · obtain ⟨hs1, _⟩ := sum_exp_sandwich (N := 2 * m) (by omega) (covFloor m)
      have hmul := mul_le_mul_of_nonneg_left hs1 (sqrt_nonneg (2 / (evenR m * π)))
      dsimp only [G2] at hmul ⊢
      rwa [integral_exp_scaled_eq_gaussianQ (N := 2 * m) (by omega)] at hmul
    · obtain ⟨_, hs2⟩ := sum_exp_sandwich (N := 2 * m) (by omega) (covFloor m)
      have hmul := mul_le_mul_of_nonneg_left hs2 (sqrt_nonneg (2 / (evenR m * π)))
      dsimp only [G2] at hmul ⊢; rw [mul_add, mul_one,
        integral_exp_scaled_eq_gaussianQ (N := 2 * m) (by omega), add_comm] at hmul; exact hmul
  have hT1_eq : ∀ (m : ℕ) (c : ℝ), c * G1 m = (∑ k ∈ range (covFloor m),
      (k : ℝ) * (c * (gaussPref (2 * m) * exp (-(k : ℝ) ^ 2 / (2 * evenR m))))) / covTwo m :=
    fun m c ↦ by
      dsimp only [G1]; rw [← mul_div_assoc, ← mul_assoc, mul_sum]
      exact congrArg (· / _) (sum_congr rfl fun _ _ ↦ by ring)
  have hT1_tend : Tendsto T1 atTop (nhds (1 - exp (-1 / π))) :=
    tendsto_sandwich_one hL_tend hU_tend hG1_tend
      (fun m hm ↦ (hT1_eq m (L m)).trans_le (div_le_div_of_nonneg_right (sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (leadChangeProb_band_bounds hm
          (by exact_mod_cast (mem_range.mp hk).le)).1 (Nat.cast_nonneg k)) (hcov_nn m)))
      (fun m hm ↦ (div_le_div_of_nonneg_right (sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (leadChangeProb_band_bounds hm
          (by exact_mod_cast (mem_range.mp hk).le)).2 (Nat.cast_nonneg k)) (hcov_nn m)).trans_eq
        (hT1_eq m (U m)).symm)
  have hT2_tend : Tendsto T2 atTop (nhds (1 - 2 * gaussianQ √(2 / π))) :=
    tendsto_sandwich_one hL_tend hU_tend hG2_tend (fun m hm ↦ by
        dsimp only [L, G2, T2]; have hsum := sum_le_sum fun k hk ↦
          (leadChangeProb_band_bounds hm (by exact_mod_cast (mem_range.mp hk).le)).1
        rwa [← mul_sum, ← mul_sum] at hsum)
      (fun m hm ↦ by
        dsimp only [U, G2, T2]; have hsum := sum_le_sum fun k hk ↦
          (leadChangeProb_band_bounds hm (by exact_mod_cast (mem_range.mp hk).le)).2
        rwa [← mul_sum, ← mul_sum] at hsum)
  have h2f_tend : Tendsto covTwo atTop atTop :=
    (tendsto_two_cover_div_sqrt.pos_mul_atTop (sqrt_pos.mpr (by positivity)) hsqrtN_tend).congr'
      (eventually_atTop.mpr ⟨1, fun m _ ↦ div_mul_cancel₀ _
        (sqrt_pos.mpr (by positivity : (0 : ℝ) < evenR m)).ne'⟩)
  have hsum_tend : Tendsto (fun m : ℕ ↦ T1 m + (1 - T2 m) + T2 m / covTwo m) atTop (nhds (1 - exp
      (-1 / π) + 2 * gaussianQ √(2 / π))) := by
    have h := (hT1_tend.add ((tendsto_const_nhds (x := (1 : ℝ))).sub hT2_tend)).add
      (hT2_tend.div_atTop h2f_tend)
    rwa [show (1 - exp (-1 / π)) + (1 - (1 - 2 * gaussianQ √(2 / π))) + 0 =
      1 - exp (-1 / π) + 2 * gaussianQ √(2 / π) by ring] at h
  refine hsum_tend.congr' (eventually_atTop.mpr ⟨64, fun m hm ↦ ?_⟩); dsimp only [T1, T2]
  have h2f_le : covTwo m ≤ ((2 * m : ℕ) + 1 : ℝ) :=
    (two_mul_coverMinimaxRegret_lt_sqrt (N := 2 * m) (by omega)).le.trans
      (by rw [← sqrt_sq (by positivity : 0 ≤ ((2 * m : ℕ) + 1 : ℝ))]
          exact Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m)]))
  exact (converseDenominator_succ_eq_three_terms (N := 2 * m) h2f_le).symm

/-- Asymptotic convergence of the finite-horizon competitive ratio lower bound:
`converseRatioLowerBound n → smartConverseConst` as `n → ∞`. -/
theorem tendsto_converseRatioLowerBound : Tendsto converseRatioLowerBound atTop (nhds
    smartConverseConst) := by
  have hD_pos : 0 < 1 - exp (-1 / π) + 2 * gaussianQ √(2 / π) :=
    lt_trans (by norm_num) smartConverseDenom_bounds.1
  have hodd : Tendsto (fun m : ℕ ↦ converseRatioLowerBound (2 * m + 1)) atTop (nhds
      smartConverseConst) := by
    have hinv := tendsto_converseInv_odd.inv₀ hD_pos.ne'; rw [← smartConverseConst_def] at hinv
    exact hinv.congr fun m ↦ by rw [converseRatioLowerBound_def, inv_div]
  have hidx : Tendsto (fun n : ℕ ↦ (n - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b + 1, fun n hn ↦ by omega⟩
  refine (hodd.comp hidx).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  dsimp only [Function.comp_apply]; rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show (n - 1) / 2 = m - 1 by omega, show n = 2 * (m - 1) + 2 by omega,
      converseRatioLowerBound_two_mul_add_two (m - 1)]
  · rw [show (n - 1) / 2 = m by omega, hm]

/-- Liminf lower bound on instance-optimal competitive ratios: under coboundedness from above
(`IsCoboundedUnder (· ≥ ·) atTop γ`), `smartConverseConst ≤ liminf γ atTop`. -/
theorem liminf_competitive_ratio_ge_smartConverseConst (alg : ∀ n : ℕ, Fin n → (Fin n → Bool) → ℝ)
    (γ : ℕ → ℝ) (h_causal : ∀ n, IsCausalSchedule (alg n)) (h_Icc : ∀ n t y, alg n t y ∈ Set.Icc 0
    1) (h_opt : ∀ n, 1 ≤ n → IsBinaryInstanceOptimal (alg n) (γ n)) (hγ_cobdd : IsCoboundedUnder
    (· ≥ ·) atTop γ) : smartConverseConst ≤ liminf γ atTop := by
  have hle : liminf converseRatioLowerBound atTop ≤ liminf γ atTop :=
    liminf_le_liminf (eventually_atTop.mpr ⟨1, fun n hn ↦
      converse_competitive_ratio_ge_of_isBinaryInstanceOptimal hn (h_causal n) (h_Icc n)
        (h_opt n hn)⟩) (tendsto_converseRatioLowerBound.isBoundedUnder_ge) hγ_cobdd
  rwa [tendsto_converseRatioLowerBound.liminf_eq] at hle

/-- Asymptotic lower bound on convergent instance-optimal competitive ratios: if causal `[0,
1]`-valued schedules `alg n` satisfy `IsBinaryInstanceOptimal (alg n) (γ n)` and `γ n → L`, then
`smartConverseConst ≤ L`. -/
theorem tendsto_competitive_ratio_ge_smartConverseConst (alg : ∀ n : ℕ, Fin n → (Fin n → Bool) →
    ℝ) (γ : ℕ → ℝ) {L : ℝ} (h_causal : ∀ n, IsCausalSchedule (alg n)) (h_Icc : ∀ n t y, alg n t y
    ∈ Set.Icc 0 1) (h_opt : ∀ n, 1 ≤ n → IsBinaryInstanceOptimal (alg n) (γ n)) (h_lim : Tendsto γ
    atTop (nhds L)) : smartConverseConst ≤ L := by
  have h := liminf_competitive_ratio_ge_smartConverseConst alg γ h_causal h_Icc h_opt
    h_lim.isBoundedUnder_le.isCoboundedUnder_ge
  rwa [h_lim.liminf_eq] at h

/-- Asymptotic hardness theorem: for all sufficiently large horizons `n` and every causal `[0,
1]`-valued binary predictor `alg`, there exists an input sequence `y : Fin n → Bool` whose regret
exceeds `1.43 * min (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n)
y)`. -/
theorem exists_seq_regret_ge_143 : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ alg : Fin n → (Fin n → Bool) → ℝ,
    IsCausalSchedule alg → (∀ t y, alg t y ∈ Set.Icc 0 1) → ∃ y : Fin n → Bool, (1.43 : ℝ) * min
    (binaryPredRegret (binaryFTL n) y) (binaryPredRegret (coverBinaryPredictor n) y) ≤
    binaryPredRegret alg y := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_converseRatioLowerBound.eventually
    (Ioi_mem_nhds (lt_trans (by norm_num : (1.43 : ℝ) < 1.4335) smartConverseConst_gt_14335)))
  refine ⟨max N₁ 1, fun n hn alg ha hIcc ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hlt : (1.43 : ℝ) < converseRatioLowerBound n := hN₁ n ((le_max_left N₁ 1).trans hn)
  by_contra hnot; push Not at hnot
  linarith [converse_competitive_ratio_ge hn1 ha hIcc fun y ↦ (hnot y).le]

end ConverseLimit

end Papers.arxiv_2402_17720
