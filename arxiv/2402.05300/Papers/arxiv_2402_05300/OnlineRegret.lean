module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2402_05300.OnlineSetting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Online UCB Algorithm and Regret Analysis

Fixed-horizon constant-parameter $(\beta(T), \delta(T))$ UCB regret analysis (pull-table
model) accompanying Section II (`main.tex:145-413`) of Mevan Wijewardena and Michael J. Neely,
*Multi-Player Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`),
under standard Lean axioms. See `OnlineAnytime` and `OnlineAnytimeRates` for the horizon-free
(anytime) Algorithm 1, Lemma 2, and Theorem 1(a)–(b).

## Main declarations

- Utility factorization: `integral_realizedUtility_eq_expectedUtility_of_condIndep`,
  `sum_integral_worstCaseUtility_le_onlineUtility`.
- Reward table & fixed-horizon UCB: `sum_pull_mul_eq_sum_range_pullCount`,
  `empiricalMean_eq_empiricalMeanFromTable`, `ucbEstimateVec`, `ucbStep`, `IsUCBTrajectory`.
- Regret decomposition & general bound: `norm_sub_sq_le_of_mem_hypersimplex`,
  `sum_mul_inv_sqrt_max_pullCount_le`, `sum_mul_ucbBonus_le`, `sum_sqrt_nat_le_sqrt_mul`,
  `sum_sqrt_nat_le_mul_sqrt`, `ucbEstimate_mem_Icc_of_mem_goodEvent`,
  `norm_expectedUtilityGrad_ucb_sq_le`,
  `two_mul_sum_maximinUtility_sub_worstCaseUtility_le_on_goodEvent`,
  `worstCaseUtility_nonneg_of_mem_hypersimplex`, `worstCaseUtility_le_mul_of_mem_hypersimplex`,
  `maximinUtility_le_mul`, `worstCaseRegret_le_of_ucbTrajectory`.
- Tuned UCB regret, ergodic bound & witness: `ucbConfidenceDelta`, `ucbGradBoundD`,
  `ucbStepSizeBeta`, `worstCaseRegret_ucb_le`, `maximinUtility_sub_integral_ergodicAvg_le`,
  `maximinUtility_sub_integral_ergodicAvg_ucb_le`, `threeResource_twoPlayer_online_ucb_witness`.

## Source correspondence

- Shared utility factorization, pull-table identities, and `ucbStep` used by `OnlineAnytime`.
- Fixed-horizon constant-$(\beta(T), \delta(T))$ variant of Theorem 1; full anytime Theorem
  1(a)–(b) (`main.tex:301-413`)
  is formalized in `OnlineAnytime` and `OnlineAnytimeRates`.

## Source notes

None.
-/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2402_05300

/-! ### Online Conditional-Independence Utility Identities -/

private theorem int_nn_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (B : ℝ) (hnn : ∀ ω, 0 ≤ f ω)
    (hle : ∀ ω, f ω ≤ B) : Integrable f μ := Integrable.of_bound hf B <|
  Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hle ω

private theorem aesm_condExp_coord {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    {mH : ℕ → MeasurableSpace Ω} {n T : ℕ} (hmH : ∀ t < T, mH t ≤ m0) {α : ℕ → Ω → Fin n → ℕ}
    {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hp_cond : ∀ t < T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k) {t : ℕ} (ht : t < T)
    (k : Fin n) : AEStronglyMeasurable (fun ω ↦ p t ω k) μ :=
  ((stronglyMeasurable_condExp (m := mH t) (μ := μ)).mono (hmH t ht)).aestronglyMeasurable.congr
    (hp_cond t ht k)

private theorem int_worstCase {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m r : ℕ} (E : Fin n → ℝ) {p : Ω → EuclideanSpace ℝ (Fin n)}
    (hp : ∀ k, AEStronglyMeasurable (fun ω ↦ p ω k) μ) (hmem : ∀ ω, p ω ∈ hypersimplex n (r : ℝ)) :
    Integrable (fun ω ↦ worstCaseUtility m r E (p ω)) μ := by
  have hp_ae : AEStronglyMeasurable p μ := by
    rw [show p = fun ω ↦ ∑ k : Fin n, p ω k • EuclideanSpace.single k (1 : ℝ) by
      ext ω k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hp k).smul_const _
  obtain ⟨B, hB⟩ := (isCompact_hypersimplex n (r : ℝ)).exists_bound_of_continuousOn
    (continuous_worstCaseUtility n m r E).continuousOn
  exact Integrable.of_bound ((continuous_worstCaseUtility n m r E).comp_aestronglyMeasurable
    hp_ae) B (Filter.Eventually.of_forall fun ω ↦ hB _ (hmem ω))

private theorem int_expCoord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {r : ℝ} (E : Fin n → ℝ) {p : Ω → EuclideanSpace ℝ (Fin n)}
    {X : Ω → Fin n → ℕ} (hp : ∀ k, AEStronglyMeasurable (fun ω ↦ p ω k) μ)
    (hp_mem : ∀ ω, p ω ∈ hypersimplex n r) (hX : ∀ k, Measurable (fun ω ↦ X ω k)) (k : Fin n) :
    Integrable (fun ω ↦ E k * p ω k / (1 + (X ω k : ℝ))) μ := by
  have hX_inv : AEStronglyMeasurable (fun ω ↦ (1 + (X ω k : ℝ))⁻¹) μ := ((measurable_const.add
    ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hX k))).inv).aestronglyMeasurable
  rw [show (fun ω ↦ E k * p ω k / (1 + (X ω k : ℝ))) =
    fun ω ↦ E k * (p ω k * (1 + (X ω k : ℝ))⁻¹) by ext ω; ring]
  refine (int_nn_le ((hp k).mul hX_inv) 1 (fun ω ↦ mul_nonneg ((hp_mem ω).1 k).1 (by positivity))
    fun ω ↦ ?_).const_mul (E k)
  have hX_nn : (0 : ℝ) ≤ (X ω k : ℝ) := Nat.cast_nonneg _
  have hle : (1 + (X ω k : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  simp only [Pi.mul_apply]; nlinarith [((hp_mem ω).1 k).1, ((hp_mem ω).1 k).2,
    show (0 : ℝ) ≤ (1 + (X ω k : ℝ))⁻¹ by positivity]

/-- Single-slot online utility factorization under history-conditional independence:
$\mathbb{E}[\sum_k W_k \mathbbm{1}_{\alpha_k = 1}/(1+X_k)] = \mathbb{E}[f(p, X)]$. -/
theorem integral_realizedUtility_eq_expectedUtility_of_condIndep {Ω : Type*}
    {mH : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hmH : mH ≤ m0) {n M : ℕ} {r : ℝ} {W : Ω → Fin n → ℝ}
    {α X : Ω → Fin n → ℕ} {E : Fin n → ℝ} {p : Ω → EuclideanSpace ℝ (Fin n)}
    (hX_le : ∀ ω k, X ω k ≤ M) (hW_int : ∀ k, Integrable (fun ω ↦ W ω k) μ)
    (hE : ∀ k, (∫ ω, W ω k ∂μ) = E k) (hW_indep : ∀ k, IndepFun (fun ω ↦ W ω k)
      (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) μ)
    (hα_meas : ∀ k, Measurable (fun ω ↦ α ω k)) (hX_meas : ∀ k, Measurable (fun ω ↦ X ω k))
    (h_condIndep : ∀ k, CondIndepFun mH hmH (fun ω ↦ α ω k) (fun ω ↦ X ω k) μ)
    (hp_meas : ∀ k, AEStronglyMeasurable[mH] (fun ω ↦ p ω k) μ)
    (hp_mem : ∀ ω, p ω ∈ hypersimplex n r)
    (hp_cond : ∀ k, μ[fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0 | mH] =ᵐ[μ] fun ω ↦ p ω k) :
    (∫ ω, realizedUtility (W ω) (α ω) (X ω) ∂μ) = ∫ ω, expectedUtility E (p ω) (X ω) ∂μ := by
  have hg_int : ∀ k, Integrable (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) /
      (1 + (X ω k : ℝ))) μ := fun k ↦ int_nn_le (((Measurable.ite ((hα_meas k)
      (measurableSet_singleton 1)) measurable_const measurable_const).div (measurable_const.add
      ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hX_meas k)))).aestronglyMeasurable)
      1 (fun _ ↦ div_nonneg (by split_ifs <;> norm_num) (by positivity)) fun ω ↦ (div_le_self
      (by split_ifs <;> norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (X ω k)])).trans
      (by split_ifs <;> norm_num)
  simp_rw [realizedUtility_def, expectedUtility_def]
  rw [integral_finsetSum _ (fun k _ ↦ by
      rw [show (fun ω ↦ W ω k * (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) =
        fun ω ↦ W ω k * ((if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) by ext ω; ring]
      exact (hW_indep k).integrable_mul (hW_int k) (hg_int k)),
    integral_finsetSum _ (fun k _ ↦ int_expCoord E (fun k ↦ (hp_meas k).mono hmH) hp_mem hX_meas k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun ω ↦ W ω k * (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) =
      fun ω ↦ W ω k * ((if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) by ext ω; ring,
    (hW_indep k).integral_fun_mul_eq_mul_integral (hW_int k).aestronglyMeasurable
      (hg_int k).aestronglyMeasurable, hE k, show (fun ω ↦ E k * p ω k / (1 + (X ω k : ℝ))) =
      fun ω ↦ E k * (p ω k / (1 + (X ω k : ℝ))) by ext ω; ring, integral_const_mul]
  congr 1
  have hinv_sum : ∀ x ≤ M, (1 + (x : ℝ))⁻¹ = ∑ v ∈ Finset.range (M + 1),
      (1 + (v : ℝ))⁻¹ * (if x = v then (1 : ℝ) else 0) := fun x hx ↦ by
    rw [Finset.sum_eq_single x (fun _ _ hv ↦ by simp [Ne.symm hv])
      (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))).elim)]; simp
  have hpX_ind : ∀ v, Integrable (fun ω ↦
      p ω k * ((fun ω' ↦ X ω' k) ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω) μ := fun v ↦
    int_nn_le (((hp_meas k).mono hmH).mul ((integrable_const (1 : ℝ)).indicator
        ((hX_meas k) (measurableSet_singleton v))).aestronglyMeasurable) 1
      (fun ω ↦ by by_cases h : X ω k = v <;> simp [h, ((hp_mem ω).1 k).1])
      (fun ω ↦ by by_cases h : X ω k = v <;> simp [h, ((hp_mem ω).1 k).2])
  rw [show (fun ω ↦ (if α ω k = 1 then (1 : ℝ) else 0) / (1 + (X ω k : ℝ))) = fun ω ↦
      ∑ v ∈ Finset.range (M + 1), (1 + (v : ℝ))⁻¹ * ((((fun ω' ↦ α ω' k) ⁻¹' {1}) ∩
        ((fun ω' ↦ X ω' k) ⁻¹' {v})).indicator (fun _ ↦ (1 : ℝ)) ω) from by
      ext ω; rw [div_eq_mul_inv, hinv_sum _ (hX_le ω k), Finset.mul_sum]; exact
        Finset.sum_congr rfl fun v _ ↦ by by_cases h1 : α ω k = 1 <;> by_cases h2 : X ω k = v <;>
          simp [h1, h2],
    show (fun ω ↦ p ω k / (1 + (X ω k : ℝ))) = fun ω ↦ ∑ v ∈ Finset.range (M + 1),
      (1 + (v : ℝ))⁻¹ * (p ω k * ((fun ω' ↦ X ω' k) ⁻¹' {v}).indicator (fun _ ↦ (1 : ℝ)) ω) from
      by ext ω; rw [div_eq_mul_inv, hinv_sum _ (hX_le ω k), Finset.mul_sum]; exact
        Finset.sum_congr rfl fun v _ ↦ by by_cases h2 : X ω k = v <;> simp [h2, mul_comm],
    integral_finsetSum (Finset.range (M + 1)) fun v _ ↦ ((integrable_const (1 : ℝ)).indicator
      (((hα_meas k) (measurableSet_singleton 1)).inter
        ((hX_meas k) (measurableSet_singleton v)))).const_mul _,
    integral_finsetSum (Finset.range (M + 1)) fun v _ ↦ (hpX_ind v).const_mul _]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [integral_const_mul, integral_const_mul]; congr 1
  have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul (hα_meas k) (hX_meas k)).mp
    (h_condIndep k) {1} {v} (measurableSet_singleton 1) (measurableSet_singleton v)
  have hp_ae : (μ⟦(fun ω ↦ α ω k) ⁻¹' {1} | mH⟧) =ᵐ[μ] fun ω ↦ p ω k := by
    change μ[((fun ω ↦ α ω k) ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[μ] fun ω ↦ p ω k
    rw [show ((fun ω ↦ α ω k) ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ if α ω k = 1 then (1 : ℝ) else 0 by ext ω; by_cases h : α ω k = 1 <;> simp [h]]
    exact hp_cond k
  have hpull := condExp_mul_of_aestronglyMeasurable_left (hp_meas k) (hpX_ind v)
    ((integrable_const (1 : ℝ)).indicator ((hX_meas k) (measurableSet_singleton v)))
  exact ((integral_condExp hmH).symm.trans (integral_congr_ae (by
    filter_upwards [hci, hp_ae, hpull] with ω h1 h2 h3; rw [h1, h2]; exact h3.symm))).trans
    (integral_condExp hmH)

/-- Cumulative worst-case expected utility lower bound across $T$ slots under aggregate opponent
load $X_t = \sum_{i=1}^{m-1} \alpha^{\mathrm{opp}}_{t,i}$. -/
theorem sum_integral_worstCaseUtility_le_onlineUtility {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω}
    {n m r T : ℕ} (hm : 2 ≤ m) (hmH : ∀ t < T, mH t ≤ m0) {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {αOpp : ℕ → Ω → Fin (m - 1) → Fin n → ℕ} {E : Fin n → ℝ}
    {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hOpp : ∀ t < T, ∀ ω i, αOpp t ω i ∈ actionSet n 1 r)
    (hW_int : ∀ t < T, ∀ k, Integrable (fun ω ↦ W t ω k) μ)
    (hE : ∀ t < T, ∀ k, (∫ ω, W t ω k ∂μ) = E k) (hW_indep : ∀ t < T, ∀ k,
      IndepFun (fun ω ↦ W t ω k) (fun ω ↦ (if α t ω k = 1 then (1 : ℝ) else 0) /
        (1 + ((∑ i : Fin (m - 1), αOpp t ω i) k : ℝ))) μ)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hX_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ (∑ i : Fin (m - 1), αOpp t ω i) k))
    (h_condIndep : ∀ t (ht : t < T), ∀ k, CondIndepFun (mH t) (hmH t ht) (fun ω ↦ α t ω k)
      (fun ω ↦ (∑ i : Fin (m - 1), αOpp t ω i) k) μ)
    (hp_meas : ∀ t < T, ∀ k, AEStronglyMeasurable[mH t] (fun ω ↦ p t ω k) μ)
    (hp_mem : ∀ t < T, ∀ ω, p t ω ∈ hypersimplex n (r : ℝ))
    (hp_cond : ∀ t < T, ∀ k,
      μ[fun ω ↦ if α t ω k = 1 then (1 : ℝ) else 0 | mH t] =ᵐ[μ] fun ω ↦ p t ω k) :
    (∑ t ∈ Finset.range T, ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) ≤ ∑ t ∈ Finset.range T,
      ∫ ω, realizedUtility (W t ω) (α t ω) (∑ i : Fin (m - 1), αOpp t ω i) ∂μ := by
  have hX_mem : ∀ t < T, ∀ ω, (∑ i : Fin (m - 1), αOpp t ω i) ∈ actionSet n (m - 1) r := fun t ht
    ω ↦ by rw [← sumActionSet_eq_actionSet (by omega)]; exact ⟨αOpp t ω, hOpp t ht ω, rfl⟩
  rw [sum_integral_onlineUtility_eq (E := E) (p := p) fun t ht ↦
    integral_realizedUtility_eq_expectedUtility_of_condIndep (M := m - 1) (hmH t ht)
      (fun ω k ↦ (hX_mem t ht ω).1 k) (hW_int t ht) (hE t ht) (hW_indep t ht) (hα_meas t ht)
      (hX_meas t ht) (h_condIndep t ht) (hp_meas t ht) (hp_mem t ht) (hp_cond t ht)]
  refine Finset.sum_le_sum fun t ht ↦ ?_; have ht_lt := Finset.mem_range.mp ht
  refine integral_mono (int_worstCase E (fun k ↦ (hp_meas t ht_lt k).mono (hmH t ht_lt))
    (hp_mem t ht_lt)) ?_ (fun ω ↦ worstCaseUtility_le_expectedUtility E (p t ω)
      (hX_mem t ht_lt ω))
  simp only [expectedUtility_def]; exact integrable_finsetSum Finset.univ fun k _ ↦
    int_expCoord E (fun j ↦ (hp_meas t ht_lt j).mono (hmH t ht_lt)) (hp_mem t ht_lt)
      (hX_meas t ht_lt) k

/-! ### Reward-Table Representation and Online UCB($\beta, \delta$) Trajectory -/

/-- Partial-sum equivalence between time-indexed reward feedback and pull-indexed reward-table
entries along any binary selection sequence. -/
theorem sum_pull_mul_eq_sum_range_pullCount {n : ℕ} {α : ℕ → Fin n → ℕ} {W : ℕ → Fin n → ℝ}
    {Wtilde : ℕ → ℝ} {t : ℕ} {k : Fin n} (hα : ∀ τ < t, α τ k ≤ 1)
    (hW : ∀ τ < t, α τ k = 1 → W τ k = Wtilde (pullCount α τ k)) :
    (∑ τ ∈ Finset.range t, (α τ k : ℝ) * W τ k) =
      ∑ j ∈ Finset.range (pullCount α t k), Wtilde j := by
  induction t with | zero => simp | succ t ih =>
    rw [Finset.sum_range_succ, ih (fun τ hτ ↦ hα τ (Nat.lt_succ_of_lt hτ))
      (fun τ hτ ↦ hW τ (Nat.lt_succ_of_lt hτ))]
    rcases (by have := hα t (Nat.lt_succ_self t); omega : α t k = 0 ∨ α t k = 1) with h0 | h1
    · simp [pullCount_succ, h0]
    · rw [pullCount_succ, h1, Finset.sum_range_succ, Nat.cast_one, one_mul,
        hW t (Nat.lt_succ_self t) h1]

/-- Equivalence between time-indexed empirical mean $\bar{E}_k[t]$ and pull-table average. -/
theorem empiricalMean_eq_empiricalMeanFromTable {n : ℕ} {α : ℕ → Fin n → ℕ} {W : ℕ → Fin n → ℝ}
    {Wtilde : ℕ → ℝ} {t : ℕ} {k : Fin n} (hα : ∀ τ < t, α τ k ≤ 1)
    (hW : ∀ τ < t, α τ k = 1 → W τ k = Wtilde (pullCount α τ k)) :
    empiricalMean α W t k = empiricalMeanFromTable (pullCount α t k) Wtilde := by
  rw [empiricalMean_def, empiricalMeanFromTable_def, sum_pull_mul_eq_sum_range_pullCount hα hW]

/-- Vector of upper confidence bound reward estimates $\tilde{E}[t] \in \mathbb{R}^n$ at slot $t$.
-/
noncomputable def ucbEstimateVec {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ) (T : ℕ) (δ : ℝ)
    (t : ℕ) : Fin n → ℝ := fun k ↦ ucbEstimate (empiricalMean α W t k) T δ (pullCount α t k)
theorem ucbEstimateVec_def {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ) (T : ℕ) (δ : ℝ)
    (t : ℕ) : ucbEstimateVec α W T δ t =
      fun k ↦ ucbEstimate (empiricalMean α W t k) T δ (pullCount α t k) := rfl
@[simp, grind =] theorem ucbEstimateVec_apply {n : ℕ} (α : ℕ → Fin n → ℕ) (W : ℕ → Fin n → ℝ)
    (T : ℕ) (δ : ℝ) (t : ℕ) (k : Fin n) : ucbEstimateVec α W T δ t k =
      ucbEstimate (empiricalMean α W t k) T δ (pullCount α t k) := rfl
theorem ucbEstimateVec_eq_fromTable {n r : ℕ} {α : ℕ → Fin n → ℕ} {W : ℕ → Fin n → ℝ}
    {Wtilde : Fin n → ℕ → ℝ} {T t : ℕ} {δ : ℝ} (hα : ∀ τ < t, α τ ∈ actionSet n 1 r)
    (hW : ∀ τ < t, ∀ k, α τ k = 1 → W τ k = Wtilde k (pullCount α τ k)) (k : Fin n) :
    ucbEstimateVec α W T δ t k = ucbEstimate (empiricalMeanFromTable (pullCount α t k) (Wtilde k))
      T δ (pullCount α t k) := by
  rw [ucbEstimateVec_apply, empiricalMean_eq_empiricalMeanFromTable (fun τ hτ ↦ (hα τ hτ).1 k)
    (fun τ hτ ↦ hW τ hτ k)]

/-- Projected subgradient update $\Pi_{\mathcal{I}}(p + \beta \nabla_p f_t(p, x))$ of the online
UCB($\beta, \delta$) algorithm using the UCB reward estimate vector $\tilde{E}$. -/
noncomputable def ucbStep {n : ℕ} (r β : ℝ) (Etilde : Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  oneSlotStep r Etilde β p x
theorem ucbStep_def {n : ℕ} (r β : ℝ) (Etilde : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℕ) : ucbStep r β Etilde p x = oneSlotStep r Etilde β p x := rfl
theorem ucbStep_mem_hypersimplex {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (β : ℝ)
    (Etilde : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℕ) :
    ucbStep (r : ℝ) β Etilde p x ∈ hypersimplex n (r : ℝ) :=
  oneSlotStep_mem_hypersimplex hn hr Etilde β p x

/-- Sample-path specification of an online UCB($\beta, \delta$) execution over horizon $T$. -/
def IsUCBTrajectory {n : ℕ} {Ω : Type*} (m r T : ℕ) (β : ℝ) (Etilde : ℕ → Ω → Fin n → ℝ)
    (p : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (x α : ℕ → Ω → Fin n → ℕ) : Prop :=
  (∀ ω, p 0 ω = uniformStrategy n (r : ℝ)) ∧ (∀ t < T, ∀ ω, x t ω ∈ actionSet n (m - 1) r) ∧
  (∀ t < T, ∀ ω, ∀ y ∈ actionSet n (m - 1) r,
    ucbUtility (Etilde t ω) (p t ω) (x t ω) ≤ ucbUtility (Etilde t ω) (p t ω) y) ∧
  (∀ t < T, ∀ ω, α t ω ∈ actionSet n 1 r) ∧
  (∀ t < T, ∀ ω, p (t + 1) ω = ucbStep (r : ℝ) β (Etilde t ω) (p t ω) (x t ω))
@[simp, grind =] theorem isUCBTrajectory_iff {n : ℕ} {Ω : Type*} {m r T : ℕ} {β : ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ} : IsUCBTrajectory m r T β Etilde p x α ↔
      (∀ ω, p 0 ω = uniformStrategy n (r : ℝ)) ∧ (∀ t < T, ∀ ω, x t ω ∈ actionSet n (m - 1) r) ∧
      (∀ t < T, ∀ ω, ∀ y ∈ actionSet n (m - 1) r,
        ucbUtility (Etilde t ω) (p t ω) (x t ω) ≤ ucbUtility (Etilde t ω) (p t ω) y) ∧
      (∀ t < T, ∀ ω, α t ω ∈ actionSet n 1 r) ∧
      (∀ t < T, ∀ ω, p (t + 1) ω = ucbStep (r : ℝ) β (Etilde t ω) (p t ω) (x t ω)) := Iff.rfl

theorem IsUCBTrajectory.mem_hypersimplex {n m r T : ℕ} {Ω : Type*} {β : ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsUCBTrajectory m r T β Etilde p x α) (hn : 0 < n) (hr : r ≤ n) {t : ℕ}
    (ht : t ≤ T) (ω : Ω) : p t ω ∈ hypersimplex n (r : ℝ) := by
  induction t with
  | zero => rw [hTraj.1 ω]; exact uniformStrategy_mem_hypersimplex hn hr
  | succ t _ =>
    rw [hTraj.2.2.2.2 t (Nat.lt_of_succ_le ht) ω]; exact ucbStep_mem_hypersimplex hn hr β _ _ _

theorem IsUCBTrajectory.pullCount_le {n m r T : ℕ} {Ω : Type*} {β : ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsUCBTrajectory m r T β Etilde p x α) {t : ℕ} (ht : t ≤ T) (ω : Ω) (k : Fin n) :
    pullCount (fun τ ↦ α τ ω) t k ≤ T :=
  (pullCount_le_of_mem_actionSet (fun τ hτ ↦ hTraj.2.2.2.1 τ (lt_of_lt_of_le hτ ht) ω) k).trans ht

theorem IsUCBTrajectory.sum_pullCount_eq {n m r T : ℕ} {Ω : Type*} {β : ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hTraj : IsUCBTrajectory m r T β Etilde p x α) (ω : Ω) :
    ∑ k : Fin n, pullCount (fun τ ↦ α τ ω) T k = T * r :=
  sum_pullCount_eq_of_mem_actionSet fun τ hτ ↦ hTraj.2.2.2.1 τ hτ ω

/-! ### Deterministic and Probabilistic Regret Decomposition Lemmas -/

/-- Squared Euclidean diameter bound on the $(n, r)$-hypersimplex: $\|p - q\|^2 \le n$. -/
theorem norm_sub_sq_le_of_mem_hypersimplex {n : ℕ} {r : ℝ} {p q : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n r) (hq : q ∈ hypersimplex n r) : ‖p - q‖ ^ 2 ≤ (n : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]; refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦
    by simp only [PiLp.sub_apply]; nlinarith [hp.1 k, hq.1 k]).trans_eq (by simp)

private noncomputable def pullBonusAux : ℕ → ℝ
  | 0 => 0 | 1 => 1 | m + 2 => 2 * √((m + 1 : ℕ) : ℝ)

private theorem pullBonusAux_step :
    ∀ L, pullBonusAux L + 1 / √((max 1 L : ℕ) : ℝ) ≤ pullBonusAux (L + 1)
  | 0 => by simp [pullBonusAux] | 1 => by simp [pullBonusAux]; norm_num
  | m + 2 => by
    have hmax : max 1 (m + 2) = m + 2 := by omega
    simp only [pullBonusAux, hmax]; set x : ℝ := ((m + 2 : ℕ) : ℝ)
    have hx_pos : 0 < x := by simp only [x]; positivity
    have hge2 : (2 : ℝ) ≤ x := by simp only [x]; exact_mod_cast (show 2 ≤ m + 2 by omega)
    rw [show ((m + 1 : ℕ) : ℝ) = x - 1 by simp only [x]; push_cast; ring, ← le_sub_iff_add_le',
      div_le_iff₀ (Real.sqrt_pos.mpr hx_pos), show (2 * √x - 2 * √(x - 1)) * √x = 2 * x -
        2 * √(x * (x - 1)) by rw [sub_mul, mul_assoc, Real.mul_self_sqrt hx_pos.le, mul_assoc,
          ← Real.sqrt_mul (by linarith), mul_comm (x - 1) x]]
    have hsq : (2 * √(x * (x - 1))) ^ 2 ≤ (2 * x - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
    linarith [le_of_sq_le_sq hsq (by linarith)]

/-- Deterministic telescoping bound $\sum_{t=0}^{T-1} \frac{\alpha_k[t]}{\sqrt{\max(1, n_k[t])}}
\le 2 \sqrt{n_k[T]}$. -/
theorem sum_mul_inv_sqrt_max_pullCount_le {n : ℕ} {α : ℕ → Fin n → ℕ} {T : ℕ} {k : Fin n}
    (hα : ∀ t < T, α t k ≤ 1) : (∑ t ∈ Finset.range T,
      (α t k : ℝ) * (1 / √((max 1 (pullCount α t k) : ℕ) : ℝ))) ≤ 2 * √(pullCount α T k : ℝ) := by
  have hle : ∀ L, pullBonusAux L ≤ 2 * √(L : ℝ) := fun L ↦ by
    cases L with | zero => simp [pullBonusAux] | succ m => cases m with
      | zero => simp [pullBonusAux] | succ m => simp only [pullBonusAux]; gcongr; omega
  suffices haux : (∑ t ∈ Finset.range T, (α t k : ℝ) *
      (1 / √((max 1 (pullCount α t k) : ℕ) : ℝ))) ≤ pullBonusAux (pullCount α T k) from
    haux.trans (hle (pullCount α T k))
  induction T with | zero => simp [pullBonusAux] | succ T ih =>
    rw [Finset.sum_range_succ]; have ih' := ih fun t ht ↦ hα t (Nat.lt_succ_of_lt ht)
    rcases (by have := hα T (Nat.lt_succ_self T); omega : α T k = 0 ∨ α T k = 1) with h0 | h1
    · simpa [pullCount_succ, h0] using ih'
    · rw [pullCount_succ, h1, Nat.cast_one, one_mul]
      linarith [ih', pullBonusAux_step (pullCount α T k)]

/-- Deterministic telescoping bound on cumulative UCB bonuses collected on resource $k$. -/
theorem sum_mul_ucbBonus_le {n : ℕ} {α : ℕ → Fin n → ℕ} {T : ℕ} (δ : ℝ) {k : Fin n}
    (hα : ∀ t < T, α t k ≤ 1) :
    (∑ t ∈ Finset.range T, (α t k : ℝ) * ucbBonus T δ (pullCount α t k)) ≤
      2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) * √(pullCount α T k : ℝ) := by
  let L : ℝ := 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)
  have hbonus_eq : ∀ N : ℕ, ucbBonus T δ N = √L * (1 / √((max 1 N : ℕ) : ℝ)) := fun N ↦ by
    rw [ucbBonus_def]; by_cases hL : 0 ≤ L
    · rw [Real.sqrt_div hL, div_eq_mul_one_div]
    · push Not at hL; have hden : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hL.le hden.le),
        Real.sqrt_eq_zero_of_nonpos hL.le, zero_mul]
  rw [show (∑ t ∈ Finset.range T, (α t k : ℝ) * ucbBonus T δ (pullCount α t k)) = √L *
      ∑ t ∈ Finset.range T, (α t k : ℝ) * (1 / √((max 1 (pullCount α t k) : ℕ) : ℝ)) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hbonus_eq]; ring]
  exact (mul_le_mul_of_nonneg_left (sum_mul_inv_sqrt_max_pullCount_le hα)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Cauchy–Schwarz upper bound $\sum_{k=1}^n \sqrt{a_k} \le \sqrt{n} \sqrt{r T}$. -/
theorem sum_sqrt_nat_le_sqrt_mul {n r T : ℕ} {a : Fin n → ℕ} (hsum : ∑ k : Fin n, a k = T * r) :
    (∑ k : Fin n, √(a k : ℝ)) ≤ √(n : ℝ) * √((r : ℝ) * (T : ℝ)) := by
  calc ∑ k : Fin n, √(a k : ℝ) = ∑ k : Fin n, (1 : ℝ) * √(a k : ℝ) := by simp
    _ ≤ √(∑ _k : Fin n, (1 : ℝ) ^ 2) * √(∑ k : Fin n, (√(a k : ℝ)) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = √(n : ℝ) * √((r : ℝ) * (T : ℝ)) := by
        congr 1; · simp
        rw [Finset.sum_congr rfl (fun k _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)), ← Nat.cast_sum,
          hsum]; push_cast; ring_nf

/-- Dimension-linear square-root sum bound $\sum_{k=1}^n \sqrt{a_k} \le n \sqrt{r T}$. -/
theorem sum_sqrt_nat_le_mul_sqrt {n r T : ℕ} {a : Fin n → ℕ} (hsum : ∑ k : Fin n, a k = T * r) :
    (∑ k : Fin n, √(a k : ℝ)) ≤ (n : ℝ) * √((r : ℝ) * (T : ℝ)) := by
  have hn_sqrt : √(n : ℝ) ≤ (n : ℝ) := by
    cases n with | zero => simp | succ m =>
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  exact (sum_sqrt_nat_le_sqrt_mul hsum).trans
    (mul_le_mul_of_nonneg_right hn_sqrt (Real.sqrt_nonneg _))

/-- On the good event $A$, every UCB reward estimate $\tilde{E}_k[t]$ ($t < T$) lies in $[0, D]$
where $D = C + 2 \sqrt{2 \log(T(T+1)/\delta)}$. -/
theorem ucbEstimate_mem_Icc_of_mem_goodEvent {n T : ℕ} {Ω : Type*} {δ C : ℝ} {E : Fin n → ℝ}
    {Etilde : ℕ → Fin n → Ω → ℝ} {N : ℕ → Fin n → Ω → ℕ} {ω : Ω} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hω : ω ∈ goodEvent T δ E Etilde N) {t : ℕ} (ht : t < T) (k : Fin n) :
    Etilde t k ω ∈ Set.Icc 0 (C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))) := by
  obtain ⟨hlo, hhi⟩ := hω t ht k
  have hbonus_le := (ucbBonus_le_ucbBonus_zero T δ (N t k ω)).trans_eq (ucbBonus_zero T δ)
  exact ⟨(hE k).1.trans hlo, by linarith [(hE k).2]⟩

/-- Squared Euclidean norm bound $\|\nabla_p f_t(p[t], x[t])\|^2 \le n D^2$ on the good event. -/
theorem norm_expectedUtilityGrad_ucb_sq_le {n T : ℕ} {Ω : Type*} {δ C D : ℝ} {E : Fin n → ℝ}
    {Etilde : ℕ → Fin n → Ω → ℝ} {N : ℕ → Fin n → Ω → ℕ} {ω : Ω} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hD : C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) ≤ D)
    (hω : ω ∈ goodEvent T δ E Etilde N) {t : ℕ} (ht : t < T) (x : Fin n → ℕ) :
    ‖expectedUtilityGrad (fun k ↦ Etilde t k ω) x‖ ^ 2 ≤ (n : ℝ) * D ^ 2 := by
  refine (norm_expectedUtilityGrad_sq_le (fun k ↦ Etilde t k ω) x).trans
    ((Finset.sum_le_sum (g := fun _ ↦ D ^ 2) fun k _ ↦ ?_).trans_eq (by simp))
  have hmem := ucbEstimate_mem_Icc_of_mem_goodEvent hE hω ht k
  have hle : Etilde t k ω ≤ D := hmem.2.trans hD; nlinarith [hmem.1]

/-- Pathwise cumulative regret inequality on the good event $A$ along any UCB($\beta, \delta$)
trajectory. -/
theorem two_mul_sum_maximinUtility_sub_worstCaseUtility_le_on_goodEvent
    {n m r T : ℕ} {Ω : Type*} {β δ C D : ℝ} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n)
    (hβ : 0 ≤ β) {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hD : C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) ≤ D)
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ} {N : ℕ → Fin n → Ω → ℕ}
    (hTraj : IsUCBTrajectory m r T β Etilde p x α)
    {ω : Ω} (hω : ω ∈ goodEvent T δ E (fun t k ω' ↦ Etilde t ω' k) N) :
    2 * β * ∑ t ∈ Finset.range T, (maximinUtility m r E - worstCaseUtility m r E (p t ω)) ≤
      (n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 +
        4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) := by
  have hn := lt_of_lt_of_le hr_pos hr_le
  obtain ⟨pStar, hpStar, _, hpStar_opt⟩ := exists_isMaxOn_worstCaseUtility hn hr_le E
  have htele : ∀ K ≤ T, 2 * β * ∑ t ∈ Finset.range K, (expectedUtility (Etilde t ω) pStar
      (x t ω) - expectedUtility (Etilde t ω) (p t ω) (x t ω)) ≤ ‖p 0 ω - pStar‖ ^ 2 -
      ‖p K ω - pStar‖ ^ 2 + ∑ t ∈ Finset.range K, β ^ 2 * (∑ k : Fin n, (Etilde t ω k) ^ 2) :=
    fun K hK ↦ by induction K with | zero => simp | succ K ih =>
      have hT_step := norm_oneSlotStep_sub_sq_le (Etilde K ω) β (p K ω) (x K ω) hpStar
      rw [← ucbStep_def, ← hTraj.2.2.2.2 K hK ω] at hT_step
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [ih (Nat.le_of_succ_le hK)]
  have hdiam := norm_sub_sq_le_of_mem_hypersimplex
    (hTraj.mem_hypersimplex hn hr_le (Nat.zero_le T) ω) hpStar
  have hgrad_sum : ∑ t ∈ Finset.range T, β ^ 2 * (∑ k : Fin n, (Etilde t ω k) ^ 2) ≤
      (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ β ^ 2 * ((n : ℝ) * D ^ 2)) fun t ht ↦
      mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ ↦ D ^ 2) fun k _ ↦ ?_).trans_eq
        (by simp)) (sq_nonneg β)).trans_eq (by simp; ring)
    have hmem := ucbEstimate_mem_Icc_of_mem_goodEvent hE hω (Finset.mem_range.mp ht) k
    have hle : Etilde t ω k ≤ D := hmem.2.trans hD; nlinarith [hmem.1]
  have hsum_gap : ∑ t ∈ Finset.range T, (maximinUtility m r E - worstCaseUtility m r E (p t ω) -
        2 * ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)) ≤ ∑ t ∈ Finset.range T,
      (expectedUtility (Etilde t ω) pStar (x t ω) -
        expectedUtility (Etilde t ω) (p t ω) (x t ω)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_; have ht_lt := Finset.mem_range.mp ht
    have hsub1 : maximinUtility m r E ≤ expectedUtility (Etilde t ω) pStar (x t ω) := by
      rw [← hpStar_opt]; refine (worstCaseUtility_le_expectedUtility E pStar
        (hTraj.2.1 t ht_lt ω)).trans ?_
      simp only [expectedUtility_def]; exact Finset.sum_le_sum fun k _ ↦
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hω t ht_lt k).1 (hpStar.1 k).1)
          (by positivity)
    let xtilde := minOracleAction m r E (p t ω)
    have hsub2 : expectedUtility (Etilde t ω) (p t ω) (x t ω) ≤
        worstCaseUtility m r E (p t ω) + 2 * ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) := by
      have hmin_t := hTraj.2.2.1 t ht_lt ω xtilde (minOracleAction_mem_actionSet hm hr_le E _)
      rw [ucbUtility_def, ucbUtility_def] at hmin_t; refine hmin_t.trans ?_
      rw [← expectedUtility_minOracleAction hm hr_le E (p t ω), expectedUtility_def,
        expectedUtility_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hpt_nn := ((hTraj.mem_hypersimplex hn hr_le ht_lt.le ω).1 k).1
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show Etilde t ω k ≤ E k + 2 * ucbBonus T δ (N t k ω) by linarith [(hω t ht_lt k).2])
        hpt_nn) (show (0 : ℝ) ≤ 1 + (xtilde k : ℝ) by positivity)
      have h2 : (E k + 2 * ucbBonus T δ (N t k ω)) * p t ω k / (1 + (xtilde k : ℝ)) =
          E k * p t ω k / (1 + (xtilde k : ℝ)) +
            2 * (p t ω k * ucbBonus T δ (N t k ω)) / (1 + (xtilde k : ℝ)) := by ring
      have h1x : (1 : ℝ) ≤ 1 + (xtilde k : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (xtilde k)]
      have hdiv : 2 * (p t ω k * ucbBonus T δ (N t k ω)) / (1 + (xtilde k : ℝ)) ≤
          2 * (p t ω k * ucbBonus T δ (N t k ω)) :=
        div_le_self (mul_nonneg zero_le_two (mul_nonneg hpt_nn (ucbBonus_nonneg T δ (N t k ω)))) h1x
      linarith
    linarith
  have hmul_gap := mul_le_mul_of_nonneg_left hsum_gap (show 0 ≤ 2 * β by positivity)
  have hsplit : 2 * β * ∑ t ∈ Finset.range T, (maximinUtility m r E -
        worstCaseUtility m r E (p t ω) - 2 * ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)) =
      2 * β * ∑ t ∈ Finset.range T, (maximinUtility m r E - worstCaseUtility m r E (p t ω)) -
        4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  linarith [htele T le_rfl, sq_nonneg ‖p T ω - pStar‖]

/-- Nonnegativity of $f^{\mathrm{worst}}(p)$ for $p \in \mathcal{I}$ and $E_k \ge 0$. -/
theorem worstCaseUtility_nonneg_of_mem_hypersimplex {n m r : ℕ} {E : Fin n → ℝ}
    (hE : ∀ k, 0 ≤ E k) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ hypersimplex n (r : ℝ)) :
    0 ≤ worstCaseUtility m r E p := by
  by_cases hne : (actionFinset n (m - 1) r).Nonempty
  · rw [worstCaseUtility_def, dite_eq_left hne, Finset.le_inf'_iff]; intro x _
    rw [expectedUtility_def]
    exact Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg (hE k) (hp.1 k).1) (by positivity)
  · simp [worstCaseUtility_def, hne]

/-- Upper bound $f^{\mathrm{worst}}(p) \le r C$ for $p \in \mathcal{I}$ and $E_k \in [0, C]$. -/
theorem worstCaseUtility_le_mul_of_mem_hypersimplex {n m r : ℕ} (hr : r ≤ n) {C : ℝ}
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypersimplex n (r : ℝ)) : worstCaseUtility m r E p ≤ (r : ℝ) * C := by
  refine (worstCaseUtility_le_expectedUtility E p
    (prefixActionVec_mem_actionSet (q := m - 1) hr)).trans ?_
  rw [expectedUtility_def]; refine (Finset.sum_le_sum (g := fun k ↦ C * p k) fun k _ ↦
    ?_).trans_eq (by rw [← Finset.mul_sum, hp.2, mul_comm])
  have hp_nn := (hp.1 k).1
  exact (div_le_self (mul_nonneg (hE k).1 hp_nn)
    (by linarith [Nat.cast_nonneg (α := ℝ) (prefixActionVec n (m - 1) r k)])).trans
    (mul_le_mul_of_nonneg_right (hE k).2 hp_nn)

/-- Bad-event upper bound $f^{\mathrm{maximin}} \le r C$ when $E_k \in [0, C]$. -/
theorem maximinUtility_le_mul {n m r : ℕ} (hn : 0 < n) (hr : r ≤ n) {C : ℝ} {E : Fin n → ℝ}
    (hE : ∀ k, E k ∈ Set.Icc 0 C) : maximinUtility m r E ≤ (r : ℝ) * C := by
  obtain ⟨pStar, hpStar, _, hpStar_opt⟩ := exists_isMaxOn_worstCaseUtility hn hr E
  rw [← hpStar_opt]; exact worstCaseUtility_le_mul_of_mem_hypersimplex hr hE hpStar

private theorem int_action_bonus {n r T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (δ : ℝ) {α : ℕ → Ω → Fin n → ℕ}
    (hα_mem : ∀ t < T, ∀ ω, α t ω ∈ actionSet n 1 r)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k)) {t : ℕ} (ht : t < T) (k : Fin n) :
    Integrable (fun ω ↦ (α t ω k : ℝ) * ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k)) μ := by
  have hb : Measurable (fun ω ↦ ucbBonus T δ (pullCount (fun τ ↦ α τ ω) t k)) :=
    (measurable_from_nat (f := ucbBonus T δ)).comp (Finset.measurable_sum (Finset.range t)
      fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht.le) k)
  have hf : Measurable (fun ω ↦ (α t ω k : ℝ)) :=
    (measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hα_meas t ht k)
  refine int_nn_le (hf.mul hb).aestronglyMeasurable (ucbBonus T δ 0) (fun _ ↦ mul_nonneg
    (Nat.cast_nonneg _) (ucbBonus_nonneg T δ _)) fun ω ↦ ?_
  have hle1 : (α t ω k : ℝ) ≤ 1 := by exact_mod_cast (hα_mem t ht ω).1 k
  have hnn : (0 : ℝ) ≤ (α t ω k : ℝ) := Nat.cast_nonneg _
  nlinarith [ucbBonus_nonneg T δ (pullCount (fun τ ↦ α τ ω) t k),
    ucbBonus_le_ucbBonus_zero T δ (pullCount (fun τ ↦ α τ ω) t k)]

/-- General-$(\beta, \delta)$ worst-case regret bound for the online UCB($\beta, \delta$)
algorithm. -/
theorem worstCaseRegret_le_of_ucbTrajectory {n m r T : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m)
    (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T) (hmH : ∀ t < T, mH t ≤ m0) {β δ C : ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hC_log : C ≤ √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)))
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
      W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T β
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T δ t) p x α) :
    let D : ℝ := C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))
    worstCaseRegret μ m r T E p ≤
      (n : ℝ) / (2 * β) + ((n : ℝ) * β / 2) * (T : ℝ) * D ^ 2 +
        4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)) +
        2 * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
  intro D; have hn := lt_of_lt_of_le hr_pos hr_le
  let N : ℕ → Fin n → Ω → ℕ := fun t k ω ↦ pullCount (fun τ ↦ α τ ω) t k
  let EtildeTable : ℕ → Fin n → Ω → ℝ := fun t k ω ↦
    ucbEstimate (empiricalMeanFromTable (N t k ω) (fun τ ↦ E k + η k τ ω)) T δ (N t k ω)
  let A : Set Ω := goodEvent T δ E EtildeTable N
  let G : Ω → ℝ := fun ω ↦ 2 * β * ∑ t ∈ Finset.range T,
    (maximinUtility m r E - worstCaseUtility m r E (p t ω))
  have hN_meas : ∀ t < T, ∀ k, Measurable (N t k) := fun t ht k ↦ Finset.measurable_sum
    (Finset.range t) fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht.le) k
  have hp_ae : ∀ t < T, ∀ k, AEStronglyMeasurable (fun ω ↦ p t ω k) μ :=
    fun t ht k ↦ aesm_condExp_coord hmH hp_cond ht k
  have hw_int : ∀ t < T, Integrable (fun ω ↦ worstCaseUtility m r E (p t ω)) μ := fun t ht ↦
    int_worstCase E (hp_ae t ht) (hTraj.mem_hypersimplex hn hr_le ht.le)
  have hG_int : Integrable G μ := (integrable_finsetSum (Finset.range T) fun t ht ↦
    (integrable_const _).sub (hw_int t (Finset.mem_range.mp ht))).const_mul (2 * β)
  have hpB_int : ∀ t < T, ∀ k, Integrable (fun ω ↦ p t ω k * ucbBonus T δ (N t k ω)) μ :=
    fun t ht k ↦ int_nn_le ((hp_ae t ht k).mul ((measurable_from_nat
        (f := ucbBonus T δ)).comp (hN_meas t ht k)).aestronglyMeasurable) (ucbBonus T δ 0)
      (fun ω ↦ mul_nonneg ((hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k).1
        (ucbBonus_nonneg T δ _)) fun ω ↦ by
      have hp_b := (hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k
      nlinarith [ucbBonus_nonneg T δ (N t k ω), ucbBonus_le_ucbBonus_zero T δ (N t k ω),
        hp_b.1, hp_b.2]
  have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)) μ := integrable_finsetSum (Finset.range T)
    fun t ht ↦ integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t (Finset.mem_range.mp ht) k
  have hA_null : NullMeasurableSet A μ := by
    have hEtilde_ae : ∀ t < T, ∀ k, AEMeasurable (EtildeTable t k) μ := fun t ht k ↦ by
      have hMean_eq : (fun ω ↦ empiricalMeanFromTable (N t k ω) (fun τ ↦ E k + η k τ ω)) =
          fun ω ↦ ∑ m₀ ∈ Finset.range (T + 1), ((N t k) ⁻¹' {m₀}).indicator (fun ω' ↦
            (1 / ((max 1 m₀ : ℕ) : ℝ)) * ∑ τ ∈ Finset.range m₀, (E k + η k τ ω')) ω := by
        ext ω; rw [Finset.sum_eq_single (N t k ω) (fun _ _ hm₀ ↦ by simp [Set.indicator_of_notMem,
          Ne.symm hm₀]) (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le
          (hTraj.pullCount_le ht.le ω k)))).elim)]
        simp [empiricalMeanFromTable_def, Set.indicator_of_mem]
      refine AEMeasurable.add ?_ (((measurable_from_nat (f := ucbBonus T δ)).comp
        (hN_meas t ht k)).aemeasurable)
      rw [hMean_eq]; exact Finset.aemeasurable_fun_sum (Finset.range (T + 1)) fun m₀ _ ↦
        ((Finset.aemeasurable_fun_sum (Finset.range m₀) fun τ _ ↦
          aemeasurable_const.add (h_subG k τ).aemeasurable).const_mul _).indicator
          ((hN_meas t ht k) (measurableSet_singleton m₀))
    rw [show A = ⋂ t : ℕ, ⋂ k : Fin n, if t < T then ({ω | E k ≤ EtildeTable t k ω} ∩
        {ω | EtildeTable t k ω - 2 * ucbBonus T δ (N t k ω) ≤ E k}) else Set.univ by
      ext ω; simp only [A, mem_goodEvent_iff, Set.mem_iInter]
      exact ⟨fun h t k ↦ by split_ifs with ht; exacts [h t ht k, trivial],
        fun h t ht k ↦ by simpa [ht] using h t k⟩]
    refine NullMeasurableSet.iInter fun t ↦ NullMeasurableSet.iInter fun k ↦ ?_
    split_ifs with ht
    · exact ((hEtilde_ae t ht k).nullMeasurable measurableSet_Ici).inter
        (((hEtilde_ae t ht k).sub (((measurable_from_nat (f := fun m₀ ↦ 2 * ucbBonus T δ m₀)).comp
          (hN_meas t ht k)).aemeasurable)).nullMeasurable measurableSet_Iic)
    · exact nullMeasurableSet_univ
  have hgood : (∫ ω in A, G ω ∂μ) ≤ (n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 + 4 * β *
      ∑ t ∈ Finset.range T, ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) ∂μ := by
    have hA_eq : A = goodEvent T δ E
        (fun t k ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T δ t k) N := by
      ext ω; simp only [A, mem_goodEvent_iff]
      exact forall₂_congr fun t ht ↦ forall_congr' fun k ↦ by
        rw [ucbEstimateVec_eq_fromTable (Wtilde := fun k' τ ↦ E k' + η k' τ ω)
          (fun τ hτ ↦ hTraj.2.2.2.1 τ (lt_of_lt_of_le hτ ht.le) ω)
          (fun τ hτ k' ↦ hW_table τ (lt_of_lt_of_le hτ ht.le) ω k') k]
    refine ((setIntegral_mono_on₀ hG_int.integrableOn
      ((integrable_const _).add (hsum_int.const_mul (4 * β))).integrableOn hA_null fun ω hω ↦
      by change ω ∈ A at hω; rw [hA_eq] at hω
         exact two_mul_sum_maximinUtility_sub_worstCaseUtility_le_on_goodEvent hm hr_pos hr_le
           hβ.le hE le_rfl hTraj hω).trans
      (setIntegral_le_integral ((integrable_const _).add (hsum_int.const_mul (4 * β)))
        (Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) :=
          Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun k _ ↦
            mul_nonneg ((hTraj.mem_hypersimplex hn hr_le (Finset.mem_range.mp ht).le ω).1 k).1
              (ucbBonus_nonneg T δ _)
        change 0 ≤ ((n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2) +
          4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω)
        linarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 by
          positivity, mul_nonneg (show 0 ≤ 4 * β by positivity) hnn]))).trans_eq ?_
    change (∫ ω, ((n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2) +
        4 * β * ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k * ucbBonus T δ (N t k ω) ∂μ) = _
    rw [integral_add (integrable_const _) (hsum_int.const_mul (4 * β)), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_finsetSum (Finset.range T) fun t ht ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t (Finset.mem_range.mp ht) k]
    congr 2; refine Finset.sum_congr rfl fun t ht ↦ ?_; have ht_lt := Finset.mem_range.mp ht
    rw [integral_finsetSum Finset.univ fun k _ ↦ hpB_int t ht_lt k, integral_finsetSum Finset.univ
      fun k _ ↦ int_action_bonus δ hTraj.2.2.2.1 hα_meas ht_lt k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb_mH : Measurable[mH t] (fun ω ↦ ucbBonus T δ (N t k ω)) :=
      (measurable_from_nat (f := ucbBonus T δ)).comp (Finset.measurable_sum (m := mH t)
        (Finset.range t) fun τ hτ ↦ hα_hist t ht_lt τ (Finset.mem_range.mp hτ) k)
    have hf_int : Integrable (fun ω ↦ (α t ω k : ℝ)) μ := int_nn_le
      ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hα_meas t ht_lt k)).aestronglyMeasurable 1 (fun _ ↦ Nat.cast_nonneg _)
      fun ω ↦ by exact_mod_cast (hTraj.2.2.2.1 t ht_lt ω).1 k
    have hpull := condExp_mul_of_stronglyMeasurable_right hb_mH.stronglyMeasurable
      (int_action_bonus δ hTraj.2.2.2.1 hα_meas ht_lt k) hf_int
    exact (integral_congr_ae (by
      filter_upwards [hp_cond t ht_lt k, hpull] with ω hp_ω hpull_ω
      simp only [Pi.mul_apply] at hpull_ω; exact (hpull_ω.trans (by rw [hp_ω])).symm)).trans
      (integral_condExp (hmH t ht_lt))
  have hG_int_eq : (∫ ω, G ω ∂μ) = 2 * β * worstCaseRegret μ m r T E p := by
    dsimp only [G]; rw [integral_const_mul, integral_finsetSum (Finset.range T)
      (f := fun t ω ↦ maximinUtility m r E - worstCaseUtility m r E (p t ω))
      (fun t ht ↦ (integrable_const _).sub (hw_int t (Finset.mem_range.mp ht))),
      worstCaseRegret_def]; congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [integral_sub (integrable_const _) (hw_int t (Finset.mem_range.mp ht)), integral_const,
      probReal_univ, one_smul]
  have hbad : (∫ ω in Aᶜ, G ω ∂μ) ≤ 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
    have hC_nn := (hE ⟨0, hn⟩).1.trans (hE ⟨0, hn⟩).2
    have hG_le : ∀ ω, G ω ≤ 2 * β * (r : ℝ) * C * (T : ℝ) := fun ω ↦ by
      dsimp only [G]
      calc 2 * β * ∑ t ∈ Finset.range T,
            (maximinUtility m r E - worstCaseUtility m r E (p t ω))
          ≤ 2 * β * ∑ _t ∈ Finset.range T, (r : ℝ) * C :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ by
              linarith [worstCaseUtility_nonneg_of_mem_hypersimplex (m := m) (fun k ↦ (hE k).1)
                (hTraj.mem_hypersimplex hn hr_le (Finset.mem_range.mp ht).le ω),
                maximinUtility_le_mul hn hr_le (m := m) hE]) (by positivity)
        _ = 2 * β * (r : ℝ) * C * (T : ℝ) := by simp; ring
    have hcompl := measureReal_goodEvent_compl_le h_indep h_subG hT hδ (fun k ↦ (hE k).1)
      (fun k ↦ (hE k).2.trans hC_log) (fun t ht k ω ↦ hTraj.pullCount_le ht.le ω k)
    calc (∫ ω in Aᶜ, G ω ∂μ) ≤ ∫ _ω in Aᶜ, (2 * β * (r : ℝ) * C * (T : ℝ)) ∂μ :=
          setIntegral_mono hG_int.integrableOn (integrable_const _).integrableOn hG_le
      _ = μ.real Aᶜ * (2 * β * (r : ℝ) * C * (T : ℝ)) := by simp [smul_eq_mul]
      _ ≤ (2 * (T : ℝ) * (n : ℝ) * δ) * (2 * β * (r : ℝ) * C * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hcompl (by positivity)
      _ = 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by ring
  let Bnd : ℝ := 2 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ))
  have hbonus_bound : (∑ t ∈ Finset.range T,
      ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) ∂μ) ≤ Bnd := by
    have hαB_sum_int : ∀ t < T,
        Integrable (fun ω ↦ ∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)) μ := fun t ht ↦
      integrable_finsetSum Finset.univ fun k _ ↦ int_action_bonus δ hTraj.2.2.2.1 hα_meas ht k
    rw [← integral_finsetSum (Finset.range T) fun t ht ↦ hαB_sum_int t (Finset.mem_range.mp ht)]
    refine (integral_mono (integrable_finsetSum _ fun t ht ↦
      hαB_sum_int t (Finset.mem_range.mp ht)) (integrable_const Bnd) fun ω ↦ ?_).trans_eq
      (by simp)
    rw [Finset.sum_comm]; let L : ℝ := 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ)
    have hL_nn : 0 ≤ L := mul_nonneg zero_le_two (Real.log_pos (by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      rw [one_lt_div hδ.1]
      linarith [hδ.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith])).le
    calc ∑ k : Fin n, ∑ t ∈ Finset.range T, (α t ω k : ℝ) * ucbBonus T δ (N t k ω)
        ≤ ∑ k : Fin n, 2 * √L * √(N T k ω : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ sum_mul_ucbBonus_le δ fun t ht ↦ (hTraj.2.2.2.1 t ht ω).1 k
      _ = 2 * √L * ∑ k : Fin n, √(N T k ω : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * √L * ((n : ℝ) * √((r : ℝ) * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_nat_le_mul_sqrt (hTraj.sum_pullCount_eq ω))
            (by positivity)
      _ = Bnd := by dsimp only [Bnd, L]; rw [mul_assoc (2 : ℝ), mul_comm √_, mul_assoc (n : ℝ),
          ← Real.sqrt_mul (by positivity)]; ring_nf
  have h2β : 2 * β * worstCaseRegret μ m r T E p ≤ (n : ℝ) + (n : ℝ) * β ^ 2 * (T : ℝ) * D ^ 2 +
      4 * β * Bnd + 4 * β * (r : ℝ) * (n : ℝ) * δ * C * (T : ℝ) ^ 2 := by
    linarith [integral_add_compl₀ hA_null hG_int, hG_int_eq, hgood, hbad,
      mul_le_mul_of_nonneg_left hbonus_bound (show 0 ≤ 4 * β by positivity)]
  rw [← le_div_iff₀' (show 0 < 2 * β by positivity)] at h2β
  refine h2β.trans_eq ?_; dsimp only [Bnd]; have := hβ.ne'; field_simp; ring

/-! ### Tuned UCB Parameters, Sublinear Regret Bound, and Ergodic Average Corollary -/

/-- Tuned confidence parameter $\delta = \frac{1}{2 n r C T^2}$ for the online UCB algorithm. -/
noncomputable def ucbConfidenceDelta (n r T : ℕ) (C : ℝ) : ℝ :=
  1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2)
theorem ucbConfidenceDelta_def (n r T : ℕ) (C : ℝ) :
    ucbConfidenceDelta n r T C = 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) := rfl

/-- Coordinate upper bound $D = C + 2 \sqrt{2 \log(2 n r C T^3 (T + 1))}$ on UCB estimates. -/
noncomputable def ucbGradBoundD (n r T : ℕ) (C : ℝ) : ℝ :=
  C + 2 * √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1)))
theorem ucbGradBoundD_def (n r T : ℕ) (C : ℝ) : ucbGradBoundD n r T C =
    C + 2 * √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) := rfl

/-- Tuned step size $\beta = \sqrt{\frac{1}{T D^2}}$ for the online UCB algorithm. -/
noncomputable def ucbStepSizeBeta (n r T : ℕ) (C : ℝ) : ℝ :=
  √(1 / ((T : ℝ) * (ucbGradBoundD n r T C) ^ 2))
theorem ucbStepSizeBeta_def (n r T : ℕ) (C : ℝ) :
    ucbStepSizeBeta n r T C = √(1 / ((T : ℝ) * (ucbGradBoundD n r T C) ^ 2)) := rfl

/-- Sublinear $\tilde{O}(\sqrt{T})$ worst-case regret bound for the online UCB($\beta, \delta$)
algorithm with $\delta = \frac{1}{2 n r C T^2}$ and $\beta = \sqrt{\frac{1}{T D^2}}$. -/
theorem worstCaseRegret_ucb_le {n m r T : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r)
    (hr_le : r ≤ n) (hT : 0 < T) {C : ℝ} (hC : 0 < C) (hmH : ∀ t < T, mH t ≤ m0)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hT_delta : 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) < 1)
    (hT_log : C ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))))
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
      W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T (ucbStepSizeBeta n r T C)
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T (ucbConfidenceDelta n r T C) t)
      p x α) :
    worstCaseRegret μ m r T E p ≤ (n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) +
      4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) *
        Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr_pos hr_le)
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hδ_mem : ucbConfidenceDelta n r T C ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by rw [ucbConfidenceDelta_def]; positivity, by rwa [ucbConfidenceDelta_def]⟩
  have hquot : (T : ℝ) * ((T : ℝ) + 1) / ucbConfidenceDelta n r T C =
      2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1) := by
    rw [ucbConfidenceDelta_def]; have := hn_pos.ne'; have := hr_real.ne'
    have := hC.ne'; have := hT_real.ne'; field_simp
  have hsqrt_nn : 0 ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) :=
    Real.sqrt_nonneg _
  have hD_pos : 0 < ucbGradBoundD n r T C := by rw [ucbGradBoundD_def]; linarith [hC, hsqrt_nn]
  have hβ_eq : ucbStepSizeBeta n r T C = 1 / (√(T : ℝ) * ucbGradBoundD n r T C) := by
    rw [ucbStepSizeBeta_def, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul hT_real.le, Real.sqrt_sq hD_pos.le]
  have hgen := worstCaseRegret_le_of_ucbTrajectory hm hr_pos hr_le hT hmH
    (by rw [hβ_eq]; positivity) hδ_mem hE (by rwa [hquot]) h_indep h_subG hW_table hα_meas
    hα_hist hp_cond hTraj
  dsimp only at hgen
  rw [show C + 2 * √(2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / ucbConfidenceDelta n r T C)) =
    ucbGradBoundD n r T C by rw [hquot, ucbGradBoundD_def], hquot] at hgen
  refine hgen.trans_eq ?_
  have h12 : (n : ℝ) / (2 * ucbStepSizeBeta n r T C) + (n : ℝ) * ucbStepSizeBeta n r T C / 2 *
      (T : ℝ) * (ucbGradBoundD n r T C) ^ 2 = (n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) := by
    rw [hβ_eq]; have := (Real.sqrt_pos.mpr hT_real).ne'; have := hD_pos.ne'
    field_simp; rw [Real.sq_sqrt hT_real.le]; ring
  have h4 : 2 * (r : ℝ) * (n : ℝ) * ucbConfidenceDelta n r T C * C * (T : ℝ) ^ 2 = 1 := by
    rw [ucbConfidenceDelta_def]; have := hn_pos.ne'; have := hr_real.ne'
    have := hC.ne'; have := hT_real.ne'; field_simp
  linarith

/-- Concave ergodic-average suboptimality inequality: for any online strategy sequence
$p[0], \dots, p[T-1] \in \mathcal{I}$, $f^{\mathrm{maximin}} -
\mathbb{E}[f^{\mathrm{worst}}(\frac{1}{T} \sum_{t=0}^{T-1} p[t])] \le R[T] / T$. -/
theorem maximinUtility_sub_integral_ergodicAvg_le {n m r T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hT : 0 < T) (E : Fin n → ℝ)
    {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hp_meas : ∀ t < T, ∀ k : Fin n, AEStronglyMeasurable (fun ω ↦ p t ω k) μ)
    (hp_mem : ∀ t < T, ∀ ω, p t ω ∈ hypersimplex n (r : ℝ)) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      worstCaseRegret μ m r T E p / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hw_int : ∀ t < T, Integrable (fun ω ↦ worstCaseUtility m r E (p t ω)) μ := fun t ht ↦
    int_worstCase E (hp_meas t ht) (hp_mem t ht)
  have havg_meas : ∀ k : Fin n,
      AEStronglyMeasurable (fun ω ↦ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) k) μ := fun k ↦ by
    rw [show (fun ω ↦ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) k) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, p t ω k by
      ext ω; simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply]]
    exact (Finset.aestronglyMeasurable_fun_sum (Finset.range T) fun t ht ↦
      hp_meas t (Finset.mem_range.mp ht) k).const_mul (T : ℝ)⁻¹
  have havg_mem : ∀ ω, ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∈ hypersimplex n (r : ℝ) := by
    intro ω; rw [mem_hypersimplex_iff]; refine ⟨fun k ↦ ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      have hsum_le : ∑ t ∈ Finset.range T, p t ω k ≤ (T : ℝ) := (Finset.sum_le_sum (g := fun _ ↦
        (1 : ℝ)) fun t ht ↦ (hp_mem t (Finset.mem_range.mp ht) ω).1 k |>.2).trans_eq (by simp)
      exact ⟨mul_nonneg (inv_nonneg.mpr hT_pos.le) (Finset.sum_nonneg fun t ht ↦
        (hp_mem t (Finset.mem_range.mp ht) ω).1 k |>.1),
        by rw [inv_mul_le_iff₀ hT_pos, mul_one]; exact hsum_le⟩
    · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_comm, show ∑ t ∈ Finset.range T, ∑ k : Fin n, p t ω k = (T : ℝ) * (r : ℝ)
        from (Finset.sum_congr rfl fun t ht ↦ (hp_mem t (Finset.mem_range.mp ht) ω).2).trans
          (by simp), inv_mul_cancel_left₀ hT_pos.ne']
  have hjensen : (∑ t ∈ Finset.range T, ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) / (T : ℝ) ≤
      ∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ := by
    rw [← integral_finsetSum (Finset.range T) fun t ht ↦ hw_int t (Finset.mem_range.mp ht),
      ← integral_div]
    exact integral_mono ((integrable_finsetSum (Finset.range T) fun t ht ↦
      hw_int t (Finset.mem_range.mp ht)).div_const (T : ℝ))
      (int_worstCase (m := m) E havg_meas havg_mem)
      (fun ω ↦ finset_sum_worstCaseUtility_le E hT (fun t ↦ p t ω))
  rw [worstCaseRegret_eq_mul_sub_sum, sub_div, mul_div_cancel_left₀ _ hT_pos.ne']; linarith

/-- Combined ergodic-average suboptimality bound for the online UCB($\beta, \delta$) algorithm. -/
theorem maximinUtility_sub_integral_ergodicAvg_ucb_le {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω}
    (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : 0 < T) {C : ℝ} (hC : 0 < C)
    (hmH : ∀ t < T, mH t ≤ m0) {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    (hT_delta : 1 / (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 2) < 1)
    (hT_log : C ≤ √(2 * Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))))
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
      W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t < T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t < T, ∀ k, μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsUCBTrajectory m r T (ucbStepSizeBeta n r T C)
      (fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) T (ucbConfidenceDelta n r T C) t)
      p x α) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      ((n : ℝ) * ucbGradBoundD n r T C * √(T : ℝ) + 4 * (n : ℝ) * √(2 * (r : ℝ) * (T : ℝ) *
        Real.log (2 * (n : ℝ) * (r : ℝ) * C * (T : ℝ) ^ 3 * ((T : ℝ) + 1))) + 1) / (T : ℝ) :=
  (maximinUtility_sub_integral_ergodicAvg_le hT E (fun _t ht k ↦ aesm_condExp_coord hmH
    hp_cond ht k) (fun _t ht ω ↦ hTraj.mem_hypersimplex (lt_of_lt_of_le hr_pos hr_le) hr_le
      ht.le ω)).trans (div_le_div_of_nonneg_right (worstCaseRegret_ucb_le hm hr_pos hr_le hT hC hmH
    hE hT_delta hT_log h_indep h_subG hW_table hα_meas hα_hist hp_cond hTraj) (Nat.cast_nonneg T))

/-! ### Concrete Intended-Domain Online UCB Witness ($n = 3, m = 2, r = 1$) -/

/-- Concrete randomized online multi-resource game witness ($n = 3, m = 2, r = 1, T = 1, C = 1$,
mean reward vector $E = (1, 2/3, 1/3)$) on the uniform probability space over `Fin 3`. -/
theorem threeResource_twoPlayer_online_ucb_witness :
    let μ₀ : Measure (Fin 3) :=
      ((3 : ℝ≥0∞)⁻¹) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)
    let E : Fin 3 → ℝ := ![1, 2 / 3, 1 / 3]
    let δ₀ : ℝ := ucbConfidenceDelta 3 1 1 1; let β₀ : ℝ := ucbStepSizeBeta 3 1 1 1
    let α : ℕ → Fin 3 → Fin 3 → ℕ := fun _ ω k ↦ if k = ω then 1 else 0
    let W : ℕ → Fin 3 → Fin 3 → ℝ := fun _ _ k ↦ E k
    let Etilde : ℕ → Fin 3 → Fin 3 → ℝ :=
      fun t ω ↦ ucbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) 1 δ₀ t
    let p : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun t ω ↦
      if t = 0 then uniformStrategy 3 1 else ucbStep 1 β₀ (Etilde (t - 1) ω)
        (uniformStrategy 3 1) (minOracleAction 2 1 (Etilde (t - 1) ω) (uniformStrategy 3 1))
    let x : ℕ → Fin 3 → Fin 3 → ℕ := fun t ω ↦ minOracleAction 2 1 (Etilde t ω) (p t ω)
    let X₀ : Fin 3 → Fin 3 → ℕ := fun _ ↦ ![1, 0, 0]
    IsUCBTrajectory 2 1 1 β₀ Etilde p x α ∧ (∫ ω, realizedUtility (W 0 ω) (α 0 ω) (X₀ ω) ∂μ₀) =
      (∫ ω, expectedUtility E (p 0 ω) (X₀ ω) ∂μ₀) ∧
    worstCaseRegret μ₀ 2 1 1 E p ≤
      3 * ucbGradBoundD 3 1 1 1 + 4 * 3 * √(2 * Real.log 12) + 1 := by
  intro μ₀ E δ₀ β₀ α W Etilde p x X₀
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have hint_μ₀ : ∀ f : Fin 3 → ℝ, (∫ ω, f ω ∂μ₀) = (f 0 + f 1 + f 2) / 3 := fun f ↦ by
    have hd : ∀ i : Fin 3, Integrable f (Measure.dirac i) := fun _ ↦ Integrable.of_finite
    simp only [μ₀, integral_smul_measure, integral_add_measure ((hd 0).add_measure (hd 1)) (hd 2),
      integral_add_measure (hd 0) (hd 1), integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]; ring
  have hTraj : IsUCBTrajectory 2 1 1 β₀ Etilde p x α := by
    refine ⟨fun _ ↦ by simp [p], fun _ _ _ ↦ minOracleAction_mem_actionSet (by decide) (by decide)
      _ _, fun t _ ω y hy ↦ ?_, fun _ _ ω ↦ ⟨fun _ ↦ by dsimp only [α]; split_ifs <;> omega,
      by fin_cases ω <;> decide⟩, fun t ht ω ↦ ?_⟩
    · rw [ucbUtility_def, ucbUtility_def]; dsimp only [x]
      rw [expectedUtility_minOracleAction (by decide) (by decide)]
      exact worstCaseUtility_le_expectedUtility _ _ hy
    · obtain rfl : t = 0 := by omega
      simp [p, x, Nat.cast_one]
  have hp_cond0 : ∀ k : Fin 3,
      μ₀[fun ω : Fin 3 ↦ if α 0 ω k = 1 then (1 : ℝ) else 0 | ⊥] =ᵐ[μ₀] fun ω ↦ p 0 ω k := by
    intro k; rw [condExp_bot]; refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [hint_μ₀]; fin_cases k <;> simp [α, p, uniformStrategy_apply]
  have hp_cond : ∀ t < 1, ∀ k : Fin 3, μ₀[fun ω : Fin 3 ↦ (α t ω k : ℝ) |
      (fun _ ↦ (⊥ : MeasurableSpace (Fin 3))) t] =ᵐ[μ₀] fun ω ↦ p t ω k := fun t ht k ↦ by
    obtain rfl : t = 0 := by omega
    rw [show (fun ω : Fin 3 ↦ (α 0 ω k : ℝ)) = fun ω ↦ if α 0 ω k = 1 then (1 : ℝ) else 0 by
      ext ω; by_cases h : k = ω <;> simp [α, h]]; exact hp_cond0 k
  refine ⟨hTraj, integral_realizedUtility_eq_expectedUtility_of_condIndep (M := 1) (r := 1) bot_le
    (fun _ k ↦ by fin_cases k <;> decide) (fun _ ↦ integrable_const _) (fun k ↦ by simp [W])
    (fun k ↦ indepFun_const_left (E k) _) (fun _ ↦ measurable_of_finite _)
    (fun _ ↦ measurable_const) (fun _ ↦ condIndepFun_const_right _ _)
    (fun _ ↦ by simp only [p, ↓reduceIte]; exact aestronglyMeasurable_const)
    (fun _ ↦ by
      simp only [p, ↓reduceIte]
      simpa using uniformStrategy_mem_hypersimplex (n := 3) (r := 1) (by decide) (by decide))
    hp_cond0, ?_⟩
  let η : Fin 3 → ℕ → Fin 3 → ℝ := fun _ _ _ ↦ 0
  have h_indep : ∀ k : Fin 3, iIndepFun (η k) μ₀ := fun _ ↦ by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases hmem : ∀ i ∈ S, (0 : ℝ) ∈ sets i
    · rw [show (⋂ i ∈ S, (fun _ : Fin 3 ↦ (0 : ℝ)) ⁻¹' sets i) = Set.univ by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem,
        measure_univ, Finset.prod_congr rfl fun i hi ↦ by
          rw [show (fun _ : Fin 3 ↦ (0 : ℝ)) ⁻¹' sets i = Set.univ by ext ω; simp [hmem i hi],
            measure_univ], Finset.prod_const_one]
    · push Not at hmem; obtain ⟨i₀, hi₀S, hi₀⟩ := hmem
      rw [show (⋂ i ∈ S, (fun _ : Fin 3 ↦ (0 : ℝ)) ⁻¹' sets i) = ∅ by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]; exact ⟨i₀, hi₀S, hi₀⟩, measure_empty, Finset.prod_eq_zero hi₀S (by
        rw [show (fun _ : Fin 3 ↦ (0 : ℝ)) ⁻¹' sets i₀ = ∅ by ext ω; simp [hi₀], measure_empty])]
  have h_subG : ∀ k : Fin 3, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ₀ := fun _ _ ↦
    ⟨fun _ ↦ by simp [η], fun _ ↦ by
      simp only [mgf, η, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul,
        NNReal.coe_one, one_mul]; exact Real.one_le_exp (by positivity)⟩
  have hlog12 : (1 : ℝ) ≤ √(2 * Real.log (2 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 1 *
      ((1 : ℕ) : ℝ) ^ 3 * (((1 : ℕ) : ℝ) + 1))) := by
    rw [show 2 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) * 1 * ((1 : ℕ) : ℝ) ^ 3 *
      (((1 : ℕ) : ℝ) + 1) = 12 by norm_num, Real.le_sqrt (by norm_num) (mul_nonneg zero_le_two
      (Real.log_pos (by norm_num : (1 : ℝ) < 12)).le)]
    have hlog1 : 1 < Real.log 12 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_three.trans (by norm_num))
    linarith
  exact (worstCaseRegret_ucb_le (m := 2) (r := 1) (n := 3) (T := 1) (C := 1)
    (mH := fun _ ↦ ⊥) (E := E) (by decide) (by decide) (by decide) (by decide) zero_lt_one
    (fun _ _ ↦ bot_le) (fun k ↦ by fin_cases k <;> simp [E] <;> norm_num) (by norm_num) hlog12
    h_indep h_subG (fun _ _ _ _ _ ↦ by simp [W, η]) (fun _ _ _ ↦ measurable_of_finite _)
    (fun _ _ _ _ _ ↦ by omega) hp_cond hTraj).trans_eq (by
      norm_num [show (2 : ℝ) * 3 * 1 * 1 * 1 ^ 3 * (1 + 1) = 12 by norm_num])

end Papers.arxiv_2402_05300
end
