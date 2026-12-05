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

public import Papers.arxiv_2402_05300.OnlineAnytimeSetting
public import Papers.arxiv_2402_05300.OnlineAnytimeTimeIndexed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Horizon-Free (Anytime) UCB Regret Bound — Theorem 1(a) (Section II-A)

Formalization of Theorem 1(a) (`\label{lemma:UCBr1_regret_bound}`, `main.tex:301-399`) and its
ergodic-average corollaries for Algorithm 1 in both the pull-table and direct
time-indexed supermartingale models from Mevan Wijewardena and Michael J. Neely, *Multi-Player
Resource-Sharing Games with Fair Reward Allocation* (`arXiv:2402.05300v4`), under standard Lean
axioms.

## Main results

- `Papers.arxiv_2402_05300.maximinUtility_sub_timeAvgWorstCaseReward_le_of_goodEvent_bound`:
  shared core Theorem 1(a) regret bound given per-slot good-event tail bounds.
- `Papers.arxiv_2402_05300.theorem1a_anytimeUCB_regret_bound`,
  `Papers.arxiv_2402_05300.theorem1a_anytimeUCB_regret_bound_of_timeIndep`:
  Theorem 1(a) in the pull-table and direct time-indexed
  supermartingale models.
- `Papers.arxiv_2402_05300.theorem1a_anytimeUCB_ergodicAvg_bound`,
  `Papers.arxiv_2402_05300.theorem1a_anytimeUCB_ergodicAvg_bound_of_timeIndep`:
  ergodic-average corollaries of Theorem 1(a).

See `OnlineAnytimeRates` for Theorem 1(b) $\mathcal{O}(\log(T)/\sqrt{T})$ rates and the
concrete intended-domain witness.

## Source correspondence

- Section II-A, Theorem 1(a) (`\label{lemma:UCBr1_regret_bound}`, `main.tex:301-399`).
-/

public section

namespace Papers.arxiv_2402_05300

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Theorem 1(a) (`\label{lemma:UCBr1_regret_bound}`, `main.tex:301-399`) -/

private theorem int_nn_le_anytime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (B : ℝ)
    (hnn : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ B) : Integrable f μ :=
  Integrable.of_bound hf B <| Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hle ω

private theorem int_worstCase_anytime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m r : ℕ} (E : Fin n → ℝ)
    {p : Ω → EuclideanSpace ℝ (Fin n)}
    (hp : ∀ k, AEStronglyMeasurable (fun ω ↦ p ω k) μ)
    (hmem : ∀ ω, p ω ∈ hypersimplex n (r : ℝ)) :
    Integrable (fun ω ↦ worstCaseUtility m r E (p ω)) μ := by
  have hp_ae : AEStronglyMeasurable p μ := by
    rw [show p = fun ω ↦ ∑ k : Fin n, p ω k • EuclideanSpace.single k (1 : ℝ) by
      ext ω k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hp k).smul_const _
  obtain ⟨B, hB⟩ := (isCompact_hypersimplex n (r : ℝ)).exists_bound_of_continuousOn
    (continuous_worstCaseUtility n m r E).continuousOn
  exact Integrable.of_bound ((continuous_worstCaseUtility n m r E).comp_aestronglyMeasurable
    hp_ae) B (Filter.Eventually.of_forall fun ω ↦ hB _ (hmem ω))

private theorem int_norm_sub_sq_anytime {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n r : ℕ} {p : Ω → EuclideanSpace ℝ (Fin n)}
    (pStar : EuclideanSpace ℝ (Fin n)) (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hp : ∀ k, AEStronglyMeasurable (fun ω ↦ p ω k) μ)
    (hmem : ∀ ω, p ω ∈ hypersimplex n (r : ℝ)) :
    Integrable (fun ω ↦ ‖p ω - pStar‖ ^ 2) μ := by
  have hp_ae : AEStronglyMeasurable p μ := by
    rw [show p = fun ω ↦ ∑ k : Fin n, p ω k • EuclideanSpace.single k (1 : ℝ) by
      ext ω k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hp k).smul_const _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖p ω - pStar‖ ^ 2) μ :=
    ((hp_ae.sub aestronglyMeasurable_const).norm).pow 2
  exact int_nn_le_anytime hmeas (n : ℝ) (fun _ ↦ sq_nonneg _) fun ω ↦
    norm_sub_sq_le_of_mem_hypersimplex (hmem ω) hpStar

private theorem sum_weighted_diff_le {a β : ℕ → ℝ} {B : ℝ} {n K : ℕ} (hK : 1 ≤ K)
    (hβ_pos : ∀ j < K, 0 < β (n + j + 1))
    (hβ_anti : ∀ j, j + 1 < K → β (n + j + 2) ≤ β (n + j + 1))
    (ha_le : ∀ j < K, a (n + j) ≤ B) :
    ∑ j ∈ Finset.range K, (a (n + j) - a (n + j + 1)) / β (n + j + 1) ≤
      (B - a (n + K)) / β (n + K) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
      have h0 : a n ≤ B := by simpa using ha_le 0 (by omega)
      have hβ0 : 0 < β (n + 1) := by simpa using hβ_pos 0 (by omega)
      exact div_le_div_of_nonneg_right (by linarith) hβ0.le
    · rw [Finset.sum_range_succ]
      have hih := ih hK_pos (fun j hj ↦ hβ_pos j (by omega))
        (fun j hj ↦ hβ_anti j (by omega)) (fun j hj ↦ ha_le j (by omega))
      have hβ1 : 0 < β (n + K) := by
        simpa [show n + (K - 1) + 1 = n + K by omega] using hβ_pos (K - 1) (by omega)
      have hβ2 : 0 < β (n + K + 1) := hβ_pos K (by omega)
      have hanti : β (n + K + 1) ≤ β (n + K) := by
        simpa [show n + (K - 1) + 2 = n + K + 1 by omega,
          show n + (K - 1) + 1 = n + K by omega] using hβ_anti (K - 1) (by omega)
      have haK : a (n + K) ≤ B := ha_le K (by omega)
      have hinv : 1 / β (n + K) ≤ 1 / β (n + K + 1) := one_div_le_one_div_of_le hβ2 hanti
      have hdiff : (B - a (n + K)) / β (n + K) + (a (n + K) - a (n + K + 1)) / β (n + K + 1) -
          (B - a (n + (K + 1))) / β (n + (K + 1)) =
          (B - a (n + K)) * (1 / β (n + K) - 1 / β (n + K + 1)) := by
        rw [show n + (K + 1) = n + K + 1 by omega]
        field_simp [hβ1.ne', hβ2.ne']
        ring
      have hnonpos : (B - a (n + K)) * (1 / β (n + K) - 1 / β (n + K + 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith

private theorem antitone_on_Icc_of_step {f : ℕ → ℝ} {a b : ℕ}
    (hstep : ∀ s, a ≤ s → s + 1 ≤ b → f (s + 1) ≤ f s) {s₁ s₂ : ℕ}
    (hs₁ : a ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ b) :
    f s₂ ≤ f s₁ := by
  induction s₂ with
  | zero =>
    obtain rfl : s₁ = 0 := by omega
    exact le_rfl
  | succ s₂ ih =>
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · exact (hstep s₂ (by omega) hs₂).trans (ih (by omega) (by omega))

/-- **Shared Core Theorem 1(a)** (`\label{lemma:UCBr1_regret_bound}`, `main.tex:301-399`):
establishes the exact time-average worst-case regret bound of Theorem 1(a) from any per-slot
good-event complement probability bound $\mathbb{P}(G_t^c) \le 2 n \delta_{t+1}$. -/
theorem maximinUtility_sub_timeAvgWorstCaseReward_le_of_goodEvent_bound {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n)
    (hT : n + 2 ≤ T) (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {C : ℝ} {β δ : ℕ → ℝ}
    (hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s)
    (hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
    (hδ_mem : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α)
    (hGt_null : ∀ t ∈ Finset.Ico n T,
      NullMeasurableSet
        (anytimeGoodEvent (δ (t + 1)) E (fun k ω ↦ Etilde t ω k)
          (fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k)) μ)
    (hGoodCompl : ∀ t ∈ Finset.Ico n T,
      μ.real (anytimeGoodEvent (δ (t + 1)) E (fun k ω ↦ Etilde t ω k)
        (fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k))ᶜ ≤ 2 * (n : ℝ) * δ (t + 1)) :
    maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
  have hn : 0 < n := lt_of_lt_of_le hr_pos hr_le
  have hT_pos : 0 < T := by omega
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hC_nn : 0 ≤ C := (hE ⟨0, hn⟩).1.trans (hE ⟨0, hn⟩).2
  have hδT_mem : δ T ∈ Set.Ioo (0 : ℝ) 1 := hδ_mem T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  obtain ⟨pStar, hpStar, _, hpStar_opt⟩ := exists_isMaxOn_worstCaseUtility hn hr_le E
  let N : ℕ → Fin n → Ω → ℕ := fun t k ω ↦ pullCount (fun τ ↦ α τ ω) t k
  let D_T : ℝ := anytimeGradBoundD C δ T
  have hN_meas : ∀ t < T, ∀ k, Measurable (N t k) := fun t ht k ↦ Finset.measurable_sum
    (Finset.range t) fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht.le) k
  have hp_ae : ∀ t < T, ∀ k, AEStronglyMeasurable (fun ω ↦ p t ω k) μ := fun t ht k ↦ by
    by_cases hlt : t < n
    · have heq : (fun ω ↦ p t ω k) = fun ω ↦ (α t ω k : ℝ) :=
        funext fun ω ↦ (hTraj.1 t hlt ω).2.2 k
      rw [heq]
      exact ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hα_meas t ht k)).aestronglyMeasurable
    · have ht_Ico : t ∈ Finset.Ico n T := Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hlt, ht⟩
      exact ((stronglyMeasurable_condExp (m := mH t) (μ := μ)).mono
        (hmH t ht_Ico)).aestronglyMeasurable.congr (hp_cond t ht_Ico k)
  have hw_int : ∀ t < T, Integrable (fun ω ↦ worstCaseUtility m r E (p t ω)) μ := fun t ht ↦
    int_worstCase_anytime E (hp_ae t ht) (hTraj.mem_hypersimplex hn hr_le ht.le)
  have hsq_int : ∀ t < T, Integrable (fun ω ↦ ‖p t ω - pStar‖ ^ 2) μ := fun t ht ↦
    int_norm_sub_sq_anytime pStar hpStar (hp_ae t ht) (hTraj.mem_hypersimplex hn hr_le ht.le)
  have hpB_int : ∀ t < T, ∀ k, Integrable (fun ω ↦ p t ω k * ucbBonus T (δ T) (N t k ω)) μ :=
    fun t ht k ↦ int_nn_le_anytime ((hp_ae t ht k).mul ((measurable_from_nat
        (f := ucbBonus T (δ T))).comp (hN_meas t ht k)).aestronglyMeasurable)
      (ucbBonus T (δ T) 0) (fun ω ↦ mul_nonneg ((hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k).1
        (ucbBonus_nonneg T (δ T) _)) fun ω ↦ by
      have hp_b := (hTraj.mem_hypersimplex hn hr_le ht.le ω).1 k
      nlinarith [ucbBonus_nonneg T (δ T) (N t k ω), ucbBonus_le_ucbBonus_zero T (δ T) (N t k ω),
        hp_b.1, hp_b.2]
  have hαB_int : ∀ t < T, ∀ k,
      Integrable (fun ω ↦ (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) μ := fun t ht k ↦
    int_nn_le_anytime (((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        (hα_meas t ht k)).mul ((measurable_from_nat (f := ucbBonus T (δ T))).comp
        (hN_meas t ht k))).aestronglyMeasurable (ucbBonus T (δ T) 0)
      (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (ucbBonus_nonneg T (δ T) _)) fun ω ↦ by
      have hle1 : (α t ω k : ℝ) ≤ 1 := by exact_mod_cast (hTraj.action_mem ht ω).1 k
      have hnn : (0 : ℝ) ≤ (α t ω k : ℝ) := Nat.cast_nonneg _
      nlinarith [ucbBonus_nonneg T (δ T) (N t k ω), ucbBonus_le_ucbBonus_zero T (δ T) (N t k ω)]
  let a : ℕ → ℝ := fun t ↦ if t < T then ∫ ω, ‖p t ω - pStar‖ ^ 2 ∂μ else 0
  have ha_le : ∀ t < T, a t ≤ (n : ℝ) := fun t ht ↦ by
    simp only [a, ht, ↓reduceIte]
    exact (integral_mono (hsq_int t ht) (integrable_const (n : ℝ)) fun ω ↦
      norm_sub_sq_le_of_mem_hypersimplex (hTraj.mem_hypersimplex hn hr_le ht.le ω) hpStar).trans_eq
      (by simp)
  have hslot_Ico : ∀ t ∈ Finset.Ico n T,
      2 * (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) +
        (a (t + 1) - a t) / β (t + 1) ≤
      (n : ℝ) * β (t + 1) * D_T ^ 2 +
        4 * ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) ∂μ +
        2 * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) * (n : ℝ) * δ (t + 1) := by
    intro t ht_Ico
    obtain ⟨hn_le, ht_lt⟩ := Finset.mem_Ico.mp ht_Ico
    have hs_mem : t + 1 ∈ Finset.Icc (n + 1) T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hβs : 0 < β (t + 1) := hβ_pos (t + 1) hs_mem
    have hδs : δ (t + 1) ∈ Set.Ioo (0 : ℝ) 1 := hδ_mem (t + 1) hs_mem
    have hδT_le : δ T ≤ δ (t + 1) := antitone_on_Icc_of_step hδ_anti (by omega) (by omega) le_rfl
    let nextSq : Ω → ℝ := fun ω ↦ if t + 1 < T then ‖p (t + 1) ω - pStar‖ ^ 2 else 0
    have hnext_int : Integrable nextSq μ := by
      dsimp only [nextSq]; split_ifs with hlt
      · exact hsq_int (t + 1) hlt
      · exact integrable_const 0
    have hnext_eq : (∫ ω, nextSq ω ∂μ) = a (t + 1) := by
      dsimp only [nextSq, a]; split_ifs with hlt <;> simp
    let L : Ω → ℝ := fun ω ↦
      2 * (maximinUtility m r E - worstCaseUtility m r E (p t ω)) +
        (nextSq ω - ‖p t ω - pStar‖ ^ 2) / β (t + 1)
    have hL_int : Integrable L μ :=
      (((integrable_const _).sub (hw_int t ht_lt)).const_mul 2).add
        ((hnext_int.sub (hsq_int t ht_lt)).div_const (β (t + 1)))
    have hL_eq : (∫ ω, L ω ∂μ) =
        2 * (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) +
          (a (t + 1) - a t) / β (t + 1) := by
      have hL1 : Integrable
          (fun ω ↦ 2 * (maximinUtility m r E - worstCaseUtility m r E (p t ω))) μ :=
        ((integrable_const _).sub (hw_int t ht_lt)).const_mul 2
      have hL2 : Integrable
          (fun ω ↦ (nextSq ω - ‖p t ω - pStar‖ ^ 2) / β (t + 1)) μ :=
        (hnext_int.sub (hsq_int t ht_lt)).div_const (β (t + 1))
      dsimp only [L]
      rw [integral_add hL1 hL2, integral_const_mul,
        integral_sub (integrable_const _) (hw_int t ht_lt),
        integral_const, probReal_univ, one_smul, integral_div,
        integral_sub hnext_int (hsq_int t ht_lt), hnext_eq]
      simp only [a, ht_lt, ↓reduceIte]
    let Gt : Set Ω := anytimeGoodEvent (δ (t + 1)) E (fun k ω ↦ Etilde t ω k) (N t)
    let Rgood : Ω → ℝ := fun ω ↦
      (n : ℝ) * β (t + 1) * D_T ^ 2 +
        4 * ∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω)
    have hRgood_int : Integrable Rgood μ :=
      (integrable_const _).add
        ((integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t ht_lt k).const_mul 4)
    have hRgood_nn : ∀ ω, 0 ≤ Rgood ω := fun ω ↦ by
      have hsum_nn : 0 ≤ ∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω) :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg ((hTraj.mem_hypersimplex hn hr_le ht_lt.le ω).1 k).1
            (ucbBonus_nonneg T (δ T) _)
      have h1 : 0 ≤ (n : ℝ) * β (t + 1) * D_T ^ 2 := by positivity
      dsimp only [Rgood]; linarith
    have hL_on_good : ∀ ω ∈ Gt, L ω ≤ Rgood ω := fun ω hω ↦ by
      have hN_lo : ∀ k, 1 ≤ N t k ω := fun k ↦ hTraj.one_le_pullCount hn_le ω k
      have hN_hi : ∀ k, N t k ω ≤ t + 1 := fun k ↦
        (hTraj.pullCount_le ht_lt.le ω k).trans (Nat.le_succ t)
      have hD_le : anytimeGradBoundD C δ (t + 1) ≤ D_T :=
        anytimeGradBoundD_mono C (by omega) (by omega) hδT_mem.1 hδT_le
      have hD_nn : 0 ≤ anytimeGradBoundD C δ (t + 1) :=
        anytimeGradBoundD_nonneg hC_nn δ (t + 1)
      have hgrad_sq : ∑ k : Fin n, (Etilde t ω k) ^ 2 ≤ (n : ℝ) * D_T ^ 2 := by
        refine (Finset.sum_le_sum (g := fun _ ↦ D_T ^ 2) fun k _ ↦ ?_).trans_eq (by simp)
        have hlo : 0 ≤ Etilde t ω k := (hE k).1.trans (hω k).1.le
        have hhi : Etilde t ω k ≤ D_T :=
          (anytimeEstimate_le_gradBoundD hδs hE hN_lo hN_hi hω k).trans hD_le
        nlinarith
      have hstep := norm_oneSlotStep_sub_sq_le (Etilde t ω) (β (t + 1)) (p t ω) (x t ω) hpStar
      rw [← hTraj.2.2.2.2.2 t hn_le ht_lt ω] at hstep
      have hsub1 : maximinUtility m r E ≤ expectedUtility (Etilde t ω) pStar (x t ω) := by
        simpa [ucbUtility_def] using lemma2_partA_ucbUtility_ge_maximinUtility hω hpStar
          hpStar_opt (hTraj.2.2.2.1 t hn_le ht_lt ω)
      let xtilde := minOracleAction m r E (p t ω)
      have hsub2 : expectedUtility (Etilde t ω) (p t ω) (x t ω) ≤
          worstCaseUtility m r E (p t ω) +
            2 * ∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω) := by
        have hmin_t := hTraj.2.2.2.2.1 t hn_le ht_lt ω xtilde
          (minOracleAction_mem_actionSet hm hr_le E _)
        rw [ucbUtility_def, ucbUtility_def] at hmin_t
        refine hmin_t.trans ?_
        rw [← expectedUtility_minOracleAction hm hr_le E (p t ω), expectedUtility_def,
          expectedUtility_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpt_nn := ((hTraj.mem_hypersimplex hn hr_le ht_lt.le ω).1 k).1
        have hbon_T : anytimeUcbBonus (δ (t + 1)) (N t k ω) ≤ ucbBonus T (δ T) (N t k ω) :=
          anytimeUcbBonus_le_ucbBonus hδT_mem.1 hδT_le (hN_lo k)
            ((hTraj.pullCount_le ht_lt.le ω k).trans ht_lt.le)
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show Etilde t ω k ≤ E k + 2 * ucbBonus T (δ T) (N t k ω) by
            linarith [(hω k).2, hbon_T]) hpt_nn) (show (0 : ℝ) ≤ 1 + (xtilde k : ℝ) by positivity)
        have h2 : (E k + 2 * ucbBonus T (δ T) (N t k ω)) * p t ω k / (1 + (xtilde k : ℝ)) =
            E k * p t ω k / (1 + (xtilde k : ℝ)) +
              2 * (p t ω k * ucbBonus T (δ T) (N t k ω)) / (1 + (xtilde k : ℝ)) := by ring
        have h1x : (1 : ℝ) ≤ 1 + (xtilde k : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (xtilde k)]
        have hdiv : 2 * (p t ω k * ucbBonus T (δ T) (N t k ω)) / (1 + (xtilde k : ℝ)) ≤
            2 * (p t ω k * ucbBonus T (δ T) (N t k ω)) :=
          div_le_self (mul_nonneg zero_le_two
            (mul_nonneg hpt_nn (ucbBonus_nonneg T (δ T) (N t k ω)))) h1x
        linarith
      have hnext_le : nextSq ω ≤ ‖p (t + 1) ω - pStar‖ ^ 2 := by
        dsimp only [nextSq]; split_ifs; exacts [le_rfl, sq_nonneg _]
      have hscaled : 2 * β (t + 1) * (maximinUtility m r E - worstCaseUtility m r E (p t ω)) +
          (nextSq ω - ‖p t ω - pStar‖ ^ 2) ≤
          (n : ℝ) * (β (t + 1)) ^ 2 * D_T ^ 2 +
            4 * β (t + 1) * ∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω) := by
        have hgap := mul_le_mul_of_nonneg_left
          (show maximinUtility m r E - worstCaseUtility m r E (p t ω) -
              2 * ∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω) ≤
              expectedUtility (Etilde t ω) pStar (x t ω) -
                expectedUtility (Etilde t ω) (p t ω) (x t ω) by linarith)
          (show 0 ≤ 2 * β (t + 1) by positivity)
        have hgrad_mul := mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg (β (t + 1)))
        linarith
      have hdiv_β := div_le_div_of_nonneg_right hscaled hβs.le
      refine (le_of_eq ?_).trans (hdiv_β.trans (le_of_eq ?_))
      · dsimp only [L]; field_simp [hβs.ne']
      · dsimp only [Rgood]; field_simp [hβs.ne']
    have hL_bad : ∀ ω, L ω ≤ 2 * (r : ℝ) * C + (n : ℝ) / β (t + 1) := fun ω ↦ by
      have hw_nn : 0 ≤ worstCaseUtility m r E (p t ω) :=
        worstCaseUtility_nonneg_of_mem_hypersimplex (fun k ↦ (hE k).1)
          (hTraj.mem_hypersimplex hn hr_le ht_lt.le ω)
      have hmax_le : maximinUtility m r E ≤ (r : ℝ) * C := maximinUtility_le_mul hn hr_le hE
      have hnext_le : nextSq ω ≤ (n : ℝ) := by
        dsimp only [nextSq]; split_ifs with hlt
        · exact norm_sub_sq_le_of_mem_hypersimplex (hTraj.mem_hypersimplex hn hr_le hlt.le ω)
            hpStar
        · exact Nat.cast_nonneg n
      have hdiv_le : (nextSq ω - ‖p t ω - pStar‖ ^ 2) / β (t + 1) ≤ (n : ℝ) / β (t + 1) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖p t ω - pStar‖]) hβs.le
      dsimp only [L]; linarith
    have hcond_eq : (∫ ω, (∑ k : Fin n, p t ω k * ucbBonus T (δ T) (N t k ω)) ∂μ) =
        ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) ∂μ := by
      rw [integral_finsetSum Finset.univ fun k _ ↦ hpB_int t ht_lt k,
        integral_finsetSum Finset.univ fun k _ ↦ hαB_int t ht_lt k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hb_mH : Measurable[mH t] (fun ω ↦ ucbBonus T (δ T) (N t k ω)) :=
        (measurable_from_nat (f := ucbBonus T (δ T))).comp (Finset.measurable_sum (m := mH t)
          (Finset.range t) fun τ hτ ↦ hα_hist t ht_Ico τ (Finset.mem_range.mp hτ) k)
      have hf_int : Integrable (fun ω ↦ (α t ω k : ℝ)) μ := int_nn_le_anytime
        ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
          (hα_meas t ht_lt k)).aestronglyMeasurable 1 (fun _ ↦ Nat.cast_nonneg _)
        fun ω ↦ by exact_mod_cast (hTraj.action_mem ht_lt ω).1 k
      have hpull := condExp_mul_of_stronglyMeasurable_right hb_mH.stronglyMeasurable
        (hαB_int t ht_lt k) hf_int
      exact (integral_congr_ae (by
        filter_upwards [hp_cond t ht_Ico k, hpull] with ω hp_ω hpull_ω
        simp only [Pi.mul_apply] at hpull_ω
        exact (hpull_ω.trans (by rw [hp_ω])).symm)).trans (integral_condExp (hmH t ht_Ico))
    have hgood_int : (∫ ω in Gt, L ω ∂μ) ≤
        (n : ℝ) * β (t + 1) * D_T ^ 2 +
          4 * ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) ∂μ := by
      refine ((setIntegral_mono_on₀ hL_int.integrableOn hRgood_int.integrableOn (hGt_null t ht_Ico)
        hL_on_good).trans (setIntegral_le_integral hRgood_int
        (Filter.Eventually.of_forall hRgood_nn))).trans_eq ?_
      dsimp only [Rgood]
      rw [integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun k _ ↦ hpB_int t ht_lt k).const_mul 4),
        integral_const, probReal_univ, one_smul, integral_const_mul, hcond_eq]
    have hbad_int : (∫ ω in Gtᶜ, L ω ∂μ) ≤
        2 * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) * (n : ℝ) * δ (t + 1) := by
      have hconst_nn : 0 ≤ 2 * (r : ℝ) * C + (n : ℝ) / β (t + 1) := by positivity
      calc (∫ ω in Gtᶜ, L ω ∂μ)
          ≤ ∫ _ω in Gtᶜ, (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) ∂μ :=
            setIntegral_mono hL_int.integrableOn (integrable_const _).integrableOn hL_bad
        _ = μ.real Gtᶜ * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) := by simp [smul_eq_mul]
        _ ≤ (2 * (n : ℝ) * δ (t + 1)) * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) :=
            mul_le_mul_of_nonneg_right (hGoodCompl t ht_Ico) hconst_nn
        _ = 2 * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) * (n : ℝ) * δ (t + 1) := by ring
    linarith [integral_add_compl₀ (hGt_null t ht_Ico) hL_int, hL_eq, hgood_int, hbad_int]
  have hsum_Ico : 2 * ∑ t ∈ Finset.Ico n T,
        (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) +
      ∑ t ∈ Finset.Ico n T, (a (t + 1) - a t) / β (t + 1) ≤
      (n : ℝ) * D_T ^ 2 * (∑ s ∈ Finset.Icc (n + 1) T, β s) +
      4 * ∑ t ∈ Finset.Ico n T,
        ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) ∂μ +
      2 * ∑ s ∈ Finset.Icc (n + 1) T, (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
    have h1 := Finset.sum_le_sum hslot_Ico
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hbij_β : ∑ t ∈ Finset.Ico n T, (n : ℝ) * β (t + 1) * D_T ^ 2 =
        (n : ℝ) * D_T ^ 2 * ∑ s ∈ Finset.Icc (n + 1) T, β s := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]; omega
      · intro t₁ _ t₂ _ h; omega
      · intro s hs; rw [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _; ring
    have hbij_δ : ∑ t ∈ Finset.Ico n T,
          2 * (2 * (r : ℝ) * C + (n : ℝ) / β (t + 1)) * (n : ℝ) * δ (t + 1) =
        2 * ∑ s ∈ Finset.Icc (n + 1) T, (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]; omega
      · intro t₁ _ t₂ _ h; omega
      · intro s hs; rw [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _; ring
    linarith
  have htele : -(n : ℝ) / β T ≤ ∑ t ∈ Finset.Ico n T, (a (t + 1) - a t) / β (t + 1) := by
    have hbij : ∑ t ∈ Finset.Ico n T, (a t - a (t + 1)) / β (t + 1) =
        ∑ j ∈ Finset.range (T - n), (a (n + j) - a (n + j + 1)) / β (n + j + 1) := by
      refine Finset.sum_bij (fun t _ ↦ t - n) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega
      · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Ico] at ht₁ ht₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨n + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t ht; rw [Finset.mem_Ico] at ht
        have : n + (t - n) = t := by omega
        rw [this]
    have hbound := sum_weighted_diff_le (a := a) (β := β) (B := (n : ℝ)) (n := n) (K := T - n)
      (by omega)
      (fun j hj ↦ hβ_pos (n + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun j hj ↦ hβ_anti (n + j + 1) (by omega) (by omega))
      (fun j hj ↦ ha_le (n + j) (by omega))
    have hT_eq : n + (T - n) = T := by omega
    have haT : a T = 0 := by simp [a]
    rw [hT_eq, haT, sub_zero] at hbound
    have hneg : ∑ t ∈ Finset.Ico n T, (a (t + 1) - a t) / β (t + 1) =
        -(∑ t ∈ Finset.Ico n T, (a t - a (t + 1)) / β (t + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hndiv : -(n : ℝ) / β T = -((n : ℝ) / β T) := neg_div _ _
    linarith
  let Bnd : ℝ :=
    2 * √(2 * (n : ℝ) * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T))
  have hbonus_bound : (∑ t ∈ Finset.Ico n T,
      ∫ ω, (∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) ∂μ) ≤ Bnd := by
    have hαB_sum_int : ∀ t < T,
        Integrable (fun ω ↦ ∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)) μ :=
      fun t ht ↦ integrable_finsetSum Finset.univ fun k _ ↦ hαB_int t ht k
    rw [← integral_finsetSum (Finset.Ico n T) fun t ht ↦
      hαB_sum_int t (Finset.mem_Ico.mp ht).2]
    refine (integral_mono (integrable_finsetSum _ fun t ht ↦
      hαB_sum_int t (Finset.mem_Ico.mp ht).2) (integrable_const Bnd) fun ω ↦ ?_).trans_eq
      (by simp)
    have hIco_sub : Finset.Ico n T ⊆ Finset.range T := fun t ht ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    have hle_range : ∑ t ∈ Finset.Ico n T,
          ∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω) ≤
        ∑ t ∈ Finset.range T,
          ∑ k : Fin n, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω) :=
      Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun t _ _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (ucbBonus_nonneg T (δ T) _)
    refine hle_range.trans ?_
    rw [Finset.sum_comm]
    let Llog : ℝ := 2 * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T)
    have hLlog_nn : 0 ≤ Llog := mul_nonneg zero_le_two (Real.log_pos (by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
      rw [one_lt_div hδT_mem.1]
      linarith [hδT_mem.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith])).le
    calc ∑ k : Fin n, ∑ t ∈ Finset.range T, (α t ω k : ℝ) * ucbBonus T (δ T) (N t k ω)
        ≤ ∑ k : Fin n, 2 * √Llog * √(N T k ω : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ sum_mul_ucbBonus_le (δ T) fun t ht ↦
            (hTraj.action_mem ht ω).1 k
      _ = 2 * √Llog * ∑ k : Fin n, √(N T k ω : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * √Llog * (√(n : ℝ) * √((r : ℝ) * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_sqrt_nat_le_sqrt_mul (hTraj.sum_pullCount_eq ω))
            (by positivity)
      _ = Bnd := by
          dsimp only [Bnd]
          rw [mul_assoc (2 : ℝ), ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (n : ℝ)),
            ← Real.sqrt_mul hLlog_nn]
          dsimp only [Llog]
          congr 2; ring
  have hsum_explore : 2 * ∑ t ∈ Finset.range n,
      (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ) ≤
      2 * (n : ℝ) * (r : ℝ) * C := by
    have hslot_lt : ∀ t ∈ Finset.range n,
        maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ ≤ (r : ℝ) * C := by
      intro t ht
      have ht_lt : t < T := lt_of_lt_of_le (Finset.mem_range.mp ht) (by omega)
      have hw_nn : 0 ≤ ∫ ω, worstCaseUtility m r E (p t ω) ∂μ := integral_nonneg fun ω ↦
        worstCaseUtility_nonneg_of_mem_hypersimplex (fun k ↦ (hE k).1)
          (hTraj.mem_hypersimplex hn hr_le ht_lt.le ω)
      linarith [maximinUtility_le_mul hn hr_le (m := m) hE]
    calc 2 * ∑ t ∈ Finset.range n,
          (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ)
        ≤ 2 * ∑ _t ∈ Finset.range n, ((r : ℝ) * C) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslot_lt) zero_le_two
      _ = 2 * (n : ℝ) * (r : ℝ) * C := by simp; ring
  have hsplit : worstCaseRegret μ m r T E p =
      (∑ t ∈ Finset.range n,
        (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ)) +
      (∑ t ∈ Finset.Ico n T,
        (maximinUtility m r E - ∫ ω, worstCaseUtility m r E (p t ω) ∂μ)) := by
    rw [worstCaseRegret_def, ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ T)]
  have h2R : 2 * worstCaseRegret μ m r T E p ≤
      (n : ℝ) / β T + 2 * (n : ℝ) * (r : ℝ) * C +
      (n : ℝ) * D_T ^ 2 * (∑ s ∈ Finset.Icc (n + 1) T, β s) +
      4 * Bnd +
      2 * ∑ s ∈ Finset.Icc (n + 1) T, (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
    have hndiv : -(n : ℝ) / β T = -((n : ℝ) / β T) := neg_div _ _
    linarith
  rw [maximinUtility_sub_timeAvgWorstCaseReward_eq μ E p hT_pos]
  have hdiv := div_le_div_of_nonneg_right h2R (show (0 : ℝ) ≤ 2 * (T : ℝ) by positivity)
  have hBnd_div : 4 * Bnd / (2 * (T : ℝ)) =
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) := by
    dsimp only [Bnd]
    have hL_nn : 0 ≤ 2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos
      have hlog : 0 < Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) := Real.log_pos (by
        rw [one_lt_div hδT_mem.1]
        linarith [hδT_mem.2, show (2 : ℝ) ≤ (T : ℝ) * ((T : ℝ) + 1) by nlinarith])
      positivity
    rw [show 2 * (n : ℝ) * (r : ℝ) * (T : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) =
      (2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T)) * (T : ℝ) by ring,
      Real.sqrt_mul hL_nn, Real.sqrt_div hL_nn]
    have hsqrtT_ne : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_real_pos).ne'
    have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_real_pos.le
    field_simp [hT_real_pos.ne', hsqrtT_ne]
    rw [sq, hsq]; ring
  have hβT_ne : β T ≠ 0 := (hβ_pos T (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).ne'
  refine (le_of_eq (by field_simp [hT_real_pos.ne'])).trans (hdiv.trans (le_of_eq ?_))
  have hrhs : ((n : ℝ) / β T + 2 * (n : ℝ) * (r : ℝ) * C +
      (n : ℝ) * D_T ^ 2 * (∑ s ∈ Finset.Icc (n + 1) T, β s) + 4 * Bnd +
      2 * ∑ s ∈ Finset.Icc (n + 1) T, (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s) /
      (2 * (T : ℝ)) =
      (n : ℝ) / (2 * β T * (T : ℝ)) + (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * D_T ^ 2 * (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * Bnd / (2 * (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
    field_simp [hT_real_pos.ne', hβT_ne]
  rw [hrhs, hBnd_div]

/-- **Theorem 1(a) (pull-table model, `main.tex:301-399`)**:
running Algorithm 1 for $T \ge n + 2$ slots with nonincreasing positive step sizes $\beta_s$ and
confidence parameters $\delta_s \in (0, 1)$ under pull-indexed $1$-sub-Gaussian reward noise
yields the exact horizon-free regret bound of `main.tex:306`. -/
theorem theorem1a_anytimeUCB_regret_bound {n m r T : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω}
    (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : n + 2 ≤ T)
    (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {C : ℝ} {β δ : ℕ → ℝ}
    (hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s)
    (hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
    (hδ_mem : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
      W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β
      (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α) :
    maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
  have hEtilde_eq : ∀ t ∈ Finset.Ico n T, ∀ k ω,
      anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k =
      anytimeUcbEstimate
        (empiricalMeanFromTable (pullCount (fun τ ↦ α τ ω) t k) (fun τ ↦ E k + η k τ ω))
        (δ (t + 1)) (pullCount (fun τ ↦ α τ ω) t k) := fun t ht k ω ↦ by
    have ht_lt : t < T := (Finset.mem_Ico.mp ht).2
    rw [anytimeUcbEstimateVec_apply,
      empiricalMean_eq_empiricalMeanFromTable (Wtilde := fun τ ↦ E k + η k τ ω)
        (fun τ hτ ↦ (hTraj.action_mem (lt_of_lt_of_le hτ ht_lt.le) ω).1 k)
        (fun τ hτ ↦ hW_table τ (lt_of_lt_of_le hτ ht_lt.le) ω k)]
  refine maximinUtility_sub_timeAvgWorstCaseReward_le_of_goodEvent_bound hm hr_pos hr_le hT hmH
    hβ_pos hβ_anti hδ_mem hδ_anti hE hα_meas hα_hist hp_cond hTraj ?_ ?_
  · intro t ht
    obtain ⟨hn_le, ht_lt⟩ := Finset.mem_Ico.mp ht
    let N : Fin n → Ω → ℕ := fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k
    have hN_meas : ∀ k, Measurable (N k) := fun k ↦ Finset.measurable_sum (Finset.range t)
      fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht_lt.le) k
    have hE_ae : ∀ k, AEMeasurable (fun ω ↦
        anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k) μ := fun k ↦ by
      have heq : (fun ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k) =
          fun ω ↦ (∑ m₀ ∈ Finset.range (T + 1), ((N k) ⁻¹' {m₀}).indicator (fun ω' ↦
            (1 / ((max 1 m₀ : ℕ) : ℝ)) * ∑ τ ∈ Finset.range m₀, (E k + η k τ ω')) ω) +
            anytimeUcbBonus (δ (t + 1)) (N k ω) := by
        ext ω
        rw [hEtilde_eq t ht k ω, anytimeUcbEstimate_eq]
        congr 1
        rw [Finset.sum_eq_single (N k ω) (fun _ _ hm₀ ↦ by simp [Set.indicator_of_notMem,
          Ne.symm hm₀]) (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((hTraj.pullCount_le ht_lt.le ω k).trans ht_lt.le)))).elim)]
        simp [empiricalMeanFromTable_def, Set.indicator_of_mem, N]
      rw [heq]
      refine AEMeasurable.add ?_ (((measurable_from_nat
        (f := anytimeUcbBonus (δ (t + 1)))).comp (hN_meas k)).aemeasurable)
      exact Finset.aemeasurable_fun_sum (Finset.range (T + 1)) fun m₀ _ ↦
        ((Finset.aemeasurable_fun_sum (Finset.range m₀) fun τ _ ↦
          aemeasurable_const.add (h_subG k τ).aemeasurable).const_mul _).indicator
          ((hN_meas k) (measurableSet_singleton m₀))
    rw [show anytimeGoodEvent (δ (t + 1)) E
        (fun k ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k) N =
        ⋂ k : Fin n, ({ω | E k < anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k} ∩
          {ω | anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k -
            2 * anytimeUcbBonus (δ (t + 1)) (N k ω) < E k}) by
      ext ω; simp [mem_anytimeGoodEvent_iff]]
    refine NullMeasurableSet.iInter fun k ↦ ?_
    exact ((hE_ae k).nullMeasurable measurableSet_Ioi).inter
      (((hE_ae k).sub (((measurable_from_nat
        (f := fun m₀ ↦ 2 * anytimeUcbBonus (δ (t + 1)) m₀)).comp (hN_meas k)).aemeasurable)
        ).nullMeasurable measurableSet_Iio)
  · intro t ht
    obtain ⟨hn_le, ht_lt⟩ := Finset.mem_Ico.mp ht
    have hset_eq : anytimeGoodEvent (δ (t + 1)) E
        (fun k ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k)
        (fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k) =
        anytimeGoodEvent (δ (t + 1)) E
          (fun k ω ↦ anytimeUcbEstimate
            (empiricalMeanFromTable (pullCount (fun τ ↦ α τ ω) t k) (fun τ ↦ E k + η k τ ω))
            (δ (t + 1)) (pullCount (fun τ ↦ α τ ω) t k))
          (fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k) := by
      ext ω; simp only [mem_anytimeGoodEvent_iff]
      exact forall_congr' fun k ↦ by rw [hEtilde_eq t ht k ω]
    rw [hset_eq]
    exact measureReal_anytimeGoodEvent_compl_le
      (hδ_mem (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) h_indep h_subG
      (fun k ω ↦ hTraj.one_le_pullCount hn_le ω k)

/-- **Theorem 1(a) (direct time-indexed supermartingale model)**:
establishes the exact regret bound of Theorem 1(a) directly on the time-indexed reward process
$W_t$ and adapted binary action process $\alpha_t$ without a pull-table coupling. -/
theorem theorem1a_anytimeUCB_regret_bound_of_timeIndep {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n)
    (hT : n + 2 ≤ T) (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {C : ℝ} {β δ : ℕ → ℝ}
    (hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s)
    (hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
    (hδ_mem : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β
      (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α) :
    maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p ≤
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s := by
  refine maximinUtility_sub_timeAvgWorstCaseReward_le_of_goodEvent_bound hm hr_pos hr_le hT hmH
    hβ_pos hβ_anti hδ_mem hδ_anti hE hα_meas hα_hist hp_cond hTraj ?_ ?_
  · intro t ht
    obtain ⟨_, ht_lt⟩ := Finset.mem_Ico.mp ht
    let N : Fin n → Ω → ℕ := fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k
    have hN_meas : ∀ k, Measurable (N k) := fun k ↦ Finset.measurable_sum (Finset.range t)
      fun τ hτ ↦ hα_meas τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht_lt.le) k
    have hE_meas : ∀ k, Measurable (fun ω ↦
        anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k) := fun k ↦ by
      simp only [anytimeUcbEstimateVec_apply, anytimeUcbEstimate_eq, empiricalMean_def]
      refine ((measurable_const.div ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
        ((measurable_from_nat (f := fun v : ℕ ↦ max 1 v)).comp (hN_meas k)))).mul
        (Finset.measurable_sum (Finset.range t) fun τ hτ ↦
          have hτT := lt_of_lt_of_le (Finset.mem_range.mp hτ) ht_lt.le
          ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp (hα_meas τ hτT k)).mul
            (hW_meas τ hτT k))).add
        ((measurable_from_nat (f := anytimeUcbBonus (δ (t + 1)))).comp (hN_meas k))
    rw [show anytimeGoodEvent (δ (t + 1)) E
        (fun k ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k) N =
        ⋂ k : Fin n, ({ω | E k < anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k} ∩
          {ω | anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k -
            2 * anytimeUcbBonus (δ (t + 1)) (N k ω) < E k}) by
      ext ω; simp [mem_anytimeGoodEvent_iff]]
    refine (MeasurableSet.iInter fun k ↦ ?_).nullMeasurableSet
    exact (hE_meas k measurableSet_Ioi).inter
      (((hE_meas k).sub ((measurable_from_nat
        (f := fun m₀ ↦ 2 * anytimeUcbBonus (δ (t + 1)) m₀)).comp (hN_meas k)))
        measurableSet_Iio)
  · intro t ht
    obtain ⟨hn_le, ht_lt⟩ := Finset.mem_Ico.mp ht
    exact measureReal_anytimeGoodEvent_timeIndexed_compl_le ht_lt
      (hδ_mem (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun τ hτ ω ↦ hTraj.action_mem hτ ω)
      (fun k ω ↦ hTraj.one_le_pullCount hn_le ω k)
      hα_meas hW_meas hW_indep hW_subG

private theorem ergodicAvg_le_timeAvg_gap {n m r T : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω}
    (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : n + 2 ≤ T)
    (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {β : ℕ → ℝ} {E : Fin n → ℝ}
    {Etilde : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β Etilde p x α) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      maximinUtility m r E - timeAvgWorstCaseReward μ m r T E p := by
  have hn : 0 < n := lt_of_lt_of_le hr_pos hr_le
  have hT_pos : 0 < T := by omega
  rw [maximinUtility_sub_timeAvgWorstCaseReward_eq μ E p hT_pos]
  refine maximinUtility_sub_integral_ergodicAvg_le hT_pos E (fun t ht k ↦ ?_)
    (fun t ht ω ↦ hTraj.mem_hypersimplex hn hr_le ht.le ω)
  by_cases hlt : t < n
  · rw [show (fun ω ↦ p t ω k) = fun ω ↦ (α t ω k : ℝ) from
      funext fun ω ↦ (hTraj.1 t hlt ω).2.2 k]
    exact ((measurable_from_nat (f := fun v : ℕ ↦ (v : ℝ))).comp
      (hα_meas t ht k)).aestronglyMeasurable
  · have ht_Ico : t ∈ Finset.Ico n T := Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hlt, ht⟩
    exact ((stronglyMeasurable_condExp (m := mH t) (μ := μ)).mono
      (hmH t ht_Ico)).aestronglyMeasurable.congr (hp_cond t ht_Ico k)

/-- **Ergodic-average corollary of Theorem 1(a) (pull-table model)**. -/
theorem theorem1a_anytimeUCB_ergodicAvg_bound {n m r T : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mH : ℕ → MeasurableSpace Ω}
    (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n) (hT : n + 2 ≤ T)
    (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {C : ℝ} {β δ : ℕ → ℝ}
    (hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s)
    (hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
    (hδ_mem : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    {η : Fin n → ℕ → Ω → ℝ} (h_indep : ∀ k : Fin n, iIndepFun (η k) μ)
    (h_subG : ∀ k : Fin n, ∀ τ, HasSubgaussianMGF (η k τ) 1 μ)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hW_table : ∀ t < T, ∀ ω k, α t ω k = 1 →
      W t ω k = E k + η k (pullCount (fun τ ↦ α τ ω) t k) ω)
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β
      (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s :=
  (ergodicAvg_le_timeAvg_gap hr_pos hr_le hT hmH hα_meas hp_cond hTraj).trans
    (theorem1a_anytimeUCB_regret_bound hm hr_pos hr_le hT hmH hβ_pos hβ_anti hδ_mem hδ_anti hE
      h_indep h_subG hW_table hα_meas hα_hist hp_cond hTraj)

/-- **Ergodic-average corollary of Theorem 1(a) (direct time-indexed model)**. -/
theorem theorem1a_anytimeUCB_ergodicAvg_bound_of_timeIndep {n m r T : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mH : ℕ → MeasurableSpace Ω} (hm : 2 ≤ m) (hr_pos : 0 < r) (hr_le : r ≤ n)
    (hT : n + 2 ≤ T) (hmH : ∀ t ∈ Finset.Ico n T, mH t ≤ m0) {C : ℝ} {β δ : ℕ → ℝ}
    (hβ_pos : ∀ s ∈ Finset.Icc (n + 1) T, 0 < β s)
    (hβ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → β (s + 1) ≤ β s)
    (hδ_mem : ∀ s ∈ Finset.Icc (n + 1) T, δ s ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_anti : ∀ s, n + 1 ≤ s → s + 1 ≤ T → δ (s + 1) ≤ δ s)
    {E : Fin n → ℝ} (hE : ∀ k, E k ∈ Set.Icc 0 C)
    {W : ℕ → Ω → Fin n → ℝ} {p : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {x α : ℕ → Ω → Fin n → ℕ}
    (hα_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ α t ω k))
    (hα_hist : ∀ t ∈ Finset.Ico n T, ∀ τ < t, ∀ k, Measurable[mH t] (fun ω ↦ α τ ω k))
    (hW_meas : ∀ t < T, ∀ k, Measurable (fun ω ↦ W t ω k))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    (hp_cond : ∀ t ∈ Finset.Ico n T, ∀ k,
      μ[fun ω ↦ (α t ω k : ℝ) | mH t] =ᵐ[μ] fun ω ↦ p t ω k)
    (hTraj : IsAnytimeUCBTrajectory m r T β
      (fun t ω ↦ anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t) p x α) :
    maximinUtility m r E -
        (∫ ω, worstCaseUtility m r E ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, p t ω) ∂μ) ≤
      (n : ℝ) / (2 * β T * (T : ℝ)) +
      (n : ℝ) * (r : ℝ) * C / (T : ℝ) +
      (n : ℝ) * (anytimeGradBoundD C δ T) ^ 2 *
        (∑ s ∈ Finset.Icc (n + 1) T, β s) / (2 * (T : ℝ)) +
      4 * √(2 * (n : ℝ) * (r : ℝ) * Real.log ((T : ℝ) * ((T : ℝ) + 1) / δ T) / (T : ℝ)) +
      (1 / (T : ℝ)) * ∑ s ∈ Finset.Icc (n + 1) T,
        (2 * (r : ℝ) * C + (n : ℝ) / β s) * (n : ℝ) * δ s :=
  (ergodicAvg_le_timeAvg_gap hr_pos hr_le hT hmH hα_meas hp_cond hTraj).trans
    (theorem1a_anytimeUCB_regret_bound_of_timeIndep hm hr_pos hr_le hT hmH hβ_pos hβ_anti
      hδ_mem hδ_anti hE hα_meas hα_hist hW_meas hW_indep hW_subG hp_cond hTraj)

end Papers.arxiv_2402_05300

end
