module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.MainUpperBound
public import PaperLib.Probability.Decision.OnlineRegret.Hedge

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Tradeoff Mixing via Doubling Grid and Hedge

Formalizes adaptive `κ` selection over `{2 ^ i}_{i=0}^K` (`sec_main_results.tex:69-70`) for
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_04033.doublingGridCount`,
  `Papers.arxiv_2403_04033.doublingGrid_stepTradeoff_factor_two`
- `Papers.arxiv_2403_04033.adaptiveKappaHedgeDist`,
  `Papers.arxiv_2403_04033.isSupportedProbMeasure_adaptiveKappaHedgeDist`,
  `Papers.arxiv_2403_04033.adaptiveKappaHedge_regret_le`,
  `Papers.arxiv_2403_04033.adaptiveKappaHedge_constrained_regret_bound`
- `Papers.arxiv_2403_04033.exists_nontrivial_adaptiveKappa_witness_fin2`
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Doubling Grid and Adaptive `κ` Hedge Mixture -/

/-- Number of doubling steps `K = max 1 (Nat.log 2 T + 1)` for `{2 ^ i}_{i=0}^K`
(`sec_main_results.tex:70`). -/
def doublingGridCount (T : ℕ) : ℕ := max 1 (Nat.log 2 T + 1)

/-- Definitional expansion of `doublingGridCount`. -/
theorem doublingGridCount_def (T : ℕ) : doublingGridCount T = max 1 (Nat.log 2 T + 1) := by rfl

/-- `doublingGridCount T` is always at least `1`. -/
theorem one_le_doublingGridCount (T : ℕ) : 1 ≤ doublingGridCount T := le_max_left 1 _

/-- For every horizon `T : ℕ`, `Real.sqrt T < (2 : ℝ) ^ doublingGridCount T`. -/
theorem sqrt_lt_two_pow_doublingGridCount (T : ℕ) :
    Real.sqrt T < (2 : ℝ) ^ doublingGridCount T := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ doublingGridCount T := by positivity
  rw [Real.sqrt_lt' hpos]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have h1 : (T : ℝ) < (2 : ℝ) ^ doublingGridCount T := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) T).trans_le
        (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ doublingGridCount T := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith

private lemma nat_add_two_le_two_pow_sq : ∀ {n : ℕ}, 1 ≤ n → n + 2 ≤ (2 ^ n) ^ 2
  | 0, hn => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := nat_add_two_le_two_pow_sq (n := n + 1) (by omega)
    have hge : 1 ≤ (2 ^ (n + 1)) ^ 2 := Nat.one_le_pow _ _ (by norm_num)
    calc (n + 2) + 2 = (n + 1 + 2) + 1 := by ring
      _ ≤ (2 ^ (n + 1)) ^ 2 + (2 ^ (n + 1)) ^ 2 := Nat.add_le_add ih hge
      _ ≤ 4 * (2 ^ (n + 1)) ^ 2 := by omega
      _ = (2 ^ (n + 2)) ^ 2 := by rw [pow_succ]; ring

/-- For `2 ≤ T`, `Real.log (doublingGridCount T + 1) ≤ 2 * Real.log T`. -/
theorem log_doublingGridCount_add_one_le {T : ℕ} (hT : 2 ≤ T) :
    Real.log ((doublingGridCount T + 1 : ℕ) : ℝ) ≤ 2 * Real.log (T : ℝ) := by
  have hcard : doublingGridCount T + 1 ≤ T ^ 2 := by
    rw [doublingGridCount_def, max_eq_right (by omega : 1 ≤ Nat.log 2 T + 1)]
    exact (nat_add_two_le_two_pow_sq (Nat.log_pos (by norm_num) hT)).trans
      (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 2)
  calc Real.log ((doublingGridCount T + 1 : ℕ) : ℝ)
      ≤ Real.log ((T : ℝ) ^ 2) := Real.log_le_log (by positivity) (by exact_mod_cast hcard)
    _ = 2 * Real.log (T : ℝ) := by rw [Real.log_pow]; norm_num

/-- Every `κ ∈ [1, √T]` is bracketed by a grid point `2 ^ i` with `κ ≤ 2 ^ i ≤ 2 * κ`. -/
theorem exists_doublingGrid_mem_Icc (T : ℕ) {κ : ℝ} (hκ : κ ∈ Set.Icc (1 : ℝ) (Real.sqrt T)) :
    ∃ i : Fin (doublingGridCount T + 1), κ ≤ (2 : ℝ) ^ (i : ℕ) ∧ (2 : ℝ) ^ (i : ℕ) ≤ 2 * κ := by
  set K := doublingGridCount T
  let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ κ ≤ (2 : ℝ) ^ (i : ℕ)
  have hK_mem : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ.2.trans (sqrt_lt_two_pow_doublingGridCount T).le⟩
  let i := S.min' ⟨_, hK_mem⟩
  refine ⟨i, (Finset.mem_filter.mp (Finset.min'_mem S ⟨_, hK_mem⟩)).2, ?_⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
  · rw [hi0, pow_zero]; linarith [hκ.1]
  · let j : Fin (K + 1) := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    have hj_lt : (2 : ℝ) ^ (j : ℕ) < κ := by
      by_contra hnot
      exact not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.sub_lt hi_pos Nat.one_pos))
        (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hnot⟩))
    rw [(Nat.sub_add_cancel hi_pos).symm, pow_succ']; linarith

private lemma stepTradeoff_sum_bracket_le {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    {T : ℕ} {κ W : ℝ} (pTilde p_κ : ℕ → Measure A)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (F_seq : ℕ → Set (A × X → ℝ))
    (x : ℕ → X) (i : Fin (doublingGridCount T + 1)) (hge : κ ≤ (2 : ℝ) ^ (i : ℕ))
    (hle : (2 : ℝ) ^ (i : ℕ) ≤ 2 * κ) (hW : 0 ≤ W) (hmin : ∀ t < T,
      stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_cand t i) (F_seq t) (x t) ≤
        stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_κ t) (F_seq t) (x t)) :
    (∑ t ∈ Finset.range T,
        stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_cand t i) (F_seq t) (x t)) +
        (2 : ℝ) ^ (i : ℕ) * W ≤
      (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p_κ t) (F_seq t) (x t)) +
        2 * κ * W := by
  have hsum : ∑ t ∈ Finset.range T,
      stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_cand t i) (F_seq t) (x t) ≤
      ∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p_κ t) (F_seq t) (x t) :=
    Finset.sum_le_sum fun t ht ↦ (hmin t (Finset.mem_range.mp ht)).trans
      (stepTradeoff_antitone_kappa ℓ hge (pTilde t) (p_κ t) (F_seq t) (x t))
  linarith [mul_le_mul_of_nonneg_right hle hW]

/-- **Doubling-grid factor-2 theorem (`sec_main_results.tex:70`)**: for `κ ∈ [1, √T]` and `0 ≤ W`,
some grid point `2 ^ i ∈ [κ, 2 * κ]` achieves cumulative `stepTradeoff + 2 * κ * W`. -/
theorem doublingGrid_stepTradeoff_factor_two {A X Y : Type*} [MeasurableSpace A]
    (ℓ : A → X → Y → ℝ) {T : ℕ} {κ W : ℝ} (pTilde p_κ : ℕ → Measure A)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A)
    (F_seq : ℕ → Set (A × X → ℝ)) (x : ℕ → X)
    (hκ : κ ∈ Set.Icc (1 : ℝ) (Real.sqrt T)) (hW : 0 ≤ W)
    (hmin : ∀ t < T, ∀ i : Fin (doublingGridCount T + 1),
      stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_cand t i) (F_seq t) (x t) ≤
        stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_κ t) (F_seq t) (x t)) :
    ∃ i : Fin (doublingGridCount T + 1),
      κ ≤ (2 : ℝ) ^ (i : ℕ) ∧ (2 : ℝ) ^ (i : ℕ) ≤ 2 * κ ∧
      (∑ t ∈ Finset.range T,
          stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t) (p_cand t i) (F_seq t) (x t)) +
          (2 : ℝ) ^ (i : ℕ) * W ≤
        (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p_κ t) (F_seq t) (x t)) +
          2 * κ * W := by
  obtain ⟨i, hge, hle⟩ := exists_doublingGrid_mem_Icc T hκ
  exact ⟨i, hge, hle, stepTradeoff_sum_bracket_le ℓ pTilde p_κ p_cand F_seq x i hge hle hW
    fun t ht ↦ hmin t ht i⟩

/-- Hedge mixture weights over `Fin (doublingGridCount T + 1)` with `uniformPMF` and
`optimalHedgeRate (K + 1) T 0 1`. -/
noncomputable def adaptiveKappaHedgeWeights {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ) :
    PMF (Fin (doublingGridCount T + 1)) :=
  let K := doublingGridCount T
  ProbabilityTheory.hedgeForecaster (ProbabilityTheory.uniformPMF (Fin (K + 1)))
    (fun s i ↦ ∫ a, ℓ a (x s) (y s) ∂(p_cand s i))
    (ProbabilityTheory.optimalHedgeRate (K + 1) T 0 1) t

/-- Definitional expansion of `adaptiveKappaHedgeWeights`. -/
theorem adaptiveKappaHedgeWeights_def {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ) :
    adaptiveKappaHedgeWeights T ℓ x y p_cand t =
      ProbabilityTheory.hedgeForecaster
        (ProbabilityTheory.uniformPMF (Fin (doublingGridCount T + 1)))
        (fun s i ↦ ∫ a, ℓ a (x s) (y s) ∂(p_cand s i))
        (ProbabilityTheory.optimalHedgeRate (doublingGridCount T + 1) T 0 1) t := by rfl

/-- Adaptive-`κ` Hedge mixture distribution over `p_cand t i` (`sec_main_results.tex:70`). -/
noncomputable def adaptiveKappaHedgeDist {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ) : Measure A :=
  let q_t := adaptiveKappaHedgeWeights T ℓ x y p_cand t
  ∑ i : Fin (doublingGridCount T + 1), ENNReal.ofReal (q_t i).toReal • p_cand t i

/-- Definitional expansion of `adaptiveKappaHedgeDist`. -/
theorem adaptiveKappaHedgeDist_def {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ) :
    adaptiveKappaHedgeDist T ℓ x y p_cand t =
      ∑ i : Fin (doublingGridCount T + 1),
        ENNReal.ofReal (adaptiveKappaHedgeWeights T ℓ x y p_cand t i).toReal •
          p_cand t i := by rfl

private lemma finset_sum_smul_measure_apply {A ι : Type*} [MeasurableSpace A]
    (s : Finset ι) (c : ι → ℝ≥0∞) (μ : ι → Measure A) (S : Set A) :
    (∑ i ∈ s, c i • μ i) S = ∑ i ∈ s, c i * μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, FunLike.coe_add, Pi.add_apply,
        smul_apply, smul_eq_mul, ih]

/-- If every `p_cand t i` is supported on `P_t`, so is `adaptiveKappaHedgeDist`. -/
theorem isSupportedProbMeasure_adaptiveKappaHedgeDist {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ) (P_t : Set A)
    (hp : ∀ i : Fin (doublingGridCount T + 1), IsSupportedProbMeasure (p_cand t i) P_t) :
    IsSupportedProbMeasure (adaptiveKappaHedgeDist T ℓ x y p_cand t) P_t := by
  set q_t := adaptiveKappaHedgeWeights T ℓ x y p_cand t
  have hprob : IsProbabilityMeasure (adaptiveKappaHedgeDist T ℓ x y p_cand t) := by
    refine ⟨?_⟩; rw [adaptiveKappaHedgeDist_def, finset_sum_smul_measure_apply]
    calc ∑ i : Fin (doublingGridCount T + 1), ENNReal.ofReal (q_t i).toReal * p_cand t i Set.univ
        = ∑ i : Fin (doublingGridCount T + 1), q_t i := Finset.sum_congr rfl fun i _ ↦ by
            have : IsProbabilityMeasure (p_cand t i) := (isSupportedProbMeasure_iff.mp (hp i)).1
            rw [measure_univ, mul_one, ENNReal.ofReal_toReal (q_t.apply_ne_top i)]
      _ = ∑' i : Fin (doublingGridCount T + 1), q_t i :=
            (tsum_fintype (L := SummationFilter.unconditional _) q_t).symm
      _ = 1 := q_t.tsum_coe
  refine isSupportedProbMeasure_iff.mpr ⟨hprob, ?_⟩
  rw [adaptiveKappaHedgeDist_def, finset_sum_smul_measure_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [(isSupportedProbMeasure_iff.mp (hp i)).2, mul_zero]

/-- Playing from `P_t` (e.g. via `adaptiveKappaHedgeDist`) preserves safety on every round `t < T`
with probability at least `1 - δ`. -/
theorem adaptiveKappaHedge_safe_prob {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {A_set A₀ : Set A}
    {F : Set (A × X → ℝ)} {fStar : A × X → ℝ} {T : ℕ} {δ regOR : ℝ}
    {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - δ ≤ P.real {ω | ∀ t < T, IsSafeAction fStar (a t ω) (x t ω)} :=
  pessimistic_trajectory_safe_prob P hfStar hOR ha_pess

/-- Expected loss under `adaptiveKappaHedgeDist` equals the `adaptiveKappaHedgeWeights`-weighted
sum of expert expected losses. -/
theorem integral_adaptiveKappaHedgeDist {A X Y : Type*} [MeasurableSpace A]
    (T : ℕ) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A) (t : ℕ)
    (hint : ∀ i : Fin (doublingGridCount T + 1),
      Integrable (fun a ↦ ℓ a (x t) (y t)) (p_cand t i)) :
    ∫ a, ℓ a (x t) (y t) ∂(adaptiveKappaHedgeDist T ℓ x y p_cand t) =
      ∑ i : Fin (doublingGridCount T + 1),
        (adaptiveKappaHedgeWeights T ℓ x y p_cand t i).toReal *
          ∫ a, ℓ a (x t) (y t) ∂(p_cand t i) := by
  rw [adaptiveKappaHedgeDist_def, integral_finsetSum_measure
    (fun i _ ↦ (hint i).smul_measure ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, smul_eq_mul]

/-- **Adaptive-`κ` Hedge external regret bound (`sec_main_results.tex:70`)**: for `2 ≤ T` and
`[0, 1]`-valued losses on `P_t t`, cumulative expected loss under `adaptiveKappaHedgeDist` exceeds
every grid expert `i` by at most `√(T * log (K + 1) / 2) ≤ √(T * log T)`. -/
theorem adaptiveKappaHedge_regret_le {A X Y : Type*} [MeasurableSpace A]
    {T : ℕ} (hT : 2 ≤ T) (ℓ : A → X → Y → ℝ) (x : ℕ → X) (y : ℕ → Y) (P_t : ℕ → Set A)
    (p_cand : ℕ → Fin (doublingGridCount T + 1) → Measure A)
    (hp : ∀ t < T, ∀ i : Fin (doublingGridCount T + 1), IsSupportedProbMeasure (p_cand t i) (P_t t))
    (hℓ_meas : ∀ t < T, ∀ i : Fin (doublingGridCount T + 1),
      AEStronglyMeasurable (fun a ↦ ℓ a (x t) (y t)) (p_cand t i))
    (hℓ_Icc : ∀ t < T, ∀ a ∈ P_t t, ℓ a (x t) (y t) ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin (doublingGridCount T + 1)) :
    (∑ t ∈ Finset.range T,
        ∫ a, ℓ a (x t) (y t) ∂(adaptiveKappaHedgeDist T ℓ x y p_cand t)) -
        (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t) (y t) ∂(p_cand t i)) ≤
      Real.sqrt ((T : ℝ) * Real.log ((doublingGridCount T + 1 : ℕ) : ℝ) / 2) ∧
    (∑ t ∈ Finset.range T,
        ∫ a, ℓ a (x t) (y t) ∂(adaptiveKappaHedgeDist T ℓ x y p_cand t)) -
        (∑ t ∈ Finset.range T, ∫ a, ℓ a (x t) (y t) ∂(p_cand t i)) ≤
      Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) := by
  let K := doublingGridCount T
  let expertLoss : ℕ → Fin (K + 1) → ℝ := fun s j ↦ ∫ a, ℓ a (x s) (y s) ∂(p_cand s j)
  have hint : ∀ t < T, ∀ j : Fin (K + 1), Integrable (fun a ↦ ℓ a (x t) (y t)) (p_cand t j) :=
    fun t ht j ↦ by
      have : IsProbabilityMeasure (p_cand t j) := (isSupportedProbMeasure_iff.mp (hp t ht j)).1
      refine Integrable.of_bound (hℓ_meas t ht j) 1
        ((ae_mem_of_isSupportedProbMeasure (hp t ht j)).mono fun a ha ↦ ?_)
      have hm := hℓ_Icc t ht a ha; rw [Real.norm_of_nonneg hm.1]; exact hm.2
  have hexp_Icc : ∀ t < T, ∀ j : Fin (K + 1), expertLoss t j ∈ Set.Icc (0 : ℝ) 1 := fun t ht j ↦ by
    have : IsProbabilityMeasure (p_cand t j) := (isSupportedProbMeasure_iff.mp (hp t ht j)).1
    have hae := ae_mem_of_isSupportedProbMeasure (hp t ht j)
    refine ⟨integral_nonneg_of_ae (hae.mono fun a ha ↦ (hℓ_Icc t ht a ha).1), ?_⟩
    simpa [integral_const, probReal_univ] using integral_mono_ae (hint t ht j)
      (integrable_const (1 : ℝ)) (hae.mono fun a ha ↦ (hℓ_Icc t ht a ha).2)
  have hcard : 2 ≤ Fintype.card (Fin (K + 1)) := by
    rw [Fintype.card_fin]; have := one_le_doublingGridCount T; omega
  have hreg := ProbabilityTheory.externalRegret_hedgeForecaster_optimalHedgeRate_le
    (E := Fin (K + 1)) (by omega : 1 ≤ T) hcard (zero_lt_one : (0 : ℝ) < 1) hexp_Icc
  have hsub := (ProbabilityTheory.sub_cumExpertLoss_le_externalRegret expertLoss _ T i).trans hreg
  have hlearner : ∑ t ∈ Finset.range T,
      ∫ a, ℓ a (x t) (y t) ∂(adaptiveKappaHedgeDist T ℓ x y p_cand t) =
      ProbabilityTheory.cumLearnerLoss expertLoss
        (adaptiveKappaHedgeWeights T ℓ x y p_cand) T := by
    rw [ProbabilityTheory.cumLearnerLoss_def]
    exact Finset.sum_congr rfl fun t ht ↦
      integral_adaptiveKappaHedgeDist T ℓ x y p_cand t (hint t (Finset.mem_range.mp ht))
  have hexp_eq : ∑ t ∈ Finset.range T, ∫ a, ℓ a (x t) (y t) ∂(p_cand t i) =
      ProbabilityTheory.cumExpertLoss expertLoss T i := by rw [ProbabilityTheory.cumExpertLoss_def]
  rw [hlearner, hexp_eq]
  simp only [sub_zero, one_mul, Fintype.card_fin] at hsub
  refine ⟨hsub, hsub.trans (Real.sqrt_le_sqrt ?_)⟩
  have hlog := log_doublingGridCount_add_one_le hT
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  calc (T : ℝ) * Real.log ((K + 1 : ℕ) : ℝ) / 2
      ≤ (T : ℝ) * (2 * Real.log (T : ℝ)) / 2 := by gcongr
    _ = (T : ℝ) * Real.log (T : ℝ) := by ring

private lemma measureReal_compl_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    P.real Eᶜ = 1 - P.real E := by
  have h := measureReal_inter_add_sdiff (μ := P) (s := Set.univ) hE
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, probReal_univ] at h; linarith

private lemma measureReal_inter₃_ge_ext {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ E₃ : Set Ω} {δ₁ δ₂ δ₃ : ℝ} (hE₁ : MeasurableSet E₁)
    (hE₃ : MeasurableSet E₃) (h₁ : 1 - δ₁ ≤ P.real E₁) (h₂ : 1 - δ₂ ≤ P.real E₂)
    (h₃ : 1 - δ₃ ≤ P.real E₃) : 1 - δ₁ - δ₂ - δ₃ ≤ P.real (E₁ ∩ E₂ ∩ E₃) := by
  have h12 : 1 - δ₁ - δ₂ ≤ P.real (E₁ ∩ E₂) := by
    have hs := measureReal_inter_add_sdiff (μ := P) (s := E₂) hE₁
    have hd : P.real (E₂ \ E₁) ≤ P.real E₁ᶜ := measureReal_mono fun _ h ↦ h.2
    rw [Set.inter_comm]; linarith [measureReal_compl_eq (P := P) hE₁]
  have hs := measureReal_inter_add_sdiff (μ := P) (s := E₁ ∩ E₂) hE₃
  have hd : P.real ((E₁ ∩ E₂) \ E₃) ≤ P.real E₃ᶜ := measureReal_mono fun _ h ↦ h.2
  linarith [measureReal_compl_eq (P := P) hE₃]

private lemma azuma_loss_prob_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Z M : ℕ → Ω → ℝ} {T : ℕ} {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hZ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (Z t))
    (hZ_bdd : ∀ t < T, ∀ ω, Z t ω ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∑ t ∈ Finset.range T, (Z t ω - M t ω) ≤
        Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
  let D : ℕ → Ω → ℝ := fun t ω ↦ if t < T then Z t ω - P[Z t | ℱ t] ω else 0
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ t ∈ Finset.range n, D t ω
  have hZ_int : ∀ t < T, Integrable (Z t) P := fun t ht ↦
    Integrable.of_bound ((hZ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hZ_bdd t ht ω).1]; exact (hZ_bdd t ht ω).2)
  have hD_bdd : ∀ t < T, ∀ᵐ ω ∂P, |D t ω| ≤ 1 := fun t ht ↦ by
    have hlo : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P] P[Z t | ℱ t] := by
      simpa [condExp_const (ℱ.le t)] using condExp_mono (m := ℱ t) (integrable_const 0)
        (hZ_int t ht) (Filter.Eventually.of_forall fun ω ↦ (hZ_bdd t ht ω).1)
    have hhi : P[Z t | ℱ t] ≤ᵐ[P] fun _ : Ω ↦ (1 : ℝ) := by
      simpa [condExp_const (ℱ.le t)] using condExp_mono (m := ℱ t) (hZ_int t ht)
        (integrable_const 1) (Filter.Eventually.of_forall fun ω ↦ (hZ_bdd t ht ω).2)
    filter_upwards [hlo, hhi] with ω h1 h2
    simp only [D, ht, ↓reduceIte]
    exact abs_le.mpr ⟨by linarith [(hZ_bdd t ht ω).1], by linarith [(hZ_bdd t ht ω).2]⟩
  have hD_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω from funext fun ω ↦ by simp [D, ht]]
      exact (hZ_meas t ht).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ t)))
    · rw [show D t = 0 from funext fun ω ↦ by simp [D, ht]]; exact stronglyMeasurable_const
  have hD_int : ∀ t, Integrable (D t) P := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω from funext fun ω ↦ by simp [D, ht]]
      exact (hZ_int t ht).sub integrable_condExp
    · rw [show D t = 0 from funext fun ω ↦ by simp [D, ht]]; exact integrable_zero _ _ _
  have hD_cond : ∀ t, P[D t | ℱ t] ≤ᵐ[P] fun _ ↦ (0 : ℝ) := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω from funext fun ω ↦ by simp [D, ht]]
      filter_upwards [condExp_sub (hZ_int t ht) integrable_condExp (ℱ t),
        condExp_condExp_of_le (le_rfl : ℱ t ≤ ℱ t) (ℱ.le t) (f := Z t)] with ω h1 h2
      have h1' : P[fun ω' ↦ Z t ω' - P[Z t | ℱ t] ω' | ℱ t] ω =
          P[Z t | ℱ t] ω - P[P[Z t | ℱ t] | ℱ t] ω := h1
      rw [h1', h2, sub_self]
    · rw [show D t = 0 from funext fun ω ↦ by simp [D, ht], condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hSup : Supermartingale X ℱ P := by
    simpa only [X, mul_zero, sub_zero] using
      supermartingale_sum_sub_mul_of_condExp_le hD_meas hD_int hD_cond
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · exact ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith [hδ.1], fun _ _ ↦ by simp⟩
  · set ε : ℝ := Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
    have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
    have hstep : ∀ k < T, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ 1 := fun k hk ↦
      (hD_bdd k hk).mono fun _ hω ↦ by simpa only [X, Finset.sum_range_succ, add_sub_cancel_left]
    have htail : P.real {ω | ε ≤ X T ω - X 0 ω} ≤ δ := by
      refine (hSup.measureReal_sub_ge_le_exp_const zero_le_one T hstep (by positivity)).trans_eq ?_
      have hden : 2 * (T : ℝ) * (1 : ℝ) ^ 2 ≠ 0 := by positivity
      have hsq : ε ^ 2 = 2 * (T : ℝ) * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
      rw [show -ε ^ 2 / (2 * (T : ℝ) * (1 : ℝ) ^ 2) = Real.log δ by
        rw [hsq, one_div, Real.log_inv]; field_simp [hden], Real.exp_log hδ.1]
    let S : Set Ω := {ω | X T ω < ε}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt ((hSup.1 T).mono (ℱ.le T)).measurable measurable_const
    have hS_prob : 1 - δ ≤ P.real S := by
      have hc := measureReal_compl_eq (P := P) hS_meas
      rw [show Sᶜ = {ω | ε ≤ X T ω - X 0 ω} by ext ω; simp [S, X]] at hc; linarith
    have hae_cond : ∀ᵐ ω ∂P, ∀ t < T, P[Z t | ℱ t] ω = M t ω :=
      ((ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr
        fun t ht ↦ hcond t (Finset.mem_range.mp ht)).mono fun ω hω t ht ↦
          hω t (Finset.mem_range.mpr ht)
    obtain ⟨N, hsubN, hmeasN, hnullN⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_cond)
    refine ⟨S ∩ Nᶜ, hS_meas.inter hmeasN.compl, ?_, fun ω ⟨hωS, hωN⟩ ↦ ?_⟩
    · have hN_real : P.real N = 0 := by rw [measureReal_def, hnullN, ENNReal.toReal_zero]
      have hc := measureReal_compl_eq (P := P) (hS_meas.inter hmeasN.compl)
      have hcS := measureReal_compl_eq (P := P) hS_meas
      have hu := measureReal_union_le (μ := P) Sᶜ N
      rw [show (S ∩ Nᶜ)ᶜ = Sᶜ ∪ N by ext ω; simp [or_comm]] at hc; linarith
    · have hωM : ∀ t < T, P[Z t | ℱ t] ω = M t ω := fun t ht ↦ by
        by_contra hnot; exact hωN (hsubN fun hall ↦ hnot (hall t ht))
      exact (Finset.sum_congr rfl fun t ht ↦ by
        have ht' := Finset.mem_range.mp ht; simp only [D, ht', ↓reduceIte, hωM t ht'] :
        ∑ t ∈ Finset.range T, (Z t ω - M t ω) = X T ω).trans_le (le_of_lt hωS)

private lemma bddAbove_range_integral_sub_unit {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {pTilde p : Measure A} {x : X}
    (hpTilde : IsSupportedProbMeasure pTilde A_set) (hp : IsSupportedProbMeasure p A_set)
    (hℓ : ∀ a ∈ A_set, ∀ y : Y, ℓ a x y ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) := by
  have : IsProbabilityMeasure pTilde := (isSupportedProbMeasure_iff.mp hpTilde).1
  have : IsProbabilityMeasure p := (isSupportedProbMeasure_iff.mp hp).1
  refine ⟨2, ?_⟩; rintro _ ⟨y, rfl⟩; dsimp only
  have h1 : ‖∫ a, ℓ a x y ∂p‖ ≤ 1 * p.real Set.univ :=
    norm_integral_le_of_norm_le_const ((ae_mem_of_isSupportedProbMeasure hp).mono fun a ha ↦ by
      rw [Real.norm_of_nonneg (hℓ a ha y).1]; exact (hℓ a ha y).2)
  have h2 : ‖∫ a, ℓ a x y ∂pTilde‖ ≤ 1 * pTilde.real Set.univ :=
    norm_integral_le_of_norm_le_const ((ae_mem_of_isSupportedProbMeasure hpTilde).mono fun a ha ↦ by
      rw [Real.norm_of_nonneg (hℓ a ha y).1]; exact (hℓ a ha y).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h1 h2
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- **Realized trajectory bound for adaptive-`κ` Hedge mixing (`sec_main_results.tex:70`)**:
at confidence `1 - 3 * δ`, every played action is safe and for every `κ ∈ [1, √T]` and comparator
`p_κ`, some grid expert `i` (`κ ≤ 2 ^ i ≤ 2 * κ`) satisfies the factor-2 `stepTradeoff` regret
bound plus `regOL + √(T log T) + √(2 T log (1 / δ))`. -/
theorem adaptiveKappaHedge_constrained_regret_bound {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} (hT : 2 ≤ T) {δ B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {y : ℕ → Ω → Y} {zHat : ℕ → Ω → ℝ} {pTilde : ℕ → Ω → Measure A}
    {p_cand : ℕ → Ω → Fin (doublingGridCount T + 1) → Measure A}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set)
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1)
    (hℓ_meas_a : ∀ t < T, ∀ ω, ∀ i : Fin (doublingGridCount T + 1),
      AEStronglyMeasurable (fun a' ↦ ℓ a' (x t ω) (y t ω)) (p_cand t ω i))
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hℓ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ℓ a' (x t ω) (y t ω)
        ∂(adaptiveKappaHedgeDist T ℓ (x · ω) (y · ω) (fun s i ↦ p_cand s ω i) t))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y pTilde regOL)
    (hp_cand : ∀ t < T, ∀ ω, ∀ i : Fin (doublingGridCount T + 1),
      IsSupportedProbMeasure (p_cand t ω i)
        (pessimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - 3 * δ ≤ P.real {ω |
      let F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
      (∀ t < T, IsSafeAction fStar (a t ω) (x t ω)) ∧
      ∀ κ ∈ Set.Icc (1 : ℝ) (Real.sqrt T), ∀ p_κ : ℕ → Measure A,
        (∀ t < T, ∀ i : Fin (doublingGridCount T + 1),
          stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t ω) (p_cand t ω i) (F_seq t) (x t ω) ≤
            stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t ω) (p_κ t) (F_seq t) (x t ω)) →
        ∃ i : Fin (doublingGridCount T + 1),
          κ ≤ (2 : ℝ) ^ (i : ℕ) ∧ (2 : ℝ) ^ (i : ℕ) ≤ 2 * κ ∧
          constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
            (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_κ t) (F_seq t) (x t ω)) +
              2 * κ * (∑ t ∈ Finset.range T,
                ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p_cand t ω i)) +
              regOL + Real.sqrt ((T : ℝ) * Real.log (T : ℝ)) +
              Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  let F₀ := initialSafeClass F A₀
  let Z : ℕ → Ω → ℝ := fun t ω ↦ ℓ (a t ω) (x t ω) (y t ω)
  let M : ℕ → Ω → ℝ := fun t ω ↦ ∫ a', ℓ a' (x t ω) (y t ω)
    ∂(adaptiveKappaHedgeDist T ℓ (x · ω) (y · ω) (fun s i ↦ p_cand s ω i) t)
  have hZ_bdd : ∀ t < T, ∀ ω, Z t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ht ω ↦
    hℓ_Icc (a t ω) (pessimisticSet_subset _ _ _ (ha_pess t ht ω)) (x t ω) (y t ω)
  obtain ⟨E_az, hmeas_az, hprob_az, hle_az⟩ := azuma_loss_prob_ge hδ hℓ_meas hZ_bdd hcond_ℓ
  have hreg_meas : MeasurableSet
      {ω | ∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ regOR} :=
    measurableSet_le (Finset.measurable_sum _ fun t ht ↦
      ((hzHat_meas t (Finset.mem_range.mp ht)).sub
        (hfStar_meas t (Finset.mem_range.mp ht))).pow_const 2) measurable_const
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter₃_ge_ext hreg_meas hmeas_az hOR hOL.2 hprob_az
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨hω_OR, hω_OL⟩, hω_az⟩; dsimp only [Set.mem_ofPred_eq]
  set F_seq := fun t ↦ versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hω_OR
  refine ⟨fun t ht ↦ isSafeAction_iff.mpr (mem_safeSet_iff.mp (pessimisticSet_subset_safeSet
    (hf_mem t ht.le) (x t ω) (ha_pess t ht ω))).2, fun κ hκ p_κ hmin ↦ ?_⟩
  obtain ⟨i, hge, hle⟩ := exists_doublingGrid_mem_Icc T hκ
  refine ⟨i, hge, hle, ?_⟩
  have hW_nn : 0 ≤ ∑ t ∈ Finset.range T,
      ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p_cand t ω i) :=
    Finset.sum_nonneg fun t _ ↦
      integral_nonneg fun a' ↦ ProbabilityTheory.classWidth_nonneg (F_seq t) (a', x t ω)
  have htradeoff := stepTradeoff_sum_bracket_le ℓ (pTilde · ω) p_κ (fun s j ↦ p_cand s ω j)
    F_seq (x · ω) i hge hle hW_nn fun t ht ↦ hmin t ht i
  have hedge := (adaptiveKappaHedge_regret_le hT ℓ (x · ω) (y · ω)
    (fun t ↦ pessimisticSet A_set (F_seq t) (x t ω)) (fun s j ↦ p_cand s ω j)
    (fun t ht j ↦ hp_cand t ht ω j) (fun t ht j ↦ hℓ_meas_a t ht ω j)
    (fun t ht a' ha' ↦ hℓ_Icc a' (pessimisticSet_subset _ _ _ ha') (x t ω) (y t ω)) i).2
  have haz := hle_az ω hω_az; rw [Finset.sum_sub_distrib] at haz
  have hsafe_sub : ∀ t < T, safeSet A_set fStar (x t ω) ⊆ optimisticSet A_set (F_seq t) (x t ω) :=
    fun t ht ↦ safeSet_subset_optimisticSet (L := -B_f) (hf_mem t ht.le) fun a' _ g hg ↦
      (abs_le.mp (hF_bdd g (versionSpace_subset F₀ (a · ω) (x · ω) (zHat · ω) regOR t hg)
        (a', x t ω))).1
  have hreg_le := constrainedRegret_le_of_inter_subset (a := (a · ω)) (L := 0)
    (hA₀_ne.mono (initialSafe_subset_hindsightSafeSet hA₀_sub
      (mem_initialSafeClass_iff.mp hfStar).2 T (x · ω)))
    (hindsightSafeSet_subset_biInter hsafe_sub)
    (fun t _ ↦ optimisticSet_subset A_set (F_seq t) (x t ω))
    (fun a' ha' t ht ↦ (hℓ_Icc a' ha' (x t ω) (y t ω)).1)
  have hstep_sum : (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(p_cand t ω i)) -
      (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(pTilde t ω)) ≤
      (∑ t ∈ Finset.range T,
        stepTradeoff ℓ ((2 : ℝ) ^ (i : ℕ)) (pTilde t ω) (p_cand t ω i) (F_seq t) (x t ω)) +
      (2 : ℝ) ^ (i : ℕ) * ∑ t ∈ Finset.range T,
        ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p_cand t ω i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    exact loss_diff_le_stepTradeoff_add_mul_width (y t ω) (bddAbove_range_integral_sub_unit
      ((hOL.1 t ht' ω).mono (optimisticSet_subset A_set (F_seq t) (x t ω)))
      ((hp_cand t ht' ω i).mono (pessimisticSet_subset A_set (F_seq t) (x t ω)))
      fun a' ha' y' ↦ hℓ_Icc a' ha' (x t ω) y')
  have hcum_eq : cumLoss ℓ T (a · ω) (x · ω) (y · ω) =
      ((∑ t ∈ Finset.range T, Z t ω) - (∑ t ∈ Finset.range T, M t ω)) +
      ((∑ t ∈ Finset.range T, M t ω) -
        (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(p_cand t ω i))) +
      ((∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(p_cand t ω i)) -
        (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(pTilde t ω))) +
      (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(pTilde t ω)) := by
    rw [cumLoss_def]; dsimp only [Z, M]; ring
  rw [constrainedRegret_def] at hreg_le ⊢
  dsimp only [Set.mem_ofPred_eq] at hω_OL
  dsimp only [F_seq, F₀, Z, M] at hreg_le hstep_sum htradeoff hcum_eq haz hω_OL ⊢; linarith

/-! ### Non-Vacuity Adaptive-`κ` Witness (`Fin 2`, `T = 2`) -/

/-- **Concrete `Fin 2` non-vacuity witness for adaptive-`κ` Hedge mixing and doubling grid**.
-/
theorem exists_nontrivial_adaptiveKappa_witness_fin2 :
    let ℓ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a _ y ↦ if a = y then 0 else 1
    let x : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
    let y : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
    let p_cand : ℕ → Fin (doublingGridCount 2 + 1) → Measure (Fin 2) :=
      fun _ i ↦ if i.1 = 0 then Measure.dirac 0 else Measure.dirac 1
    let p_mix := adaptiveKappaHedgeDist 2 ℓ x y p_cand
    IsSupportedProbMeasure (p_mix 1) Set.univ ∧
    p_mix 1 {1} < p_mix 1 {0} ∧
    (∑ t ∈ Finset.range 2, ∫ a, ℓ a (x t) (y t) ∂(p_mix t)) -
      (∑ t ∈ Finset.range 2, ∫ a, ℓ a (x t) (y t) ∂(p_cand t 0)) ≤
      Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) ∧
    ∃ i : Fin (doublingGridCount 2 + 1), (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (i : ℕ) ∧
      (2 : ℝ) ^ (i : ℕ) ≤ 2 * (4 / 3 : ℝ) := by
  classical
    let ℓ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a _ y ↦ if a = y then 0 else 1
    let x : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
    let y : ℕ → Fin 2 := fun t ↦ if t = 0 then 0 else 1
    let p_cand : ℕ → Fin (doublingGridCount 2 + 1) → Measure (Fin 2) :=
      fun _ i ↦ if i.1 = 0 then Measure.dirac 0 else Measure.dirac 1
    let p_mix := adaptiveKappaHedgeDist 2 ℓ x y p_cand
    have hp : ∀ t < 2, ∀ i : Fin (doublingGridCount 2 + 1),
        IsSupportedProbMeasure (p_cand t i) Set.univ := fun t _ i ↦ by
      dsimp only [p_cand]; split_ifs <;> exact isSupportedProbMeasure_dirac (Set.mem_univ _)
    have hsupp := isSupportedProbMeasure_adaptiveKappaHedgeDist 2 ℓ x y p_cand 1 Set.univ
      (hp 1 (by norm_num))
    have hreg := (adaptiveKappaHedge_regret_le (T := 2) le_rfl ℓ x y (fun _ ↦ Set.univ) p_cand hp
      (fun _ _ _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
      (fun _ _ _ _ ↦ by dsimp only [ℓ]; split_ifs <;> norm_num) 0).2
    have hK : doublingGridCount 2 = 2 := by
      rw [doublingGridCount_def, show Nat.log 2 2 = 1 by decide]; norm_num
    let q1 := adaptiveKappaHedgeWeights 2 ℓ x y p_cand 1
    have hcum0 : ∀ j : Fin (doublingGridCount 2 + 1),
        ProbabilityTheory.cumExpertLoss (fun s i ↦ ∫ a, ℓ a (x s) (y s) ∂(p_cand s i)) 1 j =
          if j.1 = 0 then 0 else 1 := fun j ↦ by
      rw [ProbabilityTheory.cumExpertLoss_one]
      dsimp only [p_cand]; split_ifs <;> simp [ℓ, x, y, integral_dirac]
    let η := ProbabilityTheory.optimalHedgeRate (doublingGridCount 2 + 1) 2 0 1
    have hη_gt1 : 1 < η := by
      have hlog3 : 1 < Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
      rw [show η = Real.sqrt (4 * Real.log 3) by
        dsimp only [η]; rw [ProbabilityTheory.optimalHedgeRate_def, hK]; congr 1; norm_num; ring,
        Real.lt_sqrt (by norm_num)]; linarith
    have hexp_lt : 2 * Real.exp (-η) < 1 := by
      have := Real.add_one_lt_exp (by linarith : η ≠ 0)
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos η)]; linarith
    set D := ∑ e' : Fin (doublingGridCount 2 + 1),
      (ProbabilityTheory.uniformPMF (Fin (doublingGridCount 2 + 1)) e').toReal *
        Real.exp (-η * ProbabilityTheory.cumExpertLoss
          (fun s i ↦ ∫ a, ℓ a (x s) (y s) ∂(p_cand s i)) 1 e')
    have hD_pos : 0 < D := Finset.sum_pos'
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, mul_pos (by
        rw [ProbabilityTheory.toReal_uniformPMF_apply, Fintype.card_fin, hK]; norm_num)
        (Real.exp_pos _)⟩
    have hcard_r : ((Fintype.card (Fin (doublingGridCount 2 + 1)) : ℕ) : ℝ) = 3 := by
      rw [Fintype.card_fin, hK]; norm_num
    have hval : ∀ j : Fin (doublingGridCount 2 + 1),
        (q1 j).toReal = (3 : ℝ)⁻¹ * (if j.1 = 0 then 1 else Real.exp (-η)) / D := fun j ↦ by
      dsimp only [q1]
      rw [adaptiveKappaHedgeWeights_def, ProbabilityTheory.toReal_hedgeForecaster_apply,
        ProbabilityTheory.hedgeWeight_def, ProbabilityTheory.toReal_uniformPMF_apply,
        hcard_r, hcum0 j]
      change (3 : ℝ)⁻¹ * Real.exp (-η * if j.1 = 0 then 0 else 1) / D = _
      split_ifs <;> simp
    let e : Fin (doublingGridCount 2 + 1) ≃ Fin 3 := finCongr (by rw [hK])
    have hsum_card : (∑ j : Fin (doublingGridCount 2 + 1),
        if j.1 = 0 then (0 : ℝ) else 1) = 2 := by
      rw [Fintype.sum_equiv e (fun j ↦ if j.1 = 0 then (0 : ℝ) else 1)
        (fun j ↦ if j.1 = 0 then (0 : ℝ) else 1) fun _ ↦ rfl, Fin.sum_univ_three]; norm_num
    have hq_lt : (∑ j : Fin (doublingGridCount 2 + 1), if j.1 = 0 then 0 else (q1 j).toReal) <
        (q1 ⟨0, by omega⟩).toReal := by
      have hlhs : (∑ j : Fin (doublingGridCount 2 + 1), if j.1 = 0 then 0 else (q1 j).toReal) =
          2 * ((3 : ℝ)⁻¹ * Real.exp (-η) / D) := by
        rw [show (∑ j : Fin (doublingGridCount 2 + 1), if j.1 = 0 then 0 else (q1 j).toReal) =
            ∑ j : Fin (doublingGridCount 2 + 1),
              (if j.1 = 0 then (0 : ℝ) else 1) * ((3 : ℝ)⁻¹ * Real.exp (-η) / D) from
          Finset.sum_congr rfl fun j _ ↦ by split_ifs with hj <;> [simp; simp [hval j, hj]],
          ← Finset.sum_mul, hsum_card]
      rw [hlhs, hval ⟨0, by omega⟩]; simp only [↓reduceIte]
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hD_pos]; linarith
    have hpm1 : p_mix 1 {1} < p_mix 1 {0} := by
      have h1 : p_mix 1 {1} = ENNReal.ofReal
          (∑ j : Fin (doublingGridCount 2 + 1), if j.1 = 0 then 0 else (q1 j).toReal) := by
        dsimp only [p_mix]; rw [adaptiveKappaHedgeDist_def, finset_sum_smul_measure_apply,
          ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte, p_cand]
          rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
            Set.indicator_of_notMem (by simp), mul_zero, ENNReal.ofReal_zero]
        · simp only [hj, ↓reduceIte, p_cand]
          rw [Measure.dirac_apply' _ (MeasurableSet.singleton _),
            Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
      have h0 : p_mix 1 {0} = ENNReal.ofReal (q1 ⟨0, by omega⟩).toReal := by
        dsimp only [p_mix]; rw [adaptiveKappaHedgeDist_def, finset_sum_smul_measure_apply]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · dsimp only [p_cand]
          simp only [↓reduceIte, Measure.dirac_apply' _ (MeasurableSet.singleton _),
            Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]; rfl
        · intro j _ hne
          have hj : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          dsimp only [p_cand]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
            Measure.dirac_apply' _ (MeasurableSet.singleton _),
            Set.indicator_of_notMem (by simp), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hpos0 : 0 < (q1 ⟨0, by omega⟩).toReal := by
        have hnn : 0 ≤ ∑ j : Fin (doublingGridCount 2 + 1),
            if j.1 = 0 then (0 : ℝ) else (q1 j).toReal :=
          Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        linarith
      rw [h1, h0]; exact (ENNReal.ofReal_lt_ofReal_iff hpos0).mpr hq_lt
    exact ⟨hsupp, hpm1, hreg, exists_doublingGrid_mem_Icc 2 (κ := 4 / 3)
      ⟨by norm_num, Real.le_sqrt_of_sq_le (by norm_num)⟩⟩

end Papers.arxiv_2403_04033
