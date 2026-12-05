module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.ProphetHardness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prophet Model: Myopic Algorithm and Truthful Mechanism

Algorithms, approximation guarantees, and truthfulness proofs for myopic agents with subadditive
valuations from Sections 3.2 and 3.3 of Simon Mauras, Divyarthi Mohan, and Rebecca Reiffenhäuser,
*Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`).

## Main definitions

- `prophetMyopicThreshold`: threshold `X = E[max_i v_i(s_{[i]})] / 2`.
- `prophetMyopicRule`: Algorithm 1 (`algo:prophet_myopic_algo`, `main.tex:305-315`).
- `prophetSCPayment`: single-crossing payment rule of Corollary 1 (`cor:prophet_SC`,
  `main.tex:386`).
- `prophetMechBranch1Rule`, `prophetMechBranch2Rule`, `prophetMyopicMechanism`: Algorithm 2
  (`algo:prophet_myopic_mechanism`, `main.tex:392-402`), modeled as a 50/50 lottery over two
  deterministic prompt online mechanisms.

## Main results

- `prophetMyopicAlgo_four_competitive`: Theorem 2 (`thm:prophet_myopic_algo`, `main.tex:317-369`),
  showing Algorithm 1 achieves expected myopic welfare at least `(1/4) E[max_i v_i(s_{[i]})]`.
- `prophetMyopicAlgo_epic_of_singleCrossing`: Corollary 1 (`cor:prophet_SC`, `main.tex:383-388`),
  showing Algorithm 1 with `prophetSCPayment` is prompt, IR, and EPIC under single crossing.
- `prophetMyopicMechanism_eight_competitive`: Theorem 3 (`thm:prophet_myopic_mechanism`,
  `main.tex:404-456`), showing Algorithm 2 achieves expected myopic welfare at least
  `(1/8) E[max_i v_i(s_{[i]})]`.
- `prophetMyopicMechanism_isEPIC`: Lemma 2 (`lem:prophet-truthful`, `main.tex:460-465`), showing
  Algorithm 2 is universally EPIC, prompt, and IR.
-/

public section

namespace Papers.arxiv_2404_06293

open MeasureTheory
open scoped NNReal

/-! ### Measurability and threshold-suffix helpers -/

/-- Restricting a signal profile to a fixed subset is measurable. -/
private theorem measurable_restrictSignal {n : ℕ} (X : Finset (Fin n)) :
    Measurable (fun s : SignalProfile (Fin n) ↦ restrictSignal s X) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ X
  · simp only [restrictSignal_apply_of_mem _ hi]
    exact measurable_pi_apply i
  · simp only [restrictSignal_apply_of_notMem _ hi]
    exact measurable_const

/-- Finite supremum of measurable `ℝ≥0`-valued functions is measurable. -/
private theorem measurable_finset_sup {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (f : ι → α → ℝ≥0) (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable fun x ↦ S.sup (fun i ↦ f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Suffix maximum `max_{j > t} v_j(s_{[t+1, j]})` (equal to `0` if `t` is the last index). -/
private def suffixMaxVal {n : ℕ} (v : Fin n → Valuation (Fin n)) (t : Fin n)
    (s : SignalProfile (Fin n)) : ℝ≥0 :=
  (Finset.Ioi t).sup fun j ↦ v j (restrictInterval s t j)

private theorem suffixMaxVal_le_maxMyopicVal {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (t : Fin n) (s : SignalProfile (Fin n)) :
    suffixMaxVal v t s ≤ maxMyopicVal v s := by
  refine Finset.sup_le fun j _ ↦ ?_
  exact (hmono j (restrictInterval_le_restrictPrefix s t j)).trans
    (Finset.le_sup (f := fun i ↦ v i (restrictPrefix s i)) (Finset.mem_univ j))

private theorem measurable_suffixMaxVal {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmeas : ∀ i, Measurable (v i)) (t : Fin n) :
    Measurable fun s ↦ (suffixMaxVal v t s : ℝ) := by
  refine NNReal.continuous_coe.measurable.comp ?_
  refine measurable_finset_sup (Finset.Ioi t) _ fun j _ ↦ ?_
  exact (hmeas j).comp (measurable_restrictSignal (intervalFinset t j))

private theorem suffixMaxVal_congr {n : ℕ} (v : Fin n → Valuation (Fin n)) (t : Fin n)
    {s s' : SignalProfile (Fin n)} (h : ∀ j, ¬ j ≤ t → s j = s' j) :
    suffixMaxVal v t s = suffixMaxVal v t s' := by
  unfold suffixMaxVal
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  congr 1
  ext k
  by_cases hk : k ∈ intervalFinset t j
  · have hkt : t < k := (mem_intervalFinset.mp hk).1
    have hkj : k ≤ j := (mem_intervalFinset.mp hk).2
    simp [restrictInterval_apply_of_mem _ hkt hkj, h k (not_le.mpr hkt)]
  · rw [restrictInterval_apply, restrictInterval_apply]
    have hnot : ¬ (t < k ∧ k ≤ j) := by rwa [← mem_intervalFinset]
    simp [hnot]

/-- The threshold `X = E[max_i v_i(s_{[i]})] / 2` used in Algorithms 1 and 2
(`main.tex:307,394`). -/
public noncomputable def prophetMyopicThreshold {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) : ℝ :=
  expectedOpt μ .myopic v / 2

/-- `prophetMyopicThreshold` is nonnegative. -/
public theorem prophetMyopicThreshold_nonneg {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) :
    0 ≤ prophetMyopicThreshold μ v := by
  unfold prophetMyopicThreshold
  rw [expectedOpt_myopic]
  have hnonneg : 0 ≤ ∫ s, (maxMyopicVal v s : ℝ) ∂(Measure.pi μ) :=
    integral_nonneg fun s ↦ NNReal.coe_nonneg _
  linarith

/-- Shared expectation bound for Algorithms 1 and 2 (`main.tex:333-355,419-439`):
for any measurable online stopping rule `rule` that stops at `t` only when `X ≤ v_t(s_{[t]})`,
`E[1[T = ∞] * X] + ∑_t E[1[T = t] * suffixMaxVal t] ≤ X + E[1[T < ∞] * v_T(s_{[T]})]`. -/
private theorem threshold_suffix_integral_bound {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (hmeas : ∀ i, Measurable (v i))
    (hint : Integrable (fun s ↦ (maxMyopicVal v s : ℝ)) (Measure.pi μ))
    (rule : OnlineStoppingRule n)
    (hmeas_stop : ∀ t : Fin n, MeasurableSet {s | rule.stoppingTime s = some t})
    (hge_X : ∀ (s : SignalProfile (Fin n)) (t : Fin n),
      rule.stoppingTime s = some t → prophetMyopicThreshold μ v ≤ (v t (restrictPrefix s t) : ℝ)) :
    (∫ s, (if rule.stoppingTime s = none then prophetMyopicThreshold μ v else 0) ∂(Measure.pi μ)) +
      ∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        ∂(Measure.pi μ) ≤
      prophetMyopicThreshold μ v + rule.expectedWelfare μ .myopic v := by
  set X := prophetMyopicThreshold μ v with hX_def
  have hX_nonneg : 0 ≤ X := prophetMyopicThreshold_nonneg μ v
  have hopt_eq : expectedOpt μ .myopic v = 2 * X := by
    rw [hX_def, prophetMyopicThreshold]; ring
  have hmeas_none : MeasurableSet {s | rule.stoppingTime s = none} := by
    have heq : {s : SignalProfile (Fin n) | rule.stoppingTime s = none} =
        (⋃ t : Fin n, {s | rule.stoppingTime s = some t})ᶜ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      cases rule.stoppingTime s <;> simp
    rw [heq]
    exact (MeasurableSet.iUnion hmeas_stop).compl
  -- Step 1: Factor each `t`-summand via prefix/suffix independence and bound suffix by `2X`.
  have hterm_le : ∀ t : Fin n,
      ∫ s, (if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        ∂(Measure.pi μ) ≤
      (∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) * (2 * X) := by
    intro t
    have hprod :
        (fun s ↦ if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0) =
        fun s ↦
          (if rule.stoppingTime s = some t then (1 : ℝ) else 0) * (suffixMaxVal v t s : ℝ) := by
      ext s; split_ifs <;> simp
    rw [hprod]
    rw [integral_mul_of_disjoint_coords μ (fun j ↦ j ≤ t)
      (fun s ↦ if rule.stoppingTime s = some t then (1 : ℝ) else 0)
      (fun s ↦ (suffixMaxVal v t s : ℝ))
      (fun s s' h ↦ by
        have hst := rule.stoppingTime_eq_some_congr h
        by_cases ht : rule.stoppingTime s = some t
        · simp [ht, hst.mp ht]
        · simp [ht, mt hst.mpr ht])
      (fun s s' h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) (suffixMaxVal_congr v t h))]
    have hp_nonneg : 0 ≤ ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0)
        ∂(Measure.pi μ) := integral_nonneg fun s ↦ by split_ifs <;> norm_num
    have hsuf_int : Integrable (fun s ↦ (suffixMaxVal v t s : ℝ)) (Measure.pi μ) := by
      refine Integrable.mono' hint (measurable_suffixMaxVal hmeas t).aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.mpr (suffixMaxVal_le_maxMyopicVal hmono t s)
    have hsuf_le : ∫ s, (suffixMaxVal v t s : ℝ) ∂(Measure.pi μ) ≤ 2 * X := by
      rw [← hopt_eq, expectedOpt_myopic]
      exact integral_mono hsuf_int hint fun s ↦
        NNReal.coe_le_coe.mpr (suffixMaxVal_le_maxMyopicVal hmono t s)
    exact mul_le_mul_of_nonneg_left hsuf_le hp_nonneg
  -- Step 2: Sum indicator probabilities with `P[T = none]` to get `1`, and bound `P[T < ∞] * X`
  -- by `E[ALG]`.
  have hint_ind : ∀ t : Fin n, Integrable
      (fun s ↦ if rule.stoppingTime s = some t then (1 : ℝ) else 0) (Measure.pi μ) := by
    intro t
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_const.ite (hmeas_stop t) measurable_const).aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    split_ifs <;> norm_num
  have hint_none_ind : Integrable
      (fun s ↦ if rule.stoppingTime s = none then (1 : ℝ) else 0) (Measure.pi μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_const.ite hmeas_none measurable_const).aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    split_ifs <;> norm_num
  have hprob_sum :
      (∫ s, (if rule.stoppingTime s = none then (1 : ℝ) else 0) ∂(Measure.pi μ)) +
        ∑ t : Fin n, (∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) =
      1 := by
    rw [← integral_finsetSum _ fun t _ ↦ hint_ind t,
      ← integral_add hint_none_ind (integrable_finsetSum _ fun t _ ↦ hint_ind t)]
    have h1 : (fun s : SignalProfile (Fin n) ↦
        (if rule.stoppingTime s = none then (1 : ℝ) else 0) +
          ∑ t : Fin n, (if rule.stoppingTime s = some t then (1 : ℝ) else 0)) = fun _ ↦ 1 := by
      ext s
      cases h : rule.stoppingTime s with
      | none => simp
      | some t₀ =>
        simp only [reduceCtorEq, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    rw [h1]
    simp
  have hnone_mul :
      (∫ s, (if rule.stoppingTime s = none then X else 0) ∂(Measure.pi μ)) =
      (∫ s, (if rule.stoppingTime s = none then (1 : ℝ) else 0) ∂(Measure.pi μ)) * X := by
    rw [← integral_mul_const]
    congr 1; ext s; split_ifs <;> ring
  have hwelfare_int : Integrable (fun s ↦ (rule.welfare .myopic v s : ℝ)) (Measure.pi μ) := by
    have hmeas_w : Measurable (fun s ↦ (rule.welfare .myopic v s : ℝ)) := by
      simp_rw [OnlineStoppingRule.welfare_eq_sum]
      refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
      have hm : Measurable (fun s ↦ (effectiveVal .myopic v t s : ℝ)) :=
        NNReal.continuous_coe.measurable.comp ((hmeas t).comp (measurable_restrictSignal _))
      exact hm.ite (hmeas_stop t) measurable_const
    refine Integrable.mono' hint hmeas_w.aestronglyMeasurable ?_
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_coe.mpr (rule.welfare_le_maxMyopicVal v s)
  have hstop_X_le_alg :
      (∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) *
        X ≤
      rule.expectedWelfare μ .myopic v := by
    rw [rule.expectedWelfare_eq, ← integral_finsetSum _ fun t _ ↦ hint_ind t, ← integral_mul_const]
    refine integral_mono ((integrable_finsetSum _ fun t _ ↦ hint_ind t).mul_const X)
      hwelfare_int fun s ↦ ?_
    cases h : rule.stoppingTime s with
    | none => simp [rule.welfare_of_stoppingTime_eq_none .myopic v h]
    | some t₀ =>
      have hsum1 : (∑ t : Fin n, if some t₀ = some t then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single t₀]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
      rw [hsum1, one_mul, rule.welfare_of_stoppingTime_eq_some .myopic v h]
      exact hge_X s t₀ h
  have hsum_le :
      ∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        ∂(Measure.pi μ) ≤
      (∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) *
        (2 * X) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t _ ↦ hterm_le t
  have hprob_X :
      (∫ s, (if rule.stoppingTime s = none then (1 : ℝ) else 0) ∂(Measure.pi μ)) * X +
      (∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) *
        X = X := by
    rw [← add_mul, hprob_sum, one_mul]
  have h2X :
      (∑ t : Fin n, ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) *
        (2 * X) =
      2 * ((∑ t : Fin n,
        ∫ s, (if rule.stoppingTime s = some t then (1 : ℝ) else 0) ∂(Measure.pi μ)) * X) := by
    ring
  rw [hnone_mul]
  linarith

/-! ### Algorithm 1 and Theorem 2: 4-approximation algorithm with myopic agents -/

/-- **Algorithm 1 (`algo:prophet_myopic_algo`, `main.tex:305-315`)** with arbitrary threshold `X`:
stop at the first `t` such that `v_t(s_{[t]}) ≥ X` and `v_t(s_{[t]}) ≥ v_i(s_{[t]})` for all
`i > t`. -/
public noncomputable def prophetMyopicRuleWith {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    OnlineStoppingRule n where
  stop t s :=
    @decide (X ≤ (v t (restrictPrefix s t) : ℝ) ∧
      ∀ i : Fin n, t < i → v i (restrictPrefix s t) ≤ v t (restrictPrefix s t))
      (Classical.propDecidable _)
  dependsOnPrefix t s s' h := by
    have hpre : restrictPrefix s t = restrictPrefix s' t := restrictPrefix_congr h
    simp [hpre]

/-- **Algorithm 1 (`algo:prophet_myopic_algo`, `main.tex:305-315`)** instantiated at threshold
`X = E[max_i v_i(s_{[i]})] / 2`. -/
public noncomputable def prophetMyopicRule {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) : OnlineStoppingRule n :=
  prophetMyopicRuleWith v (prophetMyopicThreshold μ v)

private theorem measurableSet_prophetMyopicRuleWith_stop {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmeas : ∀ i, Measurable (v i)) (X : ℝ) (t : Fin n) :
    MeasurableSet {s | (prophetMyopicRuleWith v X).stop t s = true} := by
  have heq : {s : SignalProfile (Fin n) | (prophetMyopicRuleWith v X).stop t s = true} =
      {s | X ≤ (v t (restrictPrefix s t) : ℝ)} ∩
        ⋂ i ∈ Finset.Ioi t, {s | v i (restrictPrefix s t) ≤ v t (restrictPrefix s t)} := by
    ext s
    simp [prophetMyopicRuleWith]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const
      (NNReal.continuous_coe.measurable.comp ((hmeas t).comp (measurable_restrictSignal _)))
  · refine Finset.measurableSet_biInter _ fun i _ ↦ ?_
    exact measurableSet_le ((hmeas i).comp (measurable_restrictSignal _))
      ((hmeas t).comp (measurable_restrictSignal _))

private theorem measurableSet_stoppingTime_of_stop {n : ℕ} (rule : OnlineStoppingRule n)
    (hmeas : ∀ t : Fin n, MeasurableSet {s | rule.stop t s = true}) (t : Fin n) :
    MeasurableSet {s | rule.stoppingTime s = some t} := by
  have heq : {s : SignalProfile (Fin n) | rule.stoppingTime s = some t} =
      {s | rule.stop t s = true} ∩
        ⋂ j ∈ Finset.Iio t, {s | rule.stop j s = true}ᶜ := by
    ext s
    simp only [Set.mem_ofPred_eq, rule.stoppingTime_eq_some_iff, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_Iio, Set.mem_compl_iff]
    constructor
    · rintro ⟨ht, hlt⟩
      exact ⟨ht, fun j hj htrue ↦ Bool.false_ne_true ((hlt j hj).symm.trans htrue)⟩
    · rintro ⟨ht, hlt⟩
      refine ⟨ht, fun j hj ↦ ?_⟩
      cases h : rule.stop j s
      · rfl
      · exact absurd h (hlt j hj)
  rw [heq]
  exact (hmeas t).inter (Finset.measurableSet_biInter _ fun j _ ↦ (hmeas j).compl)

/-- **Theorem 2 (`thm:prophet_myopic_algo`, `main.tex:317-369`)**: for myopic agents with
monotone, measurable, subadditive valuations and independent signal priors `μ` (with integrable
myopic optimum), Algorithm 1 is `4`-competitive:
`(1/4) E[max_i v_i(s_{[i]})] ≤ E[ALG]`. -/
public theorem prophetMyopicAlgo_four_competitive {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (hsub : ∀ i, IsSubadditive (v i))
    (hmeas : ∀ i, Measurable (v i))
    (hint : Integrable (fun s ↦ (maxMyopicVal v s : ℝ)) (Measure.pi μ)) :
    (1 / 4 : ℝ) * expectedOpt μ .myopic v ≤
      (prophetMyopicRule μ v).expectedWelfare μ .myopic v := by
  cases n with
  | zero =>
    rw [expectedOpt_myopic, OnlineStoppingRule.expectedWelfare_eq]
    have h0 : ∀ s : SignalProfile (Fin 0), maxMyopicVal v s = 0 := fun s ↦ by
      simp [maxMyopicVal]
    have h1 : ∀ s : SignalProfile (Fin 0),
        (prophetMyopicRule μ v).welfare .myopic v s = 0 := fun s ↦
      (prophetMyopicRule μ v).welfare_of_stoppingTime_eq_none .myopic v
        ((prophetMyopicRule μ v).stoppingTime_eq_none_iff.mpr fun t ↦ Fin.elim0 t)
    simp [h0, h1]
  | succ m =>
    set rule := prophetMyopicRule μ v
    set X := prophetMyopicThreshold μ v
    have hmeas_stop : ∀ t : Fin (m + 1), MeasurableSet {s | rule.stoppingTime s = some t} :=
      measurableSet_stoppingTime_of_stop rule (measurableSet_prophetMyopicRuleWith_stop hmeas X)
    -- Pointwise decomposition (`main.tex:326-339`).
    have hpoint : ∀ s : SignalProfile (Fin (m + 1)),
        (maxMyopicVal v s : ℝ) ≤
          (if rule.stoppingTime s = none then X else 0) +
          (rule.welfare .myopic v s : ℝ) +
          ∑ t : Fin (m + 1),
            if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0 := by
      intro s
      obtain ⟨I, -, hI_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (m + 1)))
        Finset.univ_nonempty (fun i ↦ v i (restrictPrefix s i))
      have hI_max : ∀ i : Fin (m + 1), v i (restrictPrefix s i) ≤ v I (restrictPrefix s I) :=
        fun i ↦ hI_eq ▸ Finset.le_sup (f := fun j ↦ v j (restrictPrefix s j)) (Finset.mem_univ i)
      have hI_dom : ∀ i : Fin (m + 1), I < i →
          v i (restrictPrefix s I) ≤ v I (restrictPrefix s I) := fun i hi ↦
        (hmono i (restrictPrefix_mono s hi.le)).trans (hI_max i)
      cases hT : rule.stoppingTime s with
      | none =>
        have hI_lt : (v I (restrictPrefix s I) : ℝ) < X := by
          by_contra hge
          push Not at hge
          have hnone := rule.stoppingTime_eq_none_iff.mp hT I
          have htrue : rule.stop I s = true := by
            simp only [rule, prophetMyopicRule, prophetMyopicRuleWith, decide_eq_true_eq]
            exact ⟨hge, hI_dom⟩
          exact Bool.false_ne_true (hnone.symm.trans htrue)
        have hmax : (maxMyopicVal v s : ℝ) = (v I (restrictPrefix s I) : ℝ) := by
          exact_mod_cast hI_eq
        rw [rule.welfare_of_stoppingTime_eq_none .myopic v hT]
        simp only [↓reduceIte, NNReal.coe_zero, add_zero, reduceCtorEq, Finset.sum_const_zero]
        linarith
      | some t =>
        have ht_spec := rule.stoppingTime_eq_some_iff.mp hT
        have ht_cond : X ≤ (v t (restrictPrefix s t) : ℝ) ∧
            ∀ i : Fin (m + 1), t < i → v i (restrictPrefix s t) ≤ v t (restrictPrefix s t) := by
          simpa [rule, prophetMyopicRule, prophetMyopicRuleWith] using ht_spec.1
        have hti : t ≤ I := by
          by_contra hgt
          push Not at hgt
          have hI_false := ht_spec.2 I hgt
          have hX_le_I : X ≤ (v I (restrictPrefix s I) : ℝ) :=
            ht_cond.1.trans (NNReal.coe_le_coe.mpr (hI_max t))
          have hI_true : rule.stop I s = true := by
            simp only [rule, prophetMyopicRule, prophetMyopicRuleWith, decide_eq_true_eq]
            exact ⟨hX_le_I, hI_dom⟩
          exact Bool.false_ne_true (hI_false.symm.trans hI_true)
        have hsum_t : (∑ j : Fin (m + 1), if some t = some j then (suffixMaxVal v j s : ℝ) else 0) =
            (suffixMaxVal v t s : ℝ) := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hmem; exact absurd (Finset.mem_univ t) hmem
        rw [rule.welfare_of_stoppingTime_eq_some .myopic v hT]
        simp only [reduceCtorEq, ↓reduceIte, zero_add, effectiveVal_myopic, hsum_t]
        rw [show (maxMyopicVal v s : ℝ) = (v I (restrictPrefix s I) : ℝ) by exact_mod_cast hI_eq]
        rcases eq_or_lt_of_le hti with rfl | hlt
        · have hsuf : (0 : ℝ) ≤ (suffixMaxVal v t s : ℝ) := NNReal.coe_nonneg _
          linarith
        · have hsplit := (hsub I).prefix_split s hti
          have hdom : v I (restrictPrefix s t) ≤ v t (restrictPrefix s t) := ht_cond.2 I hlt
          have hsuf : v I (restrictInterval s t I) ≤ suffixMaxVal v t s :=
            Finset.le_sup (f := fun j ↦ v j (restrictInterval s t j)) (Finset.mem_Ioi.mpr hlt)
          have h1 : (v I (restrictPrefix s I) : ℝ) ≤
              (v I (restrictPrefix s t) : ℝ) + (v I (restrictInterval s t I) : ℝ) := by
            exact_mod_cast hsplit
          have h2 : (v I (restrictPrefix s t) : ℝ) ≤ (v t (restrictPrefix s t) : ℝ) :=
            NNReal.coe_le_coe.mpr hdom
          have h3 : (v I (restrictInterval s t I) : ℝ) ≤ (suffixMaxVal v t s : ℝ) :=
            NNReal.coe_le_coe.mpr hsuf
          linarith
    -- Integrate the pointwise decomposition and apply the shared threshold-suffix bound.
    have hmeas_none : MeasurableSet {s | rule.stoppingTime s = none} := by
      have heq : {s : SignalProfile (Fin (m + 1)) | rule.stoppingTime s = none} =
          (⋃ t : Fin (m + 1), {s | rule.stoppingTime s = some t})ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        cases rule.stoppingTime s <;> simp
      rw [heq]
      exact (MeasurableSet.iUnion hmeas_stop).compl
    have hint_none : Integrable
        (fun s ↦ if rule.stoppingTime s = none then X else 0) (Measure.pi μ) := by
      refine Integrable.mono' (integrable_const X)
        (measurable_const.ite hmeas_none measurable_const).aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      have hX0 : 0 ≤ X := prophetMyopicThreshold_nonneg μ v
      split_ifs
      · rw [Real.norm_of_nonneg hX0]
      · simp [hX0]
    have hint_alg : Integrable (fun s ↦ (rule.welfare .myopic v s : ℝ)) (Measure.pi μ) := by
      have hmeas_w : Measurable (fun s ↦ (rule.welfare .myopic v s : ℝ)) := by
        simp_rw [OnlineStoppingRule.welfare_eq_sum]
        refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
        have hm : Measurable (fun s ↦ (effectiveVal .myopic v t s : ℝ)) :=
          NNReal.continuous_coe.measurable.comp ((hmeas t).comp (measurable_restrictSignal _))
        exact hm.ite (hmeas_stop t) measurable_const
      refine Integrable.mono' hint hmeas_w.aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.mpr (rule.welfare_le_maxMyopicVal v s)
    have hint_suf : ∀ t : Fin (m + 1), Integrable
        (fun s ↦ if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) := by
      intro t
      refine Integrable.mono' hint
        ((measurable_suffixMaxVal hmeas t).ite (hmeas_stop t) measurable_const).aestronglyMeasurable
        ?_
      refine ae_of_all _ fun s ↦ ?_
      split_ifs
      · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr (suffixMaxVal_le_maxMyopicVal hmono t s)
      · simp
    have hint_sum : Integrable (fun s ↦
        ∑ t : Fin (m + 1), if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) :=
      integrable_finsetSum _ fun t _ ↦ hint_suf t
    have hint_na : Integrable (fun s ↦
        (if rule.stoppingTime s = none then X else 0) + (rule.welfare .myopic v s : ℝ))
        (Measure.pi μ) := hint_none.add hint_alg
    have hint_rhs : Integrable (fun s ↦
        ((if rule.stoppingTime s = none then X else 0) + (rule.welfare .myopic v s : ℝ)) +
          ∑ t : Fin (m + 1), if rule.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) := hint_na.add hint_sum
    have hmain := integral_mono hint hint_rhs hpoint
    have hadd1 := integral_add hint_na hint_sum
    have hadd2 := integral_add hint_none hint_alg
    have hsum_eq := integral_finsetSum Finset.univ fun t _ ↦ hint_suf t
    have hbound := threshold_suffix_integral_bound μ hmono hmeas hint rule hmeas_stop
      fun s t ht ↦ by
        have hst : X ≤ (v t (restrictPrefix s t) : ℝ) ∧
            ∀ i : Fin (m + 1), t < i → v i (restrictPrefix s t) ≤ v t (restrictPrefix s t) := by
          simpa [rule, prophetMyopicRule, prophetMyopicRuleWith] using
            (rule.stoppingTime_eq_some_iff.mp ht).1
        exact hst.1
    have hopt_def : ∫ s, (maxMyopicVal v s : ℝ) ∂(Measure.pi μ) = expectedOpt μ .myopic v :=
      (expectedOpt_myopic μ v).symm
    have hX_eq : X = expectedOpt μ .myopic v / 2 := rfl
    have halg_def : ∫ s, (rule.welfare .myopic v s : ℝ) ∂(Measure.pi μ) =
        rule.expectedWelfare μ .myopic v := (rule.expectedWelfare_eq μ .myopic v).symm
    linarith

/-! ### Corollary 1: Single-crossing EPIC implementation of Algorithm 1 -/

/-- Payment rule of Corollary 1 (`cor:prophet_SC`, `main.tex:386`):
when agent `t` is selected by Algorithm 1 (with threshold `X ≥ 0`), she pays
`max { X, inf { v_t(s_{[t-1]}, s'_t) | ∀ i > t, v_t(s_{[t-1]}, s'_t) ≥ v_i(s_{[t-1]}, s'_t) } }`,
and unselected agents pay `0`. -/
public noncomputable def prophetSCPayment {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    PaymentRule n :=
  fun s t ↦
    if (prophetMyopicRuleWith v X).toOnlineAllocation.alloc s t then
      max X (sInf {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t < i →
          v i (restrictPrefix (Function.update s t z) t) ≤
            v t (restrictPrefix (Function.update s t z) t)) ∧
        r = (v t (restrictPrefix (Function.update s t z) t) : ℝ)})
    else
      0

/-- `prophetSCPayment` is nonnegative when `0 ≤ X`. -/
public theorem prophetSCPayment_nonneg {n : ℕ} (v : Fin n → Valuation (Fin n)) {X : ℝ}
    (hX : 0 ≤ X) :
    IsNonnegPayment (prophetSCPayment v X) := by
  intro s t
  unfold prophetSCPayment
  split_ifs
  · exact le_max_of_le_left hX
  · exact le_rfl

/-- `prophetSCPayment` charges `0` to unselected agents. -/
public theorem prophetSCPayment_loserPaysZero {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    IsLoserPaysZero (prophetMyopicRuleWith v X).toOnlineAllocation (prophetSCPayment v X) := by
  intro s t h
  simp [prophetSCPayment, h]

/-- `prophetSCPayment` is a prompt payment rule (`main.tex:386`). -/
public theorem prophetSCPayment_isPrompt {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    IsPromptPayment (prophetSCPayment v X) := by
  intro t s s' hagree
  unfold prophetSCPayment
  have halloc : (prophetMyopicRuleWith v X).toOnlineAllocation.alloc s t =
      (prophetMyopicRuleWith v X).toOnlineAllocation.alloc s' t :=
    (prophetMyopicRuleWith v X).toOnlineAllocation.dependsOnPrefix t s s' hagree
  rw [halloc]
  split_ifs
  · congr 2
    ext r
    have hpre : ∀ z : ℝ≥0,
        restrictPrefix (Function.update s t z) t = restrictPrefix (Function.update s' t z) t := by
      intro z
      refine restrictPrefix_congr fun j hj ↦ ?_
      by_cases hjt : j = t
      · subst hjt; simp
      · simp [hjt, hagree j hj]
    simp_rw [hpre]
  · rfl

/-- **Corollary 1 (`cor:prophet_SC`, `main.tex:383-388`)**: if valuations are monotone and satisfy
the single-crossing condition, then Algorithm 1 paired with `prophetSCPayment` is a prompt,
individually rational, EPIC mechanism for myopic agents (for any threshold `X ≥ 0`, in particular
`X = prophetMyopicThreshold μ v`). -/
public theorem prophetMyopicAlgo_epic_of_singleCrossing {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (hsc : IsSingleCrossing v) (X : ℝ) :
    IsEPIC .myopic v (prophetMyopicRuleWith v X).toOnlineAllocation (prophetSCPayment v X) ∧
    IsIR .myopic v (prophetMyopicRuleWith v X).toOnlineAllocation (prophetSCPayment v X) ∧
    IsPromptPayment (prophetSCPayment v X) := by
  set rule := prophetMyopicRuleWith v X
  set x := rule.toOnlineAllocation
  set p := prophetSCPayment v X
  have hQ_eq : ∀ (t : Fin n) (s : SignalProfile (Fin n)) (z' : ℝ≥0),
      {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t < i →
          v i (restrictPrefix (Function.update (Function.update s t z') t z) t) ≤
            v t (restrictPrefix (Function.update (Function.update s t z') t z) t)) ∧
        r = (v t (restrictPrefix (Function.update (Function.update s t z') t z) t) : ℝ)} =
      {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t < i →
          v i (restrictPrefix (Function.update s t z) t) ≤
            v t (restrictPrefix (Function.update s t z) t)) ∧
        r = (v t (restrictPrefix (Function.update s t z) t) : ℝ)} := by
    intro t s z'
    ext r
    simp
  have hQ_bdd : ∀ (t : Fin n) (s : SignalProfile (Fin n)),
      BddBelow {r : ℝ | ∃ z : ℝ≥0,
        (∀ i : Fin n, t < i →
          v i (restrictPrefix (Function.update s t z) t) ≤
            v t (restrictPrefix (Function.update s t z) t)) ∧
        r = (v t (restrictPrefix (Function.update s t z) t) : ℝ)} := by
    intro t s
    refine ⟨0, ?_⟩
    rintro r ⟨z, -, rfl⟩
    exact NNReal.coe_nonneg _
  have hir : IsIR .myopic v x p := by
    intro t s
    rw [agentUtility_eq]
    cases hwin : x.alloc s t
    · dsimp only [p, prophetSCPayment]
      change 0 ≤ (if false = true then _ else 0) - (if x.alloc s t = true then _ else 0)
      simp [hwin]
    · have hpay : p s t = max X (sInf {r : ℝ | ∃ z : ℝ≥0,
          (∀ i : Fin n, t < i →
            v i (restrictPrefix (Function.update s t z) t) ≤
              v t (restrictPrefix (Function.update s t z) t)) ∧
          r = (v t (restrictPrefix (Function.update s t z) t) : ℝ)}) := by
        dsimp only [p, prophetSCPayment]
        change (if x.alloc s t = true then _ else 0) = _
        simp [hwin]
      rw [hpay]
      simp only [↓reduceIte, sub_nonneg, max_le_iff]
      have hst : rule.stoppingTime s = some t :=
        (rule.toOnlineAllocation_alloc_eq_true_iff s t).mp hwin
      have hcond : X ≤ (v t (restrictPrefix s t) : ℝ) ∧
          ∀ i : Fin n, t < i → v i (restrictPrefix s t) ≤ v t (restrictPrefix s t) := by
        simpa [rule, prophetMyopicRuleWith] using (rule.stoppingTime_eq_some_iff.mp hst).1
      refine ⟨hcond.1, csInf_le (hQ_bdd t s) ⟨s t, ?_, ?_⟩⟩
      · simpa using hcond.2
      · simp
  refine ⟨?_, hir, prophetSCPayment_isPrompt v X⟩
  intro t s s'_t
  let s' := Function.update s t s'_t
  let Q : Set ℝ := {r : ℝ | ∃ z : ℝ≥0,
    (∀ i : Fin n, t < i →
      v i (restrictPrefix (Function.update s t z) t) ≤
        v t (restrictPrefix (Function.update s t z) t)) ∧
    r = (v t (restrictPrefix (Function.update s t z) t) : ℝ)}
  have hp_eq : ∀ u : SignalProfile (Fin n),
      p u t = if x.alloc u t then
        max X (sInf {r : ℝ | ∃ z : ℝ≥0,
          (∀ i : Fin n, t < i →
            v i (restrictPrefix (Function.update u t z) t) ≤
              v t (restrictPrefix (Function.update u t z) t)) ∧
          r = (v t (restrictPrefix (Function.update u t z) t) : ℝ)})
      else 0 := fun _ ↦ rfl
  rw [agentUtility_eq, agentUtility_eq]
  change (if x.alloc s' t then (effectiveVal .myopic v t s : ℝ) else 0) - p s' t ≤
    (if x.alloc s t then (effectiveVal .myopic v t s : ℝ) else 0) - p s t
  rw [hp_eq s', hp_eq s, hQ_eq t s s'_t]
  cases htrue : x.alloc s t <;> cases hdev : x.alloc s' t
  · simp
  · -- Agent `t` loses truthfully (`htrue`) and wins by misreporting `s'_t` (`hdev`).
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_nonpos, le_max_iff]
    have hdev_st : rule.stoppingTime s' = some t :=
      (rule.toOnlineAllocation_alloc_eq_true_iff s' t).mp hdev
    have hdev_spec := rule.stoppingTime_eq_some_iff.mp hdev_st
    have hdev_cond : X ≤ (v t (restrictPrefix s' t) : ℝ) ∧
        ∀ i : Fin n, t < i → v i (restrictPrefix s' t) ≤ v t (restrictPrefix s' t) := by
      simpa [rule, prophetMyopicRuleWith] using hdev_spec.1
    -- Since `s'` reached time `t`, `s` also reached time `t` (decisions before `t` ignore `s_t`).
    have hlt_s : ∀ j < t, rule.stop j s = false := fun j hj ↦ by
      have hagree : ∀ k ≤ j, s k = s' k := fun k hk ↦ by
        have hkt : k ≠ t := ne_of_lt (hk.trans_lt hj)
        simp [s', hkt]
      rw [rule.dependsOnPrefix j s s' hagree]
      exact hdev_spec.2 j hj
    -- Therefore, the step-`t` condition must have failed under true signal `s`.
    have hfail : rule.stop t s = false := by
      by_contra hnot
      have ht_true : rule.stop t s = true := by cases hp : rule.stop t s <;> simp_all
      have hwin_s : rule.stoppingTime s = some t :=
        rule.stoppingTime_eq_some_iff.mpr ⟨ht_true, hlt_s⟩
      have : x.alloc s t = true := (rule.toOnlineAllocation_alloc_eq_true_iff s t).mpr hwin_s
      exact Bool.false_ne_true (htrue.symm.trans this)
    have hnot_cond : ¬ (X ≤ (v t (restrictPrefix s t) : ℝ) ∧
        ∀ i : Fin n, t < i → v i (restrictPrefix s t) ≤ v t (restrictPrefix s t)) := by
      intro hc
      have : rule.stop t s = true := by
        simp only [rule, prophetMyopicRuleWith, decide_eq_true_eq]
        exact hc
      exact Bool.false_ne_true (hfail.symm.trans this)
    by_cases hX : (v t (restrictPrefix s t) : ℝ) ≤ X
    · exact Or.inl hX
    · right
      push Not at hX
      have hdom_fail :
          ∃ i : Fin n, t < i ∧ v t (restrictPrefix s t) < v i (restrictPrefix s t) := by
        by_contra hall
        push Not at hall
        exact hnot_cond ⟨hX.le, hall⟩
      rcases hdom_fail with ⟨i₀, hi₀_gt, hi₀_lt⟩
      have hQ_ne : Q.Nonempty := ⟨(v t (restrictPrefix s' t) : ℝ), s'_t, hdev_cond.2, rfl⟩
      refine le_csInf hQ_ne ?_
      rintro r ⟨z, hz_dom, rfl⟩
      have hsz : s t ≤ z := by
        by_contra hlt_z
        push Not at hlt_z
        have hsc_step := hsc t i₀ (restrictPrefix (Function.update s t z) t) (s t) (by
          simp [hlt_z.le])
        have hupd : Function.update (restrictPrefix (Function.update s t z) t) t (s t) =
            restrictPrefix s t := by
          rw [← restrictPrefix_update_self]
          simp
        rw [hupd] at hsc_step
        have hle_z : (v i₀ (restrictPrefix (Function.update s t z) t) : ℝ) ≤
            (v t (restrictPrefix (Function.update s t z) t) : ℝ) :=
          NNReal.coe_le_coe.mpr (hz_dom i₀ hi₀_gt)
        have hlt_s : (v t (restrictPrefix s t) : ℝ) < (v i₀ (restrictPrefix s t) : ℝ) :=
          NNReal.coe_lt_coe.mpr hi₀_lt
        linarith
      have hprof : restrictPrefix s t ≤ restrictPrefix (Function.update s t z) t := by
        rw [restrictPrefix_update_self]
        intro j
        by_cases hjt : j = t
        · subst hjt; simp [hsz]
        · simp [hjt]
      exact NNReal.coe_le_coe.mpr (hmono t hprof)
  · -- Agent `t` wins truthfully and loses by misreporting: follows from IR.
    have hir_ts := hir t s
    rw [agentUtility_eq] at hir_ts
    rw [hp_eq s, htrue] at hir_ts
    simpa using hir_ts
  · -- Agent `t` wins under both `s` and `s'`: payment is identical.
    simp

/-! ### Algorithm 2, Theorem 3, and Lemma 2: 8-approximation EPIC mechanism -/

/-- Threshold stopping rule (Branch 1 of Algorithm 2, `main.tex:395-397`): stop at the first time
`t` such that `v_t(s_{[t]}) ≥ X`. -/
public noncomputable def prophetMechBranch1Rule {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    OnlineStoppingRule n where
  stop t s :=
    @decide (X ≤ (v t (restrictPrefix s t) : ℝ)) (Classical.propDecidable _)
  dependsOnPrefix t s s' h := by
    have hpre : restrictPrefix s t = restrictPrefix s' t := restrictPrefix_congr h
    simp [hpre]

/-- Deterministic choice of `argmax_{j > t} v_j(s_{[t]})` breaking ties by smallest index `j`,
returning `none` when `t` is the last index. -/
public noncomputable def bestFutureAgent {n : ℕ} (v : Fin n → Valuation (Fin n)) (t : Fin n)
    (s : SignalProfile (Fin n)) : Option (Fin n) :=
  if (Finset.Ioi t).Nonempty then
    let m := (Finset.Ioi t).sup fun j ↦ v j (restrictPrefix s t)
    let M := (Finset.Ioi t).filter fun j ↦ v j (restrictPrefix s t) = m
    if hM : M.Nonempty then some (M.min' hM) else none
  else
    none

private theorem bestFutureAgent_spec {n : ℕ} (v : Fin n → Valuation (Fin n)) (t : Fin n)
    (s : SignalProfile (Fin n)) (hne : (Finset.Ioi t).Nonempty) :
    ∃ j : Fin n, bestFutureAgent v t s = some j ∧ t < j ∧
      ∀ i : Fin n, t < i → v i (restrictPrefix s t) ≤ v j (restrictPrefix s t) := by
  classical
  let m := (Finset.Ioi t).sup fun j ↦ v j (restrictPrefix s t)
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioi t) hne
    (fun j ↦ v j (restrictPrefix s t))
  let M := (Finset.Ioi t).filter fun j ↦ v j (restrictPrefix s t) = m
  have hM : M.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_eq.symm⟩⟩
  refine ⟨M.min' hM, ?_, ?_, ?_⟩
  · unfold bestFutureAgent
    simp only [hne, ↓reduceIte, M, m, hM, ↓reduceDIte]
  · exact Finset.mem_Ioi.mp (Finset.mem_filter.mp (Finset.min'_mem M hM)).1
  · intro i hi
    have hmin_eq : v (M.min' hM) (restrictPrefix s t) = m :=
      (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
    rw [hmin_eq]
    exact Finset.le_sup (f := fun j ↦ v j (restrictPrefix s t)) (Finset.mem_Ioi.mpr hi)

private theorem bestFutureAgent_congr {n : ℕ} (v : Fin n → Valuation (Fin n)) (t : Fin n)
    {s s' : SignalProfile (Fin n)} (h : ∀ j ≤ t, s j = s' j) :
    bestFutureAgent v t s = bestFutureAgent v t s' := by
  have hpre : restrictPrefix s t = restrictPrefix s' t := restrictPrefix_congr h
  simp [bestFutureAgent, hpre]

/-- Branch 2 of Algorithm 2 (`main.tex:398`): wait for the first time `T` where `v_T(s_{[T]}) ≥ X`,
then accept agent `J = argmax_{j > T} v_j(s_{[T]})` for free. -/
public noncomputable def prophetMechBranch2Rule {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    OnlineStoppingRule n where
  stop i s :=
    @decide (∃ t : Fin n, t < i ∧
      (prophetMechBranch1Rule v X).stoppingTime s = some t ∧
      bestFutureAgent v t s = some i) (Classical.propDecidable _)
  dependsOnPrefix i s s' h := by
    classical
    simp only [decide_eq_decide]
    constructor <;> rintro ⟨t, hti, hT, hJ⟩ <;> refine ⟨t, hti, ?_, ?_⟩
    · exact ((prophetMechBranch1Rule v X).stoppingTime_eq_some_congr
        fun k hk ↦ h k (hk.trans hti.le)).mp hT
    · rw [← bestFutureAgent_congr v t fun k hk ↦ h k (hk.trans hti.le)]
      exact hJ
    · exact ((prophetMechBranch1Rule v X).stoppingTime_eq_some_congr
        fun k hk ↦ h k (hk.trans hti.le)).mpr hT
    · rw [bestFutureAgent_congr v t fun k hk ↦ h k (hk.trans hti.le)]
      exact hJ

/-- Branch 2's decision for agent `i` does not depend on agent `i`'s own signal `s_i`
(`main.tex:464`). -/
private theorem prophetMechBranch2Rule_indep_self {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ)
    (i : Fin n) (s : SignalProfile (Fin n)) (z : ℝ≥0) :
    (prophetMechBranch2Rule v X).toOnlineAllocation.alloc (Function.update s i z) i =
      (prophetMechBranch2Rule v X).toOnlineAllocation.alloc s i := by
  classical
  have hstop_eq : ∀ j ≤ i, (prophetMechBranch2Rule v X).stop j (Function.update s i z) =
      (prophetMechBranch2Rule v X).stop j s := by
    intro j hj
    simp only [prophetMechBranch2Rule, decide_eq_decide]
    constructor <;> rintro ⟨t, htj, hT, hJ⟩ <;> refine ⟨t, htj, ?_, ?_⟩
    · have hagree : ∀ k ≤ t, Function.update s i z k = s k := fun k hk ↦ by
        have hki : k ≠ i := ne_of_lt ((hk.trans_lt htj).trans_le hj)
        simp [hki]
      exact ((prophetMechBranch1Rule v X).stoppingTime_eq_some_congr hagree).mp hT
    · have hagree : ∀ k ≤ t, Function.update s i z k = s k := fun k hk ↦ by
        have hki : k ≠ i := ne_of_lt ((hk.trans_lt htj).trans_le hj)
        simp [hki]
      rw [← bestFutureAgent_congr v t hagree]; exact hJ
    · have hagree : ∀ k ≤ t, Function.update s i z k = s k := fun k hk ↦ by
        have hki : k ≠ i := ne_of_lt ((hk.trans_lt htj).trans_le hj)
        simp [hki]
      exact ((prophetMechBranch1Rule v X).stoppingTime_eq_some_congr hagree).mpr hT
    · have hagree : ∀ k ≤ t, Function.update s i z k = s k := fun k hk ↦ by
        have hki : k ≠ i := ne_of_lt ((hk.trans_lt htj).trans_le hj)
        simp [hki]
      rw [bestFutureAgent_congr v t hagree]; exact hJ
  rw [Bool.eq_iff_iff, (prophetMechBranch2Rule v X).toOnlineAllocation_alloc_eq_true_iff,
    (prophetMechBranch2Rule v X).toOnlineAllocation_alloc_eq_true_iff,
    (prophetMechBranch2Rule v X).stoppingTime_eq_some_iff,
    (prophetMechBranch2Rule v X).stoppingTime_eq_some_iff]
  constructor <;> rintro ⟨hi, hlt⟩ <;> refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [← hstop_eq i le_rfl]; exact hi
  · rw [← hstop_eq j hj.le]; exact hlt j hj
  · rw [hstop_eq i le_rfl]; exact hi
  · rw [hstop_eq j hj.le]; exact hlt j hj

/-- **Algorithm 2 (`algo:prophet_myopic_mechanism`, `main.tex:392-402`)** with threshold `X`:
a uniform 50/50 lottery (`Bool`) over Branch 1 (posted price `X` at `T`) and Branch 2 (free
allocation to `argmax_{j > T} v_j(s_{[T]})`). -/
public noncomputable def prophetMyopicMechanismWith {n : ℕ} (v : Fin n → Valuation (Fin n))
    (X : ℝ) : RandomizedOnlineMechanism n Bool where
  weight _ := 1 / 2
  weight_nonneg _ := by norm_num
  sum_weight := by simp
  allocRule b :=
    if b then (prophetMechBranch1Rule v X).toOnlineAllocation
    else (prophetMechBranch2Rule v X).toOnlineAllocation
  payRule b :=
    if b then fun s i ↦ if (prophetMechBranch1Rule v X).toOnlineAllocation.alloc s i then X else 0
    else fun _ _ ↦ 0

/-- **Algorithm 2 (`algo:prophet_myopic_mechanism`, `main.tex:392-402`)** instantiated at threshold
`X = E[max_i v_i(s_{[i]})] / 2`. -/
public noncomputable def prophetMyopicMechanism {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) : RandomizedOnlineMechanism n Bool :=
  prophetMyopicMechanismWith v (prophetMyopicThreshold μ v)

/-- Expected myopic welfare of Algorithm 2 (average of Branch 1 and Branch 2 expected welfares). -/
public noncomputable def prophetMyopicMechanismExpectedWelfare {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    (v : Fin n → Valuation (Fin n)) : ℝ :=
  ((prophetMechBranch1Rule v (prophetMyopicThreshold μ v)).expectedWelfare μ .myopic v +
    (prophetMechBranch2Rule v (prophetMyopicThreshold μ v)).expectedWelfare μ .myopic v) / 2

private theorem measurableSet_prophetMechBranch1_stop {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmeas : ∀ i, Measurable (v i)) (X : ℝ) (t : Fin n) :
    MeasurableSet {s | (prophetMechBranch1Rule v X).stop t s = true} := by
  have heq : {s : SignalProfile (Fin n) | (prophetMechBranch1Rule v X).stop t s = true} =
      {s | X ≤ (v t (restrictPrefix s t) : ℝ)} := by
    ext s; simp [prophetMechBranch1Rule]
  rw [heq]
  exact measurableSet_le measurable_const
    (NNReal.continuous_coe.measurable.comp ((hmeas t).comp (measurable_restrictSignal _)))

private theorem measurableSet_bestFutureAgent_eq_some {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmeas : ∀ i, Measurable (v i)) (t i : Fin n) :
    MeasurableSet {s | bestFutureAgent v t s = some i} := by
  by_cases hti : t < i
  · have hne : (Finset.Ioi t).Nonempty := ⟨i, Finset.mem_Ioi.mpr hti⟩
    have heq : {s : SignalProfile (Fin n) | bestFutureAgent v t s = some i} =
        (⋂ k ∈ Finset.Ioi t, {s | v k (restrictPrefix s t) ≤ v i (restrictPrefix s t)}) ∩
          (⋂ k ∈ (Finset.Ioi t).filter (· < i),
            {s | v k (restrictPrefix s t) < v i (restrictPrefix s t)}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioi,
        Finset.mem_filter]
      constructor
      · intro hbest
        classical
        obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioi t) hne
          (fun j ↦ v j (restrictPrefix s t))
        let m := (Finset.Ioi t).sup fun j ↦ v j (restrictPrefix s t)
        let M := (Finset.Ioi t).filter fun j ↦ v j (restrictPrefix s t) = m
        have hM : M.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_eq.symm⟩⟩
        have hi_eq : M.min' hM = i := by
          unfold bestFutureAgent at hbest
          simp only [hne, ↓reduceIte, M, m, hM, ↓reduceDIte, Option.some.injEq] at hbest
          exact hbest
        have hi_val : v i (restrictPrefix s t) = m := by
          have := (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
          rwa [hi_eq] at this
        refine ⟨fun k hk ↦ ?_, fun k ⟨hkt, hki⟩ ↦ ?_⟩
        · rw [hi_val]
          exact Finset.le_sup (f := fun j ↦ v j (restrictPrefix s t)) (Finset.mem_Ioi.mpr hk)
        · have hle : v k (restrictPrefix s t) ≤ m :=
            Finset.le_sup (f := fun j ↦ v j (restrictPrefix s t)) (Finset.mem_Ioi.mpr hkt)
          rw [hi_val]
          refine lt_of_le_of_ne hle fun heq_m ↦ ?_
          have hkM : k ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hkt, heq_m⟩
          have hmin_le : M.min' hM ≤ k := Finset.min'_le M k hkM
          rw [hi_eq] at hmin_le
          exact not_lt.mpr hmin_le hki
      · rintro ⟨hge, hgt⟩
        classical
        obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioi t) hne
          (fun j ↦ v j (restrictPrefix s t))
        let m := (Finset.Ioi t).sup fun j ↦ v j (restrictPrefix s t)
        let M := (Finset.Ioi t).filter fun j ↦ v j (restrictPrefix s t) = m
        have hM : M.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_eq.symm⟩⟩
        unfold bestFutureAgent
        simp only [hne, ↓reduceIte, M, m, hM, ↓reduceDIte, Option.some.injEq]
        have hi_val : v i (restrictPrefix s t) = m :=
          le_antisymm
            (Finset.le_sup (f := fun j ↦ v j (restrictPrefix s t)) (Finset.mem_Ioi.mpr hti))
            (Finset.sup_le fun k hk ↦ hge k (Finset.mem_Ioi.mp hk))
        have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hti, hi_val⟩
        refine le_antisymm (Finset.min'_le M i hiM) ?_
        refine Finset.le_min' M hM i fun k hk ↦ ?_
        by_contra hlt_k
        push Not at hlt_k
        have hk_mem := Finset.mem_filter.mp hk
        have hlt_v := hgt k ⟨Finset.mem_Ioi.mp hk_mem.1, hlt_k⟩
        rw [hk_mem.2, hi_val] at hlt_v
        exact lt_irrefl _ hlt_v
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
      exact measurableSet_le ((hmeas k).comp (measurable_restrictSignal _))
        ((hmeas i).comp (measurable_restrictSignal _))
    · refine Finset.measurableSet_biInter _ fun k _ ↦ ?_
      exact measurableSet_lt ((hmeas k).comp (measurable_restrictSignal _))
        ((hmeas i).comp (measurable_restrictSignal _))
  · have hempty : {s : SignalProfile (Fin n) | bestFutureAgent v t s = some i} = ∅ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hbest
      by_cases hne : (Finset.Ioi t).Nonempty
      · obtain ⟨j, hj_eq, htj, -⟩ := bestFutureAgent_spec v t s hne
        have : j = i := Option.some.inj (hj_eq.symm.trans hbest)
        exact hti (this ▸ htj)
      · unfold bestFutureAgent at hbest
        simp [hne] at hbest
    rw [hempty]
    exact MeasurableSet.empty

private theorem measurableSet_prophetMechBranch2_stop {n : ℕ} {v : Fin n → Valuation (Fin n)}
    (hmeas : ∀ i, Measurable (v i)) (X : ℝ) (i : Fin n) :
    MeasurableSet {s | (prophetMechBranch2Rule v X).stop i s = true} := by
  have heq : {s : SignalProfile (Fin n) | (prophetMechBranch2Rule v X).stop i s = true} =
      ⋃ t ∈ Finset.Iio i,
        ({s | (prophetMechBranch1Rule v X).stoppingTime s = some t} ∩
          {s | bestFutureAgent v t s = some i}) := by
    ext s
    simp only [Set.mem_ofPred_eq, prophetMechBranch2Rule, decide_eq_true_eq, Set.mem_iUnion,
      Finset.mem_Iio, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, hti, hT, hJ⟩; exact ⟨t, hti, hT, hJ⟩
    · rintro ⟨t, hti, hT, hJ⟩; exact ⟨t, hti, hT, hJ⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
  exact (measurableSet_stoppingTime_of_stop (prophetMechBranch1Rule v X)
    (measurableSet_prophetMechBranch1_stop hmeas X) t).inter
    (measurableSet_bestFutureAgent_eq_some hmeas t i)

/-- **Theorem 3 (`thm:prophet_myopic_mechanism`, `main.tex:404-456`)**: for myopic agents with
monotone, measurable, subadditive valuations and independent signal priors `μ` (with integrable
myopic optimum), Algorithm 2 is an `8`-approximation:
`(1/8) E[max_i v_i(s_{[i]})] ≤ E[ALG]`. -/
public theorem prophetMyopicMechanism_eight_competitive {n : ℕ} (μ : Fin n → Measure ℝ≥0)
    [∀ i, IsProbabilityMeasure (μ i)] {v : Fin n → Valuation (Fin n)}
    (hmono : ∀ i, Monotone (v i)) (hsub : ∀ i, IsSubadditive (v i))
    (hmeas : ∀ i, Measurable (v i))
    (hint : Integrable (fun s ↦ (maxMyopicVal v s : ℝ)) (Measure.pi μ)) :
    (1 / 8 : ℝ) * expectedOpt μ .myopic v ≤ prophetMyopicMechanismExpectedWelfare μ v := by
  cases n with
  | zero =>
    unfold prophetMyopicMechanismExpectedWelfare
    rw [expectedOpt_myopic, OnlineStoppingRule.expectedWelfare_eq,
      OnlineStoppingRule.expectedWelfare_eq]
    have h0 : ∀ s : SignalProfile (Fin 0), maxMyopicVal v s = 0 := fun s ↦ by
      simp [maxMyopicVal]
    have h1 : ∀ s : SignalProfile (Fin 0),
        (prophetMechBranch1Rule v (prophetMyopicThreshold μ v)).welfare .myopic v s = 0 := fun s ↦
      (prophetMechBranch1Rule v _).welfare_of_stoppingTime_eq_none .myopic v
        ((prophetMechBranch1Rule v _).stoppingTime_eq_none_iff.mpr fun t ↦ Fin.elim0 t)
    have h2 : ∀ s : SignalProfile (Fin 0),
        (prophetMechBranch2Rule v (prophetMyopicThreshold μ v)).welfare .myopic v s = 0 := fun s ↦
      (prophetMechBranch2Rule v _).welfare_of_stoppingTime_eq_none .myopic v
        ((prophetMechBranch2Rule v _).stoppingTime_eq_none_iff.mpr fun t ↦ Fin.elim0 t)
    simp [h0, h1, h2]
  | succ m =>
    set X := prophetMyopicThreshold μ v
    set r1 := prophetMechBranch1Rule v X
    set r2 := prophetMechBranch2Rule v X
    have hmeas1 : ∀ t : Fin (m + 1), MeasurableSet {s | r1.stoppingTime s = some t} :=
      measurableSet_stoppingTime_of_stop r1 (measurableSet_prophetMechBranch1_stop hmeas X)
    have hmeas2 : ∀ t : Fin (m + 1), MeasurableSet {s | r2.stoppingTime s = some t} :=
      measurableSet_stoppingTime_of_stop r2 (measurableSet_prophetMechBranch2_stop hmeas X)
    -- Pointwise decomposition (`main.tex:411-445`).
    have hpoint : ∀ s : SignalProfile (Fin (m + 1)),
        (maxMyopicVal v s : ℝ) ≤
          (if r1.stoppingTime s = none then X else 0) +
          (r1.welfare .myopic v s : ℝ) +
          (r2.welfare .myopic v s : ℝ) +
          ∑ t : Fin (m + 1),
            if r1.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0 := by
      intro s
      obtain ⟨I, -, hI_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (m + 1)))
        Finset.univ_nonempty (fun i ↦ v i (restrictPrefix s i))
      have hI_max : ∀ i : Fin (m + 1), v i (restrictPrefix s i) ≤ v I (restrictPrefix s I) :=
        fun i ↦ hI_eq ▸ Finset.le_sup (f := fun j ↦ v j (restrictPrefix s j)) (Finset.mem_univ i)
      cases hT : r1.stoppingTime s with
      | none =>
        have hI_lt : (v I (restrictPrefix s I) : ℝ) < X := by
          by_contra hge
          push Not at hge
          have hnone := r1.stoppingTime_eq_none_iff.mp hT I
          have htrue : r1.stop I s = true := by simp [r1, prophetMechBranch1Rule, hge]
          exact Bool.false_ne_true (hnone.symm.trans htrue)
        have hmax : (maxMyopicVal v s : ℝ) = (v I (restrictPrefix s I) : ℝ) := by
          exact_mod_cast hI_eq
        have hw2_nonneg : (0 : ℝ) ≤ (r2.welfare .myopic v s : ℝ) := NNReal.coe_nonneg _
        rw [r1.welfare_of_stoppingTime_eq_none .myopic v hT]
        simp only [↓reduceIte, NNReal.coe_zero, add_zero, reduceCtorEq, Finset.sum_const_zero]
        linarith
      | some t =>
        have ht_spec := r1.stoppingTime_eq_some_iff.mp hT
        have ht_ge : X ≤ (v t (restrictPrefix s t) : ℝ) := by
          simpa [r1, prophetMechBranch1Rule] using ht_spec.1
        have hti : t ≤ I := by
          by_contra hgt
          push Not at hgt
          have hI_false := ht_spec.2 I hgt
          have hX_le_I : X ≤ (v I (restrictPrefix s I) : ℝ) :=
            ht_ge.trans (NNReal.coe_le_coe.mpr (hI_max t))
          have hI_true : r1.stop I s = true := by simp [r1, prophetMechBranch1Rule, hX_le_I]
          exact Bool.false_ne_true (hI_false.symm.trans hI_true)
        have hsum_t : (∑ j : Fin (m + 1), if some t = some j then (suffixMaxVal v j s : ℝ) else 0) =
            (suffixMaxVal v t s : ℝ) := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hmem; exact absurd (Finset.mem_univ t) hmem
        simp only [reduceCtorEq, ↓reduceIte, zero_add, hsum_t]
        rw [show (maxMyopicVal v s : ℝ) = (v I (restrictPrefix s I) : ℝ) by exact_mod_cast hI_eq]
        rcases eq_or_lt_of_le hti with rfl | hlt
        · have hw1_eq : (r1.welfare .myopic v s : ℝ) = (v t (restrictPrefix s t) : ℝ) := by
            rw [r1.welfare_of_stoppingTime_eq_some .myopic v hT]; rfl
          have hw2_nonneg : (0 : ℝ) ≤ (r2.welfare .myopic v s : ℝ) := NNReal.coe_nonneg _
          have hsuf_nonneg : (0 : ℝ) ≤ (suffixMaxVal v t s : ℝ) := NNReal.coe_nonneg _
          linarith
        · -- `t < I`: Branch 2 picks `J = bestFutureAgent v t s`, so `v_I(s_{[t]}) ≤ v_J(s_{[J]})`.
          obtain ⟨J, hJ_eq, htJ, hJ_max⟩ :=
            bestFutureAgent_spec v t s ⟨I, Finset.mem_Ioi.mpr hlt⟩
          have hr2_stop : r2.stoppingTime s = some J := by
            rw [r2.stoppingTime_eq_some_iff]
            refine ⟨?_, fun j hj ↦ ?_⟩
            · simp only [r2, prophetMechBranch2Rule, decide_eq_true_eq]
              exact ⟨t, htJ, hT, hJ_eq⟩
            · simp only [r2, prophetMechBranch2Rule, decide_eq_false_iff_not]
              rintro ⟨t', -, hT', hJ'⟩
              have ht_eq : t' = t := Option.some.inj (hT'.symm.trans hT)
              subst ht_eq
              have hj_eq : j = J := Option.some.inj (hJ'.symm.trans hJ_eq)
              exact ne_of_lt hj hj_eq
          have hw2_ge : v I (restrictPrefix s t) ≤ r2.welfare .myopic v s := by
            rw [r2.welfare_of_stoppingTime_eq_some .myopic v hr2_stop]
            exact (hJ_max I hlt).trans (hmono J (restrictPrefix_mono s htJ.le))
          have hsplit := (hsub I).prefix_split s hti
          have hsuf : v I (restrictInterval s t I) ≤ suffixMaxVal v t s :=
            Finset.le_sup (f := fun j ↦ v j (restrictInterval s t j)) (Finset.mem_Ioi.mpr hlt)
          have h1 : (v I (restrictPrefix s I) : ℝ) ≤
              (v I (restrictPrefix s t) : ℝ) + (v I (restrictInterval s t I) : ℝ) := by
            exact_mod_cast hsplit
          have h2 : (v I (restrictPrefix s t) : ℝ) ≤ (r2.welfare .myopic v s : ℝ) :=
            NNReal.coe_le_coe.mpr hw2_ge
          have h3 : (v I (restrictInterval s t I) : ℝ) ≤ (suffixMaxVal v t s : ℝ) :=
            NNReal.coe_le_coe.mpr hsuf
          have hw1_nonneg : (0 : ℝ) ≤ (r1.welfare .myopic v s : ℝ) := NNReal.coe_nonneg _
          linarith
    -- Integrability of each term and conclusion.
    have hmeas_none : MeasurableSet {s | r1.stoppingTime s = none} := by
      have heq : {s : SignalProfile (Fin (m + 1)) | r1.stoppingTime s = none} =
          (⋃ t : Fin (m + 1), {s | r1.stoppingTime s = some t})ᶜ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
        cases r1.stoppingTime s <;> simp
      rw [heq]
      exact (MeasurableSet.iUnion hmeas1).compl
    have hint_none : Integrable
        (fun s ↦ if r1.stoppingTime s = none then X else 0) (Measure.pi μ) := by
      refine Integrable.mono' (integrable_const X)
        (measurable_const.ite hmeas_none measurable_const).aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      have hX0 : 0 ≤ X := prophetMyopicThreshold_nonneg μ v
      split_ifs
      · rw [Real.norm_of_nonneg hX0]
      · simp [hX0]
    have hint_welfare : ∀ (r : OnlineStoppingRule (m + 1)),
        (∀ t, MeasurableSet {s | r.stoppingTime s = some t}) →
        Integrable (fun s ↦ (r.welfare .myopic v s : ℝ)) (Measure.pi μ) := by
      intro r hr
      have hmeas_w : Measurable (fun s ↦ (r.welfare .myopic v s : ℝ)) := by
        simp_rw [OnlineStoppingRule.welfare_eq_sum]
        refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
        have hm : Measurable (fun s ↦ (effectiveVal .myopic v t s : ℝ)) :=
          NNReal.continuous_coe.measurable.comp ((hmeas t).comp (measurable_restrictSignal _))
        exact hm.ite (hr t) measurable_const
      refine Integrable.mono' hint hmeas_w.aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_coe.mpr (r.welfare_le_maxMyopicVal v s)
    have hint_r1 := hint_welfare r1 hmeas1
    have hint_r2 := hint_welfare r2 hmeas2
    have hint_suf : ∀ t : Fin (m + 1), Integrable
        (fun s ↦ if r1.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) := by
      intro t
      refine Integrable.mono' hint
        ((measurable_suffixMaxVal hmeas t).ite (hmeas1 t) measurable_const).aestronglyMeasurable ?_
      refine ae_of_all _ fun s ↦ ?_
      split_ifs
      · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr (suffixMaxVal_le_maxMyopicVal hmono t s)
      · simp
    have hint_sum : Integrable (fun s ↦
        ∑ t : Fin (m + 1), if r1.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) := integrable_finsetSum _ fun t _ ↦ hint_suf t
    have hint_nr1 : Integrable (fun s ↦
        (if r1.stoppingTime s = none then X else 0) + (r1.welfare .myopic v s : ℝ))
        (Measure.pi μ) := hint_none.add hint_r1
    have hint_nr12 : Integrable (fun s ↦
        ((if r1.stoppingTime s = none then X else 0) + (r1.welfare .myopic v s : ℝ)) +
          (r2.welfare .myopic v s : ℝ))
        (Measure.pi μ) := hint_nr1.add hint_r2
    have hint_rhs : Integrable (fun s ↦
        (((if r1.stoppingTime s = none then X else 0) + (r1.welfare .myopic v s : ℝ)) +
          (r2.welfare .myopic v s : ℝ)) +
          ∑ t : Fin (m + 1), if r1.stoppingTime s = some t then (suffixMaxVal v t s : ℝ) else 0)
        (Measure.pi μ) := hint_nr12.add hint_sum
    have hmain := integral_mono hint hint_rhs hpoint
    have hadd1 := integral_add hint_nr12 hint_sum
    have hadd2 := integral_add hint_nr1 hint_r2
    have hadd3 := integral_add hint_none hint_r1
    have hsum_eq := integral_finsetSum Finset.univ fun t _ ↦ hint_suf t
    have hbound := threshold_suffix_integral_bound μ hmono hmeas hint r1 hmeas1 fun s t ht ↦ by
      have := (r1.stoppingTime_eq_some_iff.mp ht).1
      simpa [r1, prophetMechBranch1Rule] using this
    have hr2_nonneg : 0 ≤ r2.expectedWelfare μ .myopic v := by
      rw [r2.expectedWelfare_eq]
      exact integral_nonneg fun s ↦ NNReal.coe_nonneg _
    have hopt_def : ∫ s, (maxMyopicVal v s : ℝ) ∂(Measure.pi μ) = expectedOpt μ .myopic v :=
      (expectedOpt_myopic μ v).symm
    have hX_eq : X = expectedOpt μ .myopic v / 2 := rfl
    have hr1_def : ∫ s, (r1.welfare .myopic v s : ℝ) ∂(Measure.pi μ) =
        r1.expectedWelfare μ .myopic v := (r1.expectedWelfare_eq μ .myopic v).symm
    have hr2_def : ∫ s, (r2.welfare .myopic v s : ℝ) ∂(Measure.pi μ) =
        r2.expectedWelfare μ .myopic v := (r2.expectedWelfare_eq μ .myopic v).symm
    unfold prophetMyopicMechanismExpectedWelfare
    linarith

/-- **Lemma 2 (`lem:prophet-truthful`, `main.tex:460-465`)**: Algorithm 2 is universally EPIC for
myopic agents (every deterministic branch in its support is EPIC, prompt, and individually
rational), for any nonnegative threshold `X` (in particular `X = prophetMyopicThreshold μ v`). -/
public theorem prophetMyopicMechanism_isEPIC {n : ℕ} (v : Fin n → Valuation (Fin n)) (X : ℝ) :
    IsUniversallyEPIC .myopic v (prophetMyopicMechanismWith v X) ∧
    (∀ b : Bool, IsIR .myopic v
      ((prophetMyopicMechanismWith v X).allocRule b)
      ((prophetMyopicMechanismWith v X).payRule b)) ∧
    (∀ b : Bool, IsPromptPayment ((prophetMyopicMechanismWith v X).payRule b)) := by
  have hbranch1_ir : IsIR .myopic v
      ((prophetMyopicMechanismWith v X).allocRule true)
      ((prophetMyopicMechanismWith v X).payRule true) := by
    intro i s
    simp only [prophetMyopicMechanismWith, ↓reduceIte, agentUtility_eq]
    cases hwin : (prophetMechBranch1Rule v X).toOnlineAllocation.alloc s i
    · simp
    · simp only [↓reduceIte, sub_nonneg]
      have hst : (prophetMechBranch1Rule v X).stoppingTime s = some i :=
        ((prophetMechBranch1Rule v X).toOnlineAllocation_alloc_eq_true_iff s i).mp hwin
      simpa [prophetMechBranch1Rule] using
        ((prophetMechBranch1Rule v X).stoppingTime_eq_some_iff.mp hst).1
  have hbranch1_epic : IsEPIC .myopic v
      ((prophetMyopicMechanismWith v X).allocRule true)
      ((prophetMyopicMechanismWith v X).payRule true) := by
    intro i s s'_i
    let s' := Function.update s i s'_i
    simp only [prophetMyopicMechanismWith, ↓reduceIte, agentUtility_eq]
    cases htrue : (prophetMechBranch1Rule v X).toOnlineAllocation.alloc s i <;>
      cases hdev : (prophetMechBranch1Rule v X).toOnlineAllocation.alloc s' i
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, sub_nonpos]
      have hdev_st : (prophetMechBranch1Rule v X).stoppingTime s' = some i :=
        ((prophetMechBranch1Rule v X).toOnlineAllocation_alloc_eq_true_iff s' i).mp hdev
      have hlt_s : ∀ j < i, (prophetMechBranch1Rule v X).stop j s = false := fun j hj ↦ by
        have hagree : ∀ k ≤ j, s k = s' k := fun k hk ↦ by
          simp [s', ne_of_lt (hk.trans_lt hj)]
        rw [(prophetMechBranch1Rule v X).dependsOnPrefix j s s' hagree]
        exact ((prophetMechBranch1Rule v X).stoppingTime_eq_some_iff.mp hdev_st).2 j hj
      have hfail : (prophetMechBranch1Rule v X).stop i s = false := by
        by_contra hnot
        have ht : (prophetMechBranch1Rule v X).stop i s = true := by
          cases hp : (prophetMechBranch1Rule v X).stop i s <;> simp_all
        have hwin_s : (prophetMechBranch1Rule v X).stoppingTime s = some i :=
          (prophetMechBranch1Rule v X).stoppingTime_eq_some_iff.mpr ⟨ht, hlt_s⟩
        have : (prophetMechBranch1Rule v X).toOnlineAllocation.alloc s i = true :=
          ((prophetMechBranch1Rule v X).toOnlineAllocation_alloc_eq_true_iff s i).mpr hwin_s
        exact Bool.false_ne_true (htrue.symm.trans this)
      have hltX : ¬ (X ≤ (v i (restrictPrefix s i) : ℝ)) := by
        simpa [prophetMechBranch1Rule] using hfail
      push Not at hltX
      exact hltX.le
    · have hir := hbranch1_ir i s
      simp only [prophetMyopicMechanismWith, ↓reduceIte, agentUtility_eq, htrue] at hir
      simpa using hir
    · simp
  have hbranch2_epic : IsEPIC .myopic v
      ((prophetMyopicMechanismWith v X).allocRule false)
      ((prophetMyopicMechanismWith v X).payRule false) := by
    intro i s s'_i
    simp only [prophetMyopicMechanismWith, Bool.false_eq_true, ↓reduceIte, agentUtility_eq,
      sub_zero]
    rw [prophetMechBranch2Rule_indep_self v X i s s'_i]
  refine ⟨?_, ?_, ?_⟩
  · intro b _
    cases b
    · exact hbranch2_epic
    · exact hbranch1_epic
  · intro b
    cases b
    · intro i s
      simp only [prophetMyopicMechanismWith, Bool.false_eq_true, ↓reduceIte, agentUtility_eq,
        sub_zero]
      split_ifs
      · exact NNReal.coe_nonneg _
      · exact le_rfl
    · exact hbranch1_ir
  · intro b
    cases b
    · intro i s s' _; simp [prophetMyopicMechanismWith]
    · intro i s s' hagree
      simp only [prophetMyopicMechanismWith, ↓reduceIte]
      rw [(prophetMechBranch1Rule v X).toOnlineAllocation.dependsOnPrefix i s s' hagree]

end Papers.arxiv_2404_06293
