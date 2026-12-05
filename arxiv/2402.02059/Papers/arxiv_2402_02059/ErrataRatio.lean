module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Olgica Milenkovic,
   "Multiple sequences Prophet Inequality Under Observation Constraints", arXiv:2402.02059v1,
   https://arxiv.org/abs/2402.02059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2402_02059.Defs
public import Papers.arxiv_2402_02059.Decoupling

/-!
# Counterexample to the Adaptive Section III Approximation Ratio (`M = 10, n = 100, K = 1`)

This module constructs an explicit `M = 10, n = 100, K = 1` i.i.d. `Bernoulli(1 / 10)` instance
(`Counterexample10x100Space := Fin 10 × Fin 100 → Bool`) demonstrating that not only does the
intermediate decoupled upper bound in Section III (Eq. `(9)` and Eq. `(16)` / `\eqref{tsh}`,
lines 222–281) fail when adaptive sampling rules are permitted, but the `0.745` approximation
ratio of Theorem III.1 (`multi_prophet.tex:216-218`) itself fails for general adaptive policies
in `C(K)`:

* Every static allocation `c ∈ BudgetSet 10 100 1` achieves expected maximum sum at most
  `10 * (1 - (9 / 10 : ℝ) ^ 10)` (attained at `c_i = 10`), so
  `decoupledMaxSum ≤ 10 * (1 - (9 / 10 : ℝ) ^ 10) ≈ 6.513216`
  (`decoupledMaxSum_counterexample10x100Process_le`).
* The admissible adaptive greedy policy `(counterexample10x100Rule, counterexample10x100Stop)`
  tracks how many sequences have already stopped and achieves expected reward at least
  `E[min(10, Bin(100, 1 / 10))] = 10 - ∑_{k < 10} (10 - k) * Bin(100, 1 / 10){k} ≈ 8.813212`
  (`policyReward_counterexample10x100_ge`), yielding
  `decoupledMaxSum < (149 / 200) * policyReward ≤ (149 / 200) * jointOptValue`
  (`decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100`) and refuting
  the `0.745` ratio for every decoupled policy (`decoupledSingleDpStop`,
  `decoupledPiThresholdStop`, and any deterministic-schedule policy) against general adaptive
  policies (`not_decoupling_approx_ratio_of_adaptive`).

## Main declarations

* `Papers.arxiv_2402_02059.Counterexample10x100Space`,
  `Papers.arxiv_2402_02059.oneTenthUnit`,
  `Papers.arxiv_2402_02059.counterexample10x100Measure`,
  `Papers.arxiv_2402_02059.counterexample10x100Process`,
  `Papers.arxiv_2402_02059.isMultiSeqModel_counterexample10x100Process`: `M = 10`, `n = 100`
  i.i.d. `Bernoulli(1 / 10)` multi-sequence model.
* `Papers.arxiv_2402_02059.decoupledMaxSum_counterexample10x100Process_le`: exact static
  concavity bound `decoupledMaxSum ≤ 10 * (1 - (9 / 10 : ℝ) ^ 10)`.
* `Papers.arxiv_2402_02059.counterexample10x100Rule`,
  `Papers.arxiv_2402_02059.counterexample10x100Stop`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_counterexample10x100`,
  `Papers.arxiv_2402_02059.policyReward_counterexample10x100_ge`: admissible adaptive greedy
  policy achieving at least `10 - ∑ k ∈ Finset.range 10, ... ≈ 8.813212`.
* `Papers.arxiv_2402_02059.decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100`,
  `Papers.arxiv_2402_02059.not_decoupling_approx_ratio_of_adaptive`,
  `Papers.arxiv_2402_02059.not_forall_decoupling_approx_ratio`,
  `Papers.arxiv_2402_02059.not_le_decoupledMaxSum_10x100`,
  `Papers.arxiv_2402_02059.iidProphetRatio_mul_jointOptValue_ne_decoupledMaxSum_10x100`:
  refutation of the unrestricted adaptive `0.745` approximation ratio claim in Theorem III.1.

## Source correspondence

* `multi_prophet.tex`, Section III, Theorem III.1 (lines 216–218)
  and Eq. `(9)`, Eq. `(16)` (`\eqref{tsh}`), lines 222–281.

## Formalization notes

Refutes the `0.745` adaptive approximation claim of Section III Theorem III.1; see
`Papers/arxiv_2402_02059/README.md` (`## Formalization Notes` and `## Refuted Key Results`) and
`Papers/arxiv_2402_02059/Decoupling.lean` for the sharp deterministic-schedule Theorem III.1 repair.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace Papers.arxiv_2402_02059

/-- Sample space `{0, 1}^{10 × 100}` for `M = 10` sequences of horizon `n = 100`. -/
abbrev Counterexample10x100Space := Fin 10 × Fin 100 → Bool

/-- Bernoulli success probability `1 / 10` in the unit interval `I`. -/
@[expose] noncomputable def oneTenthUnit : I :=
  ⟨(1 : ℝ) / 10, by norm_num, by norm_num⟩

private theorem oneTenthUnit_val : (oneTenthUnit : ℝ) = 1 / 10 :=
  rfl

private theorem bernoulliOneTenth_singleton_true :
    (Ber(true, false, oneTenthUnit)).real {true} = 1 / 10 := by
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem oneTenthUnit (measurableSet_singleton true) rfl
    (by decide), oneTenthUnit_val]

private theorem bernoulliOneTenth_singleton_false :
    (Ber(true, false, oneTenthUnit)).real {false} = 9 / 10 := by
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem oneTenthUnit (measurableSet_singleton false)
    (by decide) rfl, oneTenthUnit_val]
  norm_num

private theorem bernoulliOneTenth_univ : Ber(true, false, oneTenthUnit) Set.univ = 1 :=
  IsProbabilityMeasure.measure_univ

/-- Product `Bernoulli(1 / 10)` probability measure on `Counterexample10x100Space`. -/
@[expose] noncomputable def counterexample10x100Measure : Measure Counterexample10x100Space :=
  Measure.pi fun _ : Fin 10 × Fin 100 ↦ Ber(true, false, oneTenthUnit)

/-- Definitional unfolding of `counterexample10x100Measure`. -/
theorem counterexample10x100Measure_def :
    counterexample10x100Measure =
      Measure.pi fun _ : Fin 10 × Fin 100 ↦ Ber(true, false, oneTenthUnit) :=
  rfl

private theorem isProbabilityMeasure_counterexample10x100Measure :
    IsProbabilityMeasure counterexample10x100Measure := by
  rw [counterexample10x100Measure_def]
  infer_instance

/-- Ten-sequence hundred-step i.i.d. `Bernoulli(1 / 10)` process on `Counterexample10x100Space`. -/
@[expose] def counterexample10x100Process (i : Fin 10) (m : Fin 100)
    (ω : Counterexample10x100Space) : ℝ :=
  if ω (i, m) then 1 else 0

/-- Definitional unfolding of `counterexample10x100Process`. -/
theorem counterexample10x100Process_def :
    counterexample10x100Process = fun (i : Fin 10) (m : Fin 100) (ω : Counterexample10x100Space) ↦
      if ω (i, m) then 1 else 0 :=
  rfl

/-- Evaluation of `counterexample10x100Process`. -/
@[simp, grind =]
theorem counterexample10x100Process_apply (i : Fin 10) (m : Fin 100)
    (ω : Counterexample10x100Space) :
    counterexample10x100Process i m ω = if ω (i, m) then 1 else 0 :=
  rfl

private theorem iIndepFun_counterexample10x100Coord :
    iIndepFun (fun (p : Fin 10 × Fin 100) (ω : Counterexample10x100Space) ↦ ω p)
      counterexample10x100Measure := by
  rw [counterexample10x100Measure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- `counterexample10x100Process` and `counterexample10x100Measure` form a valid
`IsMultiSeqModel` of `M = 10` independent sequences of `n = 100` i.i.d. `Bernoulli(1 / 10)`
variables. -/
theorem isMultiSeqModel_counterexample10x100Process :
    IsMultiSeqModel counterexample10x100Process counterexample10x100Measure where
  nonneg i m ω := by
    simp only [counterexample10x100Process_apply]
    split_ifs <;> norm_num
  measurable i m :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m))
  integrable i m := by
    let _ : IsProbabilityMeasure counterexample10x100Measure :=
      isProbabilityMeasure_counterexample10x100Measure
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply (i, m))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [counterexample10x100Process_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  indep := by
    have hcomp : Function.uncurry counterexample10x100Process =
        fun (p : Fin 10 × Fin 100) (ω : Counterexample10x100Space) ↦
          (fun b : Bool ↦ if b then (1 : ℝ) else 0) (ω p) := by
      ext ⟨i, m⟩ ω; rfl
    rw [hcomp]
    exact iIndepFun_counterexample10x100Coord.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete
  identDistrib i m₁ m₂ := by
    have hcoord : ∀ p : Fin 10 × Fin 100,
        counterexample10x100Measure.map (fun ω : Counterexample10x100Space ↦ ω p) =
          Ber(true, false, oneTenthUnit) := by
      intro p
      rw [counterexample10x100Measure_def, Measure.pi_map_eval, bernoulliOneTenth_univ]
      simp
    refine ⟨((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m₁))).aemeasurable,
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m₂))).aemeasurable, ?_⟩
    have hmap : ∀ m : Fin 100,
        counterexample10x100Measure.map (counterexample10x100Process i m) =
          (counterexample10x100Measure.map (fun ω : Counterexample10x100Space ↦ ω (i, m))).map
            (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
      intro m
      rw [Measure.map_map (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
        (measurable_pi_apply (i, m))]
      rfl
    rw [hmap m₁, hmap m₂, hcoord, hcoord]

private theorem seqMaxReward_counterexample10x100_eq (i : Fin 10) {c : ℕ} (hc1 : 1 ≤ c)
    (hc100 : c ≤ 100) :
    seqMaxReward counterexample10x100Process counterexample10x100Measure i c =
      1 - (9 / 10 : ℝ) ^ c := by
  let _ : IsProbabilityMeasure counterexample10x100Measure :=
    isProbabilityMeasure_counterexample10x100Measure
  have hc0 : 0 < c := by omega
  let E : Fin 10 × Fin 100 → Set Bool := fun p ↦
    if p.1 = i ∧ p.2.1 < c then {false} else Set.univ
  have hE_meas : MeasurableSet (Set.univ.pi E) := by
    refine MeasurableSet.univ_pi fun p ↦ ?_
    by_cases hp : p.1 = i ∧ p.2.1 < c
    · simp [E, hp]
    · simp [E, hp]
  have hval : seqPrefixMax counterexample10x100Process i c =
      (Set.univ.pi E)ᶜ.indicator (1 : Counterexample10x100Space → ℝ) := by
    ext ω
    rw [seqPrefixMax_eq_sup' counterexample10x100Process i hc0 (by decide)]
    by_cases hmem : ω ∈ Set.univ.pi E
    · have hfalse : ∀ j : Fin 100, j.1 < c → ω (i, j) = false := by
        intro j hj
        have h1 := hmem (i, j) (Set.mem_univ _)
        simpa [E, hj] using h1
      have hsup0 : (Finset.univ.filter (fun j : Fin 100 ↦ j.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩)
          (fun j ↦ counterexample10x100Process i j ω) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) ?_
        · have hjc : j.1 < c := (Finset.mem_filter.mp hj).2
          simp [counterexample10x100Process_apply, hfalse j hjc]
        · have hmem0 : (⟨0, by omega⟩ : Fin 100) ∈
              Finset.univ.filter (fun j : Fin 100 ↦ j.1 < c) := by simp [hc0]
          have hle := Finset.le_sup' (fun j ↦ counterexample10x100Process i j ω) hmem0
          rw [counterexample10x100Process_apply, hfalse ⟨0, by omega⟩ hc0] at hle
          simpa using hle
      rw [hsup0, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
    · have hex : ∃ j : Fin 100, j.1 < c ∧ ω (i, j) = true := by
        by_contra hno
        push Not at hno
        refine hmem fun ⟨i', j'⟩ _ ↦ ?_
        by_cases hp : i' = i ∧ j'.1 < c
        · rcases hp with ⟨rfl, hj'⟩
          simp only [E, hj', and_self, ↓reduceIte, Set.mem_singleton_iff]
          exact Bool.eq_false_iff.mpr (hno j' hj')
        · simp [E, hp]
      rcases hex with ⟨j, hjc, htrue⟩
      have hmemj : j ∈ Finset.univ.filter (fun t : Fin 100 ↦ t.1 < c) := by simp [hjc]
      have hge : (1 : ℝ) ≤ (Finset.univ.filter (fun t : Fin 100 ↦ t.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩)
          (fun t ↦ counterexample10x100Process i t ω) := by
        simpa [counterexample10x100Process_apply, htrue] using
          Finset.le_sup' (fun t ↦ counterexample10x100Process i t ω) hmemj
      have hle : (Finset.univ.filter (fun t : Fin 100 ↦ t.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩)
          (fun t ↦ counterexample10x100Process i t ω) ≤ 1 := by
        refine Finset.sup'_le _ _ fun t _ ↦ ?_
        simp only [counterexample10x100Process_apply]
        split_ifs <;> norm_num
      have hsup1 : (Finset.univ.filter (fun t : Fin 100 ↦ t.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩)
          (fun t ↦ counterexample10x100Process i t ω) = 1 := le_antisymm hle hge
      rw [hsup1, Set.indicator_of_mem (Set.mem_compl hmem)]
      rfl
  rw [seqMaxReward_def, hval, integral_indicator_one hE_meas.compl, measureReal_compl hE_meas]
  simp only [measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
    counterexample10x100Measure_def, Measure.pi_pi]
  rw [Fintype.prod_prod_type]
  have hinner : ∀ i' : Fin 10,
      (∏ m' : Fin 100, Ber(true, false, oneTenthUnit) (E (i', m'))) =
        if i' = i then (Ber(true, false, oneTenthUnit) {false}) ^ c else 1 := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      have hterm : ∀ m' : Fin 100,
          Ber(true, false, oneTenthUnit) (E (i', m')) =
            if m'.1 < c then Ber(true, false, oneTenthUnit) {false} else 1 := by
        intro m'
        by_cases hm : m'.1 < c
        · simp [E, hm]
        · simp only [E, hm, and_false, ↓reduceIte, bernoulliOneTenth_univ]
      simp_rw [hterm]
      rw [← Finset.prod_filter]
      have hcard : (Finset.univ.filter (fun m' : Fin 100 ↦ m'.1 < c)).card = c := by
        have hbij : Finset.univ.filter (fun m' : Fin 100 ↦ m'.1 < c) =
            (Finset.univ : Finset (Fin c)).map
              ⟨fun k : Fin c ↦ (⟨k.1, by omega⟩ : Fin 100),
                fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext m'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hm ↦ ⟨⟨m'.1, hm⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      simp [Finset.prod_const, hcard]
    · have hterm : ∀ m' : Fin 100, Ber(true, false, oneTenthUnit) (E (i', m')) = 1 := by
        intro m'
        simp only [E, hi, false_and, ↓reduceIte, bernoulliOneTenth_univ]
      simp [hterm, hi]
  simp_rw [hinner]
  rw [Finset.prod_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, ENNReal.toReal_pow]
  rw [← measureReal_def, bernoulliOneTenth_singleton_false]

private theorem one_sub_nine_tenths_pow_le (c : ℕ) :
    1 - (9 / 10 : ℝ) ^ c ≤
      1 - (9 / 10 : ℝ) ^ 10 + (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) * ((c : ℝ) - 10) := by
  let r : ℝ := 9 / 10
  have hr0 : 0 ≤ r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have hr_ge : r ^ 10 - r ^ 10 * (1 - r) * ((c : ℝ) - 10) ≤ r ^ c := by
    by_cases hc : 10 ≤ c
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
      have hbern : 1 - (k : ℝ) * (1 - r) ≤ r ^ k := by
        have h := one_add_mul_le_pow (by norm_num [r] : (-2 : ℝ) ≤ -(1 - r)) k
        have h1 : (1 : ℝ) + -(1 - r) = r := by ring
        rw [h1] at h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbern (pow_nonneg hr0 10)
      have hcast : ((10 + k : ℕ) : ℝ) - 10 = (k : ℝ) := by push_cast; ring
      rw [pow_add, hcast]
      linarith
    · have hlt : c ≤ 10 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlt
      have hsum_ge : (k : ℝ) * r ^ k ≤ ∑ j ∈ Finset.range k, r ^ j := by
        calc
          (k : ℝ) * r ^ k = ∑ _j ∈ Finset.range k, r ^ k := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range k, r ^ j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              exact pow_le_pow_of_le_one hr0 hr1 (Finset.mem_range.mp hj).le
      have hgeom : (1 - r) * ∑ j ∈ Finset.range k, r ^ j = 1 - r ^ k := by
        rw [mul_comm, geom_sum_mul_neg]
      have hdiff_k : (k : ℝ) * r ^ k * (1 - r) ≤ 1 - r ^ k := by
        rw [← hgeom]
        nlinarith [mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hr1)]
      have hmul := mul_le_mul_of_nonneg_left hdiff_k (pow_nonneg hr0 c)
      have hpow10 : r ^ c * r ^ k = r ^ 10 := by rw [← pow_add, ← hk]
      have hcast : ((c : ℝ) - 10) = -(k : ℝ) := by
        have : (10 : ℝ) = (c : ℝ) + (k : ℝ) := by exact_mod_cast hk
        linarith
      have h1 : r ^ 10 * (1 - r) * (k : ℝ) = r ^ c * ((k : ℝ) * r ^ k * (1 - r)) := by
        rw [← hpow10]
        ring
      have h2 : r ^ c - r ^ 10 = r ^ c * (1 - r ^ k) := by
        rw [mul_sub, mul_one, hpow10]
      rw [hcast]
      linarith
  have h1r : 1 - r = (1 / 10 : ℝ) := by norm_num [r]
  rw [h1r] at hr_ge
  linarith

/-- On `counterexample10x100Process` (`M = 10, n = 100, K = 1`), every static allocation in
`BudgetSet 10 100 1` achieves expected maximum sum at most `10 * (1 - (9 / 10 : ℝ) ^ 10)`. -/
theorem decoupledMaxSum_counterexample10x100Process_le :
    decoupledMaxSum counterexample10x100Process counterexample10x100Measure 1 ≤
      10 * (1 - (9 / 10 : ℝ) ^ 10) := by
  have hB : (BudgetSet 10 100 1).Nonempty := by
    refine ⟨fun _ ↦ 10, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  rw [decoupledMaxSum_le_iff _ _ hB]
  intro c hc
  rcases hc with ⟨hpos, hsum⟩
  have hsum_eq : (∑ i : Fin 10, c i) = 100 := by omega
  calc
    (∑ i : Fin 10, seqMaxReward counterexample10x100Process counterexample10x100Measure i (c i))
      = ∑ i : Fin 10, (1 - (9 / 10 : ℝ) ^ (c i)) :=
          Finset.sum_congr rfl fun i _ ↦
            seqMaxReward_counterexample10x100_eq i (hpos i).1 (hpos i).2
    _ ≤ ∑ i : Fin 10,
          (1 - (9 / 10 : ℝ) ^ 10 + (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) * ((c i : ℝ) - 10)) :=
          Finset.sum_le_sum fun i _ ↦ one_sub_nine_tenths_pow_le (c i)
    _ = 10 * (1 - (9 / 10 : ℝ) ^ 10) +
          (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) * (((∑ i : Fin 10, c i : ℕ) : ℝ) - 100) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
          ring
    _ = 10 * (1 - (9 / 10 : ℝ) ^ 10) := by
          rw [hsum_eq]
          norm_num

/-- Cumulative count of stopped sequences strictly before step `m` under adaptive greedy
sampling on bit history `b : Fin 100 → Bool`. -/
def stoppedCount10x100 : ℕ → (Fin 100 → Bool) → ℕ
  | 0, _ => 0
  | m + 1, b =>
      let s := stoppedCount10x100 m b
      if h : m < 100 then
        if s < 10 ∧ (b ⟨m, h⟩ = true ∨ 100 - m ≤ 10 - s) then s + 1 else s
      else s

private theorem stoppedCount10x100_congr {m : ℕ} {b₁ b₂ : Fin 100 → Bool}
    (h : ∀ t : Fin 100, t.1 < m → b₁ t = b₂ t) :
    stoppedCount10x100 m b₁ = stoppedCount10x100 m b₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [stoppedCount10x100]
      rw [ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)]
      by_cases hm : m < 100
      · simp only [hm, ↓reduceDIte, h ⟨m, hm⟩ (Nat.lt_succ_self m)]
      · simp [hm]

private theorem stoppedCount10x100_le_ten (m : ℕ) (b : Fin 100 → Bool) :
    stoppedCount10x100 m b ≤ 10 := by
  induction m with
  | zero => simp [stoppedCount10x100]
  | succ m ih =>
      simp only [stoppedCount10x100]
      split_ifs <;> omega

private theorem stoppedCount10x100_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (b : Fin 100 → Bool) :
    stoppedCount10x100 m₁ b ≤ stoppedCount10x100 m₂ b := by
  induction m₂ with
  | zero =>
      have h0 : m₁ = 0 := by omega
      rw [h0]
  | succ m₂ ih =>
      by_cases hle : m₁ ≤ m₂
      · refine (ih hle).trans ?_
        simp only [stoppedCount10x100]
        split_ifs <;> omega
      · have heq : m₁ = m₂ + 1 := by omega
        rw [heq]

private theorem stoppedCount10x100_step_le (m : ℕ) (b : Fin 100 → Bool) :
    stoppedCount10x100 (m + 1) b ≤ stoppedCount10x100 m b + 1 := by
  simp only [stoppedCount10x100]
  split_ifs <;> omega

private theorem stoppedCount10x100_slack {m : ℕ} (hm : m ≤ 100) (b : Fin 100 → Bool) :
    10 - stoppedCount10x100 m b ≤ 100 - m := by
  induction m with
  | zero => simp [stoppedCount10x100]
  | succ m ih =>
      have hm' : m < 100 := by omega
      have ih' := ih (by omega)
      simp only [stoppedCount10x100, hm', ↓reduceDIte]
      split_ifs with hcond
      · rcases hcond with ⟨_, hbr⟩
        rcases hbr with _ | hdrain <;> omega
      · push Not at hcond
        have hlt := stoppedCount10x100_le_ten m b
        by_cases hs : stoppedCount10x100 m b < 10
        · have hnot : 10 - stoppedCount10x100 m b < 100 - m := (hcond hs).2
          omega
        · omega

private theorem stoppedCount10x100_hundred (b : Fin 100 → Bool) :
    stoppedCount10x100 100 b = 10 := by
  have h1 := stoppedCount10x100_le_ten 100 b
  have h2 := stoppedCount10x100_slack (le_refl 100) b
  omega

/-- Adaptive sequence index chosen at step `m` as a function of observed bits strictly before
step `m`. -/
def seqAtStep10x100 (m : ℕ) (b : Fin 100 → Bool) : Fin 10 :=
  if h : stoppedCount10x100 m b < 10 then ⟨stoppedCount10x100 m b, h⟩ else ⟨0, by decide⟩

private theorem seqAtStep10x100_congr {m : ℕ} {b₁ b₂ : Fin 100 → Bool}
    (h : ∀ t : Fin 100, t.1 < m → b₁ t = b₂ t) :
    seqAtStep10x100 m b₁ = seqAtStep10x100 m b₂ := by
  simp only [seqAtStep10x100, stoppedCount10x100_congr h]

/-- Sequential observed bit history along the adaptive trajectory. -/
def extractBits10x100 (ω : Counterexample10x100Space) (m : Fin 100) : Bool :=
  ω (seqAtStep10x100 m.1
      (fun t : Fin 100 ↦ if _h : t.1 < m.1 then extractBits10x100 ω t else false), m)
termination_by m.1

private theorem extractBits10x100_apply (ω : Counterexample10x100Space) (m : Fin 100) :
    extractBits10x100 ω m = ω (seqAtStep10x100 m.1 (extractBits10x100 ω), m) := by
  rw [extractBits10x100]
  congr 2
  exact seqAtStep10x100_congr fun t ht ↦ by simp [ht]

private def stopOfBits10x100From (i : Fin 10) (b : Fin 100 → Bool) (k : ℕ) : Fin 100 :=
  if hk : k < 99 then
    if stoppedCount10x100 k b = i.1 ∧ stoppedCount10x100 (k + 1) b = i.1 + 1 then
      ⟨k, by omega⟩
    else stopOfBits10x100From i b (k + 1)
  else ⟨99, by decide⟩
termination_by 99 - k

/-- Non-anticipative stopping time for sequence `i` driven by bit history `b : Fin 100 → Bool`,
returning the step at which `stoppedCount10x100` transitions from `i.1` to `i.1 + 1`. -/
def stopOfBits10x100 (i : Fin 10) (b : Fin 100 → Bool) : Fin 100 :=
  stopOfBits10x100From i b 0

private theorem exists_transition_step (i : Fin 10) (b : Fin 100 → Bool) :
    ∃ m : Fin 100,
      stoppedCount10x100 m.1 b = i.1 ∧ stoppedCount10x100 (m.1 + 1) b = i.1 + 1 := by
  have hstep : ∀ k : ℕ, k ≤ 100 →
      i.1 + 1 ≤ stoppedCount10x100 k b →
      ∃ m : Fin 100, m.1 < k ∧
        stoppedCount10x100 m.1 b = i.1 ∧ stoppedCount10x100 (m.1 + 1) b = i.1 + 1 := by
    intro k hk hge
    induction k with
    | zero =>
        simp [stoppedCount10x100] at hge
    | succ k ih =>
        by_cases hk_ge : i.1 + 1 ≤ stoppedCount10x100 k b
        · obtain ⟨m, hm_lt, hm_eq⟩ := ih (by omega) hk_ge
          exact ⟨m, Nat.lt_succ_of_lt hm_lt, hm_eq⟩
        · have hle_step := stoppedCount10x100_step_le k b
          have heq1 : stoppedCount10x100 k b = i.1 := by omega
          have heq2 : stoppedCount10x100 (k + 1) b = i.1 + 1 := by omega
          exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, heq1, heq2⟩
  obtain ⟨m, _, hm⟩ := hstep 100 (le_refl 100) (by rw [stoppedCount10x100_hundred]; omega)
  exact ⟨m, hm⟩

private theorem stopOfBits10x100From_eq_of_transition_aux {i : Fin 10} {b : Fin 100 → Bool}
    {m : Fin 100} (hm1 : stoppedCount10x100 m.1 b = i.1)
    (hm2 : stoppedCount10x100 (m.1 + 1) b = i.1 + 1) :
    ∀ (d k : ℕ), 99 - k ≤ d → k ≤ m.1 → stopOfBits10x100From i b k = m := by
  intro d
  induction d with
  | zero =>
      intro k hk99 hkm
      rw [stopOfBits10x100From]
      split_ifs with hlt hcond
      · omega
      · omega
      · have hm99 : m.1 = 99 := by have := m.2; omega
        exact Fin.ext hm99.symm
  | succ d ih =>
      intro k hk99 hkm
      rw [stopOfBits10x100From]
      split_ifs with hlt hcond
      · exact Fin.ext (by
          by_cases heq : k = m.1
          · exact heq
          · have hmono := stoppedCount10x100_mono (by omega : k + 1 ≤ m.1) b
            omega)
      · have hne : k ≠ m.1 := by
          rintro rfl
          exact hcond ⟨hm1, hm2⟩
        exact ih (k + 1) (by omega) (by omega)
      · have hm99 : m.1 = 99 := by have := m.2; omega
        exact Fin.ext hm99.symm

private theorem stopOfBits10x100_eq_of_transition {i : Fin 10} {b : Fin 100 → Bool} {m : Fin 100}
    (hm1 : stoppedCount10x100 m.1 b = i.1) (hm2 : stoppedCount10x100 (m.1 + 1) b = i.1 + 1) :
    stopOfBits10x100 i b = m :=
  stopOfBits10x100From_eq_of_transition_aux hm1 hm2 99 0 (le_refl 99) (Nat.zero_le m.1)

private theorem stopOfBits10x100_spec (i : Fin 10) (b : Fin 100 → Bool) :
    stoppedCount10x100 (stopOfBits10x100 i b).1 b = i.1 ∧
      stoppedCount10x100 ((stopOfBits10x100 i b).1 + 1) b = i.1 + 1 := by
  obtain ⟨m, hm1, hm2⟩ := exists_transition_step i b
  rw [stopOfBits10x100_eq_of_transition hm1 hm2]
  exact ⟨hm1, hm2⟩

private theorem seqAtStep10x100_stopOfBits10x100 (i : Fin 10) (b : Fin 100 → Bool) :
    seqAtStep10x100 (stopOfBits10x100 i b).1 b = i := by
  have h1 := (stopOfBits10x100_spec i b).1
  simp only [seqAtStep10x100, h1, i.2, ↓reduceDIte]

/-- Adaptive sampling rule for `M = 10, n = 100, K = 1` observing `seqAtStep10x100 m` at each
step `m : Fin 100`. -/
@[expose] def counterexample10x100Rule (m : Fin 100)
    (ω : Counterexample10x100Space) : Finset (Fin 10) :=
  {seqAtStep10x100 m.1 (extractBits10x100 ω)}

/-- Definitional unfolding of `counterexample10x100Rule`. -/
theorem counterexample10x100Rule_def :
    counterexample10x100Rule = fun (m : Fin 100) (ω : Counterexample10x100Space) ↦
      {seqAtStep10x100 m.1 (extractBits10x100 ω)} :=
  rfl

/-- Adaptive stopping rules paired with `counterexample10x100Rule`. -/
@[expose] def counterexample10x100Stop (i : Fin 10) (ω : Counterexample10x100Space) : Fin 100 :=
  stopOfBits10x100 i (extractBits10x100 ω)

/-- Definitional unfolding of `counterexample10x100Stop`. -/
theorem counterexample10x100Stop_def :
    counterexample10x100Stop = fun (i : Fin 10) (ω : Counterexample10x100Space) ↦
      stopOfBits10x100 i (extractBits10x100 ω) :=
  rfl

private theorem measurable_stoppedCount_and_extractBits :
    ∀ (k : ℕ),
      Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule k]
        (fun ω : Counterexample10x100Space ↦ stoppedCount10x100 k (extractBits10x100 ω)) ∧
      (∀ hk : k < 100,
        Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule (k + 1)]
          (fun ω : Counterexample10x100Space ↦ extractBits10x100 ω ⟨k, hk⟩))
  | 0 => by
      have hstopped :
          Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule 0]
            (fun ω : Counterexample10x100Space ↦ stoppedCount10x100 0 (extractBits10x100 ω)) :=
        measurable_const
      refine ⟨hstopped, fun hk0 ↦ ?_⟩
      have hseq0 : (fun ω : Counterexample10x100Space ↦
          seqAtStep10x100 0 (extractBits10x100 ω)) = fun _ ↦ ⟨0, by decide⟩ := by
        ext ω; simp [seqAtStep10x100, stoppedCount10x100]
      intro s _
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion s.to_countable fun b _ ↦ ?_
      have hpre : (fun ω : Counterexample10x100Space ↦ extractBits10x100 ω ⟨0, hk0⟩) ⁻¹' {b} =
          (obsPair counterexample10x100Process counterexample10x100Rule ⟨0, by decide⟩
            ⟨0, hk0⟩) ⁻¹' {(true, if b then 1 else 0)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, obsPair_apply, obsMasked_def,
          counterexample10x100Rule_def, Finset.mem_singleton, counterexample10x100Process_apply]
        have hseq_eval : seqAtStep10x100 0 (extractBits10x100 ω) = ⟨0, by decide⟩ :=
          congr_fun hseq0 ω
        have hbit : extractBits10x100 ω ⟨0, hk0⟩ = ω (⟨0, by decide⟩, ⟨0, hk0⟩) := by
          rw [extractBits10x100_apply, hseq_eval]
        rw [hseq_eval, ← hbit]
        cases extractBits10x100 ω ⟨0, hk0⟩ <;> cases b <;> simp
      rw [hpre, obsFiltration_apply, obsSigmaAlgebra_succ_of_lt _ _ hk0]
      refine ⟨?_, @MeasurableSet.of_discrete Counterexample10x100Space MeasurableSpace.pi _ _⟩
      have hcomp : Measurable[obsSigmaAlgebra counterexample10x100Process
          counterexample10x100Rule 0 ⊔ ⨆ j : Fin 10, MeasurableSpace.comap
            (obsPair counterexample10x100Process counterexample10x100Rule j ⟨0, hk0⟩)
            inferInstance]
          (obsPair counterexample10x100Process counterexample10x100Rule ⟨0, by decide⟩
            ⟨0, hk0⟩) :=
        Measurable.of_comap_le (le_sup_of_le_right (le_iSup (fun j : Fin 10 ↦
          MeasurableSpace.comap
            (obsPair counterexample10x100Process counterexample10x100Rule j ⟨0, hk0⟩)
            inferInstance) ⟨0, by decide⟩))
      exact hcomp (measurableSet_singleton _)
  | k + 1 => by
      have ih := measurable_stoppedCount_and_extractBits k
      have hstopped :
          Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule (k + 1)]
            (fun ω : Counterexample10x100Space ↦
              stoppedCount10x100 (k + 1) (extractBits10x100 ω)) := by
        by_cases hk : k < 100
        · have hprev := ih.1.mono
            ((obsFiltration counterexample10x100Process counterexample10x100Rule).mono
              (Nat.le_succ k))
            le_rfl
          have hbit := ih.2 hk
          let stepFn : ℕ × Bool → ℕ := fun sb ↦
            if sb.1 < 10 ∧ (sb.2 = true ∨ 100 - k ≤ 10 - sb.1) then sb.1 + 1 else sb.1
          have heq : (fun ω : Counterexample10x100Space ↦
              stoppedCount10x100 (k + 1) (extractBits10x100 ω)) =
              stepFn ∘ (fun ω ↦
                (stoppedCount10x100 k (extractBits10x100 ω), extractBits10x100 ω ⟨k, hk⟩)) := by
            ext ω
            simp only [Function.comp_apply, stoppedCount10x100, hk, ↓reduceDIte, stepFn]
          rw [heq]
          exact (Measurable.of_discrete (f := stepFn)).comp (hprev.prodMk hbit)
        · have heq : (fun ω : Counterexample10x100Space ↦
              stoppedCount10x100 (k + 1) (extractBits10x100 ω)) =
              fun ω ↦ stoppedCount10x100 k (extractBits10x100 ω) := by
            ext ω
            simp [stoppedCount10x100, hk]
          rw [heq]
          exact ih.1.mono
            ((obsFiltration counterexample10x100Process counterexample10x100Rule).mono
              (Nat.le_succ k))
            le_rfl
      refine ⟨hstopped, fun hk1 ↦ ?_⟩
      have hseq :
          Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule (k + 1)]
            (fun ω : Counterexample10x100Space ↦
              seqAtStep10x100 (k + 1) (extractBits10x100 ω)) :=
        (Measurable.of_discrete
          (f := fun s : ℕ ↦ if h : s < 10 then (⟨s, h⟩ : Fin 10) else ⟨0, by decide⟩)).comp
          hstopped
      intro s _
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion s.to_countable fun b _ ↦ ?_
      have hpre : (fun ω : Counterexample10x100Space ↦ extractBits10x100 ω ⟨k + 1, hk1⟩) ⁻¹' {b} =
          ⋃ i : Fin 10,
            ((fun ω ↦ seqAtStep10x100 (k + 1) (extractBits10x100 ω)) ⁻¹' {i} ∩
              (obsPair counterexample10x100Process counterexample10x100Rule i ⟨k + 1, hk1⟩) ⁻¹'
                {(true, if b then 1 else 0)}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
          obsPair_apply, obsMasked_def, counterexample10x100Rule_def, Finset.mem_singleton,
          counterexample10x100Process_apply]
        have hbit : extractBits10x100 ω ⟨k + 1, hk1⟩ =
            ω (seqAtStep10x100 (k + 1) (extractBits10x100 ω), ⟨k + 1, hk1⟩) :=
          extractBits10x100_apply ω ⟨k + 1, hk1⟩
        constructor
        · intro hb
          refine ⟨seqAtStep10x100 (k + 1) (extractBits10x100 ω), rfl, ?_⟩
          simp [← hbit, hb]
        · rintro ⟨i, rfl, hval⟩
          rw [← hbit] at hval
          cases hb : extractBits10x100 ω ⟨k + 1, hk1⟩ <;> cases b <;> simp [hb] at hval ⊢
      rw [hpre]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hi1 : MeasurableSet[obsFiltration counterexample10x100Process counterexample10x100Rule
          (k + 2)] ((fun ω ↦ seqAtStep10x100 (k + 1) (extractBits10x100 ω)) ⁻¹' {i}) :=
        ((obsFiltration counterexample10x100Process counterexample10x100Rule).mono
          (Nat.le_succ (k + 1))) _ (hseq (measurableSet_singleton i))
      have hi2 : MeasurableSet[obsFiltration counterexample10x100Process counterexample10x100Rule
          (k + 2)]
          ((obsPair counterexample10x100Process counterexample10x100Rule i ⟨k + 1, hk1⟩) ⁻¹'
            {(true, if b then 1 else 0)}) := by
        rw [obsFiltration_apply, obsSigmaAlgebra_succ_of_lt _ _ hk1]
        refine ⟨?_, @MeasurableSet.of_discrete Counterexample10x100Space MeasurableSpace.pi _ _⟩
        have hcomp : Measurable[obsSigmaAlgebra counterexample10x100Process
            counterexample10x100Rule (k + 1) ⊔ ⨆ j : Fin 10, MeasurableSpace.comap
              (obsPair counterexample10x100Process counterexample10x100Rule j ⟨k + 1, hk1⟩)
              inferInstance]
            (obsPair counterexample10x100Process counterexample10x100Rule i ⟨k + 1, hk1⟩) :=
          Measurable.of_comap_le (le_sup_of_le_right (le_iSup (fun j : Fin 10 ↦
            MeasurableSpace.comap
              (obsPair counterexample10x100Process counterexample10x100Rule j ⟨k + 1, hk1⟩)
              inferInstance) i))
        exact hcomp (measurableSet_singleton _)
      exact hi1.inter hi2

/-- `(counterexample10x100Rule, counterexample10x100Stop)` is an admissible joint policy under
per-step observation budget `K = 1`. -/
theorem isAdmissiblePolicy_counterexample10x100 :
    IsAdmissiblePolicy counterexample10x100Process counterexample10x100Rule
      counterexample10x100Stop 1 := by
  have hrule : IsSamplingRule counterexample10x100Process counterexample10x100Rule := by
    rw [isSamplingRule_iff_obsSigmaAlgebra (fun _ _ ↦ Measurable.of_discrete)]
    intro m
    have hstopped := (measurable_stoppedCount_and_extractBits m.1).1
    have hseq :
        Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule m.1]
          (fun ω : Counterexample10x100Space ↦ seqAtStep10x100 m.1 (extractBits10x100 ω)) :=
      (Measurable.of_discrete
        (f := fun s : ℕ ↦ if h : s < 10 then (⟨s, h⟩ : Fin 10) else ⟨0, by decide⟩)).comp
        hstopped
    have hmeas : Measurable[obsFiltration counterexample10x100Process counterexample10x100Rule m.1]
        (counterexample10x100Rule m) :=
      (Measurable.of_discrete (f := fun i : Fin 10 ↦ ({i} : Finset (Fin 10)))).comp hseq
    exact hmeas.mono inf_le_left le_rfl
  refine ⟨hrule, fun m ω ↦ ?_, fun i ↦ ?_, fun i ω ↦ ?_⟩
  · simp [counterexample10x100Rule_def]
  · rw [← stoppingTimeOfFin_def, isStoppingTime_stoppingTimeOfFin_iff]
    intro m
    have hpre : {ω : Counterexample10x100Space | counterexample10x100Stop i ω = m} =
        ((fun ω ↦ stoppedCount10x100 m.1 (extractBits10x100 ω)) ⁻¹' {i.1}) ∩
          ((fun ω ↦ stoppedCount10x100 (m.1 + 1) (extractBits10x100 ω)) ⁻¹' {i.1 + 1}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, counterexample10x100Stop_def, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hstop
        have hsp := stopOfBits10x100_spec i (extractBits10x100 ω)
        rw [hstop] at hsp
        exact hsp
      · rintro ⟨hm1, hm2⟩
        exact stopOfBits10x100_eq_of_transition hm1 hm2
    rw [hpre]
    have hm1 : MeasurableSet[obsFiltration counterexample10x100Process
        counterexample10x100Rule (m.1 + 1)]
        ((fun ω ↦ stoppedCount10x100 m.1 (extractBits10x100 ω)) ⁻¹' {i.1}) :=
      ((obsFiltration counterexample10x100Process counterexample10x100Rule).mono
        (Nat.le_succ m.1)) _
        ((measurable_stoppedCount_and_extractBits m.1).1 (measurableSet_singleton i.1))
    have hm2 : MeasurableSet[obsFiltration counterexample10x100Process
        counterexample10x100Rule (m.1 + 1)]
        ((fun ω ↦ stoppedCount10x100 (m.1 + 1) (extractBits10x100 ω)) ⁻¹' {i.1 + 1}) :=
      (measurable_stoppedCount_and_extractBits (m.1 + 1)).1 (measurableSet_singleton (i.1 + 1))
    exact hm1.inter hm2
  · simp [counterexample10x100Rule_def, counterexample10x100Stop_def,
      seqAtStep10x100_stopOfBits10x100]

private theorem measurable_extractBits10x100 : Measurable extractBits10x100 := by
  refine Measurable.of_eval fun m ↦ ?_
  have h1 := (measurable_stoppedCount_and_extractBits m.1).2 m.2
  exact h1.mono ((obsFiltration counterexample10x100Process counterexample10x100Rule).le _) le_rfl

private theorem counterexample10x100Measure_map_extractBits :
    counterexample10x100Measure.map extractBits10x100 =
      Measure.pi fun _ : Fin 100 ↦ Ber(true, false, oneTenthUnit) := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply measurable_extractBits10x100 (measurableSet_singleton b)]
  let E : Fin 10 × Fin 100 → Set Bool := fun p ↦
    if p.1 = seqAtStep10x100 p.2.1 b then {b p.2} else Set.univ
  have hpre : extractBits10x100 ⁻¹' {b} = Set.univ.pi E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, E]
    constructor
    · rintro rfl ⟨i, m⟩
      by_cases hi : i = seqAtStep10x100 m.1 (extractBits10x100 ω)
      · subst hi
        simp [extractBits10x100_apply]
      · simp [hi]
    · intro hω
      ext ⟨k, hk⟩
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          have hseq : seqAtStep10x100 k (extractBits10x100 ω) = seqAtStep10x100 k b :=
            seqAtStep10x100_congr fun t ht ↦ ih t.1 ht t.2
          have h1 := hω (seqAtStep10x100 k b, ⟨k, hk⟩)
          simp only [↓reduceIte, Set.mem_singleton_iff] at h1
          rw [extractBits10x100_apply, hseq, h1]
  have hpi_b : ({b} : Set (Fin 100 → Bool)) = Set.univ.pi (fun m ↦ {b m}) := by
    ext x
    simp [funext_iff]
  rw [hpre, counterexample10x100Measure_def, Measure.pi_pi, hpi_b, Measure.pi_pi]
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_eq_single (seqAtStep10x100 m.1 b)]
  · simp [E]
  · intro i _ hi
    simp only [E, hi, ↓reduceIte, bernoulliOneTenth_univ]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private def trueCount {N : ℕ} (b : Fin N → Bool) : ℕ :=
  ∑ t : Fin N, if b t then 1 else 0

private def hitCount10x100 (m : ℕ) (b : Fin 100 → Bool) : ℕ :=
  ∑ t : Fin 100, if t.1 < m ∧ stoppedCount10x100 t.1 b < 10 ∧ b t = true then 1 else 0

private theorem hitCount10x100_zero (b : Fin 100 → Bool) : hitCount10x100 0 b = 0 := by
  simp [hitCount10x100]

private theorem hitCount10x100_succ {m : ℕ} (hm : m < 100) (b : Fin 100 → Bool) :
    hitCount10x100 (m + 1) b =
      hitCount10x100 m b + if stoppedCount10x100 m b < 10 ∧ b ⟨m, hm⟩ = true then 1 else 0 := by
  simp only [hitCount10x100]
  have hpt : ∀ t : Fin 100,
      (if t.1 < m + 1 ∧ stoppedCount10x100 t.1 b < 10 ∧ b t = true then 1 else 0) =
      (if t.1 < m ∧ stoppedCount10x100 t.1 b < 10 ∧ b t = true then 1 else 0) +
      (if t = ⟨m, hm⟩ then
        if stoppedCount10x100 m b < 10 ∧ b ⟨m, hm⟩ = true then 1 else 0 else 0) := by
    intro t
    by_cases ht : t = ⟨m, hm⟩
    · subst ht
      simp
    · have hne : t.1 ≠ m := fun h ↦ ht (Fin.ext h)
      have hiff : t.1 < m + 1 ↔ t.1 < m := by omega
      simp [ht, hiff]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private theorem stoppedCount10x100_eq_hitCount_or_slack {m : ℕ} (hm : m ≤ 100)
    (b : Fin 100 → Bool) :
    stoppedCount10x100 m b = hitCount10x100 m b ∨ 10 - stoppedCount10x100 m b = 100 - m := by
  induction m with
  | zero =>
      left
      simp [stoppedCount10x100, hitCount10x100_zero]
  | succ m ih =>
      have hm' : m < 100 := by omega
      have hsl := stoppedCount10x100_slack (by omega : m ≤ 100) b
      rcases ih (by omega) with heq | hdrain
      · simp only [stoppedCount10x100, hm', ↓reduceDIte, hitCount10x100_succ hm' b]
        by_cases hs : stoppedCount10x100 m b < 10
        · by_cases hbit : b ⟨m, hm'⟩ = true
          · left
            simp only [hs, hbit, true_or, and_self, ↓reduceIte]
            rw [heq]
          · by_cases hdr : 100 - m ≤ 10 - stoppedCount10x100 m b
            · right
              simp only [hs, hbit, hdr, or_true, and_self, ↓reduceIte]
              omega
            · left
              simp only [hs, hbit, hdr, or_self, and_false, ↓reduceIte, Bool.false_eq_true,
                add_zero]
              exact heq
        · left
          simp only [hs, false_and, ↓reduceIte, add_zero]
          exact heq
      · have hs : stoppedCount10x100 m b < 10 := by omega
        right
        simp only [stoppedCount10x100, hm', ↓reduceDIte, hs,
          show 100 - m ≤ 10 - stoppedCount10x100 m b by omega, or_true, and_self, ↓reduceIte]
        omega

private theorem hitCount10x100_ge_min (b : Fin 100 → Bool) :
    min 10 (trueCount b) ≤ hitCount10x100 100 b := by
  by_cases hfull : ∀ t : Fin 100, stoppedCount10x100 t.1 b < 10
  · have hsum_eq : hitCount10x100 100 b = trueCount b := by
      simp only [hitCount10x100, trueCount]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [t.2, hfull t]
    rw [hsum_eq]
    exact min_le_right 10 (trueCount b)
  · push Not at hfull
    obtain ⟨t, ht⟩ := hfull
    have h10 : stoppedCount10x100 t.1 b = 10 :=
      le_antisymm (stoppedCount10x100_le_ten t.1 b) ht
    have hnot_drain : 10 - stoppedCount10x100 t.1 b ≠ 100 - t.1 := by omega
    have hhit_t : hitCount10x100 t.1 b = 10 := by
      rcases stoppedCount10x100_eq_hitCount_or_slack (by omega : t.1 ≤ 100) b with h1 | h2
      · rw [← h1, h10]
      · exact False.elim (hnot_drain h2)
    have hhit_mono : hitCount10x100 t.1 b ≤ hitCount10x100 100 b := by
      simp only [hitCount10x100]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 ⟨by omega, h1.2⟩)
      · exact Nat.zero_le _
      · exact le_rfl
    exact (min_le_left 10 (trueCount b)).trans (hhit_t ▸ hhit_mono)

private theorem reward_ge_min_trueCount (b : Fin 100 → Bool) :
    min 10 (trueCount b) ≤ ∑ i : Fin 10, if b (stopOfBits10x100 i b) then 1 else 0 := by
  refine (hitCount10x100_ge_min b).trans ?_
  let S : Finset (Fin 100) :=
    Finset.univ.filter fun t ↦ stoppedCount10x100 t.1 b < 10 ∧ b t = true
  have hhit_card : hitCount10x100 100 b = S.card := by
    simp only [hitCount10x100, S, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [t.2]
  have hrew_card : (∑ i : Fin 10, if b (stopOfBits10x100 i b) then 1 else 0) =
      (Finset.univ.filter fun i : Fin 10 ↦ b (stopOfBits10x100 i b) = true).card := by
    rw [Finset.card_filter]
  rw [hhit_card, hrew_card]
  let f : Fin 100 → Fin 10 := fun t ↦
    if h : stoppedCount10x100 t.1 b < 10 then ⟨stoppedCount10x100 t.1 b, h⟩ else ⟨0, by decide⟩
  refine Finset.card_le_card_of_injOn f (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
  · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht
    rcases ht with ⟨hs, hbit⟩
    simp only [f, hs, ↓reduceDIte, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hsucc : stoppedCount10x100 (t.1 + 1) b = stoppedCount10x100 t.1 b + 1 := by
      simp [stoppedCount10x100, t.2, hs, hbit]
    have hstop : stopOfBits10x100 ⟨stoppedCount10x100 t.1 b, hs⟩ b = t :=
      stopOfBits10x100_eq_of_transition rfl hsucc
    rw [hstop, hbit]
  · simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht₁ ht₂
    have hf₁ : f t₁ = ⟨stoppedCount10x100 t₁.1 b, ht₁.1⟩ := by simp [f, ht₁.1]
    have hf₂ : f t₂ = ⟨stoppedCount10x100 t₂.1 b, ht₂.1⟩ := by simp [f, ht₂.1]
    rw [hf₁, hf₂] at heq
    have hseq_eq : stoppedCount10x100 t₁.1 b = stoppedCount10x100 t₂.1 b := congrArg Fin.val heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hsucc1 : stoppedCount10x100 (t₁.1 + 1) b = stoppedCount10x100 t₁.1 b + 1 := by
        simp [stoppedCount10x100, t₁.2, ht₁.1, ht₁.2]
      have hmono := stoppedCount10x100_mono (by omega : t₁.1 + 1 ≤ t₂.1) b
      omega
    · have hsucc2 : stoppedCount10x100 (t₂.1 + 1) b = stoppedCount10x100 t₂.1 b + 1 := by
        simp [stoppedCount10x100, t₂.2, ht₂.1, ht₂.2]
      have hmono := stoppedCount10x100_mono (by omega : t₂.1 + 1 ≤ t₁.1) b
      omega

private theorem map_trueCount_pi_bernoulli (p : I) :
    ∀ N : ℕ, (Measure.pi fun _ : Fin N ↦ Ber(true, false, p)).map (trueCount (N := N)) = Bin(N, p)
  | 0 => by
      have h0 : trueCount (N := 0) = fun _ ↦ 0 := by
        ext b; simp [trueCount]
      rw [h0, Measure.map_const, IsProbabilityMeasure.measure_univ, one_smul, binomial_zero]
  | N + 1 => by
      refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
      let μ₁ : Measure Bool := Ber(true, false, p)
      let μN : Measure (Fin N → Bool) := Measure.pi fun _ : Fin N ↦ μ₁
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Bool) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ μ₁) 0
      have hprod_eq : (Measure.pi fun _ : Fin (N + 1) ↦ μ₁).map (trueCount (N := N + 1)) =
          (μ₁.prod μN).map (fun x : Bool × (Fin N → Bool) ↦
            (if x.1 then 1 else 0) + trueCount x.2) := by
        have hcomp : trueCount (N := N + 1) =
            (fun x : Bool × (Fin N → Bool) ↦ (if x.1 then 1 else 0) + trueCount x.2) ∘ e := by
          ext b
          simp only [Function.comp_apply, trueCount, Fin.sum_univ_succ, e,
            MeasurableEquiv.piFinSuccAbove_apply]
          rfl
        rw [hcomp, ← Measure.map_map Measurable.of_discrete e.measurable, hmp.map_eq]
      rw [hprod_eq, measureReal_def, Measure.map_apply Measurable.of_discrete
        (measurableSet_singleton k)]
      let g : Bool × (Fin N → Bool) → ℝ := fun x ↦
        if (if x.1 then 1 else 0) + trueCount x.2 = k then 1 else 0
      have hg_int : Integrable g (μ₁.prod μN) := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          (Measurable.of_discrete (f := g)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [g, Real.norm_eq_abs]
        split_ifs <;> norm_num
      have hind_eq : ((μ₁.prod μN)
          ((fun x : Bool × (Fin N → Bool) ↦ (if x.1 then 1 else 0) + trueCount x.2) ⁻¹'
            {k})).toReal =
          ∫ x, g x ∂(μ₁.prod μN) := by
        let T : Set (Bool × (Fin N → Bool)) :=
          (fun x : Bool × (Fin N → Bool) ↦ (if x.1 then 1 else 0) + trueCount x.2) ⁻¹' {k}
        have hset : g = T.indicator (1 : Bool × (Fin N → Bool) → ℝ) := by
          ext x; simp [g, T, Set.indicator]
        rw [hset, integral_indicator_one (Measurable.of_discrete (measurableSet_singleton k)),
          measureReal_def]
      rw [hind_eq, integral_prod _ hg_int]
      have hN : ∀ j : ℕ, (μN.map (trueCount (N := N))).real {j} = Bin(N, p).real {j} := by
        intro j
        exact congrArg (fun ν : Measure ℕ ↦ ν.real {j}) (map_trueCount_pi_bernoulli p N)
      have hslice : ∀ a : Bool,
          (∫ u : Fin N → Bool, g (a, u) ∂μN) =
            if a then (if k = 0 then 0 else Bin(N, p).real {k - 1}) else Bin(N, p).real {k} := by
        intro a
        cases a
        · let S : Set (Fin N → Bool) := (trueCount (N := N)) ⁻¹' {k}
          have hset : (fun u ↦ g (false, u)) = S.indicator (1 : (Fin N → Bool) → ℝ) := by
            ext u; simp [g, S, Set.indicator]
          rw [hset]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [integral_indicator_one (Measurable.of_discrete (measurableSet_singleton k)),
            measureReal_def, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
            ← measureReal_def, hN k]
        · simp only [↓reduceIte]
          cases k with
          | zero =>
              have hzero : (fun u : Fin N → Bool ↦ g (true, u)) = fun _ ↦ 0 := by
                ext u; simp [g]
              simp [hzero]
          | succ k' =>
              let S : Set (Fin N → Bool) := (trueCount (N := N)) ⁻¹' {k'}
              have hset : (fun u ↦ g (true, u)) = S.indicator (1 : (Fin N → Bool) → ℝ) := by
                ext u
                simp only [g, S, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff,
                  Set.indicator, Pi.one_apply]
                split_ifs with h1 h2
                · rfl
                · omega
                · omega
                · rfl
              rw [hset]
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
              rw [integral_indicator_one (Measurable.of_discrete (measurableSet_singleton k')),
                measureReal_def,
                ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton k'),
                ← measureReal_def, hN k']
      simp_rw [hslice]
      rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero =>
          simp only [↓reduceIte, binomial_real_zero]
          rw [pow_succ']
          ring
      | succ k' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, binomial_real_singleton]
          by_cases hkN : k' ≤ N
          · by_cases hlt : k' < N
            · have hdiff1 : N - k' = N - (k' + 1) + 1 := by omega
              have hdiff2 : (N + 1) - (k' + 1) = N - k' := by omega
              rw [hdiff2, Nat.choose_succ_succ, Nat.cast_add]
              rw [show (1 - (p : ℝ)) ^ (N - k') =
                (1 - (p : ℝ)) * (1 - (p : ℝ)) ^ (N - (k' + 1)) by rw [hdiff1, pow_succ']]
              ring
            · have heq : k' = N := by omega
              subst heq
              simp [Nat.choose_self, Nat.choose_succ_self, pow_succ']
          · have hgt1 : N < k' := by omega
            have hgt2 : N < k' + 1 := by omega
            have hgt3 : N + 1 < k' + 1 := by omega
            simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2,
              Nat.choose_eq_zero_of_lt hgt3]

private theorem sum_binomial_tail_eq :
    (∑ k ∈ Finset.range 10, (10 - (k : ℝ)) *
      ((Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k))) <
      119 / 100 := by
  have c0 : Nat.choose 100 0 = 1 := rfl
  have c1 : Nat.choose 100 1 = 100 := Nat.choose_one_right 100
  have c2 : Nat.choose 100 2 = 4950 := by
    have h := Nat.choose_succ_right_eq 100 1; rw [c1] at h; norm_num at h; omega
  have c3 : Nat.choose 100 3 = 161700 := by
    have h := Nat.choose_succ_right_eq 100 2; rw [c2] at h; norm_num at h; omega
  have c4 : Nat.choose 100 4 = 3921225 := by
    have h := Nat.choose_succ_right_eq 100 3; rw [c3] at h; norm_num at h; omega
  have c5 : Nat.choose 100 5 = 75287520 := by
    have h := Nat.choose_succ_right_eq 100 4; rw [c4] at h; norm_num at h; omega
  have c6 : Nat.choose 100 6 = 1192052400 := by
    have h := Nat.choose_succ_right_eq 100 5; rw [c5] at h; norm_num at h; omega
  have c7 : Nat.choose 100 7 = 16007560800 := by
    have h := Nat.choose_succ_right_eq 100 6; rw [c6] at h; norm_num at h; omega
  have c8 : Nat.choose 100 8 = 186087894300 := by
    have h := Nat.choose_succ_right_eq 100 7; rw [c7] at h; norm_num at h; omega
  have c9 : Nat.choose 100 9 = 1902231808400 := by
    have h := Nat.choose_succ_right_eq 100 8; rw [c8] at h; norm_num at h; omega
  have h10 : ∀ k ∈ Finset.range 10, (10 - (k : ℝ)) *
      ((Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k)) =
      (10 - (k : ℝ)) * (Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k) :=
    fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl h10]
  iterate 10 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  norm_num

private theorem integrable_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (f : Fin M → Ω → ℝ) (hf : ∀ i : Fin M, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin M, f i ω) P := by
  have hgen : ∀ s : Finset (Fin M), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a).add ih
  exact hgen Finset.univ

private theorem integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (f : Fin M → Ω → ℝ) (hf : ∀ i : Fin M, Integrable (f i) P) :
    (∫ ω, (∑ i : Fin M, f i ω) ∂P) = ∑ i : Fin M, ∫ ω, f i ω ∂P := by
  have hgen : ∀ s : Finset (Fin M),
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
              simp_rw [Finset.sum_insert hb]
              exact (hf b).add iht
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hf a) hs, ih]
  exact hgen Finset.univ

/-- Expected total reward of `counterexample10x100Stop` under `counterexample10x100Measure`
strictly exceeds `881 / 100`. -/
theorem policyReward_counterexample10x100_ge :
    (881 / 100 : ℝ) <
      policyReward counterexample10x100Process counterexample10x100Measure
        counterexample10x100Stop := by
  let _ : IsProbabilityMeasure counterexample10x100Measure :=
    isProbabilityMeasure_counterexample10x100Measure
  have hmod := isMultiSeqModel_counterexample10x100Process
  have hpol := isAdmissiblePolicy_counterexample10x100
  have hint : ∀ i : Fin 10,
      Integrable (fun ω ↦ counterexample10x100Process i (counterexample10x100Stop i ω) ω)
        counterexample10x100Measure :=
    fun i ↦ hpol.integrable_eval (hmod.integrable i)
  have hrew_sum :
      policyReward counterexample10x100Process counterexample10x100Measure
        counterexample10x100Stop =
      ∫ ω, (∑ i : Fin 10, counterexample10x100Process i (counterexample10x100Stop i ω) ω)
        ∂counterexample10x100Measure := by
    rw [policyReward_def, integral_fin_sum _ hint]
  let g : (Fin 100 → Bool) → ℝ := fun b ↦ ((min 10 (trueCount b) : ℕ) : ℝ)
  have hle_pt : ∀ ω : Counterexample10x100Space,
      g (extractBits10x100 ω) ≤
        ∑ i : Fin 10, counterexample10x100Process i (counterexample10x100Stop i ω) ω := by
    intro ω
    have hnat : min 10 (trueCount (extractBits10x100 ω)) ≤
        ∑ i : Fin 10, if extractBits10x100 ω (stopOfBits10x100 i (extractBits10x100 ω))
          then 1 else 0 :=
      reward_ge_min_trueCount (extractBits10x100 ω)
    have hsum_cast :
        ((∑ i : Fin 10, if extractBits10x100 ω (stopOfBits10x100 i (extractBits10x100 ω))
          then 1 else 0 : ℕ) : ℝ) =
        ∑ i : Fin 10, counterexample10x100Process i (counterexample10x100Stop i ω) ω := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [counterexample10x100Process_apply, counterexample10x100Stop_def]
      have hseq : (i, stopOfBits10x100 i (extractBits10x100 ω)) =
          (seqAtStep10x100 (stopOfBits10x100 i (extractBits10x100 ω)).1 (extractBits10x100 ω),
            stopOfBits10x100 i (extractBits10x100 ω)) := by
        rw [seqAtStep10x100_stopOfBits10x100]
      rw [hseq, ← extractBits10x100_apply ω (stopOfBits10x100 i (extractBits10x100 ω))]
      split_ifs <;> simp
    rw [← hsum_cast]
    exact Nat.cast_le.mpr hnat
  have hg_int : Integrable (fun ω ↦ g (extractBits10x100 ω)) counterexample10x100Measure := by
    refine Integrable.mono' (integrable_const (10 : ℝ))
      ((Measurable.of_discrete (f := g)).comp measurable_extractBits10x100).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [g, Real.norm_eq_abs, Nat.abs_cast]
    exact Nat.cast_le.mpr (min_le_left 10 (trueCount (extractBits10x100 ω)))
  have hint_all : Integrable
      (fun ω ↦ ∑ i : Fin 10, counterexample10x100Process i (counterexample10x100Stop i ω) ω)
      counterexample10x100Measure := integrable_fin_sum _ hint
  have hge_int :
      (∫ ω, g (extractBits10x100 ω) ∂counterexample10x100Measure) ≤
        policyReward counterexample10x100Process counterexample10x100Measure
          counterexample10x100Stop := by
    rw [hrew_sum]
    exact integral_mono hg_int hint_all hle_pt
  let f : ℕ → ℝ := fun k ↦ ((min 10 k : ℕ) : ℝ)
  have hbin_eq :
      (∫ ω, g (extractBits10x100 ω) ∂counterexample10x100Measure) =
        ∫ k : ℕ, f k ∂Bin(100, oneTenthUnit) := by
    rw [← integral_map measurable_extractBits10x100.aemeasurable
      (Measurable.of_discrete (f := g)).aestronglyMeasurable,
      counterexample10x100Measure_map_extractBits]
    have hg_tc : (fun b : Fin 100 → Bool ↦ g b) = fun b ↦ f (trueCount b) := rfl
    rw [hg_tc, ← integral_map (Measurable.of_discrete (f := trueCount)).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable,
      map_trueCount_pi_bernoulli oneTenthUnit 100]
  rw [hbin_eq, integral_binomial] at hge_int
  have hsum1 :
      (∑ k ∈ Finset.Iic 100, (Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k *
        (9 / 10 : ℝ) ^ (100 - k)) = 1 := by
    have hpow := add_pow (1 / 10 : ℝ) (9 / 10 : ℝ) 100
    rw [show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, one_pow, Nat.range_succ_eq_Iic] at hpow
    calc
      (∑ k ∈ Finset.Iic 100, (Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k *
          (9 / 10 : ℝ) ^ (100 - k))
        = ∑ m ∈ Finset.Iic 100, (1 / 10 : ℝ) ^ m * (9 / 10 : ℝ) ^ (100 - m) *
            (Nat.choose 100 m : ℝ) := Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 := hpow.symm
  have hprob_eq : ∀ k : ℕ,
      (Nat.choose 100 k : ℝ) * (oneTenthUnit : ℝ) ^ k * (1 - (oneTenthUnit : ℝ)) ^ (100 - k) =
        (Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k) := fun k ↦ by
    rw [oneTenthUnit_val]
    norm_num
  have hsplit :
      (∑ k ∈ Finset.Iic 100,
        ((Nat.choose 100 k : ℝ) * (oneTenthUnit : ℝ) ^ k *
          (1 - (oneTenthUnit : ℝ)) ^ (100 - k)) • f k) =
      10 - ∑ k ∈ Finset.range 10, (10 - (k : ℝ)) *
        ((Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k)) := by
    have hterm_eq : ∀ k ∈ Finset.Iic 100,
        ((Nat.choose 100 k : ℝ) * (oneTenthUnit : ℝ) ^ k *
          (1 - (oneTenthUnit : ℝ)) ^ (100 - k)) • f k =
        10 * ((Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k)) -
        (if k < 10 then (10 - (k : ℝ)) *
          ((Nat.choose 100 k : ℝ) * (1 / 10 : ℝ) ^ k * (9 / 10 : ℝ) ^ (100 - k)) else 0) := by
      intro k _
      rw [smul_eq_mul, hprob_eq]
      by_cases hk : k < 10
      · have hmin : min 10 k = k := min_eq_right hk.le
        simp only [f, hmin, hk, ↓reduceIte]
        ring
      · have hmin : min 10 k = 10 := min_eq_left (by omega)
        simp only [f, hmin, hk, ↓reduceIte, Nat.cast_ofNat]
        ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
    congr 1
    have hsub : (Finset.Iic 100).filter (· < 10) = Finset.range 10 := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_range]; omega
    rw [← Finset.sum_filter, ← hsub, Finset.sum_filter]
  rw [hsplit] at hge_int
  linarith [sum_binomial_tail_eq]

/-- Refutation of the Section III `0.745` approximation claim for general adaptive policies
(`multi_prophet.tex:216-218`): on `counterexample10x100Process` (`M = 10, n = 100, K = 1`),
`decoupledMaxSum < (149 / 200) * jointOptValue`. -/
theorem decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100 :
    decoupledMaxSum counterexample10x100Process counterexample10x100Measure 1 <
      iidProphetRatio *
        jointOptValue counterexample10x100Process counterexample10x100Measure 1 := by
  have hmod := isMultiSeqModel_counterexample10x100Process
  have hle : policyReward counterexample10x100Process counterexample10x100Measure
      counterexample10x100Stop ≤
      jointOptValue counterexample10x100Process counterexample10x100Measure 1 :=
    le_jointOptValue hmod.nonneg hmod.integrable isAdmissiblePolicy_counterexample10x100
  have hdec := decoupledMaxSum_counterexample10x100Process_le
  have hadp := policyReward_counterexample10x100_ge
  have hnum : (10 : ℝ) * (1 - (9 / 10 : ℝ) ^ 10) < (149 / 200 : ℝ) * (881 / 100 : ℝ) := by
    norm_num
  have hmul : iidProphetRatio * (881 / 100 : ℝ) < iidProphetRatio *
      jointOptValue counterexample10x100Process counterexample10x100Measure 1 :=
    mul_lt_mul_of_pos_left (hadp.trans_le hle) iidProphetRatio_pos
  rw [iidProphetRatio_def] at hmul ⊢
  linarith

/-- No deterministic-schedule policy (in particular neither `decoupledSingleDpStop` nor
`decoupledPiThresholdStop` for any `c ∈ BudgetSet`) guarantees `0.745` of the unrestricted adaptive
joint optimum `jointOptValue` across all `IsMultiSeqModel` instances with `K < M` and
`M ≤ K * n`. -/
theorem not_decoupling_approx_ratio_of_adaptive :
    ∃ (M n K : ℕ) (X : Fin M → Fin n → Counterexample10x100Space → ℝ)
      (P : Measure Counterexample10x100Space),
      IsMultiSeqModel X P ∧ K < M ∧ M ≤ K * n ∧
        decoupledMaxSum X P K < iidProphetRatio * jointOptValue X P K ∧
        (∀ (S : Fin n → Finset (Fin M)) (T : Fin M → Counterexample10x100Space → Fin n),
          IsAdmissiblePolicy X (constSamplingRule S) T K →
            policyReward X P T < iidProphetRatio * jointOptValue X P K) := by
  refine ⟨10, 100, 1, counterexample10x100Process, counterexample10x100Measure,
    isMultiSeqModel_counterexample10x100Process, by decide, by decide,
    decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100,
    fun S T hpol ↦ ?_⟩
  exact (policyReward_le_decoupledMaxSum_of_constSamplingRule
    isMultiSeqModel_counterexample10x100Process hpol).trans_lt
    decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100

/-- Negated universal form of Theorem III.1 (`multi_prophet.tex:216-218`): the decoupled
Single-DP policy does NOT universally achieve `0.745` of the unrestricted adaptive joint
optimum `jointOptValue X P K` across all `IsMultiSeqModel` instances with `K < M` and
`M ≤ K * n`. -/
theorem not_forall_decoupling_approx_ratio :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M n K : ℕ}
        {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω},
        IsMultiSeqModel X P → K < M → M ≤ K * n →
          ∃ (c : Fin M → ℕ) (hc : c ∈ BudgetSet M n K),
            iidProphetRatio * jointOptValue X P K ≤
              policyReward X P (decoupledSingleDpStop X P K c hc)) := by
  intro hall
  obtain ⟨M, n, K, X, P, hModel, hKM, hMKn, _, hdet⟩ :=
    not_decoupling_approx_ratio_of_adaptive
  obtain ⟨c, hc, hge⟩ := hall hModel hKM hMKn
  have hpol := (isAdmissiblePolicy_decoupledSingleDp hModel.measurable P hc).1
  have hlt := hdet (roundRobinSchedule (n := n) K c) (decoupledSingleDpStop X P K c hc) hpol
  linarith

/-- Direct negation on `counterexample10x100Process` (`M = 10, n = 100, K = 1`):
`(149 / 200) * jointOptValue` is not bounded above by `decoupledMaxSum`. -/
theorem not_le_decoupledMaxSum_10x100 :
    ¬ LE.le
      (iidProphetRatio *
        jointOptValue counterexample10x100Process counterexample10x100Measure 1)
      (decoupledMaxSum counterexample10x100Process counterexample10x100Measure 1) :=
  not_le_of_gt decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100

/-- Non-equality witness on `counterexample10x100Process` (`M = 10, n = 100, K = 1`):
`(149 / 200) * jointOptValue ≠ decoupledMaxSum`. -/
theorem iidProphetRatio_mul_jointOptValue_ne_decoupledMaxSum_10x100 :
    iidProphetRatio *
        jointOptValue counterexample10x100Process counterexample10x100Measure 1 ≠
      decoupledMaxSum counterexample10x100Process counterexample10x100Measure 1 :=
  (ne_of_lt decoupledMaxSum_lt_iidProphetRatio_mul_jointOptValue_10x100).symm

end Papers.arxiv_2402_02059
