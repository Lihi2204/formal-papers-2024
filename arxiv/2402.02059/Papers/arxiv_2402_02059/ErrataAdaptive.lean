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

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2402_02059.Defs
public import Papers.arxiv_2402_02059.Decoupling

/-!
# Larger-Gap Adaptive Counterexample (`M = 3, n = 6, K = 1`) for Theorem III.1

This module constructs an explicit `M = 3, n = 6, K = 1` i.i.d. `Bernoulli(1/2)` instance
(`Counterexample3x6Space := Fin 3 × Fin 6 → Bool`) showing a `12.5%` violation of the decoupled
upper bound (`Section III`, Theorem III.1, Eq. `(9)` and Eq. `(16)` / `\eqref{tsh}`):
* Every static budget allocation `c ∈ BudgetSet 3 6 1` has `∑ i, seqMaxReward X P i (c i) ≤ 9 / 4`,
  so `decoupledMaxSum ≤ 9 / 4` (`decoupledMaxSum_counterexample3x6Process_le`).
* The admissible adaptive policy `(counterexample3x6Rule, counterexample3x6Stop)` achieves expected
  total reward `81 / 32` (`policyReward_counterexample3x6`), yielding
  `decoupledMaxSum ≤ 9 / 4 < 81 / 32 ≤ jointOptValue`
  (`decoupledMaxSum_lt_jointOptValue_counterexample3x6`).

## Main declarations

* `Papers.arxiv_2402_02059.Counterexample3x6Space`,
  `Papers.arxiv_2402_02059.counterexample3x6Measure`,
  `Papers.arxiv_2402_02059.counterexample3x6Process`,
  `Papers.arxiv_2402_02059.isMultiSeqModel_counterexample3x6Process`: finite i.i.d.
  `Bernoulli(1/2)` model for `M = 3`, `n = 6`.
* `Papers.arxiv_2402_02059.decoupledMaxSum_counterexample3x6Process_le`: static budget upper
  bound `decoupledMaxSum ≤ 9 / 4`.
* `Papers.arxiv_2402_02059.counterexample3x6Rule`,
  `Papers.arxiv_2402_02059.counterexample3x6Stop`,
  `Papers.arxiv_2402_02059.isAdmissiblePolicy_counterexample3x6`,
  `Papers.arxiv_2402_02059.policyReward_counterexample3x6`,
  `Papers.arxiv_2402_02059.decoupledMaxSum_lt_jointOptValue_counterexample3x6`: admissible
  adaptive policy achieving `81 / 32 > 9 / 4 ≥ decoupledMaxSum`.

## Source correspondence

* `multi_prophet.tex`, Section III, Theorem III.1 (Eq. `(9)` and
  Eq. `(16)` / `\eqref{tsh}`, lines 216–281): `Counterexample3x6Space`, `counterexample3x6Measure`,
  `counterexample3x6Process`, `isMultiSeqModel_counterexample3x6Process`,
  `decoupledMaxSum_counterexample3x6Process_le`, `counterexample3x6Rule`,
  `counterexample3x6Stop`, `isAdmissiblePolicy_counterexample3x6`,
  `policyReward_counterexample3x6`, `decoupledMaxSum_lt_jointOptValue_counterexample3x6`.

## Formalization notes

Documents and proves the `M = 3, n = 6, K = 1` adaptive counterexample; see
`Papers/arxiv_2402_02059/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2402_02059/ErrataRatio.lean` (for the `M = 10, n = 100, K = 1` refutation of the
`0.745` adaptive ratio).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2402_02059

/-- Sample space `{0, 1}^{3 × 6}` of `2^{18}` equally likely binary outcomes for `M = 3`
sequences of horizon `n = 6`. -/
abbrev Counterexample3x6Space := Fin 3 × Fin 6 → Bool

/-- Fair-coin probability measure on `Bool`. -/
@[expose] noncomputable def coinMeasure : Measure Bool :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac true + ((1 : ℝ≥0∞) / 2) • Measure.dirac false

/-- `coinMeasure` is a probability measure. -/
theorem isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

private theorem coinMeasure_singleton (b : Bool) : coinMeasure {b} = (1 : ℝ≥0∞) / 2 := by
  cases b <;> simp [coinMeasure]

private theorem coinMeasure_univ : coinMeasure Set.univ = 1 :=
  isProbabilityMeasure_coinMeasure.measure_univ

/-- Product fair-coin probability measure on `Counterexample3x6Space`. -/
@[expose] noncomputable def counterexample3x6Measure : Measure Counterexample3x6Space :=
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  Measure.pi fun _ : Fin 3 × Fin 6 ↦ coinMeasure

/-- Definitional unfolding of `counterexample3x6Measure`. -/
theorem counterexample3x6Measure_def :
    counterexample3x6Measure = Measure.pi fun _ : Fin 3 × Fin 6 ↦ coinMeasure :=
  rfl

private theorem isProbabilityMeasure_counterexample3x6Measure :
    IsProbabilityMeasure counterexample3x6Measure := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  rw [counterexample3x6Measure_def]
  infer_instance

/-- Three-sequence six-step i.i.d. `Bernoulli(1/2)` process on `Counterexample3x6Space`. -/
@[expose] def counterexample3x6Process (i : Fin 3) (m : Fin 6)
    (ω : Counterexample3x6Space) : ℝ :=
  if ω (i, m) then 1 else 0

/-- Definitional unfolding of `counterexample3x6Process`. -/
theorem counterexample3x6Process_def :
    counterexample3x6Process = fun (i : Fin 3) (m : Fin 6) (ω : Counterexample3x6Space) ↦
      if ω (i, m) then 1 else 0 :=
  rfl

/-- Evaluation of `counterexample3x6Process`. -/
@[simp, grind =]
theorem counterexample3x6Process_apply (i : Fin 3) (m : Fin 6) (ω : Counterexample3x6Space) :
    counterexample3x6Process i m ω = if ω (i, m) then 1 else 0 :=
  rfl

private theorem iIndepFun_counterexample3x6Coord :
    iIndepFun (fun (p : Fin 3 × Fin 6) (ω : Counterexample3x6Space) ↦ ω p)
      counterexample3x6Measure := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  rw [counterexample3x6Measure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- `counterexample3x6Process` and `counterexample3x6Measure` form a valid `IsMultiSeqModel`
of `M = 3` independent sequences of `n = 6` i.i.d. `Bernoulli(1/2)` variables. -/
theorem isMultiSeqModel_counterexample3x6Process :
    IsMultiSeqModel counterexample3x6Process counterexample3x6Measure where
  nonneg i m ω := by
    simp only [counterexample3x6Process_apply]
    split_ifs <;> norm_num
  measurable i m :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m))
  integrable _ _ := by
    let _ : IsProbabilityMeasure counterexample3x6Measure :=
      isProbabilityMeasure_counterexample3x6Measure
    exact Integrable.of_finite
  indep := by
    have hcomp : Function.uncurry counterexample3x6Process =
        fun (p : Fin 3 × Fin 6) (ω : Counterexample3x6Space) ↦
          (fun b : Bool ↦ if b then (1 : ℝ) else 0) (ω p) := by
      ext ⟨i, m⟩ ω; rfl
    rw [hcomp]
    exact iIndepFun_counterexample3x6Coord.comp (fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0)
      fun _ ↦ Measurable.of_discrete
  identDistrib i m₁ m₂ := by
    let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
    have hcoord : ∀ p : Fin 3 × Fin 6,
        counterexample3x6Measure.map (fun ω : Counterexample3x6Space ↦ ω p) = coinMeasure := by
      intro p
      rw [counterexample3x6Measure_def, Measure.pi_map_eval, coinMeasure_univ]
      simp
    refine ⟨((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m₁))).aemeasurable,
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i, m₂))).aemeasurable, ?_⟩
    have hmap : ∀ (m : Fin 6),
        counterexample3x6Measure.map (counterexample3x6Process i m) =
          (counterexample3x6Measure.map (fun ω : Counterexample3x6Space ↦ ω (i, m))).map
            (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
      intro m
      rw [Measure.map_map (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
        (measurable_pi_apply (i, m))]
      rfl
    rw [hmap m₁, hmap m₂, hcoord, hcoord]

private theorem counterexample3x6Measure_prefix_fiber (i : Fin 3) {c : ℕ} (hc6 : c ≤ 6)
    (u : Fin c → Bool) :
    counterexample3x6Measure.real
      {ω : Counterexample3x6Space | (fun k : Fin c ↦ ω (i, ⟨k.1, by omega⟩)) = u} =
      (1 / 2 : ℝ) ^ c := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let E : Fin 3 × Fin 6 → Set Bool := fun p ↦
    if h : p.1 = i ∧ p.2.1 < c then {u ⟨p.2.1, h.2⟩} else Set.univ
  have hset :
      {ω : Counterexample3x6Space | (fun k : Fin c ↦ ω (i, ⟨k.1, by omega⟩)) = u} =
      Set.univ.pi E := by
    ext ω
    simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Set.mem_univ, forall_true_left, E]
    constructor
    · intro hω ⟨i', m'⟩
      by_cases h : i' = i ∧ m'.1 < c
      · rcases h with ⟨rfl, hm⟩
        simp only [hm, and_self, ↓reduceDIte, Set.mem_singleton_iff]
        exact hω ⟨m'.1, hm⟩
      · simp [h]
    · intro hω ⟨k, hk⟩
      have h1 := hω (i, ⟨k, by omega⟩)
      simpa [hk] using h1
  rw [measureReal_def, hset, counterexample3x6Measure_def, Measure.pi_pi]
  rw [Fintype.prod_prod_type]
  have hinner : ∀ i' : Fin 3,
      (∏ m' : Fin 6, coinMeasure (E (i', m'))) =
        if i' = i then ((1 : ℝ≥0∞) / 2) ^ c else 1 := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      have hterm : ∀ m' : Fin 6,
          coinMeasure (E (i', m')) = if m'.1 < c then (1 : ℝ≥0∞) / 2 else 1 := by
        intro m'
        by_cases hm : m'.1 < c
        · simp [E, hm, coinMeasure_singleton]
        · simp only [E, hm, and_false, ↓reduceDIte, ↓reduceIte, coinMeasure_univ]
      simp_rw [hterm]
      rw [← Finset.prod_filter]
      have hcard : (Finset.univ.filter (fun m' : Fin 6 ↦ m'.1 < c)).card = c := by
        have hbij : Finset.univ.filter (fun m' : Fin 6 ↦ m'.1 < c) =
            (Finset.univ : Finset (Fin c)).map
              ⟨fun k : Fin c ↦ (⟨k.1, by omega⟩ : Fin 6),
                fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext m'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hm ↦ ⟨⟨m'.1, hm⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      simp [Finset.prod_const, hcard]
    · have hterm : ∀ m' : Fin 6, coinMeasure (E (i', m')) = 1 := by
        intro m'
        simp only [E, hi, false_and, ↓reduceDIte, coinMeasure_univ]
      simp [hterm, hi]
  simp_rw [hinner]
  rw [Finset.prod_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]

private theorem seqMaxReward_counterexample3x6_eq (i : Fin 3) {c : ℕ} (hc1 : 1 ≤ c) (hc6 : c ≤ 6) :
    seqMaxReward counterexample3x6Process counterexample3x6Measure i c = 1 - (1 / 2 : ℝ) ^ c := by
  let _ : IsProbabilityMeasure counterexample3x6Measure :=
    isProbabilityMeasure_counterexample3x6Measure
  have hc0 : 0 < c := by omega
  rw [seqMaxReward_def]
  let proj : Counterexample3x6Space → (Fin c → Bool) := fun ω k ↦ ω (i, ⟨k.1, by omega⟩)
  let g : (Fin c → Bool) → ℝ := fun u ↦ if ∃ k : Fin c, u k = true then 1 else 0
  have hval : seqPrefixMax counterexample3x6Process i c = g ∘ proj := by
    ext ω
    rw [Function.comp_apply, seqPrefixMax_eq_sup' counterexample3x6Process i hc0 (by decide)]
    by_cases hex : ∃ k : Fin c, ω (i, ⟨k.1, by omega⟩) = true
    · rcases hex with ⟨k, hk⟩
      have hge : (1 : ℝ) ≤ (Finset.univ.filter (fun j : Fin 6 ↦ j.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩) (fun j ↦ counterexample3x6Process i j ω) := by
        have hmem : (⟨k.1, by omega⟩ : Fin 6) ∈
            Finset.univ.filter (fun j : Fin 6 ↦ j.1 < c) := by simp [k.2]
        have hle := Finset.le_sup' (fun j ↦ counterexample3x6Process i j ω) hmem
        simpa [counterexample3x6Process_apply, hk] using hle
      have hle1 : (Finset.univ.filter (fun j : Fin 6 ↦ j.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩) (fun j ↦ counterexample3x6Process i j ω) ≤ 1 := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        simp only [counterexample3x6Process_apply]
        split_ifs <;> norm_num
      have hex' : ∃ k : Fin c, proj ω k = true := ⟨k, hk⟩
      simp only [g, hex', ↓reduceIte]
      linarith
    · have h0 : (Finset.univ.filter (fun j : Fin 6 ↦ j.1 < c)).sup'
          (⟨⟨0, by omega⟩, by simp [hc0]⟩) (fun j ↦ counterexample3x6Process i j ω) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) ?_
        · have hjc : j.1 < c := (Finset.mem_filter.mp hj).2
          have hfalse : ω (i, j) = false := by
            cases hb : ω (i, j)
            · rfl
            · exact False.elim (hex ⟨⟨j.1, hjc⟩, hb⟩)
          simp [counterexample3x6Process_apply, hfalse]
        · have hmem : (⟨0, by omega⟩ : Fin 6) ∈
              Finset.univ.filter (fun j : Fin 6 ↦ j.1 < c) := by simp [hc0]
          have hle := Finset.le_sup' (fun j ↦ counterexample3x6Process i j ω) hmem
          have hfalse : ω (i, ⟨0, by omega⟩) = false := by
            cases hb : ω (i, ⟨0, by omega⟩)
            · rfl
            · exact False.elim (hex ⟨⟨0, hc0⟩, hb⟩)
          simp only [counterexample3x6Process_apply, hfalse, Bool.false_eq_true, ↓reduceIte] at hle
          exact hle
      simp only [g, proj, hex, ↓reduceIte]
      exact h0
  rw [hval]
  have hmeas_proj : Measurable proj :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (i, (⟨k.1, by omega⟩ : Fin 6))
  simp only [Function.comp_apply]
  rw [← integral_map hmeas_proj.aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have hreal_u : ∀ u : Fin c → Bool,
      (counterexample3x6Measure.map proj).real {u} = (1 / 2 : ℝ) ^ c := by
    intro u
    rw [measureReal_def, Measure.map_apply hmeas_proj (measurableSet_singleton u)]
    have hpre : proj ⁻¹' {u} =
        {ω : Counterexample3x6Space | (fun k : Fin c ↦ ω (i, ⟨k.1, by omega⟩)) = u} := by
      ext ω; simp [proj]
    rw [hpre, ← measureReal_def, counterexample3x6Measure_prefix_fiber i hc6 u]
  simp_rw [hreal_u, smul_eq_mul, ← Finset.mul_sum]
  have hsum_u :
      (∑ u : Fin c → Bool, g u) = (2 ^ c : ℝ) - 1 := by
    classical
    have hboole : (∑ u : Fin c → Bool, g u) =
        ((∑ u : Fin c → Bool, if ∃ k : Fin c, u k = true then 1 else 0 : ℕ) : ℝ) := by
      simp [g]
    have hfilt : (Finset.univ.filter (fun u : Fin c → Bool ↦ ∃ k : Fin c, u k = true)) =
        Finset.univ.erase (fun _ : Fin c ↦ false) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨fun hfalse ↦ ?_, trivial⟩
        have := congr_fun hfalse k
        simp [hk] at this
      · rintro ⟨hne, _⟩
        by_contra hall
        push Not at hall
        exact hne (funext fun k ↦ Bool.eq_false_iff.mpr (hall k))
    have hpow_ge : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    rw [hboole, Finset.sum_boole, hfilt, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_id,
      Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hsum_u]
  have h2_ne : ((2 : ℝ) ^ c) ≠ 0 := by positivity
  rw [mul_sub, mul_one, one_div, inv_pow, inv_mul_cancel₀ h2_ne]

private theorem one_sub_half_pow_le {c : ℕ} (hc : 1 ≤ c) :
    1 - (1 / 2 : ℝ) ^ c ≤ ((c : ℝ) + 1) / 4 := by
  rcases c with _ | _ | _ | c
  · omega
  · norm_num
  · norm_num
  · have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (c + 3) := by positivity
    have h3 : (3 : ℝ) ≤ ((c + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ c + 3)
    linarith

/-- On `counterexample3x6Process` (`M = 3, n = 6, K = 1`), every static budget allocation in
`BudgetSet 3 6 1` has expected maximum sum at most `9 / 4`, so `decoupledMaxSum ≤ 9 / 4`. -/
theorem decoupledMaxSum_counterexample3x6Process_le :
    decoupledMaxSum counterexample3x6Process counterexample3x6Measure 1 ≤ 9 / 4 := by
  have hwit : ![2, 2, 2] ∈ budgetFinset 3 6 1 := by decide
  rw [decoupledMaxSum_eq_sup' (M := 3) (n := 6) (K := 1)
    counterexample3x6Process counterexample3x6Measure
    ⟨![2, 2, 2], mem_budgetFinset_iff.mp hwit⟩]
  refine Finset.sup'_le _ _ fun c hc ↦ ?_
  have hc_mem : c ∈ BudgetSet 3 6 1 := mem_budgetFinset_iff.mp hc
  rcases hc_mem with ⟨hpos, hsum⟩
  have hsum_le : (∑ i : Fin 3, c i) ≤ 6 := by omega
  calc
    (∑ i : Fin 3, seqMaxReward counterexample3x6Process counterexample3x6Measure i (c i))
      = ∑ i : Fin 3, (1 - (1 / 2 : ℝ) ^ (c i)) :=
          Finset.sum_congr rfl fun i _ ↦
            seqMaxReward_counterexample3x6_eq i (hpos i).1 (hpos i).2
    _ ≤ ∑ i : Fin 3, (((c i : ℝ) + 1) / 4) :=
          Finset.sum_le_sum fun i _ ↦ one_sub_half_pow_le (hpos i).1
    _ = (((∑ i : Fin 3, c i : ℕ) : ℝ) + 3) / 4 := by
          rw [Nat.cast_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ (6 + 3) / 4 := by
          have hsum_real : ((∑ i : Fin 3, c i : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hsum_le
          linarith
    _ = 9 / 4 := by norm_num

/-- Count of `true` observations strictly before step `m` in bit history `b : Fin 6 → Bool`. -/
def successCountBefore : ℕ → (Fin 6 → Bool) → ℕ
  | 0, _ => 0
  | m + 1, b =>
      successCountBefore m b + if h : m < 6 then (if b ⟨m, h⟩ then 1 else 0) else 0

private theorem successCountBefore_congr {m : ℕ} {b₁ b₂ : Fin 6 → Bool}
    (h : ∀ t : Fin 6, t.1 < m → b₁ t = b₂ t) :
    successCountBefore m b₁ = successCountBefore m b₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [successCountBefore]
      rw [ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht)]
      by_cases hm : m < 6
      · simp only [hm, ↓reduceDIte, h ⟨m, hm⟩ (Nat.lt_succ_self m)]
      · simp [hm]

/-- Adaptive sequence index chosen at step `m` as a function of prior observed bits `b`. -/
def seqAtStep (m : ℕ) (b : Fin 6 → Bool) : Fin 3 :=
  if m ≤ 3 then ⟨min (successCountBefore m b) 2, by omega⟩
  else
    let s4 := successCountBefore 4 b
    if 3 ≤ s4 then ⟨2, by decide⟩
    else if s4 = 2 then ⟨2, by decide⟩
    else
      if m = 4 then ⟨1, by decide⟩
      else ⟨2, by decide⟩

private theorem seqAtStep_congr {m : ℕ} {b₁ b₂ : Fin 6 → Bool}
    (h : ∀ t : Fin 6, t.1 < m → b₁ t = b₂ t) :
    seqAtStep m b₁ = seqAtStep m b₂ := by
  by_cases hm : m ≤ 3
  · unfold seqAtStep
    simp only [hm, ↓reduceIte, successCountBefore_congr h]
  · have hs4 : successCountBefore 4 b₁ = successCountBefore 4 b₂ :=
      successCountBefore_congr fun t ht ↦ h t (by omega)
    unfold seqAtStep
    dsimp only
    simp only [hm, ↓reduceIte, hs4]

/-- Sequential bit history `extractBits ω m ∈ Bool` observed along the adaptive trajectory. -/
def extractBits (ω : Counterexample3x6Space) (m : Fin 6) : Bool :=
  ω (seqAtStep m.1 (fun t : Fin 6 ↦ if _h : t.1 < m.1 then extractBits ω t else false), m)
termination_by m.1

private theorem extractBits_apply (ω : Counterexample3x6Space) (m : Fin 6) :
    extractBits ω m = ω (seqAtStep m.1 (extractBits ω), m) := by
  rw [extractBits]
  congr 2
  exact seqAtStep_congr fun t ht ↦ by simp [ht]

/-- Non-anticipative stopping time for sequence `i` driven by bit history `b : Fin 6 → Bool`. -/
def stopOfBits (i : Fin 3) (b : Fin 6 → Bool) : Fin 6 :=
  if seqAtStep 0 b = i ∧ b ⟨0, by decide⟩ then ⟨0, by decide⟩
  else if seqAtStep 1 b = i ∧ b ⟨1, by decide⟩ then ⟨1, by decide⟩
  else if seqAtStep 2 b = i ∧ b ⟨2, by decide⟩ then ⟨2, by decide⟩
  else if (seqAtStep 3 b = i ∧ b ⟨3, by decide⟩) ∨ (i = 0 ∧ successCountBefore 4 b = 0) then
    ⟨3, by decide⟩
  else if (seqAtStep 4 b = i ∧ b ⟨4, by decide⟩) ∨ (i = 1 ∧ successCountBefore 4 b ≤ 1) then
    ⟨4, by decide⟩
  else ⟨5, by decide⟩

private theorem seqAtStep_stopOfBits (i : Fin 3) (b : Fin 6 → Bool) :
    seqAtStep (stopOfBits i b).1 b = i := by
  revert i b
  decide

private theorem stopOfBits_nonanticipative {i : Fin 3} {m : Fin 6} {b₁ b₂ : Fin 6 → Bool}
    (h : ∀ t : Fin 6, t ≤ m → b₁ t = b₂ t) (hstop : stopOfBits i b₁ = m) :
    stopOfBits i b₂ = m := by
  have hstep : ∀ k : ℕ, k ≤ m.1 → seqAtStep k b₁ = seqAtStep k b₂ := fun k hk ↦
    seqAtStep_congr fun t ht ↦ h t (Fin.le_def.mpr (by omega))
  have hs4 : 3 ≤ m.1 → successCountBefore 4 b₁ = successCountBefore 4 b₂ := fun hm3 ↦
    successCountBefore_congr fun t ht ↦ h t (Fin.le_def.mpr (by omega))
  fin_cases m <;> dsimp only [stopOfBits] at hstop ⊢
  · have h0 := hstep 0 (by decide)
    have hb0 := h ⟨0, by decide⟩ (Fin.le_def.mpr (by decide))
    simp only [h0, hb0] at hstop
    split_ifs at hstop ⊢ <;> simp_all
  · have h0 := hstep 0 (by decide)
    have h1 := hstep 1 (by decide)
    have hb0 := h ⟨0, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb1 := h ⟨1, by decide⟩ (Fin.le_def.mpr (by decide))
    simp only [h0, h1, hb0, hb1] at hstop
    split_ifs at hstop ⊢ <;> simp_all
  · have h0 := hstep 0 (by decide)
    have h1 := hstep 1 (by decide)
    have h2 := hstep 2 (by decide)
    have hb0 := h ⟨0, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb1 := h ⟨1, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb2 := h ⟨2, by decide⟩ (Fin.le_def.mpr (by decide))
    simp only [h0, h1, h2, hb0, hb1, hb2] at hstop
    split_ifs at hstop ⊢ <;> simp_all
  · have h0 := hstep 0 (by decide)
    have h1 := hstep 1 (by decide)
    have h2 := hstep 2 (by decide)
    have h3 := hstep 3 (by decide)
    have hs := hs4 (by decide)
    have hb0 := h ⟨0, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb1 := h ⟨1, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb2 := h ⟨2, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb3 := h ⟨3, by decide⟩ (Fin.le_def.mpr (by decide))
    simp only [h0, h1, h2, h3, hs, hb0, hb1, hb2, hb3] at hstop
    split_ifs at hstop ⊢ <;> simp_all
  · have h0 := hstep 0 (by decide)
    have h1 := hstep 1 (by decide)
    have h2 := hstep 2 (by decide)
    have h3 := hstep 3 (by decide)
    have h4 := hstep 4 (by decide)
    have hs := hs4 (by decide)
    have hb0 := h ⟨0, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb1 := h ⟨1, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb2 := h ⟨2, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb3 := h ⟨3, by decide⟩ (Fin.le_def.mpr (by decide))
    have hb4 := h ⟨4, by decide⟩ (Fin.le_def.mpr (by decide))
    simp only [h0, h1, h2, h3, h4, hs, hb0, hb1, hb2, hb3, hb4] at hstop
    split_ifs at hstop ⊢ <;> simp_all
  · have hall : b₁ = b₂ := funext fun t ↦ h t (Fin.le_last t)
    subst hall
    exact hstop

/-- Adaptive sampling rule for `M = 3, n = 6, K = 1` observing `seqAtStep m (extractBits ω)` at
each step `m ∈ Fin 6`. -/
@[expose] def counterexample3x6Rule (m : Fin 6) (ω : Counterexample3x6Space) : Finset (Fin 3) :=
  {seqAtStep m.1 (extractBits ω)}

/-- Definitional unfolding of `counterexample3x6Rule`. -/
theorem counterexample3x6Rule_def :
    counterexample3x6Rule = fun (m : Fin 6) (ω : Counterexample3x6Space) ↦
      {seqAtStep m.1 (extractBits ω)} :=
  rfl

/-- Adaptive stopping rules paired with `counterexample3x6Rule`. -/
@[expose] def counterexample3x6Stop (i : Fin 3) (ω : Counterexample3x6Space) : Fin 6 :=
  stopOfBits i (extractBits ω)

/-- Definitional unfolding of `counterexample3x6Stop`. -/
theorem counterexample3x6Stop_def :
    counterexample3x6Stop = fun (i : Fin 3) (ω : Counterexample3x6Space) ↦
      stopOfBits i (extractBits ω) :=
  rfl

private theorem measurable_extractBits_lt :
    ∀ (k : ℕ), k ≤ 6 →
      (∀ t : Fin 6, t.1 < k →
        Measurable[obsFiltration counterexample3x6Process counterexample3x6Rule k]
          (fun ω : Counterexample3x6Space ↦ extractBits ω t)) ∧
      (k < 6 →
        Measurable[obsFiltration counterexample3x6Process counterexample3x6Rule k]
          (fun ω : Counterexample3x6Space ↦ seqAtStep k (extractBits ω)))
  | 0, _ => by
      refine ⟨fun t ht ↦ by omega, fun _ ↦ ?_⟩
      have hconst : (fun ω : Counterexample3x6Space ↦ seqAtStep 0 (extractBits ω)) =
          fun _ ↦ ⟨0, by decide⟩ := by
        ext ω; simp [seqAtStep, successCountBefore]
      rw [hconst]
      exact measurable_const
  | k + 1, hk => by
      have ih := measurable_extractBits_lt k (by omega)
      have hseq_k : Measurable[obsFiltration counterexample3x6Process counterexample3x6Rule k]
          (fun ω : Counterexample3x6Space ↦ seqAtStep k (extractBits ω)) := ih.2 (by omega)
      have hmeas_t : ∀ t : Fin 6, t.1 < k + 1 →
          Measurable[obsFiltration counterexample3x6Process counterexample3x6Rule (k + 1)]
            (fun ω : Counterexample3x6Space ↦ extractBits ω t) := by
        intro t ht
        by_cases htk : t.1 < k
        · exact (ih.1 t htk).mono
            ((obsFiltration counterexample3x6Process counterexample3x6Rule).mono (Nat.le_succ k))
            le_rfl
        · have hklt : k < 6 := by omega
          have hteq : t = ⟨k, hklt⟩ := by
            ext
            dsimp only
            omega
          subst hteq
          intro s _
          rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
          refine MeasurableSet.biUnion s.to_countable fun b _ ↦ ?_
          have hpre : (fun ω : Counterexample3x6Space ↦ extractBits ω ⟨k, hklt⟩) ⁻¹' {b} =
              ⋃ i : Fin 3,
                ((fun ω ↦ seqAtStep k (extractBits ω)) ⁻¹' {i} ∩
                  (obsPair counterexample3x6Process counterexample3x6Rule i ⟨k, hklt⟩) ⁻¹'
                    {(true, if b then 1 else 0)}) := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
              obsPair_apply, obsMasked_def, counterexample3x6Rule_def, Finset.mem_singleton,
              counterexample3x6Process_apply]
            have hbit : extractBits ω ⟨k, hklt⟩ = ω (seqAtStep k (extractBits ω), ⟨k, hklt⟩) :=
              extractBits_apply ω ⟨k, hklt⟩
            constructor
            · intro hb
              refine ⟨seqAtStep k (extractBits ω), rfl, ?_⟩
              simp [← hbit, hb]
            · rintro ⟨i, rfl, hval⟩
              rw [← hbit] at hval
              cases hb : extractBits ω ⟨k, hklt⟩ <;> cases b <;> simp [hb] at hval ⊢
          rw [hpre]
          refine MeasurableSet.iUnion fun i ↦ ?_
          have hi1 : MeasurableSet[obsFiltration counterexample3x6Process counterexample3x6Rule
              (k + 1)] ((fun ω ↦ seqAtStep k (extractBits ω)) ⁻¹' {i}) :=
            ((obsFiltration counterexample3x6Process counterexample3x6Rule).mono (Nat.le_succ k)) _
              (hseq_k (measurableSet_singleton i))
          have hi2 : MeasurableSet[obsFiltration counterexample3x6Process counterexample3x6Rule
              (k + 1)]
              ((obsPair counterexample3x6Process counterexample3x6Rule i ⟨k, hklt⟩) ⁻¹'
                {(true, if b then 1 else 0)}) := by
            rw [obsFiltration_apply, obsSigmaAlgebra_succ_of_lt _ _ hklt]
            refine ⟨?_, @MeasurableSet.of_discrete Counterexample3x6Space MeasurableSpace.pi _ _⟩
            have hcomp : Measurable[obsSigmaAlgebra counterexample3x6Process
                counterexample3x6Rule k ⊔ ⨆ j : Fin 3, MeasurableSpace.comap
                  (obsPair counterexample3x6Process counterexample3x6Rule j ⟨k, hklt⟩)
                  inferInstance]
                (obsPair counterexample3x6Process counterexample3x6Rule i ⟨k, hklt⟩) :=
              Measurable.of_comap_le (le_sup_of_le_right (le_iSup (fun j : Fin 3 ↦
                MeasurableSpace.comap
                  (obsPair counterexample3x6Process counterexample3x6Rule j ⟨k, hklt⟩)
                  inferInstance) i))
            exact hcomp (measurableSet_singleton _)
          exact hi1.inter hi2
      refine ⟨hmeas_t, fun hk6 ↦ ?_⟩
      intro s _
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion s.to_countable fun i _ ↦ ?_
      let S : Finset (Fin 6 → Bool) := Finset.univ.filter fun b ↦ seqAtStep (k + 1) b = i
      have hpre : (fun ω : Counterexample3x6Space ↦ seqAtStep (k + 1) (extractBits ω)) ⁻¹' {i} =
          ⋃ b ∈ S, ⋂ t : Fin 6, ⋂ (_ : t.1 < k + 1),
            (fun ω : Counterexample3x6Space ↦ extractBits ω t) ⁻¹' {b t} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
          Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · intro hi
          exact ⟨extractBits ω, hi, fun _ _ ↦ rfl⟩
        · rintro ⟨b, hb, hall⟩
          rw [seqAtStep_congr hall]
          exact hb
      rw [hpre]
      refine MeasurableSet.biUnion S.countable_toSet fun b _ ↦ ?_
      refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
      exact hmeas_t t ht (measurableSet_singleton (b t))

/-- `(counterexample3x6Rule, counterexample3x6Stop)` is an admissible joint policy under per-step
observation budget `K = 1`. -/
theorem isAdmissiblePolicy_counterexample3x6 :
    IsAdmissiblePolicy counterexample3x6Process counterexample3x6Rule counterexample3x6Stop 1 := by
  have hrule : IsSamplingRule counterexample3x6Process counterexample3x6Rule := by
    rw [isSamplingRule_iff_obsSigmaAlgebra (fun _ _ ↦ Measurable.of_discrete)]
    intro m
    have hseq := (measurable_extractBits_lt m.1 m.2.le).2 m.2
    have hmeas : Measurable[obsFiltration counterexample3x6Process counterexample3x6Rule m.1]
        (counterexample3x6Rule m) :=
      (Measurable.of_discrete (f := fun i : Fin 3 ↦ ({i} : Finset (Fin 3)))).comp hseq
    exact hmeas.mono inf_le_left le_rfl
  refine ⟨hrule, fun m ω ↦ ?_, fun i ↦ ?_, fun i ω ↦ ?_⟩
  · simp [counterexample3x6Rule_def]
  · rw [← stoppingTimeOfFin_def, isStoppingTime_stoppingTimeOfFin_iff]
    intro m
    let S : Finset (Fin 6 → Bool) := Finset.univ.filter fun b ↦ stopOfBits i b = m
    have hpre : {ω : Counterexample3x6Space | counterexample3x6Stop i ω = m} =
        ⋃ b ∈ S, ⋂ t : Fin 6, ⋂ (_ : t.1 < m.1 + 1),
          (fun ω : Counterexample3x6Space ↦ extractBits ω t) ⁻¹' {b t} := by
      ext ω
      simp only [Set.mem_ofPred_eq, counterexample3x6Stop_def, Set.mem_iUnion, Set.mem_iInter,
        Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · intro hm
        exact ⟨extractBits ω, hm, fun _ _ ↦ rfl⟩
      · rintro ⟨b, hb, hall⟩
        exact stopOfBits_nonanticipative
          (fun t ht ↦ (hall t (Nat.lt_succ_of_le (Fin.le_def.mp ht))).symm) hb
    rw [hpre]
    have hmeas_lt := (measurable_extractBits_lt (m.1 + 1) (by omega)).1
    refine MeasurableSet.biUnion S.countable_toSet fun b _ ↦ ?_
    refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
    exact hmeas_lt t ht (measurableSet_singleton (b t))
  · simp [counterexample3x6Rule_def, counterexample3x6Stop_def, seqAtStep_stopOfBits]

private theorem measurable_extractBits_coord :
    ∀ (k : ℕ) (hk : k < 6),
      Measurable (fun ω : Counterexample3x6Space ↦ extractBits ω ⟨k, hk⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk
      have hseq : Measurable (fun ω : Counterexample3x6Space ↦ seqAtStep k (extractBits ω)) := by
        intro s _
        rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
        refine MeasurableSet.biUnion s.to_countable fun i _ ↦ ?_
        let S : Finset (Fin 6 → Bool) := Finset.univ.filter fun b ↦ seqAtStep k b = i
        have hpre : (fun ω : Counterexample3x6Space ↦ seqAtStep k (extractBits ω)) ⁻¹' {i} =
            ⋃ b ∈ S, ⋂ t : Fin 6, ⋂ (_ : t.1 < k),
              (fun ω : Counterexample3x6Space ↦ extractBits ω t) ⁻¹' {b t} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter,
            Finset.mem_filter, Finset.mem_univ, true_and, S]
          constructor
          · intro hi
            exact ⟨extractBits ω, hi, fun _ _ ↦ rfl⟩
          · rintro ⟨b, hb, hall⟩
            rw [seqAtStep_congr hall]
            exact hb
        rw [hpre]
        refine MeasurableSet.biUnion S.countable_toSet fun b _ ↦ ?_
        refine MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun ht ↦ ?_
        exact ih t.1 ht t.2 (measurableSet_singleton (b t))
      intro s _
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion s.to_countable fun b _ ↦ ?_
      have hpre : (fun ω : Counterexample3x6Space ↦ extractBits ω ⟨k, hk⟩) ⁻¹' {b} =
          ⋃ i : Fin 3,
            ((fun ω ↦ seqAtStep k (extractBits ω)) ⁻¹' {i} ∩
              (fun ω : Counterexample3x6Space ↦ ω (i, ⟨k, hk⟩)) ⁻¹' {b}) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
        have hbit : extractBits ω ⟨k, hk⟩ = ω (seqAtStep k (extractBits ω), ⟨k, hk⟩) :=
          extractBits_apply ω ⟨k, hk⟩
        constructor
        · intro hb
          exact ⟨seqAtStep k (extractBits ω), rfl, by rw [← hbit, hb]⟩
        · rintro ⟨i, rfl, hval⟩
          rw [hbit, hval]
      rw [hpre]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hcoord_meas : Measurable (fun ω : Counterexample3x6Space ↦ ω (i, (⟨k, hk⟩ : Fin 6))) :=
        measurable_pi_apply (i, (⟨k, hk⟩ : Fin 6))
      exact (hseq (measurableSet_singleton i)).inter (hcoord_meas (measurableSet_singleton b))

private theorem measurable_extractBits : Measurable extractBits :=
  Measurable.of_eval fun m ↦ measurable_extractBits_coord m.1 m.2

private theorem counterexample3x6Measure_extractBits_fiber (b : Fin 6 → Bool) :
    counterexample3x6Measure.real {ω : Counterexample3x6Space | extractBits ω = b} =
      (1 / 2 : ℝ) ^ 6 := by
  let _ : IsProbabilityMeasure coinMeasure := isProbabilityMeasure_coinMeasure
  let E : Fin 3 × Fin 6 → Set Bool := fun p ↦
    if p.1 = seqAtStep p.2.1 b then {b p.2} else Set.univ
  have hset : {ω : Counterexample3x6Space | extractBits ω = b} = Set.univ.pi E := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, E]
    constructor
    · rintro rfl ⟨i, m⟩
      by_cases hi : i = seqAtStep m.1 (extractBits ω)
      · subst hi
        simp [extractBits_apply]
      · simp [hi]
    · intro hω
      ext ⟨k, hk⟩
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          have hseq : seqAtStep k (extractBits ω) = seqAtStep k b :=
            seqAtStep_congr fun t ht ↦ ih t.1 ht t.2
          have h1 := hω (seqAtStep k b, ⟨k, hk⟩)
          simp only [↓reduceIte, Set.mem_singleton_iff] at h1
          rw [extractBits_apply, hseq, h1]
  rw [measureReal_def, hset, counterexample3x6Measure_def, Measure.pi_pi]
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  have hstep : ∀ m : Fin 6,
      (∏ i : Fin 3, coinMeasure (E (i, m))) = (1 : ℝ≥0∞) / 2 := by
    intro m
    rw [Finset.prod_eq_single (seqAtStep m.1 b)]
    · simp [E, coinMeasure_singleton]
    · intro i _ hi
      simp only [E, hi, ↓reduceIte, coinMeasure_univ]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

private theorem sum_bits_reward_eq :
    (∑ b : Fin 6 → Bool, ∑ i : Fin 3, if b (stopOfBits i b) then 1 else 0) = 162 := by
  decide

/-- Expected total reward of `counterexample3x6Stop` under `counterexample3x6Measure` equals
`81 / 32`. -/
theorem policyReward_counterexample3x6 :
    policyReward counterexample3x6Process counterexample3x6Measure counterexample3x6Stop =
      81 / 32 := by
  let _ : IsProbabilityMeasure counterexample3x6Measure :=
    isProbabilityMeasure_counterexample3x6Measure
  rw [policyReward_def]
  have hreal_b : ∀ b : Fin 6 → Bool,
      (counterexample3x6Measure.map extractBits).real {b} = (1 / 2 : ℝ) ^ 6 := by
    intro b
    rw [measureReal_def, Measure.map_apply measurable_extractBits (measurableSet_singleton b)]
    have hpre : extractBits ⁻¹' {b} = {ω : Counterexample3x6Space | extractBits ω = b} := rfl
    rw [hpre, ← measureReal_def, counterexample3x6Measure_extractBits_fiber b]
  have hterm : ∀ i : Fin 3,
      (∫ ω, counterexample3x6Process i (counterexample3x6Stop i ω) ω ∂counterexample3x6Measure) =
        (1 / 2 : ℝ) ^ 6 *
          ((∑ b : Fin 6 → Bool, (if b (stopOfBits i b) then 1 else 0 : ℕ)) : ℝ) := by
    intro i
    let f : (Fin 6 → Bool) → ℝ := fun b ↦ if b (stopOfBits i b) then 1 else 0
    have hval : ∀ ω : Counterexample3x6Space,
        counterexample3x6Process i (counterexample3x6Stop i ω) ω = f (extractBits ω) := by
      intro ω
      rw [counterexample3x6Process_apply, counterexample3x6Stop_def]
      have hseq : (i, stopOfBits i (extractBits ω)) =
          (seqAtStep (stopOfBits i (extractBits ω)).1 (extractBits ω),
            stopOfBits i (extractBits ω)) := by
        rw [seqAtStep_stopOfBits]
      rw [hseq, ← extractBits_apply ω (stopOfBits i (extractBits ω))]
    simp_rw [hval]
    rw [← integral_map measurable_extractBits.aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp_rw [hreal_b, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [f]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [Finset.sum_comm, sum_bits_reward_eq]
  norm_num

/-- Larger-gap violation of the Section III decoupled upper bound (`Eq. (9)` and `Eq. (16)` /
`\eqref{tsh}`, Theorem III.1): on `counterexample3x6Process` (`M = 3, n = 6, K = 1`),
`decoupledMaxSum ≤ 9 / 4 < 81 / 32 ≤ jointOptValue` (exceeding `decoupledMaxSum` by `12.5%`). -/
theorem decoupledMaxSum_lt_jointOptValue_counterexample3x6 :
    decoupledMaxSum counterexample3x6Process counterexample3x6Measure 1 <
      jointOptValue counterexample3x6Process counterexample3x6Measure 1 := by
  have hmod := isMultiSeqModel_counterexample3x6Process
  have hle : policyReward counterexample3x6Process counterexample3x6Measure counterexample3x6Stop ≤
      jointOptValue counterexample3x6Process counterexample3x6Measure 1 :=
    le_jointOptValue hmod.nonneg hmod.integrable isAdmissiblePolicy_counterexample3x6
  have hdec := decoupledMaxSum_counterexample3x6Process_le
  rw [policyReward_counterexample3x6] at hle
  linarith

end Papers.arxiv_2402_02059
