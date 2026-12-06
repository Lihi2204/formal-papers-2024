module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Data.Fintype.Card.Embedding

/-!
# Elementary Probability

Formalizes `elmprob.tex` (lines 1–833, including `Prob-tree-MHP-01.png`) under standard Lean
axioms: Kolmogorov axioms (`probMeasure_union_inclusion_exclusion`), discrete & continuous
uniform models, stars-and-bars, Monty Hall, `disjoint_implies_mutually_exclusive`, swimming
`1/7 ≠ 1/6` (`swimming_uniform_week_erratum`) & Birthday `n = 2` errata, Romeo & Juliet,
conditional probability, chain rule, defective factory units, and independence.
-/

public section

namespace Papers.arxiv_2401_08622

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Section 1: Sample Spaces, Events, and Kolmogorov Axioms -/

/-- Three volunteers cooking breakfast (`elmprob.tex` lines 51–67). -/
theorem breakfast_volunteers_probs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ) (h1 : P.real A = 2 * P.real B)
    (h2 : P.real B = 3 * P.real C) :
    P.real A = 6 / 10 ∧ P.real B = 3 / 10 ∧ P.real C = 1 / 10 := by
  have hABC : P.real A + P.real B + P.real C = 1 := by rw [← measureReal_union hAB hB,
    ← measureReal_union (hAC.union_left hBC) hC, hcov, probReal_univ]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Non-vacuity witness for the three-volunteer breakfast model on `Fin 3`. -/
theorem exists_breakfast_volunteers_model :
    ∃ P : Measure (Fin 3), IsProbabilityMeasure P ∧
      P.real {0} = 6 / 10 ∧ P.real {1} = 3 / 10 ∧ P.real {2} = 1 / 10 := by
  let r : Fin 3 → ℝ := ![6 / 10, 3 / 10, 1 / 10]
  have hr : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ by fin_cases i <;> norm_num [r]
  refine ⟨(PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hr i, Fin.sum_univ_three]; norm_num [r]
    )).toMeasure, inferInstance, ?_, ?_, ?_⟩
  all_goals rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (hr _)]; simp [r]

/-- Bus waiting-time `[0, 1] ⊆ [0, ∞)` and continuous 5-second bee path event inclusion. -/
theorem sampleSpace_subsets_examples (C : Set (Fin 3 → ℝ)) :
    Set.Icc (0 : ℝ) 1 ⊆ Set.Ici (0 : ℝ) ∧ {ω : Set.Icc (0 : ℝ) 5 → Fin 3 → ℝ | Continuous ω ∧
      ∀ t : Set.Icc (0 : ℝ) 5, (t : ℝ) ≤ 1 → ω t ∈ C} ⊆
        {ω : Set.Icc (0 : ℝ) 5 → Fin 3 → ℝ | Continuous ω} := ⟨fun _ h ↦ h.1, fun _ h ↦ h.1⟩

/-- Kolmogorov axioms (`def:pm-05`, `elmprob.tex` lines 272–282) for `P.real`. -/
theorem probMeasure_axioms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (0 ≤ P.real A ∧ P.real A ≤ 1) ∧ (P.real Set.univ = 1 ∧ P.real ∅ = 0) ∧ (P.real Aᶜ =
      1 - P.real A ∧ P.real Aᶜ ∈ Set.Icc 0 1) ∧ (Disjoint A B → P.real (A ∪ B) =
      P.real A + P.real B) := ⟨⟨measureReal_nonneg, measureReal_le_one⟩,
  ⟨probReal_univ, measureReal_empty⟩, ⟨by rw [measureReal_compl hA, probReal_univ],
  ⟨measureReal_nonneg, measureReal_le_one⟩⟩, fun hdisj ↦ measureReal_union hdisj hB⟩

theorem probMeasure_union_inclusion_exclusion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hB : MeasurableSet B) :
    P.real (A ∪ B) = P.real A + P.real B - P.real (A ∩ B) := by
  linarith [measureReal_union_add_inter (μ := P) (s := A) hB]

theorem probMeasure_sigma_additive {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) :
    P (⋃ i, A i) = ∑' i, P (A i) ∧ HasSum (fun i ↦ P.real (A i)) (P.real (⋃ i, A i)) := by
  have h1 : P (⋃ i, A i) = ∑' i, P (A i) := measure_iUnion hdisj hA
  have hs := ENNReal.hasSum_toReal (by rw [← h1]; exact measure_ne_top _ _)
  rw [← ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top _ _, ← h1] at hs; exact ⟨h1, hs⟩

/-! ### Section 2: Discrete Probabilistic Modelling and Examples -/

/-- Discrete probabilistic modelling theorem (`elmprob.tex` lines 487–499). -/
theorem discreteUniform_real_finset {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Finset Ω) :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real (s : Set Ω) =
      (s.card : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ,
    Finset.uniformOn_univ_real_finset]

theorem discreteUniform_real_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Set Ω) :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real A =
      (A.ncard : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [show A = ((Finset.univ.filter (· ∈ A) : Finset Ω) : Set Ω) from by ext; simp,
    discreteUniform_real_finset, Set.ncard_coe_finset]

private theorem discreteUniform_filter_real {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : Ω → Prop) [DecidablePred p] :
    (Measure.uniformOfFinset (Finset.univ : Finset Ω)).real {x | p x} =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [show {x : Ω | p x} = ((Finset.univ.filter p : Finset Ω) : Set Ω) from by ext; simp,
    discreteUniform_real_finset]

theorem countable_discrete_measure_eq {Ω : Type*} [Countable Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) (A : Set Ω) : P A = ∑' ω : A, P {(ω : Ω)} := by
  simpa using (tsum_measure_preimage_singleton (μ := P) (Set.to_countable A) (f := id)
    (fun y _ ↦ measurableSet_singleton y)).symm

private theorem uniform_finset_singleton_prob {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [SigmaFinite P] (s : Finset Ω) {tot : ℝ}
    (htot : P.real (s : Set Ω) = tot) (hunif : ∀ x ∈ s, ∀ y ∈ s, P.real {x} = P.real {y})
    {d : Ω} (hd : d ∈ s) : P.real {d} = tot / (s.card : ℝ) := by
  have hsum : P.real {d} * (s.card : ℝ) = tot := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun x hx ↦ hunif x hx d hd, sum_measureReal_singleton, htot]
  exact eq_div_of_mul_eq (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨d, hd⟩)).ne' hsum

/-- Fair die (`elmprob.tex` lines 291–314, 189–203, 501–506) and two-dice / two-coin examples. -/
theorem fairDie_singleton_prob (P : Measure (Fin 6)) [IsProbabilityMeasure P]
    (hunif : ∀ i j : Fin 6, P.real {i} = P.real {j}) (i : Fin 6) : P.real {i} = 1 / 6 := by
  rw [uniform_finset_singleton_prob P Finset.univ (by rw [Finset.coe_univ, probReal_univ])
    (fun x _ y _ ↦ hunif x y) (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; norm_num

theorem finite_die_and_coin_examples :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 6))).real
        {i : Fin 6 | (i.val + 1) % 3 = 0} = 1 / 3 ∧
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 6))).real
        {i : Fin 6 | (i.val + 1) % 2 = 0} = 1 / 2 ∧
      Fintype.card (Fin 6 × Fin 6) = 36 ∧
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 6 × Fin 6))).real
        {p : Fin 6 × Fin 6 | (p.1.val + 1) + (p.2.val + 1) = 7} = 1 / 6 ∧
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2))).real
        {p : Fin 2 × Fin 2 | p.1 = 0 ∨ p.2 = 0} = 3 / 4 := by
  refine ⟨?_, ?_, by decide, ?_, ?_⟩ <;>
    simp only [discreteUniform_filter_real, Fintype.card_prod, Fintype.card_fin]
  · norm_num [show (Finset.univ.filter fun i : Fin 6 ↦ (i.val + 1) % 3 = 0).card = 2 by decide]
  · norm_num [show (Finset.univ.filter fun i : Fin 6 ↦ (i.val + 1) % 2 = 0).card = 3 by decide]
  · norm_num [show (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
      (p.1.val + 1) + (p.2.val + 1) = 7).card = 6 by decide]
  · norm_num [show (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 = 0 ∨ p.2 = 0).card = 3 by
      decide]

/-- Swimming days-of-week sharp repair and erratum (`elmprob.tex` lines 316–336): `1/7 ≠ 1/6`. -/
theorem swimming_uniform_week_prob (P : Measure (Fin 7)) [IsProbabilityMeasure P]
    (hunif : ∀ d₁ d₂ : Fin 7, P.real {d₁} = P.real {d₂}) (d : Fin 7) : P.real {d} = 1 / 7 := by
  rw [uniform_finset_singleton_prob P Finset.univ (by rw [Finset.coe_univ, probReal_univ])
    (fun x _ y _ ↦ hunif x y) (Finset.mem_univ d), Finset.card_univ, Fintype.card_fin]; norm_num

theorem swimming_uniform_week_nonvacuous : ∃ P : Measure (Fin 7),
    IsProbabilityMeasure P ∧ ∀ d₁ d₂ : Fin 7, P.real {d₁} = P.real {d₂} :=
  ⟨Measure.uniformOfFinset Finset.univ, inferInstance, fun _ _ ↦ by
    simp only [← Finset.coe_singleton, discreteUniform_real_finset, Finset.card_singleton]⟩

theorem swimming_uniform_week_erratum (P : Measure (Fin 7)) [IsProbabilityMeasure P]
    (hunif : ∀ d₁ d₂ : Fin 7, P.real {d₁} = P.real {d₂}) (d : Fin 7) : P.real {d} ≠ 1 / 6 := by
  rw [swimming_uniform_week_prob P hunif d]; norm_num

/-- Weekday/weekend and Friday constraints (`elmprob.tex` lines 338–356). -/
theorem swimming_weekday_weekend_probs (P : Measure (Fin 7)) [IsProbabilityMeasure P]
    (heq : P.real {d : Fin 7 | d.val < 5} = P.real {d : Fin 7 | 5 ≤ d.val})
    (hwd : ∀ d₁ d₂ : Fin 7, d₁.val < 5 → d₂.val < 5 → P.real {d₁} = P.real {d₂})
    (hwe : ∀ d₁ d₂ : Fin 7, 5 ≤ d₁.val → 5 ≤ d₂.val → P.real {d₁} = P.real {d₂}) :
    (∀ d : Fin 7, d.val < 5 → P.real {d} = 1 / 10) ∧
      (∀ d : Fin 7, 5 ≤ d.val → P.real {d} = 1 / 4) := by
  have hpart : P.real {d : Fin 7 | d.val < 5} + P.real {d : Fin 7 | 5 ≤ d.val} = 1 := by
    rw [← show ({d : Fin 7 | d.val < 5} : Set _)ᶜ = {d : Fin 7 | 5 ≤ d.val} from by
      ext; simp [not_lt], measureReal_add_measureReal_compl MeasurableSet.of_discrete,
      probReal_univ]
  have hsub : ∀ (p : Fin 7 → Prop) [DecidablePred p] (k : ℕ), (Finset.univ.filter p).card = k →
      P.real {d | p d} = 1 / 2 → (∀ d₁ d₂, p d₁ → p d₂ → P.real {d₁} = P.real {d₂}) →
      ∀ d, p d → P.real {d} = (1 / 2 : ℝ) / k := fun p _ k hk hp hu d hd ↦ by
    rw [uniform_finset_singleton_prob P (Finset.univ.filter p) (by convert hp using 2; ext; simp)
      (fun x hx y hy ↦ hu x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩), hk, hp]
  exact ⟨fun d hd ↦ by rw [hsub (·.val < 5) 5 (by decide) (by linarith) hwd d hd]; norm_num,
    fun d hd ↦ by rw [hsub (5 ≤ ·.val) 2 (by decide) (by linarith) hwe d hd]; norm_num⟩

theorem swimming_friday_constraint (P : Measure (Fin 7)) [IsProbabilityMeasure P] (p : ℝ)
    (hwd : P.real {d : Fin 7 | d.val < 5} = 1 / 2)
    (hwed : P.real {2} = p) (hthu : P.real {3} = p) (hfri : P.real {4} = 2 * p)
    (hmt : P.real {0} = P.real {1}) :
    P.real {0} = 1 / 4 - 2 * p ∧ (0 < P.real {0} ∧ 0 < P.real {2} ↔ 0 < p ∧ p < 1 / 8) := by
  have hsum : P.real {0} + P.real {1} + P.real {2} + P.real {3} + P.real {4} = 1 / 2 := by
    have h := sum_measureReal_singleton (μ := P) ({0, 1, 2, 3, 4} : Finset (Fin 7))
    rw [← show {d : Fin 7 | d.val < 5} = (({0, 1, 2, 3, 4} : Finset (Fin 7)) : Set (Fin 7)) from
      by ext x; fin_cases x <;> simp, hwd] at h; simpa [add_assoc] using h
  refine ⟨by linarith, ?_⟩
  rw [show P.real {0} = 1 / 4 - 2 * p by linarith, hwed]
  exact ⟨fun ⟨_, b⟩ ↦ ⟨b, by linarith⟩, fun ⟨a, _⟩ ↦ ⟨by linarith, a⟩⟩

/-- Drawing 5 numbered balls without replacement (`elmprob.tex` lines 360–367). -/
theorem fiveBalls_ordered_draw_prob : Fintype.card (Equiv.Perm (Fin 5)) = 120 ∧
    (Measure.uniformOfFinset (Finset.univ : Finset {f : Fin 5 → Fin 5 // Injective f})).real
      {⟨id, injective_id⟩} = 1 / 120 := by
  have : Nonempty {f : Fin 5 → Fin 5 // Injective f} := ⟨⟨id, injective_id⟩⟩
  refine ⟨by decide, by rw [discreteUniform_real_eq, Fintype.card_subtype_injective,
    Fintype.card_fin, Nat.descFactorial_self, Set.ncard_singleton]; norm_num⟩

/-! #### Monty Hall Problem (`elmprob.tex` lines 369–427, `Prob-tree-MHP-01.png`) -/

private noncomputable def montyHallWeight (x : Fin 3 × Fin 3 × Fin 3) : ℝ≥0∞ := ENNReal.ofReal
  (if x.2.2 = x.1 ∨ x.2.2 = x.2.1 then 0 else if x.1 = x.2.1 then 1 / 18 else 1 / 9)

private theorem montyHallWeight_sum : ∑ x : Fin 3 × Fin 3 × Fin 3, montyHallWeight x = 1 := by
  simp only [montyHallWeight]; rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by
    split_ifs <;> norm_num), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num

/-- Exact 12-leaf Monty Hall probability measure matching `Prob-tree-MHP-01.png`. -/
noncomputable def montyHallMeasure : Measure (Fin 3 × Fin 3 × Fin 3) :=
  (PMF.ofFintype montyHallWeight montyHallWeight_sum).toMeasure

instance instIsProbabilityMeasureMontyHall : IsProbabilityMeasure montyHallMeasure := by
  rw [montyHallMeasure]; infer_instance

@[simp] theorem montyHallMeasure_apply_singleton (x : Fin 3 × Fin 3 × Fin 3) :
    montyHallMeasure.real {x} =
      if x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1 then (if x.1 = x.2.1 then 1 / 18 else 1 / 9) else 0 := by
  rw [montyHallMeasure, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.ofFintype_apply, montyHallWeight, ENNReal.toReal_ofReal
    (by split_ifs <;> norm_num)]; split_ifs <;> first | rfl | exfalso; tauto

/-- Monty Hall theorem (`Prob-tree-MHP-01.png`, `elmprob.tex` lines 405–426). -/
theorem montyHall_switch_wins_prob :
    (Finset.univ.filter (fun x : Fin 3 × Fin 3 × Fin 3 ↦ x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1)).card =
        12 ∧
      montyHallMeasure.real {x | x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1 ∧ -x.2.1 - x.2.2 = x.1} = 2 / 3 ∧
      montyHallMeasure.real {x | x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1 ∧ x.1 = x.2.1} = 1 / 3 := by
  classical
  have hsum : ∀ (p : Fin 3 × Fin 3 × Fin 3 → Prop) [DecidablePred p] (c : ℝ),
      (∀ x, p x → montyHallMeasure.real {x} = c) → (Finset.univ.filter p).card = 6 →
      montyHallMeasure.real {x | p x} = 6 * c := fun p _ c hc hcard ↦ by
    rw [show {x | p x} = ((Finset.univ.filter p : Finset _) : Set _) from by ext; simp,
      ← sum_measureReal_singleton, Finset.sum_eq_card_nsmul fun x hx ↦
        hc x (Finset.mem_filter.mp hx).2, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show {x : Fin 3 × Fin 3 × Fin 3 | x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1 ∧ -x.2.1 - x.2.2 = x.1} =
      {x | x.2.2 ≠ x.1 ∧ x.2.2 ≠ x.2.1 ∧ x.1 ≠ x.2.1} from by
        ext ⟨a, b, c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide,
      hsum _ (1 / 9) (fun x hx ↦ by simp [hx.1, hx.2.1, hx.2.2]) (by decide)]; norm_num
  · rw [hsum _ (1 / 18) (fun x hx ↦ by simp [hx.2.1, hx.2.2]) (by decide)]; norm_num

/-! #### Stars-and-Bars, Urns, Disjoint vs Exclusive, Dice, Birthday Erratum -/

private theorem multiset_card_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α) :
    Multiset.card (∑ i ∈ s, f i) = ∑ i ∈ s, Multiset.card (f i) := by
  classical
  induction s using Finset.induction_on with
    | empty => simp | insert _ _ ha ih => simp [ha, ih]

/-- Stars-and-bars (`elmprob.tex` lines 429–440). -/
theorem starsAndBars_card_eq_choose (m n : ℕ) :
    Nat.card {x : Fin m → ℕ // ∑ i, x i = n} = Nat.choose (n + m - 1) n := by
  classical
  let e : {x : Fin m → ℕ // ∑ i, x i = n} ≃ Sym (Fin m) n :=
    ⟨fun x ↦ ⟨∑ i : Fin m, Multiset.replicate (x.1 i) i,
        by rw [multiset_card_finset_sum]; simpa using x.2⟩,
     fun s ↦ ⟨fun i ↦ s.1.count i, by
        have h := congrArg Multiset.card (show s.1 = ∑ i : Fin m,
          Multiset.replicate (s.1.count i) i from by
            ext; simp [Multiset.count_sum', Multiset.count_replicate])
        rw [multiset_card_finset_sum] at h
        simp only [Multiset.card_replicate] at h; exact h.symm.trans s.2⟩,
     fun _ ↦ by ext; simp [Multiset.count_sum', Multiset.count_replicate],
     fun _ ↦ by ext; simp [Multiset.count_sum', Multiset.count_replicate]⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_fin_eq_multichoose,
    Nat.multichoose_eq, add_comm m n]

/-- 15-ball urn (`elmprob.tex` lines 442–449) and disjoint vs exclusive (lines 455–470). -/
theorem fifteenBallUrn_probs :
    let P := Measure.uniformOfFinset (Finset.univ : Finset (Fin 15))
    P.real {i : Fin 15 | i.val < 7} = 7 / 15 ∧
      P.real {i : Fin 15 | 7 ≤ i.val ∧ i.val < 13} = 6 / 15 ∧
      P.real {i : Fin 15 | 13 ≤ i.val} = 2 / 15 := by
  intro P; refine ⟨?_, ?_, ?_⟩ <;> simp only [P, discreteUniform_filter_real, Fintype.card_fin]
  · norm_num [show (Finset.univ.filter fun i : Fin 15 ↦ i.val < 7).card = 7 by decide]
  · norm_num [show (Finset.univ.filter fun i : Fin 15 ↦ 7 ≤ i.val ∧ i.val < 13).card = 6 by
      decide]
  · norm_num [show (Finset.univ.filter fun i : Fin 15 ↦ 13 ≤ i.val).card = 2 by decide]

theorem disjoint_implies_mutually_exclusive {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} (hdisj : Disjoint A B) : P (A ∩ B) = 0 ∧ P.real (A ∩ B) = 0 := by
  rw [hdisj.inter_eq]; exact ⟨measure_empty, measureReal_empty⟩

theorem mutually_exclusive_not_implies_disjoint :
    ∃ (A B : Set ℝ), TauCeti.Probability.uniformMeasure 0 1 (A ∩ B) = 0 ∧ ¬ Disjoint A B := by
  refine ⟨Set.Icc 0 (1 / 2), Set.Icc (1 / 2) 1, ?_,
    Set.not_disjoint_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
  rw [show Set.Icc (0 : ℝ) (1 / 2) ∩ Set.Icc (1 / 2) 1 = {1 / 2} from by
      ext; exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2, fun h ↦ by subst h; norm_num⟩,
    TauCeti.Probability.uniformMeasure_apply, Set.singleton_inter_of_mem (by norm_num),
    Real.volume_singleton, mul_zero]

private theorem card_fin_lt_eq {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < k) = (Finset.range k).attach.image
    fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩ from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨_, ha, hai⟩ ↦ hai ▸ ha⟩,
    Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)]; simp

private theorem card_fin_le_eq {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val)).card = n - k := by
  have hsum := Finset.card_add_card_compl (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val))
  rw [show (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val))ᶜ =
    Finset.univ.filter (fun j : Fin n ↦ j.val < k) from by ext; simp [not_le],
    card_fin_lt_eq hk, Fintype.card_fin] at hsum; omega

/-- Red ball then black ball from `k` red, `n - k` black balls (`elmprob.tex` lines 508–516). -/
theorem urn_red_black_with_replacement {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n × Fin n))).real
      {p : Fin n × Fin n | p.1.val < k ∧ k ≤ p.2.val} = (k * (n - k) : ℝ) / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  rw [discreteUniform_filter_real, show Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.val < k ∧
      k ≤ p.2.val) = (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) ×ˢ
      (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.val)) from by ext; simp, Finset.card_product,
    card_fin_lt_eq hk, card_fin_le_eq hk, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_sub hk]; ring

theorem urn_red_black_without_replacement {k n : ℕ} (hk : k ≤ n) (hn : 1 < n) :
    (Measure.uniformOfFinset (Finset.univ : Finset {p : Fin n × Fin n // p.1 ≠ p.2})).real
      {p : {p : Fin n × Fin n // p.1 ≠ p.2} | p.1.1.val < k ∧ k ≤ p.1.2.val} =
        (k * (n - k) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have : Nonempty {p : Fin n × Fin n // p.1 ≠ p.2} :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, hn⟩), by simp [Fin.ext_iff]⟩⟩
  have htot : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    rw [Fintype.card_congr (⟨fun p ↦ ⟨p.1.1, p.1.2, p.2.symm⟩, fun q ↦ ⟨(q.1, q.2.1), q.2.2.symm⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ Σ a : Fin n, {b : Fin n // b ≠ a}), Fintype.card_sigma]
    simp_rw [Fintype.card_subtype, show ∀ a : Fin n, Finset.univ.filter (· ≠ a) =
      Finset.univ.erase a from fun a ↦ by ext; simp [Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnc : ({p : {p : Fin n × Fin n // p.1 ≠ p.2} | p.1.1.val < k ∧ k ≤ p.1.2.val} :
      Set _).ncard = k * (n - k) := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (⟨fun p ↦ (⟨p.1.1.1, p.2.1⟩, ⟨p.1.1.2, p.2.2⟩),
      fun q ↦ ⟨⟨(q.1.1, q.2.1), fun h ↦ (show q.1.1.val ≠ q.2.1.val by
        have := q.1.2; have := q.2.2; omega) (congrArg Fin.val h)⟩, ⟨q.1.2, q.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : _ ≃ {i : Fin n // i.val < k} × {j : Fin n // k ≤ j.val}),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype,
      card_fin_lt_eq hk, card_fin_le_eq hk]
  rw [discreteUniform_real_eq, hnc, htot, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Two fair dice (`elmprob.tex` lines 518–535) and Birthday problem + erratum (lines 537–557). -/
theorem twoFairDice_same_and_diff_probs :
    let P := Measure.uniformOfFinset (Finset.univ : Finset (Fin 6 × Fin 6))
    P.real {p : Fin 6 × Fin 6 | p.1 = p.2} = 1 / 6 ∧
      P.real {p : Fin 6 × Fin 6 | p.1 ≠ p.2} = 5 / 6 := by
  intro P; refine ⟨?_, ?_⟩ <;>
    simp only [P, discreteUniform_filter_real, Fintype.card_prod, Fintype.card_fin]
  · norm_num [show (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 = p.2).card = 6 by decide]
  · norm_num [show (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ p.1 ≠ p.2).card = 30 by decide]

theorem birthday_coincidence_prob (n : ℕ) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin 365))).real
      {f : Fin n → Fin 365 | ∃ i j, i ≠ j ∧ f i = f j} =
        1 - ((Nat.descFactorial 365 n : ℝ) / (365 : ℝ) ^ n) := by
  have hnc : Nat.card {f : Fin n → Fin 365 | Injective f} = Nat.descFactorial 365 n := by
    rw [Nat.card_eq_fintype_card]; change Fintype.card {f : Fin n → Fin 365 // Injective f} = _
    rw [Fintype.card_subtype_injective, Fintype.card_fin, Fintype.card_fin]
  have hinj : (Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin 365))).real
      {f : Fin n → Fin 365 | Injective f} = (Nat.descFactorial 365 n : ℝ) / (365 : ℝ) ^ n := by
    rw [discreteUniform_real_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_coe_set_eq, hnc]; push_cast; rfl
  have hc := measureReal_add_measureReal_compl MeasurableSet.of_discrete
    (μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Fin 365)))
    (s := {f : Fin n → Fin 365 | ∃ i j, i ≠ j ∧ f i = f j})
  rw [probReal_univ, show {f : Fin n → Fin 365 | ∃ i j, i ≠ j ∧ f i = f j}ᶜ =
      {f : Fin n → Fin 365 | Injective f} from by ext f; exact
        ⟨fun h _ _ hab ↦ by_contra fun hn ↦ h ⟨_, _, hn, hab⟩, fun h ⟨_, _, hn, hab⟩ ↦ hn (h hab)⟩,
    hinj] at hc; linarith

theorem birthday_paper_formula_erratum : 1 - (Nat.choose 365 2 : ℝ) / (365 : ℝ) ^ 2 ≠
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 → Fin 365))).real
      {f : Fin 2 → Fin 365 | ∃ i j, i ≠ j ∧ f i = f j} := by
  rw [birthday_coincidence_prob 2, Nat.choose_two_right, Nat.descFactorial_succ,
    Nat.descFactorial_one]; norm_num

/-! ### Section 3: Continuous Uniform Models -/

/-- Length-ratio formula for `TauCeti.Probability.uniformMeasure` (`elmprob.tex` lines 566–588). -/
theorem uniformMeasure_Icc_real {a b c d : ℝ} (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    (TauCeti.Probability.uniformMeasure a b).real (Set.Icc c d) = (d - c) / (b - a) := by
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, show volume (Set.Icc c d ∩
      Set.Ioc a b) = ENNReal.ofReal (d - c) from le_antisymm ((measure_mono
      Set.inter_subset_left).trans Real.volume_Icc.le) (Real.volume_Ioc.symm.trans_le
      (measure_mono fun x hx ↦ ⟨⟨hx.1.le, hx.2⟩, hac.trans_lt hx.1, hx.2.trans hdb⟩)),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), inv_mul_eq_div]

theorem uniformMeasure_singleton_real {a b x : ℝ} :
    (TauCeti.Probability.uniformMeasure a b).real {x} = 0 := by
  rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, nonpos_iff_eq_zero.mp
    ((measure_mono Set.inter_subset_left).trans Real.volume_singleton.le), mul_zero,
    ENNReal.toReal_zero]

/-- Uniform partition (`elmprob.tex` lines 566–588), linear dartboard (lines 594–608), and bus
arrival (`[0, 20]`, lines 610–636). -/
theorem uniformMeasure_partition_prob {a b : ℝ} (hab : a < b) {n : ℕ} (hn : n ≠ 0) (i : ℕ)
    (hi : i < n) :
    let δ := (b - a) / n
    (TauCeti.Probability.uniformMeasure a b).real (Set.Icc (a + i * δ) (a + (i + 1) * δ)) =
      1 / (n : ℝ) := by
  intro δ
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hmul : (i + 1 : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le
  have hnd : (n : ℝ) * δ = b - a := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  rw [uniformMeasure_Icc_real hab (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hδ.le))
    (by linarith) (by linarith), show a + (i + 1) * δ - (a + i * δ) = δ by ring]
  simp only [δ]; field_simp

theorem linearDartboard_and_bus_examples {c d : ℝ} (hc : -1 / 2 ≤ c) (hcd : c ≤ d)
    (hd : d ≤ 1 / 2) :
    (TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2)).real (Set.Icc c d) = d - c ∧
      (TauCeti.Probability.uniformMeasure 0 20).real {10} = 0 ∧
      (TauCeti.Probability.uniformMeasure 0 20).real (Set.Icc 5 10) = 1 / 4 := by
  refine ⟨?_, uniformMeasure_singleton_real, ?_⟩ <;> rw [uniformMeasure_Icc_real (by norm_num)
    (by linarith) (by linarith) (by linarith)] <;> norm_num

/-- Romeo and Juliet meeting (`elmprob.tex` lines 638–654): `P(|X - Y| ≤ 1/4) = 7/16`. -/
theorem romeoJuliet_meeting_prob : ((TauCeti.Probability.uniformMeasure 0 1).prod
    (TauCeti.Probability.uniformMeasure 0 1)).real {p : ℝ × ℝ | |p.1 - p.2| ≤ 1 / 4} =
    7 / 16 := by
  let μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let T₁ := {p : ℝ × ℝ | p.1 + 1 / 4 < p.2}; let T₂ := {p : ℝ × ℝ | p.2 + 1 / 4 < p.1}
  have hT₁ : MeasurableSet T₁ := measurableSet_lt (measurable_fst.add_const _) measurable_snd
  have hT₂ : MeasurableSet T₂ := measurableSet_lt (measurable_snd.add_const _) measurable_fst
  let g : ℝ → ℝ := fun x ↦ μ.real (Set.Ioi (x + 1 / 4))
  have hg1 : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 4), g x = 3 / 4 - x := fun x hx ↦ by
    rw [show g x = μ.real (Set.Ioi (x + 1 / 4)) from rfl, measureReal_def,
      TauCeti.Probability.uniformMeasure_apply, show Set.Ioi (x + 1 / 4) ∩ Set.Ioc 0 1 =
        Set.Ioc (x + 1 / 4) 1 from by ext; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩,
          fun h ↦ ⟨h.1, lt_of_le_of_lt (by linarith [hx.1]) h.1, h.2⟩⟩, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith [hx.2])]; norm_num; ring
  have hg2 : ∀ x ∈ Set.Icc (3 / 4 : ℝ) 1, g x = 0 := fun x hx ↦ by
    rw [show g x = μ.real (Set.Ioi (x + 1 / 4)) from rfl, measureReal_def,
      TauCeti.Probability.uniformMeasure_apply, show Set.Ioi (x + 1 / 4) ∩ Set.Ioc 0 1 = ∅ from
        Set.eq_empty_of_forall_notMem fun y hy ↦ by
          have h1 : x + 1 / 4 < y := hy.1; have h2 : y ≤ 1 := hy.2.2; linarith [hx.1],
      measure_empty, mul_zero, ENNReal.toReal_zero]
  have hμT₁ : (μ.prod μ).real T₁ = 9 / 32 := by
    have h034 : Set.uIoc (0 : ℝ) (3 / 4) = Set.Ioc 0 (3 / 4) := Set.uIoc_of_le (by norm_num)
    have h341 : Set.uIoc (3 / 4 : ℝ) 1 = Set.Ioc (3 / 4) 1 := Set.uIoc_of_le (by norm_num)
    rw [← integral_indicator_one hT₁, integral_prod (T₁.indicator (1 : ℝ × ℝ → ℝ))
      ((integrable_const (1 : ℝ)).indicator hT₁)]
    simp_rw [show ∀ x : ℝ, (∫ y, T₁.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂μ) = g x from fun x ↦ by
      rw [show (fun y ↦ T₁.indicator (1 : ℝ × ℝ → ℝ) (x, y)) = (Set.Ioi (x + 1 / 4)).indicator 1
        from by ext; simp [T₁, Set.indicator_apply], integral_indicator_one measurableSet_Ioi]]
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1), sub_zero,
      inv_one, one_smul, ← intervalIntegral.integral_add_adjacent_intervals
        (((continuous_sub_left (3 / 4 : ℝ)).intervalIntegrable 0 (3 / 4)).congr fun x hx ↦
          (hg1 x (Set.Ioc_subset_Icc_self (h034 ▸ hx))).symm)
        ((intervalIntegrable_const (c := (0 : ℝ))).congr fun x hx ↦
          (hg2 x (Set.Ioc_subset_Icc_self (h341 ▸ hx))).symm),
      intervalIntegral.integral_congr (g := fun x ↦ 3 / 4 - x) fun x hx ↦
        hg1 x (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4) ▸ hx),
      intervalIntegral.integral_congr (a := (3 / 4 : ℝ)) (b := 1) (g := fun _ ↦ (0 : ℝ))
        fun x hx ↦ hg2 x (Set.uIcc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1) ▸ hx),
      intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_sub
        (f := fun _ ↦ (3 / 4 : ℝ)) (g := fun x ↦ x) intervalIntegrable_const
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  have hμT₂ : (μ.prod μ).real T₂ = 9 / 32 := by
    rw [show T₂ = Prod.swap ⁻¹' T₁ from by ext ⟨x, y⟩; simp [T₁, T₂],
      ← map_measureReal_apply measurable_swap hT₁, Measure.prod_swap, hμT₁]
  have hcompl : ({p : ℝ × ℝ | |p.1 - p.2| ≤ 1 / 4} : Set (ℝ × ℝ))ᶜ = T₁ ∪ T₂ := by
    ext ⟨x, y⟩; change ¬(|x - y| ≤ 1 / 4) ↔ x + 1 / 4 < y ∨ y + 1 / 4 < x; rw [abs_le, not_and_or,
      not_le, not_le]; constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hc := measureReal_compl (μ := μ.prod μ) (s := {p : ℝ × ℝ | |p.1 - p.2| ≤ 1 / 4})
    (measurableSet_le (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const)
  rw [probReal_univ, hcompl, measureReal_union (Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ by
    dsimp [T₁, T₂] at h1 h2; linarith) hT₂, hμT₁, hμT₂] at hc; linarith

/-! ### Section 4: Conditional Probability, Joint Probability, and Independence -/

/-- Real conditional probability (`def:conprob-01`, `elmprob.tex` lines 658–662) and Kolmogorov
axioms for `P[|B]`. -/
theorem cond_real_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} (hB : MeasurableSet B) : P[|B].real A = P.real (A ∩ B) / P.real B := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hB P A, Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]

theorem cond_kolmogorov_axioms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {B : Set Ω} (hB : P B ≠ 0) : IsProbabilityMeasure P[|B] := cond_isProbabilityMeasure hB

/-- Three fair coin tosses (`elmprob.tex` lines 673–691), design teams (lines 693–721), and
conditional bus arrival (lines 723–742). -/
theorem threeCoins_cond_prob :
    let P := Measure.uniformOfFinset (Finset.univ : Finset (Fin 3 → Fin 2))
    let A : Set (Fin 3 → Fin 2) := {f | 2 ≤ (Finset.univ.filter fun i ↦ f i = 0).card}
    let B : Set (Fin 3 → Fin 2) := {f | f 0 = 0}; P[|B].real A = 3 / 4 := by
  intro P A B
  rw [cond_real_eq P MeasurableSet.of_discrete, show (A ∩ B : Set _) = {f : Fin 3 → Fin 2 |
    2 ≤ (Finset.univ.filter fun i ↦ f i = 0).card ∧ f 0 = 0} from rfl,
    discreteUniform_filter_real, discreteUniform_filter_real, Fintype.card_fun, Fintype.card_fin]
  norm_num [show (Finset.univ.filter fun f : Fin 3 → Fin 2 ↦
    2 ≤ (Finset.univ.filter fun i ↦ f i = 0).card ∧ f 0 = 0).card = 3 by decide,
    show (Finset.univ.filter fun f : Fin 3 → Fin 2 ↦ f 0 = 0).card = 4 by decide]

theorem designTeams_probs (P : Measure (Bool × Bool)) [IsProbabilityMeasure P]
    (hC : P.real {(true, true), (true, false)} = 2 / 3)
    (hN : P.real {(true, true), (false, true)} = 1 / 2)
    (hU : P.real {(true, true), (true, false), (false, true)} = 3 / 4) :
    P.real {(true, true)} = 5 / 12 ∧ P.real {(true, false)} = 1 / 4 ∧
      P.real {(false, true)} = 1 / 12 ∧ P.real {(false, false)} = 1 / 4 ∧
      P[|{(true, false), (false, true)}].real {(false, true)} = 1 / 4 := by
  have hsum : ∀ s : Finset (Bool × Bool), P.real (s : Set _) = ∑ x ∈ s, P.real {x} :=
    fun s ↦ (sum_measureReal_singleton (μ := P) s).symm
  have hs := hsum Finset.univ; have hu := hsum {(true, true), (true, false), (false, true)}
  have hc := hsum {(true, true), (true, false)}; have hn := hsum {(true, true), (false, true)}
  have hd := hsum {(true, false), (false, true)}
  simp only [Finset.coe_univ, probReal_univ, Fintype.sum_prod_type, Fintype.sum_bool] at hs
  rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at hu
  rw [Finset.coe_insert, Finset.coe_singleton, Finset.sum_pair (by decide)] at hc hn hd
  have hFT : P.real {(false, true)} = 1 / 12 := by linarith
  refine ⟨by linarith, by linarith, hFT, by linarith, ?_⟩
  rw [cond_real_eq P MeasurableSet.of_discrete, show ({(false, true)} ∩
    {(true, false), (false, true)} : Set (Bool × Bool)) = {(false, true)} from by ext; simp,
    hd, hFT, show P.real {(true, false)} = 1 / 4 by linarith]; norm_num

theorem busArrival_cond_first10min :
    (TauCeti.Probability.uniformMeasure 0 1).real (Set.Icc 0 (1 / 12)) = 1 / 12 ∧
      (TauCeti.Probability.uniformMeasure 0 1)[|Set.Icc 0 (1 / 6)].real
        (Set.Icc 0 (1 / 12)) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [uniformMeasure_Icc_real (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [cond_real_eq _ measurableSet_Icc, show Set.Icc (0 : ℝ) (1 / 12) ∩ Set.Icc 0 (1 / 6) =
      Set.Icc 0 (1 / 12) from Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)),
      uniformMeasure_Icc_real (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      uniformMeasure_Icc_real (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Multiplication rule and chain rule (`def:jp-01`, `elmprob.tex` lines 745–756). -/
theorem jointProb_mul_rule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real (A ∩ B) = P.real A * P[|A].real B ∧ P.real (A ∩ B) = P.real B * P[|B].real A := by
  have hm : ∀ {X Y : Set Ω}, MeasurableSet X → P.real (X ∩ Y) = P.real X * P[|X].real Y := by
    intro X Y hX
    have h := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hX Y P)
    rw [ENNReal.toReal_mul] at h; simp only [measureReal_def] at *; linarith
  exact ⟨hm hA, by rw [Set.inter_comm]; exact hm hB⟩

theorem jointProb_chain_rule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (A : Fin (n + 1) → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    P.real (⋂ i : Fin (n + 1), A i) = ∏ i : Fin (n + 1),
      P[|⋂ j : Fin (n + 1), if j < i then A j else Set.univ].real (A i) := by
  let S : ℕ → Set Ω := fun k ↦ ⋂ j : Fin (n + 1), if (j : ℕ) < k then A j else Set.univ
  have hSm : ∀ k, MeasurableSet (S k) := fun k ↦
    MeasurableSet.iInter fun j ↦ by split_ifs <;> [exact hA j; exact MeasurableSet.univ]
  have hSs : ∀ k (hk : k < n + 1), S (k + 1) = S k ∩ A ⟨k, hk⟩ := fun k hk ↦ by
    ext; simp only [S, Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, by simpa using h ⟨k, hk⟩⟩, fun ⟨hx, hxk⟩ j ↦ ?_⟩
    · by_cases hj : (j : ℕ) < k <;> [simpa [hj, Nat.lt_succ_of_lt hj] using h j; simp [hj]]
    · rcases lt_trichotomy (j : ℕ) k with hj | he | hj
      · simpa [hj, Nat.lt_succ_of_lt hj] using hx j
      · simpa [he, show j = ⟨k, hk⟩ from Fin.ext he] using hxk
      · simp [show ¬(j : ℕ) < k + 1 by omega]
  have hp : ∀ k ≤ n + 1, P.real (S k) =
      ∏ i ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < k), P[|S i.val].real (A i) := by
    intro k hk; induction k with
    | zero => simp [S, probReal_univ]
    | succ k ih =>
      have hk1 : k < n + 1 := Nat.lt_of_succ_le hk
      rw [hSs k hk1, (jointProb_mul_rule P (hSm k) (hA ⟨k, hk1⟩)).1, ih (Nat.le_of_lt hk1),
        show Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < k + 1) = insert ⟨k, hk1⟩
          (Finset.univ.filter (fun j : Fin (n + 1) ↦ (j : ℕ) < k)) from by
            ext j; simp [Fin.ext_iff]; omega, Finset.prod_insert (by simp), mul_comm]
  have hfin := hp (n + 1) le_rfl
  rw [show S (n + 1) = ⋂ i : Fin (n + 1), A i from by
      ext; simp only [S, Set.mem_iInter]
      exact ⟨fun h i ↦ by simpa [i.isLt] using h i, fun h i ↦ by simpa [i.isLt] using h i⟩,
    Finset.filter_true_of_mem fun j _ ↦ j.isLt] at hfin
  refine hfin.trans (Finset.prod_congr rfl fun i _ ↦ ?_); simp only [S, Fin.lt_def]

private theorem card_tripleInj {s₀ s₁ s₂ : Finset (Fin 100)} (h01 : s₀ ⊆ s₁) (h12 : s₁ ⊆ s₂) :
    ({f : {f : Fin 3 → Fin 100 // Function.Injective f} |
      f.1 0 ∈ s₀ ∧ f.1 1 ∈ s₁ ∧ f.1 2 ∈ s₂} : Set _).ncard =
        s₀.card * (s₁.card - 1) * (s₂.card - 2) := by
  let e : {f : {f : Fin 3 → Fin 100 // Injective f} | f.1 0 ∈ s₀ ∧ f.1 1 ∈ s₁ ∧ f.1 2 ∈ s₂} ≃
      (Σ a : {a : Fin 100 // a ∈ s₀}, Σ b : {b : Fin 100 // b ∈ s₁ ∧ b ≠ a.1},
        {c : Fin 100 // c ∈ s₂ ∧ c ≠ a.1 ∧ c ≠ b.1}) :=
    ⟨fun f ↦ ⟨⟨f.1.1 0, f.2.1⟩, ⟨f.1.1 1, f.2.2.1, fun h ↦ absurd (f.1.2 h) (by decide)⟩,
      ⟨f.1.1 2, f.2.2.2, fun h ↦ absurd (f.1.2 h) (by decide),
        fun h ↦ absurd (f.1.2 h) (by decide)⟩⟩,
     fun t ↦ ⟨⟨![t.1.1, t.2.1.1, t.2.2.1], fun i j hij ↦ by
        have := t.2.1.2.2; have := t.2.2.2.2.1; have := t.2.2.2.2.2
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩, ⟨t.1.2, t.2.1.2.1, t.2.2.2.1⟩⟩,
     fun _ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)),
     fun _ ↦ Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq rfl)))⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_subtype, show ∀ (a : {a : Fin 100 // a ∈ s₀})
      (b : {b : Fin 100 // b ∈ s₁ ∧ b ≠ a.1}), (Finset.univ.filter fun c ↦
        c ∈ s₂ ∧ c ≠ a.1 ∧ c ≠ b.1).card = s₂.card - 2 from fun a b ↦ by
      rw [show Finset.univ.filter (fun c ↦ c ∈ s₂ ∧ c ≠ a.1 ∧ c ≠ b.1) = (s₂.erase a.1).erase
          b.1 from by ext; simp [Finset.mem_erase]; tauto, Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨b.2.2, h12 b.2.1⟩), Finset.card_erase_of_mem (h12 (h01 a.2))]
      omega, Finset.sum_const, Finset.card_univ, Fintype.card_subtype,
    show ∀ a : {a : Fin 100 // a ∈ s₀}, (Finset.univ.filter fun b ↦ b ∈ s₁ ∧ b ≠ a.1).card =
      s₁.card - 1 from fun a ↦ by
        rw [show Finset.univ.filter (fun b ↦ b ∈ s₁ ∧ b ≠ a.1) = s₁.erase a.1 from by
          ext; simp [Finset.mem_erase, and_comm], Finset.card_erase_of_mem (h01 a.2)],
    Finset.sum_const, Finset.card_univ, Fintype.card_subtype, Finset.filter_mem_eq_inter,
    Finset.univ_inter, smul_eq_mul]; ring

/-- Defective factory units without replacement (`elmprob.tex` lines 768–790). -/
theorem defectiveUnits_noReplacement_prob :
    let P := Measure.uniformOfFinset (Finset.univ : Finset {f : Fin 3 → Fin 100 // Injective f})
    let A : Fin 3 → Set {f : Fin 3 → Fin 100 // Injective f} := fun i ↦ {f | (f.1 i).val < 95}
    P.real (A 0) = 95 / 100 ∧ P[|A 0].real (A 1) = 94 / 99 ∧
      P[|A 0 ∩ A 1].real (A 2) = 93 / 98 ∧
      P.real (A 0 ∩ A 1 ∩ A 2) = (95 / 100) * (94 / 99) * (93 / 98) := by
  intro P A
  have : Nonempty {f : Fin 3 → Fin 100 // Injective f} :=
    ⟨⟨Fin.castLE (by decide), Fin.castLE_injective _⟩⟩
  let g : Finset (Fin 100) := Finset.univ.filter (·.val < 95); have hg : g.card = 95 := by decide
  have hc : ∀ s₀ s₁ s₂ : Finset (Fin 100), s₀ ⊆ s₁ → s₁ ⊆ s₂ →
      P.real {f | f.1 0 ∈ s₀ ∧ f.1 1 ∈ s₁ ∧ f.1 2 ∈ s₂} =
        ((s₀.card * (s₁.card - 1) * (s₂.card - 2) : ℕ) : ℝ) / (100 * 99 * 98) :=
    fun s₀ s₁ s₂ h01 h12 ↦ by rw [discreteUniform_real_eq, card_tripleInj h01 h12,
      Fintype.card_subtype_injective, Fintype.card_fin, Fintype.card_fin,
      show Nat.descFactorial 100 3 = 100 * 99 * 98 by decide]; norm_num
  have h0 : P.real (A 0) = 95 / 100 := by
    rw [show A 0 = {f | f.1 0 ∈ g ∧ f.1 1 ∈ Finset.univ ∧ f.1 2 ∈ Finset.univ} from by
      ext; simp [A, g], hc _ _ _ (Finset.subset_univ _) subset_rfl, hg]; norm_num
  have h01 : P.real (A 0 ∩ A 1) = (95 * 94 * 98 : ℝ) / (100 * 99 * 98) := by
    rw [show A 0 ∩ A 1 = {f | f.1 0 ∈ g ∧ f.1 1 ∈ g ∧ f.1 2 ∈ Finset.univ} from by
      ext; simp [A, g], hc _ _ _ subset_rfl (Finset.subset_univ _), hg]; norm_num
  have h012 : P.real (A 0 ∩ A 1 ∩ A 2) = (95 / 100) * (94 / 99) * (93 / 98) := by
    rw [show A 0 ∩ A 1 ∩ A 2 = {f | f.1 0 ∈ g ∧ f.1 1 ∈ g ∧ f.1 2 ∈ g} from by
      ext; simp [A, g, and_assoc], hc _ _ _ subset_rfl subset_rfl, hg]; norm_num
  refine ⟨h0, ?_, ?_, h012⟩ <;> rw [cond_real_eq P MeasurableSet.of_discrete,
    Set.inter_comm (A _)] <;> [rw [h01, h0]; rw [h012, h01]] <;> norm_num

/-- Independence of events (`elmprob.tex` lines 792–805) and conditional-dependence coin
example (`elmprob.tex` lines 808–832). -/
theorem indepSet_real_iff_cond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (IndepSet A B P ↔ P.real (A ∩ B) = P.real A * P.real B) ∧
      (P B ≠ 0 → (IndepSet A B P ↔ P[|B].real A = P.real A)) := by
  have hind : IndepSet A B P ↔ P.real (A ∩ B) = P.real A * P.real B := by
    rw [indepSet_iff_measure_inter_eq_mul hA hB P, ← ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (by finiteness), ← measureReal_def, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  exact ⟨hind, fun hB0 ↦ by
    rw [hind, cond_real_eq P hB, div_eq_iff ((measureReal_ne_zero_iff).mpr hB0)]⟩

theorem twoCoins_indep_and_cond_dep :
    let P := Measure.uniformOfFinset (Finset.univ : Finset (Fin 2 × Fin 2))
    let A₁ : Set (Fin 2 × Fin 2) := {p | p.1 = 0}; let A₂ : Set (Fin 2 × Fin 2) := {p | p.2 = 0}
    let B : Set (Fin 2 × Fin 2) := {p | p.1 ≠ p.2}
    IndepSet A₁ A₂ P ∧ P[|B].real A₁ = 1 / 2 ∧ P[|B].real A₂ = 1 / 2 ∧
      P[|B].real (A₁ ∩ A₂) = 0 ∧ ¬ IndepSet A₁ A₂ P[|B] := by
  intro P A₁ A₂ B
  have hc : ∀ (p : Fin 2 × Fin 2 → Prop) [DecidablePred p] (k : ℕ),
      (Finset.univ.filter p).card = k → P.real {x | p x} = (k : ℝ) / 4 := fun p _ k hk ↦ by
    rw [discreteUniform_filter_real, hk, Fintype.card_prod, Fintype.card_fin]; norm_num
  have hB : P.real B = 1 / 2 := by rw [hc (fun p ↦ p.1 ≠ p.2) 2 (by decide)]; norm_num
  have h1B : P[|B].real A₁ = 1 / 2 := by
    rw [cond_real_eq P MeasurableSet.of_discrete, show A₁ ∩ B = {p : Fin 2 × Fin 2 |
      p.1 = 0 ∧ p.1 ≠ p.2} from rfl, hc _ 1 (by decide), hB]; norm_num
  have h2B : P[|B].real A₂ = 1 / 2 := by
    rw [cond_real_eq P MeasurableSet.of_discrete, show A₂ ∩ B = {p : Fin 2 × Fin 2 |
      p.2 = 0 ∧ p.1 ≠ p.2} from rfl, hc _ 1 (by decide), hB]; norm_num
  have h12B : P[|B].real (A₁ ∩ A₂) = 0 := by rw [cond_real_eq P MeasurableSet.of_discrete, show
    (A₁ ∩ A₂) ∩ B = ∅ from by ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [A₁, A₂, B],
    measureReal_empty, zero_div]
  have : IsProbabilityMeasure P[|B] :=
    cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp (by rw [hB]; norm_num))
  refine ⟨(indepSet_real_iff_cond P MeasurableSet.of_discrete MeasurableSet.of_discrete).1.mpr
    (by rw [hc (·.1 = 0) 2 (by decide), hc (·.2 = 0) 2 (by decide), show A₁ ∩ A₂ =
      {p : Fin 2 × Fin 2 | p.1 = 0 ∧ p.2 = 0} from rfl, hc _ 1 (by decide)]; norm_num),
    h1B, h2B, h12B, fun h ↦ by have hm := (indepSet_real_iff_cond P[|B] MeasurableSet.of_discrete
      MeasurableSet.of_discrete).1.mp h; rw [h12B, h1B, h2B] at hm; norm_num at hm⟩

end Papers.arxiv_2401_08622
