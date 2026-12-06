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

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Uniform.Basic

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Total Probability and Bayes' Rule

Formalization of `elmprob.tex` (lines 834–1067, plus `TPP-03.png` and `Drug-test-Bayes-01.png`)
under standard Lean axioms: mutually disjoint, mutually exclusive, and collectively exhaustive
events (`Fin 4` and continuous/finite counterexamples), finite and countable laws of total
probability, Bayes' rule, factory machines, rare disease, airport security, diagnostic screening
metrics (`testSensitivity`, `testSpecificity`, `positivePredictiveValue`,
`negativePredictiveValue`) with `100000`-person screening errata refutations (`1000/1970` vs
`980/1970` and `98030/99000` vs `98010/98030`), DNA match/non-match remarks, drug test
contingency counts, and oral exam probabilities.
-/

public section

namespace Papers.arxiv_2401_08622

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Private Helpers -/

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} (hB : MeasurableSet B) : P[|B].real A = P.real (A ∩ B) / P.real B := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hB P A, Set.inter_comm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]

private lemma cond_mul_real_eq_inter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hB : MeasurableSet B) :
    P.real B * P[|B].real A = P.real (A ∩ B) := by
  have h := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hB A P)
  rw [ENNReal.toReal_mul, Set.inter_comm] at h; simp only [measureReal_def] at *; linarith

private lemma measureReal_eq_cond_add_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real A = P.real B * P[|B].real A + P.real Bᶜ * P[|Bᶜ].real A := by
  have hU : (A ∩ B) ∪ (A ∩ Bᶜ) = A := by ext x; by_cases x ∈ B <;> simp_all
  rw [cond_mul_real_eq_inter P hB, cond_mul_real_eq_inter P hB.compl,
    ← measureReal_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ A ∩ B) (h2 : _ ∈ A ∩ Bᶜ) ↦
      h2.2 h1.2) (hA.inter hB.compl), hU]

section TwoStage
variable {m n : ℕ} (prior : Fin m → ℝ) (condProb : Fin m → Fin n → ℝ)
  (hp : ∀ i, 0 ≤ prior i) (hc : ∀ i j, 0 ≤ condProb i j)
  (hpsum : ∑ i, prior i = 1) (hcsum : ∀ i, ∑ j, condProb i j = 1)

private noncomputable def twoStageMeasure : Measure (Fin m × Fin n) :=
  (PMF.ofFintype (fun p : Fin m × Fin n ↦ ENNReal.ofReal (prior p.1 * condProb p.1 p.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (hp p.1) (hc p.1 p.2),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hcsum, mul_one, hpsum, ENNReal.ofReal_one])).toMeasure

private theorem twoStageMeasure_isProb :
    IsProbabilityMeasure (twoStageMeasure prior condProb hp hc hpsum hcsum) := by
  rw [twoStageMeasure]; infer_instance

private theorem twoStageMeasure_singleton (i : Fin m) (j : Fin n) :
    (twoStageMeasure prior condProb hp hc hpsum hcsum).real {(i, j)} =
      prior i * condProb i j := by
  rw [twoStageMeasure, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (mul_nonneg (hp i) (hc i j))]

private theorem twoStageMeasure_fst (i : Fin m) :
    (twoStageMeasure prior condProb hp hc hpsum hcsum).real {p | p.1 = i} = prior i := by
  classical
  have := twoStageMeasure_isProb prior condProb hp hc hpsum hcsum
  rw [show {p : Fin m × Fin n | p.1 = i} =
      ((Finset.univ.filter fun p : Fin m × Fin n ↦ p.1 = i : Finset _) : Set _) from by
      ext; simp, ← sum_measureReal_singleton, Finset.sum_filter, Fintype.sum_prod_type]
  simp [twoStageMeasure_singleton, ← Finset.mul_sum, hcsum]

private theorem twoStageMeasure_snd (j : Fin n) :
    (twoStageMeasure prior condProb hp hc hpsum hcsum).real {p | p.2 = j} =
      ∑ i : Fin m, prior i * condProb i j := by
  classical
  have := twoStageMeasure_isProb prior condProb hp hc hpsum hcsum
  rw [show {p : Fin m × Fin n | p.2 = j} =
      ((Finset.univ.filter fun p : Fin m × Fin n ↦ p.2 = j : Finset _) : Set _) from by
      ext; simp, ← sum_measureReal_singleton, Finset.sum_filter, Fintype.sum_prod_type]
  simp [twoStageMeasure_singleton]

private theorem twoStageMeasure_cond_fst {i : Fin m} (hi : prior i ≠ 0) (j : Fin n) :
    (twoStageMeasure prior condProb hp hc hpsum hcsum)[|{p | p.1 = i}].real {p | p.2 = j} =
      condProb i j := by
  rw [cond_real_apply _ MeasurableSet.of_discrete,
    show ({p : Fin m × Fin n | p.2 = j} ∩ {p | p.1 = i} : Set _) = {(i, j)} from by
      ext ⟨a, b⟩; simp [and_comm, eq_comm],
    twoStageMeasure_singleton, twoStageMeasure_fst, mul_div_cancel_left₀ _ hi]

private theorem twoStageMeasure_cond_snd (i : Fin m) (j : Fin n) :
    (twoStageMeasure prior condProb hp hc hpsum hcsum)[|{p | p.2 = j}].real {p | p.1 = i} =
      (prior i * condProb i j) / ∑ i' : Fin m, prior i' * condProb i' j := by
  rw [cond_real_apply _ MeasurableSet.of_discrete,
    show ({p : Fin m × Fin n | p.1 = i} ∩ {p | p.2 = j} : Set _) = {(i, j)} from by
      ext ⟨a, b⟩; simp [eq_comm], twoStageMeasure_singleton, twoStageMeasure_snd]

private theorem exists_binary_twoStage_model {p q₀ q₁ : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hq₀ : q₀ ∈ Set.Icc 0 1) (hq₁ : q₁ ∈ Set.Icc 0 1) :
    ∃ P : Measure (Fin 2 × Fin 2), IsProbabilityMeasure P ∧
      P.real {x | x.1 = 1} = p ∧ P.real {x | x.1 = 0} = 1 - p ∧
      P.real {(1, 1)} = p * q₁ ∧ P.real {(1, 0)} = p * (1 - q₁) ∧
      P.real {(0, 1)} = (1 - p) * q₀ ∧ P.real {(0, 0)} = (1 - p) * (1 - q₀) ∧
      P.real {x | x.2 = 1} = (1 - p) * q₀ + p * q₁ ∧
      P.real {x | x.2 = 0} = (1 - p) * (1 - q₀) + p * (1 - q₁) ∧
      (p ≠ 0 → P[|{x | x.1 = 1}].real {x | x.2 = 1} = q₁ ∧
        P[|{x | x.1 = 1}].real {x | x.2 = 0} = 1 - q₁) ∧
      (1 - p ≠ 0 → P[|{x | x.1 = 0}].real {x | x.2 = 1} = q₀ ∧
        P[|{x | x.1 = 0}].real {x | x.2 = 0} = 1 - q₀) ∧
      P[|{x | x.2 = 1}].real {x | x.1 = 1} = (p * q₁) / ((1 - p) * q₀ + p * q₁) := by
  let prior : Fin 2 → ℝ := ![1 - p, p]
  let condP : Fin 2 → Fin 2 → ℝ := ![![1 - q₀, q₀], ![1 - q₁, q₁]]
  have hp' : ∀ i, 0 ≤ prior i := fun i ↦ by
    fin_cases i <;> [exact sub_nonneg.mpr hp.2; exact hp.1]
  have hc' : ∀ i j, 0 ≤ condP i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact hq₀.1 | exact hq₁.1 | exact sub_nonneg.mpr hq₀.2 | exact sub_nonneg.mpr hq₁.2
  have hps : ∑ i, prior i = 1 := by rw [Fin.sum_univ_two]; simp [prior]
  have hcs : ∀ i, ∑ j, condP i j = 1 := fun i ↦ by
    fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [condP]
  let P := twoStageMeasure prior condP hp' hc' hps hcs
  have : IsProbabilityMeasure P := twoStageMeasure_isProb prior condP hp' hc' hps hcs
  refine ⟨P, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, twoStageMeasure_fst, prior]
  · simp [P, twoStageMeasure_fst, prior]
  · rw [twoStageMeasure_singleton]; simp [prior, condP]
  · rw [twoStageMeasure_singleton]; simp [prior, condP]
  · rw [twoStageMeasure_singleton]; simp [prior, condP]
  · rw [twoStageMeasure_singleton]; simp [prior, condP]
  · rw [twoStageMeasure_snd, Fin.sum_univ_two]; simp [prior, condP]
  · rw [twoStageMeasure_snd, Fin.sum_univ_two]; simp [prior, condP]
  · intro hp0
    refine ⟨?_, ?_⟩ <;>
      · rw [twoStageMeasure_cond_fst prior condP hp' hc' hps hcs (by simpa [prior])]
        simp [condP]
  · intro hp0
    refine ⟨?_, ?_⟩ <;>
      · rw [twoStageMeasure_cond_fst prior condP hp' hc' hps hcs (by simpa [prior])]
        simp [condP]
  · rw [twoStageMeasure_cond_snd, Fin.sum_univ_two]; simp [prior, condP]

private theorem exists_ternary_twoStage_model {p₀ p₁ p₂ q₀ q₁ q₂ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hpsum : p₀ + p₁ + p₂ = 1)
    (hq₀ : q₀ ∈ Set.Icc 0 1) (hq₁ : q₁ ∈ Set.Icc 0 1) (hq₂ : q₂ ∈ Set.Icc 0 1) :
    ∃ P : Measure (Fin 3 × Fin 2), IsProbabilityMeasure P ∧
      P.real {x | x.1 = 0} = p₀ ∧ P.real {x | x.1 = 1} = p₁ ∧ P.real {x | x.1 = 2} = p₂ ∧
      P.real {x | x.2 = 1} = p₀ * q₀ + p₁ * q₁ + p₂ * q₂ ∧
      (p₀ ≠ 0 → P[|{x | x.1 = 0}].real {x | x.2 = 1} = q₀) ∧
      (p₁ ≠ 0 → P[|{x | x.1 = 1}].real {x | x.2 = 1} = q₁) ∧
      (p₂ ≠ 0 → P[|{x | x.1 = 2}].real {x | x.2 = 1} = q₂) ∧
      P[|{x | x.2 = 1}].real {x | x.1 = 0} = (p₀ * q₀) / (p₀ * q₀ + p₁ * q₁ + p₂ * q₂) := by
  let prior : Fin 3 → ℝ := ![p₀, p₁, p₂]
  let condP : Fin 3 → Fin 2 → ℝ := ![![1 - q₀, q₀], ![1 - q₁, q₁], ![1 - q₂, q₂]]
  have hp' : ∀ i, 0 ≤ prior i := fun i ↦ by fin_cases i <;> assumption
  have hc' : ∀ i j, 0 ≤ condP i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact hq₀.1 | exact hq₁.1 | exact hq₂.1 | exact sub_nonneg.mpr hq₀.2 |
        exact sub_nonneg.mpr hq₁.2 | exact sub_nonneg.mpr hq₂.2
  have hps : ∑ i, prior i = 1 := by rw [Fin.sum_univ_three]; simpa [prior, add_assoc] using hpsum
  have hcs : ∀ i, ∑ j, condP i j = 1 := fun i ↦ by
    fin_cases i <;> rw [Fin.sum_univ_two] <;> simp [condP]
  let P := twoStageMeasure prior condP hp' hc' hps hcs
  have : IsProbabilityMeasure P := twoStageMeasure_isProb prior condP hp' hc' hps hcs
  refine ⟨P, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, twoStageMeasure_fst, prior]
  · simp [P, twoStageMeasure_fst, prior]
  · simp [P, twoStageMeasure_fst, prior]
  · rw [twoStageMeasure_snd, Fin.sum_univ_three]; simp [prior, condP, add_assoc]
  · intro h; rw [twoStageMeasure_cond_fst prior condP hp' hc' hps hcs (by simpa [prior])]
    simp [condP]
  · intro h; rw [twoStageMeasure_cond_fst prior condP hp' hc' hps hcs (by simpa [prior])]
    simp [condP]
  · intro h; rw [twoStageMeasure_cond_fst prior condP hp' hc' hps hcs (by simpa [prior])]
    simp [condP]
  · rw [twoStageMeasure_cond_snd, Fin.sum_univ_three]; simp [prior, condP, add_assoc]

end TwoStage

/-! ### Section 1: Mutually Disjoint, Mutually Exclusive, and Exhaustive Events -/

/-- Mutually exclusive measurable events satisfy finite additivity and sum at most `1`
(`elmprob.tex` lines 846–861). -/
theorem sum_measureReal_eq_union_of_mutuallyExclusive {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hexcl : Pairwise fun i j ↦ P (E i ∩ E j) = 0) :
    (∑ i : ι, P.real (E i)) = P.real (⋃ i, E i) ∧ P.real (⋃ i, E i) ≤ 1 := by
  have hbi : P.real (⋃ i ∈ (Finset.univ : Finset ι), E i) = ∑ i : ι, P.real (E i) :=
    measureReal_biUnion_finset₀ (fun i _ j _ hij ↦ hexcl hij)
      fun i _ ↦ (hE i).nullMeasurableSet
  simp only [Finset.mem_univ, Set.iUnion_true] at hbi
  exact ⟨hbi.symm, measureReal_le_one⟩

/-- Countable mutually exclusive measurable events satisfy `HasSum`, `tsum` additivity, and
the bound `∑' i, P.real (E i) ≤ 1` (`elmprob.tex` lines 853–861). -/
theorem tsum_measureReal_le_one_of_mutuallyExclusive {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hexcl : Pairwise fun i j ↦ P (E i ∩ E j) = 0) :
    HasSum (fun i ↦ P.real (E i)) (P.real (⋃ i, E i)) ∧
      (∑' i : ι, P.real (E i)) = P.real (⋃ i, E i) ∧ (∑' i : ι, P.real (E i)) ≤ 1 := by
  have h1 : P (⋃ i, E i) = ∑' i, P (E i) :=
    measure_iUnion₀ hexcl fun i ↦ (hE i).nullMeasurableSet
  have hs := ENNReal.hasSum_toReal (by rw [← h1]; exact measure_ne_top _ _)
  rw [← ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top _ _, ← h1] at hs
  simp only [← measureReal_def] at hs
  exact ⟨hs, hs.tsum_eq, hs.tsum_eq ▸ measureReal_le_one⟩

/-- Collectively exhaustive events have union probability `1`, and if also mutually exclusive
their probabilities sum to `1` (`elmprob.tex` lines 863–872). -/
theorem sum_measureReal_eq_one_of_exclusive_exhaustive {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hexcl : Pairwise fun i j ↦ P (E i ∩ E j) = 0)
    (hcov : ⋃ i, E i = Set.univ) :
    P.real (⋃ i, E i) = 1 ∧ (∑ i : ι, P.real (E i)) = 1 := by
  have h := (sum_measureReal_eq_union_of_mutuallyExclusive P hE hexcl).1
  rw [hcov, probReal_univ] at h
  exact ⟨by rw [hcov, probReal_univ], h⟩

/-- Countable mutually exclusive and collectively exhaustive events have `HasSum` and `tsum`
equal to `1` (`elmprob.tex` lines 863–872). -/
theorem tsum_measureReal_eq_one_of_exclusive_exhaustive {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) (hexcl : Pairwise fun i j ↦ P (E i ∩ E j) = 0)
    (hcov : ⋃ i, E i = Set.univ) :
    HasSum (fun i ↦ P.real (E i)) 1 ∧ (∑' i : ι, P.real (E i)) = 1 := by
  have h := tsum_measureReal_le_one_of_mutuallyExclusive P hE hexcl
  rw [hcov, probReal_univ] at h
  exact ⟨h.1, h.2.1⟩

/-- Four-outcome example on `Fin 4` (`elmprob.tex` lines 874–885): exclusive vs exhaustive. -/
theorem fin4_exclusive_exhaustive_example :
    let P := Measure.uniformOfFinset (Finset.univ : Finset (Fin 4))
    let A₁ : Set (Fin 4) := {0, 1}
    let A₂ : Set (Fin 4) := {2}
    let B₁ : Set (Fin 4) := {0, 1, 2}
    let B₂ : Set (Fin 4) := {2, 3}
    (Disjoint A₁ A₂ ∧ P (A₁ ∩ A₂) = 0 ∧ A₁ ∪ A₂ ≠ Set.univ) ∧
      (B₁ ∪ B₂ = Set.univ ∧ ¬ Disjoint B₁ B₂ ∧ P.real (B₁ ∩ B₂) = 1 / 4 ∧ P (B₁ ∩ B₂) ≠ 0) ∧
      (Disjoint A₁ B₂ ∧ P (A₁ ∩ B₂) = 0 ∧ A₁ ∪ B₂ = Set.univ) := by
  intro P A₁ A₂ B₁ B₂
  have hdisj1 : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp_all [A₁, A₂]
  have hdisj2 : Disjoint A₁ B₂ :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by fin_cases x <;> simp_all [A₁, B₂]
  have hinter : B₁ ∩ B₂ = ({2} : Set (Fin 4)) := by ext x; fin_cases x <;> simp [B₁, B₂]
  have hp2 : P {2} = 1 / 4 := by
    rw [show P = Measure.uniformOfFinset (Finset.univ : Finset (Fin 4)) from rfl,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ 2),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨⟨hdisj1, by rw [hdisj1.inter_eq, measure_empty], fun h ↦ ?_⟩,
    ⟨by ext x; fin_cases x <;> simp [B₁, B₂],
      Set.not_disjoint_iff.mpr ⟨2, by simp [B₁], by simp [B₂]⟩,
      by rw [hinter, measureReal_def, hp2]; norm_num, by rw [hinter, hp2]; norm_num⟩,
    ⟨hdisj2, by rw [hdisj2.inter_eq, measure_empty], by ext x; fin_cases x <;> simp [A₁, B₂]⟩⟩
  have h3 : (3 : Fin 4) ∈ A₁ ∪ A₂ := h.symm ▸ Set.mem_univ 3
  simp [A₁, A₂] at h3

/-- Pairwise disjoint events are pairwise mutually exclusive (`elmprob.tex` lines 887–897). -/
theorem pairwise_disjoint_imp_mutuallyExclusive {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {E : ι → Set Ω} (hdisj : Pairwise (Disjoint on E)) :
    Pairwise fun i j ↦ P (E i ∩ E j) = 0 :=
  fun _ _ hij ↦ by dsimp only; rw [(hdisj hij).inter_eq, measure_empty]

/-- Unit-square counterexample to "mutually exclusive implies disjoint"
(`elmprob.tex` lines 898–903). -/
theorem unitSquare_mutuallyExclusive_not_disjoint :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let P := μ.prod μ
    let A : Set (ℝ × ℝ) := {p | p.1 = 0}
    let B : Set (ℝ × ℝ) := {p | p.2 = 0}
    IsProbabilityMeasure P ∧ A ∩ B = {(0, 0)} ∧ ¬ Disjoint A B ∧
      P (A ∩ B) = 0 ∧ P.real (A ∩ B) = 0 := by
  intro μ P A B
  have hinter : A ∩ B = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext ⟨x, y⟩; simp [A, B]
  have hμ0 : μ {0} = 0 := by
    rw [show μ = TauCeti.Probability.uniformMeasure 0 1 from rfl,
      TauCeti.Probability.uniformMeasure_apply, Set.singleton_inter_of_notMem (by norm_num),
      measure_empty, mul_zero]
  have hP0 : P (A ∩ B) = 0 := by rw [hinter, Measure.prod_prod, hμ0, zero_mul]
  refine ⟨inferInstance, by rw [hinter, Set.singleton_prod_singleton],
    Set.not_disjoint_iff.mpr ⟨(0, 0), rfl, rfl⟩, hP0,
    by rw [measureReal_def, hP0, ENNReal.toReal_zero]⟩

/-- Three-point discrete counterexample `(0, 1/2, 1/2)` to "mutually exclusive implies disjoint"
(`elmprob.tex` lines 905–906). -/
theorem threePoint_mutuallyExclusive_not_disjoint :
    ∃ P : Measure (Fin 3), IsProbabilityMeasure P ∧
      P.real {0} = 0 ∧ P.real {1} = 1 / 2 ∧ P.real {2} = 1 / 2 ∧
      ({0, 1} : Set (Fin 3)) ∩ {0, 2} = {0} ∧
      ¬ Disjoint ({0, 1} : Set (Fin 3)) {0, 2} ∧
      P ({0, 1} ∩ {0, 2}) = 0 ∧ P.real ({0, 1} ∩ {0, 2}) = 0 := by
  let r : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  have hr : ∀ i : Fin 3, 0 ≤ r i := fun i ↦ by fin_cases i <;> norm_num [r]
  let P : Measure (Fin 3) := (PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hr i, Fin.sum_univ_three]; norm_num [r])).toMeasure
  have hp : ∀ i : Fin 3, P.real {i} = r i := fun i ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hr i)]
  have hp0 : P {0} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]
    simp [r]
  have hinter : ({0, 1} : Set (Fin 3)) ∩ {0, 2} = {0} := by ext x; fin_cases x <;> simp
  refine ⟨P, inferInstance, by simp [hp, r], by simp [hp, r], by simp [hp, r], hinter,
    Set.not_disjoint_iff.mpr ⟨0, by simp, by simp⟩,
    by rw [hinter, hp0], by rw [hinter, measureReal_def, hp0, ENNReal.toReal_zero]⟩

/-! ### Section 2: Law of Total Probability (`elmprob.tex` lines 908–954, `TPP-03.png`) -/

/-- Intersecting a partition `{B i}` of `Set.univ` with `A` induces a partition `{B i ∩ A}` of
`A` (`def:tp-03`, `TPP-03.png`). -/
theorem partition_inter_event {Ω ι : Type*} {B : ι → Set Ω}
    (hdisj : Pairwise (Disjoint on B)) (hcov : ⋃ i, B i = Set.univ) (A : Set Ω) :
    Pairwise (Disjoint on fun i ↦ B i ∩ A) ∧ (⋃ i, B i ∩ A) = A :=
  ⟨fun _ _ hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left,
    by rw [← Set.iUnion_inter, hcov, Set.univ_inter]⟩

/-- Finite Law of Total Probability (`def:tp-03`, `elmprob.tex` lines 908–944) for any pairwise
mutually exclusive (in particular pairwise disjoint) measurable cover of `Set.univ`. -/
theorem law_of_total_probability_fin {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i))
    (hexcl : Pairwise fun i j ↦ P (B i ∩ B j) = 0) (hcov : ⋃ i, B i = Set.univ)
    {A : Set Ω} (hA : MeasurableSet A) :
    P.real A = (∑ i : ι, P.real (A ∩ B i)) ∧
      P.real A = ∑ i : ι, P.real (B i) * P[|B i].real A := by
  have hpart_excl : Pairwise fun i j ↦ P ((A ∩ B i) ∩ (A ∩ B j)) = 0 := fun i j hij ↦
    measure_mono_null (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
      (hexcl hij)
  have hU : (⋃ i, A ∩ B i) = A := by rw [← Set.inter_iUnion, hcov, Set.inter_univ]
  have hsum := (sum_measureReal_eq_union_of_mutuallyExclusive P (fun i ↦ hA.inter (hB i))
    hpart_excl).1
  rw [hU] at hsum
  exact ⟨hsum.symm, hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦
    (cond_mul_real_eq_inter P (hB i)).symm)⟩

/-- Zero-measure branch guard and conditional ratio for a partition piece `B i`. -/
theorem cond_mul_guard_and_pos_ratio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} (hB : MeasurableSet B) :
    (P B = 0 → P (A ∩ B) = 0 ∧ P.real B * P[|B].real A = 0) ∧
      (0 < P.real B → P[|B].real A = P.real (A ∩ B) / P.real B) := by
  refine ⟨fun h0 ↦ ⟨measure_mono_null Set.inter_subset_right h0, ?_⟩, fun _ ↦ cond_real_apply P hB⟩
  rw [measureReal_def, h0, ENNReal.toReal_zero, zero_mul]

/-- Countable Law of Total Probability (`tsum` and `HasSum` over `[Countable ι]`, including `ℕ`,
`elmprob.tex` lines 908–944). -/
theorem law_of_total_probability_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i))
    (hexcl : Pairwise fun i j ↦ P (B i ∩ B j) = 0) (hcov : ⋃ i, B i = Set.univ)
    {A : Set Ω} (hA : MeasurableSet A) :
    HasSum (fun i ↦ P.real (A ∩ B i)) (P.real A) ∧
      HasSum (fun i ↦ P.real (B i) * P[|B i].real A) (P.real A) ∧
      P.real A = (∑' i : ι, P.real (A ∩ B i)) ∧
      P.real A = ∑' i : ι, P.real (B i) * P[|B i].real A := by
  have hpart_excl : Pairwise fun i j ↦ P ((A ∩ B i) ∩ (A ∩ B j)) = 0 := fun i j hij ↦
    measure_mono_null (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
      (hexcl hij)
  have hU : (⋃ i, A ∩ B i) = A := by rw [← Set.inter_iUnion, hcov, Set.inter_univ]
  have hs := tsum_measureReal_le_one_of_mutuallyExclusive P (fun i ↦ hA.inter (hB i)) hpart_excl
  rw [hU] at hs
  have hs_cond : HasSum (fun i ↦ P.real (B i) * P[|B i].real A) (P.real A) := by
    simpa only [fun i ↦ cond_mul_real_eq_inter P (A := A) (hB i)] using hs.1
  exact ⟨hs.1, hs_cond, hs.2.1.symm, hs_cond.tsum_eq.symm⟩

/-- Factory machines total probability (`elmprob.tex` lines 946–954): general and concrete
`Fin 3 × Fin 2` model giving `P(D) = 117 / 1000`. -/
theorem factory_machines_defective_prob_of_measure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : Fin 3 → Set Ω} {D : Set Ω}
    (hM : ∀ i, MeasurableSet (M i)) (hD : MeasurableSet D)
    (hdisj : Pairwise (Disjoint on M)) (hcov : ⋃ i, M i = Set.univ)
    (hp : P.real (M 0) = 6 / 10 ∧ P.real (M 1) = 3 / 10 ∧ P.real (M 2) = 1 / 10)
    (hc : P[|M 0].real D = 7 / 100 ∧ P[|M 1].real D = 15 / 100 ∧ P[|M 2].real D = 30 / 100) :
    P.real D = 117 / 1000 := by
  rw [(law_of_total_probability_fin P hM (pairwise_disjoint_imp_mutuallyExclusive P hdisj) hcov
    hD).2, Fin.sum_univ_three, hp.1, hp.2.1, hp.2.2, hc.1, hc.2.1, hc.2.2]
  norm_num

theorem exists_factory_machines_model :
    ∃ P : Measure (Fin 3 × Fin 2), IsProbabilityMeasure P ∧
      P.real {p | p.1 = 0} = 6 / 10 ∧ P.real {p | p.1 = 1} = 3 / 10 ∧
      P.real {p | p.1 = 2} = 1 / 10 ∧
      P[|{p | p.1 = 0}].real {p | p.2 = 1} = 7 / 100 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 1} = 15 / 100 ∧
      P[|{p | p.1 = 2}].real {p | p.2 = 1} = 30 / 100 ∧
      P.real {p | p.2 = 1} = 117 / 1000 := by
  obtain ⟨P, hP, hp0, hp1, hp2, hD, hc0, hc1, hc2, _⟩ := exists_ternary_twoStage_model
    (p₀ := 6 / 10) (p₁ := 3 / 10) (p₂ := 1 / 10) (q₀ := 7 / 100) (q₁ := 15 / 100)
    (q₂ := 30 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, hp0, hp1, hp2, hc0 (by norm_num), hc1 (by norm_num), hc2 (by norm_num),
    by rw [hD]; norm_num⟩

/-! ### Section 3: Bayes' Rule (`elmprob.tex` lines 956–972) -/

/-- Symmetric joint-probability product rule (`def:brule-04`, `elmprob.tex` lines 960–963). -/
theorem bayes_product_rule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real (A ∩ B) = P.real A * P[|A].real B ∧ P.real (A ∩ B) = P.real B * P[|B].real A :=
  ⟨by rw [Set.inter_comm]; exact (cond_mul_real_eq_inter P hA).symm,
    (cond_mul_real_eq_inter P hB).symm⟩

/-- Single-event and binary-partition Bayes' rule (`def:brule-04`, `elmprob.tex` lines 964–985). -/
theorem bayes_rule_binary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : 0 < P.real A) :
    IsProbabilityMeasure P[|A] ∧
      0 < P.real B * P[|B].real A + P.real Bᶜ * P[|Bᶜ].real A ∧
      P[|A].real B = (P.real B * P[|B].real A) / P.real A ∧
      P[|A].real B = (P.real B * P[|B].real A) /
        (P.real B * P[|B].real A + P.real Bᶜ * P[|Bᶜ].real A) := by
  have h1 : P[|A].real B = (P.real B * P[|B].real A) / P.real A := by
    rw [cond_real_apply P hA, Set.inter_comm, cond_mul_real_eq_inter P hB]
  have hpart := measureReal_eq_cond_add_compl P hA hB
  exact ⟨cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp hApos.ne'),
    by linarith, h1, by rw [h1, ← hpart]⟩

/-- Partition Bayes' rule (`def:brule-04`, `elmprob.tex` lines 964–971) for `P.real A > 0`. -/
theorem bayes_rule_partition {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    [IsProbabilityMeasure P] {B : ι → Set Ω} (hB : ∀ i, MeasurableSet (B i))
    (hexcl : Pairwise fun i j ↦ P (B i ∩ B j) = 0) (hcov : ⋃ i, B i = Set.univ)
    {A : Set Ω} (hA : MeasurableSet A) (hApos : 0 < P.real A) (k : ι) :
    IsProbabilityMeasure P[|A] ∧ 0 < (∑ i : ι, P.real (B i) * P[|B i].real A) ∧
      P[|A].real (B k) = P.real (A ∩ B k) / P.real A ∧
      P[|A].real (B k) =
        (P.real (B k) * P[|B k].real A) / ∑ i : ι, P.real (B i) * P[|B i].real A := by
  have h1 : P[|A].real (B k) = P.real (A ∩ B k) / P.real A := by
    rw [cond_real_apply P hA, Set.inter_comm]
  have htot := (law_of_total_probability_fin P hB hexcl hcov hA).2
  exact ⟨cond_isProbabilityMeasure ((measureReal_ne_zero_iff).mp hApos.ne'),
    by linarith, h1, by rw [h1, ← htot, cond_mul_real_eq_inter P (hB k)]⟩

/-! ### Section 4: Applied Bayes Examples and Screening Errata (`elmprob.tex` lines 974–1066) -/

/-- Rare disease Bayes example (`elmprob.tex` lines 974–986): `P(B|A) = 95 / 2093`,
in `(0.045, 0.046)`. -/
theorem rare_disease_bayes_of_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hPB : P.real B = 1 / 1000) (hPAB : P[|B].real A = 95 / 100)
    (hPABc : P[|Bᶜ].real A = 2 / 100) :
    P[|A].real B = 95 / 2093 ∧ (95 / 2093 : ℝ) ∈ Set.Ioo (45 / 1000) (46 / 1000) := by
  have hBc : P.real Bᶜ = 999 / 1000 := by rw [measureReal_compl hB, probReal_univ, hPB]; norm_num
  have hApos : 0 < P.real A := by
    rw [measureReal_eq_cond_add_compl P hA hB, hPB, hBc, hPAB, hPABc]; norm_num
  have hres : P[|A].real B = 95 / 2093 := by
    rw [(bayes_rule_binary P hA hB hApos).2.2.2, hPB, hBc, hPAB, hPABc]; norm_num
  exact ⟨hres, by norm_num⟩

theorem exists_rare_disease_model :
    ∃ P : Measure (Fin 2 × Fin 2), IsProbabilityMeasure P ∧
      P.real {p | p.1 = 1} = 1 / 1000 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 1} = 95 / 100 ∧
      P[|{p | p.1 = 0}].real {p | p.2 = 1} = 2 / 100 ∧
      P[|{p | p.2 = 1}].real {p | p.1 = 1} = 95 / 2093 ∧
      (95 / 2093 : ℝ) ∈ Set.Ioo (45 / 1000) (46 / 1000) := by
  obtain ⟨P, hP, h1, _, _, _, _, _, _, _, hc1, hc0, hpost⟩ :=
    exists_binary_twoStage_model (p := 1 / 1000) (q₀ := 2 / 100) (q₁ := 95 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, h1, (hc1 (by norm_num)).1, (hc0 (by norm_num)).1,
    by rw [hpost]; norm_num, by norm_num⟩

/-- Airport security Bayes example (`elmprob.tex` lines 988–997): exact `P(T=1|A=1) = 980 / 100979`
(approx `0.0097 < 1/100`). -/
theorem exists_airport_security_model :
    ∃ P : Measure (Fin 2 × Fin 2), IsProbabilityMeasure P ∧
      P.real {p | p.1 = 1} = 1 / 100000 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 1} = 98 / 100 ∧
      P[|{p | p.1 = 0}].real {p | p.2 = 1} = 1 / 1000 ∧
      P[|{p | p.2 = 1}].real {p | p.1 = 1} = 980 / 100979 ∧
      (980 / 100979 : ℝ) < 1 / 100 := by
  obtain ⟨P, hP, h1, _, _, _, _, _, _, _, hc1, hc0, hpost⟩ :=
    exists_binary_twoStage_model (p := 1 / 100000) (q₀ := 1 / 1000) (q₁ := 98 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, h1, (hc1 (by norm_num)).1, (hc0 (by norm_num)).1,
    by rw [hpost]; norm_num, by norm_num⟩

/-- Sensitivity `P(T | D)` of a diagnostic test (`elmprob.tex` line 1002). -/
noncomputable def testSensitivity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : ℝ :=
  P[|D].real T

theorem testSensitivity_def {Ω : Type*} [MeasurableSpace Ω] :
    (testSensitivity : Measure Ω → Set Ω → Set Ω → ℝ) = fun P D T ↦ P[|D].real T := by rfl

@[simp] theorem testSensitivity_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : testSensitivity P D T = P[|D].real T := by rfl

/-- Specificity `P(Tᶜ | Dᶜ)` of a diagnostic test (`elmprob.tex` line 1003). -/
noncomputable def testSpecificity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : ℝ :=
  P[|Dᶜ].real Tᶜ

theorem testSpecificity_def {Ω : Type*} [MeasurableSpace Ω] :
    (testSpecificity : Measure Ω → Set Ω → Set Ω → ℝ) = fun P D T ↦ P[|Dᶜ].real Tᶜ := by rfl

@[simp] theorem testSpecificity_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : testSpecificity P D T = P[|Dᶜ].real Tᶜ := by rfl

/-- Positive predictive value `P(D | T)` (`elmprob.tex` line 1004). -/
noncomputable def positivePredictiveValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : ℝ :=
  P[|T].real D

theorem positivePredictiveValue_def {Ω : Type*} [MeasurableSpace Ω] :
    (positivePredictiveValue : Measure Ω → Set Ω → Set Ω → ℝ) =
      fun P D T ↦ P[|T].real D := by rfl

@[simp] theorem positivePredictiveValue_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : positivePredictiveValue P D T = P[|T].real D := by rfl

/-- Negative predictive value `P(Dᶜ | Tᶜ)` (`elmprob.tex` line 1005). -/
noncomputable def negativePredictiveValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : ℝ :=
  P[|Tᶜ].real Dᶜ

theorem negativePredictiveValue_def {Ω : Type*} [MeasurableSpace Ω] :
    (negativePredictiveValue : Measure Ω → Set Ω → Set Ω → ℝ) =
      fun P D T ↦ P[|Tᶜ].real Dᶜ := by rfl

@[simp] theorem negativePredictiveValue_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D T : Set Ω) : negativePredictiveValue P D T = P[|Tᶜ].real Dᶜ := by rfl

/-- General Bayes expressions for `positivePredictiveValue` and `negativePredictiveValue` in
terms of prevalence `P.real D`, `testSensitivity`, and `testSpecificity`. -/
theorem predictiveValues_bayes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {D T : Set Ω} (hD : MeasurableSet D) (hT : MeasurableSet T) :
    (0 < P.real T → positivePredictiveValue P D T =
      (P.real D * testSensitivity P D T) /
        (P.real D * testSensitivity P D T + (1 - P.real D) * (1 - testSpecificity P D T))) ∧
    (0 < P.real Tᶜ → negativePredictiveValue P D T =
      ((1 - P.real D) * testSpecificity P D T) /
        ((1 - P.real D) * testSpecificity P D T + P.real D * (1 - testSensitivity P D T))) := by
  have hDc : P.real Dᶜ = 1 - P.real D := by rw [measureReal_compl hD, probReal_univ]
  have hT_Dc : P.real Dᶜ * P[|Dᶜ].real T = (1 - P.real D) * (1 - testSpecificity P D T) := by
    rw [testSpecificity_apply, hDc]
    rcases eq_or_ne (P Dᶜ) 0 with h0 | hne
    · have hd0 : P.real Dᶜ = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      rw [hDc] at hd0; rw [hd0]; ring
    · have : IsProbabilityMeasure P[|Dᶜ] := cond_isProbabilityMeasure hne
      have hc := measureReal_compl (μ := P[|Dᶜ]) hT
      rw [probReal_univ] at hc; rw [hc]; ring
  have hTc_D : P.real D * P[|D].real Tᶜ = P.real D * (1 - testSensitivity P D T) := by
    rw [testSensitivity_apply]
    rcases eq_or_ne (P D) 0 with h0 | hne
    · have hd0 : P.real D = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
      rw [hd0]; ring
    · have : IsProbabilityMeasure P[|D] := cond_isProbabilityMeasure hne
      have hc := measureReal_compl (μ := P[|D]) hT
      rw [probReal_univ] at hc; rw [hc]
  refine ⟨fun hTpos ↦ ?_, fun hTcpos ↦ ?_⟩
  · rw [positivePredictiveValue_apply, (bayes_rule_binary P hT hD hTpos).2.2.2,
      testSensitivity_apply, hT_Dc]
  · rw [negativePredictiveValue_apply, (bayes_rule_binary P hT.compl hD.compl hTcpos).2.2.2,
      compl_compl, testSpecificity_apply, hDc, hTc_D]

/-- Screening test sharp repair and errata refutations (`elmprob.tex` lines 999–1008):
on any probability space with `P(D) = 1%`, sensitivity `98%`, specificity `99%`, we have
`PPV = 980 / 1970 ≠ 1000 / 1970` (`elmprob.tex:1004` slip) and
`NPV = 98010 / 98030 ≠ 98030 / 99000` (`elmprob.tex:1005` slip). -/
theorem screening_test_predictiveValues_and_errata {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {D T : Set Ω}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hprev : P.real D = 1 / 100)
    (hsens : testSensitivity P D T = 98 / 100) (hspec : testSpecificity P D T = 99 / 100) :
    positivePredictiveValue P D T = 980 / 1970 ∧
      positivePredictiveValue P D T ≠ 1000 / 1970 ∧
      positivePredictiveValue P D T < 1 / 2 ∧
      negativePredictiveValue P D T = 98010 / 98030 ∧
      negativePredictiveValue P D T ≠ 98030 / 99000 := by
  have hDc : P.real Dᶜ = 99 / 100 := by rw [measureReal_compl hD, probReal_univ, hprev]; norm_num
  have hPDc0 : P Dᶜ ≠ 0 := fun h ↦ by
    have : P.real Dᶜ = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
    linarith
  have : IsProbabilityMeasure P[|Dᶜ] := cond_isProbabilityMeasure hPDc0
  have hTDc_c : P[|Dᶜ].real T = 1 / 100 := by
    have hc := measureReal_compl (μ := P[|Dᶜ]) hT
    rw [probReal_univ] at hc; rw [testSpecificity_apply] at hspec; linarith
  have hPT : P.real T = 197 / 10000 := by
    rw [measureReal_eq_cond_add_compl P hT hD, hprev, hDc, ← testSensitivity_apply, hsens, hTDc_c]
    norm_num
  have hPTc : P.real Tᶜ = 9803 / 10000 := by
    rw [measureReal_compl hT, probReal_univ, hPT]; norm_num
  have hppv : positivePredictiveValue P D T = 980 / 1970 := by
    rw [(predictiveValues_bayes P hD hT).1 (by rw [hPT]; norm_num), hprev, hsens, hspec]; norm_num
  have hnpv : negativePredictiveValue P D T = 98010 / 98030 := by
    rw [(predictiveValues_bayes P hD hT).2 (by rw [hPTc]; norm_num), hprev, hsens, hspec]; norm_num
  exact ⟨hppv, by rw [hppv]; norm_num, by rw [hppv]; norm_num, hnpv, by rw [hnpv]; norm_num⟩

/-- Non-vacuity witness on `Fin 2 × Fin 2` for the `100000`-person screening model
(`elmprob.tex` lines 1000–1008), verifying counts `(980, 20, 990, 98010)` and both errata. -/
theorem exists_screening_test_model :
    ∃ P : Measure (Fin 2 × Fin 2), IsProbabilityMeasure P ∧
      let D : Set (Fin 2 × Fin 2) := {p | p.1 = 1}
      let T : Set (Fin 2 × Fin 2) := {p | p.2 = 1}
      P.real D = 1 / 100 ∧ testSensitivity P D T = 98 / 100 ∧ testSpecificity P D T = 99 / 100 ∧
      100000 * P.real {(1, 1)} = 980 ∧ 100000 * P.real {(1, 0)} = 20 ∧
      100000 * P.real {(0, 1)} = 990 ∧ 100000 * P.real {(0, 0)} = 98010 ∧
      positivePredictiveValue P D T = 980 / 1970 ∧
      positivePredictiveValue P D T ≠ 1000 / 1970 ∧
      negativePredictiveValue P D T = 98010 / 98030 ∧
      negativePredictiveValue P D T ≠ 98030 / 99000 := by
  obtain ⟨P, hP, h1, _, h11, h10, h01, h00, _, _, hc1, hc0, _⟩ :=
    exists_binary_twoStage_model (p := 1 / 100) (q₀ := 1 / 100) (q₁ := 98 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  have hDc : ({p : Fin 2 × Fin 2 | p.1 = 1} : Set _)ᶜ = {p | p.1 = 0} := by
    ext ⟨a, b⟩; fin_cases a <;> simp
  have hTc : ({p : Fin 2 × Fin 2 | p.2 = 1} : Set _)ᶜ = {p | p.2 = 0} := by
    ext ⟨a, b⟩; fin_cases b <;> simp
  have hsens : testSensitivity P {p | p.1 = 1} {p | p.2 = 1} = 98 / 100 := by
    rw [testSensitivity_apply]; exact (hc1 (by norm_num)).1
  have hspec : testSpecificity P {p | p.1 = 1} {p | p.2 = 1} = 99 / 100 := by
    rw [testSpecificity_apply, hDc, hTc, (hc0 (by norm_num)).2]; norm_num
  have hres := screening_test_predictiveValues_and_errata P MeasurableSet.of_discrete
    MeasurableSet.of_discrete h1 hsens hspec
  refine ⟨P, hP, h1, hsens, hspec, by rw [h11]; norm_num, by rw [h10]; norm_num,
    by rw [h01]; norm_num, by rw [h00]; norm_num, hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

private lemma card_fin_lt {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < k) = (Finset.range k).attach.image
    fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩ from by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨_, ha, hai⟩ ↦ hai ▸ ha⟩,
    Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)]; simp

/-- DNA test match/non-match sensitivity and specificity remark (`elmprob.tex` lines 1010–1012):
on `n₁` same-donor trials with `k₁` positive matches and `n₂` distinct-donor trials with `k₂`
negatives, `testSensitivity = k₁ / n₁` and `testSpecificity = k₂ / n₂`. -/
theorem dna_match_sensitivity_specificity_remark {n₁ n₂ k₁ k₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) :
    ∃ P : Measure (Fin (n₁ + n₂)), IsProbabilityMeasure P ∧
      ∃ SameDonor TestMatch : Set (Fin (n₁ + n₂)),
        0 < P.real SameDonor ∧ 0 < P.real SameDonorᶜ ∧
        testSensitivity P SameDonor TestMatch = (k₁ : ℝ) / n₁ ∧
        testSpecificity P SameDonor TestMatch = (k₂ : ℝ) / n₂ := by
  let r : Fin (n₁ + n₂) → ℝ := fun i ↦ if i.val < n₁ then 1 / (2 * n₁) else 1 / (2 * n₂)
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by dsimp [r]; split_ifs <;> positivity
  have hn1 : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hn2 : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
  have hsum : ∑ i : Fin (n₁ + n₂), r i = 1 := by
    rw [Fin.sum_univ_add]
    have h1 : ∀ i : Fin n₁, r (Fin.castAdd n₂ i) = 1 / (2 * (n₁ : ℝ)) := fun i ↦ by simp [r, i.isLt]
    have h2 : ∀ j : Fin n₂, r (Fin.natAdd n₁ j) = 1 / (2 * (n₂ : ℝ)) := fun j ↦ by
      simp [r, Fin.val_natAdd]
    simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; norm_num
  let P : Measure (Fin (n₁ + n₂)) := (PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hr i, hsum, ENNReal.ofReal_one])).toMeasure
  have hP : ∀ (p : Fin (n₁ + n₂) → Prop) [DecidablePred p],
      P.real {i | p i} = ∑ i : Fin (n₁ + n₂), if p i then r i else 0 := fun p _ ↦ by
    rw [show {i : Fin (n₁ + n₂) | p i} = ((Finset.univ.filter p : Finset _) : Set _) from by
      ext; simp, ← sum_measureReal_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [P, measureReal_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hr i)]
  let SameDonor : Set (Fin (n₁ + n₂)) := {i | i.val < n₁}
  let TestMatch : Set (Fin (n₁ + n₂)) := {i | i.val < k₁ ∨ n₁ + k₂ ≤ i.val}
  have hSame : P.real SameDonor = 1 / 2 := by
    classical
    rw [hP, Fin.sum_univ_add]
    simp [r, Fin.val_castAdd, Fin.val_natAdd, hn1]
  have hSameC : P.real SameDonorᶜ = 1 / 2 := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, hSame]; norm_num
  have hTM_S : P.real (TestMatch ∩ SameDonor) = (k₁ : ℝ) / (2 * n₁) := by
    classical
    rw [show TestMatch ∩ SameDonor = {i : Fin (n₁ + n₂) | i.val < k₁} from by
      ext i; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, TestMatch, SameDonor]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h ↦ by omega, fun h ↦ ⟨Or.inl h, by omega⟩⟩,
      hP, Fin.sum_univ_add]
    have hz : (∑ j : Fin n₂, if (Fin.natAdd n₁ j).val < k₁ then r (Fin.natAdd n₁ j) else 0) =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right_iff]; intro h; exfalso; simp only [Fin.val_natAdd] at h; omega
    have hcast : ∀ i : Fin n₁, (if (Fin.castAdd n₂ i).val < k₁ then r (Fin.castAdd n₂ i) else
        0) = if i.val < k₁ then 1 / (2 * (n₁ : ℝ)) else 0 := fun i ↦ by simp [r, i.isLt]
    simp_rw [hz, add_zero, hcast, ← Finset.sum_filter, Finset.sum_const, card_fin_lt hk₁,
      nsmul_eq_mul]; ring
  have hTMc_Sc : P.real (TestMatchᶜ ∩ SameDonorᶜ) = (k₂ : ℝ) / (2 * n₂) := by
    classical
    rw [show TestMatchᶜ ∩ SameDonorᶜ = {i : Fin (n₁ + n₂) | n₁ ≤ i.val ∧ i.val < n₁ + k₂} from by
      ext i; simp [TestMatch, SameDonor]; omega, hP, Fin.sum_univ_add]
    have hz : (∑ i : Fin n₁, if n₁ ≤ (Fin.castAdd n₂ i).val ∧ (Fin.castAdd n₂ i).val < n₁ + k₂
        then r (Fin.castAdd n₂ i) else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [ite_eq_right_iff]; intro h; exfalso; simp only [Fin.val_castAdd] at h; omega
    have hnat : ∀ j : Fin n₂, (if n₁ ≤ (Fin.natAdd n₁ j).val ∧ (Fin.natAdd n₁ j).val <
        n₁ + k₂ then r (Fin.natAdd n₁ j) else 0) =
        if j.val < k₂ then 1 / (2 * (n₂ : ℝ)) else 0 := fun j ↦ by
      simp [r, Fin.val_natAdd]
    simp_rw [hz, zero_add, hnat, ← Finset.sum_filter, Finset.sum_const, card_fin_lt hk₂,
      nsmul_eq_mul]; ring
  refine ⟨P, inferInstance, SameDonor, TestMatch, by rw [hSame]; norm_num,
    by rw [hSameC]; norm_num, ?_, ?_⟩
  · rw [testSensitivity_apply, cond_real_apply P MeasurableSet.of_discrete, hTM_S, hSame]
    field_simp
  · rw [testSpecificity_apply, cond_real_apply P MeasurableSet.of_discrete, hTMc_Sc, hSameC]
    field_simp

/-- On a population of size `N` (`P(SameDonor) = 1 / N`), random-donor `PPV` obeys Bayes'
formula in `N` and drops strictly below `testSensitivity` whenever `1 - sens < (N - 1) * (1 - spec)`
(`elmprob.tex` lines 1011–1012). -/
theorem dna_random_donor_ppv_lt_sensitivity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {SameDonor TestMatch : Set Ω} (hS : MeasurableSet SameDonor)
    (hT : MeasurableSet TestMatch) {N : ℕ} (hN : 1 < N) (hprior : P.real SameDonor = 1 / N)
    (hsens : 0 < testSensitivity P SameDonor TestMatch)
    (hspec : testSpecificity P SameDonor TestMatch < 1)
    (hlarge : 1 - testSensitivity P SameDonor TestMatch <
      ((N : ℝ) - 1) * (1 - testSpecificity P SameDonor TestMatch)) :
    positivePredictiveValue P SameDonor TestMatch =
      ((1 / (N : ℝ)) * testSensitivity P SameDonor TestMatch) /
        ((1 / (N : ℝ)) * testSensitivity P SameDonor TestMatch +
          (1 - 1 / (N : ℝ)) * (1 - testSpecificity P SameDonor TestMatch)) ∧
    positivePredictiveValue P SameDonor TestMatch < testSensitivity P SameDonor TestMatch := by
  have h1N : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h1sub : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
    have : (1 : ℝ) / N < 1 := (div_lt_one (by positivity : (0 : ℝ) < N)).mpr (by exact_mod_cast hN)
    linarith
  have hden : 0 < (1 / (N : ℝ)) * testSensitivity P SameDonor TestMatch +
      (1 - 1 / (N : ℝ)) * (1 - testSpecificity P SameDonor TestMatch) := by positivity
  have hPT : 0 < P.real TestMatch := by
    rw [measureReal_eq_cond_add_compl P hT hS, hprior, ← testSensitivity_apply]
    have hSc0 : 0 ≤ P.real SameDonorᶜ * P[|SameDonorᶜ].real TestMatch :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    linarith [mul_pos h1N hsens]
  have hppv := (predictiveValues_bayes P hS hT).1 hPT
  rw [hprior] at hppv
  refine ⟨hppv, ?_⟩
  rw [hppv, div_lt_iff₀ hden]
  have hmul : (1 / (N : ℝ)) * (1 - testSensitivity P SameDonor TestMatch) <
      (1 - 1 / (N : ℝ)) * (1 - testSpecificity P SameDonor TestMatch) := by
    have heq : (1 / (N : ℝ)) * (((N : ℝ) - 1) * (1 - testSpecificity P SameDonor TestMatch)) =
        (1 - 1 / (N : ℝ)) * (1 - testSpecificity P SameDonor TestMatch) := by
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp
    exact heq ▸ mul_lt_mul_of_pos_left hlarge h1N
  have h1N_lt : 1 / (N : ℝ) < (1 / (N : ℝ)) * testSensitivity P SameDonor TestMatch +
      (1 - 1 / (N : ℝ)) * (1 - testSpecificity P SameDonor TestMatch) := by linarith
  nlinarith

/-- Drug test Bayes example and `1000`-person tree/contingency table
(`elmprob.tex` lines 1014–1052, `Drug-test-Bayes-01.png`): `P(D=p|T=p) = 95 / 144`, counts
`(19, 1, 9.8, 970.2)`, positive sum `28.8`, and `19 / 28.8 = 95 / 144`. -/
theorem exists_drug_test_model :
    ∃ P : Measure (Fin 2 × Fin 2), IsProbabilityMeasure P ∧
      P.real {p | p.1 = 1} = 2 / 100 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 0} = 5 / 100 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 1} = 95 / 100 ∧
      P[|{p | p.1 = 0}].real {p | p.2 = 1} = 1 / 100 ∧
      P[|{p | p.2 = 1}].real {p | p.1 = 1} = 95 / 144 ∧
      (95 / 144 : ℝ) ∈ Set.Ioo (65 / 100) (2 / 3) ∧
      1000 * P.real {(1, 1)} = 19 ∧ 1000 * P.real {(1, 0)} = 1 ∧
      1000 * P.real {(0, 1)} = 98 / 10 ∧ 1000 * P.real {(0, 0)} = 9702 / 10 ∧
      1000 * P.real {p | p.2 = 1} = 288 / 10 ∧
      1000 * P.real {p | p.2 = 0} = 9712 / 10 ∧
      (19 : ℝ) / (288 / 10) = 95 / 144 := by
  obtain ⟨P, hP, h1, _, h11, h10, h01, h00, hs1, hs0, hc1, hc0, hpost⟩ :=
    exists_binary_twoStage_model (p := 2 / 100) (q₀ := 1 / 100) (q₁ := 95 / 100)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, h1, by rw [(hc1 (by norm_num)).2]; norm_num, (hc1 (by norm_num)).1,
    (hc0 (by norm_num)).1, by rw [hpost]; norm_num, by norm_num, by rw [h11]; norm_num,
    by rw [h10]; norm_num, by rw [h01]; norm_num, by rw [h00]; norm_num,
    by rw [hs1]; norm_num, by rw [hs0]; norm_num, by norm_num⟩

/-- Oral exam Bayes example (`elmprob.tex` lines 1054–1066): `P(solved) = 61 / 100` and
`P(A | solved) = 27 / 61` (truncated to `0.442` in the source). -/
theorem oral_exam_prob_of_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : Fin 3 → Set Ω} {S : Set Ω}
    (hT : ∀ i, MeasurableSet (T i)) (hS : MeasurableSet S)
    (hdisj : Pairwise (Disjoint on T)) (hcov : ⋃ i, T i = Set.univ)
    (hp : P.real (T 0) = 3 / 10 ∧ P.real (T 1) = 2 / 10 ∧ P.real (T 2) = 5 / 10)
    (hc : P[|T 0].real S = 9 / 10 ∧ P[|T 1].real S = 2 / 10 ∧ P[|T 2].real S = 6 / 10) :
    P.real S = 61 / 100 ∧ P[|S].real (T 0) = 27 / 61 ∧
      (27 / 61 : ℝ) ∈ Set.Ioo (442 / 1000) (443 / 1000) := by
  have hexcl := pairwise_disjoint_imp_mutuallyExclusive P hdisj
  have hS_eq : P.real S = 61 / 100 := by
    rw [(law_of_total_probability_fin P hT hexcl hcov hS).2, Fin.sum_univ_three,
      hp.1, hp.2.1, hp.2.2, hc.1, hc.2.1, hc.2.2]; norm_num
  have hA_eq : P[|S].real (T 0) = 27 / 61 := by
    rw [(bayes_rule_partition P hT hexcl hcov hS (by rw [hS_eq]; norm_num) 0).2.2.2,
      Fin.sum_univ_three, hp.1, hp.2.1, hp.2.2, hc.1, hc.2.1, hc.2.2]; norm_num
  exact ⟨hS_eq, hA_eq, by norm_num⟩

theorem exists_oral_exam_model :
    ∃ P : Measure (Fin 3 × Fin 2), IsProbabilityMeasure P ∧
      P.real {p | p.1 = 0} = 3 / 10 ∧ P.real {p | p.1 = 1} = 2 / 10 ∧
      P.real {p | p.1 = 2} = 5 / 10 ∧
      P[|{p | p.1 = 0}].real {p | p.2 = 1} = 9 / 10 ∧
      P[|{p | p.1 = 1}].real {p | p.2 = 1} = 2 / 10 ∧
      P[|{p | p.1 = 2}].real {p | p.2 = 1} = 6 / 10 ∧
      P.real {p | p.2 = 1} = 61 / 100 ∧
      P[|{p | p.2 = 1}].real {p | p.1 = 0} = 27 / 61 := by
  obtain ⟨P, hP, hp0, hp1, hp2, hS, hc0, hc1, hc2, hpost⟩ := exists_ternary_twoStage_model
    (p₀ := 3 / 10) (p₁ := 2 / 10) (p₂ := 5 / 10) (q₀ := 9 / 10) (q₁ := 2 / 10) (q₂ := 6 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨P, hP, hp0, hp1, hp2, hc0 (by norm_num), hc1 (by norm_num), hc2 (by norm_num),
    by rw [hS]; norm_num, by rw [hpost]; norm_num⟩

end Papers.arxiv_2401_08622
