/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Robust.FiniteHypothesisSelection
public import PaperLib.Statistics.Robust.YatracosSelection
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2406_17814.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2406_17814.SamplingKernels

/-!
# Additive and General Robustness Theorems

This module formalizes the positive robustness reductions from Shai Ben-David, Alex Bie, Gautam
Kamath, and Tosca Lechner, *Distribution Learnability and Robustness* (`arXiv:2406.17814v1`):

1. **Chernoff lower-tail wrapper (`prop:chernoff`)**: `prop_chernoff` and its Bernoulli product
   corollary `prop_chernoff_bernoulli_pi`.
2. **Finite-class Yatracos 3-robust learner (`thm:yatracos`)**:
   `yatracosSampleComplexity_le_of_pos` and `thm_yatracos` over nonempty
   `Finset (ProbabilityMeasure X)` on arbitrary measurable spaces.
3. **Realizable learnability implies additive robustness (`thm:additive`,
   `thm:informal:additive`)**: `thm_additive_huber` (factor `2`), `thm_additive` (factor `3`
   additive and factor `2` Huber additive), and `thm_informal_additive`.
4. **Subtractive robustness implies general robustness (`thm:general`, `thm:informal:general`)**:
   `thm_general` (factor `2 * α + 4` via `improperCellSelect`) and `thm_informal_general`.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_17814

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval

/-! ### 1. Lower-tail Chernoff bound (`prop:chernoff`) -/

section Chernoff

/-- Multiplicative lower-tail Chernoff bound for binomial random variables: for `m > 0`,
`HasLaw X Bin(m, p) P`, and `t ∈ (0, 1)`, the normalized sum `(X ω : ℝ) / m` falls below
`(1 - t) * p` with probability at most `exp (-t ^ 2 * m * p / 2)`. -/
theorem prop_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℕ} {m : ℕ}
    (hm : 0 < m) {p : unitInterval} (hX : HasLaw X Bin(m, p) P) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    P.real {ω | (X ω : ℝ) / (m : ℝ) ≤ (1 - t) * (p : ℝ)} ≤
      Real.exp (-t ^ 2 * (m : ℝ) * (p : ℝ) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hset : {ω | (X ω : ℝ) / (m : ℝ) ≤ (1 - t) * (p : ℝ)} =
      {ω | (X ω : ℝ) ≤ (1 - t) * ((p : ℝ) * (m : ℝ))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_le_iff₀ hm_pos]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact binomial_lower_tail_le_exp hX ht0 ht1

/-- Bernoulli product-sum specialization of `prop_chernoff`: for `m > 0` i.i.d. `Bernoulli(p)`
coordinates on `Fin m → ℕ`, the sample mean falls below `(1 - t) * p` with probability at most
`exp (-t ^ 2 * m * p / 2)`. -/
theorem prop_chernoff_bernoulli_pi {m : ℕ} (hm : 0 < m) (p : unitInterval) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)).real
        {ω : Fin m → ℕ | ((∑ i : Fin m, ω i : ℕ) : ℝ) / (m : ℝ) ≤ (1 - t) * (p : ℝ)} ≤
      Real.exp (-t ^ 2 * (m : ℝ) * (p : ℝ) / 2) := by
  have hlaw : HasLaw (fun ω : Fin m → ℕ ↦ ∑ i : Fin m, ω i) Bin(m, p)
      (Measure.pi fun _ : Fin m ↦ Ber((1 : ℕ), 0, p)) := by
    simpa only [Fintype.card_fin] using hasLaw_sum_pi_bernoulli (Fin m) p
  exact prop_chernoff hm hlaw ht0 ht1

end Chernoff

/-! ### 2. Yatracos finite-class 3-robust learning (`thm:yatracos`) -/

section Yatracos

private lemma exists_approx_tvSet_yatracos {X : Type*} [MeasurableSpace X]
    {p q : ProbabilityMeasure X} {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : Set X, MeasurableSet B ∧
      probTvDist (p : Measure X) (q : Measure X) ≤
        |(p : Measure X).real B - (q : Measure X).real B| + τ := by
  by_cases hle : probTvDist (p : Measure X) (q : Measure X) ≤ τ
  · exact ⟨∅, MeasurableSet.empty, by simpa using hle⟩
  · push Not at hle
    have hsup : probTvDist (p : Measure X) (q : Measure X) - τ <
        ⨆ (B : Set X) (_ : MeasurableSet B),
          |(p : Measure X).real B - (q : Measure X).real B| := by
      have hlt : probTvDist (p : Measure X) (q : Measure X) - τ <
          probTvDist (p : Measure X) (q : Measure X) := by linarith
      rwa [← probTvDist_eq_iSup_abs_measureReal_sub]
    obtain ⟨B, hBlt⟩ := exists_lt_of_lt_ciSup hsup
    have hB : MeasurableSet B := by
      by_contra hno
      have _ : IsEmpty (MeasurableSet B) := ⟨hno⟩
      have hzero :
          (⨆ (_ : MeasurableSet B),
            |(p : Measure X).real B - (q : Measure X).real B|) = 0 := by
        rw [iSup, Set.range_eq_empty, Real.sSup_empty]
      rw [hzero] at hBlt
      linarith
    have habs : probTvDist (p : Measure X) (q : Measure X) - τ <
        |(p : Measure X).real B - (q : Measure X).real B| := by
      simpa only [ciSup_pos hB] using hBlt
    exact ⟨B, hB, by linarith⟩

/-- Explicit sample-complexity upper bound for nonempty finite classes (`m > 0`):
`yatracosSampleComplexity m ε δ ≤ max 1 ⌈(9 / 2) * (2 * log m + log (2 / δ)) / ε ^ 2⌉₊`. -/
lemma yatracosSampleComplexity_le_of_pos {m : ℕ} (hm : 0 < m) (ε δ : ℝ) :
    yatracosSampleComplexity m ε δ ≤
      max 1 ⌈(9 / 2) * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / ε ^ 2⌉₊ := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [yatracosSampleComplexity_def, max_eq_right hm_ge]
  have heq : 9 * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / (2 * ε ^ 2) =
      (9 / 2) * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / ε ^ 2 := by
    ring
  rw [heq]

/-- Yatracos' 3-robust learner for a nonempty finite class `C : Finset (ProbabilityMeasure X)`
on an arbitrary measurable space, achieving total variation error at most `3 * distToClass p C + ε`
with confidence `1 - δ` from `yatracosSampleComplexity C.card ε δ` i.i.d. samples. -/
theorem thm_yatracos {X : Type*} [MeasurableSpace X]
    (C : Finset (ProbabilityMeasure X)) (hC : C.Nonempty) :
    ∃ (A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X))
      (_ : ∀ ε δ n, IsMarkovKernel (A ε δ n)),
      ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∀ ⦃n : ℕ⦄, yatracosSampleComplexity C.card ε δ ≤ n →
          1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind (A ε δ n ·)).real
            {q : ProbabilityMeasure X |
              probTvDist (q : Measure X) (p : Measure X) ≤
                3 * distToClass p (C : Set (ProbabilityMeasure X)) + ε} := by
  classical
  let m : ℕ := C.card
  have hm_pos : 0 < m := hC.card_pos
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  let H : Fin m → ProbabilityMeasure X := fun i ↦ ((C.equivFin).symm i).1
  let BOf : ℝ → Fin m × Fin m → Set X := fun ε jk ↦
    if hε : 0 < ε then
      Classical.choose
        (exists_approx_tvSet_yatracos (p := H jk.1) (q := H jk.2) (by positivity : 0 < ε / 3))
    else
      ∅
  have hBOf_meas : ∀ ε jk, MeasurableSet (BOf ε jk) := fun ε jk ↦ by
    by_cases hε : 0 < ε
    · simp only [BOf, hε, ↓reduceDIte]
      exact (Classical.choose_spec
        (exists_approx_tvSet_yatracos (p := H jk.1) (q := H jk.2)
          (by positivity : 0 < ε / 3))).1
    · simp [BOf, hε]
  let scoreOf : ℝ → (n : ℕ) → (Fin n → X) → Fin m → ℝ := fun ε n S i ↦
    Finset.univ.sup' Finset.univ_nonempty
      (fun jk : Fin m × Fin m ↦ |(H i : Measure X).real (BOf ε jk) - sampleEventFreq (BOf ε jk) S|)
  have hscore_meas : ∀ ε n (i : Fin m), Measurable (fun S : Fin n → X ↦ scoreOf ε n S i) := by
    intro ε n i
    refine measurable_of_Iic fun c ↦ ?_
    change MeasurableSet {S : Fin n → X |
      Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
        |(H i : Measure X).real (BOf ε jk) - sampleEventFreq (BOf ε jk) S|) ≤ c}
    have heq : {S : Fin n → X |
        Finset.univ.sup' Finset.univ_nonempty (fun jk : Fin m × Fin m ↦
          |(H i : Measure X).real (BOf ε jk) - sampleEventFreq (BOf ε jk) S|) ≤ c} =
        ⋂ jk : Fin m × Fin m,
          {S : Fin n → X | |(H i : Measure X).real (BOf ε jk) - sampleEventFreq (BOf ε jk) S| ≤
            c} := by
      ext S
      simp [Finset.sup'_le_iff]
    rw [heq]
    exact MeasurableSet.iInter fun jk ↦
      measurableSet_le
        (continuous_abs.measurable.comp
          (measurable_const.sub (measurable_sampleEventFreq (hBOf_meas ε jk) n)))
        measurable_const
  let minScoreOf : ℝ → (n : ℕ) → (Fin n → X) → ℝ := fun ε n S ↦
    Finset.univ.inf' Finset.univ_nonempty (scoreOf ε n S)
  have hmin_meas : ∀ ε n, Measurable (minScoreOf ε n) := fun ε n ↦ by
    refine measurable_of_Ici fun c ↦ ?_
    have heq : minScoreOf ε n ⁻¹' Set.Ici c = ⋂ i : Fin m, {S | c ≤ scoreOf ε n S i} := by
      ext S
      simp [minScoreOf, Finset.le_inf'_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (hscore_meas ε n i)
  have hex_min : ∀ ε n (S : Fin n → X),
      ∃ k : ℕ, ∃ hk : k < m, scoreOf ε n S ⟨k, hk⟩ ≤ minScoreOf ε n S := by
    intro ε n S
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ (scoreOf ε n S) Finset.univ_nonempty
    exact ⟨i₀.1, i₀.2,
      Finset.le_inf' Finset.univ_nonempty (scoreOf ε n S) fun j _ ↦ hi₀ j (Finset.mem_univ j)⟩
  let selIdx : ℝ → (n : ℕ) → (Fin n → X) → Fin m := fun ε n S ↦
    ⟨Nat.find (hex_min ε n S), (Nat.find_spec (hex_min ε n S)).1⟩
  have hselIdx_le : ∀ ε n (S : Fin n → X) (i : Fin m),
      scoreOf ε n S (selIdx ε n S) ≤ scoreOf ε n S i := by
    intro ε n S i
    have hmin_le : scoreOf ε n S (selIdx ε n S) ≤ minScoreOf ε n S :=
      (Nat.find_spec (hex_min ε n S)).2
    exact hmin_le.trans (Finset.inf'_le (scoreOf ε n S) (Finset.mem_univ i))
  have hselIdx_meas : ∀ ε n, Measurable (selIdx ε n) := fun ε n ↦ by
    intro s _
    have hpre : selIdx ε n ⁻¹' s =
        ⋃ i : Fin m, if i ∈ s then {S | selIdx ε n S = i} else ∅ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro hS
        exact ⟨selIdx ε n S, by simp [hS]⟩
      · rintro ⟨i, hi⟩
        by_cases his : i ∈ s
        · simp only [his, ↓reduceIte, Set.mem_ofPred_eq] at hi
          rwa [hi]
        · simp [his] at hi
    rw [hpre]
    refine MeasurableSet.iUnion fun i ↦ ?_
    by_cases his : i ∈ s
    · simp only [his, ↓reduceIte]
      have hfib : {S : Fin n → X | selIdx ε n S = i} =
          {S : Fin n → X | scoreOf ε n S i ≤ minScoreOf ε n S} ∩
            ⋂ j : {j : Fin m // j.1 < i.1},
              {S : Fin n → X | minScoreOf ε n S < scoreOf ε n S j.1} := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
        have hfind : selIdx ε n S = i ↔ Nat.find (hex_min ε n S) = i.1 := by
          simp [selIdx, Fin.ext_iff]
        rw [hfind, Nat.find_eq_iff]
        constructor
        · rintro ⟨⟨_, hle⟩, hlt⟩
          refine ⟨hle, fun j hj ↦ ?_⟩
          by_contra hnot
          push Not at hnot
          exact hlt j.1 hj ⟨j.2, hnot⟩
        · rintro ⟨hle, hlt⟩
          refine ⟨⟨i.2, hle⟩, fun k hk ⟨hk_lt, hk_le⟩ ↦ ?_⟩
          have hlt_k := hlt ⟨k, hk_lt⟩ hk
          linarith
      rw [hfib]
      exact (measurableSet_le (hscore_meas ε n i) (hmin_meas ε n)).inter
        (MeasurableSet.iInter fun j ↦ measurableSet_lt (hmin_meas ε n) (hscore_meas ε n j.1))
    · simp [his]
  have hH_meas : Measurable H := fun _ _ ↦ .of_discrete
  have hf_meas : ∀ ε n, Measurable (fun S : Fin n → X ↦ H (selIdx ε n S)) := fun ε n ↦
    hH_meas.comp (hselIdx_meas ε n)
  let A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) :=
    fun ε _ n ↦ Kernel.deterministic (fun S ↦ H (selIdx ε n S)) (hf_meas ε n)
  refine ⟨A, fun ε _ n ↦ Kernel.isMarkovKernel_deterministic (hf_meas ε n), ?_⟩
  intro p ε δ hε _ hδ0 hδ1 n hn
  have hn_pos : 0 < n := (yatracosSampleComplexity_pos m ε δ).trans_le hn
  have hB_gap : ∀ j k : Fin m,
      probTvDist (H j : Measure X) (H k : Measure X) ≤
        |(H j : Measure X).real (BOf ε (j, k)) - (H k : Measure X).real (BOf ε (j, k))| +
          ε / 3 := by
    intro j k
    simp only [BOf, hε, ↓reduceDIte]
    exact (Classical.choose_spec
      (exists_approx_tvSet_yatracos (p := H j) (q := H k) (by positivity : 0 < ε / 3))).2
  have hconf := uniform_hoeffding_set_confidence hn_pos p (Y := Fin m × Fin m)
    (B := BOf ε) (hBOf_meas ε) hδ0 hδ1.le
  have hrad_le :
      Real.sqrt (Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / δ) / (2 * (n : ℝ))) ≤
        ε / 3 := by
    have hcard : (Fintype.card (Fin m × Fin m) : ℝ) = (m : ℝ) ^ 2 := by
      simp [Fintype.card_prod, sq]
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hlog_eq : Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / δ) =
        2 * Real.log (m : ℝ) + Real.log (2 / δ) := by
      rw [hcard, show 2 * (m : ℝ) ^ 2 / δ = (m : ℝ) ^ 2 * (2 / δ) by ring,
        Real.log_mul (pow_ne_zero 2 hm_r.ne') (by positivity), Real.log_pow]
      ring
    have hcomp_eq : yatracosSampleComplexity m ε δ =
        max 1 ⌈(9 / 2) * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / ε ^ 2⌉₊ := by
      rw [yatracosSampleComplexity_def, max_eq_right (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (m : ℝ))]
      congr 2
      ring
    have hn_bound : ⌈(9 / 2) * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / ε ^ 2⌉₊ ≤ n :=
      (le_max_right 1 _).trans (hcomp_eq ▸ hn)
    have hreal_bound :
        (9 / 2) * (2 * Real.log (m : ℝ) + Real.log (2 / δ)) / ε ^ 2 ≤ (n : ℝ) :=
      (Nat.ceil_le).mp hn_bound
    have hsq_bound :
        Real.log (2 * (Fintype.card (Fin m × Fin m) : ℝ) / δ) / (2 * (n : ℝ)) ≤ (ε / 3) ^ 2 := by
      rw [hlog_eq, div_le_iff₀ (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε)).mp hreal_bound
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_bound⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin m ↦ probTvDist (H i : Measure X) (p : Measure X)) Finset.univ_nonempty
  have hdist_min : probTvDist (H i₀ : Measure X) (p : Measure X) ≤
      distToClass p (C : Set (ProbabilityMeasure X)) := by
    rw [le_distToClass_iff (by exact hC)]
    intro q hq
    have hi_eq := hi₀ (C.equivFin ⟨q, hq⟩) (Finset.mem_univ _)
    have hH_eq : H (C.equivFin ⟨q, hq⟩) = q := by simp [H]
    rw [hH_eq] at hi_eq
    rw [probTvDist_comm (p : Measure X) (q : Measure X)]
    exact hi_eq
  let μ_s : Measure (Fin n → X) := Measure.pi fun _ : Fin n ↦ (p : Measure X)
  let f : (Fin n → X) → ProbabilityMeasure X := fun S ↦ H (selIdx ε n S)
  let E : Set (ProbabilityMeasure X) :=
    {q : ProbabilityMeasure X |
      probTvDist (q : Measure X) (p : Measure X) ≤
        3 * distToClass p (C : Set (ProbabilityMeasure X)) + ε}
  have hbind : μ_s.bind (A ε δ n ·) = μ_s.map f := by
    change A ε δ n ∘ₘ μ_s = μ_s.map f
    exact Measure.deterministic_comp_eq_map (hf_meas ε n)
  have hle_real : μ_s.real (f ⁻¹' E) ≤ (μ_s.map f).real E := by
    rw [Measure.real_def, Measure.real_def, ← measure_toMeasurable E,
      Measure.map_apply (hf_meas ε n) (measurableSet_toMeasurable _ _)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.preimage_mono (subset_toMeasurable _ _)))
  change 1 - δ ≤ (μ_s.bind (A ε δ n ·)).real E
  rw [hbind]
  refine (hconf.trans (measureReal_mono fun S hS ↦ ?_)).trans hle_real
  have hS_eps : ∀ jk : Fin m × Fin m,
      |sampleEventFreq (BOf ε jk) S - (p : Measure X).real (BOf ε jk)| ≤ ε / 3 :=
    fun jk ↦ (hS jk).trans hrad_le
  have hscore_i0 : scoreOf ε n S i₀ ≤
      probTvDist (H i₀ : Measure X) (p : Measure X) + ε / 3 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun jk _ ↦ ?_
    have h1 := abs_measureReal_sub_le_probTvDist (H i₀ : Measure X) (p : Measure X) (hBOf_meas ε jk)
    have h2 := hS_eps jk
    have hsplit : (H i₀ : Measure X).real (BOf ε jk) - sampleEventFreq (BOf ε jk) S =
        ((H i₀ : Measure X).real (BOf ε jk) - (p : Measure X).real (BOf ε jk)) -
          (sampleEventFreq (BOf ε jk) S - (p : Measure X).real (BOf ε jk)) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  have hgap_sel := hB_gap (selIdx ε n S) i₀
  have hjk_sel : |(H (selIdx ε n S) : Measure X).real (BOf ε (selIdx ε n S, i₀)) -
      (H i₀ : Measure X).real (BOf ε (selIdx ε n S, i₀))| ≤
      scoreOf ε n S (selIdx ε n S) + scoreOf ε n S i₀ := by
    have hsplit : (H (selIdx ε n S) : Measure X).real (BOf ε (selIdx ε n S, i₀)) -
        (H i₀ : Measure X).real (BOf ε (selIdx ε n S, i₀)) =
        ((H (selIdx ε n S) : Measure X).real (BOf ε (selIdx ε n S, i₀)) -
            sampleEventFreq (BOf ε (selIdx ε n S, i₀)) S) -
          ((H i₀ : Measure X).real (BOf ε (selIdx ε n S, i₀)) -
            sampleEventFreq (BOf ε (selIdx ε n S, i₀)) S) := by ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact Finset.le_sup' (fun jk ↦ |(H (selIdx ε n S) : Measure X).real (BOf ε jk) -
        sampleEventFreq (BOf ε jk) S|) (Finset.mem_univ (selIdx ε n S, i₀))
    · exact Finset.le_sup' (fun jk ↦ |(H i₀ : Measure X).real (BOf ε jk) -
        sampleEventFreq (BOf ε jk) S|) (Finset.mem_univ (selIdx ε n S, i₀))
  have htri := probTvDist_triangle (H (selIdx ε n S) : Measure X)
    (H i₀ : Measure X) (p : Measure X)
  have hsel_le := hselIdx_le ε n S i₀
  exact (by linarith : probTvDist (f S : Measure X) (p : Measure X) ≤
    3 * distToClass p (C : Set (ProbabilityMeasure X)) + ε)

end Yatracos

/-! ### 3. Prefix sample restriction and two-stage learner helpers -/

section Helpers

private def prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) :
    Kernel (Fin n → X) (ProbabilityMeasure X) :=
  if h : N ≤ n then
    K.comap (fun (S : Fin n → X) (j : Fin N) ↦ S (Fin.castLE h j))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j))
  else
    fallback

private lemma isMarkovKernel_prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X)) [IsMarkovKernel K]
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel fallback] :
    IsMarkovKernel (prefixKernel N n K fallback) := by
  by_cases h : N ≤ n
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance

private lemma learnsDist_prefixKernel {X : Type*} [MeasurableSpace X]
    {N n : ℕ} (h : N ≤ n) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (r δ : ℝ)
    (hlearn : LearnsDist K p target r δ) :
    LearnsDist (prefixKernel N n K fallback) p target r δ := by
  let proj : (Fin n → X) → (Fin N → X) := fun S j ↦ S (Fin.castLE h j)
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j)
  let e : Fin N ↪ Fin n := ⟨Fin.castLE h, fun a b hab ↦ Fin.ext (by
    simpa using Fin.ext_iff.mp hab)⟩
  have hmp : MeasurePreserving proj
      (Measure.pi fun _ : Fin n ↦ (p : Measure X))
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)) :=
    measurePreserving_precomp_embedding e (fun _ : Fin n ↦ (p : Measure X))
  have hbind : (Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind
        (prefixKernel N n K fallback ·) =
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)).bind (K ·) := by
    simp only [prefixKernel, h, ↓reduceDIte]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs K.aemeasurable,
      ← hmp.map_eq, lintegral_map (Kernel.measurable_coe K hs) hproj]
    rfl
  rw [learnsDist_iff, hbind]
  exact (learnsDist_iff K p target r δ).mp hlearn

private lemma measurableSet_exists_ball {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (m : ℕ) (target : ProbabilityMeasure X) (r : ℝ) :
    MeasurableSet {H : Fin m → ProbabilityMeasure X |
      ∃ i : Fin m, probTvDist (H i : Measure X) (target : Measure X) ≤ r} := by
  have heq : {H : Fin m → ProbabilityMeasure X |
        ∃ i : Fin m, probTvDist (H i : Measure X) (target : Measure X) ≤ r} =
      ⋃ i : Fin m, Function.eval i ⁻¹'
        {q : ProbabilityMeasure X | probTvDist (q : Measure X) (target : Measure X) ≤ r} := by
    ext H
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (measurable_pi_apply i) (measurableSet_ball_probTvDist target r)

end Helpers

/-! ### 4. Realizable learnability implies additive robustness (`thm:additive`) -/

section Additive

/-- Realizable learnability implies Huber additive `2`-robust learnability on countably
generated spaces. -/
theorem thm_additive_huber {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hre : IsRealizablyLearnable C) :
    IsAlphaHuberAdditivelyRobustlyLearnable C 2 := by
  rw [isRealizablyLearnable_iff] at hre
  rcases hre with ⟨nC_re, hre⟩
  rw [isRealizablyLearnableWith_iff] at hre
  rcases hre with ⟨A_re, hK_re, hlearn_re⟩
  let n₁Of : ℝ → ℝ → ℕ := fun ε δ ↦
    max (4 * nC_re (ε / 12) (δ / 3)) ⌈16 * Real.log (1 / (δ / 3))⌉₊
  let mOf : ℝ → ℝ → ℕ := fun ε δ ↦ Fintype.card (Finset (Fin (n₁Of ε δ)))
  let n₂Of : ℝ → ℝ → ℕ := fun ε δ ↦ yatracosSampleComplexity (mOf ε δ) (ε / 2) (δ / 3)
  let K₁Of : (ε δ : ℝ) →
      Kernel (Fin (n₁Of ε δ) → X) (Fin (mOf ε δ) → ProbabilityMeasure X) :=
    fun ε δ ↦ subsetEvalKernel (fun k ↦ A_re (ε / 12) (δ / 3) k) (n₁Of ε δ)
  have hm_neZero : ∀ ε δ, NeZero (mOf ε δ) := fun ε δ ↦ ⟨Fintype.card_pos.ne'⟩
  let selOf : (ε δ : ℝ) → (Fin (mOf ε δ) → ProbabilityMeasure X) →
      (Fin (n₂Of ε δ) → X) → ProbabilityMeasure X := fun ε δ H S₂ ↦
    have _ := hm_neZero ε δ
    yatracosSelection ((ε / 2) / 3) H S₂
  have hsel_meas : ∀ ε δ, Measurable (fun q :
      (Fin (mOf ε δ) → ProbabilityMeasure X) × (Fin (n₂Of ε δ) → X) ↦ selOf ε δ q.1 q.2) :=
    fun ε δ ↦
      have _ := hm_neZero ε δ
      measurable_yatracosSelection ((ε / 2) / 3)
  let stageKernel : (ε δ : ℝ) → Kernel (Fin (n₁Of ε δ + n₂Of ε δ) → X) (ProbabilityMeasure X) :=
    fun ε δ ↦ twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  let A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) :=
    fun ε δ n ↦ prefixKernel (n₁Of ε δ + n₂Of ε δ) n (stageKernel ε δ) (A_re ε δ n)
  have hK_stage : ∀ ε δ, IsMarkovKernel (stageKernel ε δ) := fun ε δ ↦ by
    have _ : ∀ k, IsMarkovKernel (A_re (ε / 12) (δ / 3) k) := fun k ↦ hK_re _ _ _
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    exact isMarkovKernel_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  have hK_A : ∀ ε δ n, IsMarkovKernel (A ε δ n) := fun ε δ n ↦ by
    have _ := hK_stage ε δ
    have _ := hK_re ε δ n
    exact isMarkovKernel_prefixKernel _ _ _ _
  refine (isAlphaHuberAdditivelyRobustlyLearnable_iff C 2).mpr
    ⟨A, hK_A, fun ε δ ↦ n₁Of ε δ + n₂Of ε δ, ?_⟩
  intro η hη0 hη1 q p hp ε δ hε0 hε1 hδ0 hδ1 n hn
  have _ := hK_A ε δ n
  by_cases hη_half : 1 / 2 ≤ η
  · exact learnsDist_of_one_le (A ε δ n) (mixProb η hη0.le hη1.le q p) p (by linarith) hδ0.le
  · have hη_lt : η < 1 / 2 := not_le.mp hη_half
    have _ := hm_neZero ε δ
    have _ : ∀ k, IsMarkovKernel (A_re (ε / 12) (δ / 3) k) := fun k ↦ hK_re _ _ _
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    let u := mixProb η hη0.le hη1.le q p
    let G₁ : Set (Fin (mOf ε δ) → ProbabilityMeasure X) :=
      {H | ∃ i, probTvDist (H i : Measure X) (p : Measure X) ≤ ε / 12}
    have hG₁ : MeasurableSet G₁ := measurableSet_exists_ball (mOf ε δ) p (ε / 12)
    have h1 : 1 - (δ / 3 + δ / 3) ≤
        (K₁Of ε δ ∘ₘ (Measure.pi fun _ : Fin (n₁Of ε δ) ↦ (u : Measure X))).real G₁ := by
      refine exists_candidate_good_of_mixProb hη0.le hη_lt q p p
        (fun k ↦ A_re (ε / 12) (δ / 3) k) (by linarith) (by linarith) (by linarith) le_rfl
        fun k hk ↦ ?_
      exact hlearn_re hp (by linarith) (by linarith) (by linarith) (by linarith) hk
    have h2 : ∀ H ∈ G₁, 1 - δ / 3 ≤
        (Measure.pi fun _ : Fin (n₂Of ε δ) ↦ (u : Measure X)).real
          {S₂ : Fin (n₂Of ε δ) → X |
            probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤ 2 * η + ε} := by
      intro H ⟨iStar, hiStar⟩
      have hn₂_pos : 0 < n₂Of ε δ := yatracosSampleComplexity_pos (mOf ε δ) (ε / 2) (δ / 3)
      let B : Fin (mOf ε δ) × Fin (mOf ε δ) → Set X :=
        fun jk ↦ (yatracosMatrix ((ε / 2) / 3) H jk).1
      have hB : ∀ jk, MeasurableSet (B jk) := fun jk ↦
        TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex _
      have _ : Nonempty (Fin (mOf ε δ) × Fin (mOf ε δ)) := ⟨(0, 0)⟩
      have hhoeff := uniform_hoeffding_set_confidence hn₂_pos u hB (δ := δ / 3)
        (by linarith) (by linarith)
      have hm_ge : (1 : ℝ) ≤ (mOf ε δ : ℝ) := by exact_mod_cast NeZero.pos (mOf ε δ)
      have hn₂_real : 9 * (2 * Real.log (mOf ε δ : ℝ) + Real.log (2 / (δ / 3))) /
          (2 * (ε / 2) ^ 2) ≤ (n₂Of ε δ : ℝ) := by
        have h1' : (Nat.ceil (9 * (2 * Real.log (max 1 (mOf ε δ : ℝ)) +
            Real.log (2 / (δ / 3))) / (2 * (ε / 2) ^ 2)) : ℝ) ≤ (n₂Of ε δ : ℝ) := by
          exact_mod_cast (le_max_right 1 _).trans_eq (yatracosSampleComplexity_def _ _ _).symm
        have h2' := (Nat.le_ceil _).trans h1'
        rwa [max_eq_right hm_ge] at h2'
      have hlog_eq : Real.log (2 * (Fintype.card (Fin (mOf ε δ) × Fin (mOf ε δ)) : ℝ) / (δ / 3)) =
          2 * Real.log (mOf ε δ : ℝ) + Real.log (2 / (δ / 3)) := by
        have hm_pos : (0 : ℝ) < (mOf ε δ : ℝ) := by positivity
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        rw [show (2 : ℝ) * ((mOf ε δ : ℝ) * (mOf ε δ : ℝ)) / (δ / 3) =
            (mOf ε δ : ℝ) ^ 2 * (2 / (δ / 3)) by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have hsqrt_le : Real.sqrt (Real.log
          (2 * (Fintype.card (Fin (mOf ε δ) × Fin (mOf ε δ)) : ℝ) / (δ / 3)) /
          (2 * (n₂Of ε δ : ℝ))) ≤ (ε / 2) / 3 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [hlog_eq, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hn₂_real
          (show (0 : ℝ) ≤ 2 * (ε / 2) ^ 2 by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul
        nlinarith
      refine hhoeff.trans (measureReal_mono fun S₂ hS₂ ↦ ?_)
      have h_all : ∀ j k : Fin (mOf ε δ),
          |sampleEventFreq (yatracosMatrix ((ε / 2) / 3) H (j, k)).1 S₂ -
            (p : Measure X).real (yatracosMatrix ((ε / 2) / 3) H (j, k)).1| ≤
              (ε / 2) / 3 + η := by
        intro j k
        have h1' : |sampleEventFreq (B (j, k)) S₂ - (u : Measure X).real (B (j, k))| ≤
            (ε / 2) / 3 :=
          (hS₂ (j, k)).trans hsqrt_le
        have h2' : |(u : Measure X).real (B (j, k)) - (p : Measure X).real (B (j, k))| ≤ η :=
          (abs_measureReal_sub_le_probTvDist (u : Measure X) (p : Measure X) (hB (j, k))).trans
            (probTvDist_mixProb_right_le hη0.le hη1.le q p)
        have hsplit : sampleEventFreq (B (j, k)) S₂ - (p : Measure X).real (B (j, k)) =
            (sampleEventFreq (B (j, k)) S₂ - (u : Measure X).real (B (j, k))) +
              ((u : Measure X).real (B (j, k)) - (p : Measure X).real (B (j, k))) := by
          ring
        change |sampleEventFreq (B (j, k)) S₂ - (p : Measure X).real (B (j, k))| ≤ _
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add h1' h2')
      have hsel : probTvDist (yatracosSelection ((ε / 2) / 3) H S₂ : Measure X) (p : Measure X) ≤
          3 * probTvDist (H iStar : Measure X) (p : Measure X) + 2 * ((ε / 2) / 3 + η) +
            (ε / 2) / 3 :=
        half_tvDist_yatracosSelection_le_of_forall
          (by linarith : 0 < (ε / 2) / 3) H S₂ p h_all iStar
      change probTvDist (yatracosSelection ((ε / 2) / 3) H S₂ : Measure X) (p : Measure X) ≤
        2 * η + ε
      have hiStar' : probTvDist (H iStar : Measure X) (p : Measure X) ≤ ε / 12 := hiStar
      linarith
    have hstage := learnsDist_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
      u p (by linarith) (by linarith) G₁ hG₁ h1 h2
    have hstage' : LearnsDist (stageKernel ε δ) u p (2 * η + ε) δ := by
      simpa only [show δ / 3 + δ / 3 + δ / 3 = δ by ring] using hstage
    exact learnsDist_prefixKernel hn (stageKernel ε δ) (A_re ε δ n) u p (2 * η + ε) δ hstage'

/-- Formal version of the additive robustness theorem: every realizably learnable class is both
additively `3`-robustly learnable and Huber additively `2`-robustly learnable. -/
theorem thm_additive {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hre : IsRealizablyLearnable C) :
    IsAlphaAdditivelyRobustlyLearnable C 3 ∧ IsAlphaHuberAdditivelyRobustlyLearnable C 2 := by
  have hhuber := thm_additive_huber hre
  have hadd : IsAlphaAdditivelyRobustlyLearnable C 3 := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hhuber.additive
  exact ⟨hadd, hhuber⟩

/-- Informal version of the additive robustness theorem: every realizably learnable class is
additively robustly learnable. -/
theorem thm_informal_additive {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hre : IsRealizablyLearnable C) :
    IsAdditivelyRobustlyLearnable C :=
  (isAdditivelyRobustlyLearnable_iff C).mpr ⟨3, (thm_additive hre).1⟩

end Additive

/-! ### 5. Subtractive robustness implies general robustness (`thm:general`) -/

section General

/-- Formal version of the general robustness theorem: if a nonempty class `C` on a countably
generated space is subtractively `α`-robustly learnable, then it is `(2 * α + 4)`-robustly
learnable. -/
theorem thm_general {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty) {α : ℝ}
    (hsub : IsAlphaSubtractivelyRobustlyLearnable C α) :
    IsAlphaRobustlyLearnable C (2 * α + 4) := by
  have hα_nonneg : 0 ≤ α := IsAlphaSubtractivelyRobustlyLearnable.nonneg hC hsub
  rw [isAlphaSubtractivelyRobustlyLearnable_iff] at hsub
  rcases hsub with ⟨A_sub, hK_sub, nC_sub, hlearn_sub⟩
  let n₁Of : ℝ → ℝ → ℕ := fun ε δ ↦
    max (4 * nC_sub (ε / 8) (δ / 3)) ⌈16 * Real.log (1 / (δ / 3))⌉₊
  let mOf : ℝ → ℝ → ℕ := fun ε δ ↦ Fintype.card (Finset (Fin (n₁Of ε δ)))
  let gridOf : ℝ → ℝ → ℕ := fun ε δ ↦ improperCellGridSize (mOf ε δ) (ε / 2)
  let n₂Of : ℝ → ℝ → ℕ := fun ε δ ↦ improperCellSampleComplexity (mOf ε δ) (ε / 2) (δ / 3)
  let K₁Of : (ε δ : ℝ) →
      Kernel (Fin (n₁Of ε δ) → X) (Fin (mOf ε δ) → ProbabilityMeasure X) :=
    fun ε δ ↦ subsetEvalKernel (fun k ↦ A_sub (ε / 8) (δ / 3) k) (n₁Of ε δ)
  have hm_neZero : ∀ ε δ, NeZero (mOf ε δ) := fun ε δ ↦ ⟨Fintype.card_pos.ne'⟩
  let selOf : (ε δ : ℝ) → (Fin (mOf ε δ) → ProbabilityMeasure X) →
      (Fin (n₂Of ε δ) → X) → ProbabilityMeasure X := fun ε δ H S₂ ↦
    have _ := hm_neZero ε δ
    have _ := instNeZero_improperCellGridSize (mOf ε δ) (ε / 2)
    improperCellSelect (gridOf ε δ) H S₂
  have hsel_meas : ∀ ε δ, Measurable (fun q :
      (Fin (mOf ε δ) → ProbabilityMeasure X) × (Fin (n₂Of ε δ) → X) ↦ selOf ε δ q.1 q.2) :=
    fun ε δ ↦
      have _ := hm_neZero ε δ
      have _ := instNeZero_improperCellGridSize (mOf ε δ) (ε / 2)
      measurable_improperCellSelect (gridOf ε δ)
  let stageKernel : (ε δ : ℝ) → Kernel (Fin (n₁Of ε δ + n₂Of ε δ) → X) (ProbabilityMeasure X) :=
    fun ε δ ↦ twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  let A : ℝ → ℝ → (n : ℕ) → Kernel (Fin n → X) (ProbabilityMeasure X) :=
    fun ε δ n ↦ prefixKernel (n₁Of ε δ + n₂Of ε δ) n (stageKernel ε δ) (A_sub ε δ n)
  have hK_stage : ∀ ε δ, IsMarkovKernel (stageKernel ε δ) := fun ε δ ↦ by
    have _ : ∀ k, IsMarkovKernel (A_sub (ε / 8) (δ / 3) k) := fun k ↦ hK_sub _ _ _
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    exact isMarkovKernel_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
  have hK_A : ∀ ε δ n, IsMarkovKernel (A ε δ n) := fun ε δ n ↦ by
    have _ := hK_stage ε δ
    have _ := hK_sub ε δ n
    exact isMarkovKernel_prefixKernel _ _ _ _
  refine (isAlphaRobustlyLearnable_iff C (2 * α + 4)).mpr
    ⟨hC, A, hK_A, fun ε δ ↦ n₁Of ε δ + n₂Of ε δ, ?_⟩
  intro p ε δ hε0 hε1 hδ0 hδ1 n hn
  have _ := hK_A ε δ n
  by_cases hdist_ge : 1 / 3 ≤ distToClass p C
  · have hge1 : 1 ≤ (2 * α + 4) * distToClass p C + ε := by nlinarith
    exact learnsDist_of_one_le (A ε δ n) p p hge1 hδ0.le
  · have hdist_lt : distToClass p C < 1 / 3 := not_le.mp hdist_ge
    have hdist_nonneg : 0 ≤ distToClass p C := distToClass_nonneg hC p
    have _ := hm_neZero ε δ
    have _ : ∀ k, IsMarkovKernel (A_sub (ε / 8) (δ / 3) k) := fun k ↦ hK_sub _ _ _
    have _ : IsMarkovKernel (K₁Of ε δ) := isMarkovKernel_subsetEvalKernel _ _
    let gap : ℝ := min ((1 / 3 - distToClass p C) / 2) (ε / (12 * (2 * α + 4)))
    have hgap_pos : 0 < gap := lt_min (by linarith) (div_pos hε0 (by linarith))
    obtain ⟨q, hqC, hq_lt⟩ := exists_probTvDist_lt_distToClass_add hC hgap_pos
    let η : ℝ := probTvDist (p : Measure X) (q : Measure X)
    have hη_nonneg : 0 ≤ η := probTvDist_nonneg (p : Measure X) (q : Measure X)
    have hη_lt_half : η < 1 / 2 := by
      have h1' : η < distToClass p C + (1 / 3 - distToClass p C) / 2 :=
        hq_lt.trans_le (add_le_add le_rfl (min_le_left _ _))
      linarith
    have hη_lt_eps : η < distToClass p C + ε / (12 * (2 * α + 4)) :=
      hq_lt.trans_le (add_le_add le_rfl (min_le_right _ _))
    have hstage_core : ∀ (target : ProbabilityMeasure X) (r : ℝ)
        (h_core : ∀ ⦃k : ℕ⦄, nC_sub (ε / 8) (δ / 3) ≤ k →
          LearnsDist (A_sub (ε / 8) (δ / 3) k) target target r (δ / 3))
        (h_mix : ∃ (η_m : ℝ) (h0 : 0 ≤ η_m) (h1 : η_m < 1 / 2) (q_noise : ProbabilityMeasure X),
          p = mixProb η_m h0 (by linarith) q_noise target)
        (h_tri : r + probTvDist (target : Measure X) (p : Measure X) ≤
          ((2 * α + 4) * distToClass p C + ε - ε / 2) / 2),
        LearnsDist (A ε δ n) p p ((2 * α + 4) * distToClass p C + ε) δ := by
      intro target r h_core ⟨η_m, hηm0, hηm1, q_noise, hp_mix⟩ h_tri
      let G₁ : Set (Fin (mOf ε δ) → ProbabilityMeasure X) :=
        {H | ∃ i, probTvDist (H i : Measure X) (target : Measure X) ≤ r}
      have hG₁ : MeasurableSet G₁ := measurableSet_exists_ball (mOf ε δ) target r
      have h1 : 1 - (δ / 3 + δ / 3) ≤
          (K₁Of ε δ ∘ₘ (Measure.pi fun _ : Fin (n₁Of ε δ) ↦ (p : Measure X))).real G₁ := by
        have hcand := exists_candidate_good_of_mixProb hηm0 hηm1 q_noise target target
          (fun k ↦ A_sub (ε / 8) (δ / 3) k) (r := r) (δ₀ := δ / 3) (δ₁ := δ / 3)
          (by linarith) (by linarith) (by linarith) le_rfl h_core
        simpa only [← hp_mix] using hcand
      have h2 : ∀ H ∈ G₁, 1 - δ / 3 ≤
          (Measure.pi fun _ : Fin (n₂Of ε δ) ↦ (p : Measure X)).real
            {S₂ : Fin (n₂Of ε δ) → X |
              probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤
                (2 * α + 4) * distToClass p C + ε} := by
        intro H ⟨iStar, hiStar⟩
        have hconf := improperCellSelect_tvDist_confidence H p (ε := ε / 2) (δ := δ / 3)
          (by linarith) (by linarith) (by linarith) le_rfl
        refine hconf.trans (measureReal_mono fun S₂ hS₂ ↦ ?_)
        have htri_H : probTvDist (H iStar : Measure X) (p : Measure X) ≤
            r + probTvDist (target : Measure X) (p : Measure X) :=
          (probTvDist_triangle (H iStar : Measure X) (target : Measure X) (p : Measure X)).trans
            (add_le_add hiStar le_rfl)
        have hsel_le : probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤
            2 * probTvDist (H iStar : Measure X) (p : Measure X) + ε / 2 := hS₂ iStar
        change probTvDist (selOf ε δ H S₂ : Measure X) (p : Measure X) ≤
          (2 * α + 4) * distToClass p C + ε
        linarith
      have hstage := learnsDist_twoStageSelectKernel (K₁Of ε δ) (selOf ε δ) (hsel_meas ε δ)
        p p (by linarith) (by linarith) G₁ hG₁ h1 h2
      have hstage' : LearnsDist (stageKernel ε δ) p p ((2 * α + 4) * distToClass p C + ε) δ := by
        simpa only [show δ / 3 + δ / 3 + δ / 3 = δ by ring] using hstage
      exact learnsDist_prefixKernel hn (stageKernel ε δ) (A_sub ε δ n) p p _ δ hstage'
    rcases hη_nonneg.eq_or_lt with hη0 | hη_pos
    · have hpq0 : probTvDist (p : Measure X) (q : Measure X) ≤ 0 := hη0.symm.le
      obtain ⟨q₁, _, _, hp_eq, hq_eq⟩ :=
        exists_commonCore_of_probTvDist_le le_rfl zero_lt_one hpq0
      have hp_eq_q : p = q := by
        rw [hp_eq, hq_eq]
        apply ProbabilityMeasure.toMeasure_injective
        simp
      have hpC : p ∈ C := hp_eq_q ▸ hqC
      let η' : ℝ := min (1 / 4 : ℝ) (ε / (16 * max α 1))
      have hη'0 : 0 < η' := lt_min (by norm_num) (div_pos hε0 (by positivity))
      have hη'1 : η' < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hαη' : α * η' ≤ ε / 16 := by
        have hmax_pos : (0 : ℝ) < max α 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        calc
          α * η' ≤ max α 1 * η' := mul_le_mul_of_nonneg_right (le_max_left _ _) hη'0.le
          _ ≤ max α 1 * (ε / (16 * max α 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hmax_pos.le
          _ = ε / 16 := by field_simp [hmax_pos.ne']
      refine hstage_core p (α * η' + ε / 8) (fun k hk ↦ ?_)
        ⟨0, le_rfl, by norm_num, p, by simp⟩ ?_
      · exact hlearn_sub hη'0 hη'1 p ⟨p, by simpa using hpC⟩
          (by linarith) (by linarith) (by linarith) (by linarith) hk
      · rw [probTvDist_self, add_zero]
        nlinarith
    · have hη_lt_one : η < 1 := by linarith
      obtain ⟨q₁, q₂, q₃, hp_eq, hq_eq⟩ :=
        exists_commonCore_of_probTvDist_le hη_pos.le hη_lt_one le_rfl
      have hq₁_mix : ∃ q', mixProb η hη_pos.le hη_lt_one.le q' q₁ ∈ C := ⟨q₃, hq_eq ▸ hqC⟩
      refine hstage_core q₁ (α * η + ε / 8) (fun k hk ↦ ?_)
        ⟨η, hη_pos.le, hη_lt_half, q₂, hp_eq⟩ ?_
      · exact hlearn_sub hη_pos hη_lt_one q₁ hq₁_mix
          (by linarith) (by linarith) (by linarith) (by linarith) hk
      · have hq₁p : probTvDist (q₁ : Measure X) (p : Measure X) ≤ η := by
          rw [hp_eq, probTvDist_comm]
          exact probTvDist_mixProb_right_le hη_pos.le hη_lt_one.le q₂ q₁
        have hpos_coef : (0 : ℝ) < 2 * α + 4 := by linarith
        have hmul_lt : (2 * α + 4) * η ≤ (2 * α + 4) * distToClass p C + ε / 12 := by
          calc
            (2 * α + 4) * η
                ≤ (2 * α + 4) * (distToClass p C + ε / (12 * (2 * α + 4))) :=
                mul_le_mul_of_nonneg_left hη_lt_eps.le hpos_coef.le
            _ = (2 * α + 4) * distToClass p C + ε / 12 := by
                field_simp [hpos_coef.ne']
        nlinarith

/-- Informal version of the general robustness theorem: every nonempty subtractively robustly
learnable class is robustly (agnostically) learnable. -/
theorem thm_informal_general {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    (hsub : IsSubtractivelyRobustlyLearnable C) :
    IsRobustlyLearnable C := by
  rw [isSubtractivelyRobustlyLearnable_iff] at hsub
  rcases hsub with ⟨α, hα⟩
  have hα_nonneg : 0 ≤ α := IsAlphaSubtractivelyRobustlyLearnable.nonneg hC hα
  exact (isRobustlyLearnable_iff C).mpr ⟨2 * α + 4, by linarith, thm_general hC hα⟩

end General

end Papers.arxiv_2406_17814

end
