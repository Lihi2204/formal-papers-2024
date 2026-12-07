module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Discrete Random Variables, Classical Discrete Distributions, and Derived PMFs

Formalizes `dist.tex` (lines 1–415, including `DDDRV-01.png`) under standard Lean axioms:
random variables and pushforward laws, discrete probability mass functions, Bernoulli (coin toss
`coinToss_bernoulli`, even/odd die, `{1,1,2,2,3,3}` die), Binomial (Bernoulli sum
`binomial_eq_sum_iIndep_bernoulli` and Feller mode theorem), Geometric, Poisson and the Poisson
limit of Binomial distributions, two-class and multivariate Hypergeometric distributions (including
the Bridge hand probability), Pascal/Negative Binomial (Banach's matchbox problem, table tennis,
negative binomial series, and refutation of the source `\binom{x}{r-1} p` typo), Multinomial
(binomial reduction and 12-dice example), discrete uniform on `Icc a b`, and derived distributions
(including Poisson parity and refutation of the `+2λ` sign error).
-/

public section

namespace Papers.arxiv_2401_08622

open Convexity Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Random Variables, Pushforward Laws, and Discrete PMFs -/

section DiscretePMF

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace α] {X : Ω → α}

private lemma pushforward_measureReal_apply (hX : AEMeasurable X P) {A : Set α}
    (hA : MeasurableSet A) : (P.map X).real A = P.real (X ⁻¹' A) := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hX hA, measureReal_def]

/-- Every singleton value of a probability mass function lies in `[0, 1]`. -/
theorem discretePMF_nonneg_le_one [IsProbabilityMeasure P] (hX : AEMeasurable X P) (x : α) :
    0 ≤ (P.map X).real {x} ∧ (P.map X).real {x} ≤ 1 := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- On any countable support of `X`, the PMF values sum to `1`. -/
theorem discretePMF_hasSum_one [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    (hX : AEMeasurable X P) {S : Set α} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) :
    HasSum (fun x : S ↦ (P.map X).real {x.1}) 1 ∧ (∑' x : S, (P.map X).real {x.1}) = 1 := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hnull : (P.map X) Sᶜ = 0 := ae_iff.mp ((ae_map_iff hX hS.measurableSet).mpr hsupp)
  have hS_eq : (P.map X) S = 1 := by
    have hadd := measure_add_measure_compl (μ := P.map X) hS.measurableSet
    rwa [hnull, add_zero, measure_univ] at hadd
  have hpre := tsum_measure_preimage_singleton (μ := P.map X) (f := id) hS
    (fun y _ ↦ measurableSet_singleton y)
  simp only [preimage_id, hS_eq] at hpre
  have hfin := ENNReal.hasSum_toReal (f := fun x : S ↦ (P.map X) {x.1})
    (by rw [hpre]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), hpre, ENNReal.toReal_one] at hfin
  exact ⟨by simpa [measureReal_def] using hfin, by simpa [measureReal_def] using hfin.tsum_eq⟩

/-- For any event `B`, `(P.map X).real B` equals the sum of the PMF over `S ∩ B`. -/
theorem discretePMF_measureReal_eq_tsum [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    (hX : AEMeasurable X P) {S : Set α} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S)
    (B : Set α) :
    HasSum (fun x : ↥(S ∩ B) ↦ (P.map X).real {x.1}) ((P.map X).real B) ∧
      (P.map X).real B = ∑' x : ↥(S ∩ B), (P.map X).real {x.1} := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hnull : (P.map X) Sᶜ = 0 := ae_iff.mp ((ae_map_iff hX hS.measurableSet).mpr hsupp)
  have hB_eq : (P.map X) B = (P.map X) (S ∩ B) := by
    rw [← measure_inter_add_sdiff B hS.measurableSet, Set.sdiff_eq,
      measure_mono_null inter_subset_right hnull, add_zero, Set.inter_comm]
  have hpre := tsum_measure_preimage_singleton (μ := P.map X) (f := id)
    (hS.mono (inter_subset_left : S ∩ B ⊆ S)) (fun y _ ↦ measurableSet_singleton y)
  simp only [preimage_id, ← hB_eq] at hpre
  have hfin := ENNReal.hasSum_toReal (f := fun x : ↥(S ∩ B) ↦ (P.map X) {x.1})
    (by rw [hpre]; exact measure_ne_top _ _)
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), hpre, ← measureReal_def] at hfin
  exact ⟨by simpa [measureReal_def] using hfin,
    by simpa [measureReal_def] using hfin.tsum_eq.symm⟩

/-- Preimage probability `P.real (X ⁻¹' B)` equals the sum of the PMF over `S ∩ B`. -/
theorem discretePMF_preimage_real_eq_tsum [IsProbabilityMeasure P] [MeasurableSingletonClass α]
    (hX : AEMeasurable X P) {S : Set α} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S)
    {B : Set α} (hB : MeasurableSet B) :
    P.real (X ⁻¹' B) = ∑' x : ↥(S ∩ B), (P.map X).real {x.1} := by
  rw [← pushforward_measureReal_apply hX hB]
  exact (discretePMF_measureReal_eq_tsum hX hS hsupp B).2

end DiscretePMF

/-! ### 2. Bernoulli Distribution and Elementary Examples -/

section Bernoulli

/-- PMF of `bernoulliMeasure (1 : ℝ) 0 p` at `0`, `1`, and points outside `{0, 1}`. -/
theorem bernoulli_pmf_apply (p : I) :
    Ber((1 : ℝ), 0, p).real {0} = 1 - (p : ℝ) ∧ Ber((1 : ℝ), 0, p).real {1} = (p : ℝ) ∧
      ∀ x : ℝ, x ≠ 0 → x ≠ 1 → Ber((1 : ℝ), 0, p).real {x} = 0 :=
  ⟨bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
      (by norm_num) (mem_singleton 0),
   bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      (mem_singleton 1) (by norm_num),
   fun x hx0 hx1 ↦ bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton x)
      (by simp [hx1.symm]) (by simp [hx0.symm])⟩

/-- Equivalence of the Bernoulli PMF with `p ^ k * (1 - p) ^ (1 - k)` on `{0, 1}`. -/
theorem bernoulli_pmf_pow_eq (p : I) {k : ℕ} (hk : k = 0 ∨ k = 1) :
    Ber((1 : ℝ), 0, p).real {(k : ℝ)} = (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (1 - k) := by
  rcases hk with rfl | rfl <;> simp [(bernoulli_pmf_apply p).1, (bernoulli_pmf_apply p).2.1]

/-- An indicator function of a measurable event follows a Bernoulli distribution. -/
theorem bernoulli_indicator_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) :
    HasLaw (A.indicator (1 : Ω → ℝ)) Ber((1 : ℝ), 0, ⟨P.real A, by simp⟩) P :=
  hasLaw_indicator_one_bernoulliMeasure hA.nullMeasurableSet

/-- A biased coin toss with heads probability `p` maps to `bernoulliMeasure (1 : ℝ) 0 p`. -/
theorem coinToss_bernoulli (p : I) :
    (bernoulliMeasure true false p).map (fun b : Bool ↦ if b then (1 : ℝ) else 0) =
      Ber((1 : ℝ), 0, p) := by
  rw [map_bernoulliMeasure]; simp

private lemma uniformFinset_map_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (s : Finset α) (f : α → β) (y : β) :
    ((Measure.uniformOfFinset s).map f).real {y} =
      ((s.filter fun x ↦ f x = y).card : ℝ) / (s.card : ℝ) := by
  classical
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.measureReal_map_uniformOn_finset_apply s f (measurableSet_singleton y)]
  congr 2; exact congrArg Finset.card (by ext x; simp)

/-- Mapping a fair 6-sided die to `0` on odd faces and `1` on even faces gives `Ber(1/2)`. -/
theorem fairDie_evenOdd_bernoulli :
    let P := Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 6)
    let X : ℕ → ℝ := fun k ↦ if Even k then 1 else 0
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    P.map X = Ber((1 : ℝ), 0, half) ∧
      (P.map X).real {0} = 1 / 2 ∧ (P.map X).real {1} = 1 / 2 := by
  intro P X half
  have hmap : P.map X = Ber((1 : ℝ), 0, half) := by
    classical
    have hval : ∀ s : Set ℝ, MeasurableSet s → (P.map X) s =
        (((Finset.Icc (1 : ℕ) 6).filter fun k ↦ X k ∈ s).card : ℝ≥0∞) / 6 := fun s hs ↦ by
      dsimp only [P]
      rw [Measure.map_apply Measurable.of_discrete hs, Measure.uniformOfFinset_apply]
      simp [show (Finset.Icc (1 : ℕ) 6).card = 6 by decide]
    have hhalf : ((3 : ℕ) : ℝ≥0∞) / 6 = (unitInterval.toNNReal half : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top (by simp) (by norm_num)),
        ← ENNReal.ofReal_toReal (ENNReal.coe_ne_top : (unitInterval.toNNReal half : ℝ≥0∞) ≠ ⊤)]
      congr 1; simp [half]; norm_num
    have hsymm : ((3 : ℕ) : ℝ≥0∞) / 6 = (unitInterval.toNNReal (σ half) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top (by simp) (by norm_num)),
        ← ENNReal.ofReal_toReal
          (ENNReal.coe_ne_top : (unitInterval.toNNReal (σ half) : ℝ≥0∞) ≠ ⊤)]
      congr 1; simp [half]; norm_num
    apply eq_bernoulliMeasure
    · intro s hs h1 h0
      have hf : (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k ∈ s) = Finset.Icc 1 6 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, X, and_iff_left_iff_imp]
        intro _; split_ifs <;> assumption
      rw [hval s hs, hf, show (Finset.Icc (1 : ℕ) 6).card = 6 by decide]
      exact ENNReal.div_self (by norm_num) (by norm_num)
    · intro s hs h1 h0
      have hf : (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k ∈ s) = {2, 4, 6} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, X]
        exact ⟨fun ⟨⟨_, _⟩, hks⟩ ↦ by interval_cases k <;> simp_all [Nat.even_iff],
          by rintro (rfl | rfl | rfl) <;> simp [Nat.even_iff, h1]⟩
      rw [hval s hs, hf, show ({2, 4, 6} : Finset ℕ).card = 3 by decide, hhalf]
    · intro s hs h1 h0
      have hf : (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k ∈ s) = {1, 3, 5} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, X]
        exact ⟨fun ⟨⟨_, _⟩, hks⟩ ↦ by interval_cases k <;> simp_all [Nat.even_iff],
          by rintro (rfl | rfl | rfl) <;> simp [Nat.even_iff, h0]⟩
      rw [hval s hs, hf, show ({1, 3, 5} : Finset ℕ).card = 3 by decide, hsymm]
    · intro s hs h1 h0
      have hf : (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k ∈ s) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, X]
        intro _; split_ifs <;> assumption
      rw [hval s hs, hf]; simp
  refine ⟨hmap, ?_, ?_⟩
  · rw [hmap, (bernoulli_pmf_apply half).1]; norm_num [half]
  · rw [hmap, (bernoulli_pmf_apply half).2.1]

/-- A 6-sided die labelled `{1,1,2,2,3,3}` pushes forward to uniform on `{1,2,3}`. -/
theorem sixSidedDie_twoLabels_uniform :
    let P := Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 6)
    let X : ℕ → ℕ := fun k ↦ (k + 1) / 2
    P.map X = Measure.uniformOfFinset (Finset.Icc 1 3) ∧
      ∀ y ∈ Finset.Icc (1 : ℕ) 3, (P.map X).real {y} = 1 / 3 := by
  intro P X
  have hP : IsProbabilityMeasure P := by
    rw [show P = uniformOn (Finset.Icc (1 : ℕ) 6 : Set ℕ) from
      (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm]
    exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨1, by simp⟩
  have hQ : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 3)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ⟨1, by simp⟩
  have hreal : ∀ y : ℕ, (P.map X).real {y} =
      (Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 3)).real {y} := fun y ↦ by
    rw [uniformFinset_map_real_singleton, measureReal_def, Measure.uniformOfFinset_apply_singleton,
      show (Finset.Icc (1 : ℕ) 6).card = 6 by decide,
      show (Finset.Icc (1 : ℕ) 3).card = 3 by decide]
    rcases y with _ | _ | _ | _ | y
    · simp [show (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k = 0) = ∅ by decide]
    · rw [show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ X k = 1).card = 2 by decide]; norm_num
    · rw [show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ X k = 2).card = 2 by decide]; norm_num
    · rw [show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ X k = 3).card = 2 by decide]; norm_num
    · have hf : (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ X k = y + 4) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false,
          not_and, X]; rintro ⟨_, _⟩; omega
      simp [hf, show ¬ y + 4 ∈ Finset.Icc (1 : ℕ) 3 by simp]
  have hmap : P.map X = Measure.uniformOfFinset (Finset.Icc 1 3) := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr hP
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map X) {y}),
      ← ENNReal.ofReal_toReal (measure_ne_top (Measure.uniformOfFinset (Finset.Icc 1 3)) {y}),
      ← measureReal_def, ← measureReal_def, hreal y]
  refine ⟨hmap, fun y hy ↦ ?_⟩
  rw [hmap, measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem hy,
    show (Finset.Icc (1 : ℕ) 3).card = 3 by decide]; norm_num

end Bernoulli

/-! ### 3. Binomial Distribution and Mode -/

section Binomial

/-- Binomial PMF formula for `Bin(n, p)` and vanishing beyond `n`. -/
theorem binomial_pmf_eq (n k : ℕ) (p : I) :
    Bin(n, p).real {k} = (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) ∧
      (n < k → Bin(n, p).real {k} = 0) :=
  ⟨binomial_real_singleton n k p, fun hnk ↦ by
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul, zero_mul]⟩

/-- The sum of `n` independent `Ber(1, 0, p)` random variables has law `Bin(n, p)`. -/
theorem binomial_eq_sum_iIndep_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : I} {X : Fin n → Ω → ℕ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℕ), 0, p) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) Bin(n, p) P := by
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX

/-- Monotonicity ratio criterion (Feller): for `k < n` and `p > 0`, `P(X = k) ≤ P(X = k + 1)` iff
`(k + 1) ≤ (n + 1) * p`. -/
theorem binomial_real_singleton_le_succ_iff {n k : ℕ} (hk : k < n) {p : I} (hp : 0 < (p : ℝ)) :
    Bin(n, p).real {k} ≤ Bin(n, p).real {k + 1} ↔ (k + 1 : ℝ) ≤ (n + 1 : ℝ) * (p : ℝ) := by
  rw [binomial_real_singleton, binomial_real_singleton]
  rcases eq_or_lt_of_le p.2.2 with hp1_eq | hp1_lt
  · rw [hp1_eq, sub_self, zero_pow (by omega : n - k ≠ 0), mul_zero]
    have hrhs : (k + 1 : ℝ) ≤ (n + 1 : ℝ) * 1 := by
      rw [mul_one]; exact_mod_cast (by omega : k + 1 ≤ n + 1)
    simp only [hrhs, iff_true]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (pow_nonneg (by norm_num) _)
  · have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1_lt
    have hfac : 0 < (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1)) :=
      mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk.le)) (pow_pos hp k)) (pow_pos hq _)
    have hchoose : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast (show (k + 1) * n.choose (k + 1) = (n - k) * n.choose k by
        linarith [Nat.choose_succ_right_eq n k])
    have hpow : (1 - (p : ℝ)) ^ (n - k) = (1 - (p : ℝ)) ^ (n - (k + 1)) * (1 - (p : ℝ)) := by
      rw [← pow_succ, show n - (k + 1) + 1 = n - k by omega]
    have hrel1 : (k + 1 : ℝ) * ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) =
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1))) *
          ((k + 1 : ℝ) * (1 - (p : ℝ))) := by rw [hpow]; ring
    have hrel2 : (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
        (1 - (p : ℝ)) ^ (n - (k + 1))) =
        ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - (k + 1))) *
          ((n - k : ℝ) * (p : ℝ)) := by
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk.le
      rw [show (k + 1 : ℝ) * ((n.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) *
            (1 - (p : ℝ)) ^ (n - (k + 1))) = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) *
              ((p : ℝ) ^ k * (p : ℝ)) * (1 - (p : ℝ)) ^ (n - (k + 1)) by
          push_cast; rw [pow_succ]; ring, hchoose, hnk_cast]; ring
    rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < k + 1), hrel1, hrel2,
      mul_le_mul_iff_right₀ hfac]
    constructor <;> intro h <;> linarith

/-- For `p < 1`, the mode `⌊(n + 1) * p⌋₊` lies in `{0, …, n}` and maximizes `Bin(n, p)`. -/
theorem binomial_real_singleton_le_floor_mode (n : ℕ) {p : I} (hp : (p : ℝ) < 1) :
    let m := ⌊(n + 1 : ℝ) * (p : ℝ)⌋₊
    m ≤ n ∧ ∀ k : ℕ, Bin(n, p).real {k} ≤ Bin(n, p).real {m} := by
  intro m
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr (by
    push_cast; nlinarith [show (0 : ℝ) ≤ n + 1 by positivity]))
  refine ⟨hm_le, fun k ↦ ?_⟩
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · have hpz : p = 0 := Subtype.ext hp0.symm
    have hm0 : m = 0 := by simp [m, ← hp0]
    rw [hpz, hm0, binomial_real_zero]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [binomial_real_zero]
    · rw [binomial_real_singleton]; simp [hk0]
  · have hup : ∀ i < m, Bin(n, p).real {i} ≤ Bin(n, p).real {i + 1} := fun i him ↦ by
      rw [binomial_real_singleton_le_succ_iff (lt_of_lt_of_le him hm_le) hp0]
      exact (show (i + 1 : ℝ) ≤ m by exact_mod_cast him).trans
        (Nat.floor_le (mul_nonneg (by positivity) p.2.1))
    have hdn : ∀ i, m ≤ i → i < n → Bin(n, p).real {i + 1} ≤ Bin(n, p).real {i} := by
      intro i hmi hin
      have hnot : ¬ (i + 1 : ℝ) ≤ (n + 1 : ℝ) * (p : ℝ) := by
        have hm1 : (n + 1 : ℝ) * (p : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith [show (m : ℝ) + 1 ≤ (i + 1 : ℝ) by exact_mod_cast (by omega : m + 1 ≤ i + 1)]
      rw [← binomial_real_singleton_le_succ_iff hin hp0] at hnot
      by_contra hlt; push Not at hlt; exact hnot hlt.le
    rcases le_total k m with hkm | hmk
    · have hmono : ∀ j, k ≤ j → j ≤ m → Bin(n, p).real {k} ≤ Bin(n, p).real {j} := by
        intro j hkj hjm
        induction j, hkj using Nat.le_induction with
        | base => exact le_rfl
        | succ t hkt ih => exact (ih (by omega)).trans (hup t (by omega))
      exact hmono m hkm le_rfl
    · rcases le_or_gt k n with hkn | hnk
      · have hanti : ∀ j, m ≤ j → j ≤ n → Bin(n, p).real {j} ≤ Bin(n, p).real {m} := by
          intro j hmj hjn
          induction j, hmj using Nat.le_induction with
          | base => exact le_rfl
          | succ t hmt ih => exact (hdn t hmt (by omega)).trans (ih (by omega))
        exact hanti k hmk hkn
      · rw [(binomial_pmf_eq n k p).2 hnk]; exact measureReal_nonneg

/-- At the boundary `p = 1`, `Bin(n, 1)` attains its maximum at `n`, while `⌊(n+1)·1⌋₊ = n+1`. -/
theorem binomial_real_singleton_one_mode (n : ℕ) :
    (∀ k : ℕ, Bin(n, 1).real {k} ≤ Bin(n, 1).real {n}) ∧
      ⌊(n + 1 : ℝ) * (1 : I)⌋₊ = n + 1 ∧
      Bin(n, 1).real {n + 1} = 0 ∧ Bin(n, 1).real {n} = 1 := by
  refine ⟨fun k ↦ ?_, ?_, (binomial_pmf_eq n (n + 1) 1).2 (Nat.lt_succ_self n),
    by rw [binomial_real_self]; simp⟩
  · rw [binomial_real_self]; simp [measureReal_le_one]
  · rw [show (n + 1 : ℝ) * ((1 : I) : ℝ) = ((n + 1 : ℕ) : ℝ) by simp, Nat.floor_natCast]

end Binomial

/-! ### 4. Geometric Distribution -/

section Geometric

/-- Trial-of-first-success Geometric PMF `P(Y = x) = p (1 - p) ^ (x - 1)` for `x ≥ 1`. -/
theorem geometric_trial_first_success_pmf {p : I} (hp : p ≠ 0) :
    let μ := (geometricMeasure p).map (· + 1)
    IsProbabilityMeasure μ ∧ μ.real {0} = 0 ∧
      (∀ x : ℕ, 1 ≤ x → μ.real {x} = (p : ℝ) * (1 - (p : ℝ)) ^ (x - 1)) ∧
      (∀ k : ℕ, (geometricMeasure p).real {k} = (1 - (p : ℝ)) ^ k * (p : ℝ)) := by
  intro μ
  have hm : Measurable (fun k : ℕ ↦ k + 1) := measurable_of_countable _
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨inferInstance, ?_, fun x hx ↦ ?_, fun k ↦ geometricMeasure_real_singleton hp k⟩
  · rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton 0)]
    have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {0} = ∅ := by ext k; simp
    simp [hpre]
  · rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton x)]
    have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {x} = {x - 1} := by ext k; simp; omega
    rw [hpre, ← measureReal_def, geometricMeasure_real_singleton hp (x - 1), mul_comm]

end Geometric

/-! ### 5. Poisson Distribution and Poisson Limit of Binomial -/

section Poisson

/-- Poisson PMF formula `Po(r).real {k} = exp (-r) * r ^ k / k!`. -/
theorem poisson_pmf_eq (r : ℝ≥0) (k : ℕ) :
    Po(r).real {k} = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ) :=
  poissonMeasure_real_singleton r k

/-- Poisson limit of Binomial probabilities as `n → ∞` with `n * p = λ` fixed. -/
theorem tendsto_binomial_pmf_poisson (lam : ℝ≥0) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) * ((lam : ℝ) / n) ^ k *
        (1 - (lam : ℝ) / n) ^ (n - k)) atTop (𝓝 (Po(lam).real {k})) := by
  rw [poissonMeasure_real_singleton]
  have h_exp : Tendsto (fun n : ℕ ↦ (1 - (lam : ℝ) / n) ^ n) atTop
      (𝓝 (Real.exp (-(lam : ℝ)))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-(lam : ℝ))
  have h_pow_k : Tendsto (fun n : ℕ ↦ (1 - (lam : ℝ) / n) ^ k) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow k
  have h_sub_k : Tendsto (fun n : ℕ ↦ (1 - (lam : ℝ) / n) ^ (n - k)) atTop
      (𝓝 (Real.exp (-(lam : ℝ)))) := by
    have hdiv := h_exp.div h_pow_k one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (max k (⌈(lam : ℝ)⌉₊ + 1))] with n hn
    have hkn : k ≤ n := le_trans (le_max_left _ _) hn
    have hlt : ⌈(lam : ℝ)⌉₊ < n := by have := le_trans (le_max_right _ _) hn; omega
    have hlam : (lam : ℝ) < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hlt)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hne : 1 - (lam : ℝ) / n ≠ 0 := by
      rw [ne_eq, sub_eq_zero, eq_comm, div_eq_one_iff_eq hn0.ne']; exact hlam.ne
    change (1 - (lam : ℝ) / n) ^ n / (1 - (lam : ℝ) / n) ^ k = (1 - (lam : ℝ) / n) ^ (n - k)
    rw [div_eq_iff (pow_ne_zero k hne), ← pow_add, Nat.sub_add_cancel hkn]
  have h_desc : Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
    have hprod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n)) atTop (𝓝 1) := by
      simpa using tendsto_finsetProd (Finset.range k) fun (i : ℕ) _ ↦
        (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max k 1)] with n hn
    have hkn : k ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : (n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := le_trans (le_max_right _ _) hn; omega)
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (le_trans (Finset.mem_range.mp hi).le hkn), sub_div, div_self hn0]
  have h_all : Tendsto (fun n : ℕ ↦ ((lam : ℝ) ^ k / (k.factorial : ℝ)) *
      ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (1 - (lam : ℝ) / n) ^ (n - k)) atTop
      (𝓝 (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ))) := by
    convert (tendsto_const_nhds.mul h_desc).mul h_sub_k using 2; ring
  refine h_all.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := le_trans (le_max_right _ _) hn; omega)
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch : (k.factorial : ℝ) * (n.choose k : ℝ) = (n.descFactorial k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  rw [div_pow, ← hch]; field_simp [hn0, hfact]

/-- Canonical-measure form of the Poisson limit for `Bin(n, min (λ/n) 1)`. -/
theorem tendsto_binomial_measure_poisson (lam : ℝ≥0) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        Bin(n, ⟨min ((lam : ℝ) / n) 1, le_min (div_nonneg lam.2 (Nat.cast_nonneg n))
          zero_le_one, min_le_right _ _⟩).real {k})
      atTop (𝓝 (Po(lam).real {k})) := by
  refine (tendsto_binomial_pmf_poisson lam k).congr' ?_
  filter_upwards [eventually_ge_atTop (⌈(lam : ℝ)⌉₊ + 1)] with n hn
  have hle : (lam : ℝ) / n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈(lam : ℝ)⌉₊ ≤ n))
  rw [binomial_real_singleton]; simp [min_eq_left hle]

end Poisson

/-! ### 6. Hypergeometric Distribution -/

section Hypergeometric

/-- Two-class hypergeometric PMF and probability measure property for `n₁, r ≤ n`. -/
theorem hypergeometric_twoClass_pmf {n n₁ r : ℕ} (hn₁ : n₁ ≤ n) (hr : r ≤ n) (k : ℕ) :
    IsProbabilityMeasure (hypergeometricMeasure n n₁ r) ∧
      (hypergeometricMeasure n n₁ r).real {k} =
        if k ≤ r then (n₁.choose k : ℝ) * ((n - n₁).choose (r - k) : ℝ) / (n.choose r : ℝ)
        else 0 :=
  ⟨isProbabilityMeasure_hypergeometricMeasure hn₁ hr, hypergeometricMeasure_real_singleton hn₁ k⟩

/-- Three-class multivariate hypergeometric PMF using `multivariateHypergeometricMeasure`. -/
theorem hypergeometric_threeClass_pmf {n n₁ n₂ r k₁ k₂ : ℕ} (hn : n₁ + n₂ ≤ n)
    (hr : r ≤ n) (hk : k₁ + k₂ ≤ r) :
    IsProbabilityMeasure (multivariateHypergeometricMeasure ![n₁, n₂, n - n₁ - n₂] r) ∧
      (multivariateHypergeometricMeasure ![n₁, n₂, n - n₁ - n₂] r).real
        {![k₁, k₂, r - k₁ - k₂]} =
        (n₁.choose k₁ : ℝ) * (n₂.choose k₂ : ℝ) *
          ((n - n₁ - n₂).choose (r - k₁ - k₂) : ℝ) / (n.choose r : ℝ) := by
  have hKsum : ∑ i : Fin 3, ![n₁, n₂, n - n₁ - n₂] i = n := by
    rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; omega
  have hksum : ∑ i : Fin 3, ![k₁, k₂, r - k₁ - k₂] i = r := by
    rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; omega
  refine ⟨isProbabilityMeasure_multivariateHypergeometricMeasure _ (by simp [hKsum, hr]), ?_⟩
  rw [multivariateHypergeometricMeasure_real_singleton,
    ite_eq_left_iff.mpr (fun h ↦ (h hksum).elim), hKsum, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Bridge hand probability for 5 spades, 4 hearts, 3 diamonds, and 1 club. -/
theorem bridge_hand_hypergeometric_prob :
    IsProbabilityMeasure (multivariateHypergeometricMeasure (fun _ : Fin 4 ↦ 13) 13) ∧
      (multivariateHypergeometricMeasure (fun _ : Fin 4 ↦ 13) 13).real {![5, 4, 3, 1]} =
        ((13 : ℕ).choose 5 : ℝ) * ((13 : ℕ).choose 4 : ℝ) * ((13 : ℕ).choose 3 : ℝ) *
          ((13 : ℕ).choose 1 : ℝ) / ((52 : ℕ).choose 13 : ℝ) := by
  have hKsum : (∑ _i : Fin 4, (13 : ℕ)) = 52 := by decide
  have hksum : (∑ i : Fin 4, ![5, 4, 3, 1] i) = 13 := by decide
  refine ⟨isProbabilityMeasure_multivariateHypergeometricMeasure _ (by simp [hKsum]), ?_⟩
  rw [multivariateHypergeometricMeasure_real_singleton,
    ite_eq_left_iff.mpr (fun h ↦ (h hksum).elim), hKsum]
  simp [Fin.prod_univ_four, mul_assoc]

end Hypergeometric

/-! ### 7. Pascal / Negative Binomial, Matchboxes, and Table Tennis -/

section NegativeBinomial

private lemma multichoose_natCast_eq (r y : ℕ) :
    (Ring.multichoose (r : ℝ) y : ℝ) = ((r + y - 1).choose y : ℝ) := by
  rcases r with _ | r
  · rcases y with _ | y <;> simp [Ring.multichoose_zero_succ]
  · rw [Ring.multichoose_eq,
      show ((r + 1 : ℕ) : ℝ) + (y : ℝ) - 1 = (((r + 1 + y - 1 : ℕ)) : ℝ) by
        push_cast; rw [Nat.cast_sub (by omega)]; simp, Ring.choose_natCast]

private lemma negOnePow_smul_real (y : ℕ) (a : ℝ) :
    Int.negOnePow (y : ℤ) • a = (-1 : ℝ) ^ y * a := by
  by_cases hy : Even y
  · have hzi : Even (y : ℤ) := Int.even_iff.mpr (by obtain ⟨k, rfl⟩ := hy; omega)
    rw [Int.negOnePow_even _ hzi, hy.neg_one_pow, one_smul, one_mul]
  · have hodd : Odd y := Nat.not_even_iff_odd.mp hy
    have hzi : Odd (y : ℤ) := Int.odd_iff.mpr (by obtain ⟨k, rfl⟩ := hodd; omega)
    rw [Int.negOnePow_odd _ hzi, hodd.neg_one_pow]
    simp [Units.smul_def]

/-- Failure-count negative binomial PMF in both `\binom{r+y-1}{y}` and `\binom{-r}{y}` forms. -/
theorem negativeBinomial_failures_pmf {r : ℕ} (_hr : 1 ≤ r) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (y : ℕ) :
    (negativeBinomialMeasure (r : ℝ) p).real {y} =
        ((r + y - 1).choose y : ℝ) * p ^ r * (1 - p) ^ y ∧
      (negativeBinomialMeasure (r : ℝ) p).real {y} =
        Ring.choose (-(r : ℝ)) y * p ^ r * (p - 1) ^ y := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (negativeBinomialMeasure (r : ℝ) p).real {y} =
      ((r + y - 1).choose y : ℝ) * p ^ r * (1 - p) ^ y := by
    rw [negativeBinomialMeasure_real_singleton hr0 hp0 hp1 y,
      negativeBinomialWeightReal_eq_coeff hr0, multichoose_natCast_eq,
      show p.rpow (r : ℝ) = p ^ (r : ℝ) from rfl, Real.rpow_natCast]
  have h2 : Ring.choose (-(r : ℝ)) y * p ^ r * (p - 1) ^ y =
      ((r + y - 1).choose y : ℝ) * p ^ r * (1 - p) ^ y := by
    rw [Ring.choose_neg', negOnePow_smul_real, multichoose_natCast_eq,
      mul_assoc ((-1 : ℝ) ^ y), mul_comm ((-1 : ℝ) ^ y), mul_assoc, mul_assoc, ← mul_pow]
    ring_nf
  exact ⟨h1, h1.trans h2.symm⟩

/-- Trial-number Pascal PMF for the `r`-th success (`r ≥ 1`). -/
theorem pascal_trial_pmf {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let μ := (negativeBinomialMeasure (r : ℝ) p).map (· + r)
    IsProbabilityMeasure μ ∧ (∀ x < r, μ.real {x} = 0) ∧ (∀ x : ℕ, r ≤ x →
      μ.real {x} = ((x - 1).choose (r - 1) : ℝ) * p ^ r * (1 - p) ^ (x - r)) := by
  intro μ
  have : IsProbabilityMeasure (negativeBinomialMeasure (r : ℝ) p) :=
    isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg r) hp0 hp1
  have hm : Measurable (fun y : ℕ ↦ y + r) := measurable_of_countable _
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr ‹_›
  refine ⟨inferInstance, fun x hxr ↦ ?_, fun x hrx ↦ ?_⟩
  · rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton x)]
    have hpre : (fun y : ℕ ↦ y + r) ⁻¹' {x} = ∅ := by ext y; simp; omega
    simp [hpre]
  · rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton x)]
    have hpre : (fun y : ℕ ↦ y + r) ⁻¹' {x} = {x - r} := by ext y; simp; omega
    rw [hpre, ← measureReal_def, (negativeBinomial_failures_pmf hr hp0 hp1 (x - r)).1,
      show r + (x - r) - 1 = x - 1 by omega, ← Nat.choose_symm (by omega : x - r ≤ x - 1),
      show x - 1 - (x - r) = r - 1 by omega]

/-- Erratum: the source formula `\binom{x}{r-1} p (1-p)^{x-r}` disagrees with the true Pascal
PMF `\binom{x-1}{r-1} p^r (1-p)^{x-r}` (e.g. `1/4 ≠ 1` at `r = 2, p = 1/2, x = 2`, and
`p^r ≠ r * p` for every `r ≥ 2`, `p ∈ (0, 1)` at `x = r`). -/
theorem pascal_pmf_formula_erratum :
    let μ2 := (negativeBinomialMeasure (2 : ℝ) (1 / 2)).map (· + 2)
    (μ2.real {2} = 1 / 4 ∧ ((2 : ℕ).choose 1 : ℝ) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ 0 = 1 ∧
      μ2.real {2} ≠ ((2 : ℕ).choose 1 : ℝ) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ 0) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ p : ℝ, 0 < p → p < 1 →
      ((negativeBinomialMeasure (r : ℝ) p).map (· + r)).real {r} ≠
        (r.choose (r - 1) : ℝ) * p * (1 - p) ^ (r - r)) := by
  refine ⟨?_, fun r hr p hp0 hp1 ↦ ?_⟩
  · have htrue := (pascal_trial_pmf (r := 2) (by omega) (p := 1 / 2)
      (by norm_num) (by norm_num)).2.2 2 le_rfl
    norm_num at htrue ⊢; exact ⟨htrue, by linarith⟩
  · have htrue := (pascal_trial_pmf (by omega : 1 ≤ r) hp0 hp1.le).2.2 r le_rfl
    rw [htrue, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
      show r.choose (r - 1) = r by
        simpa [show r - 1 + 1 = r by omega] using Nat.choose_succ_self_right (r - 1)]
    intro heq
    have hlt : p ^ r < p := by
      have : p ^ r ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1.le hr
      nlinarith [mul_lt_mul_of_pos_left hp1 hp0, show p ^ 2 = p * p by ring]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith

/-- Negative binomial power series expansion for `(1 + t) ^ (-r)` on `|t| < 1`. -/
theorem negBinomial_power_series (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose (-(r : ℝ)) k * t ^ k) ((1 + t) ^ (-(r : ℝ))) ∧
      HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ((r + k - 1).choose k : ℝ) * t ^ k)
        ((1 + t) ^ (-(r : ℝ))) := by
  have htau := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (r : ℝ)) (x := -t)
    (by simpa [abs_neg] using ht)
  rw [sub_neg_eq_add, one_div, ← Real.rpow_neg (by linarith [abs_lt.mp ht])] at htau
  have h1 : (fun k : ℕ ↦ Ring.multichoose (r : ℝ) k * (-t) ^ k) =
      fun k : ℕ ↦ Ring.choose (-(r : ℝ)) k * t ^ k := by
    ext k; rw [Ring.choose_neg', negOnePow_smul_real, neg_pow]; ring
  have h2 : (fun k : ℕ ↦ Ring.multichoose (r : ℝ) k * (-t) ^ k) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k * ((r + k - 1).choose k : ℝ) * t ^ k := by
    ext k; rw [multichoose_natCast_eq, neg_pow]; ring
  exact ⟨h1 ▸ htau, h2 ▸ htau⟩

private lemma sum_banach_terms (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((N + k).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + k) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    let a : ℕ → ℕ → ℝ := fun n k ↦ ((n + k).choose n : ℝ) * (1 / 2 : ℝ) ^ (n + k)
    change ∑ k ∈ Finset.range (N + 2), a (N + 1) k = 1
    have hpas : ∀ j : ℕ, a (N + 1) (j + 1) =
        (1 / 2 : ℝ) * (((N + 1 + j).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1 + j)) +
          (1 / 2 : ℝ) * a (N + 1) j := fun j ↦ by
      simp only [a]
      have hch : ((N + 1 + (j + 1)).choose (N + 1) : ℝ) =
          ((N + 1 + j).choose N : ℝ) + ((N + 1 + j).choose (N + 1) : ℝ) := by
        exact_mod_cast (by
          rw [show N + 1 + (j + 1) = (N + 1 + j) + 1 by omega]
          exact Nat.choose_succ_succ (N + 1 + j) N)
      rw [hch, show N + 1 + (j + 1) = (N + 1 + j) + 1 by omega, pow_succ]; ring
    have hdiag : a (N + 1) (N + 1) = ((N + 1 + N).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1 + N) := by
      simp only [a]
      have hch : (N + 1 + (N + 1)).choose (N + 1) = 2 * (N + 1 + N).choose N := by
        rw [show N + 1 + (N + 1) = (N + 1 + N) + 1 by omega, Nat.choose_succ_succ,
          show N + 1 + N = N + (N + 1) by omega, Nat.choose_symm_add]; ring
      rw [hch, Nat.cast_mul, Nat.cast_ofNat, show N + 1 + (N + 1) = (N + 1 + N) + 1 by omega,
        pow_succ]; ring
    have hs1 := Finset.sum_range_succ' (a (N + 1)) (N + 1)
    have hs2 := Finset.sum_range_succ (a (N + 1)) (N + 1)
    have hsp : ∑ j ∈ Finset.range (N + 1), a (N + 1) (j + 1) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N + 1),
            (((N + 1 + j).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1 + j)) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (N + 1), a (N + 1) j := by
      simp_rw [hpas, Finset.sum_add_distrib, Finset.mul_sum]
    have ha0 : 2 * a (N + 1) 0 = (1 / 2 : ℝ) ^ N := by
      simp only [a, add_zero, Nat.choose_self, Nat.cast_one, one_mul, pow_succ]; ring
    have hshift := Finset.sum_range_succ (fun j ↦ ((N + 1 + j).choose N : ℝ) *
      (1 / 2 : ℝ) ^ (N + 1 + j)) N
    have hcomb : ∑ k ∈ Finset.range (N + 1), a N k =
        (∑ j ∈ Finset.range N, ((N + 1 + j).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1 + j)) +
          (1 / 2 : ℝ) ^ N := by
      rw [Finset.sum_range_succ']; simp only [a, add_zero, Nat.choose_self, Nat.cast_one, one_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [show N + (j + 1) = N + 1 + j by omega]
    linarith [hs1, hs2, hsp, ha0, hdiag, hshift, hcomb, ih]

/-- Banach's matchbox problem: probability for left box empty first, probability `u_r` that either
box is first found empty with `r` matches left in the other, and `∑_{r=0}^N u_r = 1`. -/
theorem banach_matchbox (N : ℕ) :
    (∀ r ≤ N, (negativeBinomialMeasure (N + 1 : ℝ) (1 / 2)).real {N - r} =
        ((2 * N - r).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N - r)) ∧
      (∀ r ≤ N, 2 * (negativeBinomialMeasure (N + 1 : ℝ) (1 / 2)).real {N - r} =
        ((2 * N - r).choose N : ℝ) * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (N - r)) ∧
      (∑ r ∈ Finset.Iic N, ((2 * N - r).choose N : ℝ) * (1 / 2 : ℝ) ^ N *
        (1 / 2 : ℝ) ^ (N - r)) = 1 := by
  have hleft : ∀ r ≤ N, (negativeBinomialMeasure (N + 1 : ℝ) (1 / 2)).real {N - r} =
      ((2 * N - r).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N - r) := by
    intro r hr
    have hnb := (negativeBinomial_failures_pmf (r := N + 1) (by omega) (p := 1 / 2)
      (by norm_num) (by norm_num) (N - r)).1
    push_cast at hnb
    rw [hnb, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      show N + 1 + (N - r) - 1 = 2 * N - r by omega,
      ← Nat.choose_symm (by omega : N ≤ 2 * N - r), show 2 * N - r - N = N - r by omega]
  refine ⟨hleft, fun r hr ↦ by rw [hleft r hr, pow_succ]; ring, ?_⟩
  have hbij : ∑ r ∈ Finset.Iic N, ((2 * N - r).choose N : ℝ) * (1 / 2 : ℝ) ^ N *
      (1 / 2 : ℝ) ^ (N - r) =
      ∑ k ∈ Finset.range (N + 1), ((N + k).choose N : ℝ) * (1 / 2 : ℝ) ^ (N + k) := by
    refine Finset.sum_bij (fun r _ ↦ N - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Iic, Finset.mem_range] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Iic] at hr₁ hr₂; omega
    · intro k hk; refine ⟨N - k, ?_, ?_⟩ <;> simp only [Finset.mem_range, Finset.mem_Iic] at hk ⊢
        <;> omega
    · intro r hr; simp only [Finset.mem_Iic] at hr
      rw [show 2 * N - r = N + (N - r) by omega, mul_assoc, ← pow_add]
  rw [hbij, sum_banach_terms]

/-- Table tennis problem: probability `a_r` of winning at trial `4ν + 1 - r` (`r ≤ 2ν`). -/
theorem tableTennis_win_prob (ν : ℕ) {r : ℕ} (hr : r ≤ 2 * ν) {p : I} (hp : 0 < (p : ℝ)) :
    (negativeBinomialMeasure (2 * ν + 1 : ℝ) p).real {2 * ν - r} =
        ((4 * ν - r).choose (2 * ν) : ℝ) * (p : ℝ) ^ (2 * ν + 1) *
          (1 - (p : ℝ)) ^ (2 * ν - r) ∧
      Bin(4 * ν - r, p).real {2 * ν} * (p : ℝ) =
        ((4 * ν - r).choose (2 * ν) : ℝ) * (p : ℝ) ^ (2 * ν + 1) *
          (1 - (p : ℝ)) ^ (2 * ν - r) := by
  have hnb := (negativeBinomial_failures_pmf (r := 2 * ν + 1) (by omega) hp p.2.2 (2 * ν - r)).1
  push_cast at hnb
  rw [show 2 * ν + 1 + (2 * ν - r) - 1 = 4 * ν - r by omega,
    ← Nat.choose_symm (by omega : 2 * ν - r ≤ 4 * ν - r),
    show 4 * ν - r - (2 * ν - r) = 2 * ν by omega] at hnb
  refine ⟨hnb, ?_⟩
  rw [binomial_real_singleton, show 4 * ν - r - 2 * ν = 2 * ν - r by omega, pow_succ]; ring

end NegativeBinomial

/-! ### 8. Multinomial and Discrete Uniform Distributions -/

section MultinomialAndUniform

/-- Multinomial PMF formula for `multinomialMeasure n p`. -/
theorem multinomial_pmf_eq {ι : Type*} [Fintype ι] (n : ℕ)
    (p : StdSimplex NNReal ι) (k : ι → ℕ) :
    (multinomialMeasure n p).real {k} =
      if ∑ i, k i = n then
        ((n.factorial : ℝ) / (∏ i, ((k i).factorial : ℝ))) * (∏ i, (p.weights i : ℝ) ^ k i)
      else 0 :=
  multinomialMeasure_real_singleton n p k

/-- When `r = 2`, the multinomial distribution reduces to the binomial distribution. -/
theorem multinomial_fin_two_eq_binomial (n : ℕ) (p : StdSimplex NNReal (Fin 2)) :
    (multinomialMeasure n p).map (fun k ↦ k 0) = Bin(n, p.multinomialCellProbability 0) ∧
      ∀ k₀ k₁ : ℕ, k₀ + k₁ = n →
        (multinomialMeasure n p).real {![k₀, k₁]} =
            Bin(n, p.multinomialCellProbability 0).real {k₀} ∧
          (multinomialMeasure n p).real {![k₀, k₁]} =
            (n.choose k₀ : ℝ) * (p.weights 0 : ℝ) ^ k₀ * (1 - (p.weights 0 : ℝ)) ^ k₁ := by
  refine ⟨map_eval_multinomialMeasure n p 0, fun k₀ k₁ hk ↦ ?_⟩
  have hsum : ∑ i : Fin 2, ![k₀, k₁] i = n := by simpa [Fin.sum_univ_two] using hk
  have hp1 : (p.weights 1 : ℝ) = 1 - (p.weights 0 : ℝ) := by
    have hs : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) = 1 := by exact_mod_cast p.total_fin_two
    linarith
  have hform : (multinomialMeasure n p).real {![k₀, k₁]} =
      (n.choose k₀ : ℝ) * (p.weights 0 : ℝ) ^ k₀ * (1 - (p.weights 0 : ℝ)) ^ k₁ := by
    rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr (fun h ↦ (h hsum).elim),
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hch : (n.factorial : ℝ) / ((k₀.factorial : ℝ) * (k₁.factorial : ℝ)) =
        (n.choose k₀ : ℝ) := by
      have hnat : n.choose k₀ * (k₀.factorial * k₁.factorial) = n.factorial := by
        rw [← mul_assoc]
        simpa [show n - k₀ = k₁ by omega] using Nat.choose_mul_factorial_mul_factorial
          (by omega : k₀ ≤ n)
      rw [div_eq_iff (by positivity)]; exact_mod_cast hnat.symm
    rw [hch, hp1]; ring
  exact ⟨by rw [hform, binomial_real_singleton, StdSimplex.coe_multinomialCellProbability,
    show n - k₀ = k₁ by omega], hform⟩

/-- Twelve-dice example: each of the 6 faces occurring twice has probability `1925 / 559872`. -/
theorem twelveDice_twoEach_multinomial :
    let unif6 : StdSimplex NNReal (Fin 6) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 6 : NNReal)),
        Finsupp.le_def.mpr (fun _ ↦ by simp), by simp [Finsupp.sum_fintype]⟩
    (multinomialMeasure 12 unif6).real {fun _ ↦ 2} =
        (Nat.factorial 12 : ℝ) / (2 ^ 6 : ℝ) * (1 / 6 : ℝ) ^ 12 ∧
      (multinomialMeasure 12 unif6).real {fun _ ↦ 2} = 1925 / 559872 ∧
      (multinomialMeasure 12 unif6).real {fun _ ↦ 2} ∈
        Set.Ioo (34 / 10000 : ℝ) (35 / 10000 : ℝ) := by
  intro unif6
  have hsum : (∑ _i : Fin 6, (2 : ℕ)) = 12 := by decide
  have hw : ∀ i : Fin 6, (unif6.weights i : ℝ) = 1 / 6 := fun i ↦ by simp [unif6]
  have hval : (multinomialMeasure 12 unif6).real {fun _ ↦ 2} =
      (Nat.factorial 12 : ℝ) / (2 ^ 6 : ℝ) * (1 / 6 : ℝ) ^ 12 := by
    rw [multinomialMeasure_real_singleton, ite_eq_left_iff.mpr (fun h ↦ (h hsum).elim)]
    simp_rw [hw, Nat.factorial_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hnum : (Nat.factorial 12 : ℝ) / (2 ^ 6 : ℝ) * (1 / 6 : ℝ) ^ 12 = 1925 / 559872 := by
    norm_num [Nat.factorial_succ, Nat.factorial_zero]
  refine ⟨hval, hval.trans hnum, ?_⟩
  rw [hval, hnum, Set.mem_Ioo]; constructor <;> norm_num

/-- Discrete uniform distribution on `{a, a + 1, …, b}` for `a ≤ b : ℤ`. -/
theorem discreteUniform_Icc_pmf {a b : ℤ} (hab : a ≤ b) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc a b)) ∧
      ∀ x : ℤ, (Measure.uniformOfFinset (Finset.Icc a b)).real {x} =
        if x ∈ Finset.Icc a b then (1 : ℝ) / ((b : ℝ) - (a : ℝ) + 1) else 0 := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.Icc a b)) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
      (Finset.nonempty_Icc.mpr hab)
  refine ⟨inferInstance, fun x ↦ ?_⟩
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton]
  have hcard : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hcast : ((b + 1 - a).toNat : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ b + 1 - a)
    rw [hcast]; push_cast; ring
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, one_div]
  · simp

end MultinomialAndUniform

/-! ### 9. Derived Distributions of Discrete Random Variables -/

section DerivedDistributions

/-- General derived PMF formula `p_{g(X)}(y) = ∑_{x : g x = y} p_X(x)` on countable support. -/
theorem derivedPMF_countable_eq_tsum {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] {X : Ω → α}
    (hX : AEMeasurable X P) {g : α → β} (hg : Measurable g) {S : Set α} (hS : S.Countable)
    (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) (y : β) :
    (P.map (g ∘ X)).real {y} = ∑' x : S, (if g x.1 = y then (P.map X).real {x.1} else 0) := by
  have hpre : (P.map (g ∘ X)).real {y} = (P.map X).real (g ⁻¹' {y}) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hX) (measurableSet_singleton y),
      Measure.map_apply_of_aemeasurable hX (hg (measurableSet_singleton y))]; rfl
  rw [hpre, (discretePMF_measureReal_eq_tsum hX hS hsupp (g ⁻¹' {y})).2]
  have hts : (∑' x : S, if g x.1 = y then (P.map X).real {x.1} else 0) =
      ∑' x : ↥{x : S | g x.1 = y}, (P.map X).real {x.1.1} := by
    rw [tsum_subtype {x : S | g x.1 = y} (fun x : S ↦ (P.map X).real {x.1})]
    congr 1; ext x; by_cases hx : g x.1 = y <;> simp [Set.indicator, hx]
  rw [hts]
  let e : ↥{x : S | g x.1 = y} ≃ ↥(S ∩ g ⁻¹' {y}) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Equiv.tsum_eq e (fun x : ↥(S ∩ g ⁻¹' {y}) ↦ (P.map X).real {x.1})).symm

/-- Finite-support derived PMF formula `p_{g(X)}(y) = ∑_{x ∈ S, g x = y} p_X(x)`. -/
theorem derivedPMF_finset_eq_sum {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] {X : Ω → α} (hX : AEMeasurable X P)
    {g : α → β} (hg : Measurable g) (S : Finset α) (hsupp : ∀ᵐ ω ∂P, X ω ∈ (S : Set α))
    (y : β) [DecidableEq β] :
    (P.map (g ∘ X)).real {y} = ∑ x ∈ S with g x = y, (P.map X).real {x} := by
  rw [derivedPMF_countable_eq_tsum hX hg S.countable_toSet hsupp y, tsum_fintype]
  have hsum := Finset.sum_coe_sort S (fun x ↦ if g x = y then (P.map X).real {x} else 0)
  convert hsum.trans (Finset.sum_filter _ _).symm

/-- Derived distribution of a 6-sided die mapped via `{1,2} ↦ 0`, `{3,4} ↦ 1`, `{5,6} ↦ 2`
(`DDDRV-01.png`). -/
theorem die_sixToThree_derived_pmf :
    let P := Measure.uniformOfFinset (Finset.Icc (1 : ℕ) 6)
    let g : ℕ → ℕ := fun k ↦ (k - 1) / 2
    (P.map g).real {0} = 1 / 3 ∧ (P.map g).real {1} = 1 / 3 ∧ (P.map g).real {2} = 1 / 3 ∧
      (∀ y ∉ ({0, 1, 2} : Finset ℕ), (P.map g).real {y} = 0) := by
  intro P g
  have h1 : ∀ y : ℕ, (P.map g).real {y} =
      (((Finset.Icc (1 : ℕ) 6).filter fun k ↦ g k = y).card : ℝ) / 6 := fun y ↦ by
    rw [uniformFinset_map_real_singleton, show (Finset.Icc (1 : ℕ) 6).card = 6 by decide]; norm_num
  refine ⟨?_, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [h1, show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ g k = 0).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ g k = 1).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (1 : ℕ) 6).filter fun k ↦ g k = 2).card = 2 by decide]; norm_num
  · rw [h1, show (Finset.Icc (1 : ℕ) 6).filter (fun k ↦ g k = y) = ∅ by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and,
        g]; rintro ⟨_, _⟩ heq; interval_cases k <;> simp_all]
    simp

/-- Derived distribution of `Y = 2X - 1` when `X ~ Ber(p)`. -/
theorem bernoulli_affine_derived_pmf (p : I) :
    Ber((1 : ℝ), 0, p).map (fun x : ℝ ↦ 2 * x - 1) = Ber((1 : ℝ), -1, p) ∧
      (Ber((1 : ℝ), 0, p).map (fun x : ℝ ↦ 2 * x - 1)).real {-1} = 1 - (p : ℝ) ∧
      (Ber((1 : ℝ), 0, p).map (fun x : ℝ ↦ 2 * x - 1)).real {1} = (p : ℝ) := by
  have hmap : Ber((1 : ℝ), 0, p).map (fun x : ℝ ↦ 2 * x - 1) = Ber((1 : ℝ), -1, p) := by
    rw [map_bernoulliMeasure]; norm_num
  refine ⟨hmap, ?_, ?_⟩
  · rw [hmap]; exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton (-1))
      (by norm_num) (mem_singleton (-1))
  · rw [hmap]; exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
      (mem_singleton 1) (by norm_num)

/-- Derived distribution of `Y = |X|` for `X ~ Unif([-4, 4] ∩ ℤ)`. -/
theorem uniform_Icc_neg4_4_abs_derived_pmf :
    let P := Measure.uniformOfFinset (Finset.Icc (-4 : ℤ) 4)
    let Y : ℤ → ℤ := fun x ↦ |x|
    (P.map Y).real {0} = 1 / 9 ∧
      (∀ y ∈ ({1, 2, 3, 4} : Finset ℤ), (P.map Y).real {y} = 2 / 9) ∧
      (∀ y ∉ Finset.Icc (0 : ℤ) 4, (P.map Y).real {y} = 0) := by
  intro P Y
  have h1 : ∀ y : ℤ, (P.map Y).real {y} =
      (((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = y).card : ℝ) / 9 := fun y ↦ by
    rw [uniformFinset_map_real_singleton, show (Finset.Icc (-4 : ℤ) 4).card = 9 by decide]; norm_num
  refine ⟨?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [h1, show ((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = 0).card = 1 by decide]; norm_num
  · rw [h1]; fin_cases hy <;> first
      | (rw [show ((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = 1).card = 2 by decide]; norm_num)
      | (rw [show ((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = 2).card = 2 by decide]; norm_num)
      | (rw [show ((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = 3).card = 2 by decide]; norm_num)
      | (rw [show ((Finset.Icc (-4 : ℤ) 4).filter fun x ↦ Y x = 4).card = 2 by decide]; norm_num)
  · rw [h1, show (Finset.Icc (-4 : ℤ) 4).filter (fun x ↦ Y x = y) = ∅ by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and,
        Y]; intro hx heq; subst heq; exact hy (Finset.mem_Icc.mpr ⟨abs_nonneg x, abs_le.mpr hx⟩)]
    simp

/-- Derived distribution and expectation `E[Y] = 7 / 3` of `Y = |X|` for `X ~ Unif([-3, 5] ∩ ℤ)`. -/
theorem uniform_Icc_neg3_5_abs_derived_pmf_and_expectation :
    let P := Measure.uniformOfFinset (Finset.Icc (-3 : ℤ) 5)
    let Y : ℤ → ℤ := fun x ↦ |x|
    (P.map Y).real {0} = 1 / 9 ∧ (P.map Y).real {1} = 2 / 9 ∧
      (P.map Y).real {2} = 2 / 9 ∧ (P.map Y).real {3} = 2 / 9 ∧
      (P.map Y).real {4} = 1 / 9 ∧ (P.map Y).real {5} = 1 / 9 ∧
      (∀ y ∉ Finset.Icc (0 : ℤ) 5, (P.map Y).real {y} = 0) ∧
      (∫ x, ((|x| : ℤ) : ℝ) ∂P) = 7 / 3 ∧ (∫ y, (y : ℝ) ∂P.map Y) = 7 / 3 := by
  intro P Y
  have h1 : ∀ y : ℤ, (P.map Y).real {y} =
      (((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = y).card : ℝ) / 9 := fun y ↦ by
    rw [uniformFinset_map_real_singleton, show (Finset.Icc (-3 : ℤ) 5).card = 9 by decide]; norm_num
  have hint : (∫ x, ((|x| : ℤ) : ℝ) ∂P) = 7 / 3 := by
    rw [show P = uniformOn (Finset.Icc (-3 : ℤ) 5 : Set ℤ) from
      (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm, Finset.integral_uniformOn_finset,
      show (Finset.Icc (-3 : ℤ) 5).card = 9 by decide,
      show (∑ x ∈ Finset.Icc (-3 : ℤ) 5, ((|x| : ℤ) : ℝ)) = 21 from by
        exact_mod_cast (by decide : (∑ x ∈ Finset.Icc (-3 : ℤ) 5, |x|) = 21), smul_eq_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun y hy ↦ ?_, hint, by
    rwa [integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]⟩
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 0).card = 1 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 1).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 2).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 3).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 4).card = 1 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-3 : ℤ) 5).filter fun x ↦ Y x = 5).card = 1 by decide]; norm_num
  · rw [h1, show (Finset.Icc (-3 : ℤ) 5).filter (fun x ↦ Y x = y) = ∅ by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and,
        Y]; intro hx heq; subst heq
      exact hy (Finset.mem_Icc.mpr ⟨abs_nonneg x, abs_le.mpr ⟨by omega, by omega⟩⟩)]
    simp

/-- Derived distribution of `Y = X ^ 2` for `X ~ Unif([-2, 2] ∩ ℤ)`. -/
theorem uniform_Icc_neg2_2_sq_derived_pmf :
    let P := Measure.uniformOfFinset (Finset.Icc (-2 : ℤ) 2)
    let Y : ℤ → ℤ := fun x ↦ x ^ 2
    (P.map Y).real {0} = 1 / 5 ∧ (P.map Y).real {1} = 2 / 5 ∧ (P.map Y).real {4} = 2 / 5 ∧
      (∀ y ∉ ({0, 1, 4} : Finset ℤ), (P.map Y).real {y} = 0) := by
  intro P Y
  have h1 : ∀ y : ℤ, (P.map Y).real {y} =
      (((Finset.Icc (-2 : ℤ) 2).filter fun x ↦ Y x = y).card : ℝ) / 5 := fun y ↦ by
    rw [uniformFinset_map_real_singleton, show (Finset.Icc (-2 : ℤ) 2).card = 5 by decide]; norm_num
  refine ⟨?_, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [h1, show ((Finset.Icc (-2 : ℤ) 2).filter fun x ↦ Y x = 0).card = 1 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-2 : ℤ) 2).filter fun x ↦ Y x = 1).card = 2 by decide]; norm_num
  · rw [h1, show ((Finset.Icc (-2 : ℤ) 2).filter fun x ↦ Y x = 4).card = 2 by decide]; norm_num
  · rw [h1, show (Finset.Icc (-2 : ℤ) 2).filter (fun x ↦ Y x = y) = ∅ by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and,
        Y]; rintro ⟨_, _⟩ heq; interval_cases x <;> simp_all]
    simp

/-- Parity distribution of a Poisson random variable: `P(X even) = (1 + exp(-2λ)) / 2` and
`P(X odd) = (1 - exp(-2λ)) / 2`. -/
theorem poisson_parity_pmf (lam : ℝ≥0) :
    let g : ℕ → ℤ := fun k ↦ if Even k then 1 else -1
    Po(lam).real {k | Even k} = (1 + Real.exp (-2 * (lam : ℝ))) / 2 ∧
      Po(lam).real {k | Odd k} = (1 - Real.exp (-2 * (lam : ℝ))) / 2 ∧
      (Po(lam).map g).real {1} = (1 + Real.exp (-2 * (lam : ℝ))) / 2 ∧
      (Po(lam).map g).real {-1} = (1 - Real.exp (-2 * (lam : ℝ))) / 2 := by
  intro g; classical
  have h1 := TauCeti.Probability.hasSum_pow_poissonMeasure lam 1
  have hm1 := TauCeti.Probability.hasSum_pow_poissonMeasure lam (-1)
  simp only [one_pow, mul_one, sub_self, zero_mul, Real.exp_zero] at h1
  rw [show ((-1 : ℝ) - 1) * (lam : ℝ) = -2 * (lam : ℝ) by ring] at hm1
  have h_even_sum : HasSum (fun k : ℕ ↦ if Even k then Po(lam).real {k} else 0)
      ((1 + Real.exp (-2 * (lam : ℝ))) / 2) := by
    refine ((h1.add hm1).div_const 2).congr_fun fun k ↦ ?_
    rw [poissonMeasure_real_singleton]
    by_cases hk : Even k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), hk.neg_one_pow]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring
  have h_odd_sum : HasSum (fun k : ℕ ↦ if Odd k then Po(lam).real {k} else 0)
      ((1 - Real.exp (-2 * (lam : ℝ))) / 2) := by
    refine ((h1.sub hm1).div_const 2).congr_fun fun k ↦ ?_
    rw [poissonMeasure_real_singleton]
    by_cases hk : Odd k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), hk.neg_one_pow]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim),
        (Nat.not_odd_iff_even.mp hk).neg_one_pow]; ring
  have h_eval : ∀ S : Set ℕ,
      Po(lam).real S = ∑' k : ℕ, if k ∈ S then Po(lam).real {k} else 0 := fun S ↦ by
    have hpre := tsum_measure_preimage_singleton (μ := Po(lam)) (f := id)
      (Set.to_countable S) (fun y _ ↦ measurableSet_singleton y)
    simp only [preimage_id] at hpre
    have hfin := ENNReal.hasSum_toReal (f := fun k : S ↦ Po(lam) {k.1})
      (by rw [hpre]; exact measure_ne_top _ _)
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), hpre, ← measureReal_def] at hfin
    rw [show Po(lam).real S = ∑' k : S, Po(lam).real {k.1} by
      simpa [measureReal_def] using hfin.tsum_eq.symm]
    rw [tsum_subtype S (fun k : ℕ ↦ Po(lam).real {k})]
    simp_rw [Set.indicator_apply]
  have heven : Po(lam).real {k | Even k} = (1 + Real.exp (-2 * (lam : ℝ))) / 2 := by
    rw [h_eval {k | Even k}, ← h_even_sum.tsum_eq]; congr 1; ext k; simp
  have hodd : Po(lam).real {k | Odd k} = (1 - Real.exp (-2 * (lam : ℝ))) / 2 := by
    rw [h_eval {k | Odd k}, ← h_odd_sum.tsum_eq]; congr 1; ext k; simp
  have hm : Measurable g := measurable_of_countable _
  have hmap1 : (Po(lam).map g).real {1} = Po(lam).real {k | Even k} := by
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton 1), ← measureReal_def]
    congr 1; ext k; simp [g]
  have hmapm1 : (Po(lam).map g).real {-1} = Po(lam).real {k | Odd k} := by
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton (-1)), ← measureReal_def]
    congr 1; ext k; simp [g, Nat.not_even_iff_odd]
  exact ⟨heven, hodd, hmap1.trans heven, hmapm1.trans hodd⟩

/-- Erratum: the source formula `(1 + exp (2λ)) / 2` exceeds `1` for every `λ > 0` and hence
cannot equal `P(X is even)`. -/
theorem poisson_parity_even_erratum {lam : ℝ≥0} (hlam : 0 < lam) :
    let g : ℕ → ℤ := fun k ↦ if Even k then 1 else -1
    1 < (1 + Real.exp (2 * (lam : ℝ))) / 2 ∧
      Po(lam).real {k | Even k} ≠ (1 + Real.exp (2 * (lam : ℝ))) / 2 ∧
      (Po(lam).map g).real {1} ≠ (1 + Real.exp (2 * (lam : ℝ))) / 2 := by
  intro g
  have hgt : 1 < (1 + Real.exp (2 * (lam : ℝ))) / 2 := by
    linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 2 * (lam : ℝ))]
  have hle1 : Po(lam).real {k | Even k} ≤ 1 := measureReal_le_one
  have : IsProbabilityMeasure (Po(lam).map g) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable g).aemeasurable).mpr
      inferInstance
  have hle2 : (Po(lam).map g).real {1} ≤ 1 := measureReal_le_one
  exact ⟨hgt, fun h ↦ by linarith, fun h ↦ by linarith⟩

end DerivedDistributions

end Papers.arxiv_2401_08622
