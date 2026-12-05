module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2403_19867.Defs
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Bernoulli Sampling Bounds

This module formalizes the probabilistic foundations of "Constructing Decision Trees from Data
Streams" (`arXiv:2403.19867`):

- **Theorem `thm:chernoff`** (`main.tex:931–940`): Multiplicative lower and upper Chernoff bounds
  for `Binomial(Q, p)` (`binomial_chernoff_lower`, `binomial_chernoff_upper`), proved directly via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` and
  `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`.
- **Theorem `thm:sampling`** (`main.tex:303–309`, proof `main.tex:944–969`): Independent Bernoulli
  range-count estimation (`sampling_range_estimation`, `sampling_range_estimation_clamped`,
  `sampling_total_count_bound`).
- **Theorem `thm:hoeffding`** (`main.tex:692–698`): Compiling counterexample
  (`hoeffding_without_factor_two_false`) demonstrating that the literal two-sided inequality
  omits the factor `2` in front of the exponential, together with the standard sharp two-sided
  Hoeffding inequality (`hoeffding_two_sided`) proved via Mathlib's sub-Gaussian MGF API.
- **Chernoff additive-error sampling** (`sampling_additive_chernoff`): Tight variance-aware
  additive concentration for Bernoulli sampling with `p = min 1 (C log N / (ε² m))`.
- **Symmetric Binomial difference anti-concentration** (`symmBinomDiff_ge_prob_lower_bound`):
  Fourth-moment Paley–Zygmund lower bound used to refute the `p = C log N / (ε m)` sampling regime
  in Algorithm 4 (`alg:classifcation-additive`).
-/

public section

namespace Papers.arxiv_2403_19867

open Finset MeasureTheory ProbabilityTheory Cslib.Probability.PMF
open scoped unitInterval NNReal ENNReal BigOperators

/-! ### Independent Bernoulli sampling model -/

/-- Product distribution of `m` independent `Bernoulli(p)` sampling indicators (`p ∈ [0, 1]`). -/
noncomputable def bernoulliSamplePMF (m : ℕ) (p : I) : PMF (Fin m → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin m => coin p

/-- Number of sampled indices belonging to `s : Finset (Fin m)`. -/
def sampleCount {m : ℕ} (s : Finset (Fin m)) (ω : Fin m → Bool) : ℕ :=
  #{i ∈ s | ω i = true}

/-- Number of sampled observations falling in the closed interval `[a, b]`
(`k_{[a, b]}`, `main.tex:304`). -/
def sampledRangeCount {m : ℕ} (x : Fin m → ℕ) (a b : ℕ) (ω : Fin m → Bool) : ℕ :=
  sampleCount (Finset.univ.filter fun i : Fin m => a ≤ x i ∧ x i ≤ b) ω

/-- Total number of sampled observations across the stream. -/
def totalSampled {m : ℕ} (ω : Fin m → Bool) : ℕ :=
  sampleCount Finset.univ ω

/-- Indicator score for membership in `s` and being sampled. -/
private def sampleScore {m : ℕ} (s : Finset (Fin m)) (i : Fin m) (b : Bool) : ℝ :=
  if i ∈ s ∧ b = true then 1 else 0

private theorem sampleScore_mem_Icc {m : ℕ} (s : Finset (Fin m)) (i : Fin m) (b : Bool) :
    sampleScore s i b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sampleScore
  split_ifs <;> norm_num

private theorem sum_sampleScore_eq {m : ℕ} (s : Finset (Fin m)) (ω : Fin m → Bool) :
    ∑ i : Fin m, sampleScore s i (ω i) = (sampleCount s ω : ℝ) := by
  unfold sampleScore sampleCount
  rw [Finset.card_filter, Nat.cast_sum]
  have h1 : ∑ i : Fin m, (if i ∈ s ∧ ω i = true then (1 : ℝ) else 0) =
      ∑ i : Fin m, if i ∈ s then (if ω i = true then (1 : ℝ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> by_cases hω : ω i = true <;> simp [hi, hω]
  rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hω : ω i = true <;> simp [hω]

private theorem mean_sampleScore_eq {m : ℕ} (s : Finset (Fin m)) (p : I) :
    ∑ i : Fin m, ∑ b : Bool, (coin p b).toReal * sampleScore s i b =
      (p : ℝ) * (s.card : ℝ) := by
  have hterm (i : Fin m) :
      ∑ b : Bool, (coin p b).toReal * sampleScore s i b =
        if i ∈ s then (p : ℝ) else 0 := by
    rw [Fintype.sum_bool]
    unfold sampleScore
    by_cases hi : i ∈ s
    · simp only [hi, true_and, ↓reduceIte, Bool.false_eq_true, coin_apply_toReal, mul_one,
        mul_zero, add_zero]
    · simp only [hi, false_and, ↓reduceIte, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Theorem `thm:chernoff` (`main.tex:931–940`) -/

/-- Multiplicative lower-tail Chernoff bound for any subset `s` under independent `Bernoulli(p)`
sampling: `P(X ≤ (1 - ε) p |s|) ≤ exp(-ε² p |s| / 2)` for `0 ≤ ε`. -/
theorem subset_sampleCount_lower_tail {m : ℕ} (s : Finset (Fin m)) (p : I)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (sampleCount s ω : ℝ) ≤ (1 - ε) * ((p : ℝ) * (s.card : ℝ))}).toReal ≤
      Real.exp (-(ε ^ 2 * ((p : ℝ) * (s.card : ℝ)) / 2)) := by
  have h := pi_sum_le_one_sub_mul (fun _ : Fin m => coin p) (sampleScore s)
    (fun i b _ => sampleScore_mem_Icc s i b)
    (μ := (p : ℝ) * (s.card : ℝ)) (le_of_eq (mean_sampleScore_eq s p).symm) hε
  simpa only [bernoulliSamplePMF, sum_sampleScore_eq] using h

/-- Sharp multiplicative upper-tail Chernoff bound for any subset `s` under independent
`Bernoulli(p)` sampling with upper bound `μ ≥ p |s|`. -/
theorem subset_sampleCount_upper_tail_sharp {m : ℕ} (s : Finset (Fin m)) (p : I)
    {μ δ : ℝ} (hμ : (p : ℝ) * (s.card : ℝ) ≤ μ) (hδ : 0 ≤ δ) :
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (1 + δ) * μ ≤ (sampleCount s ω : ℝ)}).toReal ≤
      Real.exp (μ * (δ - (1 + δ) * Real.log (1 + δ))) := by
  have h := pi_sum_ge_one_add_mul_le_exp_log (fun _ : Fin m => coin p) (sampleScore s)
    (fun i b _ => sampleScore_mem_Icc s i b)
    (μ := μ) (by rw [mean_sampleScore_eq]; exact hμ) hδ
  simpa only [bernoulliSamplePMF, sum_sampleScore_eq] using h

/-- Simplified multiplicative upper-tail Chernoff bound `exp(-δ² μ / (2 + δ))` for any subset
`s`. -/
theorem subset_sampleCount_upper_tail {m : ℕ} (s : Finset (Fin m)) (p : I)
    {μ δ : ℝ} (hμ : (p : ℝ) * (s.card : ℝ) ≤ μ) (hδ : 0 ≤ δ) :
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (1 + δ) * μ ≤ (sampleCount s ω : ℝ)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 + δ))) := by
  have h := pi_sum_ge_one_add_mul (fun _ : Fin m => coin p) (sampleScore s)
    (fun i b _ => sampleScore_mem_Icc s i b)
    (μ := μ) (by rw [mean_sampleScore_eq]; exact hμ) hδ
  simpa only [bernoulliSamplePMF, sum_sampleScore_eq] using h

/-- **Theorem `thm:chernoff` (lower tail, `main.tex:931–935`)**: For `X ~ Binomial(Q, p)` and
`0 < ε < 1`, `P(X ≤ (1 - ε) p Q) ≤ exp(-ε² p Q / 2)`. -/
theorem binomial_chernoff_lower (Q : ℕ) (p : I) {ε : ℝ}
    (hε0 : 0 < ε) (_hε1 : ε < 1) :
    ((bernoulliSamplePMF Q p).toOuterMeasure
        {ω | (totalSampled ω : ℝ) ≤ (1 - ε) * (p : ℝ) * (Q : ℝ)}).toReal ≤
      Real.exp (-(ε ^ 2 * (p : ℝ) * (Q : ℝ) / 2)) := by
  have h := subset_sampleCount_lower_tail (Finset.univ : Finset (Fin Q)) p hε0.le
  simpa only [totalSampled, Finset.card_univ, Fintype.card_fin, mul_assoc] using h

/-- **Theorem `thm:chernoff` (upper tail, `main.tex:936–939`)**: For `X ~ Binomial(Q, p)` and
`ε > 0`, `P(X ≥ (1 + ε) p Q) ≤ (exp ε / (1 + ε)^(1 + ε))^(p Q)`. -/
theorem binomial_chernoff_upper (Q : ℕ) (p : I) {ε : ℝ} (hε : 0 < ε) :
    ((bernoulliSamplePMF Q p).toOuterMeasure
        {ω | (1 + ε) * (p : ℝ) * (Q : ℝ) ≤ (totalSampled ω : ℝ)}).toReal ≤
      (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((p : ℝ) * (Q : ℝ)) := by
  have h1 := subset_sampleCount_upper_tail_sharp (Finset.univ : Finset (Fin Q)) p
    (μ := (p : ℝ) * (Q : ℝ)) (by simp) hε.le
  have hpos1 : 0 < 1 + ε := by linarith
  have hbase : 0 < Real.exp ε / (1 + ε) ^ (1 + ε) :=
    div_pos (Real.exp_pos ε) (Real.rpow_pos_of_pos hpos1 _)
  have hrpow : (Real.exp ε / (1 + ε) ^ (1 + ε)) ^ ((p : ℝ) * (Q : ℝ)) =
      Real.exp (((p : ℝ) * (Q : ℝ)) * (ε - (1 + ε) * Real.log (1 + ε))) := by
    rw [Real.rpow_def_of_pos hbase, Real.log_div (Real.exp_pos ε).ne'
      (Real.rpow_pos_of_pos hpos1 _).ne', Real.log_exp, Real.log_rpow hpos1, mul_comm]
  rw [hrpow]
  simpa only [totalSampled, Finset.card_univ, Fintype.card_fin, mul_assoc] using h1

/-! ### Theorem `thm:sampling` (`main.tex:303–309`, proof `main.tex:944–969`) -/

/-- Auxiliary numerical bound: `7 - 8 * log 8 ≤ -8`. -/
private theorem seven_sub_eight_log_eight_le : (7 : ℝ) - 8 * Real.log 8 ≤ -8 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Good sampling event for Theorem `thm:sampling` on threshold `T` (`m^α` in `main.tex:304`). -/
def SamplingRangeGood {m : ℕ} (N : ℕ) (x : Fin m → ℕ) (T : ℝ) (p : ℝ)
    (ω : Fin m → Bool) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ b → b ≤ N →
    (4 * T ≤ (rangeCount x a b : ℝ) → 2 * T ≤ (sampledRangeCount x a b ω : ℝ) / p) ∧
    ((rangeCount x a b : ℝ) ≤ T / 8 → (sampledRangeCount x a b ω : ℝ) / p ≤ T)

/-- **Theorem `thm:sampling` (`main.tex:303–309`)**: Under independent `Bernoulli(p)` sampling with
`p = C * log N / T ≤ 1` (`C ≥ 8`, `N ≥ 2`, `T > 0`), the good range-count event holds for all
`a, b ∈ [N]` with probability at least `1 - 1 / N`. -/
theorem sampling_range_estimation {m N : ℕ} (hN : 2 ≤ N) (x : Fin m → ℕ) {T C : ℝ}
    (hT : 0 < T) (hC : 8 ≤ C) (p : I) (hp_eq : (p : ℝ) = C * Real.log (N : ℝ) / T) :
    1 - 1 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | SamplingRangeGood N x T (p : ℝ) ω}).toReal := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hpT : (p : ℝ) * T = C * Real.log (N : ℝ) := by
    rw [hp_eq, div_mul_cancel₀ _ hT.ne']
  let pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q => q.1 ≤ q.2
  let badLow (q : ℕ × ℕ) : Set (Fin m → Bool) :=
    {ω | 4 * T ≤ (rangeCount x q.1 q.2 : ℝ) ∧
      (sampledRangeCount x q.1 q.2 ω : ℝ) / (p : ℝ) < 2 * T}
  let badHigh (q : ℕ × ℕ) : Set (Fin m → Bool) :=
    {ω | (rangeCount x q.1 q.2 : ℝ) ≤ T / 8 ∧
      T < (sampledRangeCount x q.1 q.2 ω : ℝ) / (p : ℝ)}
  have hbad_cover : {ω | SamplingRangeGood N x T (p : ℝ) ω}ᶜ ⊆
      (⋃ q ∈ pairs, badLow q) ∪ (⋃ q ∈ pairs, badHigh q) := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, SamplingRangeGood] at hω
    push Not at hω
    rcases hω with ⟨a, b, ha, hab, hb, hfail⟩
    have hmem : (a, b) ∈ pairs := by
      simp [pairs, ha, hb, hab, le_trans ha hab, le_trans hab hb]
    by_cases h1 : 4 * T ≤ (rangeCount x a b : ℝ) ∧
        (sampledRangeCount x a b ω : ℝ) / (p : ℝ) < 2 * T
    · exact Or.inl (Set.mem_biUnion hmem h1)
    · have h2 : (rangeCount x a b : ℝ) ≤ T / 8 ∧
          T < (sampledRangeCount x a b ω : ℝ) / (p : ℝ) := by
        have h1' : 4 * T ≤ (rangeCount x a b : ℝ) →
            2 * T ≤ (sampledRangeCount x a b ω : ℝ) / (p : ℝ) := by
          intro hge
          by_contra hlt
          exact h1 ⟨hge, lt_of_not_ge hlt⟩
        exact hfail h1'
      exact Or.inr (Set.mem_biUnion hmem h2)
  have hlow_bound : ∀ q ∈ pairs,
      ((bernoulliSamplePMF m p).toOuterMeasure (badLow q)).toReal ≤ 1 / (N : ℝ) ^ 4 := by
    intro q _
    set s := Finset.univ.filter fun i : Fin m => q.1 ≤ x i ∧ x i ≤ q.2
    have hrc : rangeCount x q.1 q.2 = s.card := rangeCount_eq_card x q.1 q.2
    have hsc : ∀ ω, sampledRangeCount x q.1 q.2 ω = sampleCount s ω := fun _ => by
      simp only [sampledRangeCount, s]
    by_cases hf : 4 * T ≤ (s.card : ℝ)
    · have hsub : badLow q ⊆
          {ω | (sampleCount s ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (s.card : ℝ))} := by
        intro ω hω
        have hlt : (sampleCount s ω : ℝ) < 2 * T * (p : ℝ) := by
          rw [← hsc ω]
          exact (div_lt_iff₀ hp_pos).mp hω.2
        have hle : 2 * T * (p : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (s.card : ℝ)) := by nlinarith
        exact le_of_lt (lt_of_lt_of_le hlt hle)
      have hmono : ((bernoulliSamplePMF m p).toOuterMeasure (badLow q)).toReal ≤
          ((bernoulliSamplePMF m p).toOuterMeasure
            {ω | (sampleCount s ω : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p : ℝ) * (s.card : ℝ))}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
      refine hmono.trans ((subset_sampleCount_lower_tail s p (by norm_num)).trans ?_)
      have hexp : -(((1 / 2 : ℝ) ^ 2) * ((p : ℝ) * (s.card : ℝ)) / 2) ≤ -4 * Real.log (N : ℝ) := by
        have hps : 4 * (C * Real.log (N : ℝ)) ≤ (p : ℝ) * (s.card : ℝ) := by
          rw [← hpT]
          nlinarith
        nlinarith
      calc Real.exp (-(((1 / 2 : ℝ) ^ 2) * ((p : ℝ) * (s.card : ℝ)) / 2))
          ≤ Real.exp (-4 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp
        _ = 1 / (N : ℝ) ^ 4 := by
            rw [show -4 * Real.log (N : ℝ) = -(((4 : ℕ) : ℝ) * Real.log (N : ℝ)) by norm_num,
              ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos hNpos 4), one_div]
    · have hempty : badLow q = ∅ := by
        ext ω
        simp only [badLow, hrc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1
        exact absurd h1 hf
      rw [hempty]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  have hhigh_bound : ∀ q ∈ pairs,
      ((bernoulliSamplePMF m p).toOuterMeasure (badHigh q)).toReal ≤ 1 / (N : ℝ) ^ 4 := by
    intro q _
    set s := Finset.univ.filter fun i : Fin m => q.1 ≤ x i ∧ x i ≤ q.2
    have hrc : rangeCount x q.1 q.2 = s.card := rangeCount_eq_card x q.1 q.2
    have hsc : ∀ ω, sampledRangeCount x q.1 q.2 ω = sampleCount s ω := fun _ => by
      simp only [sampledRangeCount, s]
    by_cases hf : (s.card : ℝ) ≤ T / 8
    · have hsub : badHigh q ⊆
          {ω | (1 + (7 : ℝ)) * ((p : ℝ) * (T / 8)) ≤ (sampleCount s ω : ℝ)} := by
        intro ω hω
        have hgt : T * (p : ℝ) < (sampleCount s ω : ℝ) := by
          rw [← hsc ω]
          exact (lt_div_iff₀ hp_pos).mp hω.2
        have heq8 : (1 + (7 : ℝ)) * ((p : ℝ) * (T / 8)) = T * (p : ℝ) := by ring
        change (1 + (7 : ℝ)) * ((p : ℝ) * (T / 8)) ≤ (sampleCount s ω : ℝ)
        rw [heq8]
        exact hgt.le
      have hmono : ((bernoulliSamplePMF m p).toOuterMeasure (badHigh q)).toReal ≤
          ((bernoulliSamplePMF m p).toOuterMeasure
            {ω | (1 + (7 : ℝ)) * ((p : ℝ) * (T / 8)) ≤ (sampleCount s ω : ℝ)}).toReal :=
        ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
      have hμ : (p : ℝ) * (s.card : ℝ) ≤ (p : ℝ) * (T / 8) :=
        mul_le_mul_of_nonneg_left hf hp_pos.le
      refine hmono.trans ((subset_sampleCount_upper_tail_sharp s p hμ (by norm_num)).trans ?_)
      have hexp : (p : ℝ) * (T / 8) * (7 - (1 + 7) * Real.log (1 + 7)) ≤ -4 * Real.log (N : ℝ) := by
        have h78 : (7 : ℝ) - (1 + 7) * Real.log (1 + 7) ≤ -8 := by
          rw [show (1 + 7 : ℝ) = 8 by norm_num]
          exact seven_sub_eight_log_eight_le
        have hpt8 : (p : ℝ) * (T / 8) = C * Real.log (N : ℝ) / 8 := by
          rw [← mul_div_assoc, hpT]
        have hpos8 : 0 < C * Real.log (N : ℝ) / 8 := by positivity
        rw [hpt8]
        calc C * Real.log (N : ℝ) / 8 * (7 - (1 + 7) * Real.log (1 + 7))
            ≤ C * Real.log (N : ℝ) / 8 * (-8) := mul_le_mul_of_nonneg_left h78 hpos8.le
          _ = -C * Real.log (N : ℝ) := by ring
          _ ≤ -4 * Real.log (N : ℝ) := by nlinarith
      calc Real.exp ((p : ℝ) * (T / 8) * (7 - (1 + 7) * Real.log (1 + 7)))
          ≤ Real.exp (-4 * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp
        _ = 1 / (N : ℝ) ^ 4 := by
            rw [show -4 * Real.log (N : ℝ) = -(((4 : ℕ) : ℝ) * Real.log (N : ℝ)) by norm_num,
              ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos hNpos 4), one_div]
    · have hempty : badHigh q = ∅ := by
        ext ω
        simp only [badHigh, hrc, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1
        exact absurd h1 hf
      rw [hempty]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
  have hcard_pairs : pairs.card ≤ N * N := by
    have hsub : pairs ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (by simp [Finset.card_product, Nat.card_Icc])
  have hbad_le :
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | SamplingRangeGood N x T (p : ℝ) ω}ᶜ).toReal ≤ 1 / (N : ℝ) := by
    have h1 := ENNReal.toReal_mono (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (MeasureTheory.measure_mono (μ := (bernoulliSamplePMF m p).toOuterMeasure) hbad_cover)
    have h2 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := (bernoulliSamplePMF m p).toOuterMeasure)
        (⋃ q ∈ pairs, badLow q) (⋃ q ∈ pairs, badHigh q))
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
      (toOuterMeasure_ne_top (bernoulliSamplePMF m p) _)
    have h3 := toOuterMeasure_toReal_biUnion_finset_le (bernoulliSamplePMF m p) pairs badLow
    have h4 := toOuterMeasure_toReal_biUnion_finset_le (bernoulliSamplePMF m p) pairs badHigh
    have hsum1 : ∑ q ∈ pairs, ((bernoulliSamplePMF m p).toOuterMeasure (badLow q)).toReal ≤
        (pairs.card : ℝ) * (1 / (N : ℝ) ^ 4) := by
      calc ∑ q ∈ pairs, ((bernoulliSamplePMF m p).toOuterMeasure (badLow q)).toReal
          ≤ ∑ _q ∈ pairs, (1 / (N : ℝ) ^ 4) := Finset.sum_le_sum hlow_bound
        _ = (pairs.card : ℝ) * (1 / (N : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ q ∈ pairs, ((bernoulliSamplePMF m p).toOuterMeasure (badHigh q)).toReal ≤
        (pairs.card : ℝ) * (1 / (N : ℝ) ^ 4) := by
      calc ∑ q ∈ pairs, ((bernoulliSamplePMF m p).toOuterMeasure (badHigh q)).toReal
          ≤ ∑ _q ∈ pairs, (1 / (N : ℝ) ^ 4) := Finset.sum_le_sum hhigh_bound
        _ = (pairs.card : ℝ) * (1 / (N : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (pairs.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hcard_pairs
      linarith [sq (N : ℝ)]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfinal : 2 * ((N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 4)) ≤ 1 / (N : ℝ) := by
      rw [one_div, one_div]
      have hne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hsimp : 2 * ((N : ℝ) ^ 2 * ((N : ℝ) ^ 4)⁻¹) = 2 / (N : ℝ) ^ 2 := by field_simp
      rw [hsimp, div_le_iff₀ (pow_pos hNpos 2)]
      have : (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = (N : ℝ) := by field_simp
      linarith
    have hbound1 : (pairs.card : ℝ) * (1 / (N : ℝ) ^ 4) ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    linarith
  have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p)
    {ω | SamplingRangeGood N x T (p : ℝ) ω}
  linarith

/-- Clamped version of Theorem `thm:sampling` (`p = min 1 (C * log N / T)`), holding even when
`C * log N > T` (in which case `p = 1` keeps all observations deterministically). -/
theorem sampling_range_estimation_clamped {m N : ℕ} (hN : 2 ≤ N) (x : Fin m → ℕ) {T C : ℝ}
    (hT : 0 < T) (hC : 8 ≤ C) (p : I)
    (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / T)) :
    1 - 1 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | SamplingRangeGood N x T (p : ℝ) ω}).toReal := by
  by_cases hle : C * Real.log (N : ℝ) / T ≤ 1
  · exact sampling_range_estimation hN x hT hC p (by rwa [min_eq_right hle] at hp_eq)
  · have hp1 : (p : ℝ) = 1 := by rw [hp_eq, min_eq_left (le_of_not_ge hle)]
    have hall : ∀ ω ∈ (bernoulliSamplePMF m p).support,
        SamplingRangeGood N x T (p : ℝ) ω := by
      intro ω hω a b _ _ _
      have htrue : ∀ i : Fin m, ω i = true := by
        intro i
        have hi := (mem_support_pi_iff _ ω).mp hω i
        rw [PMF.mem_support_iff, coin_apply] at hi
        cases h : ω i
        · simp [h, hp1] at hi
        · rfl
      have hcnt : sampledRangeCount x a b ω = rangeCount x a b := by
        rw [rangeCount_eq_card]
        simp only [sampledRangeCount, sampleCount]
        congr 1
        ext i
        simp [htrue i]
      rw [hcnt, hp1, div_one]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hprob1 : ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | SamplingRangeGood N x T (p : ℝ) ω}).toReal = 1 := by
      have hdisj : Disjoint (bernoulliSamplePMF m p).support
          {ω | SamplingRangeGood N x T (p : ℝ) ω}ᶜ := by
        rw [Set.disjoint_left]
        intro ω hsupp hω
        exact hω (hall ω hsupp)
      have hcompl0 : ((bernoulliSamplePMF m p).toOuterMeasure
          {ω | SamplingRangeGood N x T (p : ℝ) ω}ᶜ).toReal = 0 := by
        rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr hdisj, ENNReal.toReal_zero]
      have hcomp := toOuterMeasure_toReal_add_compl (bernoulliSamplePMF m p)
        {ω | SamplingRangeGood N x T (p : ℝ) ω}
      linarith
    rw [hprob1]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    linarith [one_div_pos.mpr hNpos]

/-- High-probability upper bound on the total sample size under `Bernoulli(p)` sampling:
for any `μ ≥ p * m` with `3 * log N ≤ μ`, `P(totalSampled ≥ 2 μ) ≤ 1 / N`. -/
theorem sampling_total_count_bound {m N : ℕ} (hN : 1 ≤ N) (p : I)
    {μ : ℝ} (hμ_ge : (p : ℝ) * (m : ℝ) ≤ μ) (hμ_log : 3 * Real.log (N : ℝ) ≤ μ) :
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | 2 * μ ≤ (totalSampled ω : ℝ)}).toReal ≤ 1 / (N : ℝ) := by
  have h1 := pi_sum_ge_one_add_mul_of_le_one (fun _ : Fin m => coin p)
    (sampleScore (Finset.univ : Finset (Fin m))) (fun i b _ => sampleScore_mem_Icc _ i b)
    (μ := μ) (δ := 1) (by
      rw [mean_sampleScore_eq]
      simpa only [Finset.card_univ, Fintype.card_fin] using hμ_ge) zero_le_one le_rfl
  have hrew : (1 + (1 : ℝ)) * μ = 2 * μ := by ring
  rw [hrew] at h1
  have h2 : ((bernoulliSamplePMF m p).toOuterMeasure
      {ω | 2 * μ ≤ (totalSampled ω : ℝ)}).toReal ≤ Real.exp (-(1 ^ 2 * μ / 3)) := by
    simpa only [bernoulliSamplePMF, totalSampled, sum_sampleScore_eq] using h1
  refine h2.trans ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  calc Real.exp (-(1 ^ 2 * μ / 3))
      ≤ Real.exp (-Real.log (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = 1 / (N : ℝ) := by rw [Real.exp_neg, Real.exp_log hNpos, one_div]

/-! ### Theorem `thm:hoeffding` (`main.tex:692–698`): Counterexample and Sharp Repair -/

/-- **Counterexample to literal Theorem `thm:hoeffding` (`main.tex:696`)**: omitting the factor `2`
in the two-sided Hoeffding inequality fails for a single fair Bernoulli random variable
(`m = 1`, `X_1 ∈ [0, 1]`, `μ = 1/2`, `t = 1/2`), where the tail probability is `1` while
`exp(-2 t² / (b - a)²) = exp(-1/2) < 1`. -/
theorem hoeffding_without_factor_two_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Fin 1 → Ω → ℝ) (a b : Fin 1 → ℝ) (t : ℝ),
      iIndepFun X μ ∧ (∀ i, Measurable (X i)) ∧
      (∀ i ω, a i ≤ X i ω ∧ X i ω ≤ b i) ∧ 0 < t ∧
      Real.exp (-2 * t ^ 2 / ∑ i : Fin 1, (b i - a i) ^ 2) <
        μ.real {ω | t ≤ |∑ i : Fin 1, X i ω - ∫ ω', ∑ i : Fin 1, X i ω' ∂μ|} := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure Bool := (coin p).toMeasure
  have hprob : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  let X : Fin 1 → Bool → ℝ := fun _ b => if b then 1 else 0
  refine ⟨Bool, inferInstance, μ, hprob, X, fun _ => 0, fun _ => 1, 1 / 2, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
        measure_univ]
    · have hS : S = {0} := by
        ext i
        simp only [Finset.mem_singleton]
        constructor
        · intro _
          exact Fin.eq_zero i
        · rintro rfl
          rcases hne with ⟨j, hj⟩
          rwa [Fin.eq_zero j] at hj
      rw [hS]
      simp
  · intro _
    exact measurable_of_countable _
  · intro _ b
    cases b <;> norm_num [X]
  · have hint : ∫ ω', ∑ i : Fin 1, X i ω' ∂μ = 1 / 2 := by
      simp only [Fin.sum_univ_one, μ, PMF.integral_eq_sum, Fintype.sum_bool, coin_apply_toReal,
        X, smul_eq_mul, p]
      norm_num
    have hset : {ω : Bool | (1 / 2 : ℝ) ≤ |∑ i : Fin 1, X i ω - ∫ ω', ∑ i : Fin 1, X i ω' ∂μ|} =
        Set.univ := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hint, Fin.sum_univ_one]
      cases b <;> norm_num [X]
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
    simp only [Fin.sum_univ_one]
    have hexp : Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / (1 - 0) ^ 2) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by norm_num)
    simpa only [Real.exp_zero] using hexp

/-- **Theorem `thm:hoeffding` (repaired two-sided form, `main.tex:692–698` & `705`)**:
For independent random variables `X_1, ..., X_m` with `a_i ≤ X_i ≤ b_i` a.e. and `t ≥ 0`,
`P(|∑ X_i - E[∑ X_i]| ≥ t) ≤ 2 * exp(-2 t² / ∑ (b_i - a_i)²)`. -/
theorem hoeffding_two_sided {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℝ} {a b : Fin m → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i : Fin m, X i ω - ∫ ω', ∑ i : Fin m, X i ω' ∂μ|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin m, (b i - a i) ^ 2) := by
  let g : Fin m → ℝ → ℝ := fun i x => x - μ[X i]
  let Y : Fin m → Ω → ℝ := fun i => g i ∘ X i
  let c : Fin m → ℝ≥0 := fun i => (‖b i - a i‖₊ / 2) ^ 2
  have hint_X : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_mem_Icc (a i) (b i) (h_meas i) (h_bound i)
  have hsum_int_finset : ∀ s : Finset (Fin m),
      Integrable (fun ω' => ∑ i ∈ s, X i ω') μ ∧
        ∫ ω', ∑ i ∈ s, X i ω' ∂μ = ∑ i ∈ s, μ[X i] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integral_zero, and_true]
      exact integrable_zero _ _ _
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ⟨(hint_X j).add ih.1, by rw [integral_add (hint_X j) ih.1, ih.2]⟩
  have hsum_int : ∫ ω', ∑ i : Fin m, X i ω' ∂μ = ∑ i : Fin m, μ[X i] :=
    (hsum_int_finset Finset.univ).2
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp g (fun _ => measurable_id.sub_const _)
  have hY_subG : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (Y i) (c i) μ :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bound i)
  have hsum_subG : HasSubgaussianMGF (fun ω => ∑ i : Fin m, Y i ω) (∑ i : Fin m, c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
  have hup := hsum_subG.measure_ge_le ht
  have hlo := hsum_subG.neg.measure_ge_le ht
  have hc_eq : (2 : ℝ) * ((∑ i : Fin m, c i : ℝ≥0) : ℝ) = (∑ i : Fin m, (b i - a i) ^ 2) / 2 := by
    simp only [c, NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat, div_pow, sq_abs, ← Finset.sum_div]
    ring
  have hexp_eq : -t ^ 2 / (2 * ((∑ i : Fin m, c i : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ∑ i : Fin m, (b i - a i) ^ 2 := by
    rw [hc_eq]
    by_cases h0 : ∑ i : Fin m, (b i - a i) ^ 2 = 0
    · simp [h0]
    · field_simp
  rw [hexp_eq] at hup hlo
  have hdiff : ∀ ω, ∑ i : Fin m, X i ω - ∫ ω', ∑ i : Fin m, X i ω' ∂μ = ∑ i : Fin m, Y i ω := by
    intro ω
    rw [hsum_int, ← Finset.sum_sub_distrib]
    rfl
  have hcover : {ω | t ≤ |∑ i : Fin m, X i ω - ∫ ω', ∑ i : Fin m, X i ω' ∂μ|} ⊆
      {ω | t ≤ ∑ i : Fin m, Y i ω} ∪ {ω | t ≤ -(∑ i : Fin m, Y i ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, hdiff ω, le_abs] at hω
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using hω
  have hlo' : μ.real {ω | t ≤ -(∑ i : Fin m, Y i ω)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin m, (b i - a i) ^ 2) := by
    simpa only [Pi.neg_apply] using hlo
  have hmeas_le : μ.real {ω | t ≤ |∑ i : Fin m, X i ω - ∫ ω', ∑ i : Fin m, X i ω' ∂μ|} ≤
      μ.real {ω | t ≤ ∑ i : Fin m, Y i ω} + μ.real {ω | t ≤ -(∑ i : Fin m, Y i ω)} :=
    (measureReal_mono hcover).trans (measureReal_union_le _ _)
  linarith

/-! ### Variance-aware additive Bernoulli sampling bound via Chernoff -/

/-- Additive concentration for Bernoulli(`p`) sampling on a subset `s ⊆ Fin m`:
for `0 < ε ≤ 1` and `p > 0`, `P(|k_s / p - |s|| ≥ (ε / 8) m) ≤ 2 exp(-ε² p m / 136)`. -/
theorem sampling_additive_chernoff {m : ℕ} (hm : 0 < m) (s : Finset (Fin m))
    (p : I) (hp0 : 0 < (p : ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (ε / 8) * (m : ℝ) ≤ |(sampleCount s ω : ℝ) / (p : ℝ) - (s.card : ℝ)|}).toReal ≤
      2 * Real.exp (-(ε ^ 2 * (p : ℝ) * (m : ℝ) / 136)) := by
  have hcard_le : (s.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin m))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrewrite :
      {ω : Fin m → Bool |
          (ε / 8) * (m : ℝ) ≤ |(sampleCount s ω : ℝ) / (p : ℝ) - (s.card : ℝ)|} =
        {ω | (ε / 8) * (p : ℝ) * (m : ℝ) ≤
          |(sampleCount s ω : ℝ) - (p : ℝ) * (s.card : ℝ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have heq : (sampleCount s ω : ℝ) - (p : ℝ) * (s.card : ℝ) =
        (p : ℝ) * ((sampleCount s ω : ℝ) / (p : ℝ) - (s.card : ℝ)) := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hp0]
    have hmul : (ε / 8) * (p : ℝ) * (m : ℝ) = (p : ℝ) * ((ε / 8) * (m : ℝ)) := by ring
    rw [hmul, mul_le_mul_iff_right₀ hp0]
  rw [hrewrite]
  have hunion := toOuterMeasure_abs_sub_ge_toReal_le (bernoulliSamplePMF m p)
    (fun ω => (sampleCount s ω : ℝ)) ((p : ℝ) * (s.card : ℝ)) ((ε / 8) * (p : ℝ) * (m : ℝ))
  rcases eq_or_lt_of_le (Nat.zero_le s.card) with hs0 | hspos
  · have hsempty : s = ∅ := Finset.card_eq_zero.mp hs0.symm
    subst hsempty
    have hzero : ∀ ω, sampleCount (∅ : Finset (Fin m)) ω = 0 := fun _ => by simp [sampleCount]
    have hempty : {ω : Fin m → Bool | (ε / 8) * (p : ℝ) * (m : ℝ) ≤
        |(sampleCount (∅ : Finset (Fin m)) ω : ℝ) - (p : ℝ) * ((∅ : Finset (Fin m)).card : ℝ)|} =
        ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hzero ω, Finset.card_empty, Nat.cast_zero, mul_zero,
        sub_zero, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
      positivity
    rw [hempty]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · have hsR : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hspos
    set δ : ℝ := (ε * (m : ℝ)) / (8 * (s.card : ℝ))
    have hδ0 : 0 < δ := by positivity
    have hup_eq : (p : ℝ) * (s.card : ℝ) + (ε / 8) * (p : ℝ) * (m : ℝ) =
        (1 + δ) * ((p : ℝ) * (s.card : ℝ)) := by
      simp only [δ]
      field_simp
    have hup : ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (p : ℝ) * (s.card : ℝ) + (ε / 8) * (p : ℝ) * (m : ℝ) ≤
          (sampleCount s ω : ℝ)}).toReal ≤
        Real.exp (-(ε ^ 2 * (p : ℝ) * (m : ℝ) / 136)) := by
      rw [hup_eq]
      refine (subset_sampleCount_upper_tail s p le_rfl hδ0.le).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hdenom_pos : 0 < 2 + δ := by linarith
      have hnum_eq : δ ^ 2 * ((p : ℝ) * (s.card : ℝ)) / (2 + δ) =
          ε ^ 2 * (p : ℝ) * (m : ℝ) ^ 2 / (128 * (s.card : ℝ) + 8 * ε * (m : ℝ)) := by
        simp only [δ]
        have hden : 128 * (s.card : ℝ) + 8 * ε * (m : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      rw [hnum_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      have hbound_den : 128 * (s.card : ℝ) + 8 * ε * (m : ℝ) ≤ 136 * (m : ℝ) := by nlinarith
      nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (mul_nonneg hp0.le hmR.le)]
    have hlo_eq : (p : ℝ) * (s.card : ℝ) - (ε / 8) * (p : ℝ) * (m : ℝ) =
        (1 - δ) * ((p : ℝ) * (s.card : ℝ)) := by
      simp only [δ]
      field_simp
    have hlo : ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | (sampleCount s ω : ℝ) ≤
          (p : ℝ) * (s.card : ℝ) - (ε / 8) * (p : ℝ) * (m : ℝ)}).toReal ≤
        Real.exp (-(ε ^ 2 * (p : ℝ) * (m : ℝ) / 136)) := by
      rw [hlo_eq]
      refine (subset_sampleCount_lower_tail s p hδ0.le).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_le_neg_iff]
      have hnum_eq : δ ^ 2 * ((p : ℝ) * (s.card : ℝ)) / 2 =
          ε ^ 2 * (p : ℝ) * (m : ℝ) ^ 2 / (128 * (s.card : ℝ)) := by
        simp only [δ]
        field_simp
        ring
      rw [hnum_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) (mul_nonneg hp0.le hmR.le)]
    linarith

/-! ### Elementary 4th-moment Paley–Zygmund anti-concentration for symmetric Binomial differences -/

/-- Step variable in `{-1, 0, 1}` given by the difference of two independent `Bernoulli(p)` bits. -/
def symmStep (a b : Bool) : ℝ :=
  (if a then 1 else 0) - (if b then 1 else 0)

/-- Sum of `n` independent symmetric `{-1, 0, 1}` steps `∑ i, (ω_1 i - ω_2 i)`. -/
def symmBinomDiff {n : ℕ} (ω : Fin n → Bool × Bool) : ℝ :=
  ∑ i : Fin n, symmStep (ω i).1 (ω i).2

/-- Product distribution of `n` independent pairs of `Bernoulli(p)` bits. -/
noncomputable def bernoulliPairPMF (n : ℕ) (p : I) : PMF (Fin n → Bool × Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin n =>
    (coin p).bind fun a => (coin p).map fun b => (a, b)

private theorem pairPMF_apply_toReal (p : I) (a b : Bool) :
    (((coin p).bind fun x => (coin p).map fun y => (x, y)) (a, b)).toReal =
      (coin p a).toReal * (coin p b).toReal := by
  have h1 : (((coin p).bind fun x => (coin p).map fun y => (x, y)) (a, b)) =
      coin p a * coin p b := by
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    cases a <;> cases b <;> simp [PMF.map_apply, tsum_fintype]
  rw [h1, ENNReal.toReal_mul]

private theorem symmStep_moments (p : I) :
    let qPMF := (coin p).bind fun a => (coin p).map fun b => (a, b)
    (∑ ab : Bool × Bool, (qPMF ab).toReal * symmStep ab.1 ab.2 = 0) ∧
    (∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 2 =
      2 * (p : ℝ) * (1 - (p : ℝ))) ∧
    (∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 3 = 0) ∧
    (∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 4 =
      2 * (p : ℝ) * (1 - (p : ℝ))) := by
  intro qPMF
  have hpt : ∀ a b : Bool, (qPMF (a, b)).toReal = (coin p a).toReal * (coin p b).toReal :=
    pairPMF_apply_toReal p
  have ht : (coin p true).toReal = (p : ℝ) := by simp [coin_apply_toReal]
  have hf : (coin p false).toReal = 1 - (p : ℝ) := by simp [coin_apply_toReal]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hpt, ht, hf, symmStep]
    norm_num
    ring

private theorem symmBinomDiff_moments (n : ℕ) (p : I) :
    let q : ℝ := 2 * (p : ℝ) * (1 - (p : ℝ))
    (∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * symmBinomDiff ω = 0) ∧
    (∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 2 =
      (n : ℝ) * q) ∧
    (∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 3 = 0) ∧
    (∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 4 =
      (n : ℝ) * q + 3 * (n : ℝ) * ((n : ℝ) - 1) * q ^ 2) := by
  set qPMF : PMF (Bool × Bool) := (coin p).bind fun a => (coin p).map fun b => (a, b)
  obtain ⟨hm1, hm2, hm3, hm4⟩ := symmStep_moments p
  change ∑ ab : Bool × Bool, (qPMF ab).toReal * symmStep ab.1 ab.2 = 0 at hm1
  change ∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 2 =
    2 * (p : ℝ) * (1 - (p : ℝ)) at hm2
  change ∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 3 = 0 at hm3
  change ∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 4 =
    2 * (p : ℝ) * (1 - (p : ℝ)) at hm4
  have hqsum : ∑ ab : Bool × Bool, (qPMF ab).toReal = 1 := sum_toReal qPMF
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [symmBinomDiff]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
    have hsplit (F : (Fin (n + 1) → Bool × Bool) → ℝ) :
        ∑ ω : Fin (n + 1) → Bool × Bool, (bernoulliPairPMF (n + 1) p ω).toReal * F ω =
          ∑ ab : Bool × Bool, (qPMF ab).toReal *
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
              F (Fin.cons ab ω) := by
      unfold bernoulliPairPMF
      rw [pi_fin_succ, sum_bind_mul]
      refine Finset.sum_congr rfl fun ab _ => congrArg _ ?_
      rw [sum_map_mul]
    have hcons (ab : Bool × Bool) (ω : Fin n → Bool × Bool) :
        symmBinomDiff (Fin.cons ab ω) = symmStep ab.1 ab.2 + symmBinomDiff ω := by
      unfold symmBinomDiff
      rw [Fin.sum_univ_succ]
      rfl
    have hps : ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal = 1 :=
      sum_toReal _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsplit]
      have hinner (ab : Bool × Bool) :
          ∑ ω : Fin n → Bool × Bool,
              (bernoulliPairPMF n p ω).toReal * symmBinomDiff (Fin.cons ab ω) =
            symmStep ab.1 ab.2 := by
        simp only [hcons, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hps, one_mul, ih1,
          add_zero]
      simp only [hinner, hm1]
    · rw [hsplit]
      have hinner (ab : Bool × Bool) :
          ∑ ω : Fin n → Bool × Bool,
              (bernoulliPairPMF n p ω).toReal * (symmBinomDiff (Fin.cons ab ω)) ^ 2 =
            (symmStep ab.1 ab.2) ^ 2 + (n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) := by
        have hexp (ω : Fin n → Bool × Bool) :
            (symmBinomDiff (Fin.cons ab ω)) ^ 2 =
              (symmStep ab.1 ab.2) ^ 2 + 2 * symmStep ab.1 ab.2 * symmBinomDiff ω +
                (symmBinomDiff ω) ^ 2 := by rw [hcons]; ring
        simp only [hexp, mul_add, Finset.sum_add_distrib]
        have hmid :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (2 * symmStep ab.1 ab.2 * symmBinomDiff ω) = 0 := by
          calc _ = (2 * symmStep ab.1 ab.2) *
                  ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * symmBinomDiff ω := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [ih1, mul_zero]
        rw [hmid, add_zero, ← Finset.sum_mul, hps, one_mul, ih2]
      simp only [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, hm2,
        Nat.cast_succ]
      ring
    · rw [hsplit]
      have hinner (ab : Bool × Bool) :
          ∑ ω : Fin n → Bool × Bool,
              (bernoulliPairPMF n p ω).toReal * (symmBinomDiff (Fin.cons ab ω)) ^ 3 =
            (symmStep ab.1 ab.2) ^ 3 +
              3 * symmStep ab.1 ab.2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ)))) := by
        have hexp (ω : Fin n → Bool × Bool) :
            (symmBinomDiff (Fin.cons ab ω)) ^ 3 =
              (symmStep ab.1 ab.2) ^ 3 +
                3 * (symmStep ab.1 ab.2) ^ 2 * symmBinomDiff ω +
                3 * symmStep ab.1 ab.2 * (symmBinomDiff ω) ^ 2 +
                (symmBinomDiff ω) ^ 3 := by rw [hcons]; ring
        simp only [hexp, mul_add, Finset.sum_add_distrib]
        have hterm1 :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (3 * (symmStep ab.1 ab.2) ^ 2 * symmBinomDiff ω) = 0 := by
          calc _ = (3 * (symmStep ab.1 ab.2) ^ 2) *
                  ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * symmBinomDiff ω := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [ih1, mul_zero]
        have hterm2 :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (3 * symmStep ab.1 ab.2 * (symmBinomDiff ω) ^ 2) =
              3 * symmStep ab.1 ab.2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ)))) := by
          calc _ = (3 * symmStep ab.1 ab.2) *
                  ∑ ω : Fin n → Bool × Bool,
                    (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [ih2]
        rw [hterm1, hterm2, ih3, add_zero, add_zero, ← Finset.sum_mul, hps, one_mul]
      simp only [hinner, mul_add, Finset.sum_add_distrib, hm3, zero_add]
      calc ∑ ab : Bool × Bool, (qPMF ab).toReal *
              (3 * symmStep ab.1 ab.2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ)))))
          = (3 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))))) *
              ∑ ab : Bool × Bool, (qPMF ab).toReal * symmStep ab.1 ab.2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hm1, mul_zero]
    · rw [hsplit]
      have hinner (ab : Bool × Bool) :
          ∑ ω : Fin n → Bool × Bool,
              (bernoulliPairPMF n p ω).toReal * (symmBinomDiff (Fin.cons ab ω)) ^ 4 =
            (symmStep ab.1 ab.2) ^ 4 +
              6 * (symmStep ab.1 ab.2) ^ 2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ)))) +
              ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) +
                3 * (n : ℝ) * ((n : ℝ) - 1) * (2 * (p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
        have hexp (ω : Fin n → Bool × Bool) :
            (symmBinomDiff (Fin.cons ab ω)) ^ 4 =
              (symmStep ab.1 ab.2) ^ 4 +
                4 * (symmStep ab.1 ab.2) ^ 3 * symmBinomDiff ω +
                6 * (symmStep ab.1 ab.2) ^ 2 * (symmBinomDiff ω) ^ 2 +
                4 * symmStep ab.1 ab.2 * (symmBinomDiff ω) ^ 3 +
                (symmBinomDiff ω) ^ 4 := by rw [hcons]; ring
        simp only [hexp, mul_add, Finset.sum_add_distrib]
        have hterm1 :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (4 * (symmStep ab.1 ab.2) ^ 3 * symmBinomDiff ω) = 0 := by
          calc _ = (4 * (symmStep ab.1 ab.2) ^ 3) *
                  ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal * symmBinomDiff ω := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [ih1, mul_zero]
        have hterm3 :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (4 * symmStep ab.1 ab.2 * (symmBinomDiff ω) ^ 3) = 0 := by
          calc _ = (4 * symmStep ab.1 ab.2) *
                  ∑ ω : Fin n → Bool × Bool,
                    (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 3 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [ih3, mul_zero]
        have hterm2 :
            ∑ ω : Fin n → Bool × Bool, (bernoulliPairPMF n p ω).toReal *
                (6 * (symmStep ab.1 ab.2) ^ 2 * (symmBinomDiff ω) ^ 2) =
              6 * (symmStep ab.1 ab.2) ^ 2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ)))) := by
          calc _ = (6 * (symmStep ab.1 ab.2) ^ 2) *
                  ∑ ω : Fin n → Bool × Bool,
                    (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [ih2]
        rw [hterm1, hterm2, hterm3, ih4, add_zero, add_zero, ← Finset.sum_mul, hps, one_mul]
      simp only [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, hm4]
      have hmid_sum : ∑ ab : Bool × Bool, (qPMF ab).toReal *
            (6 * (symmStep ab.1 ab.2) ^ 2 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))))) =
          6 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) ^ 2) := by
        calc _ = (6 * ((n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))))) *
                ∑ ab : Bool × Bool, (qPMF ab).toReal * (symmStep ab.1 ab.2) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [hm2]; ring
      rw [hmid_sum]
      push_cast
      ring

/-- Finite Paley–Zygmund inequality: for nonnegative `Z` on a finite PMF `q` and `0 ≤ θ ≤ 1`,
`(1 - θ)^2 * (E[Z])^2 ≤ E[Z^2] * P(Z ≥ θ * E[Z])`. -/
theorem paley_zygmund_pmf {α : Type*} [Fintype α] (q : PMF α) (Z : α → ℝ)
    (hZ : ∀ a, 0 ≤ Z a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let μ := ∑ a, (q a).toReal * Z a
    (1 - θ) ^ 2 * μ ^ 2 ≤
      (∑ a, (q a).toReal * (Z a) ^ 2) * (q.toOuterMeasure {a | θ * μ ≤ Z a}).toReal := by
  classical
  intro μ
  set E : Set α := {a | θ * μ ≤ Z a}
  have hsplit : μ = (∑ a, if a ∈ E then (q a).toReal * Z a else 0) +
      (∑ a, if a ∉ E then (q a).toReal * Z a else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ E <;> simp [ha]
  have hsmall : ∑ a, (if a ∉ E then (q a).toReal * Z a else 0) ≤ θ * μ := by
    calc ∑ a, (if a ∉ E then (q a).toReal * Z a else 0)
        ≤ ∑ a, (q a).toReal * (θ * μ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : a ∈ E
          · simp only [ha, not_true_eq_false, ↓reduceIte]
            have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hZ b)
            positivity
          · simp only [ha, not_false_eq_true, ↓reduceIte]
            have hlt : Z a < θ * μ := lt_of_not_ge ha
            exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
      _ = θ * μ := by rw [← Finset.sum_mul, sum_toReal, one_mul]
  have hbig : (1 - θ) * μ ≤ ∑ a, if a ∈ E then (q a).toReal * Z a else 0 := by linarith
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hZ b)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => Real.sqrt ((q a).toReal) * Z a)
    (fun a => if a ∈ E then Real.sqrt ((q a).toReal) else 0)
  have hlhs : ∑ a : α, (Real.sqrt ((q a).toReal) * Z a) *
        (if a ∈ E then Real.sqrt ((q a).toReal) else 0) =
      ∑ a, if a ∈ E then (q a).toReal * Z a else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ E
    · simp only [ha, ↓reduceIte]
      calc Real.sqrt (q a).toReal * Z a * Real.sqrt (q a).toReal
          = (Real.sqrt (q a).toReal * Real.sqrt (q a).toReal) * Z a := by ring
        _ = (q a).toReal * Z a := by rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
    · simp [ha]
  have hrhs1 : ∑ a : α, (Real.sqrt ((q a).toReal) * Z a) ^ 2 =
      ∑ a, (q a).toReal * (Z a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hrhs2 : ∑ a : α, (if a ∈ E then Real.sqrt ((q a).toReal) else 0) ^ 2 =
      (q.toOuterMeasure E).toReal := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ E
    · simp [ha, Real.sq_sqrt ENNReal.toReal_nonneg]
    · simp [ha]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsq : ((1 - θ) * μ) ^ 2 ≤ (∑ a, if a ∈ E then (q a).toReal * Z a else 0) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ1) hμ0) hbig 2
  calc (1 - θ) ^ 2 * μ ^ 2 = ((1 - θ) * μ) ^ 2 := by ring
    _ ≤ (∑ a, if a ∈ E then (q a).toReal * Z a else 0) ^ 2 := hsq
    _ ≤ (∑ a, (q a).toReal * (Z a) ^ 2) * (q.toOuterMeasure E).toReal := hcs

/-- **Fourth-moment anti-concentration for symmetric Binomial differences**: if
`A, B ~ Binomial(n, p)` are independent with `σ² = 2 n p (1 - p) ≥ 1`, then
`P(A - B ≥ σ / 2) ≥ 9 / 128`. -/
theorem symmBinomDiff_ge_prob_lower_bound (n : ℕ) (p : I)
    (hvar : 1 ≤ 2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :
    (9 / 128 : ℝ) ≤
      ((bernoulliPairPMF n p).toOuterMeasure
        {ω | Real.sqrt (2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) / 2 ≤
          symmBinomDiff ω}).toReal := by
  set σ2 : ℝ := 2 * (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  have hσ2_pos : 0 < σ2 := by linarith
  obtain ⟨-, hm2, -, hm4⟩ := symmBinomDiff_moments n p
  have hm2' : ∑ ω : Fin n → Bool × Bool,
      (bernoulliPairPMF n p ω).toReal * (symmBinomDiff ω) ^ 2 = σ2 := by
    rw [hm2]
    simp only [σ2]
    ring
  have hm4_le : ∑ ω : Fin n → Bool × Bool,
      (bernoulliPairPMF n p ω).toReal * ((symmBinomDiff ω) ^ 2) ^ 2 ≤ 4 * σ2 ^ 2 := by
    have hpow : ∀ ω : Fin n → Bool × Bool, ((symmBinomDiff ω) ^ 2) ^ 2 = (symmBinomDiff ω) ^ 4 :=
      fun _ => by ring
    simp only [hpow]
    rw [hm4]
    have hq0 : 0 ≤ 2 * (p : ℝ) * (1 - (p : ℝ)) := by
      have hp1 : (p : ℝ) ≤ 1 := p.2.2
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      nlinarith
    have hσ2_eq : (n : ℝ) * (2 * (p : ℝ) * (1 - (p : ℝ))) = σ2 := by simp only [σ2]; ring
    nlinarith [sq_nonneg (2 * (p : ℝ) * (1 - (p : ℝ))), hσ2_eq]
  have hpz := paley_zygmund_pmf (bernoulliPairPMF n p)
    (fun ω => (symmBinomDiff ω) ^ 2) (fun _ => sq_nonneg _) (θ := 1 / 4)
    (by norm_num) (by norm_num)
  rw [hm2'] at hpz
  have hprob_abs : (9 / 64 : ℝ) ≤
      ((bernoulliPairPMF n p).toOuterMeasure
        {ω | (1 / 4 : ℝ) * σ2 ≤ (symmBinomDiff ω) ^ 2}).toReal := by
    have h4 : (1 - (1 / 4 : ℝ)) ^ 2 * σ2 ^ 2 ≤
        (4 * σ2 ^ 2) *
          ((bernoulliPairPMF n p).toOuterMeasure
            {ω | (1 / 4 : ℝ) * σ2 ≤ (symmBinomDiff ω) ^ 2}).toReal :=
      hpz.trans (mul_le_mul_of_nonneg_right hm4_le ENNReal.toReal_nonneg)
    have hσ4 : 0 < 4 * σ2 ^ 2 := by positivity
    nlinarith
  let swap : (Fin n → Bool × Bool) ≃ (Fin n → Bool × Bool) :=
    { toFun := fun ω i => ((ω i).2, (ω i).1)
      invFun := fun ω i => ((ω i).2, (ω i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hswap_pmf (ω : Fin n → Bool × Bool) :
      (bernoulliPairPMF n p (swap ω)).toReal = (bernoulliPairPMF n p ω).toReal := by
    unfold bernoulliPairPMF
    rw [pi_apply, pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    change (((coin p).bind fun x => (coin p).map fun y => (x, y)) ((ω i).2, (ω i).1)).toReal =
      (((coin p).bind fun x => (coin p).map fun y => (x, y)) ((ω i).1, (ω i).2)).toReal
    rw [pairPMF_apply_toReal, pairPMF_apply_toReal, mul_comm]
  have hswap_diff (ω : Fin n → Bool × Bool) : symmBinomDiff (swap ω) = -symmBinomDiff ω := by
    unfold symmBinomDiff symmStep
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [swap]
  set Epos : Set (Fin n → Bool × Bool) := {ω | Real.sqrt σ2 / 2 ≤ symmBinomDiff ω}
  set Eneg : Set (Fin n → Bool × Bool) := {ω | Real.sqrt σ2 / 2 ≤ -symmBinomDiff ω}
  have hsymm : ((bernoulliPairPMF n p).toOuterMeasure Eneg).toReal =
      ((bernoulliPairPMF n p).toOuterMeasure Epos).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    refine Fintype.sum_equiv swap _ _ fun ω => ?_
    rw [hswap_pmf]
    simp only [Epos, Eneg, Set.mem_ofPred_eq, hswap_diff]
  have hcover : {ω | (1 / 4 : ℝ) * σ2 ≤ (symmBinomDiff ω) ^ 2} ⊆ Epos ∪ Eneg := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hsq : (Real.sqrt σ2 / 2) ^ 2 ≤ (symmBinomDiff ω) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hσ2_pos.le]
      linarith
    have habs : Real.sqrt σ2 / 2 ≤ |symmBinomDiff ω| := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at h1
    rcases le_abs.mp habs with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hunion : ((bernoulliPairPMF n p).toOuterMeasure
        {ω | (1 / 4 : ℝ) * σ2 ≤ (symmBinomDiff ω) ^ 2}).toReal ≤
      ((bernoulliPairPMF n p).toOuterMeasure Epos).toReal +
        ((bernoulliPairPMF n p).toOuterMeasure Eneg).toReal :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hcover)).trans
      (ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _))
  linarith

/-! ### Semantic API lemmas for `bernoulliSamplePMF`, `bernoulliPairPMF`, and `sampleCount` -/

/-- Filtered cardinality formula for `sampleCount`. -/
theorem sampleCount_eq_card {m : ℕ} (s : Finset (Fin m)) (ω : Fin m → Bool) :
    sampleCount s ω = (s.filter fun i => ω i = true).card := by rfl

/-- On the all-`true` sample, `sampleCount s (fun _ => true) = s.card`. -/
theorem sampleCount_const_true {m : ℕ} (s : Finset (Fin m)) :
    sampleCount s (fun _ => true) = s.card := by
  simp [sampleCount]

/-- Total sampled count equals `sampleCount Finset.univ`. -/
theorem totalSampled_eq_sampleCount {m : ℕ} (ω : Fin m → Bool) :
    totalSampled ω = sampleCount Finset.univ ω := by rfl

/-- Product formula for `bernoulliSamplePMF`. -/
theorem bernoulliSamplePMF_apply (m : ℕ) (p : I) (ω : Fin m → Bool) :
    bernoulliSamplePMF m p ω = ∏ i : Fin m, coin p (ω i) := by
  simp [bernoulliSamplePMF, pi_apply]

/-- When `p = 1`, `bernoulliSamplePMF m 1` is the point mass on `fun _ => true`. -/
theorem bernoulliSamplePMF_one (m : ℕ) :
    bernoulliSamplePMF m 1 = PMF.pure (fun _ => true) := by
  have hcoin1 : coin (1 : I) = PMF.pure true := by
    ext b
    cases b <;> simp [coin_apply]
  ext ω
  rw [bernoulliSamplePMF_apply, hcoin1, PMF.pure_apply]
  by_cases h : ω = fun _ => true
  · subst h; simp
  · have hex : ∃ i, ω i ≠ true := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

/-- Single-coordinate marginal of `bernoulliSamplePMF m p` is `coin p`. -/
theorem bernoulliSamplePMF_map_eval (m : ℕ) (p : I) (i : Fin m) :
    (bernoulliSamplePMF m p).map (fun ω => ω i) = coin p := by
  simp [bernoulliSamplePMF]

/-- Product formula for `bernoulliPairPMF`. -/
theorem bernoulliPairPMF_apply (n : ℕ) (p : I) (ω : Fin n → Bool × Bool) :
    bernoulliPairPMF n p ω = ∏ i : Fin n, coin p (ω i).1 * coin p (ω i).2 := by
  unfold bernoulliPairPMF
  rw [pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  rcases h : ω i with ⟨a, b⟩
  cases a <;> cases b <;> simp [PMF.map_apply, tsum_fintype]

/-- Difference-of-sums formula for `symmBinomDiff`. -/
theorem symmBinomDiff_eq_sub {n : ℕ} (ω : Fin n → Bool × Bool) :
    symmBinomDiff ω =
      (∑ i : Fin n, if (ω i).1 = true then (1 : ℝ) else 0) -
        ∑ i : Fin n, if (ω i).2 = true then (1 : ℝ) else 0 := by
  unfold symmBinomDiff symmStep
  rw [← Finset.sum_sub_distrib]

/-- Lower-bound projection of `SamplingRangeGood`: if `rangeCount x a b ≥ 4 * T`, then
`sampledRangeCount x a b ω / p ≥ 2 * T`. -/
theorem SamplingRangeGood.lower {N m : ℕ} {x : Fin m → ℕ} {T p : ℝ} {ω : Fin m → Bool}
    (h : SamplingRangeGood N x T p ω) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hge : 4 * T ≤ (rangeCount x a b : ℝ)) :
    2 * T ≤ (sampledRangeCount x a b ω : ℝ) / p :=
  (h a b ha hab hb).1 hge

/-- Upper-bound projection of `SamplingRangeGood`: if `rangeCount x a b ≤ T / 8`, then
`sampledRangeCount x a b ω / p ≤ T`. -/
theorem SamplingRangeGood.upper {N m : ℕ} {x : Fin m → ℕ} {T p : ℝ} {ω : Fin m → Bool}
    (h : SamplingRangeGood N x T p ω) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N)
    (hle : (rangeCount x a b : ℝ) ≤ T / 8) :
    (sampledRangeCount x a b ω : ℝ) / p ≤ T :=
  (h a b ha hab hb).2 hle

end Papers.arxiv_2403_19867
