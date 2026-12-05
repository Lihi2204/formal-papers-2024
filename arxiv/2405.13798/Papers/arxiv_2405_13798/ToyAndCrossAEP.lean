module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v1), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2405_13798.Defs
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Toy Cross-AEP, Non-Stationary Independent AEP, and Mean Perplexity-Entropy Identity

Formalization of the infinite-horizon Bayes factorization, the IID empirical-distribution and
cross-entropy identities, the Simple Cross-AEP, the Generalized AEP for non-stationary independent
token models, and the exact equality of expected log-perplexity, expected empirical entropy, and
per-token prefix entropy in *Slaves to the Law of Large Numbers: An Asymptotic Equipartition
Property for Perplexity in Generative Language Models* (`arXiv:2405.13798v1`,
`theory.tex`), verified under standard Lean axioms.

## Main declarations

- `bayes_factorization_infinite`: infinite-horizon Bayes converse factorization realizing any
  projective sequence of finite-prefix `PMF`s via a `SequentialModel` and its Ionescu–Tulcea
  trajectory measure.
- `tokenCount`, `empiricalPMF`, `toMeasure_empiricalPMF_eq_empiricalMeasureOfFintype`,
  `logPerplexity_iid_eq_crossEntropyBase2`, `entropy_empiricalPMF_le_logPerplexity_iid`,
  `entropy_empiricalPMF_eq_logPerplexity_iid_iff`: empirical token counts and empirical `PMF`
  bridged to `TauCeti.Probability.empiricalMeasureOfFintype`, with exact IID log-perplexity and
  Gibbs optimality identities.
- `ae_tendsto_tokenCount_div`, `prop_classical_aep1`, `iid_logPerplexity_tendsto_ae`,
  `cross_aep_limit_le`, `eventually_logPerplexity_iid_lt_of_ne`: almost-sure convergence of
  empirical token frequencies, the Simple Cross-AEP, and asymptotic perplexity optimality.
- `indepAvgEntropy`, `indep_entropy_bdd_automatic`, `prop_classical_aep2`,
  `prop_classical_aep2_prefixPMF`, `prop_classical_aep2_tendstoInMeasure`: average token entropy
  and the Generalized AEP in probability for non-stationary independent models.
- `expect_logPerplexity_eq_inv_mul_entropy`, `expect_empiricalEntropy_eq_inv_mul_entropy`,
  `expect_logPerplexity_eq_expect_empiricalEntropy`: exact identity between expected
  log-perplexity, expected empirical entropy, and normalized Shannon entropy of `M.prefixPMF N`.

## Source correspondence

- `theory.tex`:
  - Infinite-horizon Bayes factorization (Remark, line 16): `bayes_factorization_infinite`.
  - Toy IID empirical distribution and cross-entropy: `tokenCount`, `empiricalPMF`,
    `toMeasure_empiricalPMF_eq_empiricalMeasureOfFintype`,
    `logPerplexity_iid_eq_crossEntropyBase2`, `entropy_empiricalPMF_le_logPerplexity_iid`,
    `entropy_empiricalPMF_eq_logPerplexity_iid_iff`.
  - Proposition 1.1:
    `ae_tendsto_tokenCount_div`, `prop_classical_aep1`, `iid_logPerplexity_tendsto_ae`,
    `cross_aep_limit_le`, `eventually_logPerplexity_iid_lt_of_ne`.
  - Proposition 1.2 (`\label{prop_classical_aep2}`, lines 73–79): `indepAvgEntropy`,
    `indep_entropy_bdd_automatic`, `prop_classical_aep2`, `prop_classical_aep2_prefixPMF`,
    `prop_classical_aep2_tendstoInMeasure`.
  - Expected log-perplexity and empirical entropy (`\label{eq:ehm}`, lines 115–118):
    `expect_logPerplexity_eq_inv_mul_entropy`, `expect_empiricalEntropy_eq_inv_mul_entropy`,
    `expect_logPerplexity_eq_expect_empiricalEntropy`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level errata.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Infinite-Horizon Bayes Factorization -/

section InfiniteBayesFactorization

/-- Infinite-horizon Bayes-rule converse factorization at the `PMF` level: any projective family
`p : (n : ℕ) → PMF (Fin n → 𝒴)` satisfying `(p (n + 1)).map Fin.init = p n` is realized as
`M.prefixPMF` for a sequential generative model `M`. -/
theorem bayes_factorization_infinite_prefixPMF {𝒴 : Type*} [Nonempty 𝒴]
    (p : (n : ℕ) → PMF (Fin n → 𝒴)) (hproj : ∀ n, (p (n + 1)).map Fin.init = p n) :
    ∃ M : SequentialModel 𝒴, ∀ n, M.prefixPMF n = p n := by
  classical
  let nextCond : (k : ℕ) → (Fin k → 𝒴) → PMF 𝒴 := fun k pref ↦
    if hpos : p k pref ≠ 0 then
      ((p (k + 1)).fiberCond Fin.init pref (by rw [hproj k]; exact hpos)).map
        (fun z ↦ z (Fin.last k))
    else PMF.pure (Classical.arbitrary 𝒴)
  refine ⟨⟨nextCond⟩, fun n ↦ ?_⟩
  induction n with
  | zero =>
    ext y
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    subst hy
    have h1 : p 0 Fin.elim0 = 1 := by
      have hsum := (p 0).tsum_coe
      rw [tsum_fintype, Finset.univ_unique] at hsum
      simpa [Subsingleton.elim (default : Fin 0 → 𝒴) Fin.elim0] using hsum
    simp [h1]
  | succ m ih =>
    ext y
    rw [SequentialModel.prefixPMF_succ_apply, ih]
    dsimp only [nextCond]
    by_cases hpos : p m (Fin.init y) = 0
    · have hmap0 : ((p (m + 1)).map Fin.init) (Fin.init y) = 0 := by rw [hproj m]; exact hpos
      rw [PMF.map_apply, tsum_eq_zero_iff] at hmap0
      have hy0 : p (m + 1) y = 0 := by simpa using hmap0 y
      exact (mul_eq_zero_of_left hpos _).trans hy0.symm
    · rw [dite_eq_left hpos]
      have hfib_nonzero : (p (m + 1)).map Fin.init (Fin.init y) ≠ 0 := by
        rw [hproj m]; exact hpos
      have hmap_val :
          (((p (m + 1)).fiberCond Fin.init (Fin.init y) hfib_nonzero).map
            (fun z ↦ z (Fin.last m))) (y (Fin.last m)) =
            (p m (Fin.init y))⁻¹ * p (m + 1) y := by
        rw [PMF.map_apply, tsum_eq_single y]
        · rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp), hproj m, mul_comm]; simp
        · intro z hz
          by_cases hinit : Fin.init z = Fin.init y
          · have hlast : z (Fin.last m) ≠ y (Fin.last m) := fun hl ↦
              hz (by rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self y, hinit, hl])
            simp [hlast.symm]
          · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hinit]
      rw [hmap_val, ← mul_assoc, ENNReal.mul_inv_cancel hpos ((p m).apply_ne_top _), one_mul]

/-- Infinite-horizon Bayes-rule converse factorization: for any projective sequence of finite-prefix
laws `p : (n : ℕ) → PMF (Fin n → 𝒴)` satisfying `(p (n + 1)).map Fin.init = p n`, there exists a
sequential model `M : SequentialModel 𝒴` whose prefix laws and Ionescu–Tulcea trajectory marginals
agree with `p` at every finite horizon `n`. -/
theorem bayes_factorization_infinite {𝒴 : Type*} [Countable 𝒴] [Nonempty 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (p : (n : ℕ) → PMF (Fin n → 𝒴))
    (hproj : ∀ n, (p (n + 1)).map Fin.init = p n) :
    ∃ M : SequentialModel 𝒴,
      (∀ n, M.prefixPMF n = p n) ∧ (∀ n, M.seqMeasure.map (takePrefix n) = (p n).toMeasure) := by
  obtain ⟨M, hM⟩ := bayes_factorization_infinite_prefixPMF p hproj
  exact ⟨M, hM, fun n ↦ by rw [M.seqMeasure_map_takePrefix n, hM n]⟩

end InfiniteBayesFactorization

/-! ### 2. Empirical Distribution and Cross-Entropy Identities -/

section EmpiricalDistribution

variable {𝒴 : Type*}

/-- Number of occurrences $n_\mathbf{A}(y) = |\{k : a_k = y\}|$ of token `y` in a length-`n`
string `a : Fin n → 𝒴`. -/
def tokenCount {n : ℕ} (a : Fin n → 𝒴) (y : 𝒴) : ℕ :=
  (@Finset.filter (Fin n) (fun k ↦ a k = y) (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `tokenCount`. -/
lemma tokenCount_def {n : ℕ} (a : Fin n → 𝒴) (y : 𝒴) :
    tokenCount a y =
      (@Finset.filter (Fin n) (fun k ↦ a k = y) (Classical.decPred _) Finset.univ).card := by rfl

@[simp] lemma tokenCount_zero (a : Fin 0 → 𝒴) (y : 𝒴) : tokenCount a y = 0 := by
  classical
  simp [tokenCount_def]

/-- Indicator-sum representation of `tokenCount` over `Fin n`. -/
theorem tokenCount_eq_sum_indicator {n : ℕ} (a : Fin n → 𝒴) (y : 𝒴) :
    (tokenCount a y : ℝ) = ∑ k : Fin n, ({y} : Set 𝒴).indicator (1 : 𝒴 → ℝ) (a k) := by
  classical
  rw [tokenCount_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : a k = y <;> simp [h]

/-- Indicator-sum representation of `tokenCount` along `takePrefix N ω` over `Finset.range N`. -/
theorem tokenCount_takePrefix_eq_sum_range (ω : ℕ → 𝒴) (N : ℕ) (y : 𝒴) :
    (tokenCount (takePrefix N ω) y : ℝ) =
      ∑ k ∈ Finset.range N, ({y} : Set 𝒴).indicator (1 : 𝒴 → ℝ) (ω k) := by
  rw [tokenCount_eq_sum_indicator]
  simp only [takePrefix_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ({y} : Set 𝒴).indicator (1 : 𝒴 → ℝ) (ω k)) N

/-- Fiberwise summation identity grouping a sum over positions `k : Fin n` by token value `y : 𝒴`.
-/
theorem sum_fin_eq_sum_tokenCount_mul [Fintype 𝒴] {n : ℕ} (a : Fin n → 𝒴) (f : 𝒴 → ℝ) :
    ∑ k : Fin n, f (a k) = ∑ y : 𝒴, (tokenCount a y : ℝ) * f y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset 𝒴)) (g := a) (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ f (a k))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hconst : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y), f (a k) =
      ∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y), f y :=
    Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, tokenCount_def]

/-- Total token counts across the finite alphabet `𝒴` sum to the string length `n`. -/
@[simp] theorem sum_tokenCount [Fintype 𝒴] {n : ℕ} (a : Fin n → 𝒴) :
    ∑ y : 𝒴, tokenCount a y = n := by
  have h := sum_fin_eq_sum_tokenCount_mul a (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

private lemma sum_tokenCount_div_eq_one [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) :
    ∑ y : 𝒴, (tokenCount a y : ℝ≥0∞) / (n : ℝ≥0∞) = 1 := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : ∑ y : 𝒴, (tokenCount a y : ℝ≥0∞) = (n : ℝ≥0∞) := by exact_mod_cast sum_tokenCount a
  rw [hsum, ENNReal.mul_inv_cancel hn0 hntop]

/-- Empirical token probability mass function $p_\mathbf{A}(y) = n_\mathbf{A}(y) / n$ of a nonempty
string `a : Fin n → 𝒴` (`0 < n`) on a finite alphabet `𝒴`. -/
def empiricalPMF [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) : PMF 𝒴 :=
  PMF.ofFintype (fun y ↦ (tokenCount a y : ℝ≥0∞) / (n : ℝ≥0∞)) (sum_tokenCount_div_eq_one hn a)

/-- Unapplied definitional unfolding of `empiricalPMF`. -/
lemma empiricalPMF_def [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) :
    (empiricalPMF hn a : 𝒴 → ℝ≥0∞) = fun y ↦ (tokenCount a y : ℝ≥0∞) / (n : ℝ≥0∞) := by
  ext y; simp [empiricalPMF]

/-- Pointwise evaluation of `empiricalPMF`. -/
@[simp] lemma empiricalPMF_apply [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) (y : 𝒴) :
    empiricalPMF hn a y = (tokenCount a y : ℝ≥0∞) / (n : ℝ≥0∞) := by
  simp [empiricalPMF]

/-- Real-valued evaluation of `empiricalPMF`: `(empiricalPMF hn a y).toReal = n_A(y) / n`. -/
theorem toReal_empiricalPMF [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) (y : 𝒴) :
    (empiricalPMF hn a y).toReal = (tokenCount a y : ℝ) / (n : ℝ) := by
  simp [ENNReal.toReal_div]

/-- A token `y` lies in `(empiricalPMF hn a).support` iff `y` occurs at least once in `a`. -/
theorem mem_support_empiricalPMF_iff [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴)
    (y : 𝒴) : y ∈ (empiricalPMF hn a).support ↔ ∃ k : Fin n, a k = y := by
  classical
  have hinv : ((n : ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  rw [PMF.mem_support_iff, empiricalPMF_apply, div_eq_mul_inv, mul_ne_zero_iff,
    and_iff_left hinv, Nat.cast_ne_zero, tokenCount_def, Finset.card_ne_zero,
    Finset.filter_nonempty_iff]
  simp

/-- Any positive-probability string under `SequentialModel.iid α` has empirical support contained
in `α.support`. -/
theorem support_empiricalPMF_subset_of_prefixPMF_iid_ne_zero [Fintype 𝒴] {n : ℕ} (hn : 0 < n)
    {α : PMF 𝒴} {a : Fin n → 𝒴} (hpos : (SequentialModel.iid α).prefixPMF n a ≠ 0) :
    (empiricalPMF hn a).support ⊆ α.support := by
  intro y hy
  obtain ⟨k, rfl⟩ := (mem_support_empiricalPMF_iff hn a y).1 hy
  simpa using ((SequentialModel.iid α).prefixPMF_ne_zero_iff n a).1 hpos k

/-- Bridge from `empiricalPMF` to `TauCeti.Probability.empiricalFiniteMeasure` for any `0 < n`. -/
theorem toMeasure_empiricalPMF_eq_empiricalFiniteMeasure [Fintype 𝒴] [MeasurableSpace 𝒴]
    {n : ℕ} (hn : 0 < n) (a : Fin n → 𝒴) :
    (empiricalPMF hn a).toMeasure = (TauCeti.Probability.empiricalFiniteMeasure a : Measure 𝒴) := by
  classical
  ext s hs
  rw [PMF.toMeasure_apply _ hs, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
    tsum_fintype, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset 𝒴)) (g := a) (fun _ _ ↦ Finset.mem_univ _)
    (fun k ↦ s.indicator (1 : 𝒴 → ℝ≥0∞) (a k)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hys : y ∈ s
  · have hconst : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y),
        s.indicator (1 : 𝒴 → ℝ≥0∞) (a k) = (tokenCount a y : ℝ≥0∞) := by
      have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y),
          s.indicator (1 : 𝒴 → ℝ≥0∞) (a k) = 1 := fun k hk ↦ by
        rw [(Finset.mem_filter.1 hk).2, Set.indicator_of_mem hys, Pi.one_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, tokenCount_def, nsmul_one]
    rw [Set.indicator_of_mem hys, empiricalPMF_apply, hconst, div_eq_mul_inv, mul_comm]
  · have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a k = y),
        s.indicator (1 : 𝒴 → ℝ≥0∞) (a k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2, Set.indicator_of_notMem hys]
    rw [Set.indicator_of_notMem hys, h0, mul_zero]

/-- Bridge from `empiricalPMF` to `TauCeti.Probability.empiricalMeasureOfFintype` for nonempty
finite horizon `[NeZero n]`. -/
theorem toMeasure_empiricalPMF_eq_empiricalMeasureOfFintype [Fintype 𝒴] [MeasurableSpace 𝒴]
    {n : ℕ} [NeZero n] (a : Fin n → 𝒴) :
    (empiricalPMF (NeZero.pos n) a).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype a : Measure 𝒴) := by
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype]
  exact toMeasure_empiricalPMF_eq_empiricalFiniteMeasure (NeZero.pos n) a

/-- Bridge from `empiricalPMF` along `takePrefix (n + 1) ω` to
`TauCeti.Probability.empiricalMeasure`. -/
theorem toMeasure_empiricalPMF_takePrefix_succ_eq_empiricalMeasure [Fintype 𝒴] [MeasurableSpace 𝒴]
    (ω : ℕ → 𝒴) (n : ℕ) :
    (empiricalPMF (Nat.succ_pos n) (takePrefix (n + 1) ω)).toMeasure =
      (TauCeti.Probability.empiricalMeasure ω n : Measure 𝒴) := by
  ext s hs
  rw [toMeasure_empiricalPMF_eq_empiricalMeasureOfFintype (takePrefix (n + 1) ω),
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
    TauCeti.Probability.empiricalMeasure_apply hs, Fintype.card_fin]
  congr 1
  simp only [takePrefix_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ s.indicator (1 : 𝒴 → ℝ≥0∞) (ω k)) (n + 1)

/-- Exact identity between the log-perplexity of `a : Fin n → 𝒴` under an IID model `β` and the
base-$2$ cross-entropy `crossEntropyBase2 (empiricalPMF hn a) β`. -/
theorem logPerplexity_iid_eq_crossEntropyBase2 [Fintype 𝒴] {n : ℕ} (hn : 0 < n) (β : PMF 𝒴)
    (a : Fin n → 𝒴) :
    (SequentialModel.iid β).logPerplexity a = crossEntropyBase2 (empiricalPMF hn a) β := by
  rw [SequentialModel.logPerplexity_def, crossEntropyBase2_def]
  simp only [SequentialModel.condDistAt_iid]
  rw [sum_fin_eq_sum_tokenCount_mul a (fun y ↦ Real.logb 2 (β y).toReal), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [toReal_empiricalPMF hn a y]; ring

/-- For any positive-probability string under `SequentialModel.iid β`, `logb 2` of the perplexity
equals the genuine `pmfCrossEntropy` divided by `log 2`. -/
theorem logb_perplexity_iid_eq_toReal_pmfCrossEntropy_div_log_two [Fintype 𝒴] {n : ℕ} (hn : 0 < n)
    {β : PMF 𝒴} {a : Fin n → 𝒴} (hpos : (SequentialModel.iid β).prefixPMF n a ≠ 0) :
    Real.logb 2 ((SequentialModel.iid β).perplexity a) =
      (InformationTheory.pmfCrossEntropy (empiricalPMF hn a) β).toReal / Real.log 2 := by
  rw [(SequentialModel.iid β).logb_perplexity a hpos, logPerplexity_iid_eq_crossEntropyBase2 hn β a,
    crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two
      (support_empiricalPMF_subset_of_prefixPMF_iid_ne_zero hn hpos)]

/-- Gibbs lower bound for IID log-perplexity: when `(empiricalPMF hn a).support ⊆ α.support`,
the empirical entropy `H_2(p_A)` does not exceed `l_A(a)`. -/
theorem entropy_empiricalPMF_le_logPerplexity_iid [Fintype 𝒴] {n : ℕ} (hn : 0 < n) {α : PMF 𝒴}
    {a : Fin n → 𝒴} (hsub : (empiricalPMF hn a).support ⊆ α.support) :
    InformationTheory.pmfEntropyBase 2 (empiricalPMF hn a) ≤
      (SequentialModel.iid α).logPerplexity a := by
  rw [logPerplexity_iid_eq_crossEntropyBase2 hn α a]
  exact pmfEntropyBase_two_le_crossEntropyBase2 hsub

/-- Characterization of equality in the IID Gibbs bound: when
`(empiricalPMF hn a).support ⊆ α.support`, `H_2(p_A) = l_A(a)` holds iff `empiricalPMF hn a = α`.
-/
theorem entropy_empiricalPMF_eq_logPerplexity_iid_iff [Fintype 𝒴] {n : ℕ} (hn : 0 < n)
    {α : PMF 𝒴} {a : Fin n → 𝒴} (hsub : (empiricalPMF hn a).support ⊆ α.support) :
    InformationTheory.pmfEntropyBase 2 (empiricalPMF hn a) =
      (SequentialModel.iid α).logPerplexity a ↔ empiricalPMF hn a = α := by
  rw [logPerplexity_iid_eq_crossEntropyBase2 hn α a]
  exact pmfEntropyBase_two_eq_crossEntropyBase2_iff hsub

/-- Gibbs lower bound for any positive-probability string drawn from `SequentialModel.iid α`. -/
theorem entropy_empiricalPMF_le_logPerplexity_iid_of_prefixPMF_ne_zero [Fintype 𝒴] {n : ℕ}
    (hn : 0 < n) {α : PMF 𝒴} {a : Fin n → 𝒴}
    (hpos : (SequentialModel.iid α).prefixPMF n a ≠ 0) :
    InformationTheory.pmfEntropyBase 2 (empiricalPMF hn a) ≤
      (SequentialModel.iid α).logPerplexity a :=
  entropy_empiricalPMF_le_logPerplexity_iid hn
    (support_empiricalPMF_subset_of_prefixPMF_iid_ne_zero hn hpos)

end EmpiricalDistribution

/-! ### 3. Product-Measure Structure and Simple Cross-AEP -/

section ProductAndCrossAEP

/-- An IID sequential model is the constant-distribution specialization of `SequentialModel.indep`.
-/
theorem SequentialModel.iid_eq_indep {𝒴 : Type*} (α : PMF 𝒴) :
    SequentialModel.iid α = SequentialModel.indep (fun _ ↦ α) := by
  ext n pref y; simp

section CountableAlphabet

variable {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Bridge from `(PMF.pi p).toMeasure` to `Measure.pi (fun i ↦ (p i).toMeasure)` on a finite index
type and countable alphabet. -/
theorem toMeasure_pi_eq_measure_pi {ι : Type*} [Fintype ι] (p : ι → PMF 𝒴) :
    (PMF.pi p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have hsing : ({y} : Set (ι → 𝒴)) = Set.univ.pi (fun i ↦ {y i}) := by ext z; simp [funext_iff]
  rw [PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), PMF.pi_apply, hsing,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton _ (y i) (measurableSet_singleton (y i))).symm

/-- Under `SequentialModel.indep α`, the length-`N` prefix law on `Fin N → 𝒴` is the product
measure `Measure.pi (fun k : Fin N ↦ (α k.val).toMeasure)`. -/
theorem indep_seqMeasure_map_takePrefix_eq_pi (α : ℕ → PMF 𝒴) (N : ℕ) :
    (SequentialModel.indep α).seqMeasure.map (takePrefix N) =
      Measure.pi (fun k : Fin N ↦ (α k.val).toMeasure) := by
  rw [(SequentialModel.indep α).seqMeasure_map_takePrefix N, SequentialModel.prefixPMF_indep,
    toMeasure_pi_eq_measure_pi]

/-- Marginal law of coordinate `i` under `(SequentialModel.indep α).seqMeasure` is
`(α i).toMeasure`. -/
theorem indep_seqMeasure_map_eval (α : ℕ → PMF 𝒴) (i : ℕ) :
    (SequentialModel.indep α).seqMeasure.map (fun ω : ℕ → 𝒴 ↦ ω i) = (α i).toMeasure := by
  have hcomp : (fun ω : ℕ → 𝒴 ↦ ω i) =
      (Function.eval (Fin.last i) : (Fin (i + 1) → 𝒴) → 𝒴) ∘ takePrefix (i + 1) := by
    ext ω; simp [takePrefix_apply]
  rw [hcomp, ← Measure.map_map (measurable_pi_apply (Fin.last i)) (measurable_takePrefix (i + 1)),
    indep_seqMeasure_map_takePrefix_eq_pi α (i + 1)]
  exact (measurePreserving_eval (fun k : Fin (i + 1) ↦ (α k.val).toMeasure) (Fin.last i)).map_eq

/-- Distinct coordinates `ω i` and `ω j` (`i ≠ j`) are independent under
`(SequentialModel.indep α).seqMeasure`. -/
theorem indep_seqMeasure_indepFun_eval (α : ℕ → PMF 𝒴) {i j : ℕ} (hij : i ≠ j) :
    (fun ω : ℕ → 𝒴 ↦ ω i) ⟂ᵢ[(SequentialModel.indep α).seqMeasure] (fun ω : ℕ → 𝒴 ↦ ω j) := by
  let N := max i j + 1
  let i' : Fin N := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let j' : Fin N := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.val h)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable,
    indep_seqMeasure_map_eval α i, indep_seqMeasure_map_eval α j]
  have hpair : (fun ω : ℕ → 𝒴 ↦ (ω i, ω j)) =
      (fun z : Fin N → 𝒴 ↦ (z i', z j')) ∘ takePrefix N := by
    ext ω <;> simp [takePrefix_apply, i', j']
  rw [hpair, ← Measure.map_map ((measurable_pi_apply i').prodMk (measurable_pi_apply j'))
    (measurable_takePrefix N), indep_seqMeasure_map_takePrefix_eq_pi α N]
  exact (TauCeti.measurePreserving_eval_pair
    (fun k : Fin N ↦ (α k.val).toMeasure) hij').map_eq

/-- Almost surely under any sequential model `M.seqMeasure`, every finite prefix has nonzero
probability `M.prefixPMF N (takePrefix N ω) ≠ 0`. -/
theorem SequentialModel.ae_forall_prefixPMF_ne_zero (M : SequentialModel 𝒴) :
    ∀ᵐ ω ∂M.seqMeasure, ∀ N : ℕ, M.prefixPMF N (takePrefix N ω) ≠ 0 := by
  rw [ae_all_iff]
  intro N
  have hzero : M.seqMeasure {ω | M.prefixPMF N (takePrefix N ω) = 0} = 0 := by
    have hpre : {ω : ℕ → 𝒴 | M.prefixPMF N (takePrefix N ω) = 0} =
        takePrefix N ⁻¹' {y : Fin N → 𝒴 | M.prefixPMF N y = 0} := rfl
    rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
      M.seqMeasure_map_takePrefix N, PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    exact tsum_eq_zero_iff.2 fun y ↦ by by_cases hy : M.prefixPMF N y = 0 <;> simp [hy]
  exact ae_iff.2 (by simpa using hzero)

/-- Almost surely under `(SequentialModel.iid α).seqMeasure`, every token `ω k` lies in
`α.support`. -/
theorem ae_forall_mem_support_iid (α : PMF 𝒴) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure, ∀ k : ℕ, ω k ∈ α.support := by
  rw [ae_all_iff]
  intro k
  have hzero : (SequentialModel.iid α).seqMeasure {ω | ω k ∉ α.support} = 0 := by
    have hpre : {ω : ℕ → 𝒴 | ω k ∉ α.support} = (fun ω : ℕ → 𝒴 ↦ ω k) ⁻¹' (α.support)ᶜ := rfl
    rw [hpre, SequentialModel.iid_eq_indep, ← Measure.map_apply (measurable_pi_apply k)
      MeasurableSet.of_discrete, indep_seqMeasure_map_eval (fun _ ↦ α) k,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete]
    refine tsum_eq_zero_iff.2 fun y ↦ ?_
    by_cases hy : y ∈ α.support
    · simp [hy]
    · have hy0 : α y = 0 := by simpa [PMF.mem_support_iff] using hy
      simp [hy, hy0]
  exact ae_iff.2 (by simpa using hzero)

/-- When `α.support ⊆ β.support`, almost surely under `(SequentialModel.iid α).seqMeasure`, every
prefix has positive probability under `SequentialModel.iid β` as well (so `logb 2` never hits zero).
-/
theorem ae_forall_prefixPMF_iid_ne_zero {α β : PMF 𝒴} (hsub : α.support ⊆ β.support) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      ∀ N : ℕ, (SequentialModel.iid β).prefixPMF N (takePrefix N ω) ≠ 0 := by
  filter_upwards [ae_forall_mem_support_iid α] with ω hω N
  rw [SequentialModel.prefixPMF_ne_zero_iff]
  exact fun k ↦ by simpa [PMF.mem_support_iff] using hsub (hω k.val)

end CountableAlphabet

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section FiniteAlphabet

variable {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Strong Law of Large Numbers for empirical token frequencies: under `(SequentialModel.iid α)`,
`tokenCount (takePrefix N ω) y / N` converges almost surely to `(α y).toReal` for every `y : 𝒴`. -/
theorem ae_tendsto_tokenCount_div (α : PMF 𝒴) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      ∀ y : 𝒴, Tendsto
        (fun N : ℕ ↦ (tokenCount (takePrefix N ω) y : ℝ) / (N : ℝ))
        atTop (𝓝 (α y).toReal) := by
  cases nonempty_fintype 𝒴
  classical
  rw [eventually_all]
  intro y
  let μ : Measure (ℕ → 𝒴) := (SequentialModel.iid α).seqMeasure
  have hiid := SequentialModel.iid_eq_indep α
  let φ : 𝒴 → ℝ := ({y} : Set 𝒴).indicator (1 : 𝒴 → ℝ)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  let X : ℕ → (ℕ → 𝒴) → ℝ := fun k ω ↦ φ (ω k)
  have hmap : ∀ k : ℕ, μ.map (fun ω ↦ ω k) = α.toMeasure := fun k ↦ by
    simpa [μ, hiid] using indep_seqMeasure_map_eval (fun _ ↦ α) k
  have hident_coord : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → 𝒴 ↦ ω k) (fun ω ↦ ω 0) μ μ :=
    fun k ↦
      { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by rw [hmap k, hmap 0] }
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ := fun k ↦ (hident_coord k).comp hφ_meas
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) := fun i j hij ↦ by
    have hcoord : (fun ω : ℕ → 𝒴 ↦ ω i) ⟂ᵢ[μ] (fun ω : ℕ → 𝒴 ↦ ω j) := by
      simpa [μ, hiid] using indep_seqMeasure_indepFun_eval (fun _ ↦ α) hij
    exact hcoord.comp hφ_meas hφ_meas
  have hint : Integrable (X 0) μ := by
    refine Integrable.of_bound (hφ_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases h : ω 0 = y <;> simp [X, φ, h]
  have hmean : μ[X 0] = (α y).toReal := by
    change ∫ ω, φ (ω 0) ∂μ = (α y).toReal
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hφ_meas.aestronglyMeasurable,
      hmap 0, PMF.integral_eq_sum]
    rw [Finset.sum_eq_single y]
    · simp [φ]
    · intro z _ hzy; simp [φ, hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hslln := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  exact hω.congr fun N ↦ by rw [tokenCount_takePrefix_eq_sum_range]

/-- When `α.support ⊆ β.support`, `logb 2 ((SequentialModel.iid β).perplexity (takePrefix N ω))`
never hits zero-probability totalizations almost surely and converges to the genuine base-$2$
cross-entropy `(pmfCrossEntropy α β).toReal / log 2`. -/
theorem cross_logb_perplexity_tendsto_ae {α β : PMF 𝒴} (hsub : α.support ⊆ β.support) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      Tendsto (fun N : ℕ ↦ Real.logb 2 ((SequentialModel.iid β).perplexity (takePrefix N ω)))
        atTop (𝓝 ((InformationTheory.pmfCrossEntropy α β).toReal / Real.log 2)) := by
  cases nonempty_fintype 𝒴
  rw [← crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two hsub]
  filter_upwards [ae_forall_prefixPMF_iid_ne_zero hsub, ae_tendsto_tokenCount_div α] with ω hpos hω
  have hsum : Tendsto
      (fun N : ℕ ↦ ∑ y : 𝒴,
        -((tokenCount (takePrefix N ω) y : ℝ) / (N : ℝ)) * Real.logb 2 (β y).toReal)
      atTop (𝓝 (crossEntropyBase2 α β)) := by
    rw [crossEntropyBase2_def]
    exact tendsto_finset_sum_atTop _ fun y _ ↦ ((hω y).neg).mul_const (Real.logb 2 (β y).toReal)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [(SequentialModel.iid β).logb_perplexity (takePrefix N ω) (hpos N),
    logPerplexity_iid_eq_crossEntropyBase2 hN β (takePrefix N ω), crossEntropyBase2_def]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [toReal_empiricalPMF hN (takePrefix N ω) y]

end FiniteAlphabet

section FintypeAlphabet

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Cross-perplexity almost-sure convergence: when `α.support ⊆ β.support`, the log-perplexity of
prefixes drawn from `SequentialModel.iid α` evaluated under `SequentialModel.iid β` converges
almost surely to `crossEntropyBase2 α β`. -/
theorem cross_logPerplexity_tendsto_ae {α β : PMF 𝒴} (hsub : α.support ⊆ β.support) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid β).logPerplexity (takePrefix N ω))
        atTop (𝓝 (crossEntropyBase2 α β)) := by
  have hlim := cross_logb_perplexity_tendsto_ae hsub
  rw [← crossEntropyBase2_eq_toReal_pmfCrossEntropy_div_log_two hsub] at hlim
  filter_upwards [ae_forall_prefixPMF_iid_ne_zero hsub, hlim] with ω hpos hω
  exact hω.congr fun N ↦ (SequentialModel.iid β).logb_perplexity (takePrefix N ω) (hpos N)

/-- Self-perplexity almost-sure convergence: for strings drawn from `SequentialModel.iid α`, the
log-perplexity converges almost surely to the base-$2$ Shannon entropy `pmfEntropyBase 2 α`. -/
theorem iid_logPerplexity_tendsto_ae (α : PMF 𝒴) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid α).logPerplexity (takePrefix N ω))
        atTop (𝓝 (InformationTheory.pmfEntropyBase 2 α)) := by
  simpa [crossEntropyBase2_self] using cross_logPerplexity_tendsto_ae (Subset.refl α.support)

/-- **Simple Cross-AEP**: for infinite token sequences generated IID from `α : PMF 𝒴` and any
second IID model `β : PMF 𝒴` with `α.support ⊆ β.support`, almost surely every prefix has
positive probability under `β`, `l_B(A_N) → H_2(α, β)`, and `l_A(A_N) → H_2(α)` as `N → ∞`. -/
theorem prop_classical_aep1 {α β : PMF 𝒴} (hsub : α.support ⊆ β.support) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      (∀ N : ℕ, (SequentialModel.iid β).prefixPMF N (takePrefix N ω) ≠ 0) ∧
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid β).logPerplexity (takePrefix N ω))
        atTop (𝓝 (crossEntropyBase2 α β)) ∧
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid α).logPerplexity (takePrefix N ω))
        atTop (𝓝 (InformationTheory.pmfEntropyBase 2 α)) := by
  filter_upwards [ae_forall_prefixPMF_iid_ne_zero hsub, cross_logPerplexity_tendsto_ae hsub,
    iid_logPerplexity_tendsto_ae α] with ω hpos hB hA
  exact ⟨hpos, hB, hA⟩

/-- Asymptotic optimality of the true generating model: when `α.support ⊆ β.support`, the
almost-sure self-perplexity limit `H_2(α)` is at most the almost-sure cross-perplexity limit
`H_2(α, β)`, with equality if and only if `α = β`. -/
theorem cross_aep_limit_le {α β : PMF 𝒴} (hsub : α.support ⊆ β.support) :
    (∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid α).logPerplexity (takePrefix N ω))
        atTop (𝓝 (InformationTheory.pmfEntropyBase 2 α))) ∧
    (∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure,
      Tendsto (fun N : ℕ ↦ (SequentialModel.iid β).logPerplexity (takePrefix N ω))
        atTop (𝓝 (crossEntropyBase2 α β))) ∧
    InformationTheory.pmfEntropyBase 2 α ≤ crossEntropyBase2 α β ∧
    (InformationTheory.pmfEntropyBase 2 α = crossEntropyBase2 α β ↔ α = β) :=
  ⟨iid_logPerplexity_tendsto_ae α, cross_logPerplexity_tendsto_ae hsub,
    pmfEntropyBase_two_le_crossEntropyBase2 hsub,
    pmfEntropyBase_two_eq_crossEntropyBase2_iff hsub⟩

end FintypeAlphabet

/-- Strict asymptotic perplexity dominance: if `α.support ⊆ β.support` and `α ≠ β`, then almost
surely under `(SequentialModel.iid α).seqMeasure`, eventually `l_A(A_N) < l_B(A_N)` for all
sufficiently large `N`. -/
theorem eventually_logPerplexity_iid_lt_of_ne {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {α β : PMF 𝒴} (hsub : α.support ⊆ β.support)
    (hne : α ≠ β) :
    ∀ᵐ ω ∂(SequentialModel.iid α).seqMeasure, ∀ᶠ N : ℕ in atTop,
      (SequentialModel.iid α).logPerplexity (takePrefix N ω) <
        (SequentialModel.iid β).logPerplexity (takePrefix N ω) := by
  cases nonempty_fintype 𝒴
  have hlt : InformationTheory.pmfEntropyBase 2 α < crossEntropyBase2 α β :=
    lt_of_le_of_ne (pmfEntropyBase_two_le_crossEntropyBase2 hsub)
      (mt (pmfEntropyBase_two_eq_crossEntropyBase2_iff hsub).1 hne)
  filter_upwards [prop_classical_aep1 hsub] with ω ⟨_, hB, hA⟩
  exact Tendsto.eventually_lt hA hB hlt

end ProductAndCrossAEP

/-! ### 4. Expected Log-Perplexity and Expected Empirical Entropy -/

section ExpectedPerplexityAndEntropy

variable {𝒴 : Type*} [Fintype 𝒴]

/-- Step chain rule for `M.prefixPMF (n + 1)` in base $2$:
$H_2(\Pr(\mathbf{Y}_{n+1})) = H_2(\Pr(\mathbf{Y}_n)) +
\sum_{\mathbf{y}_n} \Pr(\mathbf{y}_n) H_2(p_{n+1}(\cdot \mid \mathbf{y}_n))$. -/
theorem SequentialModel.pmfEntropyBase_prefixPMF_succ (M : SequentialModel 𝒴) (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (M.prefixPMF (n + 1)) =
      InformationTheory.pmfEntropyBase 2 (M.prefixPMF n) +
        ∑ pref : Fin n → 𝒴,
          (M.prefixPMF n pref).toReal * InformationTheory.pmfEntropyBase 2 (M.nextDist n pref) := by
  rw [← crossEntropyBase2_self (M.prefixPMF (n + 1)), crossEntropyBase2_def,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ 𝒴)), Fintype.sum_prod_type_right]
  have hsplit : ∀ (pref : Fin n → 𝒴) (a : 𝒴),
      -(M.prefixPMF (n + 1) (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ 𝒴) (a, pref))).toReal *
        Real.logb 2
          (M.prefixPMF (n + 1) (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ 𝒴) (a, pref))).toReal =
      (-(M.prefixPMF n pref).toReal * Real.logb 2 (M.prefixPMF n pref).toReal) *
        (M.nextDist n pref a).toReal +
      (M.prefixPMF n pref).toReal *
        (-(M.nextDist n pref a).toReal * Real.logb 2 (M.nextDist n pref a).toReal) := by
    intro pref a
    rw [Fin.snocEquiv_apply, SequentialModel.prefixPMF_succ_apply, Fin.init_snoc, Fin.snoc_last,
      ENNReal.toReal_mul]
    set u := (M.prefixPMF n pref).toReal
    set v := (M.nextDist n pref a).toReal
    by_cases hu : u = 0
    · simp [hu]
    · by_cases hv : v = 0
      · simp [hv]
      · rw [Real.logb_mul hu hv]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  congr 1
  · rw [← crossEntropyBase2_def, crossEntropyBase2_self]
  · refine Finset.sum_congr rfl fun pref _ ↦ by rw [← crossEntropyBase2_def, crossEntropyBase2_self]

/-- Unnormalized chain-rule expectation identity:
$\sum_{\mathbf{y}_N} \Pr(\mathbf{y}_N) \sum_{k=1}^N H_2(p_k) = H_2(\Pr(\mathbf{Y}_N))$. -/
theorem SequentialModel.sum_prefixPMF_mul_sum_entropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∑ y : Fin N → 𝒴, (M.prefixPMF N y).toReal *
      (∑ k : Fin N, InformationTheory.pmfEntropyBase 2 (M.condDistAt y k)) =
      InformationTheory.pmfEntropyBase 2 (M.prefixPMF N) := by
  induction N with
  | zero => simp [SequentialModel.prefixPMF_zero, InformationTheory.pmfEntropyBase_pure]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ 𝒴)), Fintype.sum_prod_type_right]
    have hrow : ∀ pref : Fin m → 𝒴,
        (∑ a : 𝒴,
          (M.prefixPMF (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ 𝒴) (a, pref))).toReal *
            ∑ k : Fin (m + 1), InformationTheory.pmfEntropyBase 2
              (M.condDistAt (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ 𝒴) (a, pref)) k)) =
        (M.prefixPMF m pref).toReal *
          (∑ k : Fin m, InformationTheory.pmfEntropyBase 2 (M.condDistAt pref k)) +
        (M.prefixPMF m pref).toReal * InformationTheory.pmfEntropyBase 2 (M.nextDist m pref) := by
      intro pref
      have hterm : ∀ a : 𝒴,
          (M.prefixPMF (m + 1) (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ 𝒴) (a, pref))).toReal *
            (∑ k : Fin (m + 1), InformationTheory.pmfEntropyBase 2
              (M.condDistAt (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ 𝒴) (a, pref)) k)) =
          ((M.prefixPMF m pref).toReal *
            (∑ k : Fin m, InformationTheory.pmfEntropyBase 2 (M.condDistAt pref k))) *
            (M.nextDist m pref a).toReal +
          ((M.prefixPMF m pref).toReal * InformationTheory.pmfEntropyBase 2 (M.nextDist m pref)) *
            (M.nextDist m pref a).toReal := by
        intro a
        rw [Fin.snocEquiv_apply, SequentialModel.prefixPMF_succ_apply, Fin.init_snoc,
          Fin.snoc_last, ENNReal.toReal_mul, Fin.sum_univ_castSucc,
          SequentialModel.condDistAt_snoc_last]
        have hcast : (∑ k : Fin m, InformationTheory.pmfEntropyBase 2
            (M.condDistAt (Fin.snoc pref a) k.castSucc)) =
            ∑ k : Fin m, InformationTheory.pmfEntropyBase 2 (M.condDistAt pref k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [SequentialModel.condDistAt_snoc_castSucc]
        rw [hcast]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    simp_rw [hrow, Finset.sum_add_distrib, ih, M.pmfEntropyBase_prefixPMF_succ m]

section IntegralIdentities

variable [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Expected log-perplexity of length-`N` prefixes under `(M.prefixPMF N).toMeasure` equals
`(N : ℝ)⁻¹ * pmfEntropyBase 2 (M.prefixPMF N)`. -/
theorem expect_logPerplexity_eq_inv_mul_entropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∫ y, M.logPerplexity y ∂(M.prefixPMF N).toMeasure =
      (N : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.prefixPMF N) := by
  rw [PMF.integral_eq_sum, ← crossEntropyBase2_self (M.prefixPMF N), crossEntropyBase2_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hy : M.prefixPMF N y = 0
  · simp [hy]
  · rw [M.logPerplexity_eq_neg_inv_mul_logb_prefixPMF y hy]; ring

/-- Expected empirical entropy of length-`N` prefixes under `(M.prefixPMF N).toMeasure` equals
`(N : ℝ)⁻¹ * pmfEntropyBase 2 (M.prefixPMF N)`. -/
theorem expect_empiricalEntropy_eq_inv_mul_entropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∫ y, M.empiricalEntropy y ∂(M.prefixPMF N).toMeasure =
      (N : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.prefixPMF N) := by
  rw [PMF.integral_eq_sum, ← M.sum_prefixPMF_mul_sum_entropy N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, SequentialModel.empiricalEntropy_def]; ring

/-- Expected log-perplexity equals expected empirical entropy under `(M.prefixPMF N).toMeasure`. -/
theorem expect_logPerplexity_eq_expect_empiricalEntropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∫ y, M.logPerplexity y ∂(M.prefixPMF N).toMeasure =
      ∫ y, M.empiricalEntropy y ∂(M.prefixPMF N).toMeasure := by
  rw [expect_logPerplexity_eq_inv_mul_entropy, expect_empiricalEntropy_eq_inv_mul_entropy]

/-- Trajectory-measure version of `expect_logPerplexity_eq_inv_mul_entropy` on `M.seqMeasure`. -/
theorem expect_logPerplexity_seqMeasure_eq_inv_mul_entropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∫ ω, M.logPerplexity (takePrefix N ω) ∂M.seqMeasure =
      (N : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.prefixPMF N) := by
  rw [← integral_map (measurable_takePrefix N).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, M.seqMeasure_map_takePrefix N,
    expect_logPerplexity_eq_inv_mul_entropy]

/-- Trajectory-measure version of `expect_empiricalEntropy_eq_inv_mul_entropy` on `M.seqMeasure`. -/
theorem expect_empiricalEntropy_seqMeasure_eq_inv_mul_entropy (M : SequentialModel 𝒴) (N : ℕ) :
    ∫ ω, M.empiricalEntropy (takePrefix N ω) ∂M.seqMeasure =
      (N : ℝ)⁻¹ * InformationTheory.pmfEntropyBase 2 (M.prefixPMF N) := by
  rw [← integral_map (measurable_takePrefix N).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, M.seqMeasure_map_takePrefix N,
    expect_empiricalEntropy_eq_inv_mul_entropy]

/-- Trajectory-measure equality of expected log-perplexity and expected empirical entropy:
`𝔼[l_M(Y_N)] = 𝔼[h_M(Y_N)] = N⁻¹ * H_2(Pr(Y_N))`. -/
theorem expect_logPerplexity_seqMeasure_eq_expect_empiricalEntropy (M : SequentialModel 𝒴)
    (N : ℕ) :
    ∫ ω, M.logPerplexity (takePrefix N ω) ∂M.seqMeasure =
      ∫ ω, M.empiricalEntropy (takePrefix N ω) ∂M.seqMeasure := by
  rw [expect_logPerplexity_seqMeasure_eq_inv_mul_entropy,
    expect_empiricalEntropy_seqMeasure_eq_inv_mul_entropy]

end IntegralIdentities

end ExpectedPerplexityAndEntropy

/-! ### 5. Generalized AEP for Non-Stationary Independent Models -/

section GeneralizedAEP

variable {𝒴 : Type*} [Fintype 𝒴]

/-- Average token entropy $h_{A'}(N) = \frac{1}{N} \sum_{k=0}^{N-1} H_2(\alpha_k)$ of the first
`N` distributions of a non-stationary independent model `SequentialModel.indep α`. -/
def indepAvgEntropy (α : ℕ → PMF 𝒴) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, InformationTheory.pmfEntropyBase 2 (α k.val)

/-- Definitional unfolding of `indepAvgEntropy`. -/
lemma indepAvgEntropy_def (α : ℕ → PMF 𝒴) (N : ℕ) :
    indepAvgEntropy α N =
      (N : ℝ)⁻¹ * ∑ k : Fin N, InformationTheory.pmfEntropyBase 2 (α k.val) := by rfl

@[simp] lemma indepAvgEntropy_zero (α : ℕ → PMF 𝒴) : indepAvgEntropy α 0 = 0 := by
  simp [indepAvgEntropy_def]

/-- For `SequentialModel.indep α`, the string empirical entropy `empiricalEntropy y` is constant
across all length-`N` strings `y` and equals `indepAvgEntropy α N`. -/
@[simp] theorem SequentialModel.empiricalEntropy_indep (α : ℕ → PMF 𝒴) {N : ℕ}
    (y : Fin N → 𝒴) :
    (SequentialModel.indep α).empiricalEntropy y = indepAvgEntropy α N := by
  simp [SequentialModel.empiricalEntropy_def, indepAvgEntropy_def]

/-- Automatic uniform entropy regularity on a finite token dictionary: every step distribution
`α n` satisfies `H_2(α n) ≤ log_2 |𝒴|`. -/
theorem indep_entropy_bdd_automatic (α : ℕ → PMF 𝒴) (n : ℕ) :
    InformationTheory.pmfEntropyBase 2 (α n) ≤ Real.logb 2 (Fintype.card 𝒴) :=
  pmfEntropyBase_two_le_logb_card (α n)

/-- Uniform upper bound `indepAvgEntropy α N ≤ log_2 |𝒴|` on a nonempty finite alphabet. -/
theorem indepAvgEntropy_le_logb_card [Nonempty 𝒴] (α : ℕ → PMF 𝒴) (N : ℕ) :
    indepAvgEntropy α N ≤ Real.logb 2 (Fintype.card 𝒴) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [indepAvgEntropy_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
  · rw [indepAvgEntropy_def]
    have hsum : ∑ k : Fin N, InformationTheory.pmfEntropyBase 2 (α k.val) ≤
        (N : ℝ) * Real.logb 2 (Fintype.card 𝒴) :=
      (Finset.sum_le_sum fun k _ ↦ indep_entropy_bdd_automatic α k.val).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)

section WithMeasurableSpace

variable [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

private lemma integral_neg_logb_toMeasure (p : PMF 𝒴) :
    ∫ z, (-Real.logb 2 (p z).toReal) ∂p.toMeasure = InformationTheory.pmfEntropyBase 2 p := by
  rw [PMF.integral_eq_sum, ← crossEntropyBase2_self p, crossEntropyBase2_def]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [neg_mul]

private lemma variance_neg_logb_toMeasure (p : PMF 𝒴) :
    Var[fun z : 𝒴 ↦ -Real.logb 2 (p z).toReal; p.toMeasure] = (logDev p) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_neg_logb_toMeasure p, PMF.integral_eq_sum, logDev_sq_eq_sum_sub_sq]
  exact Finset.sum_congr rfl fun z _ ↦ by simp

/-- Exact mean of `logPerplexity` under `(SequentialModel.indep α).prefixPMF N`. -/
theorem integral_logPerplexity_indep (α : ℕ → PMF 𝒴) (N : ℕ) :
    ∫ y, (SequentialModel.indep α).logPerplexity y
      ∂((SequentialModel.indep α).prefixPMF N).toMeasure = indepAvgEntropy α N := by
  rw [expect_logPerplexity_eq_inv_mul_entropy, SequentialModel.prefixPMF_indep,
    InformationTheory.pmfEntropyBase_pi, indepAvgEntropy_def]

/-- Exact second central moment of `logPerplexity` under `(SequentialModel.indep α).prefixPMF N`:
it equals `((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, (logDev (α k.val)) ^ 2`. -/
theorem integral_sq_logPerplexity_sub_indepAvgEntropy (α : ℕ → PMF 𝒴) (N : ℕ) :
    ∫ y, ((SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N) ^ 2
      ∂((SequentialModel.indep α).prefixPMF N).toMeasure =
      ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, (logDev (α k.val)) ^ 2 := by
  let μN : Measure (Fin N → 𝒴) := ((SequentialModel.indep α).prefixPMF N).toMeasure
  have hvar : ∫ y, ((SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N) ^ 2 ∂μN =
      Var[(SequentialModel.indep α).logPerplexity; μN] := by
    rw [ProbabilityTheory.variance_eq_integral Measurable.of_discrete.aemeasurable,
      integral_logPerplexity_indep α N]
  rw [hvar]
  dsimp only [μN]
  rw [SequentialModel.prefixPMF_indep, toMeasure_pi_eq_measure_pi]
  let X : (k : Fin N) → 𝒴 → ℝ := fun k z ↦ -Real.logb 2 (α k.val z).toReal
  have hfun : (SequentialModel.indep α).logPerplexity =
      fun y : Fin N → 𝒴 ↦ (N : ℝ)⁻¹ * (∑ k : Fin N, fun y' : Fin N → 𝒴 ↦ X k (y' k)) y := by
    ext y
    rw [SequentialModel.logPerplexity_def]
    simp only [SequentialModel.condDistAt_indep, Finset.sum_apply, X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, ProbabilityTheory.variance_const_mul, inv_pow,
    ProbabilityTheory.variance_sum_pi (X := X) (fun k ↦ MemLp.of_discrete)]
  exact congrArg (((N : ℝ) ^ 2)⁻¹ * ·)
    (Finset.sum_congr rfl fun k _ ↦ variance_neg_logb_toMeasure (α k.val))

/-- Quantitative Chebyshev tail bound for `(SequentialModel.indep α).prefixPMF N`. -/
theorem prefixPMF_indep_tail_le (α : ℕ → PMF 𝒴) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ((SequentialModel.indep α).prefixPMF N).toMeasure
      {y : Fin N → 𝒴 | ε < |(SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N|} ≤
      ENNReal.ofReal
        (((Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2) / (N : ℝ)) / ε ^ 2) := by
  let C : ℝ := (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)
  let μN : Measure (Fin N → 𝒴) := ((SequentialModel.indep α).prefixPMF N).toMeasure
  let Y : (Fin N → 𝒴) → ℝ :=
    fun y ↦ |(SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N|
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hsq : ∫ y, (Y y) ^ 2 ∂μN ≤ C / (N : ℝ) := by
    have hYsq : (fun y ↦ (Y y) ^ 2) =
        fun y ↦ ((SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N) ^ 2 :=
      funext fun _ ↦ sq_abs _
    rw [hYsq, integral_sq_logPerplexity_sub_indepAvgEntropy α N]
    have hsum_le : ∑ k : Fin N, (logDev (α k.val)) ^ 2 ≤ (N : ℝ) * C :=
      (Finset.sum_le_sum fun k _ ↦ logDev_sq_le_uniform (α k.val)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 (sq_nonneg _))).trans_eq
      (by field_simp [hN_pos.ne'])
  exact TauCeti.meas_gt_le_div_sq_of_integral_sq_le Integrable.of_finite hsq hε

/-- **Generalized AEP** (finite-prefix `prefixPMF N` formulation): for any sequence of independent
token distributions `α : ℕ → PMF 𝒴` over a finite dictionary `𝒴` and every `ε > 0`, the tail
probability `Pr[|l_{A'}(A'_N) - h_{A'}(N)| > ε]` converges to `0` as `N → ∞`. -/
theorem prop_classical_aep2_prefixPMF (α : ℕ → PMF 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ ((SequentialModel.indep α).prefixPMF N).toMeasure
      {y : Fin N → 𝒴 | ε < |(SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N|})
      atTop (𝓝 0) := by
  let C : ℝ := (Fintype.card 𝒴 : ℝ) * (4 / (Real.exp 1 * Real.log 2) ^ 2)
  have hlim_real : Tendsto (fun N : ℕ ↦ (C / (N : ℝ)) / ε ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C * (N : ℝ)⁻¹) atTop (𝓝 (C * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h1
    simpa [div_eq_mul_inv] using h1.div_const (ε ^ 2)
  have hlim_enn : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((C / (N : ℝ)) / ε ^ 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact prefixPMF_indep_tail_le α hN hε

/-- **Generalized AEP** (`seqMeasure` trajectory formulation): for any sequence `α : ℕ → PMF 𝒴`
and every `ε > 0`, `(SequentialModel.indep α).seqMeasure {ω | ε < |l_{A'}(A'_N) - h_{A'}(N)|} → 0`
as `N → ∞`. -/
theorem prop_classical_aep2 (α : ℕ → PMF 𝒴) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (SequentialModel.indep α).seqMeasure
      {ω : ℕ → 𝒴 |
        ε < |(SequentialModel.indep α).logPerplexity (takePrefix N ω) - indepAvgEntropy α N|})
      atTop (𝓝 0) := by
  refine (prop_classical_aep2_prefixPMF α hε).congr fun N ↦ ?_
  have hpre : {ω : ℕ → 𝒴 |
      ε < |(SequentialModel.indep α).logPerplexity (takePrefix N ω) - indepAvgEntropy α N|} =
      takePrefix N ⁻¹'
        {y : Fin N → 𝒴 | ε < |(SequentialModel.indep α).logPerplexity y - indepAvgEntropy α N|} :=
    rfl
  rw [hpre, ← Measure.map_apply (measurable_takePrefix N) MeasurableSet.of_discrete,
    (SequentialModel.indep α).seqMeasure_map_takePrefix N]

/-- **Generalized AEP** (`TendstoInMeasure` formulation): the centered log-perplexity
`l_{A'}(A'_N) - h_{A'}(N)` converges in measure to `0` under `(SequentialModel.indep α).seqMeasure`.
-/
theorem prop_classical_aep2_tendstoInMeasure (α : ℕ → PMF 𝒴) :
    TendstoInMeasure (SequentialModel.indep α).seqMeasure
      (fun N ω ↦ (SequentialModel.indep α).logPerplexity (takePrefix N ω) - indepAvgEntropy α N)
      atTop 0 := by
  rw [MeasureTheory.tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (prop_classical_aep2 α (half_pos hε)) (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  refine Filter.Eventually.of_forall fun N ↦ measure_mono fun ω hω ↦ ?_
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω
  change ε ≤ _ at hω
  change ε / 2 < _
  linarith

end WithMeasurableSpace

end GeneralizedAEP

end Papers.arxiv_2405_13798

end
