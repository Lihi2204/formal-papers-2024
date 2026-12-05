module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Barbay, "Fun Maximizing Search,
   (Non) Instance Optimality, and Video Games for Parrots", arXiv:2403.06547,
   https://arxiv.org/abs/2403.06547. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06547.FunSearch
public import Papers.arxiv_2403_06547.FrustratingSearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Frustration-Based Complexity of CAT (`arXiv:2403.06547`, Section 3.3)

Formalization of Section 3.3 (`main.tex:762-782`) of `arXiv:2403.06547`:
pairwise Fun comparisons, unconditional proof of Property (`main.tex:771-776`) that neither
`Fun Search` nor `Frustrating Search` is instance optimal (using their true query complexity
established in `FunSearch.lean` and `FrustratingSearch.lean` without relying on the refuted
formulas of `main.tex:713-754`), proof of the Conjecture (`main.tex:780-782`) that no CAT
algorithm can be instance optimal (via `Cslib.FreeM.exists_countQueries_ge_clog` and
`guessThenBinarySearchQ`), and the sharp two-dimensional egg-dropping Pareto trade-off.

## Main results

* `not_funSearch_always_moreFun_doubling`, `not_frustratingSearch_always_moreFun_doubling`:
  refutations of the prose claims (`main.tex:765-766`) that `Fun Search` and `Frustrating Search`
  universally dominate `Doubling Search`.
* `funSearch_incomparable_sequentialSearch`, `frustratingSearch_incomparable_sequentialSearch`:
  concrete non-comparability of both algorithms with `Sequential Search` (`main.tex:767`).
* `not_isTotalInstanceOptimal_funSearchQ`, `not_isNegativeInstanceOptimal_funSearchQ`,
  `not_isFrustrationInstanceOptimal_funSearchQ`,
  `not_isTotalInstanceOptimal_frustratingSearchQ`,
  `not_isNegativeInstanceOptimal_frustratingSearchQ`,
  `not_isFrustrationInstanceOptimal_frustratingSearchQ`:
  unconditional proofs of Property (`main.tex:771-773`).
* `exists_totalTests_ge_clog`, `every_cat_algorithm_optimality_gap`,
  `no_total_instance_optimal_cat_algorithm`, `no_frustration_instance_optimal_cat_algorithm`:
  proof of the Conjecture (`main.tex:780-782`) that no CAT algorithm can be instance optimal.
* `egg_dropping_cat_tradeoff`, `no_cat_algorithm_matches_sequential_neg_and_binary_total`:
  sharp 2D Pareto trade-off `hi - lo + 1 ≤ ∑ j ≤ k, choose T j` showing that for every `n ≥ 4`,
  no CAT algorithm can simultaneously match Sequential Search's negative tests and Binary Search's
  total tests.
* `nonvacuity_cat_framework_witness`: unconditional joint non-vacuity witness on a concrete
  difficulty array (`n = 33, p = 17`).
-/

public section

namespace Papers.arxiv_2403_06547

open Cslib
open Cslib.FreeM
open Cslib.Query

/-! ### Pairwise Comparisons (Section 3.3 Prose, `main.tex:765-767`) -/

/-- Counterexample to the prose claim (`main.tex:765`) that `Fun Search` is universally More Fun
than `Doubling Search`: at `n = 33, p = 32`, `doublingSearchQ` takes at most `13` total tests
whereas `funSearchQ` takes `17` total tests. -/
theorem not_funSearch_always_moreFun_doubling :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      ¬ MoreFun (frustration (funSearchQ 0 n) (thresholdOracle p))
          (frustration (doublingSearchQ 0 n) (thresholdOracle p)) ∧
      ¬ ParetoMoreFun (frustration (funSearchQ 0 n) (thresholdOracle p))
          (frustration (doublingSearchQ 0 n) (thresholdOracle p)) := by
  refine ⟨33, 32, by omega, by omega, ?_, ?_⟩
  · have hdoub : totalTests (doublingSearchQ 0 33) (thresholdOracle 32) ≤
        1 + 2 * Nat.clog 2 (32 - 0 + 1) :=
      totalTests_doublingSearchQ_le (by omega) (by omega)
    have hc33 : Nat.clog 2 (32 - 0 + 1) = 6 := by decide
    have hfr := frustration_funSearchQ_two_pow (lo := 0) (hi := 33) (k := 5) (by omega) (by decide)
    have hfun : totalTests (funSearchQ 0 33) (thresholdOracle 32) = 17 := by
      have := congrArg Frustration.total hfr
      simpa [frustration_total] using this
    rw [hc33] at hdoub
    rw [moreFun_iff, frustration_total, frustration_total]
    omega
  · have hdoub : totalTests (doublingSearchQ 0 33) (thresholdOracle 32) ≤
        1 + 2 * Nat.clog 2 (32 - 0 + 1) :=
      totalTests_doublingSearchQ_le (by omega) (by omega)
    have hc33 : Nat.clog 2 (32 - 0 + 1) = 6 := by decide
    have hfr := frustration_funSearchQ_two_pow (lo := 0) (hi := 33) (k := 5) (by omega) (by decide)
    have hfun : totalTests (funSearchQ 0 33) (thresholdOracle 32) = 17 := by
      have := congrArg Frustration.total hfr
      simpa [frustration_total] using this
    rw [hc33] at hdoub
    rw [paretoMoreFun_iff, frustration_total, frustration_total]
    omega

/-- Counterexample to the prose claim (`main.tex:765`) that `Frustrating Search` is universally
More Fun than `Doubling Search`: at `n = 17, p = 9`, `doublingSearchQ` is strictly `MoreFun` than
`frustratingSearchQ` (`(≤ 4, ≤ 9)` vs `(7, 12)`). -/
theorem not_frustratingSearch_always_moreFun_doubling :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      MoreFun (frustration (doublingSearchQ 0 n) (thresholdOracle p))
        (frustration (frustratingSearchQ 0 n) (thresholdOracle p)) := by
  refine ⟨17, 9, by omega, by omega, ?_⟩
  have hdn : negativeTests (doublingSearchQ 0 17) (thresholdOracle 9) ≤ 1 + Nat.log 2 (9 - 0) :=
    negativeTests_doublingSearchQ_le (by omega) (by omega)
  have hdt : totalTests (doublingSearchQ 0 17) (thresholdOracle 9) ≤
      1 + 2 * Nat.clog 2 (9 - 0 + 1) :=
    totalTests_doublingSearchQ_le (by omega) (by omega)
  have hlog9 : Nat.log 2 (9 - 0) = 3 := by decide
  have hclog10 : Nat.clog 2 (9 - 0 + 1) = 4 := by decide
  rw [hlog9] at hdn
  rw [hclog10] at hdt
  have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 17) (k := 3)
    (by omega) (by decide)
  have hfn : negativeTests (frustratingSearchQ 0 17) (thresholdOracle 9) = 7 := by
    have := congrArg Frustration.negative hfr
    simpa [frustration_negative] using this
  have hft : totalTests (frustratingSearchQ 0 17) (thresholdOracle 9) = 12 := by
    have := congrArg Frustration.total hfr
    simpa [frustration_total] using this
  rw [moreFun_iff, frustration_negative, frustration_negative, frustration_total, frustration_total]
  omega

/-- Concrete non-comparability of `Fun Search` and `Sequential Search` (`main.tex:767`):
at `n = 33, p = 17`, `sequentialSearchQ` has frustration `⟨1, 18⟩` while `funSearchQ` has
frustration `⟨2, 8⟩`. -/
theorem funSearch_incomparable_sequentialSearch :
    FunNonComparable (frustration (funSearchQ 0 33) (thresholdOracle 17))
      (frustration (sequentialSearchQ 0 33) (thresholdOracle 17)) ∧
    ParetoNonComparable (frustration (funSearchQ 0 33) (thresholdOracle 17))
      (frustration (sequentialSearchQ 0 33) (thresholdOracle 17)) := by
  have hseq : frustration (sequentialSearchQ 0 33) (thresholdOracle 17) = ⟨1, 18⟩ := by
    simpa using frustration_sequentialSearchQ_of_lt (lo := 0) (hi := 33) (p := 17)
      (by omega) (by omega)
  have hfun : frustration (funSearchQ 0 33) (thresholdOracle 17) = ⟨2, 8⟩ := by
    simpa using frustration_funSearchQ_two_pow_add_one (lo := 0) (hi := 33) (k := 4)
      (by omega) (by decide)
  rw [hseq, hfun]
  constructor
  · rw [funNonComparable_iff, moreFun_iff, lessFun_iff]
    dsimp only
    constructor <;> omega
  · rw [paretoNonComparable_iff, paretoMoreFun_iff, paretoLessFun_iff, paretoMoreFun_iff]
    dsimp only
    refine ⟨by omega, by omega, fun h ↦ ?_⟩
    have hneg := congrArg Frustration.negative h
    dsimp only at hneg
    omega

/-- Concrete non-comparability of `Frustrating Search` and `Sequential Search` (`main.tex:767`):
at `n = 33, p = 17`, `sequentialSearchQ` has frustration `⟨1, 18⟩` while `frustratingSearchQ` has
frustration `⟨11, 17⟩`. -/
theorem frustratingSearch_incomparable_sequentialSearch :
    FunNonComparable (frustration (frustratingSearchQ 0 33) (thresholdOracle 17))
      (frustration (sequentialSearchQ 0 33) (thresholdOracle 17)) ∧
    ParetoNonComparable (frustration (frustratingSearchQ 0 33) (thresholdOracle 17))
      (frustration (sequentialSearchQ 0 33) (thresholdOracle 17)) := by
  have hseq : frustration (sequentialSearchQ 0 33) (thresholdOracle 17) = ⟨1, 18⟩ := by
    simpa using frustration_sequentialSearchQ_of_lt (lo := 0) (hi := 33) (p := 17)
      (by omega) (by omega)
  have hfrust : frustration (frustratingSearchQ 0 33) (thresholdOracle 17) = ⟨11, 17⟩ := by
    simpa using frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 33) (k := 4)
      (by omega) (by decide)
  rw [hseq, hfrust]
  constructor
  · rw [funNonComparable_iff, moreFun_iff, lessFun_iff]
    dsimp only
    constructor <;> omega
  · rw [paretoNonComparable_iff, paretoMoreFun_iff, paretoLessFun_iff, paretoMoreFun_iff]
    dsimp only
    refine ⟨by omega, by omega, fun h ↦ ?_⟩
    have hneg := congrArg Frustration.negative h
    dsimp only at hneg
    omega

/-! ### Non-Instance Optimality of `Fun Search` and `Frustrating Search` (`main.tex:771-776`) -/

/-- Explicit optimality-ratio witness for `Frustrating Search` against `Fun Search` on
`p = lo + 2 ^ k + 1` (`k ≥ 1`, `lo + 2 ^ (k + 1) < hi`):
`Frustrating Search` makes `1 + k * (k + 1) / 2` negative tests and `k + 3 + k * (k + 1) / 2`
total tests, whereas `Fun Search` makes `2` negative tests and `k + 4` total tests — an
`Ω((log₂(p - lo))²)` negative-test ratio and `Ω(log₂(p - lo))` total-test ratio. -/
theorem frustratingSearch_vs_funSearch_ratio {lo hi k : ℕ} (hk : 1 ≤ k)
    (hhi : lo + 2 ^ (k + 1) < hi) :
    negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
      1 + k * (k + 1) / 2 ∧
    negativeTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = 2 ∧
    totalTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
      k + 3 + k * (k + 1) / 2 ∧
    totalTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = k + 4 := by
  have h1 := frustration_frustratingSearchQ_two_pow_add_one hk hhi
  have h2 := frustration_funSearchQ_two_pow_add_one hk hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [frustration_negative] using congrArg Frustration.negative h1
  · simpa [frustration_negative] using congrArg Frustration.negative h2
  · simpa [frustration_total] using congrArg Frustration.total h1
  · simpa [frustration_total] using congrArg Frustration.total h2

/-- Explicit optimality-ratio witness for `Fun Search` against `Frustrating Search` on
`p = lo + 2 ^ k` (`k ≥ 2`, `lo + 2 ^ k < hi`):
`Fun Search` makes `2 + k * (k + 1) / 2` total tests whereas `Frustrating Search` makes `k + 3`
total tests — an `Ω(log₂(p - lo))` total-test ratio (and for `funSearchUnboundedQ`, an exact `k`
vs `1` negative-test ratio). -/
theorem funSearch_vs_frustratingSearch_ratio {lo hi k : ℕ} (hk : 2 ≤ k)
    (hhi : lo + 2 ^ k < hi) :
    totalTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = 2 + k * (k + 1) / 2 ∧
    totalTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = k + 3 ∧
    negativeTests (funSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k)) = k ∧
    negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = 1 := by
  have h1 := frustration_funSearchQ_two_pow (by omega) hhi
  have h2 := frustration_frustratingSearchQ_two_pow hk hhi
  have h3 := frustration_funSearchUnboundedQ_two_pow (by omega) hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [frustration_total] using congrArg Frustration.total h1
  · simpa [frustration_total] using congrArg Frustration.total h2
  · simpa [frustration_negative] using congrArg Frustration.negative h3
  · simpa [frustration_negative] using congrArg Frustration.negative h2

/-- Property (`main.tex:771-773`): `Fun Search` is not instance optimal for total tests
(witnessed against `Frustrating Search`). -/
theorem not_isTotalInstanceOptimal_funSearchQ :
    ¬ IsTotalInstanceOptimal (fun n ↦ funSearchQ 0 n) := by
  rw [isTotalInstanceOptimal_iff]
  rintro ⟨_, c, b, hbound⟩
  set k := 2 * c + 2 * b + 6 with hk_def
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hle : 2 ^ k ≤ 2 ^ k + 1 := by omega
  have hspec := hbound (2 ^ k + 1) (2 ^ k) hle (frustratingSearchQ 0 (2 ^ k + 1))
    (isCorrectCAT_frustratingSearchQ 0 (2 ^ k + 1))
  obtain ⟨hfun, hfrust, _, _⟩ :=
    funSearch_vs_frustratingSearch_ratio (lo := 0) (hi := 2 ^ k + 1) (k := k)
      (by omega) (by omega)
  simp only [zero_add] at hfun hfrust
  rw [hfun, hfrust] at hspec
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left _ (by decide)] at hspec
  nlinarith

/-- Property (`main.tex:771-773`): bounded `Fun Search` is not instance optimal for negative tests
(witnessed against `Sequential Search` on alternating-bit thresholds `altEven (m + 1) + 1`). -/
theorem not_isNegativeInstanceOptimal_funSearchQ :
    ¬ IsNegativeInstanceOptimal (fun n ↦ funSearchQ 0 n) := by
  rw [isNegativeInstanceOptimal_iff]
  rintro ⟨_, c, b, hbound⟩
  set m := c + b + 1 with hm_def
  set n := 2 ^ (2 * m + 2) + 1
  set p := altEven (m + 1) + 1
  have hb := altEven_add_one_le m
  have h2m_le : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2m2 : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, mul_comm]
  have hp_lt : p < n := by
    change altEven (m + 1) + 1 < 2 ^ (2 * m + 2) + 1
    rw [altEven_succ]
    omega
  have hspec := hbound n p (le_of_lt hp_lt) (sequentialSearchQ 0 n)
    (isCorrectCAT_sequentialSearchQ 0 n)
  have hfun : negativeTests (funSearchQ 0 n) (thresholdOracle p) = m + 2 := by
    simpa [p, n] using negativeTests_funSearchQ_altEven (lo := 0) (hi := n) (m := m) (by omega)
  have hseq : negativeTests (sequentialSearchQ 0 n) (thresholdOracle p) = 1 :=
    negativeTests_sequentialSearchQ_of_lt (Nat.zero_le p) hp_lt
  rw [hfun, hseq] at hspec
  omega

/-- Property (`main.tex:771-773`): `Fun Search` is not frustration instance optimal. -/
theorem not_isFrustrationInstanceOptimal_funSearchQ :
    ¬ IsFrustrationInstanceOptimal (fun n ↦ funSearchQ 0 n) :=
  fun h ↦ not_isTotalInstanceOptimal_funSearchQ h.toTotal

/-- Property (`main.tex:771-773`): `Frustrating Search` is not instance optimal for total tests
(witnessed against `Fun Search`). -/
theorem not_isTotalInstanceOptimal_frustratingSearchQ :
    ¬ IsTotalInstanceOptimal (fun n ↦ frustratingSearchQ 0 n) := by
  rw [isTotalInstanceOptimal_iff]
  rintro ⟨_, c, b, hbound⟩
  set k := 2 * c + 2 * b + 8 with hk_def
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) + 1 := by omega
  have hspec := hbound (2 ^ (k + 1) + 1) (2 ^ k + 1) hle (funSearchQ 0 (2 ^ (k + 1) + 1))
    (isCorrectCAT_funSearchQ 0 (2 ^ (k + 1) + 1))
  obtain ⟨_, _, hfrust, hfun⟩ :=
    frustratingSearch_vs_funSearch_ratio (lo := 0) (hi := 2 ^ (k + 1) + 1) (k := k)
      (by omega) (by omega)
  simp only [zero_add] at hfrust hfun
  rw [hfrust, hfun] at hspec
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left _ (by decide)] at hspec
  nlinarith

/-- Property (`main.tex:771-773`): `Frustrating Search` is not instance optimal for negative tests
(witnessed against `Fun Search`). -/
theorem not_isNegativeInstanceOptimal_frustratingSearchQ :
    ¬ IsNegativeInstanceOptimal (fun n ↦ frustratingSearchQ 0 n) := by
  rw [isNegativeInstanceOptimal_iff]
  rintro ⟨_, c, b, hbound⟩
  set k := 4 * c + 2 * b + 4 with hk_def
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  have hle : 2 ^ k + 1 ≤ 2 ^ (k + 1) + 1 := by omega
  have hspec := hbound (2 ^ (k + 1) + 1) (2 ^ k + 1) hle (funSearchQ 0 (2 ^ (k + 1) + 1))
    (isCorrectCAT_funSearchQ 0 (2 ^ (k + 1) + 1))
  obtain ⟨hfrust, hfun, _, _⟩ :=
    frustratingSearch_vs_funSearch_ratio (lo := 0) (hi := 2 ^ (k + 1) + 1) (k := k)
      (by omega) (by omega)
  simp only [zero_add] at hfrust hfun
  rw [hfrust, hfun] at hspec
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  rw [hq, Nat.mul_div_cancel_left _ (by decide)] at hspec
  nlinarith

/-- Property (`main.tex:771-773`): `Frustrating Search` is not frustration instance optimal. -/
theorem not_isFrustrationInstanceOptimal_frustratingSearchQ :
    ¬ IsFrustrationInstanceOptimal (fun n ↦ frustratingSearchQ 0 n) :=
  fun h ↦ not_isTotalInstanceOptimal_frustratingSearchQ h.toTotal

/-! ### Proof of Conjecture (`main.tex:780-782`): No CAT Algorithm Can Be Instance Optimal -/

/-- Certificate-guessing CAT algorithm specialized to target threshold `g` on `[lo, hi)`:
verifies whether `g` is the threshold in at most `2` probes (at most `1` negative probe), and
otherwise falls back to `Cslib.Query.lowerBoundQ`. -/
def guessThenBinarySearchQ (g lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if g < hi then do
    let bg ← ProbeQuery.ask g
    if bg then
      lowerBoundQ (g + 1) hi
    else if lo < g then do
      let bp ← ProbeQuery.ask (g - 1)
      if bp then pure g else lowerBoundQ lo (g - 1)
    else
      pure lo
  else if lo < hi then do
    let bp ← ProbeQuery.ask (hi - 1)
    if bp then pure hi else lowerBoundQ lo (hi - 1)
  else
    pure lo

/-- `guessThenBinarySearchQ g lo hi` is a correct CAT algorithm on `[lo, hi)` for any guess
`lo ≤ g`. -/
theorem isCorrectCAT_guessThenBinarySearchQ {g lo hi : ℕ} (hlg : lo ≤ g) :
    IsCorrectCAT (guessThenBinarySearchQ g lo hi) lo hi := by
  rw [isCorrectCAT_iff]
  intro p hlp hph
  unfold guessThenBinarySearchQ
  by_cases hgh : g < hi
  · simp only [hgh, ↓reduceIte, eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hgp : g < p
    · simp only [(thresholdPred_eq_true_iff p g).mpr hgp, ↓reduceIte]
      exact eval_lowerBoundQ_thresholdOracle (by omega) hph
    · simp only [(thresholdPred_eq_false_iff p g).mpr (by omega), Bool.false_eq_true, ↓reduceIte]
      by_cases hlg_lt : lo < g
      · simp only [hlg_lt, ↓reduceIte, eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
        by_cases hgp1 : g - 1 < p
        · simp only [(thresholdPred_eq_true_iff p (g - 1)).mpr hgp1, ↓reduceIte, eval_pure]
          omega
        · simp only [(thresholdPred_eq_false_iff p (g - 1)).mpr (by omega), Bool.false_eq_true,
            ↓reduceIte]
          exact eval_lowerBoundQ_thresholdOracle hlp (by omega)
      · simp only [hlg_lt, ↓reduceIte, eval_pure]; omega
  · simp only [hgh, ↓reduceIte]
    by_cases hlh : lo < hi
    · simp only [hlh, ↓reduceIte, eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
      by_cases hhp : hi - 1 < p
      · simp only [(thresholdPred_eq_true_iff p (hi - 1)).mpr hhp, ↓reduceIte, eval_pure]
        omega
      · simp only [(thresholdPred_eq_false_iff p (hi - 1)).mpr (by omega), Bool.false_eq_true,
          ↓reduceIte]
        exact eval_lowerBoundQ_thresholdOracle hlp (by omega)
    · simp only [hlh, ↓reduceIte, eval_pure]; omega

/-- When the true threshold matches the guess `g ≤ hi`, `guessThenBinarySearchQ g lo hi`
makes at most `2` total tests and at most `1` negative test. -/
theorem frustration_guessThenBinarySearchQ_self {g lo hi : ℕ} (hgh : g ≤ hi) :
    totalTests (guessThenBinarySearchQ g lo hi) (thresholdOracle g) ≤ 2 ∧
    negativeTests (guessThenBinarySearchQ g lo hi) (thresholdOracle g) ≤ 1 := by
  unfold guessThenBinarySearchQ
  by_cases hlt : g < hi
  · simp only [hlt, ↓reduceIte, totalTests_bind, totalTests_ask, negativeTests_bind,
      negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff g g).mpr le_rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hlg_lt : lo < g
    · simp only [hlg_lt, ↓reduceIte, totalTests_bind, totalTests_ask, negativeTests_bind,
        negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
        (thresholdPred_eq_true_iff g (g - 1)).mpr (by omega), ↓reduceIte,
        totalTests_pure, negativeTests_pure, add_zero]
      omega
    · simp only [hlg_lt, ↓reduceIte, totalTests_pure, negativeTests_pure, add_zero]
      omega
  · simp only [hlt, ↓reduceIte]
    by_cases hlh : lo < hi
    · have hg_eq : g = hi := by omega
      subst hg_eq
      simp only [hlh, ↓reduceIte, totalTests_bind, totalTests_ask, negativeTests_bind,
        negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
        (thresholdPred_eq_true_iff g (g - 1)).mpr (by omega), ↓reduceIte,
        totalTests_pure, negativeTests_pure, add_zero]
      omega
    · simp only [hlh, ↓reduceIte, totalTests_pure, negativeTests_pure]
      omega

/-- Information-theoretic query lower bound directly from `Cslib.FreeM.exists_countQueries_ge_clog`
and `Cslib.Query.ProbeQuery.cardResponse_le_two`: every correct CAT algorithm on `[lo, hi)` makes
at least `⌈log₂(hi - lo + 1)⌉` total tests on some threshold `p ∈ [lo, hi]`. -/
theorem exists_totalTests_ge_clog {A : FreeM ProbeQuery ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hA : IsCorrectCAT A lo hi) :
    ∃ p, lo ≤ p ∧ p ≤ hi ∧ Nat.clog 2 (hi - lo + 1) ≤ totalTests A (thresholdOracle p) := by
  rw [isCorrectCAT_iff] at hA
  let oracles : Fin (hi - lo + 1) → ({ι : Type} → ProbeQuery ι → ι) :=
    fun i ↦ thresholdOracle (lo + i.val)
  have hinj : Function.Injective (fun i ↦ A.eval (oracles i)) := by
    intro i j hij
    dsimp only at hij
    have hi_eval : A.eval (oracles i) = lo + i.val := hA (lo + i.val) (by omega) (by omega)
    have hj_eval : A.eval (oracles j) = lo + j.val := hA (lo + j.val) (by omega) (by omega)
    exact Fin.ext (by omega)
  obtain ⟨i, hi_lb⟩ :=
    exists_countQueries_ge_clog 2 (fun {_} op ↦ ProbeQuery.cardResponse_le_two op) A oracles
      (Nat.succ_pos _) hinj
  refine ⟨lo + i.val, by omega, by omega, ?_⟩
  rw [totalTests_eq_countQueries]
  exact hi_lb

/-- Quantitative optimality-ratio lower bound for EVERY correct CAT algorithm on `[lo, hi)`:
there is an instance `p ∈ [lo, hi]` and a correct CAT algorithm `B` such that `A` makes at least
`⌈log₂(hi - lo + 1)⌉` total tests while `B` makes at most `2` total tests and at most `1` negative
test. -/
theorem every_cat_algorithm_optimality_gap {A : FreeM ProbeQuery ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hA : IsCorrectCAT A lo hi) :
    ∃ p, lo ≤ p ∧ p ≤ hi ∧
      ∃ B : FreeM ProbeQuery ℕ, IsCorrectCAT B lo hi ∧
        Nat.clog 2 (hi - lo + 1) ≤ totalTests A (thresholdOracle p) ∧
        totalTests B (thresholdOracle p) ≤ 2 ∧
        negativeTests B (thresholdOracle p) ≤ 1 := by
  obtain ⟨p, hlp, hph, hlb⟩ := exists_totalTests_ge_clog hle hA
  obtain ⟨htot, hneg⟩ := frustration_guessThenBinarySearchQ_self (lo := lo) hph
  exact ⟨p, hlp, hph, guessThenBinarySearchQ p lo hi,
    isCorrectCAT_guessThenBinarySearchQ hlp, hlb, htot, hneg⟩

/-- Proof of Conjecture (`main.tex:780-782`) for total tests: no CAT algorithm family can be
instance optimal. -/
theorem no_total_instance_optimal_cat_algorithm (alg : ℕ → FreeM ProbeQuery ℕ) :
    ¬ IsTotalInstanceOptimal alg := by
  rw [isTotalInstanceOptimal_iff]
  rintro ⟨hcorr, c, b, hbound⟩
  set k := 2 * c + b + 1
  set n := 2 ^ k
  obtain ⟨p, _, hpn, B, hB, hlb, hBtot, _⟩ :=
    every_cat_algorithm_optimality_gap (Nat.zero_le n) (hcorr n)
  have hspec := hbound n p hpn B hB
  have hclog : k ≤ Nat.clog 2 (n - 0 + 1) := by
    rw [Nat.sub_zero]
    calc k = Nat.clog 2 (2 ^ k) := (Nat.clog_pow 2 k (by decide)).symm
      _ ≤ Nat.clog 2 (2 ^ k + 1) := Nat.clog_mono_right 2 (by omega)
  have hmul : c * totalTests B (thresholdOracle p) ≤ c * 2 := Nat.mul_le_mul_left c hBtot
  omega

/-- Proof of Conjecture (`main.tex:780-782`) for the two-dimensional frustration measure:
no CAT algorithm family can be frustration instance optimal. -/
theorem no_frustration_instance_optimal_cat_algorithm (alg : ℕ → FreeM ProbeQuery ℕ) :
    ¬ IsFrustrationInstanceOptimal alg :=
  fun h ↦ no_total_instance_optimal_cat_algorithm alg h.toTotal

/-! ### Two-Dimensional Pareto Trade-Off (Egg-Dropping / Binomial Lower Bound) -/

/-- Pascal-sum identity:
`(∑ j < k + 2, C(T, j)) + (∑ j < k + 1, C(T, j)) = ∑ j < k + 2, C(T + 1, j)`. -/
private theorem sum_choose_succ_eq (T k : ℕ) :
    (∑ j ∈ Finset.range (k + 2), Nat.choose T j) +
      (∑ j ∈ Finset.range (k + 1), Nat.choose T j) =
    ∑ j ∈ Finset.range (k + 2), Nat.choose (T + 1) j := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ, Nat.choose_succ_succ]
    omega
  | succ k ih =>
    have h1 :
        ∑ j ∈ Finset.range (k + 1 + 2), Nat.choose T j =
          (∑ j ∈ Finset.range (k + 2), Nat.choose T j) + Nat.choose T (k + 2) :=
      Finset.sum_range_succ (fun j ↦ Nat.choose T j) (k + 2)
    have h2 :
        ∑ j ∈ Finset.range (k + 1 + 1), Nat.choose T j =
          (∑ j ∈ Finset.range (k + 1), Nat.choose T j) + Nat.choose T (k + 1) :=
      Finset.sum_range_succ (fun j ↦ Nat.choose T j) (k + 1)
    have h3 :
        ∑ j ∈ Finset.range (k + 1 + 2), Nat.choose (T + 1) j =
          (∑ j ∈ Finset.range (k + 2), Nat.choose (T + 1) j) + Nat.choose (T + 1) (k + 2) :=
      Finset.sum_range_succ (fun j ↦ Nat.choose (T + 1) j) (k + 2)
    have hpas : Nat.choose (T + 1) (k + 2) = Nat.choose T (k + 1) + Nat.choose T (k + 2) := by
      rw [Nat.choose_succ_succ, Nat.add_comm]
    omega

/-- Egg-dropping / bounded-negative decision-tree bound: if a `FreeM ProbeQuery` program
distinguishes `|S|` oracles using at most `T` total queries and at most `k` negative queries on
every oracle in `S`, then `|S| ≤ ∑ j ≤ k, choose T j`. -/
private theorem card_le_sum_choose_of_bounds {α : Type} {ι : Type*}
    (A : FreeM ProbeQuery α) (S : Finset ι) (oracles : ι → ({ρ : Type} → ProbeQuery ρ → ρ))
    (T k : ℕ)
    (htot : ∀ i ∈ S, totalTests A (oracles i) ≤ T)
    (hneg : ∀ i ∈ S, negativeTests A (oracles i) ≤ k)
    (hinj : Set.InjOn (fun i ↦ A.eval (oracles i)) ↑S) :
    S.card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose T j := by
  classical
  induction A generalizing S T k with
  | pure a =>
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ hinj hx hy rfl
    have h1 : 1 ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose T j := by
      calc 1 = Nat.choose T 0 := (Nat.choose_zero_right T).symm
        _ ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose T j :=
            Finset.single_le_sum (f := fun j ↦ Nat.choose T j) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.succ_pos k))
    omega
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
      · simp
      have hTpos : 1 ≤ T := by
        have h := htot i₀ hi₀
        change totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i₀) ≤ T at h
        rw [totalTests_liftBind] at h
        omega
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      set S_t := S.filter (fun i ↦ oracles i (.probe m) = true)
      set S_f := S.filter (fun i ↦ oracles i (.probe m) = false)
      have hpart : S.card = S_t.card + S_f.card := by
        have hdisj : Disjoint S_t S_f := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          simp [h1] at h2
        have hunion : S_t ∪ S_f = S := by
          ext i
          simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter]
          cases oracles i (.probe m) <;> simp
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hSt : S_t.card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose T' j := by
        apply ih true S_t T' k
        · intro i hi
          have ⟨him, hval⟩ := Finset.mem_filter.mp hi
          have h := htot i him
          change totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i) ≤ T' + 1 at h
          rw [totalTests_liftBind, hval] at h
          omega
        · intro i hi
          have ⟨him, hval⟩ := Finset.mem_filter.mp hi
          have h := hneg i him
          change negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i) ≤ k at h
          rw [negativeTests_liftBind, hval] at h
          simpa using h
        · intro i hi j hj heq
          have ⟨him, hvi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
          have ⟨hjm, hvj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
          exact hinj (Finset.mem_coe.mpr him) (Finset.mem_coe.mpr hjm)
            (by simpa [FreeM.liftBind_eq, hvi, hvj] using heq)
      cases k with
      | zero =>
        have hSf_empty : S_f = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have ⟨him, hval⟩ := Finset.mem_filter.mp hi
          have h := hneg i him
          change negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i) ≤ 0 at h
          rw [negativeTests_liftBind, hval] at h
          simp at h
        rw [hpart, hSf_empty, Finset.card_empty, add_zero]
        simpa using hSt
      | succ k' =>
        have hSf : S_f.card ≤ ∑ j ∈ Finset.range (k' + 1), Nat.choose T' j := by
          apply ih false S_f T' k'
          · intro i hi
            have ⟨him, hval⟩ := Finset.mem_filter.mp hi
            have h := htot i him
            change totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i) ≤ T' + 1 at h
            rw [totalTests_liftBind, hval] at h
            omega
          · intro i hi
            have ⟨him, hval⟩ := Finset.mem_filter.mp hi
            have h := hneg i him
            change negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) (oracles i) ≤
              k' + 1 at h
            rw [negativeTests_liftBind, hval] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            omega
          · intro i hi j hj heq
            have ⟨him, hvi⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
            have ⟨hjm, hvj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
            exact hinj (Finset.mem_coe.mpr him) (Finset.mem_coe.mpr hjm)
              (by simpa [FreeM.liftBind_eq, hvi, hvj] using heq)
        have hsum := sum_choose_succ_eq T' k'
        change S.card ≤ ∑ j ∈ Finset.range (k' + 2), Nat.choose (T' + 1) j
        change S_t.card ≤ ∑ j ∈ Finset.range (k' + 2), Nat.choose T' j at hSt
        omega

/-- Two-dimensional worst-case Pareto trade-off for CAT algorithms: any correct CAT algorithm on
`[lo, hi)` making at most `T` total tests and at most `k` negative tests satisfies
`hi - lo + 1 ≤ ∑ j ≤ k, choose T j`. -/
theorem egg_dropping_cat_tradeoff {A : FreeM ProbeQuery ℕ} {lo hi T k : ℕ} (hle : lo ≤ hi)
    (hA : IsCorrectCAT A lo hi)
    (htot : ∀ p, lo ≤ p → p ≤ hi → totalTests A (thresholdOracle p) ≤ T)
    (hneg : ∀ p, lo ≤ p → p ≤ hi → negativeTests A (thresholdOracle p) ≤ k) :
    hi - lo + 1 ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose T j := by
  rw [isCorrectCAT_iff] at hA
  let oracles : Fin (hi - lo + 1) → ({ρ : Type} → ProbeQuery ρ → ρ) :=
    fun i ↦ thresholdOracle (lo + i.val)
  have hinj :
      Set.InjOn (fun i : Fin (hi - lo + 1) ↦ A.eval (oracles i))
        (Finset.univ : Finset (Fin (hi - lo + 1))) := by
    intro i _ j _ hij
    dsimp only at hij
    have hi_eval : A.eval (oracles i) = lo + i.val := hA (lo + i.val) (by omega) (by omega)
    have hj_eval : A.eval (oracles j) = lo + j.val := hA (lo + j.val) (by omega) (by omega)
    exact Fin.ext (by omega)
  have h := card_le_sum_choose_of_bounds A Finset.univ oracles T k
    (fun i _ ↦ htot (lo + i.val) (by omega) (by omega))
    (fun i _ ↦ hneg (lo + i.val) (by omega) (by omega))
    hinj
  simpa using h

/-- For every `n ≥ 4`, `Nat.clog 2 n + 2 ≤ n` (since `n ≤ 2 ^ (n - 2)`). -/
private theorem clog_two_add_two_le {n : ℕ} (hn : 4 ≤ n) :
    Nat.clog 2 n + 2 ≤ n := by
  suffices h : n ≤ 2 ^ (n - 2) by
    have hclog : Nat.clog 2 n ≤ n - 2 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hm2 : m - 2 + 1 = m + 1 - 2 := by omega
    rw [← hm2, pow_succ]
    omega

/-- No worst-case Pareto-dominant CAT algorithm exists: for every `n ≥ 4`, no correct CAT algorithm
on `[0, n)` can simultaneously match Sequential Search's negative tests (`≤ 1`) and Binary Search's
total tests (`≤ 1 + ⌈log₂ n⌉`). -/
theorem no_cat_algorithm_matches_sequential_neg_and_binary_total {n : ℕ} (hn : 4 ≤ n)
    (A : FreeM ProbeQuery ℕ) (hA : IsCorrectCAT A 0 n)
    (htot : ∀ p, p ≤ n → totalTests A (thresholdOracle p) ≤ 1 + Nat.clog 2 n)
    (hneg : ∀ p, p ≤ n → negativeTests A (thresholdOracle p) ≤ 1) :
    False := by
  have htrade := egg_dropping_cat_tradeoff (lo := 0) (hi := n)
    (T := 1 + Nat.clog 2 n) (k := 1) (Nat.zero_le n) hA
    (fun p _ hp ↦ htot p hp) (fun p _ hp ↦ hneg p hp)
  simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.choose_one_right] at htrade
  have hlog := clog_two_add_two_le hn
  omega

/-! ### Unconditional Joint Non-Vacuity Witness -/

/-- Unconditional non-degenerate joint non-vacuity witness on domain size `n = 33`, threshold
`p = 17` induced by the strictly decreasing difficulty array `D i = 100 - i` and target success
threshold `t = 83`:
1. `D` is monotonically decreasing on `[0, 33)` and coincides with `thresholdPred 17`.
2. All five CAT algorithms (`sequentialSearchQ`, `binarySearchQ`, `doublingSearchQ`, `funSearchQ`,
   `frustratingSearchQ`) are simultaneously correct (`IsCorrectCAT` and `QueriesWithin`).
3. `funSearchQ` is strictly `MoreFun` than `frustratingSearchQ` (`⟨2, 8⟩` vs `⟨11, 17⟩`).
4. `funSearchQ` and `sequentialSearchQ` are `FunNonComparable` and `ParetoNonComparable`
   (`⟨2, 8⟩` vs `⟨1, 18⟩`). -/
theorem nonvacuity_cat_framework_witness :
    let D : ℕ → ℕ := fun i ↦ 100 - i
    (∀ i j, 0 ≤ i → i ≤ j → j < 33 → D j ≤ D i) ∧
    (∀ i, 0 ≤ i → i < 33 → difficultyPred D 83 i = thresholdPred 17 i) ∧
    IsCorrectCAT (sequentialSearchQ 0 33) 0 33 ∧
    IsCorrectCAT (binarySearchQ 0 33) 0 33 ∧
    IsCorrectCAT (doublingSearchQ 0 33) 0 33 ∧
    IsCorrectCAT (funSearchQ 0 33) 0 33 ∧
    IsCorrectCAT (frustratingSearchQ 0 33) 0 33 ∧
    QueriesWithin 0 33 (funSearchQ 0 33) ∧
    QueriesWithin 0 33 (frustratingSearchQ 0 33) ∧
    MoreFun (frustration (funSearchQ 0 33) (thresholdOracle 17))
      (frustration (frustratingSearchQ 0 33) (thresholdOracle 17)) ∧
    FunNonComparable (frustration (funSearchQ 0 33) (thresholdOracle 17))
      (frustration (sequentialSearchQ 0 33) (thresholdOracle 17)) := by
  have hfun : frustration (funSearchQ 0 33) (thresholdOracle 17) = ⟨2, 8⟩ := by
    simpa using frustration_funSearchQ_two_pow_add_one (lo := 0) (hi := 33) (k := 4)
      (by omega) (by decide)
  have hfrust : frustration (frustratingSearchQ 0 33) (thresholdOracle 17) = ⟨11, 17⟩ := by
    simpa using frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 33) (k := 4)
      (by omega) (by decide)
  refine ⟨fun i j _ hij _ ↦ by dsimp only; omega, fun i _ hi ↦ ?_,
    isCorrectCAT_sequentialSearchQ 0 33, isCorrectCAT_binarySearchQ 0 33,
    isCorrectCAT_doublingSearchQ 0 33, isCorrectCAT_funSearchQ 0 33,
    isCorrectCAT_frustratingSearchQ 0 33, queriesWithin_funSearchQ 0 33,
    queriesWithin_frustratingSearchQ 0 33, ?_, funSearch_incomparable_sequentialSearch.1⟩
  · by_cases h : i < 17
    · rw [(difficultyPred_eq_true_iff _ _ _).mpr (by omega),
        (thresholdPred_eq_true_iff _ _).mpr h]
    · rw [(difficultyPred_eq_false_iff _ _ _).mpr (by omega),
        (thresholdPred_eq_false_iff _ _).mpr (by omega)]
  · rw [hfun, hfrust, moreFun_iff]
    decide

end Papers.arxiv_2403_06547
