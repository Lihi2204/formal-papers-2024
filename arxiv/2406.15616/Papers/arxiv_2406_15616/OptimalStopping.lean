module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "An Optimal Selection
   Problem Associated with the Poisson Process", arXiv:2406.15616,
   https://arxiv.org/abs/2406.15616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Last-Success Optimal Stopping Model and Monotone Case

This module formalizes Section 2 ("The Mathematical Model") of Zakaria Derbazi,
*An Optimal Selection Problem Associated with the Poisson Process* (`arXiv:2406.15616v1`,
`CZ_20240918v1.tex` lines 54–143) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_15616.zeroSuccessProb`, `Papers.arxiv_2406_15616.oneSuccessProb`,
  `Papers.arxiv_2406_15616.poissonBinomialPGF`,
  `Papers.arxiv_2406_15616.hasDerivAt_poissonBinomialPGF_zero`:
  the Poisson-binomial zero-success and one-success probabilities `s₀(k, n)` and `s₁(k, n)`,
  recurrences, positivity, and probability generating function identities.
* `Papers.arxiv_2406_15616.posteriorNorm`, `Papers.arxiv_2406_15616.posteriorMass`,
  `Papers.arxiv_2406_15616.condZeroSuccess`, `Papers.arxiv_2406_15616.condOneSuccess`:
  posterior trial count weights `f_k(t) \binom{k+j}{k} \pi_{k+j} (1 - t)^j` and conditional
  zero- and one-success rewards `\mathcal{S}_0(t, k)` and `\mathcal{S}_1(t, k)`.
* `Papers.arxiv_2406_15616.condZeroSuccess_one`, `Papers.arxiv_2406_15616.condOneSuccess_one`,
  `Papers.arxiv_2406_15616.monotoneOn_condZeroSuccess`,
  `Papers.arxiv_2406_15616.strictMonoOn_condZeroSuccess`,
  `Papers.arxiv_2406_15616.myopicCutoff`,
  `Papers.arxiv_2406_15616.sign_condOneSuccess_sub_condZeroSuccess`,
  `Papers.arxiv_2406_15616.condOneSuccess_le_condZeroSuccess_iff`:
  Lemma 1, establishing boundary values, monotonicity of `\mathcal{S}_0`,
  and existence, uniqueness, and sign characterization of the myopic cutoffs `a_k \in [0, 1)`.
* `Papers.arxiv_2406_15616.myopicStoppingSet`, `Papers.arxiv_2406_15616.IsClosedStoppingSet`,
  `Papers.arxiv_2406_15616.isClosedStoppingSet_myopicStoppingSet_iff`,
  `Papers.arxiv_2406_15616.prob_noSuccessEvent`, `Papers.arxiv_2406_15616.prob_oneSuccessEvent`,
  `Papers.arxiv_2406_15616.optimalContinuationValue_le_condZeroSuccess`:
  Markovian stopping sets, equivalence between closure of the myopic stopping set and antitone
  cutoffs `a_1 \ge a_2 \ge \cdots`, exact independent-trial probabilities, and finite-horizon
  backward-induction optimality of the myopic rule in the monotone case.

## Source correspondence

* `CZ_20240918v1.tex` (`arXiv:2406.15616v1`, lines 54–143):
  - `\eqref{s0}`, `\eqref{s0sm}`, and Poisson-binomial PGF: `zeroSuccessProb`, `oneSuccessProb`,
    `poissonBinomialPGF`, `poissonBinomialPGF_zero`, `hasDerivAt_poissonBinomialPGF_zero`.
  - `\eqref{posterior}`: `posteriorNorm`, `posteriorMass`, `posteriorNorm_eq_inv_tsum_ge`,
    `tsum_posteriorMass_of_Icc`.
  - `\eqref{S0}` and `\eqref{S1}`: `condZeroSuccess`, `condOneSuccess` (noting that the lower
    summation index `j = m` in `\eqref{S1}` is equivalent to `j = 0` or `j = 1` because
    `oneSuccessProb p (k + 1) k = 0`).
  - Lemma 1: `condZeroSuccess_one`, `condOneSuccess_one`,
    `monotoneOn_condZeroSuccess`, `strictMonoOn_condZeroSuccess`, `myopicCutoff`,
    `myopicCutoff_mem_Ico`, `sign_condOneSuccess_sub_condZeroSuccess`,
    `condOneSuccess_le_condZeroSuccess_iff`, `myopicCutoff_unique`.
  - Markovian stopping sets and monotone case (lines 114–143): `myopicStoppingSet`,
    `IsClosedStoppingSet`, `isClosedStoppingSet_myopicStoppingSet_iff`, `prob_noSuccessEvent`,
    `prob_oneSuccessEvent`, `optimalContinuationValue_le_condZeroSuccess`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_15616

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Nat Topology

/-! ### Poisson-Binomial Zero- and One-Success Probabilities (`\eqref{s0}` and `\eqref{s0sm}`) -/

/-- Probability `s₀(k, n) = ∏_{j=k}^n (1 - p_j)` of zero successes across trials `k, ..., n`. -/
@[expose] def zeroSuccessProb (p : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc k n, (1 - p j)

/-- Probability `s₁(k, n) = s₀(k, n) ∑_{j=k}^n p_j / (1 - p_j)` of exactly one success across
trials `k, ..., n`. -/
@[expose] def oneSuccessProb (p : ℕ → ℝ) (k n : ℕ) : ℝ :=
  zeroSuccessProb p k n * ∑ j ∈ Finset.Icc k n, (p j / (1 - p j))

/-- Unfolding lemma for `zeroSuccessProb`. -/
theorem zeroSuccessProb_def (p : ℕ → ℝ) (k n : ℕ) :
    zeroSuccessProb p k n = ∏ j ∈ Finset.Icc k n, (1 - p j) := rfl

/-- Unfolding lemma for `oneSuccessProb`. -/
theorem oneSuccessProb_def (p : ℕ → ℝ) (k n : ℕ) :
    oneSuccessProb p k n = zeroSuccessProb p k n * ∑ j ∈ Finset.Icc k n, (p j / (1 - p j)) := rfl

/-- When `n < k`, the trial range `Finset.Icc k n` is empty, so `zeroSuccessProb p k n = 1`. -/
@[simp] theorem zeroSuccessProb_of_lt {p : ℕ → ℝ} {k n : ℕ} (h : n < k) :
    zeroSuccessProb p k n = 1 := by
  simp [zeroSuccessProb, Finset.Icc_eq_empty_of_lt h]

/-- When `n < k`, the trial range `Finset.Icc k n` is empty, so `oneSuccessProb p k n = 0`. -/
@[simp] theorem oneSuccessProb_of_lt {p : ℕ → ℝ} {k n : ℕ} (h : n < k) :
    oneSuccessProb p k n = 0 := by
  simp [oneSuccessProb, Finset.Icc_eq_empty_of_lt h]

/-- Single-trial zero-success probability: `s₀(k, k) = 1 - p_k`. -/
@[simp] theorem zeroSuccessProb_self (p : ℕ → ℝ) (k : ℕ) :
    zeroSuccessProb p k k = 1 - p k := by
  simp [zeroSuccessProb]

/-- Single-trial one-success probability: `s₁(k, k) = p_k` whenever `p_k ≠ 1`. -/
theorem oneSuccessProb_self {p : ℕ → ℝ} {k : ℕ} (hp : p k ≠ 1) :
    oneSuccessProb p k k = p k := by
  have h1 : 1 - p k ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  simp [oneSuccessProb, mul_div_cancel₀ _ h1]

/-- Step recurrence for `zeroSuccessProb`: `s₀(k, n + 1) = s₀(k, n) (1 - p_{n+1})` for
`k ≤ n + 1`. -/
theorem zeroSuccessProb_succ {p : ℕ → ℝ} {k n : ℕ} (h : k ≤ n + 1) :
    zeroSuccessProb p k (n + 1) = zeroSuccessProb p k n * (1 - p (n + 1)) := by
  have hnot : n + 1 ∉ Finset.Icc k n := by simp
  simp only [zeroSuccessProb]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.prod_insert hnot]
  ring

/-- Step recurrence for `oneSuccessProb`:
`s₁(k, n + 1) = s₁(k, n) (1 - p_{n+1}) + s₀(k, n) p_{n+1}` for `k ≤ n + 1` and `p_{n+1} ≠ 1`. -/
theorem oneSuccessProb_succ {p : ℕ → ℝ} {k n : ℕ} (h : k ≤ n + 1) (hp : p (n + 1) ≠ 1) :
    oneSuccessProb p k (n + 1) =
      oneSuccessProb p k n * (1 - p (n + 1)) + zeroSuccessProb p k n * p (n + 1) := by
  have h1 : 1 - p (n + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have hnot : n + 1 ∉ Finset.Icc k n := by simp
  simp only [oneSuccessProb]
  rw [zeroSuccessProb_succ h, ← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.sum_insert hnot]
  calc
    (zeroSuccessProb p k n * (1 - p (n + 1))) *
        (p (n + 1) / (1 - p (n + 1)) + ∑ j ∈ Finset.Icc k n, p j / (1 - p j))
      = zeroSuccessProb p k n * ((1 - p (n + 1)) * (p (n + 1) / (1 - p (n + 1)))) +
          (zeroSuccessProb p k n * ∑ j ∈ Finset.Icc k n, p j / (1 - p j)) * (1 - p (n + 1)) := by
          ring
    _ = zeroSuccessProb p k n * p (n + 1) +
          (zeroSuccessProb p k n * ∑ j ∈ Finset.Icc k n, p j / (1 - p j)) * (1 - p (n + 1)) := by
          rw [mul_div_cancel₀ _ h1]
    _ = (zeroSuccessProb p k n * ∑ j ∈ Finset.Icc k n, p j / (1 - p j)) * (1 - p (n + 1)) +
          zeroSuccessProb p k n * p (n + 1) := by ring

/-- Strict positivity of `zeroSuccessProb p k n` when `p j < 1` for all `j ∈ [k, n]`. -/
theorem zeroSuccessProb_pos {p : ℕ → ℝ} {k n : ℕ} (hp : ∀ j ∈ Finset.Icc k n, p j < 1) :
    0 < zeroSuccessProb p k n :=
  Finset.prod_pos fun j hj ↦ sub_pos.mpr (hp j hj)

/-- Nonnegativity of `zeroSuccessProb p k n` when `p j ≤ 1` for all `j ∈ [k, n]`. -/
theorem zeroSuccessProb_nonneg {p : ℕ → ℝ} {k n : ℕ} (hp : ∀ j ∈ Finset.Icc k n, p j ≤ 1) :
    0 ≤ zeroSuccessProb p k n :=
  Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hp j hj)

/-- Upper bound `zeroSuccessProb p k n ≤ 1` when `0 ≤ p j ≤ 1` on `[k, n]`. -/
theorem zeroSuccessProb_le_one {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, 0 ≤ p j ∧ p j ≤ 1) :
    zeroSuccessProb p k n ≤ 1 := by
  classical
  have hgen : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) → ∏ j ∈ s, (1 - p j) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have hpa := hs a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∏ j ∈ s, (1 - p j) :=
        Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hs j (Finset.mem_insert_of_mem hj)).2
      have hih := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      nlinarith [sub_le_self 1 hpa.1, hs0, hih]
  exact hgen (Finset.Icc k n) hp

/-- Nonnegativity of `oneSuccessProb p k n` when `0 ≤ p j < 1` on `[k, n]`. -/
theorem oneSuccessProb_nonneg {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, 0 ≤ p j ∧ p j < 1) :
    0 ≤ oneSuccessProb p k n := by
  refine mul_nonneg (zeroSuccessProb_nonneg fun j hj ↦ (hp j hj).2.le) ?_
  exact Finset.sum_nonneg fun j hj ↦ div_nonneg (hp j hj).1 (sub_nonneg.mpr (hp j hj).2.le)

/-- Strict positivity of `oneSuccessProb p k n` when `k ≤ n` and `0 < p j < 1` on `[k, n]`. -/
theorem oneSuccessProb_pos {p : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hp : ∀ j ∈ Finset.Icc k n, 0 < p j ∧ p j < 1) :
    0 < oneSuccessProb p k n := by
  refine mul_pos (zeroSuccessProb_pos fun j hj ↦ (hp j hj).2) ?_
  refine Finset.sum_pos (fun j hj ↦ div_pos (hp j hj).1 (sub_pos.mpr (hp j hj).2)) ?_
  exact ⟨k, Finset.left_mem_Icc.mpr hkn⟩

/-- Sum of zero- and one-success probabilities is bounded by `1` when `0 ≤ p j < 1`. -/
theorem zeroSuccessProb_add_oneSuccessProb_le_one {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, 0 ≤ p j ∧ p j < 1) :
    zeroSuccessProb p k n + oneSuccessProb p k n ≤ 1 := by
  induction n with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hp0 := hp 0 (Finset.left_mem_Icc.mpr le_rfl)
      rw [zeroSuccessProb_self, oneSuccessProb_self hp0.2.ne]; linarith
    · simp [zeroSuccessProb_of_lt hk, oneSuccessProb_of_lt hk]
  | succ n ih =>
    rcases lt_or_ge (n + 1) k with hlt | hle
    · simp [zeroSuccessProb_of_lt hlt, oneSuccessProb_of_lt hlt]
    · have hp' : ∀ j ∈ Finset.Icc k n, 0 ≤ p j ∧ p j < 1 :=
        fun j hj ↦ hp j (Finset.Icc_subset_Icc_right (Nat.le_succ n) hj)
      have hpn := hp (n + 1) (Finset.right_mem_Icc.mpr hle)
      have h1p : 0 ≤ 1 - p (n + 1) := sub_nonneg.mpr hpn.2.le
      rw [zeroSuccessProb_succ hle, oneSuccessProb_succ hle hpn.2.ne]
      have h01 : zeroSuccessProb p k n + oneSuccessProb p k n ≤ 1 := ih hp'
      have hs0_le1 : zeroSuccessProb p k n ≤ 1 :=
        zeroSuccessProb_le_one fun j hj ↦ ⟨(hp' j hj).1, (hp' j hj).2.le⟩
      have hsum : (1 - p (n + 1)) + p (n + 1) = 1 := sub_add_cancel 1 (p (n + 1))
      have hstep1 :
          (zeroSuccessProb p k n + oneSuccessProb p k n) * (1 - p (n + 1)) ≤
            1 * (1 - p (n + 1)) :=
        mul_le_mul_of_nonneg_right h01 h1p
      have hstep2 : zeroSuccessProb p k n * p (n + 1) ≤ 1 * p (n + 1) :=
        mul_le_mul_of_nonneg_right hs0_le1 hpn.1
      have hrel :
          zeroSuccessProb p k n * (1 - p (n + 1)) +
            (oneSuccessProb p k n * (1 - p (n + 1)) + zeroSuccessProb p k n * p (n + 1)) =
          (zeroSuccessProb p k n + oneSuccessProb p k n) * (1 - p (n + 1)) +
            zeroSuccessProb p k n * p (n + 1) := by ring
      linarith

/-- Upper bound `oneSuccessProb p k n ≤ 1` when `0 ≤ p j < 1` on `[k, n]`. -/
theorem oneSuccessProb_le_one {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, 0 ≤ p j ∧ p j < 1) :
    oneSuccessProb p k n ≤ 1 := by
  have h0 : 0 ≤ zeroSuccessProb p k n := zeroSuccessProb_nonneg fun j hj ↦ (hp j hj).2.le
  linarith [zeroSuccessProb_add_oneSuccessProb_le_one hp]

/-- Strict monotonicity in the upper endpoint: `s₀(k, n₂) < s₀(k, n₁)` whenever `k ≤ n₁ + 1`,
`n₁ < n₂`, and `0 < p j < 1` on `[k, n₂]`. -/
theorem zeroSuccessProb_strictAnti_right {p : ℕ → ℝ} {k n₁ n₂ : ℕ} (hk : k ≤ n₁ + 1)
    (hn : n₁ < n₂) (hp : ∀ j ∈ Finset.Icc k n₂, 0 < p j ∧ p j < 1) :
    zeroSuccessProb p k n₂ < zeroSuccessProb p k n₁ := by
  induction n₂, hn using Nat.le_induction with
  | base =>
    have hp1 := hp (n₁ + 1) (Finset.right_mem_Icc.mpr hk)
    have hpos : 0 < zeroSuccessProb p k n₁ :=
      zeroSuccessProb_pos fun j hj ↦
        (hp j (Finset.Icc_subset_Icc_right (Nat.le_succ n₁) hj)).2
    rw [zeroSuccessProb_succ hk]
    nlinarith [hp1.1, hp1.2]
  | succ m hm ih =>
    have hkm : k ≤ m + 1 := hk.trans (by omega)
    have hp_m : ∀ j ∈ Finset.Icc k m, 0 < p j ∧ p j < 1 :=
      fun j hj ↦ hp j (Finset.Icc_subset_Icc_right (Nat.le_succ m) hj)
    have hpm1 := hp (m + 1) (Finset.right_mem_Icc.mpr hkm)
    have hpos : 0 < zeroSuccessProb p k m := zeroSuccessProb_pos fun j hj ↦ (hp_m j hj).2
    rw [zeroSuccessProb_succ hkm]
    have hstep : zeroSuccessProb p k m * (1 - p (m + 1)) < zeroSuccessProb p k m := by
      nlinarith [hpm1.1, hpm1.2]
    exact hstep.trans (ih hp_m)

/-- Probability generating function `z ↦ ∏_{j=k}^n (1 - p_j + z p_j)` of the number of successes
among trials `k, ..., n`. -/
@[expose] def poissonBinomialPGF (p : ℕ → ℝ) (k n : ℕ) (z : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc k n, (1 - p j + z * p j)

/-- Unfolding lemma for `poissonBinomialPGF`. -/
theorem poissonBinomialPGF_def (p : ℕ → ℝ) (k n : ℕ) (z : ℝ) :
    poissonBinomialPGF p k n z = ∏ j ∈ Finset.Icc k n, (1 - p j + z * p j) := rfl

/-- Evaluating the Poisson-binomial PGF at `z = 0` recovers `zeroSuccessProb p k n`. -/
@[simp] theorem poissonBinomialPGF_zero (p : ℕ → ℝ) (k n : ℕ) :
    poissonBinomialPGF p k n 0 = zeroSuccessProb p k n := by
  simp [poissonBinomialPGF, zeroSuccessProb]

private lemma hasDerivAt_finset_prod_zero (p : ℕ → ℝ) (s : Finset ℕ) (hp : ∀ j ∈ s, p j ≠ 1) :
    HasDerivAt (fun z : ℝ ↦ ∏ j ∈ s, (1 - p j + z * p j))
      ((∏ j ∈ s, (1 - p j)) * ∑ j ∈ s, (p j / (1 - p j))) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert a s ha ih =>
    have hpa : p a ≠ 1 := hp a (Finset.mem_insert_self a s)
    have h1a : 1 - p a ≠ 0 := sub_ne_zero.mpr (Ne.symm hpa)
    have ih' := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    have hf : HasDerivAt (fun z : ℝ ↦ 1 - p a + z * p a) (1 * p a) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (p a)).const_add (1 - p a)
    have hmul := hf.mul ih'
    have hfun : (fun z : ℝ ↦ ∏ j ∈ insert a s, (1 - p j + z * p j)) =
        fun z : ℝ ↦ (1 - p a + z * p a) * ∏ j ∈ s, (1 - p j + z * p j) := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    simp only [zero_mul, add_zero, one_mul]
    field_simp [h1a]

/-- Differentiating the Poisson-binomial PGF at `z = 0` yields `oneSuccessProb p k n`. -/
theorem hasDerivAt_poissonBinomialPGF_zero {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, p j ≠ 1) :
    HasDerivAt (poissonBinomialPGF p k n) (oneSuccessProb p k n) 0 :=
  hasDerivAt_finset_prod_zero p (Finset.Icc k n) hp

/-- Derivative of `poissonBinomialPGF p k n` at `z = 0` equals `oneSuccessProb p k n`. -/
theorem deriv_poissonBinomialPGF_zero {p : ℕ → ℝ} {k n : ℕ}
    (hp : ∀ j ∈ Finset.Icc k n, p j ≠ 1) :
    deriv (poissonBinomialPGF p k n) 0 = oneSuccessProb p k n :=
  (hasDerivAt_poissonBinomialPGF_zero hp).deriv

/-! ### Posterior Distribution and Conditional Success Probabilities
(`\eqref{posterior}`, `\eqref{S0}`, `\eqref{S1}`) -/

/-- Posterior normalization factor
`f_k(t) = (\sum_{j=0}^\infty \binom{k+j}{k} \pi_{k+j} (1 - t)^j)^{-1}` from `\eqref{posterior}`. -/
@[expose] def posteriorNorm (π : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j)⁻¹

/-- Posterior probability mass `\mathbb{P}(N = k + j \mid N_t = k)` from `\eqref{posterior}`. -/
@[expose] def posteriorMass (π : ℕ → ℝ) (k : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  posteriorNorm π k t * (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j

/-- Conditional probability `\mathcal{S}_0(t, k)` of zero successes after state `(t, k)`
from `\eqref{S0}`. -/
@[expose] def condZeroSuccess (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  posteriorNorm π k t *
    ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
      zeroSuccessProb p (k + 1) (k + j)

/-- Conditional probability `\mathcal{S}_1(t, k)` of exactly one success after state `(t, k)`
from `\eqref{S1}`. -/
@[expose] def condOneSuccess (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  posteriorNorm π k t *
    ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
      oneSuccessProb p (k + 1) (k + j)

/-- Unfolding lemma for `posteriorNorm`. -/
theorem posteriorNorm_def (π : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    posteriorNorm π k t =
      (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j)⁻¹ := rfl

/-- Unfolding lemma for `posteriorMass`. -/
theorem posteriorMass_def (π : ℕ → ℝ) (k : ℕ) (t : ℝ) (j : ℕ) :
    posteriorMass π k t j =
      posteriorNorm π k t * (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j := rfl

/-- Unfolding lemma for `condZeroSuccess`. -/
theorem condZeroSuccess_def (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    condZeroSuccess π p t k =
      posteriorNorm π k t *
        ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
          zeroSuccessProb p (k + 1) (k + j) := rfl

/-- Unfolding lemma for `condOneSuccess`. -/
theorem condOneSuccess_def (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    condOneSuccess π p t k =
      posteriorNorm π k t *
        ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
          oneSuccessProb p (k + 1) (k + j) := rfl

private lemma choose_mul_one_sub_pow_le_inv_pow {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (k j : ℕ) :
    (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j ≤ (t ^ (k + 1))⁻¹ := by
  have ht0 : 0 < t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hbinom :
      ∑ m ∈ Finset.range (k + j + 2),
        t ^ m * (1 - t) ^ (k + j + 1 - m) * (Nat.choose (k + j + 1) m : ℝ) = 1 := by
    have h := add_pow t (1 - t) (k + j + 1)
    simp only [add_sub_cancel, one_pow] at h
    exact h.symm
  have hmem : k + 1 ∈ Finset.range (k + j + 2) := Finset.mem_range.mpr (by omega)
  have hterm_le :
      (Nat.choose (k + j + 1) (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ j ≤ 1 := by
    have hsingle := Finset.single_le_sum
      (f := fun m ↦ t ^ m * (1 - t) ^ (k + j + 1 - m) * (Nat.choose (k + j + 1) m : ℝ))
      (fun m _ ↦ by positivity) hmem
    have hsub : k + j + 1 - (k + 1) = j := by omega
    rw [hsub] at hsingle
    linarith
  have hchoose : (Nat.choose (k + j) k : ℝ) ≤ (Nat.choose (k + j + 1) (k + 1) : ℝ) := by
    exact_mod_cast (Nat.le_add_right _ _).trans (by rw [Nat.choose_succ_succ])
  have hpow_pos : 0 < t ^ (k + 1) := pow_pos ht0 (k + 1)
  have hprod : t ^ (k + 1) * ((Nat.choose (k + j) k : ℝ) * (1 - t) ^ j) ≤ 1 := by
    have hle1 :
        t ^ (k + 1) * ((Nat.choose (k + j) k : ℝ) * (1 - t) ^ j) ≤
          (Nat.choose (k + j + 1) (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ j := by
      have hcomm :
          (Nat.choose (k + j + 1) (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ j =
            (Nat.choose (k + j + 1) (k + 1) : ℝ) * ((1 - t) ^ j * t ^ (k + 1)) := by ring
      have hcomm2 :
          t ^ (k + 1) * ((Nat.choose (k + j) k : ℝ) * (1 - t) ^ j) =
            (Nat.choose (k + j) k : ℝ) * ((1 - t) ^ j * t ^ (k + 1)) := by ring
      rw [hcomm, hcomm2]
      exact mul_le_mul_of_nonneg_right hchoose (mul_nonneg (pow_nonneg h1t j) hpow_pos.le)
    exact hle1.trans hterm_le
  simpa using (le_inv_mul_iff₀ hpow_pos).mpr hprod

/-- Summability of the posterior weight series for any summable prior `π` and `t ∈ (0, 1]`. -/
theorem summable_posteriorWeight_of_Ioc {π : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable π) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j) := by
  have hshift0 : Summable (fun j : ℕ ↦ π (k + j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).mpr hπ_sum
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hshift0.mul_left (t ^ (k + 1))⁻¹)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _))
      (pow_nonneg (sub_nonneg.mpr ht.2) j)
  · calc
      (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j
        = ((Nat.choose (k + j) k : ℝ) * (1 - t) ^ j) * π (k + j) := by ring
      _ ≤ (t ^ (k + 1))⁻¹ * π (k + j) :=
          mul_le_mul_of_nonneg_right (choose_mul_one_sub_pow_le_inv_pow ht k j) (hπ_nonneg _)

/-- Summability of the posterior weight series on `[0, 1]` when `j ↦ \binom{k+j}{k} \pi_{k+j}` is
summable. -/
theorem summable_posteriorWeight_of_Icc {π : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n) {k : ℕ}
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j) := by
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hπ_sum
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _)) (pow_nonneg h1t0 j)
  · exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _))
      (pow_le_one₀ h1t0 (sub_le_self 1 ht.1))

private lemma summable_posterior_weighted {π : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    {k : ℕ} {t : ℝ} (ht1 : t ≤ 1)
    (hsum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j))
    {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) :
    Summable (fun j : ℕ ↦ π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j * f j) := by
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hsum
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hπ_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.mpr ht1) j)) (hf0 j)
  · calc
      π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j * f j
        = ((Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j) * f j := by ring
      _ ≤ (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j :=
          mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _))
            (pow_nonneg (sub_nonneg.mpr ht1) j)) (hf1 j)

/-- Summability of the series defining `condZeroSuccess` on `(0, 1]`. -/
theorem summable_condZeroSuccess_of_Ioc {π p : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable π) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦
      π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
        zeroSuccessProb p (k + 1) (k + j)) :=
  summable_posterior_weighted hπ_nonneg ht.2
    (summable_posteriorWeight_of_Ioc hπ_nonneg hπ_sum k ht)
    (fun j ↦ zeroSuccessProb_nonneg fun m hm ↦
      (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2)
    (fun j ↦ zeroSuccessProb_le_one fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))

/-- Summability of the series defining `condZeroSuccess` on `[0, 1]`. -/
theorem summable_condZeroSuccess_of_Icc {π p : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    {k : ℕ} (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦
      π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
        zeroSuccessProb p (k + 1) (k + j)) :=
  summable_posterior_weighted hπ_nonneg ht.2
    (summable_posteriorWeight_of_Icc hπ_nonneg hπ_sum ht)
    (fun j ↦ zeroSuccessProb_nonneg fun m hm ↦
      (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2)
    (fun j ↦ zeroSuccessProb_le_one fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))

/-- Summability of the series defining `condOneSuccess` on `(0, 1]`. -/
theorem summable_condOneSuccess_of_Ioc {π p : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable π) (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦
      π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
        oneSuccessProb p (k + 1) (k + j)) :=
  summable_posterior_weighted hπ_nonneg ht.2
    (summable_posteriorWeight_of_Ioc hπ_nonneg hπ_sum k ht)
    (fun j ↦ oneSuccessProb_nonneg fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))
    (fun j ↦ oneSuccessProb_le_one fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))

/-- Summability of the series defining `condOneSuccess` on `[0, 1]`. -/
theorem summable_condOneSuccess_of_Icc {π p : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    {k : ℕ} (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun j : ℕ ↦
      π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - t) ^ j *
        oneSuccessProb p (k + 1) (k + j)) :=
  summable_posterior_weighted hπ_nonneg ht.2
    (summable_posteriorWeight_of_Icc hπ_nonneg hπ_sum ht)
    (fun j ↦ oneSuccessProb_nonneg fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))
    (fun j ↦ oneSuccessProb_le_one fun m hm ↦
      hp m (by have := (Finset.mem_Icc.mp hm).1; omega))

/-- Strict positivity of `posteriorNorm π k t` on `[0, 1]` when `0 < π k`. -/
theorem posteriorNorm_pos_of_Icc {π : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    {k : ℕ} (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < posteriorNorm π k t := by
  rw [posteriorNorm, inv_pos]
  have hs := summable_posteriorWeight_of_Icc hπ_nonneg hπ_sum ht
  have h0 : 0 < (Nat.choose (k + 0) k : ℝ) * π (k + 0) * (1 - t) ^ 0 := by simpa using hπ_k
  exact lt_of_lt_of_le h0
    (hs.le_tsum 0 fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _))
      (pow_nonneg (sub_nonneg.mpr ht.2) j))

/-- Re-indexing equivalence for `\eqref{posterior}`: the posterior normalization factor equals
`(\sum_{n \ge k} \binom{n}{k} \pi_n (1 - t)^{n - k})^{-1}`. -/
theorem posteriorNorm_eq_inv_tsum_ge (π : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    posteriorNorm π k t =
      (∑' n : ℕ, if k ≤ n then (Nat.choose n k : ℝ) * π n * (1 - t) ^ (n - k) else 0)⁻¹ := by
  rw [posteriorNorm]
  congr 1
  have hshift := (add_right_injective k).tsum_eq
    (f := fun n : ℕ ↦ if k ≤ n then (Nat.choose n k : ℝ) * π n * (1 - t) ^ (n - k) else 0)
    fun n hn ↦ Set.mem_range.mpr ⟨n - k, Nat.add_sub_of_le (by
      by_contra hkn
      exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hkn))⟩
  rw [← hshift]
  refine tsum_congr fun j ↦ ?_
  simp

/-- The posterior masses `j ↦ posteriorMass π k t j` sum to `1`. -/
theorem tsum_posteriorMass_of_Icc {π : ℕ → ℝ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    {k : ℕ} (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑' j : ℕ, posteriorMass π k t j = 1 := by
  have hnorm : 0 < posteriorNorm π k t := posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht
  have hsum_ne : ∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j ≠ 0 :=
    (inv_pos.mp hnorm).ne'
  have hmass :
      (∑' j : ℕ, posteriorMass π k t j) =
        posteriorNorm π k t *
          ∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t) ^ j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    simp only [posteriorMass]
    ring
  rw [hmass, posteriorNorm, inv_mul_cancel₀ hsum_ne]

/-- Expressing `condZeroSuccess` as the posterior expectation of
`zeroSuccessProb p (k + 1) (k + j)`. -/
theorem condZeroSuccess_eq_tsum_posteriorMass (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    condZeroSuccess π p t k =
      ∑' j : ℕ, posteriorMass π k t j * zeroSuccessProb p (k + 1) (k + j) := by
  rw [condZeroSuccess, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [posteriorMass]; ring

/-- Expressing `condOneSuccess` as the posterior expectation of
`oneSuccessProb p (k + 1) (k + j)`. -/
theorem condOneSuccess_eq_tsum_posteriorMass (π p : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    condOneSuccess π p t k =
      ∑' j : ℕ, posteriorMass π k t j * oneSuccessProb p (k + 1) (k + j) := by
  rw [condOneSuccess, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [posteriorMass]; ring

/-! ### Lemma 1: Properties of `\mathcal{S}_0`, `\mathcal{S}_1`,
and Myopic Cutoffs -/

/-- Lemma 1(i), first part: `\mathcal{S}_0(1, k) = 1` whenever `\pi_k \ne 0`. -/
theorem condZeroSuccess_one {π p : ℕ → ℝ} {k : ℕ} (hπ_k : π k ≠ 0) :
    condZeroSuccess π p 1 k = 1 := by
  have hdenom :
      ∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - (1 : ℝ)) ^ j = π k := by
    rw [tsum_eq_single 0] <;> simp_all
  have hnum :
      ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - (1 : ℝ)) ^ j *
        zeroSuccessProb p (k + 1) (k + j) = π k := by
    rw [tsum_eq_single 0] <;> simp_all
  rw [condZeroSuccess, posteriorNorm, hdenom, hnum, inv_mul_cancel₀ hπ_k]

/-- Lemma 1(i), second part: `\mathcal{S}_1(1, k) = 0`. -/
theorem condOneSuccess_one (π p : ℕ → ℝ) (k : ℕ) :
    condOneSuccess π p 1 k = 0 := by
  have hnum :
      ∑' j : ℕ, π (k + j) * (Nat.choose (k + j) k : ℝ) * (1 - (1 : ℝ)) ^ j *
        oneSuccessProb p (k + 1) (k + j) = 0 := by
    rw [tsum_eq_single 0] <;> simp_all
  rw [condOneSuccess, hnum, mul_zero]

private lemma condZeroSuccess_ratio_diff {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hlt : t₁ < t₂) :
    0 ≤ (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * (1 - t₂) ^ i *
          zeroSuccessProb p (k + 1) (k + i)) *
        (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t₁) ^ j) -
      (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * (1 - t₁) ^ i *
          zeroSuccessProb p (k + 1) (k + i)) *
        (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t₂) ^ j) ∧
      ((∃ n ≥ k + 1, 0 < π n) → 0 < π k →
        0 < (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * (1 - t₂) ^ i *
              zeroSuccessProb p (k + 1) (k + i)) *
            (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t₁) ^ j) -
          (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * (1 - t₁) ^ i *
              zeroSuccessProb p (k + 1) (k + i)) *
            (∑' j : ℕ, (Nat.choose (k + j) k : ℝ) * π (k + j) * (1 - t₂) ^ j)) := by
  let w : ℕ → ℝ := fun j ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)
  let a : ℕ → ℝ := fun j ↦ zeroSuccessProb p (k + 1) (k + j)
  let u₁ : ℝ := 1 - t₁
  let u₂ : ℝ := 1 - t₂
  have hu₂0 : 0 ≤ u₂ := sub_nonneg.mpr ht₂.2
  have hu₁₂ : u₂ < u₁ := sub_lt_sub_left hlt 1
  have hu₁0 : 0 < u₁ := lt_of_le_of_lt hu₂0 hu₁₂
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦
    zeroSuccessProb_nonneg fun m hm ↦ (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2.le
  have ha_anti : ∀ {i j : ℕ}, i < j → a j < a i := fun {i j} hij ↦
    zeroSuccessProb_strictAnti_right (by omega) (by omega)
      fun m hm ↦ hp m (by have := (Finset.mem_Icc.mp hm).1; omega)
  have hp01 : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1.le, (hp j hj).2.le⟩
  have hs_n2 := summable_condZeroSuccess_of_Icc hπ_nonneg hπ_sum hp01 ht₂
  have hs_d1 := summable_posteriorWeight_of_Icc hπ_nonneg hπ_sum ht₁
  have hs_n1 := summable_condZeroSuccess_of_Icc hπ_nonneg hπ_sum hp01 ht₁
  have hs_d2 := summable_posteriorWeight_of_Icc hπ_nonneg hπ_sum ht₂
  let e₁ : ℕ × ℕ → ℝ := fun q ↦ w q.1 * w q.2 * a q.1 * u₂ ^ q.1 * u₁ ^ q.2
  let e₂ : ℕ × ℕ → ℝ := fun q ↦ w q.1 * w q.2 * a q.1 * u₁ ^ q.1 * u₂ ^ q.2
  have he₁_sum : Summable e₁ := by
    have hprod := hs_n2.mul_of_nonneg hs_d1
      (fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg (hπ_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg hu₂0 j)) (ha_nonneg j))
      (fun j ↦ mul_nonneg (hw_nonneg j) (pow_nonneg hu₁0.le j))
    convert hprod using 1; ext ⟨i, j⟩; simp only [e₁, w, a, u₁, u₂]; ring
  have he₂_sum : Summable e₂ := by
    have hprod := hs_n1.mul_of_nonneg hs_d2
      (fun j ↦ mul_nonneg (mul_nonneg (mul_nonneg (hπ_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg hu₁0.le j)) (ha_nonneg j))
      (fun j ↦ mul_nonneg (hw_nonneg j) (pow_nonneg hu₂0 j))
    convert hprod using 1; ext ⟨i, j⟩; simp only [e₂, w, a, u₁, u₂]; ring
  let F : ℕ × ℕ → ℝ := fun q ↦ e₁ q - e₂ q
  have hF_sum : Summable F := he₁_sum.sub he₂_sum
  have hF_swap_sum : Summable (fun q : ℕ × ℕ ↦ F q.swap) :=
    hF_sum.comp_injective Prod.swap_injective
  have hpair_nonneg : ∀ q : ℕ × ℕ, 0 ≤ F q + F q.swap := by
    intro ⟨i, j⟩
    have hpair :
        F (i, j) + F (i, j).swap =
          w i * w j * (a i - a j) * (u₂ ^ i * u₁ ^ j - u₁ ^ i * u₂ ^ j) := by
      simp only [F, e₁, e₂, Prod.fst_swap, Prod.snd_swap]; ring
    rw [hpair]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hij' : i ≤ j := hij.le
      have hpow1 : u₁ ^ j = u₁ ^ i * u₁ ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij']
      have hpow2 : u₂ ^ j = u₂ ^ i * u₂ ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij']
      have hfac :
          w i * w j * (a i - a j) * (u₂ ^ i * u₁ ^ j - u₁ ^ i * u₂ ^ j) =
            w i * w j * (a i - a j) * (u₂ ^ i * u₁ ^ i) * (u₁ ^ (j - i) - u₂ ^ (j - i)) := by
        rw [hpow1, hpow2]; ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nonneg i) (hw_nonneg j))
        (sub_pos.mpr (ha_anti hij)).le)
        (mul_nonneg (pow_nonneg hu₂0 i) (pow_nonneg hu₁0.le i)))
        (sub_pos.mpr (pow_lt_pow_left₀ hu₁₂ hu₂0 (by omega))).le
    · simp
    · have hji' : j ≤ i := hji.le
      have hpow1 : u₁ ^ i = u₁ ^ j * u₁ ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hji']
      have hpow2 : u₂ ^ i = u₂ ^ j * u₂ ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hji']
      have hfac :
          w i * w j * (a i - a j) * (u₂ ^ i * u₁ ^ j - u₁ ^ i * u₂ ^ j) =
            w i * w j * (a j - a i) * (u₂ ^ j * u₁ ^ j) * (u₁ ^ (i - j) - u₂ ^ (i - j)) := by
        rw [hpow1, hpow2]; ring
      rw [hfac]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nonneg i) (hw_nonneg j))
        (sub_pos.mpr (ha_anti hji)).le)
        (mul_nonneg (pow_nonneg hu₂0 j) (pow_nonneg hu₁0.le j)))
        (sub_pos.mpr (pow_lt_pow_left₀ hu₁₂ hu₂0 (by omega))).le
  have h1 : (∑' q : ℕ × ℕ, e₁ q) =
      (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * u₂ ^ i * a i) *
        (∑' j : ℕ, w j * u₁ ^ j) := by
    have he₁_prod : Summable (fun q : ℕ × ℕ ↦
        (π (k + q.1) * (Nat.choose (k + q.1) k : ℝ) * u₂ ^ q.1 * a q.1) *
          (w q.2 * u₁ ^ q.2)) := by
      convert he₁_sum using 1; ext ⟨i, j⟩; simp only [e₁, w, a]; ring
    rw [hs_n2.tsum_mul_tsum hs_d1 he₁_prod]
    refine tsum_congr fun ⟨i, j⟩ ↦ ?_; simp only [e₁, w, a]; ring
  have h2 : (∑' q : ℕ × ℕ, e₂ q) =
      (∑' i : ℕ, π (k + i) * (Nat.choose (k + i) k : ℝ) * u₁ ^ i * a i) *
        (∑' j : ℕ, w j * u₂ ^ j) := by
    have he₂_prod : Summable (fun q : ℕ × ℕ ↦
        (π (k + q.1) * (Nat.choose (k + q.1) k : ℝ) * u₁ ^ q.1 * a q.1) *
          (w q.2 * u₂ ^ q.2)) := by
      convert he₂_sum using 1; ext ⟨i, j⟩; simp only [e₂, w, a]; ring
    rw [hs_n1.tsum_mul_tsum hs_d2 he₂_prod]
    refine tsum_congr fun ⟨i, j⟩ ↦ ?_; simp only [e₂, w, a]; ring
  have h2F :
      2 * ((∑' q : ℕ × ℕ, e₁ q) - ∑' q : ℕ × ℕ, e₂ q) =
        ∑' q : ℕ × ℕ, (F q + F q.swap) := by
    have hswap : (∑' q : ℕ × ℕ, F q.swap) = ∑' q : ℕ × ℕ, F q :=
      (Equiv.prodComm ℕ ℕ).tsum_eq F
    rw [← he₁_sum.tsum_sub he₂_sum, hF_sum.tsum_add hF_swap_sum, hswap]; ring
  have hsum_nonneg : 0 ≤ ∑' q : ℕ × ℕ, (F q + F q.swap) := tsum_nonneg hpair_nonneg
  rw [← h1, ← h2]
  refine ⟨by linarith, ?_⟩
  rintro ⟨n, hn, hπn⟩ hπk
  let j₀ : ℕ := n - k
  have hj₀_pos : 0 < j₀ := by omega
  have hkj₀ : k + j₀ = n := Nat.add_sub_of_le (by omega)
  have hpos0 : 0 < F (0, j₀) + F (0, j₀).swap := by
    have hpair :
        F (0, j₀) + F (0, j₀).swap =
          w 0 * w j₀ * (a 0 - a j₀) * (u₁ ^ j₀ - u₂ ^ j₀) := by
      simp only [F, e₁, e₂, Prod.fst_swap, Prod.snd_swap, pow_zero]; ring
    rw [hpair]
    have hw0 : 0 < w 0 := by simpa [w] using hπk
    have hwj₀ : 0 < w j₀ := mul_pos
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (hkj₀ ▸ hπn)
    exact mul_pos (mul_pos (mul_pos hw0 hwj₀) (sub_pos.mpr (ha_anti hj₀_pos)))
      (sub_pos.mpr (pow_lt_pow_left₀ hu₁₂ hu₂0 hj₀_pos.ne'))
  have hsum_pos : 0 < ∑' q : ℕ × ℕ, (F q + F q.swap) :=
    lt_of_lt_of_le hpos0 ((hF_sum.add hF_swap_sum).le_tsum (0, j₀) fun q _ ↦ hpair_nonneg q)
  linarith

/-- Lemma 1(ii), first part: `t ↦ \mathcal{S}_0(t, k)` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_condZeroSuccess {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    MonotoneOn (fun t ↦ condZeroSuccess π p t k) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hnorm₁ : 0 < posteriorNorm π k t₁ := posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht₁
  have hnorm₂ : 0 < posteriorNorm π k t₂ := posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht₂
  have hdiff := (condZeroSuccess_ratio_diff hπ_nonneg hπ_sum hp ht₁ ht₂ hlt).1
  simp only [condZeroSuccess, posteriorNorm] at hnorm₁ hnorm₂ ⊢
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (inv_pos.mp hnorm₁) (inv_pos.mp hnorm₂)]
  linarith

/-- Lemma 1(ii), second part: `t ↦ \mathcal{S}_0(t, k)` is strictly increasing on `[0, 1]`
whenever `\pi_n > 0` for some `n \ge k + 1`. -/
theorem strictMonoOn_condZeroSuccess {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    (h_tail : ∃ n ≥ k + 1, 0 < π n) :
    StrictMonoOn (fun t ↦ condZeroSuccess π p t k) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hnorm₁ : 0 < posteriorNorm π k t₁ := posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht₁
  have hnorm₂ : 0 < posteriorNorm π k t₂ := posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht₂
  have hdiff := (condZeroSuccess_ratio_diff hπ_nonneg hπ_sum hp ht₁ ht₂ hlt).2 h_tail hπ_k
  simp only [condZeroSuccess, posteriorNorm] at hnorm₁ hnorm₂ ⊢
  rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ (inv_pos.mp hnorm₁) (inv_pos.mp hnorm₂)]
  linarith

private def myopicDiffSeries (π p : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∑' j : ℕ,
    ((Nat.choose (k + j) k : ℝ) * π (k + j) *
      (oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j))) * u ^ j

private lemma condOneSuccess_sub_condZeroSuccess_eq_mul_myopicDiffSeries
    {π p : ℕ → ℝ} {k : ℕ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condOneSuccess π p t k - condZeroSuccess π p t k =
      posteriorNorm π k t * myopicDiffSeries π p k (1 - t) := by
  have hp01 : ∀ j ≥ 1, 0 ≤ p j ∧ p j < 1 := fun j hj ↦ ⟨(hp j hj).1.le, (hp j hj).2⟩
  have hp01' : ∀ j ≥ 1, 0 ≤ p j ∧ p j ≤ 1 := fun j hj ↦ ⟨(hp j hj).1.le, (hp j hj).2.le⟩
  have hs1 := summable_condOneSuccess_of_Icc hπ_nonneg hπ_sum hp01 ht
  have hs0 := summable_condZeroSuccess_of_Icc hπ_nonneg hπ_sum hp01' ht
  rw [condOneSuccess, condZeroSuccess, ← mul_sub, ← hs1.tsum_sub hs0, myopicDiffSeries]
  congr 1; refine tsum_congr fun j ↦ ?_; ring

private lemma summable_myopicDiffCoeff {π p : ℕ → ℝ} {k : ℕ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    Summable (fun j : ℕ ↦
      |(Nat.choose (k + j) k : ℝ) * π (k + j) *
        (oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j))|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hπ_sum
  have hw : 0 ≤ (Nat.choose (k + j) k : ℝ) * π (k + j) :=
    mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _)
  have hpj : ∀ m ∈ Finset.Icc (k + 1) (k + j), 0 ≤ p m ∧ p m < 1 := fun m hm ↦ by
    have h := hp m (by have := (Finset.mem_Icc.mp hm).1; omega)
    exact ⟨h.1.le, h.2⟩
  have h0 : 0 ≤ zeroSuccessProb p (k + 1) (k + j) :=
    zeroSuccessProb_nonneg fun m hm ↦ (hpj m hm).2.le
  have h1 : 0 ≤ oneSuccessProb p (k + 1) (k + j) := oneSuccessProb_nonneg hpj
  have h01 : zeroSuccessProb p (k + 1) (k + j) + oneSuccessProb p (k + 1) (k + j) ≤ 1 :=
    zeroSuccessProb_add_oneSuccessProb_le_one hpj
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma continuousOn_myopicDiffSeries {π p : ℕ → ℝ} {k : ℕ} (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    ContinuousOn (myopicDiffSeries π p k) (Set.Icc 0 1) := by
  let c : ℕ → ℝ := fun j ↦
    (Nat.choose (k + j) k : ℝ) * π (k + j) *
      (oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j))
  have hc_sum : Summable (fun j ↦ ‖c j‖) := by
    simpa [Real.norm_eq_abs, c] using summable_myopicDiffCoeff hπ_nonneg hπ_sum hp
  refine continuousOn_tsum (u := fun j ↦ ‖c j‖) (fun j ↦ ?_) hc_sum (fun j u hu ↦ ?_)
  · exact ((continuous_pow j).const_mul (c j)).continuousOn
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)

private lemma myopicDiffSeries_zero {π p : ℕ → ℝ} {k : ℕ} (hπ_k : 0 < π k) :
    myopicDiffSeries π p k 0 < 0 := by
  rw [myopicDiffSeries, tsum_eq_single 0] <;> simp_all

private lemma myopicDiffCoeff_sign_structure {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n) (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    let c : ℕ → ℝ := fun j ↦
      (Nat.choose (k + j) k : ℝ) * π (k + j) *
        (oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j))
    c 0 < 0 ∧
      ((∀ j : ℕ, c j ≤ 0) ∨
        ∃ J : ℕ, 1 ≤ J ∧ 0 < c J ∧ (∀ j < J, c j ≤ 0) ∧ (∀ j ≥ J, 0 ≤ c j)) := by
  intro c
  refine ⟨by simp [c, hπ_k], ?_⟩
  by_cases hall : ∀ j : ℕ, c j ≤ 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨j₁, hj₁⟩ := hall
    classical
    let J := Nat.find (⟨j₁, hj₁⟩ : ∃ j, 0 < c j)
    have hCJ : 0 < c J := Nat.find_spec (⟨j₁, hj₁⟩ : ∃ j, 0 < c j)
    have hJ_pos : 1 ≤ J := by
      by_contra h0; have hJ0 : J = 0 := by omega
      have hCJ0 : 0 < c 0 := hJ0 ▸ hCJ; simp [c] at hCJ0; linarith
    have hR_mono : 1 < ∑ m ∈ Finset.Icc (k + 1) (k + J), p m / (1 - p m) := by
      have hs0J : 0 < zeroSuccessProb p (k + 1) (k + J) :=
        zeroSuccessProb_pos fun m hm ↦ (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2
      have hwJ : 0 ≤ (Nat.choose (k + J) k : ℝ) * π (k + J) :=
        mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _)
      have hdiff_pos :
          0 < oneSuccessProb p (k + 1) (k + J) - zeroSuccessProb p (k + 1) (k + J) :=
        pos_of_mul_pos_right hCJ hwJ
      rw [oneSuccessProb] at hdiff_pos; nlinarith [hs0J]
    refine Or.inr ⟨J, hJ_pos, hCJ, fun j hj ↦ not_lt.mp (Nat.find_min _ hj), fun j hj ↦ ?_⟩
    have hsum_ge : 1 < ∑ m ∈ Finset.Icc (k + 1) (k + j), p m / (1 - p m) := by
      refine hR_mono.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) fun m hm _ ↦ ?_)
      have hpm := hp m (by have := (Finset.mem_Icc.mp hm).1; omega)
      exact div_nonneg hpm.1.le (sub_nonneg.mpr hpm.2.le)
    have hs0j : 0 < zeroSuccessProb p (k + 1) (k + j) :=
      zeroSuccessProb_pos fun m hm ↦ (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2
    have hdiff_nonneg :
        0 ≤ oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j) := by
      rw [oneSuccessProb]; nlinarith [hs0j]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hπ_nonneg _)) hdiff_nonneg

private lemma myopicDiffSeries_strict_crossing {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂ : u₂ ≤ 1)
    (hg₁ : 0 ≤ myopicDiffSeries π p k u₁) :
    0 < myopicDiffSeries π p k u₂ := by
  let c : ℕ → ℝ := fun j ↦
    (Nat.choose (k + j) k : ℝ) * π (k + j) *
      (oneSuccessProb p (k + 1) (k + j) - zeroSuccessProb p (k + 1) (k + j))
  have hc_abs := summable_myopicDiffCoeff hπ_nonneg hπ_sum hp
  have hs₁ : Summable (fun j ↦ c j * u₁ ^ j) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hc_abs)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu₁.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu₁.le (hu₁₂.le.trans hu₂))
  have hs₂ : Summable (fun j ↦ c j * u₂ ^ j) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hc_abs)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hu₁.le.trans hu₁₂.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (hu₁.le.trans hu₁₂.le) hu₂)
  rcases myopicDiffCoeff_sign_structure hπ_nonneg hπ_k hp with ⟨hc0, hall | ⟨J, hJ1, _, hltJ, hgeJ⟩⟩
  · exfalso
    have h0_sum : Summable (fun j : ℕ ↦ if j = 0 then c j * u₁ ^ j else 0) :=
      (hasSum_single 0 fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj).summable
    have hle : myopicDiffSeries π p k u₁ ≤ c 0 * u₁ ^ 0 := by
      have h0 : c 0 * u₁ ^ 0 = ∑' j : ℕ, if j = 0 then c j * u₁ ^ j else 0 := by
        rw [tsum_eq_single 0] <;> simp_all
      rw [myopicDiffSeries, h0]
      refine hs₁.tsum_le_tsum (fun j ↦ ?_) h0_sum
      split_ifs with hj
      · subst hj; exact le_rfl
      · exact mul_nonpos_of_nonpos_of_nonneg (hall j) (pow_nonneg hu₁.le j)
    simp only [pow_zero, mul_one] at hle; linarith
  · let r : ℝ := u₂ / u₁
    have hr1 : 1 < r := (one_lt_div hu₁).mpr hu₁₂
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hscale : r ^ J * myopicDiffSeries π p k u₁ = ∑' j : ℕ, c j * u₁ ^ j * r ^ J := by
      rw [myopicDiffSeries, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; simp only [c]; ring
    have hterm_le : ∀ j : ℕ, c j * u₁ ^ j * r ^ J ≤ c j * u₂ ^ j := by
      intro j
      have hu2_eq : u₂ ^ j = u₁ ^ j * r ^ j := by
        simp only [r, div_pow, mul_div_cancel₀ _ (pow_ne_zero j hu₁.ne')]
      rw [hu2_eq, ← mul_assoc]
      rcases lt_or_ge j J with hj | hj
      · exact mul_le_mul_of_nonpos_left (pow_le_pow_right₀ hr1.le hj.le)
          (mul_nonpos_of_nonpos_of_nonneg (hltJ j hj) (pow_nonneg hu₁.le j))
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hj)
          (mul_nonneg (hgeJ j hj) (pow_nonneg hu₁.le j))
    have hterm_lt0 : c 0 * u₁ ^ 0 * r ^ J < c 0 * u₂ ^ 0 := by
      simp only [pow_zero, mul_one]; nlinarith [hc0, one_lt_pow₀ hr1 (by omega : J ≠ 0)]
    have hlt_sum : r ^ J * myopicDiffSeries π p k u₁ < myopicDiffSeries π p k u₂ := by
      rw [hscale, myopicDiffSeries]
      exact (hs₁.mul_right (r ^ J)).tsum_lt_tsum hterm_le hterm_lt0 hs₂
    have hpos_lhs : 0 ≤ r ^ J * myopicDiffSeries π p k u₁ :=
      mul_nonneg (pow_nonneg hr0.le J) hg₁
    linarith

/-- The myopic cutoff `a_k = \inf \{t \in [0, 1] \mid \mathcal{S}_1(t, k) \le \mathcal{S}_0(t, k)\}`
for stopping at trial `k`. -/
@[expose] def myopicCutoff (π p : ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | condOneSuccess π p t k ≤ condZeroSuccess π p t k}

/-- Unfolding lemma for `myopicCutoff`. -/
theorem myopicCutoff_def (π p : ℕ → ℝ) (k : ℕ) :
    myopicCutoff π p k =
      sInf {t ∈ Set.Icc (0 : ℝ) 1 | condOneSuccess π p t k ≤ condZeroSuccess π p t k} := rfl

private lemma exists_myopicCutoff_spec {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        condOneSuccess π p t k ≤ condZeroSuccess π p t k ↔ a ≤ t) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = Real.sign (a - t)) ∧
      (condZeroSuccess π p 0 k < condOneSuccess π p 0 k →
        0 < a ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = Real.sign (a - t)) := by
  let g : ℝ → ℝ := myopicDiffSeries π p k
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := continuousOn_myopicDiffSeries hπ_nonneg hπ_sum hp
  have hg0 : g 0 < 0 := myopicDiffSeries_zero hπ_k
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      condOneSuccess π p t k - condZeroSuccess π p t k = posteriorNorm π k t * g (1 - t) :=
    fun t ht ↦ condOneSuccess_sub_condZeroSuccess_eq_mul_myopicDiffSeries hπ_nonneg hπ_sum hp ht
  have hnorm_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < posteriorNorm π k t :=
    fun t ht ↦ posteriorNorm_pos_of_Icc hπ_nonneg hπ_sum hπ_k ht
  rcases le_or_gt (g 1) 0 with hg1_le | hg1_pos
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_, ?_, ?_⟩
    · intro t ht
      have hgu : g (1 - t) ≤ 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa using hg1_le
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · rw [sub_self]; exact hg0.le
          · by_contra hpos; push Not at hpos
            have := myopicDiffSeries_strict_crossing hπ_nonneg hπ_sum hπ_k hp
              (sub_pos.mpr ht1) (sub_lt_self 1 ht0) le_rfl hpos.le
            linarith
      have hle : condOneSuccess π p t k - condZeroSuccess π p t k ≤ 0 := by
        rw [hdiff t ht]; exact mul_nonpos_of_nonneg_of_nonpos (hnorm_pos t ht).le hgu
      exact ⟨fun _ ↦ ht.1, fun _ ↦ sub_nonpos.mp hle⟩
    · intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hgu : g (1 - t) < 0 := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · rw [sub_self]; exact hg0
        · by_contra hge; push Not at hge
          have := myopicDiffSeries_strict_crossing hπ_nonneg hπ_sum hπ_k hp
            (sub_pos.mpr ht1) (sub_lt_self 1 ht.1) le_rfl hge
          linarith
      have hneg : condOneSuccess π p t k - condZeroSuccess π p t k < 0 := by
        rw [hdiff t ht_icc]; exact mul_neg_of_pos_of_neg (hnorm_pos t ht_icc) hgu
      rw [Real.sign_of_neg hneg, zero_sub, Real.sign_of_neg (neg_lt_zero.mpr ht.1)]
    · intro h0_lt; exfalso
      have h0_le : condOneSuccess π p 0 k - condZeroSuccess π p 0 k ≤ 0 := by
        rw [hdiff 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hnorm_pos 0 ⟨le_rfl, zero_le_one⟩).le hg1_le
      linarith
  · obtain ⟨u_star, hu_mem, hu_root⟩ :=
      intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1_pos.le⟩
    have hu_pos : 0 < u_star := by
      rcases eq_or_lt_of_le hu_mem.1 with rfl | hpos
      · linarith
      · exact hpos
    have hu_lt1 : u_star < 1 := by
      rcases eq_or_lt_of_le hu_mem.2 with heq | hlt
      · rw [heq] at hu_root; linarith
      · exact hlt
    let a : ℝ := 1 - u_star
    have ha_pos : 0 < a := sub_pos.mpr hu_lt1
    have ha_lt1 : a < 1 := sub_lt_self 1 hu_pos
    have hsign_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = Real.sign (a - t) := by
      intro t ht
      rw [hdiff t ht]
      rcases lt_trichotomy t a with hlt | rfl | hgt
      · have hugt : u_star < 1 - t := by simp only [a] at hlt; linarith
        have hgpos : 0 < g (1 - t) :=
          myopicDiffSeries_strict_crossing hπ_nonneg hπ_sum hπ_k hp hu_pos hugt
            (sub_le_self 1 ht.1) hu_root.ge
        rw [Real.sign_of_pos (mul_pos (hnorm_pos t ht) hgpos),
          Real.sign_of_pos (sub_pos.mpr hlt)]
      · simp [a, hu_root]
      · have hult : 1 - t < u_star := by simp only [a] at hgt; linarith
        have hgneg : g (1 - t) < 0 := by
          rcases eq_or_lt_of_le (sub_nonneg.mpr ht.2) with h0 | hpos
          · rw [← h0]; exact hg0
          · by_contra hge; push Not at hge
            have := myopicDiffSeries_strict_crossing hπ_nonneg hπ_sum hπ_k hp hpos hult
              hu_mem.2 hge
            linarith
        rw [Real.sign_of_neg (mul_neg_of_pos_of_neg (hnorm_pos t ht) hgneg),
          Real.sign_of_neg (sub_neg.mpr hgt)]
    refine ⟨a, ⟨ha_pos.le, ha_lt1⟩, ?_, fun t ht ↦ hsign_Icc t ⟨ht.1.le, ht.2⟩,
      fun _ ↦ ⟨ha_pos, hsign_Icc⟩⟩
    intro t ht
    have hs := hsign_Icc t ht
    rcases lt_trichotomy a t with hlt | rfl | hgt
    · have hsign_neg : Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = -1 := by
        rw [hs, Real.sign_of_neg (sub_neg.mpr hlt)]
      have hneg : condOneSuccess π p t k - condZeroSuccess π p t k < 0 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hpos
        · rw [← heq, Real.sign_zero] at hsign_neg; norm_num at hsign_neg
        · rw [Real.sign_of_pos hpos] at hsign_neg; norm_num at hsign_neg
      exact ⟨fun _ ↦ hlt.le, fun _ ↦ sub_nonpos.mp hneg.le⟩
    · have hsign_zero : Real.sign (condOneSuccess π p a k - condZeroSuccess π p a k) = 0 := by
        rw [hs, sub_self, Real.sign_zero]
      have hzero : condOneSuccess π p a k - condZeroSuccess π p a k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · rw [Real.sign_of_neg hneg] at hsign_zero; norm_num at hsign_zero
        · rw [Real.sign_of_pos hpos] at hsign_zero; norm_num at hsign_zero
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ sub_nonpos.mp hzero.le⟩
    · have hsign_pos : Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = 1 := by
        rw [hs, Real.sign_of_pos (sub_pos.mpr hgt)]
      have hpos : 0 < condOneSuccess π p t k - condZeroSuccess π p t k := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hneg
        · rw [heq, Real.sign_zero] at hsign_pos; norm_num at hsign_pos
        · rw [Real.sign_of_neg hneg] at hsign_pos; norm_num at hsign_pos
      exact ⟨fun hle ↦ False.elim (by linarith), fun hat ↦ False.elim (by linarith)⟩

private lemma myopicCutoff_eq_witness {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    myopicCutoff π p k ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        condOneSuccess π p t k ≤ condZeroSuccess π p t k ↔ myopicCutoff π p k ≤ t) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) =
          Real.sign (myopicCutoff π p k - t)) ∧
      (condZeroSuccess π p 0 k < condOneSuccess π p 0 k →
        0 < myopicCutoff π p k ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) =
            Real.sign (myopicCutoff π p k - t)) := by
  obtain ⟨a, ha_mem, hiff, hsign, hstrict⟩ :=
    exists_myopicCutoff_spec hπ_nonneg hπ_sum hπ_k hp
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | condOneSuccess π p t k ≤ condZeroSuccess π p t k}
  have ha_in : a ∈ S := ⟨⟨ha_mem.1, ha_mem.2.le⟩, (hiff a ⟨ha_mem.1, ha_mem.2.le⟩).mpr le_rfl⟩
  have heq : myopicCutoff π p k = a :=
    le_antisymm (csInf_le ⟨0, fun t ht ↦ ht.1.1⟩ ha_in)
      (le_csInf ⟨a, ha_in⟩ fun t ht ↦ (hiff t ht.1).mp ht.2)
  rw [heq]; exact ⟨ha_mem, hiff, hsign, hstrict⟩

/-- Lemma 1(iii), interval membership: the myopic cutoff `a_k` lies in `[0, 1)`. -/
theorem myopicCutoff_mem_Ico {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1) :
    myopicCutoff π p k ∈ Set.Ico (0 : ℝ) 1 :=
  (myopicCutoff_eq_witness hπ_nonneg hπ_sum hπ_k hp).1

/-- Threshold characterization of the myopic stopping condition: for `t \in [0, 1]`,
`\mathcal{S}_1(t, k) \le \mathcal{S}_0(t, k)` if and only if `a_k \le t`. -/
theorem condOneSuccess_le_condZeroSuccess_iff {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    condOneSuccess π p t k ≤ condZeroSuccess π p t k ↔ myopicCutoff π p k ≤ t :=
  (myopicCutoff_eq_witness hπ_nonneg hπ_sum hπ_k hp).2.1 t ht

/-- Lemma 1(iii), sign identity:
`\mathrm{sgn}(\mathcal{S}_1(t, k) - \mathcal{S}_0(t, k)) = \mathrm{sgn}(a_k - t)`
for all `t \in (0, 1]`. -/
theorem sign_condOneSuccess_sub_condZeroSuccess {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) =
      Real.sign (myopicCutoff π p k - t) :=
  (myopicCutoff_eq_witness hπ_nonneg hπ_sum hπ_k hp).2.2.1 t ht

/-- Extended sign identity on `[0, 1]` when `\mathcal{S}_0(0, k) < \mathcal{S}_1(0, k)`
(so `0 < a_k < 1`). -/
theorem sign_condOneSuccess_sub_condZeroSuccess_Icc_of_lt {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    (h0 : condZeroSuccess π p 0 k < condOneSuccess π p 0 k) :
    0 < myopicCutoff π p k ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) =
          Real.sign (myopicCutoff π p k - t) :=
  (myopicCutoff_eq_witness hπ_nonneg hπ_sum hπ_k hp).2.2.2 h0

/-- Uniqueness of the myopic cutoff in `[0, 1)` satisfying the sign identity on `(0, 1]`. -/
theorem myopicCutoff_unique {π p : ℕ → ℝ} {k : ℕ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_k : 0 < π k) (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    {a : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hsign : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Real.sign (condOneSuccess π p t k - condZeroSuccess π p t k) = Real.sign (a - t)) :
    a = myopicCutoff π p k := by
  have hb : myopicCutoff π p k ∈ Set.Ico (0 : ℝ) 1 :=
    myopicCutoff_mem_Ico hπ_nonneg hπ_sum hπ_k hp
  rcases lt_trichotomy a (myopicCutoff π p k) with hlt | rfl | hgt
  · have ht0 : 0 < (a + myopicCutoff π p k) / 2 := div_pos (by linarith [ha.1]) two_pos
    have ht1 : (a + myopicCutoff π p k) / 2 ≤ 1 := (div_le_one two_pos).mpr (by linarith [hb.2])
    have h1 := hsign ((a + myopicCutoff π p k) / 2) ⟨ht0, ht1⟩
    rw [sign_condOneSuccess_sub_condZeroSuccess hπ_nonneg hπ_sum hπ_k hp ⟨ht0, ht1⟩,
      Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)] at h1
    norm_num at h1
  · rfl
  · have ht0 : 0 < (myopicCutoff π p k + a) / 2 := div_pos (by linarith [hb.1]) two_pos
    have ht1 : (myopicCutoff π p k + a) / 2 ≤ 1 := (div_le_one two_pos).mpr (by linarith [ha.2])
    have h1 := hsign ((myopicCutoff π p k + a) / 2) ⟨ht0, ht1⟩
    rw [sign_condOneSuccess_sub_condZeroSuccess hπ_nonneg hπ_sum hπ_k hp ⟨ht0, ht1⟩,
      Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith)] at h1
    norm_num at h1

/-! ### Markovian Stopping Sets and Monotone-Case Optimality (lines 114–143) -/

/-- The Markovian stopping set `A := \bigcup_{k=1}^\infty ([a_k, 1) \times \{k\})` associated
with a cutoff sequence `(a_k)`. -/
@[expose] def myopicStoppingSet (a : ℕ → ℝ) : Set (ℝ × ℕ) :=
  ⋃ k ≥ 1, Set.Ico (a k) 1 ×ˢ {k}

/-- A stopping set `A \subseteq [0, 1) \times \mathbb{N}` is closed under future success
transitions if `(t₁, k₁) \in A`, `t₁ \le t₂ < 1`, and `k₁ \le k₂` imply `(t₂, k₂) \in A`. -/
@[expose] def IsClosedStoppingSet (A : Set (ℝ × ℕ)) : Prop :=
  ∀ ⦃t₁ t₂ : ℝ⦄ ⦃k₁ k₂ : ℕ⦄, (t₁, k₁) ∈ A → t₁ ≤ t₂ → t₂ < 1 → k₁ ≤ k₂ → (t₂, k₂) ∈ A

/-- Unfolding lemma for `myopicStoppingSet`. -/
theorem myopicStoppingSet_def (a : ℕ → ℝ) :
    myopicStoppingSet a = ⋃ k ≥ 1, Set.Ico (a k) 1 ×ˢ {k} := rfl

/-- Membership characterization for `myopicStoppingSet a`. -/
theorem mem_myopicStoppingSet_iff {a : ℕ → ℝ} {t : ℝ} {k : ℕ} :
    (t, k) ∈ myopicStoppingSet a ↔ 1 ≤ k ∧ a k ≤ t ∧ t < 1 := by
  simp only [myopicStoppingSet, Set.mem_iUnion, Set.mem_prod, Set.mem_Ico, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj1, ⟨h1, h2⟩, rfl⟩; exact ⟨hj1, h1, h2⟩
  · rintro ⟨hk, h1, h2⟩; exact ⟨k, hk, ⟨h1, h2⟩, rfl⟩

/-- Equivalence characterizing the monotone case: when `a_k < 1` for all `k \ge 1`, the myopic
stopping set `A` is closed (`IsClosedStoppingSet A`) if and only if the cutoff sequence `(a_k)`
is antitone (`a_1 \ge a_2 \ge \cdots`). -/
theorem isClosedStoppingSet_myopicStoppingSet_iff {a : ℕ → ℝ} (ha : ∀ k ≥ 1, a k < 1) :
    IsClosedStoppingSet (myopicStoppingSet a) ↔ AntitoneOn a (Set.Ici 1) := by
  constructor
  · intro hclosed k₁ hk₁ k₂ hk₂ hle
    have hmem₁ : (a k₁, k₁) ∈ myopicStoppingSet a :=
      mem_myopicStoppingSet_iff.mpr ⟨hk₁, le_rfl, ha k₁ hk₁⟩
    exact (mem_myopicStoppingSet_iff.mp (hclosed hmem₁ le_rfl (ha k₁ hk₁) hle)).2.1
  · intro hanti t₁ t₂ k₁ k₂ hmem ht12 ht2 hk12
    obtain ⟨hk₁, ha₁, _⟩ := mem_myopicStoppingSet_iff.mp hmem
    have hk₂ : 1 ≤ k₂ := hk₁.trans hk12
    exact mem_myopicStoppingSet_iff.mpr ⟨hk₂, (hanti hk₁ hk₂ hk12).trans (ha₁.trans ht12), ht2⟩

/-- Trajectory persistence in the monotone case: once a nondecreasing arrival sequence
`(t_m, m)_{m \ge k_0}` enters `myopicStoppingSet a`, it never exits before time `1`. -/
theorem myopicStoppingSet_traj_closed {a : ℕ → ℝ} {t : ℕ → ℝ} {k₀ : ℕ}
    (ha : ∀ k ≥ 1, a k < 1) (hanti : AntitoneOn a (Set.Ici 1))
    (hmem₀ : (t k₀, k₀) ∈ myopicStoppingSet a)
    (ht_mono : MonotoneOn t (Set.Ici k₀)) (ht_lt1 : ∀ m ≥ k₀, t m < 1) :
    ∀ m ≥ k₀, (t m, m) ∈ myopicStoppingSet a := by
  have hclosed := (isClosedStoppingSet_myopicStoppingSet_iff ha).mpr hanti
  intro m hm
  exact hclosed hmem₀ (ht_mono (Set.mem_Ici.mpr le_rfl) hm hm) (ht_lt1 m hm) hm

/-- Event that no successes occur among trials `k + 1, ..., n` (`0`-indexed `k ≤ j.1 < n`)
for a finite sequence of Boolean trial outcomes `X : Fin M → Ω → Bool`. -/
@[expose] def noSuccessEvent {M : ℕ} {Ω : Type*} (X : Fin M → Ω → Bool) (k n : ℕ) : Set Ω :=
  {ω : Ω | ∀ j : Fin M, k ≤ j.1 → j.1 < n → X j ω = false}

/-- Event that exactly one success occurs among trials `k + 1, ..., n`
(`0`-indexed `k ≤ j.1 < n`) for `X : Fin M → Ω → Bool`. -/
@[expose] def oneSuccessEvent {M : ℕ} {Ω : Type*} (X : Fin M → Ω → Bool) (k n : ℕ) : Set Ω :=
  {ω : Ω |
    (Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n ∧ X j ω = true)).card = 1}

/-- Unfolding lemma for `noSuccessEvent`. -/
theorem noSuccessEvent_def {M : ℕ} {Ω : Type*} (X : Fin M → Ω → Bool) (k n : ℕ) :
    noSuccessEvent X k n = {ω : Ω | ∀ j : Fin M, k ≤ j.1 → j.1 < n → X j ω = false} := rfl

/-- Unfolding lemma for `oneSuccessEvent`. -/
theorem oneSuccessEvent_def {M : ℕ} {Ω : Type*} (X : Fin M → Ω → Bool) (k n : ℕ) :
    oneSuccessEvent X k n =
      {ω : Ω |
        (Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n ∧ X j ω = true)).card = 1} := rfl

private lemma measure_inter_bool_events {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Fin M → Ω → Bool}
    (hX_indep : iIndepFun X μ) (S T : Finset (Fin M)) :
    μ (⋂ j ∈ S, if j ∈ T then {ω : Ω | X j ω = true} else {ω : Ω | X j ω = false}) =
      ∏ j ∈ S, if j ∈ T then μ {ω : Ω | X j ω = true} else μ {ω : Ω | X j ω = false} := by
  have h := hX_indep.meas_biInter (m := fun _ ↦ inferInstance)
    (s := fun j ↦ if j ∈ T then {ω : Ω | X j ω = true} else {ω : Ω | X j ω = false})
    (S := S) fun j _ ↦ by
      split_ifs
      · exact ⟨{true}, trivial, rfl⟩
      · exact ⟨{false}, trivial, rfl⟩
  simpa only [apply_ite μ] using h

private lemma real_measure_false_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → Bool} (hY : Measurable Y) {q : ℝ}
    (hq : μ.real {ω | Y ω = true} = q) :
    μ.real {ω | Y ω = false} = 1 - q := by
  have hcompl : {ω : Ω | Y ω = false} = {ω : Ω | Y ω = true}ᶜ := by
    ext ω; cases Y ω <;> simp
  have hmeas : MeasurableSet {ω : Ω | Y ω = true} := hY (measurableSet_singleton true)
  rw [hcompl, measureReal_def, prob_compl_eq_one_sub hmeas,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  simpa [measureReal_def] using hq

/-- Exact probability of `noSuccessEvent X k n` under independent Bernoulli trials with
success probabilities `p (j.1 + 1)`:
`\mathbb{P}(\text{no successes in } \{k+1,\dots,n\}) = s_0(k+1, n)`. -/
theorem prob_noSuccessEvent {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin M → Ω → Bool} {p : ℕ → ℝ}
    (hX_meas : ∀ j : Fin M, Measurable (X j)) (hX_indep : iIndepFun X μ)
    (hp : ∀ j : Fin M, μ.real {ω | X j ω = true} = p (j.1 + 1))
    {k n : ℕ} (hn : n ≤ M) :
    μ.real (noSuccessEvent X k n) = zeroSuccessProb p (k + 1) n := by
  let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n)
  have hset : noSuccessEvent X k n = ⋂ j ∈ S, {ω : Ω | X j ω = false} := by
    ext ω; simp [noSuccessEvent, S]
  rw [hset, measureReal_def]
  have hmeas := measure_inter_bool_events hX_indep S ∅
  simp only [Finset.notMem_empty, ↓reduceIte] at hmeas
  rw [hmeas, ENNReal.toReal_prod]
  refine Finset.prod_nbij (fun j : Fin M ↦ j.1 + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun m hm ↦ ?_) (fun j _ ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Fin.ext (Nat.add_right_cancel h)
  · rw [Finset.mem_coe, Finset.mem_Icc] at hm
    refine ⟨⟨m - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · exact real_measure_false_eq (hX_meas j) (hp j)

/-- Exact probability of `oneSuccessEvent X k n` under independent Bernoulli trials with
success probabilities `p (j.1 + 1)`:
`\mathbb{P}(\text{one success in } \{k+1,\dots,n\}) = s_1(k+1, n)`. -/
theorem prob_oneSuccessEvent {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin M → Ω → Bool} {p : ℕ → ℝ}
    (hX_meas : ∀ j : Fin M, Measurable (X j)) (hX_indep : iIndepFun X μ)
    (hp : ∀ j : Fin M, μ.real {ω | X j ω = true} = p (j.1 + 1))
    (hp1 : ∀ j : Fin M, p (j.1 + 1) ≠ 1)
    {k n : ℕ} (hn : n ≤ M) :
    μ.real (oneSuccessEvent X k n) = oneSuccessProb p (k + 1) n := by
  let S : Finset (Fin M) := Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n)
  let E : Fin M → Set Ω := fun i ↦
    ⋂ j ∈ S, if j ∈ ({i} : Finset (Fin M)) then {ω | X j ω = true} else {ω | X j ω = false}
  have hset : oneSuccessEvent X k n = ⋃ i ∈ S, E i := by
    ext ω
    simp only [oneSuccessEvent, Set.mem_ofPred_eq, Finset.card_eq_one, Set.mem_iUnion, E,
      Finset.mem_singleton, Set.mem_iInter]
    constructor
    · rintro ⟨i, hi⟩
      have hiS : i ∈ S := by
        have hmem :
            i ∈ Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n ∧ X j ω = true) := by
          rw [hi]; exact Finset.mem_singleton_self i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem.1, hmem.2.1⟩
      refine ⟨i, hiS, fun j hj ↦ ?_⟩
      split_ifs with hji
      · rw [hji]
        have hmem :
            i ∈ Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n ∧ X j ω = true) := by
          rw [hi]; exact Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp hmem).2.2.2
      · by_contra hnt
        have htrue : X j ω = true := Bool.eq_true_of_not_eq_false hnt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hmem :
            j ∈ Finset.univ.filter (fun j : Fin M ↦ k ≤ j.1 ∧ j.1 < n ∧ X j ω = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1, hj.2, htrue⟩
        rw [hi, Finset.mem_singleton] at hmem
        exact hji hmem
    · rintro ⟨i, hiS, hEi⟩
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hkj, hjn, hjt⟩
        by_contra hji
        have hjf := hEi j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj, hjn⟩)
        simp only [hji, ↓reduceIte, Set.mem_ofPred_eq] at hjf
        rw [hjt] at hjf; cases hjf
      · rintro hji
        rw [hji]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
        have hit := hEi i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiS.1, hiS.2⟩)
        simp only [↓reduceIte, Set.mem_ofPred_eq] at hit
        exact ⟨hiS.1, hiS.2, hit⟩
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin M)) E := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [E, Set.mem_iInter, Finset.mem_singleton] at h1 h2
    have h1' := h1 i₁ hi₁
    have h2' := h2 i₁ hi₁
    simp only [↓reduceIte, hne, Set.mem_ofPred_eq] at h1' h2'
    rw [h1'] at h2'; cases h2'
  have hE_meas : ∀ i ∈ S, MeasurableSet (E i) := by
    intro i _
    refine MeasurableSet.biInter (Finset.countable_toSet S) fun j _ ↦ ?_
    split_ifs
    · exact hX_meas j (measurableSet_singleton true)
    · exact hX_meas j (measurableSet_singleton false)
  rw [hset, measureReal_def, measure_biUnion_finset hdisj hE_meas,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ (E i))]
  have hterm : ∀ i ∈ S,
      (μ (E i)).toReal =
        zeroSuccessProb p (k + 1) n * (p (i.1 + 1) / (1 - p (i.1 + 1))) := by
    intro i hi
    rw [measure_inter_bool_events hX_indep S {i}, ENNReal.toReal_prod]
    have hi1 : 1 - p (i.1 + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hp1 i))
    have hprod_split :
        (∏ j ∈ S, (if j ∈ ({i} : Finset (Fin M)) then μ {ω | X j ω = true}
          else μ {ω | X j ω = false}).toReal) =
          (∏ j ∈ S, μ.real {ω | X j ω = false}) * (p (i.1 + 1) / (1 - p (i.1 + 1))) := by
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
      simp only [Finset.mem_singleton, ↓reduceIte, measureReal_def]
      have htrue_i : (μ {ω | X i ω = true}).toReal = p (i.1 + 1) := hp i
      have hfalse_i : (μ {ω | X i ω = false}).toReal = 1 - p (i.1 + 1) :=
        real_measure_false_eq (hX_meas i) (hp i)
      have herase :
          (∏ j ∈ S.erase i,
            (if j = i then μ {ω | X j ω = true} else μ {ω | X j ω = false}).toReal) =
            ∏ j ∈ S.erase i, (μ {ω | X j ω = false}).toReal := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [(Finset.mem_erase.mp hj).1]
      rw [herase, htrue_i, hfalse_i]
      field_simp [hi1]
    rw [hprod_split]
    congr 1
    refine Finset.prod_nbij (fun j : Fin M ↦ j.1 + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun m hm ↦ ?_) (fun j _ ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Fin.ext (Nat.add_right_cancel h)
    · rw [Finset.mem_coe, Finset.mem_Icc] at hm
      refine ⟨⟨m - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · exact real_measure_false_eq (hX_meas j) (hp j)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, oneSuccessProb]
  congr 1
  refine Finset.sum_nbij (fun j : Fin M ↦ j.1 + 1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
    (fun m hm ↦ ?_) (fun j _ ↦ rfl)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · exact Fin.ext (Nat.add_right_cancel h)
  · rw [Finset.mem_coe, Finset.mem_Icc] at hm
    refine ⟨⟨m - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- Finite-horizon backward-induction value function at state `(t, k)` with maximum trial
index `M`: `0` when `M ≤ k`, and when `k < M`, the supremum over future success states
`(t', k')` (`t ≤ t' < 1`, `k < k' ≤ M`) of the maximum of stopping at `(t', k')°`
(`condZeroSuccess π p t' k'`) and continuing from `(t', k')°`, weighted by `\mathcal{S}_1(t, k)`. -/
@[expose] def optimalContinuationValue (π p : ℕ → ℝ) (M : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if M ≤ k then 0
  else
    condOneSuccess π p t k *
      ⨆ (k' : ℕ) (_ : k < k' ∧ k' ≤ M) (t' : ℝ) (_ : t ≤ t' ∧ t' < 1),
        if condZeroSuccess π p t' k' = 0 then 0
        else max 1 (optimalContinuationValue π p M t' k' / condZeroSuccess π p t' k')
termination_by M - k

/-- Unfolding lemma for `optimalContinuationValue` at the horizon boundary `M ≤ k`. -/
theorem optimalContinuationValue_of_le (π p : ℕ → ℝ) {M k : ℕ} (h : M ≤ k) (t : ℝ) :
    optimalContinuationValue π p M t k = 0 := by
  rw [optimalContinuationValue, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Unfolding lemma for `optimalContinuationValue` when `k < M`. -/
theorem optimalContinuationValue_of_lt (π p : ℕ → ℝ) {M k : ℕ} (h : k < M) (t : ℝ) :
    optimalContinuationValue π p M t k =
      condOneSuccess π p t k *
        ⨆ (k' : ℕ) (_ : k < k' ∧ k' ≤ M) (t' : ℝ) (_ : t ≤ t' ∧ t' < 1),
          if condZeroSuccess π p t' k' = 0 then 0
          else max 1 (optimalContinuationValue π p M t' k' / condZeroSuccess π p t' k') := by
  rw [optimalContinuationValue, ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h)]

/-- Finite-horizon backward-induction optimality of the myopic stopping rule in the monotone
case: whenever `(a_k)` is antitone on `k \ge 1`, once `(t, k)` enters
`myopicStoppingSet (myopicCutoff π p)`, the finite-horizon optimal continuation value satisfies
`optimalContinuationValue π p M t k \le \mathcal{S}_1(t, k) \le \mathcal{S}_0(t, k)`, so stopping
immediately is optimal. -/
theorem optimalContinuationValue_le_condZeroSuccess {π p : ℕ → ℝ}
    (hπ_nonneg : ∀ n, 0 ≤ π n)
    (hπ_sum : ∀ k ≥ 1, Summable (fun j : ℕ ↦ (Nat.choose (k + j) k : ℝ) * π (k + j)))
    (hπ_pos : ∀ k ≥ 1, 0 < π k)
    (hp : ∀ j ≥ 1, 0 < p j ∧ p j < 1)
    (hanti : AntitoneOn (myopicCutoff π p) (Set.Ici 1))
    (M : ℕ) {t : ℝ} {k : ℕ}
    (hmem : (t, k) ∈ myopicStoppingSet (myopicCutoff π p)) :
    optimalContinuationValue π p M t k ≤ condOneSuccess π p t k ∧
      condOneSuccess π p t k ≤ condZeroSuccess π p t k := by
  induction hr : M - k using Nat.strong_induction_on generalizing k t with
  | ind r ih =>
    obtain ⟨hk1, hak, ht1⟩ := mem_myopicStoppingSet_iff.mp hmem
    have ht0 : 0 ≤ t :=
      (myopicCutoff_mem_Ico hπ_nonneg (hπ_sum k hk1) (hπ_pos k hk1) hp).1.trans hak
    have hs1_le_s0 : condOneSuccess π p t k ≤ condZeroSuccess π p t k :=
      (condOneSuccess_le_condZeroSuccess_iff hπ_nonneg (hπ_sum k hk1) (hπ_pos k hk1) hp
        ⟨ht0, ht1.le⟩).mpr hak
    have hs1_nonneg : 0 ≤ condOneSuccess π p t k := by
      rw [condOneSuccess]
      refine mul_nonneg
        (posteriorNorm_pos_of_Icc hπ_nonneg (hπ_sum k hk1) (hπ_pos k hk1) ⟨ht0, ht1.le⟩).le
        (tsum_nonneg fun j ↦ ?_)
      refine mul_nonneg (mul_nonneg (mul_nonneg (hπ_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (sub_nonneg.mpr ht1.le) j)) ?_
      exact oneSuccessProb_nonneg fun m hm ↦ by
        have h := hp m (by have := (Finset.mem_Icc.mp hm).1; omega)
        exact ⟨h.1.le, h.2⟩
    refine ⟨?_, hs1_le_s0⟩
    rcases le_or_gt M k with hMk | hkM
    · rw [optimalContinuationValue_of_le π p hMk]; exact hs1_nonneg
    · rw [optimalContinuationValue_of_lt π p hkM]
      suffices hsup :
          (⨆ (k' : ℕ) (_ : k < k' ∧ k' ≤ M) (t' : ℝ) (_ : t ≤ t' ∧ t' < 1),
            if condZeroSuccess π p t' k' = 0 then 0
            else max 1 (optimalContinuationValue π p M t' k' / condZeroSuccess π p t' k')) ≤ 1 by
        nlinarith [hs1_nonneg]
      refine ciSup_le fun k' ↦ ?_
      by_cases hk' : k < k' ∧ k' ≤ M
      · rw [ciSup_pos hk']
        refine ciSup_le fun t' ↦ ?_
        by_cases ht' : t ≤ t' ∧ t' < 1
        · rw [ciSup_pos ht']
          split_ifs with hs0_zero
          · exact zero_le_one
          · have ha_lt1 : ∀ m ≥ 1, myopicCutoff π p m < 1 := fun m hm ↦
              (myopicCutoff_mem_Ico hπ_nonneg (hπ_sum m hm) (hπ_pos m hm) hp).2
            have hclosed := (isClosedStoppingSet_myopicStoppingSet_iff ha_lt1).mpr hanti
            have hmem' : (t', k') ∈ myopicStoppingSet (myopicCutoff π p) :=
              hclosed hmem ht'.1 ht'.2 hk'.1.le
            have hih := ih (M - k') (by omega) hmem' rfl
            have hk'1 : 1 ≤ k' := by omega
            have ht'0 : 0 ≤ t' := ht0.trans ht'.1
            have hs0_nonneg : 0 ≤ condZeroSuccess π p t' k' := by
              rw [condZeroSuccess]
              refine mul_nonneg
                (posteriorNorm_pos_of_Icc hπ_nonneg (hπ_sum k' hk'1) (hπ_pos k' hk'1)
                  ⟨ht'0, ht'.2.le⟩).le
                (tsum_nonneg fun j ↦ ?_)
              refine mul_nonneg (mul_nonneg (mul_nonneg (hπ_nonneg _) (Nat.cast_nonneg _))
                (pow_nonneg (sub_nonneg.mpr ht'.2.le) j)) ?_
              exact zeroSuccessProb_nonneg fun m hm ↦
                (hp m (by have := (Finset.mem_Icc.mp hm).1; omega)).2.le
            have hs0_pos : 0 < condZeroSuccess π p t' k' :=
              lt_of_le_of_ne hs0_nonneg (Ne.symm hs0_zero)
            have hdiv : optimalContinuationValue π p M t' k' / condZeroSuccess π p t' k' ≤ 1 :=
              (div_le_one hs0_pos).mpr (hih.1.trans hih.2)
            exact max_le le_rfl hdiv
        · simp [ht']
      · simp [hk']

end Papers.arxiv_2406_15616

end
end
