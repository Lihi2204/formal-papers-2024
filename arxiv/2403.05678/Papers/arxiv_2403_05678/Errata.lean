module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Allouche, Yining Hu, Claude
   Morin, "Ellipsephic harmonic series revisited", arXiv:2403.05678,
   https://arxiv.org/abs/2403.05678. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2403_05678.RationalProduct

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Formal Counterexamples to Compiled-Source Boundary Errata

This file establishes formal, unconditional counterexamples to three boundary discrepancies in
the compiled source `main.tex` (arXiv:2403.05678). None of
these discrepancies affects the paper's main limit theorem Equation `\label{awB}`
(`tendsto_blockHarmonicSum`), which depends only on $k \to \infty$ (hence $k \ge 1$) and on
applications of Lemma 2 with $r \le |w|$.

## Main declarations

- `Papers.arxiv_2403_05678.erratum_lemma_reduce_not_suffix_counterexample`: counterexample to
  Lemma 2, Case 1 (`main.tex`, lines 251–258) when the unstated hypothesis $r \le |w|$ fails
  ($B = 2$, $w = [1]$, $t = 3$ with base-$2$ expansion $b = [1, 1]$, $r = 2$, $k = 1$).
- `Papers.arxiv_2403_05678.erratum_lemma_reduce_suffix_allZero_counterexample`: counterexample
  to Lemma 2, Case 2 (`main.tex`, lines 260–269) summed over $n \ge 1$ for $w = 0^p$ at $k = 0$
  ($B = 2$, $w = [0, 0]$, $b = [0, 0]$, $r = 1$, $k = 0$).
- `Papers.arxiv_2403_05678.erratum_theorem_general_bwRatFunc_zero_fiber`: exact evaluation of
  the constructed rational function `bwRatFunc 2 [0, 0]` on the $k = 0$ fiber over $n \ge 1$,
  yielding $-1 + \log_2(2/3) \neq -1$.
- `Papers.arxiv_2403_05678.erratum_theorem_general_no_ratFunc`: existential disproof showing
  that no rational function $f \in \mathbb{R}(X)$ positive on $\mathbb{Z}_{\ge 1}$ can satisfy
  $\sum_{n \ge 1,\, a_{00,2}(n) = k} \log_2(f(n)) = -1$ for all $k \ge 0$ (`main.tex`,
  Theorem 3, lines 278–288).
-/

public section

namespace Papers.arxiv_2403_05678

section LemmaTwoErrata

open Finset

/-- Counterexample to Lemma 2, Case 1 (`main.tex`, lines 251–258) without the hypothesis
$r \le |w|$: for $B = 2$, $w = [1]$, $t = 3$ (whose leading-zero-free base-$2$ expansion is
$b = [1, 1]$, $s = 2$), $r = 2$, and $k = 1$, we have $1 \le r \le s$ and
$b_1 b_2 = [1, 1] \not\prec_{\mathrm{suf}} [1]$, yet the LHS sum equals $0$ while the RHS sum
equals $\log_2(3/4) \neq 0$. -/
theorem erratum_lemma_reduce_not_suffix_counterexample :
    IsBaseWord 2 [1] ∧ msbDigits 2 3 = [1, 1] ∧ wordVal 2 [1, 1] = 3 ∧
      ¬ ([1, 1].take 2 <:+ [1]) ∧
      (∑' n : ℕ, if blockCount 2 [1] (2 ^ 2 * n + wordVal 2 ([1, 1].take 2)) = 1
        then logRatio 2 (2 ^ 2 * n + 3) else 0) = 0 ∧
      (∑' n : ℕ, if blockCount 2 [1] (2 ^ 1 * n + wordVal 2 ([1, 1].take 1)) = 1
        then logRatio 2 (2 ^ 2 * n + 3) else 0) = Real.logb 2 (3 / 4) ∧
      (∑' n : ℕ, if blockCount 2 [1] (2 ^ 2 * n + wordVal 2 ([1, 1].take 2)) = 1
        then logRatio 2 (2 ^ 2 * n + 3) else 0) ≠
      (∑' n : ℕ, if blockCount 2 [1] (2 ^ 1 * n + wordVal 2 ([1, 1].take 1)) = 1
        then logRatio 2 (2 ^ 2 * n + 3) else 0) := by
  have hw : IsBaseWord 2 [1] := isBaseWord_iff.mpr ⟨by simp, by decide⟩
  have hmsb : msbDigits 2 3 = [1, 1] := by
    rw [msbDigits_def]; norm_num [Nat.digits_def']
  have hval : wordVal 2 [1, 1] = 3 := by simp [wordVal_def]
  have hnsuf : ¬ ([1, 1].take 2 <:+ [1]) := by
    intro h; have hlen := h.length_le; simp at hlen
  have hstep : ∀ m : ℕ, blockCount 2 [1] (2 * m + 1) = blockCount 2 [1] m + 1 := by
    intro m
    rw [blockCount_two_one_eq_digitSum, blockCount_two_one_eq_digitSum,
      digitSum_mul_add (by decide : 2 ≤ 2) m 1 (by decide : 1 < 2)]
  have hbc4 : ∀ n : ℕ, blockCount 2 [1] (4 * n + 3) = blockCount 2 [1] n + 2 := by
    intro n
    have h1 : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by ring
    rw [h1, hstep, hstep]
  have hLHS : (∑' n : ℕ, if blockCount 2 [1] (2 ^ 2 * n + wordVal 2 ([1, 1].take 2)) = 1
      then logRatio 2 (2 ^ 2 * n + 3) else 0) = 0 := by
    have hzero : ∀ n : ℕ,
        (if blockCount 2 [1] (2 ^ 2 * n + wordVal 2 ([1, 1].take 2)) = 1
          then logRatio 2 (2 ^ 2 * n + 3) else 0) = 0 := by
      intro n
      have harg : 2 ^ 2 * n + wordVal 2 ([1, 1].take 2) = 4 * n + 3 := by
        simp [wordVal_def]
      rw [harg, hbc4]
      have hne : blockCount 2 [1] n + 2 ≠ 1 := by omega
      simp [hne]
    simp only [hzero, tsum_zero]
  have hRHS : (∑' n : ℕ, if blockCount 2 [1] (2 ^ 1 * n + wordVal 2 ([1, 1].take 1)) = 1
      then logRatio 2 (2 ^ 2 * n + 3) else 0) = Real.logb 2 (3 / 4) := by
    have hcongr : (∑' n : ℕ, if blockCount 2 [1] (2 ^ 1 * n + wordVal 2 ([1, 1].take 1)) = 1
        then logRatio 2 (2 ^ 2 * n + 3) else 0) =
        ∑' n : ℕ, if n = 0 then logRatio 2 (2 ^ 2 * n + 3) else 0 := by
      refine tsum_congr fun n ↦ ?_
      have harg : 2 ^ 1 * n + wordVal 2 ([1, 1].take 1) = 2 * n + 1 := by
        simp [wordVal_def]
      rw [harg, hstep, blockCount_two_one_eq_digitSum]
      have hiff : digitSum 2 n + 1 = 1 ↔ n = 0 := by
        rw [Nat.add_eq_right, digitSum_eq_zero_iff]
      simp only [hiff]
    rw [hcongr, tsum_ite_eq]
    norm_num [logRatio_of_pos 2 (by omega : 1 ≤ 3)]
  have hlog_neg : Real.logb 2 (3 / 4) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw, hmsb, hval, hnsuf, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  exact hlog_neg.ne'

/-- Counterexample to Lemma 2, Case 2 (`main.tex`, lines 260–269) summed over $n \ge 1$ when
$w = 0^p$ and $k = 0$: at $B = 2$, $w = [0, 0]$, $b = [0, 0]$ ($s = 2$, $t = 0$), $r = 1$,
$k = 0$ (the root reduction step of Theorem 3 for $w = 00$), the LHS equals $-1$ while the RHS
equals $-1 + \log_2(2/3) \neq -1$. -/
theorem erratum_lemma_reduce_suffix_allZero_counterexample :
    IsBaseWord 2 [0, 0] ∧ isAllZero [0, 0] ∧ ([0, 0].take 1 <:+ [0, 0]) ∧
      (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 1 * n + wordVal 2 ([0, 0].take 1)) = 0
        then logRatio 2 (2 ^ 2 * n + wordVal 2 [0, 0]) else 0) = -1 ∧
      ((∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ([0, 0].tail.take 0)) = 0
          then logRatio 2 (2 ^ 1 * n + wordVal 2 [0, 0].tail) else 0) -
        ∑ j ∈ (range 2).erase 0,
          ∑' n : ℕ, if 1 ≤ n ∧
              blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ((j :: [0, 0].tail).take 0)) = 0
            then logRatio 2 (2 ^ 2 * n + wordVal 2 (j :: [0, 0].tail)) else 0) =
        -1 + Real.logb 2 (2 / 3) ∧
      (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 1 * n + wordVal 2 ([0, 0].take 1)) = 0
        then logRatio 2 (2 ^ 2 * n + wordVal 2 [0, 0]) else 0) ≠
      ((∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ([0, 0].tail.take 0)) = 0
          then logRatio 2 (2 ^ 1 * n + wordVal 2 [0, 0].tail) else 0) -
        ∑ j ∈ (range 2).erase 0,
          ∑' n : ℕ, if 1 ≤ n ∧
              blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ((j :: [0, 0].tail).take 0)) = 0
            then logRatio 2 (2 ^ 2 * n + wordVal 2 (j :: [0, 0].tail)) else 0) := by
  have hw : IsBaseWord 2 [0, 0] := isBaseWord_iff.mpr ⟨by simp, by decide⟩
  have hz : isAllZero [0, 0] := by simp
  have hsuf : [0, 0].take 1 <:+ [0, 0] := ⟨[0], rfl⟩
  have hLHS : (∑' n : ℕ,
      if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 1 * n + wordVal 2 ([0, 0].take 1)) = 0
        then logRatio 2 (2 ^ 2 * n + wordVal 2 [0, 0]) else 0) = -1 := by
    have hp := prop_minus1_of_isAllZero (B := 2) (by decide) hw hz 0
    simpa [wordVal_def] using hp
  have hexact := lemma_reduce_suffix_of_isAllZero_exact (B := 2) (by decide) hw hz
    (by decide : ∀ d ∈ ([0, 0] : List ℕ), d < 2) (r := 1) le_rfl (by simp) hsuf 0
  have hbdry : (∑ j ∈ (range 2).erase 0, logRatio 2 (wordVal 2 (j :: [0, 0].tail))) =
      Real.logb 2 (2 / 3) := by
    have herase : (range 2).erase 0 = {1} := by decide
    rw [herase, sum_singleton]
    have hv : wordVal 2 (1 :: [0, 0].tail) = 2 := by simp [wordVal_def]
    rw [hv, logRatio_of_pos 2 (by omega : 1 ≤ 2)]
    norm_num
  have hRHS : ((∑' n : ℕ,
        if 1 ≤ n ∧ blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ([0, 0].tail.take 0)) = 0
          then logRatio 2 (2 ^ 1 * n + wordVal 2 [0, 0].tail) else 0) -
      ∑ j ∈ (range 2).erase 0,
        ∑' n : ℕ, if 1 ≤ n ∧
            blockCount 2 [0, 0] (2 ^ 0 * n + wordVal 2 ((j :: [0, 0].tail).take 0)) = 0
          then logRatio 2 (2 ^ 2 * n + wordVal 2 (j :: [0, 0].tail)) else 0) =
      -1 + Real.logb 2 (2 / 3) := by
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceIte] at hexact
    rw [hLHS, hbdry] at hexact
    linarith
  have hlog_neg : Real.logb 2 (2 / 3) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hw, hz, hsuf, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  linarith

end LemmaTwoErrata

section TheoremThreeErrata

open Filter

private lemma redLeaves_two_zero_zero :
    redLeaves 2 [0, 0] 1 [0, 0] = [(1, 1, 0), (-1, 2, 2)] := by
  rw [redLeaves_succ]
  simp only [List.take_succ_cons, List.take_zero, List.suffix_cons, ↓reduceIte, List.tail_cons,
    redLeaves_zero, List.length_cons, List.length_nil, wordVal_cons, pow_zero, mul_one,
    wordVal_nil, add_zero, zero_add, Nat.reduceAdd, pow_one, List.map_cons, Int.reduceNeg,
    List.map_nil, List.headD_cons, ne_eq, List.cons_append, List.nil_append,
    List.cons.injEq, true_and]
  decide

/-- Exact value of the constructed rational function `bwRatFunc 2 [0, 0]` on the $k = 0$ fiber
over $n \ge 1$: the series equals $-1 + \log_2(2/3) \neq -1$. -/
theorem erratum_theorem_general_bwRatFunc_zero_fiber :
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
      then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0) =
      -1 + Real.logb 2 (2 / 3) ∧
    (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
      then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0) ≠
      -1 := by
  have hw : IsBaseWord 2 [0, 0] := isBaseWord_iff.mpr ⟨by simp, by decide⟩
  set g : ℕ → ℝ := fun n ↦
    if blockCount 2 [0, 0] n = 0 then leafLogSum 2 (redLeaves 2 [0, 0] 1 [0, 0]) n else 0
  have hroot' : (∑' n : ℕ, g n) = -1 := by
    simpa [g] using tsum_leafLogSum_root (B := 2) (by decide) hw 0
  have hg_sum : Summable g := by
    by_contra hns
    have h0 : (∑' n : ℕ, g n) = 0 := tsum_eq_zero_of_not_summable hns
    rw [hroot'] at h0
    norm_num at h0
  have hpeel : (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, if 1 ≤ n then g n else 0 := by
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then g n else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]
    have h1 : Summable (fun n : ℕ ↦ if 1 ≤ n then g n else 0) :=
      Summable.of_norm_bounded hg_sum.abs fun n ↦ by split_ifs <;> simp [Real.norm_eq_abs]
    have heq : g = fun n ↦ (if n = 0 then g n else 0) + (if 1 ≤ n then g n else 0) := by
      ext n
      rcases eq_zero_or_pos n with rfl | hn1
      · simp
      · have hle : 1 ≤ n := hn1; simp [hle, hn1.ne']
    conv_lhs => rw [heq]
    rw [h0.tsum_add h1, tsum_ite_eq]
  have hg0 : g 0 = -Real.logb 2 (2 / 3) := by
    simp only [g, blockCount_zero, ↓reduceIte, redLeaves_two_zero_zero, leafLogSum_cons,
      leafLogSum_nil, mul_zero, zero_add, logRatio_zero, Int.cast_one, Int.cast_neg, one_mul,
      neg_one_mul, add_zero, logRatio_of_pos 2 (by omega : 1 ≤ 2)]
    norm_num
  have htail_eq : (∑' n : ℕ, if 1 ≤ n then g n else 0) =
      ∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
        then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0 := by
    refine tsum_congr fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, true_and, g]
      by_cases hbc : blockCount 2 [0, 0] n = 0
      · simp only [hbc, ↓reduceIte]
        have hlog := logb_bwRatFunc_eq_leafLogSum (B := 2) (by decide) hw (Or.inr hn)
        simpa using hlog.symm
      · simp [hbc]
    · simp [hn]
  have hval : (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
      then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0) =
      -1 + Real.logb 2 (2 / 3) := by
    rw [hroot', hg0, htail_eq] at hpeel
    linarith
  have hlog_neg : Real.logb 2 (2 / 3) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hval, by rw [hval]; linarith⟩

private lemma poly_eventually_strict_sign {R : Polynomial ℝ} (hR : R ≠ 0) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → 0 < R.eval (n : ℝ)) ∨
      (∀ n : ℕ, N ≤ n → R.eval (n : ℝ) < 0) := by
  have hlc_ne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  have hpos_case : ∀ P : Polynomial ℝ, 0 < P.leadingCoeff →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < P.eval (n : ℝ) := by
    intro P hlc
    by_cases hdeg : P.degree ≤ 0
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [Polynomial.eq_C_of_degree_le_zero hdeg,
        ← Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg, Polynomial.eval_C]
      exact hlc
    · have hgt : 0 < P.degree := not_le.mp hdeg
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
        ((P.tendsto_atTop_of_leadingCoeff_nonneg hgt hlc.le).eventually_gt_atTop 0)
      obtain ⟨N, hN⟩ := exists_nat_ge M
      exact ⟨N, fun n hn ↦ hM (n : ℝ) (hN.trans (Nat.cast_le.mpr hn))⟩
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · obtain ⟨N, hN⟩ := hpos_case (-R) (by simp [hneg])
    refine ⟨N, Or.inr fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Polynomial.eval_neg] at h
    linarith
  · obtain ⟨N, hN⟩ := hpos_case R hpos
    exact ⟨N, Or.inl hN⟩

/-- Existential disproof of Theorem 3 (`main.tex`, lines 278–288) for $w = [0, 0]$ over $n \ge 1$:
there is **no** rational function $f \in \mathrm{RatFunc}\,\mathbb{R}$ positive on
$\mathbb{Z}_{\ge 1}$ such that
$\sum_{n \ge 1,\, a_{[0,0],2}(n) = k} \log_2(f(n)) = -1$ for all $k \ge 0$. -/
theorem erratum_theorem_general_no_ratFunc :
    ¬ ∃ f : RatFunc ℝ,
        (∀ n : ℕ, 1 ≤ n → 0 < RatFunc.eval (RingHom.id ℝ) (n : ℝ) f) ∧
        ∀ k : ℕ,
          (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = k
            then Real.logb 2 (RatFunc.eval (RingHom.id ℝ) (n : ℝ) f) else 0) = -1 := by
  rintro ⟨f, hf_pos, hf_sum⟩
  have hw : IsBaseWord 2 [0, 0] := isBaseWord_iff.mpr ⟨by simp, by decide⟩
  let p0 : Polynomial ℝ := (2 * Polynomial.X) * (4 * Polynomial.X + 3)
  let q0 : Polynomial ℝ := (2 * Polynomial.X + 1) * (4 * Polynomial.X + 2)
  have hp0_eval : ∀ n : ℕ, p0.eval (n : ℝ) = (2 * (n : ℝ)) * (4 * (n : ℝ) + 3) := fun n ↦ by
    simp [p0]
  have hq0_eval : ∀ n : ℕ, q0.eval (n : ℝ) = (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) := fun n ↦ by
    simp [q0]
  have hp0_pos : ∀ n : ℕ, 1 ≤ n → 0 < p0.eval (n : ℝ) := fun n hn ↦ by
    rw [hp0_eval]; positivity
  have hq0_pos : ∀ n : ℕ, 1 ≤ n → 0 < q0.eval (n : ℝ) := fun n hn ↦ by
    rw [hq0_eval]; positivity
  have hbw_log : ∀ n : ℕ, 1 ≤ n →
      Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) =
        Real.logb 2 (p0.eval (n : ℝ) / q0.eval (n : ℝ)) := by
    intro n hn
    have h1 := logb_bwRatFunc_eq_leafLogSum (B := 2) (by decide) hw (Or.inr hn)
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat,
      redLeaves_two_zero_zero, leafLogSum_cons, leafLogSum_nil, pow_one, add_zero,
      Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at h1
    rw [h1, logRatio_of_pos 2 (by omega : 1 ≤ 2 * n),
      logRatio_of_pos 2 (by omega : 1 ≤ 2 ^ 2 * n + 2)]
    have h2n : (0 : ℝ) < (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) := by positivity
    have h4n : (0 : ℝ) < (4 * (n : ℝ) + 2) / (4 * (n : ℝ) + 3) := by positivity
    have hrw1 : ((2 * n : ℕ) : ℝ) / (((2 * n : ℕ) : ℝ) + 1) =
        (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) := by push_cast; ring
    have hrw2 : ((2 ^ 2 * n + 2 : ℕ) : ℝ) / (((2 ^ 2 * n + 2 : ℕ) : ℝ) + 1) =
        (4 * (n : ℝ) + 2) / (4 * (n : ℝ) + 3) := by push_cast; ring
    rw [hrw1, hrw2, ← sub_eq_add_neg, ← Real.logb_div h2n.ne' h4n.ne', hp0_eval, hq0_eval]
    congr 1
    field_simp
  have hf_eval_eq : ∀ n : ℕ,
      RatFunc.eval (RingHom.id ℝ) (n : ℝ) f = f.num.eval (n : ℝ) / f.denom.eval (n : ℝ) :=
    fun n ↦ by simp [RatFunc.eval]
  have hf_ne : ∀ n : ℕ, 1 ≤ n → f.num.eval (n : ℝ) ≠ 0 ∧ f.denom.eval (n : ℝ) ≠ 0 := by
    intro n hn
    have hpos := hf_pos n hn
    rw [hf_eval_eq] at hpos
    refine ⟨fun h0 ↦ by simp [h0] at hpos, fun h0 ↦ by simp [h0] at hpos⟩
  let P : Polynomial ℝ := f.num * q0
  let Q : Polynomial ℝ := f.denom * p0
  have hPQ_ratio : ∀ n : ℕ, 1 ≤ n →
      RatFunc.eval (RingHom.id ℝ) (n : ℝ) f / (p0.eval (n : ℝ) / q0.eval (n : ℝ)) =
        P.eval (n : ℝ) / Q.eval (n : ℝ) := by
    intro n hn
    rw [hf_eval_eq]
    simp only [P, Q, Polynomial.eval_mul]
    have hdn := (hf_ne n hn).2
    have hp := (hp0_pos n hn).ne'
    have hq := (hq0_pos n hn).ne'
    field_simp [hdn, hp, hq]
  by_cases hPQ : P = Q
  · have hlog_eq : ∀ n : ℕ, 1 ≤ n →
        Real.logb 2 (RatFunc.eval (RingHom.id ℝ) (n : ℝ) f) =
          Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) := by
      intro n hn
      rw [hbw_log n hn]
      congr 1
      have hratio := hPQ_ratio n hn
      have hQne : Q.eval (n : ℝ) ≠ 0 := by
        simp only [Q, Polynomial.eval_mul]
        exact mul_ne_zero (hf_ne n hn).2 (hp0_pos n hn).ne'
      rw [hPQ, div_self hQne] at hratio
      have hdiv_pos : 0 < p0.eval (n : ℝ) / q0.eval (n : ℝ) :=
        div_pos (hp0_pos n hn) (hq0_pos n hn)
      exact (div_eq_one_iff_eq hdiv_pos.ne').mp hratio
    have hsum0 : (∑' n : ℕ, if 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
        then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0) =
        -1 := by
      rw [← hf_sum 0]
      refine tsum_congr fun n ↦ ?_
      by_cases h : 1 ≤ n ∧ blockCount 2 [0, 0] n = 0
      · simp [h, hlog_eq n h.1]
      · simp [h]
    exact erratum_theorem_general_bwRatFunc_zero_fiber.2 hsum0
  · have hD_ne : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
    have hQ_ne : Q ≠ 0 := by
      intro h0
      have hQ1 : Q.eval ((1 : ℕ) : ℝ) ≠ 0 := by
        simp only [Q, Polynomial.eval_mul]
        exact mul_ne_zero (hf_ne 1 le_rfl).2 (hp0_pos 1 le_rfl).ne'
      exact hQ1 (by simp [h0])
    obtain ⟨N₁, hD_sign⟩ := poly_eventually_strict_sign hD_ne
    obtain ⟨N₂, hQ_sign⟩ := poly_eventually_strict_sign hQ_ne
    set k := max (max N₁ N₂) 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hN1 : N₁ ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hN2 : N₂ ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hdiff_sign : (∀ n : ℕ, k ≤ n → 0 < Real.logb 2 (P.eval (n : ℝ) / Q.eval (n : ℝ))) ∨
        (∀ n : ℕ, k ≤ n → Real.logb 2 (P.eval (n : ℝ) / Q.eval (n : ℝ)) < 0) := by
      have hfrac : ∀ n : ℕ, k ≤ n →
          P.eval (n : ℝ) / Q.eval (n : ℝ) - 1 = (P - Q).eval (n : ℝ) / Q.eval (n : ℝ) := by
        intro n hn
        have hQne : Q.eval (n : ℝ) ≠ 0 := by
          simp only [Q, Polynomial.eval_mul]
          exact mul_ne_zero (hf_ne n (hk1.trans hn)).2 (hp0_pos n (hk1.trans hn)).ne'
        rw [Polynomial.eval_sub]
        field_simp [hQne]
      have hpos_ratio : ∀ n : ℕ, k ≤ n → 0 < P.eval (n : ℝ) / Q.eval (n : ℝ) := by
        intro n hn
        rw [← hPQ_ratio n (hk1.trans hn)]
        exact div_pos (hf_pos n (hk1.trans hn))
          (div_pos (hp0_pos n (hk1.trans hn)) (hq0_pos n (hk1.trans hn)))
      rcases hD_sign with hDp | hDn <;> rcases hQ_sign with hQp | hQn
      · left; intro n hn
        have hgt : 1 < P.eval (n : ℝ) / Q.eval (n : ℝ) := by
          have := div_pos (hDp n (hN1.trans hn)) (hQp n (hN2.trans hn))
          linarith [hfrac n hn]
        exact Real.logb_pos (by norm_num) hgt
      · right; intro n hn
        have hlt : P.eval (n : ℝ) / Q.eval (n : ℝ) < 1 := by
          have := div_neg_of_pos_of_neg (hDp n (hN1.trans hn)) (hQn n (hN2.trans hn))
          linarith [hfrac n hn]
        exact Real.logb_neg (by norm_num) (hpos_ratio n hn) hlt
      · right; intro n hn
        have hlt : P.eval (n : ℝ) / Q.eval (n : ℝ) < 1 := by
          have := div_neg_of_neg_of_pos (hDn n (hN1.trans hn)) (hQp n (hN2.trans hn))
          linarith [hfrac n hn]
        exact Real.logb_neg (by norm_num) (hpos_ratio n hn) hlt
      · left; intro n hn
        have hgt : 1 < P.eval (n : ℝ) / Q.eval (n : ℝ) := by
          have := div_pos_of_neg_of_neg (hDn n (hN1.trans hn)) (hQn n (hN2.trans hn))
          linarith [hfrac n hn]
        exact Real.logb_pos (by norm_num) hgt
    set g₁ : ℕ → ℝ := fun n ↦
      if 1 ≤ n ∧ blockCount 2 [0, 0] n = k
        then Real.logb 2 (RatFunc.eval (RingHom.id ℝ) (n : ℝ) f) else 0
    set g₂ : ℕ → ℝ := fun n ↦
      if 1 ≤ n ∧ blockCount 2 [0, 0] n = k
        then Real.logb 2 (RatFunc.eval (Rat.castHom ℝ) (n : ℝ) (bwRatFunc 2 [0, 0])) else 0
    have hg1_eq : (∑' n : ℕ, g₁ n) = -1 := hf_sum k
    have hg2_eq : (∑' n : ℕ, g₂ n) = -1 :=
      theorem_general_of_isAllZero_pos (B := 2) (by decide) hw hk1
    have hg1_sum : Summable g₁ := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hg1_eq; norm_num at hg1_eq
    have hg2_sum : Summable g₂ := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hg2_eq; norm_num at hg2_eq
    have hsub_sum : Summable (fun n : ℕ ↦ g₁ n - g₂ n) := hg1_sum.sub hg2_sum
    have hsub_tsum : (∑' n : ℕ, (g₁ n - g₂ n)) = 0 := by
      rw [hg1_sum.tsum_sub hg2_sum, hg1_eq, hg2_eq, sub_self]
    have hdiff_val : ∀ n : ℕ,
        g₁ n - g₂ n = if 1 ≤ n ∧ blockCount 2 [0, 0] n = k
          then Real.logb 2 (P.eval (n : ℝ) / Q.eval (n : ℝ)) else 0 := by
      intro n
      by_cases h : 1 ≤ n ∧ blockCount 2 [0, 0] n = k
      · simp only [g₁, g₂, h, and_self, ↓reduceIte]
        rw [hbw_log n h.1, ← Real.logb_div (hf_pos n h.1).ne'
          (div_pos (hp0_pos n h.1) (hq0_pos n h.1)).ne', hPQ_ratio n h.1]
      · simp [g₁, g₂, h]
    have hwit : 1 ≤ 2 ^ (k + 1) ∧ blockCount 2 [0, 0] (2 ^ (k + 1)) = k := by
      refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
      have hpow := blockCount_allZero_pow (B := 2) (by decide) (p := 2) (k := k) (by omega)
      simpa [List.replicate, Nat.add_comm] using hpow
    have hle_of_bc : ∀ n : ℕ, blockCount 2 [0, 0] n = k → k ≤ n := fun n hbc ↦ by
      rw [← hbc]; exact blockCount_le_self (by decide) hw.ne_nil n
    rcases hdiff_sign with hpos | hneg
    · have hnn : ∀ n : ℕ, 0 ≤ g₁ n - g₂ n := by
        intro n
        rw [hdiff_val]
        split_ifs with h
        · exact (hpos n (hle_of_bc n h.2)).le
        · exact le_rfl
      have hlt : 0 < g₁ (2 ^ (k + 1)) - g₂ (2 ^ (k + 1)) := by
        simp only [hdiff_val, hwit, and_self, ↓reduceIte]
        exact hpos _ (hle_of_bc _ hwit.2)
      have hle := hsub_sum.le_tsum (2 ^ (k + 1)) fun n _ ↦ hnn n
      linarith
    · have hneg_sum : Summable (fun n : ℕ ↦ -(g₁ n - g₂ n)) := hsub_sum.neg
      have hnn : ∀ n : ℕ, 0 ≤ -(g₁ n - g₂ n) := by
        intro n
        rw [hdiff_val]
        split_ifs with h
        · linarith [hneg n (hle_of_bc n h.2)]
        · simp
      have hlt : 0 < -(g₁ (2 ^ (k + 1)) - g₂ (2 ^ (k + 1))) := by
        simp only [hdiff_val, hwit, and_self, ↓reduceIte]
        linarith [hneg _ (hle_of_bc _ hwit.2)]
      have hle := hneg_sum.le_tsum (2 ^ (k + 1)) fun n _ ↦ hnn n
      rw [tsum_neg, hsub_tsum, neg_zero] at hle
      linarith

end TheoremThreeErrata

end Papers.arxiv_2403_05678
