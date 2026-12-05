module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.CusickConjecture
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2412_15851.NormalApprox
public import Papers.arxiv_2412_15851.VarianceBounds

import PaperLib.Combinatorics.Additive.ProgressionDensity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Central Limit Theorem for Binary Block-Counting Differences (Sections 1 & 3, Theorem 1.2)

Assembly of Propositions A, B, and C via truncated Fourier inversion to prove the local Gaussian
asymptotic theorem (`\label{thm:main}`, Theorem 1.2) of Bartosz Sobolewski, *On the behavior of
binary block-counting functions under addition* (`arXiv:2412.15851v1`), together with the main-term
dominance estimate (`\eqref{eq:small_error}`) and the Section 1 bridges to Cusick's conjecture and
single-digit block counts, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.15851».cusickSet_eq_blockCount_singleton_true`,
  `Papers.«arxiv-2412.15851».cusickConjecture_iff_blockCount`,
  `Papers.«arxiv-2412.15851».blockDiff_singleton_false`,
  `Papers.«arxiv-2412.15851».hasAsymptoticDensity_rawBlockDiffSet_singleton_false`,
  `Papers.«arxiv-2412.15851».counterexample_singleton_zero_density_sign`
- `Papers.«arxiv-2412.15851».gaussianMainTerm`, `Papers.«arxiv-2412.15851».cutoffConst`,
  `Papers.«arxiv-2412.15851».cutoffAngle`, `Papers.«arxiv-2412.15851».mainThreshold`,
  `Papers.«arxiv-2412.15851».mainAsymptoticConst`, `Papers.«arxiv-2412.15851».mainGlobalConst`
- `Papers.«arxiv-2412.15851».norm_gaussian_tail_integral_le`,
  `Papers.«arxiv-2412.15851».norm_central_approx_integral_le`,
  `Papers.«arxiv-2412.15851».norm_charFun_tail_integral_le`
- `Papers.«arxiv-2412.15851».abs_blockDiffDensity_sub_gaussianMainTerm_le`,
  `Papers.«arxiv-2412.15851».abs_blockDiffDensity_sub_gaussianMainTerm_le_of_two_le`,
  `Papers.«arxiv-2412.15851».blockDiffDensity_sub_gaussianMainTerm_isBigO`,
  `Papers.«arxiv-2412.15851».rawBlockDiffSet_density_sub_gaussianMainTerm_isBigO`
- `Papers.«arxiv-2412.15851».exists_shift_blockCount_zero_one_eq`,
  `Papers.«arxiv-2412.15851».neBot_comap_blockCount_zero_one`,
  `Papers.«arxiv-2412.15851».gaussianMainTerm_ge_rpow`,
  `Papers.«arxiv-2412.15851».error_isLittleO_gaussianMainTerm_lowerBound`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 1 (`\label{sec:intro}`, Conjecture 1.1, lines 81–89, 174):
  `cusickSet_eq_blockCount_singleton_true`, `cusickSet_eq_nonneg_blockDiff`,
  `cusickConjecture_iff_blockCount`, `blockCount_singleton_false_add_true`,
  `rawBlockDiff_singleton_false_of_binLen_eq`, `blockDiff_singleton_false`,
  `blockDiffDensity_singleton_false`, `hasAsymptoticDensity_rawBlockDiffSet_singleton_false`,
  `counterexample_singleton_zero_density_sign`.
- Section 1 (`\label{thm:main}`, `\eqref{eq:main}`, Theorem 1.2, lines 183–195) and Section 3
  (`\label{sec:idea}`, `\eqref{eq:delta_int}`, `\eqref{eq:main_term}`, `\eqref{eq:tail_estimate}`,
  lines 361–402): `gaussianMainTerm`, `cutoffConst`, `cutoffAngle`, `mainThreshold`,
  `mainAsymptoticConst`, `mainGlobalConst`, `norm_gaussian_tail_integral_le`,
  `norm_central_approx_integral_le`, `norm_charFun_tail_integral_le`,
  `abs_blockDiffDensity_sub_gaussianMainTerm_le`,
  `abs_blockDiffDensity_sub_gaussianMainTerm_le_of_two_le`,
  `blockDiffDensity_sub_gaussianMainTerm_isBigO`,
  `rawBlockDiffSet_density_sub_gaussianMainTerm_isBigO`.
- Section 1 (`\eqref{eq:small_error}`, Remark after Theorem 1.2, lines 199–206):
  `gaussianMainTerm_ge_rpow`, `error_isLittleO_gaussianMainTerm_lowerBound`.

## Formalization notes

In Section 1 (line 174 of `arXiv:2412.15851v1`), from `d^0_t(n) = -d^1_t(n)` on the density-`1`
set where `(n)_2` and `(n + t)_2` have equal length, the prose writes `δ^0_t(j) = δ^1_t(j)` rather
than `δ^0_t(j) = δ^1_t(-j)` (`blockDiffDensity_singleton_false`,
`hasAsymptoticDensity_rawBlockDiffSet_singleton_false`). At `t = 1` and `j = 1`,
`δ^0_1(1) = 1 / 8 ≠ 1 / 2 = δ^1_1(1)` (`counterexample_singleton_zero_density_sign`). Because the
Gaussian main term is even in `j`, the asymptotic formula `(1.1)` for `δ^0_t(j)` remains valid as
stated.
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics Topology

/-! ### 1. Cusick's conjecture bridge and single-digit duality (`|w| = 1`) -/

/-- The level set `{n : ℕ | N^1(n) ≤ N^1(n + t)}` coincides with `Nat.cusickSet t`. -/
theorem cusickSet_eq_blockCount_singleton_true (t : ℕ) :
    {n : ℕ | blockCount [true] n ≤ blockCount [true] (n + t)} = Nat.cusickSet t := by
  ext n
  simp [blockCount_singleton_true, Nat.mem_cusickSet]

/-- Nonnegativity of `d^1_t(n)` characterizes membership in `Nat.cusickSet t`. -/
theorem cusickSet_eq_nonneg_blockDiff (t : ℕ) :
    {n : ℕ | 0 ≤ blockDiff [true] t n} = Nat.cusickSet t := by
  ext n
  simp only [Set.mem_ofPred_eq, Nat.mem_cusickSet]
  rw [blockDiff_of_ne_replicate_false (by decide), blockCount_singleton_true,
    blockCount_singleton_true]
  omega

/-- Existence of the natural density `c_t` for `{n : ℕ | 0 ≤ d^1_t(n)}`. -/
theorem hasAsymptoticDensity_blockDiff_singleton_true_nonneg (t : ℕ) :
    HasAsymptoticDensity {n : ℕ | 0 ≤ blockDiff [true] t n} (Nat.cusickDensity t) := by
  rw [cusickSet_eq_nonneg_blockDiff]
  exact Nat.hasAsymptoticDensity_cusickSet t

/-- Cusick's conjecture expressed directly in terms of `blockCount [true]`. -/
theorem cusickConjecture_iff_blockCount :
    Nat.CusickConjecture ↔ ∀ t : ℕ, (1 : ℝ) / 2 <
      setAsymptoticDensity {n : ℕ | blockCount [true] n ≤ blockCount [true] (n + t)} := by
  simp_rw [cusickSet_eq_blockCount_singleton_true, ← Nat.cusickDensity_def,
    Nat.cusickConjecture_iff]

private lemma count_false_add_count_true : ∀ L : List Bool, L.count false + L.count true = L.length
  | [] => rfl
  | false :: L => by have := count_false_add_count_true L; simp; omega
  | true :: L => by have := count_false_add_count_true L; simp; omega

/-- Partition of canonical binary length into `0`-digit and `1`-digit counts:
`N^0(n) + N^1(n) = |(n)_2|` for every `n : ℕ`. -/
theorem blockCount_singleton_false_add_true (n : ℕ) :
    blockCount [false] n + blockCount [true] n = binLen n := by
  rw [blockCount_def, blockCount_def, List.length_singleton, Nat.sub_self, List.replicate_zero,
    List.nil_append, Nat.listWordCount_singleton, Nat.listWordCount_singleton, binLen_def]
  exact count_false_add_count_true (canonicalBin n)

/-- Whenever `(n + t)_2` and `(n)_2` have equal length,
`N^0(n + t) - N^0(n) = -(N^1(n + t) - N^1(n))` (`Block_counting.tex`, Section 1, line 174). -/
theorem rawBlockDiff_singleton_false_of_binLen_eq {t n : ℕ} (hlen : binLen (n + t) = binLen n) :
    (blockCount [false] (n + t) : ℤ) - blockCount [false] n =
      -((blockCount [true] (n + t) : ℤ) - blockCount [true] n) := by
  have h1 := blockCount_singleton_false_add_true (n + t)
  have h2 := blockCount_singleton_false_add_true n
  omega

/-- With the length-corrected definition `blockDiff`, `d^0_t(n) = -d^1_t(n)` holds identically for
every `t, n : ℕ`. -/
theorem blockDiff_singleton_false (t n : ℕ) :
    blockDiff [false] t n = -blockDiff [true] t n := by
  have h0 : ([false] : List Bool) = List.replicate ([false] : List Bool).length false := rfl
  rw [blockDiff_def, ite_eq_left h0,
    blockDiff_of_ne_replicate_false (by decide : ([true] : List Bool) ≠ [false])]
  have h1 := blockCount_singleton_false_add_true (n + t)
  have h2 := blockCount_singleton_false_add_true n
  omega

/-- Level-set reflection `𝒟^0_t(j) = 𝒟^1_t(-j)` for all `t : ℕ` and `j : ℤ`. -/
theorem blockDiffSet_singleton_false (t : ℕ) (j : ℤ) :
    blockDiffSet [false] t j = blockDiffSet [true] t (-j) := by
  ext n
  simp only [mem_blockDiffSet, blockDiff_singleton_false]
  omega

/-- Repaired single-digit density reflection `δ^0_t(j) = δ^1_t(-j)` for all `t : ℕ` and `j : ℤ`. -/
theorem blockDiffDensity_singleton_false (t : ℕ) (j : ℤ) :
    blockDiffDensity [false] t j = blockDiffDensity [true] t (-j) := by
  rw [blockDiffDensity_def, blockDiffDensity_def, blockDiffSet_singleton_false]

private lemma blockDiff_singleton_true_const_on_carryWordSet {t : ℕ} {x : List Bool}
    (hx : x ∈ carryWordSet 1 t) {n : ℕ} (hn : n ∈ dyadicProg x) :
    blockDiff [true] t n = blockDiff [true] t (binWordVal x) := by
  rcases hx with ⟨u, y, hu, hy, rfl⟩
  have hu_nil : u = [] := List.length_eq_zero_iff.mp (by omega)
  subst hu_nil
  simp only [List.nil_append] at hn ⊢
  rcases hn with ⟨m, rfl⟩
  have hlt1 : binWordVal y < 2 ^ y.length := binWordVal_lt_two_pow y
  have hlt2 : binWordVal y + t < 2 ^ y.length := binWordVal_add_lt_of_isCarrySuffix hy
  rw [blockDiff_of_ne_replicate_false (by decide), blockDiff_of_ne_replicate_false (by decide),
    blockCount_singleton_true, blockCount_singleton_true, blockCount_singleton_true,
    blockCount_singleton_true, show 2 ^ y.length * m + binWordVal y + t =
      2 ^ y.length * m + (binWordVal y + t) by omega,
    Nat.popcount_two_pow_mul_add hlt2, Nat.popcount_two_pow_mul_add hlt1]
  omega

/-- Existence of the natural density `δ^1_t(j)` of `blockDiffSet [true] t j` for all `t, j`. -/
theorem hasAsymptoticDensity_blockDiffSet_singleton_true (t : ℕ) (j : ℤ) :
    HasAsymptoticDensity (blockDiffSet [true] t j) (blockDiffDensity [true] t j) := by
  set W : Set (List Bool) := {y ∈ carryWordSet 1 t | blockDiff [true] t (binWordVal y) = j}
  have hset : blockDiffSet [true] t j = ⋃ x ∈ W, dyadicProg x := by
    ext n
    simp only [mem_blockDiffSet, Set.mem_iUnion, W, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hn ↦ ?_, fun ⟨x, ⟨hx, hxj⟩, hnx⟩ ↦
      (blockDiff_singleton_true_const_on_carryWordSet hx hnx).trans hxj⟩
    obtain ⟨x, ⟨hx, hnx⟩, _⟩ := existsUnique_mem_carryWordSet 1 t n
    exact ⟨x, ⟨hx, (blockDiff_singleton_true_const_on_carryWordSet hx hnx).symm.trans hn⟩, hnx⟩
  have hd : HasAsymptoticDensity (blockDiffSet [true] t j)
      (∑' x : W, (1 : ℝ) / (2 : ℝ) ^ (x : List Bool).length) := by
    rw [hset]
    exact hasAsymptoticDensity_biUnion_dyadicProg_of_subset_carryWordSet fun _ hx ↦ hx.1
  rwa [blockDiffDensity_def, hd.setAsymptoticDensity_eq]

/-- For every `t : ℕ` and `j : ℤ`, the unmodified level set `{n : ℕ | N^0(n + t) - N^0(n) = j}` has
asymptotic natural density `δ^0_t(j) = δ^1_t(-j)`. -/
theorem hasAsymptoticDensity_rawBlockDiffSet_singleton_false (t : ℕ) (j : ℤ) :
    HasAsymptoticDensity {n : ℕ | (blockCount [false] (n + t) : ℤ) - blockCount [false] n = j}
      (blockDiffDensity [true] t (-j)) := by
  set R := {n : ℕ | (blockCount [false] (n + t) : ℤ) - blockCount [false] n = j}
  set D := blockDiffSet [false] t j
  set E := {n : ℕ | binLen (n + t) ≠ binLen n}
  have hsub1 : D ⊆ R ∪ E := fun n hn ↦
    if hlen : binLen (n + t) = binLen n then Or.inl ((blockDiff_of_binLen_eq hlen).symm.trans hn)
    else Or.inr hlen
  have hsub2 : R ⊆ D ∪ E := fun n hn ↦
    if hlen : binLen (n + t) = binLen n then Or.inl ((blockDiff_of_binLen_eq hlen).trans hn)
    else Or.inr hlen
  have hbd : ∀ {A B C : Set ℕ} (N : ℕ), A ⊆ B ∪ C →
      natInitialDensity A N ≤ natInitialDensity B N + natInitialDensity C N := fun {A B C} N h ↦ by
    rw [natInitialDensity_def, natInitialDensity_def, natInitialDensity_def, ← add_div,
      ← Nat.cast_add]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    rw [natInitialCount_def, natInitialCount_def, natInitialCount_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hmA : m ∈ A <;> [rcases h hmA with hmB | hmC <;> simp [*]; simp [hmA]]
  have hD : HasAsymptoticDensity D (blockDiffDensity [true] t (-j)) := by
    rw [show D = blockDiffSet [true] t (-j) from blockDiffSet_singleton_false t j]
    exact hasAsymptoticDensity_blockDiffSet_singleton_true t (-j)
  have hE := hasAsymptoticDensity_binLen_add_ne_zero t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hD.sub hE)
    (by simpa using hD.add hE) (fun N ↦ by linarith [hbd N hsub1]) (fun N ↦ hbd N hsub2)

private lemma popcount_lt_eight :
    Nat.popcount 0 = 0 ∧ Nat.popcount 1 = 1 ∧ Nat.popcount 2 = 1 ∧ Nat.popcount 3 = 2 ∧
      Nat.popcount 4 = 1 ∧ Nat.popcount 5 = 2 ∧ Nat.popcount 6 = 2 ∧ Nat.popcount 7 = 3 := by
  have hp2 : Nat.popcount 2 = 1 := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, Nat.popcount_two_mul, Nat.popcount_one]
  have hp3 : Nat.popcount 3 = 2 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.popcount_two_mul_add_one, Nat.popcount_one]
  have hp4 : Nat.popcount 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.popcount_two_mul, hp2]
  have hp5 : Nat.popcount 5 = 2 := by
    rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, Nat.popcount_two_mul_add_one, hp2]
  have hp6 : Nat.popcount 6 = 2 := by rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.popcount_two_mul, hp3]
  have hp7 : Nat.popcount 7 = 3 := by
    rw [show (7 : ℕ) = 2 * 3 + 1 from rfl, Nat.popcount_two_mul_add_one, hp3]
  exact ⟨Nat.popcount_zero, Nat.popcount_one, hp2, hp3, hp4, hp5, hp6, hp7⟩

private lemma blockDiffSet_singleton_true_one_one :
    blockDiffSet [true] 1 1 = {n : ℕ | n % 2 = 0 % 2} := by
  ext n
  rw [mem_blockDiffSet, blockDiff_of_ne_replicate_false (by decide), blockCount_singleton_true,
    blockCount_singleton_true, Set.mem_ofPred_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn1 : (n + 1).popcount = (n / 2).popcount + 1 := by
      rw [show n + 1 = 2 * (n / 2) + 1 by omega, Nat.popcount_two_mul_add_one]
    have hn0 : n.popcount = (n / 2).popcount := by
      conv_lhs => rw [show n = 2 * (n / 2) by omega, Nat.popcount_two_mul]
    omega
  · have hn0 : n.popcount = (n / 2).popcount + 1 := by
      conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega, Nat.popcount_two_mul_add_one]
    have hn1 : (n + 1).popcount = (n / 2 + 1).popcount := by
      rw [show n + 1 = 2 * (n / 2 + 1) by omega, Nat.popcount_two_mul]
    have hsub : (n / 2 + 1).popcount ≤ (n / 2).popcount + 1 := by
      simpa using Nat.popcount_add_le (n / 2) 1
    omega

private lemma blockDiffSet_singleton_true_one_neg_one :
    blockDiffSet [true] 1 (-1) = {n : ℕ | n % 8 = 3 % 8} := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcount_lt_eight
  ext n
  rw [mem_blockDiffSet, blockDiff_of_ne_replicate_false (by decide), blockCount_singleton_true,
    blockCount_singleton_true, Set.mem_ofPred_eq]
  set q : ℕ := n / 8
  set r : ℕ := n % 8
  have hr_lt : r < 8 := Nat.mod_lt n (by decide)
  have hn_eq : n = 2 ^ 3 * q + r := by dsimp [q, r]; omega
  interval_cases r
  · have h_a : n.popcount = q.popcount := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp0, add_zero]
    have h_b : (n + 1).popcount = q.popcount + 1 := by
      rw [show n + 1 = 2 ^ 3 * q + 1 by omega, Nat.popcount_two_pow_mul_add (by decide), hp1]
    omega
  · have h_a : n.popcount = q.popcount + 1 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp1]
    have h_b : (n + 1).popcount = q.popcount + 1 := by
      rw [show n + 1 = 2 ^ 3 * q + 2 by omega, Nat.popcount_two_pow_mul_add (by decide), hp2]
    omega
  · have h_a : n.popcount = q.popcount + 1 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp2]
    have h_b : (n + 1).popcount = q.popcount + 2 := by
      rw [show n + 1 = 2 ^ 3 * q + 3 by omega, Nat.popcount_two_pow_mul_add (by decide), hp3]
    omega
  · have h_a : n.popcount = q.popcount + 2 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp3]
    have h_b : (n + 1).popcount = q.popcount + 1 := by
      rw [show n + 1 = 2 ^ 3 * q + 4 by omega, Nat.popcount_two_pow_mul_add (by decide), hp4]
    omega
  · have h_a : n.popcount = q.popcount + 1 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp4]
    have h_b : (n + 1).popcount = q.popcount + 2 := by
      rw [show n + 1 = 2 ^ 3 * q + 5 by omega, Nat.popcount_two_pow_mul_add (by decide), hp5]
    omega
  · have h_a : n.popcount = q.popcount + 2 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp5]
    have h_b : (n + 1).popcount = q.popcount + 2 := by
      rw [show n + 1 = 2 ^ 3 * q + 6 by omega, Nat.popcount_two_pow_mul_add (by decide), hp6]
    omega
  · have h_a : n.popcount = q.popcount + 2 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp6]
    have h_b : (n + 1).popcount = q.popcount + 3 := by
      rw [show n + 1 = 2 ^ 3 * q + 7 by omega, Nat.popcount_two_pow_mul_add (by decide), hp7]
    omega
  · have h_a : n.popcount = q.popcount + 3 := by
      rw [hn_eq, Nat.popcount_two_pow_mul_add (by decide), hp7]
    have h_b : (n + 1).popcount = (q + 1).popcount := by
      rw [show n + 1 = 2 ^ 3 * (q + 1) by omega, Nat.popcount_two_pow_mul]
    have hsub : (q + 1).popcount ≤ q.popcount + 1 := by simpa using Nat.popcount_add_le q 1
    omega

/-- Counterexample to the unreflected sign `δ^0_t(j) = δ^1_t(j)` on line 174 of
`arXiv:2412.15851v1`: at `t = 1` and `j = 1`, both the unmodified density of
`{n : ℕ | N^0(n + 1) - N^0(n) = 1}` and `δ^0_1(1)` equal `1 / 8`, whereas `δ^1_1(1) = 1 / 2`. -/
theorem counterexample_singleton_zero_density_sign :
    setAsymptoticDensity {n : ℕ | (blockCount [false] (n + 1) : ℤ) - blockCount [false] n = 1} =
        1 / 8 ∧
      blockDiffDensity [false] 1 1 = 1 / 8 ∧
      blockDiffDensity [true] 1 1 = 1 / 2 ∧
      blockDiffDensity [false] 1 1 ≠ blockDiffDensity [true] 1 1 := by
  have hd1 : blockDiffDensity [true] 1 1 = 1 / 2 := by
    rw [blockDiffDensity_def, blockDiffSet_singleton_true_one_one,
      (hasAsymptoticDensity_mod (by decide : 2 ≠ 0) 0).setAsymptoticDensity_eq]
    norm_num
  have hd_neg1 : blockDiffDensity [true] 1 (-1) = 1 / 8 := by
    rw [blockDiffDensity_def, blockDiffSet_singleton_true_one_neg_one,
      (hasAsymptoticDensity_mod (by decide : 8 ≠ 0) 3).setAsymptoticDensity_eq]
    norm_num
  have hd0 : blockDiffDensity [false] 1 1 = 1 / 8 := by
    rw [blockDiffDensity_singleton_false, hd_neg1]
  have hraw : setAsymptoticDensity
      {n : ℕ | (blockCount [false] (n + 1) : ℤ) - blockCount [false] n = 1} = 1 / 8 := by
    rw [(hasAsymptoticDensity_rawBlockDiffSet_singleton_false 1 1).setAsymptoticDensity_eq, hd_neg1]
  exact ⟨hraw, hd0, hd1, by linarith⟩

/-! ### 2. Gaussian main term, Section 3 cutoff angle, and explicit constants -/

/-- Centered Gaussian density kernel `(2π v^w_t)^{-1/2} exp(-k^2 / (2 v^w_t))` appearing as the
main term in Theorem 1.2 (`\eqref{eq:main}`). -/
noncomputable def gaussianMainTerm (w : List Bool) (t : ℕ) (k : ℤ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * blockVar w t)) *
    Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t))

theorem gaussianMainTerm_def (w : List Bool) (t : ℕ) (k : ℤ) :
    gaussianMainTerm w t k =
      (1 / Real.sqrt (2 * Real.pi * blockVar w t)) *
        Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t)) := rfl

/-- Nonnegativity `0 ≤ gaussianMainTerm w t k` for all `w`, `t`, and `k`. -/
theorem gaussianMainTerm_nonneg (w : List Bool) (t : ℕ) (k : ℤ) :
    0 ≤ gaussianMainTerm w t k := by
  rw [gaussianMainTerm_def]
  positivity

/-- Symmetry `gaussianMainTerm w t (-k) = gaussianMainTerm w t k`. -/
@[simp, grind =]
theorem gaussianMainTerm_neg (w : List Bool) (t : ℕ) (k : ℤ) :
    gaussianMainTerm w t (-k) = gaussianMainTerm w t k := by
  simp [gaussianMainTerm_def]

/-- Explicit Section 3 cutoff constant `C(w) = √(max (1 / L(w)) (2 / m(w)))`, satisfying
`C(w)^2 ≥ max (1 / (2 L(w))) (1 / m(w))` (`Block_counting.tex`, line 371). -/
noncomputable def cutoffConst (w : List Bool) : ℝ :=
  Real.sqrt (max (1 / charFunDecayConst w) (2 / varLowerConst w))

theorem cutoffConst_def (w : List Bool) :
    cutoffConst w = Real.sqrt (max (1 / charFunDecayConst w) (2 / varLowerConst w)) := rfl

/-- Strict positivity `0 < cutoffConst w` for every word `w`. -/
theorem cutoffConst_pos (w : List Bool) : 0 < cutoffConst w := by
  rw [cutoffConst_def]
  have hL : 0 < 1 / charFunDecayConst w := div_pos one_pos (charFunDecayConst_pos w)
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le hL (le_max_left _ _))

/-- Exact square of `cutoffConst w`. -/
theorem sq_cutoffConst (w : List Bool) :
    cutoffConst w ^ 2 = max (1 / charFunDecayConst w) (2 / varLowerConst w) := by
  rw [cutoffConst_def]
  have hL : 0 ≤ 1 / charFunDecayConst w := (div_pos one_pos (charFunDecayConst_pos w)).le
  exact Real.sq_sqrt (hL.trans (le_max_left _ _))

/-- `1 / charFunDecayConst w ≤ cutoffConst w ^ 2`. -/
theorem inv_charFunDecayConst_le_sq_cutoffConst (w : List Bool) :
    1 / charFunDecayConst w ≤ cutoffConst w ^ 2 := by
  rw [sq_cutoffConst]
  exact le_max_left _ _

/-- `2 / varLowerConst w ≤ cutoffConst w ^ 2`. -/
theorem two_div_varLowerConst_le_sq_cutoffConst (w : List Bool) :
    2 / varLowerConst w ≤ cutoffConst w ^ 2 := by
  rw [sq_cutoffConst]
  exact le_max_right _ _

/-- Section 3 truncation frequency `θ₀(w, t) = C(w) √((log N^{01}(t)) / N^{01}(t))`
(`Block_counting.tex`, line 370). -/
noncomputable def cutoffAngle (w : List Bool) (t : ℕ) : ℝ :=
  cutoffConst w *
    Real.sqrt (Real.log (blockCount [false, true] t) / (blockCount [false, true] t : ℝ))

theorem cutoffAngle_def (w : List Bool) (t : ℕ) :
    cutoffAngle w t =
      cutoffConst w *
        Real.sqrt (Real.log (blockCount [false, true] t) / (blockCount [false, true] t : ℝ)) := rfl

/-- Explicit threshold `N₀(w)` on `N^{01}(t)` ensuring `|w| + 3 ≤ N^{01}(t)`, `1 ≤ log N^{01}(t)`,
and `cutoffAngle w t ≤ π` (`Block_counting.tex`, lines 350, 371). -/
noncomputable def mainThreshold (w : List Bool) : ℕ :=
  max (w.length + 3) (Nat.ceil (4 * cutoffConst w ^ 4 / Real.pi ^ 4) + 1)

theorem mainThreshold_def (w : List Bool) :
    mainThreshold w =
      max (w.length + 3) (Nat.ceil (4 * cutoffConst w ^ 4 / Real.pi ^ 4) + 1) := rfl

/-- Explicit implied constant in Theorem 1.2 for `N^{01}(t) ≥ mainThreshold w`. -/
noncomputable def mainAsymptoticConst (w : List Bool) : ℝ :=
  normalApproxConst w Real.pi * cutoffConst w ^ 4 / (4 * Real.pi) +
    1 / (Real.pi * cutoffConst w * varLowerConst w) +
    1 / (2 * Real.pi * charFunDecayConst w * cutoffConst w)

theorem mainAsymptoticConst_def (w : List Bool) :
    mainAsymptoticConst w =
      normalApproxConst w Real.pi * cutoffConst w ^ 4 / (4 * Real.pi) +
        1 / (Real.pi * cutoffConst w * varLowerConst w) +
        1 / (2 * Real.pi * charFunDecayConst w * cutoffConst w) := rfl

/-- Strict positivity of `mainAsymptoticConst w` when `2 ≤ |w|`. -/
theorem mainAsymptoticConst_pos {w : List Bool} (hw : 2 ≤ w.length) :
    0 < mainAsymptoticConst w := by
  rw [mainAsymptoticConst_def]
  have hK := normalApproxConst_pos hw Real.pi_pos
  have hC := cutoffConst_pos w
  have hm := varLowerConst_pos w
  have hL := charFunDecayConst_pos w
  have hpi := Real.pi_pos
  positivity

/-- Explicit global constant extending Theorem 1.2 to every shift `t` with `2 ≤ N^{01}(t)`. -/
noncomputable def mainGlobalConst (w : List Bool) : ℝ :=
  max (mainAsymptoticConst w)
    ((1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w)) *
      (mainThreshold w : ℝ) / (Real.log 2) ^ 2)

theorem mainGlobalConst_def (w : List Bool) :
    mainGlobalConst w =
      max (mainAsymptoticConst w)
        ((1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w)) *
          (mainThreshold w : ℝ) / (Real.log 2) ^ 2) := rfl

/-- Strict positivity of `mainGlobalConst w` when `2 ≤ |w|`. -/
theorem mainGlobalConst_pos {w : List Bool} (hw : 2 ≤ w.length) :
    0 < mainGlobalConst w :=
  (mainAsymptoticConst_pos hw).trans_le (le_max_left _ _)

private lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6)]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 := pow_le_pow_left₀ (by norm_num) h56 6
      _ = Real.exp ((6 : ℕ) * (-1 / 6 : ℝ)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  have hexp1 : Real.exp 1 ≤ 3 := by
    have hmul : (1 : ℝ) ≤ 3 * Real.exp (-1) :=
      (by norm_num : (1 : ℝ) ≤ 3 * (5 / 6 : ℝ) ^ 6).trans (by linarith)
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hN_ge : Real.exp 1 ≤ (N : ℝ) := hexp1.trans (by exact_mod_cast hN)
  simpa using Real.log_le_log (Real.exp_pos 1) hN_ge

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Whenever `2 ≤ |w|` and `mainThreshold w ≤ N^{01}(t)`, one has `0 < cutoffAngle w t` and
`cutoffAngle w t ≤ π`. -/
theorem cutoffAngle_mem_Ioc_pi {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : mainThreshold w ≤ blockCount [false, true] t) :
    0 < cutoffAngle w t ∧ cutoffAngle w t ≤ Real.pi := by
  set N := blockCount [false, true] t
  have hN5 : 5 ≤ N := by
    have : w.length + 3 ≤ mainThreshold w := le_max_left _ _
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by omega)
  have hquot_pos : 0 < Real.log (N : ℝ) / (N : ℝ) := div_pos (by linarith) hN_pos
  have hC_pos : 0 < cutoffConst w := cutoffConst_pos w
  refine ⟨by rw [cutoffAngle_def]; exact mul_pos hC_pos (Real.sqrt_pos.mpr hquot_pos), ?_⟩
  have hceil : 4 * cutoffConst w ^ 4 / Real.pi ^ 4 ≤ (N : ℝ) := by
    have hle_nat : Nat.ceil (4 * cutoffConst w ^ 4 / Real.pi ^ 4) + 1 ≤ N :=
      (le_max_right _ _).trans ht
    have hlt_nat : (Nat.ceil (4 * cutoffConst w ^ 4 / Real.pi ^ 4) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (4 * cutoffConst w ^ 4 / Real.pi ^ 4) < N)
    exact (Nat.le_ceil _).trans hlt_nat.le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_ge : 2 * cutoffConst w ^ 2 / Real.pi ^ 2 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * cutoffConst w ^ 2 / Real.pi ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    calc (2 * cutoffConst w ^ 2 / Real.pi ^ 2) ^ 2
        = 4 * cutoffConst w ^ 4 / Real.pi ^ 4 := by ring
      _ ≤ (N : ℝ) := hceil
  have hdiv_le : Real.log (N : ℝ) / (N : ℝ) ≤ Real.pi ^ 2 / cutoffConst w ^ 2 := by
    calc Real.log (N : ℝ) / (N : ℝ)
        ≤ (2 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right (log_le_two_mul_sqrt hN_pos) hN_pos.le
      _ = 2 / Real.sqrt (N : ℝ) := by
          have hs0 : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          calc (2 * Real.sqrt (N : ℝ)) / (N : ℝ)
              = (2 * Real.sqrt (N : ℝ)) / (Real.sqrt (N : ℝ) ^ 2) := by rw [Real.sq_sqrt hN_pos.le]
            _ = 2 / Real.sqrt (N : ℝ) := by field_simp [hs0]
      _ ≤ Real.pi ^ 2 / cutoffConst w ^ 2 := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos) (by positivity)]
          have := (div_le_iff₀ (by positivity : 0 < Real.pi ^ 2)).mp hsqrt_ge
          linarith
  rw [cutoffAngle_def]
  calc cutoffConst w * Real.sqrt (Real.log (N : ℝ) / (N : ℝ))
      ≤ cutoffConst w * Real.sqrt (Real.pi ^ 2 / cutoffConst w ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC_pos.le
    _ = cutoffConst w * (Real.pi / cutoffConst w) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hpi_pos.le, Real.sqrt_sq hC_pos.le]
    _ = Real.pi := mul_div_cancel₀ Real.pi hC_pos.ne'

/-! ### 3. Section 3 integral error bounds and Proof of Theorem 1.2 (`\label{thm:main}`) -/

/-- Section 3 Gaussian tail estimate (`\eqref{eq:tail_estimate}`, lines 385–390): for `0 < θ₀`
and `1 ≤ t`, the combined improper Gaussian tail integrals on `(θ₀, ∞)` and `(-∞, -θ₀)` satisfy
`‖(2π)⁻¹ (∫_{θ₀}^∞ + ∫_{-∞}^{-θ₀})‖ ≤ (π v^w_t θ₀)⁻¹ exp(-(v^w_t / 2) θ₀^2)`. -/
theorem norm_gaussian_tail_integral_le {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ} (ht : 1 ≤ t)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : ℤ) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        ((∫ θ in Ioi θ₀, gaussianCharFun w t θ * expI (-(k : ℝ) * θ)) +
          (∫ θ in Iio (-θ₀), gaussianCharFun w t θ * expI (-(k : ℝ) * θ)))‖ ≤
      1 / (Real.pi * blockVar w t * θ₀) * Real.exp (-(blockVar w t / 2) * θ₀ ^ 2) := by
  have hv : 0 < blockVar w t := blockVar_pos hw ht
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := norm_integral_gaussian_charFun_Ioi_le hv hθ₀ (k : ℝ)
  have h2 := norm_integral_gaussian_charFun_Iio_le hv hθ₀ (k : ℝ)
  simp only [← gaussianCharFun_def] at h1 h2
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, one_div]]
  calc 1 / (2 * Real.pi) *
        ‖(∫ θ in Ioi θ₀, gaussianCharFun w t θ * expI (-(k : ℝ) * θ)) +
          (∫ θ in Iio (-θ₀), gaussianCharFun w t θ * expI (-(k : ℝ) * θ))‖
      ≤ 1 / (2 * Real.pi) *
          (1 / (blockVar w t * θ₀) * Real.exp (-(blockVar w t / 2) * θ₀ ^ 2) +
            1 / (blockVar w t * θ₀) * Real.exp (-(blockVar w t / 2) * θ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = 1 / (Real.pi * blockVar w t * θ₀) * Real.exp (-(blockVar w t / 2) * θ₀ ^ 2) := by
        field_simp; ring

private lemma integral_abs_cube_Icc {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) :
    (∫ θ in -θ₀..θ₀, |θ| ^ 3) = θ₀ ^ 4 / 2 := by
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ |θ| ^ 3) volume a b := fun a b ↦
    (continuous_abs.pow 3).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all (-θ₀) 0) (hint_all 0 θ₀)]
  have hright : (∫ θ in (0 : ℝ)..θ₀, |θ| ^ 3) = θ₀ ^ 4 / 4 := by
    have hcongr : EqOn (fun θ : ℝ ↦ |θ| ^ 3) (fun θ : ℝ ↦ θ ^ 3) (Set.uIcc 0 θ₀) := fun θ hθ ↦ by
      rw [Set.uIcc_of_le hθ₀] at hθ
      simp [abs_of_nonneg hθ.1]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) θ₀,
        HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := fun x _ ↦ by
      simpa using hasDerivAt_pow 4 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_pow 3).const_mul (4 : ℝ)).intervalIntegrable (0 : ℝ) θ₀)
    rw [intervalIntegral.integral_const_mul] at hftc
    norm_num at hftc
    rw [intervalIntegral.integral_congr hcongr]
    linarith
  have hleft : (∫ θ in -θ₀..(0 : ℝ), |θ| ^ 3) = θ₀ ^ 4 / 4 := by
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ |θ| ^ 3) (a := (0 : ℝ)) (b := θ₀)
    simpa [abs_neg, hright] using hcomp.symm
  rw [hleft, hright]
  ring

/-- Section 3 central approximation integral bound (lines 393–394): for `0 < θ₀ ≤ π`,
`‖(2π)⁻¹ ∫_{-θ₀}^{θ₀} (γ^w_t(θ) - \hat{γ}^w_t(θ)) e(-k θ) dθ‖ ≤ (4π)⁻¹ K(π) N^{01}(t) θ₀^4`. -/
theorem norm_central_approx_integral_le {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₀_pi : θ₀ ≤ Real.pi) (k : ℤ) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ θ in -θ₀..θ₀, (charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ))‖ ≤
      normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * θ₀ ^ 4 / (4 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hle : -θ₀ ≤ θ₀ := by linarith
  have hbound : ∀ θ ∈ Set.Ioc (-θ₀) θ₀,
      ‖(charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ)‖ ≤
        normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * |θ| ^ 3 := fun θ hθ ↦ by
    rw [norm_mul, norm_expI, mul_one]
    exact norm_charFun_sub_gaussianCharFun_le hw t hpi
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hint_rhs : IntervalIntegrable
      (fun θ : ℝ ↦ normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * |θ| ^ 3)
      volume (-θ₀) θ₀ :=
    ((continuous_abs.pow 3).const_mul _).intervalIntegrable _ _
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hle
    (Filter.Eventually.of_forall fun θ hθ ↦ hbound θ hθ) hint_rhs
  have hint_le : ‖∫ θ in -θ₀..θ₀,
      (charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ)‖ ≤
        normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * (θ₀ ^ 4 / 2) := by
    simpa [intervalIntegral.integral_const_mul, integral_abs_cube_Icc hθ₀.le] using hint_norm
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, one_div]]
  calc 1 / (2 * Real.pi) *
        ‖∫ θ in -θ₀..θ₀, (charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ)‖
      ≤ 1 / (2 * Real.pi) *
          (normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * (θ₀ ^ 4 / 2)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = normalApproxConst w Real.pi * (blockCount [false, true] t : ℝ) * θ₀ ^ 4 /
          (4 * Real.pi) := by ring

/-- Section 3 characteristic-function tail estimate (lines 395–399): for `0 < θ₀ ≤ π` and
`|w| + 3 ≤ N^{01}(t)`, the outer integrals on `[-π, -θ₀]` and `[θ₀, π]` satisfy
`‖(2π)⁻¹ (∫_{-π}^{-θ₀} + ∫_{θ₀}^π)‖ ≤ (2π L(w) N^{01}(t) θ₀)⁻¹ exp(-L(w) N^{01}(t) θ₀^2)`. -/
theorem norm_charFun_tail_integral_le {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : w.length + 3 ≤ blockCount [false, true] t) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀_pi : θ₀ ≤ Real.pi) (k : ℤ) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        ((∫ θ in -Real.pi..-θ₀, charFun w t θ * expI (-(k : ℝ) * θ)) +
          (∫ θ in θ₀..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)))‖ ≤
      1 / (2 * Real.pi * charFunDecayConst w * (blockCount [false, true] t : ℝ) * θ₀) *
        Real.exp (-charFunDecayConst w * (blockCount [false, true] t : ℝ) * θ₀ ^ 2) := by
  set L := charFunDecayConst w
  set N : ℝ := (blockCount [false, true] t : ℝ)
  have hL : 0 < L := charFunDecayConst_pos w
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < blockCount [false, true] t)
  have hLN : 0 < L * N := mul_pos hL hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp_int : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-(L * N) * θ ^ 2))
      volume a b := fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b
  have hright_exp : (∫ θ in θ₀..Real.pi, Real.exp (-(L * N) * θ ^ 2)) ≤
      1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2) := by
    rw [intervalIntegral.integral_of_le hθ₀_pi]
    exact (setIntegral_mono_set (integrableOn_exp_neg_mul_sq_Ioi hLN θ₀)
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      (Filter.Eventually.of_forall fun θ (hθ : θ ∈ Set.Ioc θ₀ Real.pi) ↦ hθ.1)).trans
      (integral_exp_neg_mul_sq_Ioi_le hLN hθ₀)
  have hleft_exp : (∫ θ in -Real.pi..-θ₀, Real.exp (-(L * N) * θ ^ 2)) ≤
      1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun θ : ℝ ↦ Real.exp (-(L * N) * θ ^ 2))
      (a := θ₀) (b := Real.pi)
    have heven : (∫ θ in -Real.pi..-θ₀, Real.exp (-(L * N) * θ ^ 2)) =
        ∫ θ in θ₀..Real.pi, Real.exp (-(L * N) * θ ^ 2) := by
      simpa using hcomp.symm
    exact heven.le.trans hright_exp
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖charFun w t θ * expI (-(k : ℝ) * θ)‖ ≤ Real.exp (-(L * N) * θ ^ 2) := fun θ hθ ↦ by
    rw [norm_mul, norm_expI, mul_one]
    exact (norm_charFun_le_exp hw ht hθ).trans_eq (by dsimp [L, N]; ring_nf)
  have hnorm_right : ‖∫ θ in θ₀..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ)‖ ≤
      1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2) :=
    (intervalIntegral.norm_integral_le_of_norm_le hθ₀_pi
      (Filter.Eventually.of_forall fun θ hθ ↦ hpt θ ⟨by linarith [hθ.1], hθ.2⟩)
      (hexp_int θ₀ Real.pi)).trans hright_exp
  have hnorm_left : ‖∫ θ in -Real.pi..-θ₀, charFun w t θ * expI (-(k : ℝ) * θ)‖ ≤
      1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2) :=
    (intervalIntegral.norm_integral_le_of_norm_le (by linarith : -Real.pi ≤ -θ₀)
      (Filter.Eventually.of_forall fun θ hθ ↦ hpt θ ⟨hθ.1.le, by linarith [hθ.2]⟩)
      (hexp_int (-Real.pi) (-θ₀))).trans hleft_exp
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, one_div]]
  calc 1 / (2 * Real.pi) *
        ‖(∫ θ in -Real.pi..-θ₀, charFun w t θ * expI (-(k : ℝ) * θ)) +
          (∫ θ in θ₀..Real.pi, charFun w t θ * expI (-(k : ℝ) * θ))‖
      ≤ 1 / (2 * Real.pi) *
          (1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2) +
            1 / (2 * (L * N) * θ₀) * Real.exp (-(L * N) * θ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hnorm_left hnorm_right))
          (by positivity)
    _ = 1 / (2 * Real.pi * L * N * θ₀) * Real.exp (-L * N * θ₀ ^ 2) := by
        field_simp; ring

/-- **Theorem 1.2 (explicit effective form, `\label{thm:main}`)**: for any binary word `w` of
length `|w| ≥ 2`, any shift `t ∈ ℕ` with `N^{01}(t) ≥ mainThreshold w`, and every `k ∈ ℤ`,
`|δ^w_t(k) - (2π v^w_t)^{-1/2} exp(-k^2 / (2 v^w_t))| ≤ mainAsymptoticConst w · (log N)^2 / N`. -/
theorem abs_blockDiffDensity_sub_gaussianMainTerm_le {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : mainThreshold w ≤ blockCount [false, true] t) (k : ℤ) :
    |blockDiffDensity w t k - gaussianMainTerm w t k| ≤
      mainAsymptoticConst w *
        ((Real.log (blockCount [false, true] t)) ^ 2 / (blockCount [false, true] t : ℝ)) := by
  set N_nat := blockCount [false, true] t
  set N : ℝ := (N_nat : ℝ)
  set θ₀ := cutoffAngle w t
  have hN_len : w.length + 3 ≤ N_nat := (le_max_left _ _).trans ht
  have hN5 : 5 ≤ N_nat := by omega
  have ht1 : 1 ≤ t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [N_nat] at hN5
    · omega
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < N_nat)
  have hlog_ge1 : 1 ≤ Real.log N := one_le_log_of_three_le (by omega)
  have hlog_pos : 0 < Real.log N := by linarith
  obtain ⟨hθ₀_pos, hθ₀_pi⟩ := cutoffAngle_mem_Ioc_pi hw ht
  have hv_pos : 0 < blockVar w t := blockVar_pos hw ht1
  have hv_lo : varLowerConst w * N ≤ blockVar w t := blockVar_lower_bound hw t
  set f : ℝ → ℂ := fun θ ↦ charFun w t θ * expI (-(k : ℝ) * θ)
  set g : ℝ → ℂ := fun θ ↦ gaussianCharFun w t θ * expI (-(k : ℝ) * θ)
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    intervalIntegrable_charFun_mul_expI hw t k
  have hexpI_cont : Continuous (fun θ : ℝ ↦ expI (-(k : ℝ) * θ)) := by
    simp_rw [expI_def]
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    ((continuous_gaussianCharFun w t).mul hexpI_cont).intervalIntegrable a b
  have hsplit_pi : (∫ θ in -Real.pi..Real.pi, f θ) =
      (∫ θ in -Real.pi..-θ₀, f θ) + (∫ θ in -θ₀..θ₀, f θ) + (∫ θ in θ₀..Real.pi, f θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int (-Real.pi) (-θ₀))
        (hf_int (-θ₀) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hf_int (-θ₀) θ₀) (hf_int θ₀ Real.pi),
      add_assoc]
  have hsplit_mid : (∫ θ in -θ₀..θ₀, f θ) =
      (∫ θ in -θ₀..θ₀, (f θ - g θ)) + (∫ θ in -θ₀..θ₀, g θ) := by
    rw [← intervalIntegral.integral_add (hf_int (-θ₀) θ₀ |>.sub (hg_int (-θ₀) θ₀))
      (hg_int (-θ₀) θ₀)]
    exact intervalIntegral.integral_congr fun θ _ ↦ (sub_add_cancel (f θ) (g θ)).symm
  have hsub_eq : ∀ θ : ℝ, f θ - g θ =
      (charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ) := fun _ ↦ (sub_mul _ _ _).symm
  have hinv_f := charFun_fourier_inversion_complex hw t k
  have hinv_g := intervalIntegral_gaussian_charFun_eq hv_pos hθ₀_pos.le (k : ℝ)
  simp only [← gaussianCharFun_def, ← gaussianMainTerm_def] at hinv_g
  set c2pi : ℂ := (1 / (2 * Real.pi) : ℂ)
  set I_central : ℂ := c2pi * ∫ θ in -θ₀..θ₀, (charFun w t θ - gaussianCharFun w t θ) *
      expI (-(k : ℝ) * θ)
  set I_gtail : ℂ := c2pi * ((∫ θ in Ioi θ₀, g θ) + (∫ θ in Iio (-θ₀), g θ))
  set I_ctail : ℂ := c2pi * ((∫ θ in -Real.pi..-θ₀, f θ) + (∫ θ in θ₀..Real.pi, f θ))
  have hdecomp : ((blockDiffDensity w t k - gaussianMainTerm w t k : ℝ) : ℂ) =
      I_central - I_gtail + I_ctail := by
    rw [Complex.ofReal_sub, ← hinv_f]
    change c2pi * (∫ θ in -Real.pi..Real.pi, f θ) - (gaussianMainTerm w t k : ℂ) = _
    rw [hsplit_pi, hsplit_mid, show (∫ θ in -θ₀..θ₀, (f θ - g θ)) =
      ∫ θ in -θ₀..θ₀, (charFun w t θ - gaussianCharFun w t θ) * expI (-(k : ℝ) * θ) from
        intervalIntegral.integral_congr fun θ _ ↦ hsub_eq θ]
    dsimp [I_central, I_gtail, I_ctail]
    linear_combination hinv_g
  have hθ₀_sq : θ₀ ^ 2 = cutoffConst w ^ 2 * (Real.log N / N) := by
    dsimp [θ₀]; rw [cutoffAngle_def, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hN_pos.le)]
  have hθ₀_pow4 : N * θ₀ ^ 4 = cutoffConst w ^ 4 * (Real.log N ^ 2 / N) := by
    calc N * θ₀ ^ 4 = N * (θ₀ ^ 2) ^ 2 := by ring
      _ = N * (cutoffConst w ^ 2 * (Real.log N / N)) ^ 2 := by rw [hθ₀_sq]
      _ = cutoffConst w ^ 4 * (Real.log N ^ 2 / N) := by field_simp [hN_pos.ne']
  have h_central_le : ‖I_central‖ ≤
      (normalApproxConst w Real.pi * cutoffConst w ^ 4 / (4 * Real.pi)) *
        (Real.log N ^ 2 / N) := by
    refine (norm_central_approx_integral_le hw t hθ₀_pos hθ₀_pi k).trans_eq ?_
    change normalApproxConst w Real.pi * N * θ₀ ^ 4 / (4 * Real.pi) = _
    rw [mul_assoc (normalApproxConst w Real.pi) N (θ₀ ^ 4), hθ₀_pow4]
    ring
  have hC_pos := cutoffConst_pos w
  have hm_pos := varLowerConst_pos w
  have hL_pos := charFunDecayConst_pos w
  have hpi_pos := Real.pi_pos
  have hθ₀_ge : cutoffConst w / Real.sqrt N ≤ θ₀ := by
    dsimp [θ₀]; rw [cutoffAngle_def, Real.sqrt_div hlog_pos.le]
    have hs1 : 1 ≤ Real.sqrt (Real.log N) := by simpa using Real.sqrt_le_sqrt hlog_ge1
    calc cutoffConst w / Real.sqrt N = cutoffConst w * (1 / Real.sqrt N) := div_eq_mul_one_div _ _
      _ ≤ cutoffConst w * (Real.sqrt (Real.log N) / Real.sqrt N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs1 (Real.sqrt_nonneg _)) hC_pos.le
  have hN_ge_one : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ N_nat)
  have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN_ge_one
  have hN_theta_ge : cutoffConst w ≤ N * θ₀ := by
    calc cutoffConst w
        ≤ cutoffConst w * Real.sqrt N := le_mul_of_one_le_right hC_pos.le hsqrtN_ge_one
      _ = (Real.sqrt N ^ 2) * (cutoffConst w / Real.sqrt N) := by
          have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          field_simp [hs0]
      _ = N * (cutoffConst w / Real.sqrt N) := by rw [Real.sq_sqrt hN_pos.le]
      _ ≤ N * θ₀ := mul_le_mul_of_nonneg_left hθ₀_ge hN_pos.le
  have hexp_gtail : Real.exp (-(blockVar w t / 2) * θ₀ ^ 2) ≤ 1 / N := by
    have hC2 := two_div_varLowerConst_le_sq_cutoffConst w
    have hprod_ge : 1 ≤ (blockVar w t / 2) * (cutoffConst w ^ 2 / N) := by
      have h1 : varLowerConst w / 2 * cutoffConst w ^ 2 ≥ 1 := by
        have := (div_le_iff₀ hm_pos).mp hC2
        linarith
      calc (1 : ℝ) ≤ (varLowerConst w / 2) * cutoffConst w ^ 2 := h1
        _ = (varLowerConst w * N / 2) * (cutoffConst w ^ 2 / N) := by field_simp [hN_pos.ne']
        _ ≤ (blockVar w t / 2) * (cutoffConst w ^ 2 / N) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have harg : Real.log N ≤ (blockVar w t / 2) * θ₀ ^ 2 := by
      rw [hθ₀_sq]
      calc Real.log N = 1 * Real.log N := (one_mul _).symm
        _ ≤ ((blockVar w t / 2) * (cutoffConst w ^ 2 / N)) * Real.log N :=
            mul_le_mul_of_nonneg_right hprod_ge hlog_pos.le
        _ = (blockVar w t / 2) * (cutoffConst w ^ 2 * (Real.log N / N)) := by ring
    calc Real.exp (-(blockVar w t / 2) * θ₀ ^ 2)
        = Real.exp (-((blockVar w t / 2) * θ₀ ^ 2)) := by ring_nf
      _ ≤ Real.exp (-Real.log N) := Real.exp_le_exp.mpr (neg_le_neg harg)
      _ = (Real.exp (Real.log N))⁻¹ := Real.exp_neg _
      _ = 1 / N := by rw [Real.exp_log hN_pos, one_div]
  have h_gtail_le : ‖I_gtail‖ ≤
      (1 / (Real.pi * cutoffConst w * varLowerConst w)) * (Real.log N ^ 2 / N) := by
    have hdenom_ge : Real.pi * cutoffConst w * varLowerConst w ≤
        Real.pi * blockVar w t * θ₀ := by
      calc Real.pi * cutoffConst w * varLowerConst w
          ≤ Real.pi * (N * θ₀) * varLowerConst w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_theta_ge hpi_pos.le) hm_pos.le
        _ = Real.pi * (varLowerConst w * N) * θ₀ := by ring
        _ ≤ Real.pi * blockVar w t * θ₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_lo hpi_pos.le) hθ₀_pos.le
    have hlog_sq : 1 ≤ Real.log N ^ 2 := by nlinarith
    calc ‖I_gtail‖
        ≤ 1 / (Real.pi * blockVar w t * θ₀) * Real.exp (-(blockVar w t / 2) * θ₀ ^ 2) :=
          norm_gaussian_tail_integral_le hw ht1 hθ₀_pos k
      _ ≤ (1 / (Real.pi * cutoffConst w * varLowerConst w)) * (1 / N) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hdenom_ge) hexp_gtail
            (Real.exp_nonneg _) (by positivity)
      _ ≤ (1 / (Real.pi * cutoffConst w * varLowerConst w)) * (Real.log N ^ 2 / N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_sq hN_pos.le) (by positivity)
  have hexp_ctail : Real.exp (-charFunDecayConst w * N * θ₀ ^ 2) ≤ 1 / N := by
    have hC2 := inv_charFunDecayConst_le_sq_cutoffConst w
    have hLC : 1 ≤ charFunDecayConst w * cutoffConst w ^ 2 := by
      have := (div_le_iff₀ hL_pos).mp hC2
      linarith
    have harg : Real.log N ≤ charFunDecayConst w * N * θ₀ ^ 2 := by
      rw [hθ₀_sq]
      calc Real.log N = 1 * Real.log N := (one_mul _).symm
        _ ≤ (charFunDecayConst w * cutoffConst w ^ 2) * Real.log N :=
            mul_le_mul_of_nonneg_right hLC hlog_pos.le
        _ = charFunDecayConst w * N * (cutoffConst w ^ 2 * (Real.log N / N)) := by
            field_simp [hN_pos.ne']
    calc Real.exp (-charFunDecayConst w * N * θ₀ ^ 2)
        = Real.exp (-(charFunDecayConst w * N * θ₀ ^ 2)) := by ring_nf
      _ ≤ Real.exp (-Real.log N) := Real.exp_le_exp.mpr (neg_le_neg harg)
      _ = (Real.exp (Real.log N))⁻¹ := Real.exp_neg _
      _ = 1 / N := by rw [Real.exp_log hN_pos, one_div]
  have h_ctail_le : ‖I_ctail‖ ≤
      (1 / (2 * Real.pi * charFunDecayConst w * cutoffConst w)) * (Real.log N ^ 2 / N) := by
    have hdenom_ge : 2 * Real.pi * charFunDecayConst w * cutoffConst w ≤
        2 * Real.pi * charFunDecayConst w * N * θ₀ := by
      rw [mul_assoc (2 * Real.pi * charFunDecayConst w) N θ₀]
      exact mul_le_mul_of_nonneg_left hN_theta_ge (by positivity)
    have hlog_sq : 1 ≤ Real.log N ^ 2 := by nlinarith
    calc ‖I_ctail‖
        ≤ 1 / (2 * Real.pi * charFunDecayConst w * N * θ₀) *
            Real.exp (-charFunDecayConst w * N * θ₀ ^ 2) :=
          norm_charFun_tail_integral_le hw hN_len hθ₀_pos hθ₀_pi k
      _ ≤ (1 / (2 * Real.pi * charFunDecayConst w * cutoffConst w)) * (1 / N) :=
          mul_le_mul (one_div_le_one_div_of_le (by positivity) hdenom_ge) hexp_ctail
            (Real.exp_nonneg _) (by positivity)
      _ ≤ (1 / (2 * Real.pi * charFunDecayConst w * cutoffConst w)) * (Real.log N ^ 2 / N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_sq hN_pos.le) (by positivity)
  have hnorm_lhs : |blockDiffDensity w t k - gaussianMainTerm w t k| =
      ‖((blockDiffDensity w t k - gaussianMainTerm w t k : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hdecomp, mainAsymptoticConst_def]
  have htri : ‖I_central - I_gtail + I_ctail‖ ≤ ‖I_central‖ + ‖I_gtail‖ + ‖I_ctail‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- Uniform effective Gaussian bound valid for ALL `t ∈ ℕ` with `2 ≤ N^{01}(t)` and ALL `k ∈ ℤ`. -/
theorem abs_blockDiffDensity_sub_gaussianMainTerm_le_of_two_le {w : List Bool} (hw : 2 ≤ w.length)
    {t : ℕ} (ht : 2 ≤ blockCount [false, true] t) (k : ℤ) :
    |blockDiffDensity w t k - gaussianMainTerm w t k| ≤
      mainGlobalConst w *
        ((Real.log (blockCount [false, true] t)) ^ 2 / (blockCount [false, true] t : ℝ)) := by
  set N_nat := blockCount [false, true] t
  set N : ℝ := (N_nat : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < N_nat)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by dsimp [N]; exact_mod_cast ht)
  have hrat_nn : 0 ≤ Real.log N ^ 2 / N := by positivity
  by_cases hge : mainThreshold w ≤ N_nat
  · exact (abs_blockDiffDensity_sub_gaussianMainTerm_le hw hge k).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hrat_nn)
  · push Not at hge
    have hN_le : N ≤ (mainThreshold w : ℝ) := by dsimp [N]; exact_mod_cast hge.le
    have hd_nonneg := blockDiffDensity_nonneg w t k
    have hd_le1 := blockDiffDensity_le_one w t k
    have hg_nonneg := gaussianMainTerm_nonneg w t k
    have hv_ge : varLowerConst w ≤ blockVar w t := by
      have h1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 1 ≤ N_nat)
      exact (le_mul_of_one_le_right (varLowerConst_pos w).le h1).trans (blockVar_lower_bound hw t)
    have hg_le : gaussianMainTerm w t k ≤ 1 / Real.sqrt (2 * Real.pi * varLowerConst w) := by
      rw [gaussianMainTerm_def]
      have hexp_le : Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hv0 : 0 ≤ 2 * blockVar w t := by linarith [varLowerConst_pos w]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (k : ℝ)]) hv0
      have hsqrt_le : Real.sqrt (2 * Real.pi * varLowerConst w) ≤
          Real.sqrt (2 * Real.pi * blockVar w t) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv_ge (by positivity))
      calc (1 / Real.sqrt (2 * Real.pi * blockVar w t)) *
              Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t))
          ≤ (1 / Real.sqrt (2 * Real.pi * blockVar w t)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 1 / Real.sqrt (2 * Real.pi * blockVar w t) := mul_one _
        _ ≤ 1 / Real.sqrt (2 * Real.pi * varLowerConst w) :=
            one_div_le_one_div_of_le
              (Real.sqrt_pos.mpr (mul_pos (by positivity) (varLowerConst_pos w))) hsqrt_le
    have habs_le : |blockDiffDensity w t k - gaussianMainTerm w t k| ≤
        1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hlog_sq_ge : Real.log 2 ^ 2 ≤ Real.log N ^ 2 := by nlinarith
    have h1_le : 1 ≤ ((mainThreshold w : ℝ) / Real.log 2 ^ 2) * (Real.log N ^ 2 / N) := by
      have hprod : N * Real.log 2 ^ 2 ≤ (mainThreshold w : ℝ) * Real.log N ^ 2 :=
        mul_le_mul hN_le hlog_sq_ge (by positivity)
          (by exact_mod_cast Nat.zero_le (mainThreshold w))
      rw [div_mul_div_comm, one_le_div (mul_pos (by positivity) hN_pos)]
      linarith
    calc |blockDiffDensity w t k - gaussianMainTerm w t k|
        ≤ (1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w)) * 1 := by linarith
      _ ≤ (1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w)) *
            (((mainThreshold w : ℝ) / Real.log 2 ^ 2) * (Real.log N ^ 2 / N)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = ((1 + 1 / Real.sqrt (2 * Real.pi * varLowerConst w)) *
            (mainThreshold w : ℝ) / Real.log 2 ^ 2) * (Real.log N ^ 2 / N) := by ring
      _ ≤ mainGlobalConst w * (Real.log N ^ 2 / N) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrat_nn

/-- **Theorem 1.2 (`\label{thm:main}`, `IsBigO` formulation)**: for every binary word `w` of length
`|w| ≥ 2` and every `k ∈ ℤ`, as `N = N^{01}(t) → ∞` one has
`δ^w_t(k) - (2π v^w_t)^{-1/2} exp(-k^2 / (2 v^w_t)) = O((log N)^2 / N)`. -/
theorem blockDiffDensity_sub_gaussianMainTerm_isBigO {w : List Bool} (hw : 2 ≤ w.length) (k : ℤ) :
    (fun t : ℕ ↦ blockDiffDensity w t k -
        (1 / Real.sqrt (2 * Real.pi * blockVar w t)) *
          Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t)))
      =O[Filter.comap (blockCount [false, true]) Filter.atTop]
      (fun t : ℕ ↦ (Real.log (blockCount [false, true] t)) ^ 2 /
        (blockCount [false, true] t : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (mainGlobalConst w) ?_
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM t ht
  have ht2 : 2 ≤ blockCount [false, true] t := ht ▸ hM
  have hlog2 : 0 ≤ (Real.log (blockCount [false, true] t)) ^ 2 /
      (blockCount [false, true] t : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hlog2, ← gaussianMainTerm_def]
  exact abs_blockDiffDensity_sub_gaussianMainTerm_le_of_two_le hw ht2 k

/-- **Theorem 1.2 for the unmodified difference `N^w(n + t) - N^w(n)`**: for every `w` with
`2 ≤ |w|` and every `k ∈ ℤ`, the asymptotic natural density of `{n : ℕ | N^w(n + t) - N^w(n) = k}`
satisfies the same `O((log N)^2 / N)` Gaussian asymptotic as `N = N^{01}(t) → ∞`. -/
theorem rawBlockDiffSet_density_sub_gaussianMainTerm_isBigO {w : List Bool} (hw : 2 ≤ w.length)
    (k : ℤ) :
    (fun t : ℕ ↦ setAsymptoticDensity
          {n : ℕ | (blockCount w (n + t) : ℤ) - blockCount w n = k} -
        (1 / Real.sqrt (2 * Real.pi * blockVar w t)) *
          Real.exp (-(k : ℝ) ^ 2 / (2 * blockVar w t)))
      =O[Filter.comap (blockCount [false, true]) Filter.atTop]
      (fun t : ℕ ↦ (Real.log (blockCount [false, true] t)) ^ 2 /
        (blockCount [false, true] t : ℝ)) := by
  have heq : ∀ t : ℕ,
      setAsymptoticDensity {n : ℕ | (blockCount w (n + t) : ℤ) - blockCount w n = k} =
        blockDiffDensity w t k := fun t ↦
    (hasAsymptoticDensity_rawBlockDiffSet hw t k).setAsymptoticDensity_eq
  simp_rw [heq]
  exact blockDiffDensity_sub_gaussianMainTerm_isBigO hw k

/-! ### 4. Intended-domain non-vacuity and main-term dominance (`\eqref{eq:small_error}`) -/

private def alternatingShift : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * alternatingShift m + 1

private lemma blockCount_zero_one_alternatingShift :
    ∀ m : ℕ, blockCount [false, true] (alternatingShift m) = m
  | 0 => blockCount_zero_one_zero
  | m + 1 => by
      rw [alternatingShift, blockCount_zero_one_four_mul_add_one,
        blockCount_zero_one_alternatingShift m]

/-- Surjectivity of `N^{01} = blockCount [false, true]` onto `ℕ`: for every `m : ℕ`, there exists
an explicit shift `t : ℕ` whose binary expansion has exactly `m` maximal blocks of `1`s. -/
theorem exists_shift_blockCount_zero_one_eq (m : ℕ) :
    ∃ t : ℕ, blockCount [false, true] t = m :=
  ⟨alternatingShift m, blockCount_zero_one_alternatingShift m⟩

/-- Non-triviality (`Filter.NeBot`) of the asymptotic regime `N^{01}(t) → ∞` in Theorem 1.2. -/
theorem neBot_comap_blockCount_zero_one :
    Filter.NeBot (Filter.comap (blockCount [false, true]) (Filter.atTop : Filter ℕ)) :=
  Filter.comap_neBot fun S hS ↦ by
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hS
    obtain ⟨t, ht⟩ := exists_shift_blockCount_zero_one_eq M
    exact ⟨t, hM _ ht.ge⟩

/-- Intended-domain inhabitation for the effective threshold of Theorem 1.2: for every word `w`
with `2 ≤ |w|`, there exists `t : ℕ` satisfying `mainThreshold w ≤ blockCount [false, true] t`
and `0 < blockVar w t`. -/
theorem exists_shift_ge_mainThreshold {w : List Bool} (hw : 2 ≤ w.length) :
    ∃ t : ℕ, mainThreshold w ≤ blockCount [false, true] t ∧ 0 < blockVar w t := by
  obtain ⟨t, ht⟩ := exists_shift_blockCount_zero_one_eq (mainThreshold w)
  have h5 : 5 ≤ blockCount [false, true] t := by
    rw [ht]
    have : w.length + 3 ≤ mainThreshold w := le_max_left _ _
    omega
  have ht1 : 1 ≤ t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp at h5
    · omega
  exact ⟨t, ht.ge, blockVar_pos hw ht1⟩

/-- **Remark after Theorem 1.2 (`\eqref{eq:small_error}`, lines 199–206)**: for
`C ∈ (0, √m(w))` and any `t` with `1 ≤ t` such that `k₀ ≤ C √(N log N)` (`N = N^{01}(t)`), every
`k ∈ [-k₀, k₀]` satisfies
`gaussianMainTerm w t k ≥ (2π M(w) N)^{-1/2} exp(-C^2 N log N / (2 m(w) N))`
`= (2π M(w))^{-1/2} N^{-(m(w) + C^2) / (2 m(w))}`, with exponent `-(m(w) + C^2)/(2 m(w)) > -1`. -/
theorem gaussianMainTerm_ge_rpow {w : List Bool} (hw : 2 ≤ w.length) {C k₀ : ℝ} (hC0 : 0 < C)
    (hCm : C < Real.sqrt (varLowerConst w)) (hk₀ : 0 ≤ k₀) {t : ℕ} (ht : 1 ≤ t)
    (hN_large : k₀ ≤ C * Real.sqrt ((blockCount [false, true] t : ℝ) *
      Real.log (blockCount [false, true] t)))
    {k : ℤ} (hk : (k : ℝ) ∈ Set.Icc (-k₀) k₀) :
    -(1 : ℝ) < -(varLowerConst w + C ^ 2) / (2 * varLowerConst w) ∧
      (1 / Real.sqrt (2 * Real.pi * varUpperConst w)) *
          (blockCount [false, true] t : ℝ) ^
            (-(varLowerConst w + C ^ 2) / (2 * varLowerConst w)) ≤
        gaussianMainTerm w t k := by
  set m := varLowerConst w
  set M := varUpperConst w
  set N : ℝ := (blockCount [false, true] t : ℝ)
  have hm_pos : 0 < m := varLowerConst_pos w
  have hm_lt_M : m < M := varLowerConst_lt_varUpperConst hw
  have hM_pos : 0 < M := hm_pos.trans hm_lt_M
  have hC2_lt : C ^ 2 < m := by
    calc C ^ 2 < (Real.sqrt m) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg m]) hCm
      _ = m := Real.sq_sqrt hm_pos.le
  have hexp_gt : -(1 : ℝ) < -(m + C ^ 2) / (2 * m) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨hexp_gt, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast blockCount_zero_one_pos ht
  have hN_pos : 0 < N := by linarith
  have hv_lo : m * N ≤ blockVar w t := blockVar_lower_bound hw t
  have hv_hi : blockVar w t ≤ M * N := blockVar_upper_bound hw t
  have hv_pos : 0 < blockVar w t := blockVar_pos hw ht
  have hk_abs : |(k : ℝ)| ≤ k₀ := abs_le.mpr hk
  have hsq_nonneg : 0 ≤ N * Real.log N := mul_nonneg hN_pos.le (Real.log_nonneg hN1)
  have hk_sq : (k : ℝ) ^ 2 ≤ C ^ 2 * N * Real.log N := by
    calc (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ k₀ ^ 2 := sq_le_sq' (by linarith [abs_nonneg (k : ℝ)]) hk_abs
      _ ≤ (C * Real.sqrt (N * Real.log N)) ^ 2 := sq_le_sq' (by linarith) hN_large
      _ = C ^ 2 * (N * Real.log N) := by rw [mul_pow, Real.sq_sqrt hsq_nonneg]
      _ = C ^ 2 * N * Real.log N := by ring
  have hexp_le : -(C ^ 2 * N * Real.log N) / (2 * m * N) ≤ -(k : ℝ) ^ 2 / (2 * blockVar w t) := by
    have h1 : (k : ℝ) ^ 2 / (2 * blockVar w t) ≤ (k : ℝ) ^ 2 / (2 * (m * N)) := by
      rcases eq_or_lt_of_le (sq_nonneg (k : ℝ)) with hk0_sq | hk_pos
      · simp [← hk0_sq]
      · exact div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)
    have h2 : (k : ℝ) ^ 2 / (2 * (m * N)) ≤ (C ^ 2 * N * Real.log N) / (2 * m * N) := by
      rw [show 2 * (m * N) = 2 * m * N by ring]
      exact div_le_div_of_nonneg_right hk_sq (by positivity)
    rw [neg_div, neg_div]
    exact neg_le_neg (h1.trans h2)
  have hpref_le : 1 / Real.sqrt (2 * Real.pi * M * N) ≤
      1 / Real.sqrt (2 * Real.pi * blockVar w t) := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
    have hpi := Real.pi_pos
    nlinarith
  have hmid : (1 / Real.sqrt (2 * Real.pi * M * N)) *
        Real.exp (-(C ^ 2 * N * Real.log N) / (2 * m * N)) ≤
      gaussianMainTerm w t k := by
    rw [gaussianMainTerm_def]
    exact mul_le_mul hpref_le (Real.exp_le_exp.mpr hexp_le) (Real.exp_nonneg _) (by positivity)
  refine le_trans (le_of_eq ?_) hmid
  have hrpow : N ^ (-(m + C ^ 2) / (2 * m)) =
      (1 / Real.sqrt N) * Real.exp (-(C ^ 2 * N * Real.log N) / (2 * m * N)) := by
    rw [Real.rpow_def_of_pos hN_pos, Real.sqrt_eq_rpow, one_div,
      ← Real.rpow_neg hN_pos.le, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
    congr 1
    field_simp [hm_pos.ne', hN_pos.ne']
    ring
  rw [hrpow, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * M)]
  have hs1 : Real.sqrt (2 * Real.pi * M) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  field_simp [hs1, hs2]

/-- Asymptotic dominance of the Gaussian main-term lower bound over the `O((log N)^2 / N)` error
term (`Block_counting.tex`, line 205): `(log N)^2 / N = o(N^{-(m + C^2)/(2m)})` as `N → ∞` whenever
`0 < C < √m(w)`. -/
theorem error_isLittleO_gaussianMainTerm_lowerBound {w : List Bool} (hw : 2 ≤ w.length) {C : ℝ}
    (hC0 : 0 < C) (hCm : C < Real.sqrt (varLowerConst w)) :
    (fun N : ℕ ↦ (Real.log N) ^ 2 / (N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (1 / Real.sqrt (2 * Real.pi * varUpperConst w)) *
        (N : ℝ) ^ (-(varLowerConst w + C ^ 2) / (2 * varLowerConst w))) := by
  set m := varLowerConst w
  set M := varUpperConst w
  have hm_pos : 0 < m := varLowerConst_pos w
  have hM_pos : 0 < M := hm_pos.trans (varLowerConst_lt_varUpperConst hw)
  have hC2_lt : C ^ 2 < m := by
    calc C ^ 2 < (Real.sqrt m) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg m]) hCm
      _ = m := Real.sq_sqrt hm_pos.le
  set α : ℝ := -(m + C ^ 2) / (2 * m)
  have hα_gt : -(1 : ℝ) < α := by
    dsimp [α]; rw [lt_div_iff₀ (by positivity)]; linarith
  set ε : ℝ := (α + 1) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hlog_little : (fun x : ℝ ↦ Real.log x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ ε) :=
    isLittleO_log_rpow_atTop hε_pos
  have hsq_little : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[Filter.atTop] (fun x : ℝ ↦ (x ^ ε) ^ 2) := by
    simpa [sq] using hlog_little.mul hlog_little
  have hreal : (fun x : ℝ ↦ (Real.log x) ^ 2 / x) =o[Filter.atTop] (fun x : ℝ ↦ x ^ α) := by
    refine (hsq_little.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ ↦ x⁻¹) Filter.atTop)).congr'
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_natCast (x ^ ε) 2, ← Real.rpow_mul hx.le, ← Real.rpow_neg_one x,
      ← Real.rpow_add hx]
    congr 1
    dsimp [ε]
    ring
  have hnat : (fun N : ℕ ↦ (Real.log N) ^ 2 / (N : ℝ)) =o[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ α) :=
    hreal.comp_tendsto tendsto_natCast_atTop_atTop
  have hc_ne : (1 / Real.sqrt (2 * Real.pi * M) : ℝ) ≠ 0 := by positivity
  exact hnat.const_mul_right hc_ne

end Papers.arxiv_2412_15851
