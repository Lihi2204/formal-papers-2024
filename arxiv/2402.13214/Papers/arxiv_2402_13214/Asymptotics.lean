module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. May, "Application of the
   Inclusion-Exclusion Principle to Prime Number Subsequences", arXiv:2402.13214 (v1),
   https://arxiv.org/abs/2402.13214, DOI: https://doi.org/10.29020/nybg.ejpam.v17i1.4979.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ProgressionTwinSieve
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2402_13214.Superprimes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Asymptotic Bounds and Reciprocal Series for $\mathbb{P}'$, $\mathbb{P}''$, and $\mathbb{P}_2$

This module formalizes Sections 5, 6, 7, and 8 of Michael P. May, *Application of the
Inclusion-Exclusion Principle to Prime Number Subsequences* (`arXiv:2402.13214v1`) under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2402.13214».primeSubseq2Counting_le_primeCounting_div_log`: for large $n$,
  $\pi''(n) \le \pi(\lfloor 2 n / \log n \rfloor)$.
- `Papers.«arxiv-2402.13214».exists_primeSubseq2Counting_lt`: Section 5 upper bound (Eq. 15) on
  $\pi''(\lfloor x \rfloor)$.
- `Papers.«arxiv-2402.13214».summable_one_div_primeSubseq2`: convergence of
  $\sum_{p'' \in \mathbb{P}''} 1 / p''$.
- `Papers.«arxiv-2402.13214».exists_primeSubseq1Counting_lt`: Section 6 upper bound (Eq. 17) on
  $\pi'(\lfloor x \rfloor)$.
- `Papers.«arxiv-2402.13214».not_summable_one_div_primeSubseq1`: divergence of
  $\sum_{p' \in \mathbb{P}'} 1 / p'$ deduced from $\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$
  and Euler's theorem on the divergence of $\sum_{p \in \mathbb{P}} 1 / p$.
- `Papers.«arxiv-2402.13214».exists_twinPrimeMemberCount_lt`: Section 7 upper bound (Eq. 20) on
  $\pi_2(\lfloor x \rfloor)$ via Selberg's sieve upper bound.
- `Papers.«arxiv-2402.13214».summable_one_div_twinPrimeMemberSet`: Brun's theorem on the
  convergence of $\sum_{p_2 \in \mathbb{P}_2} 1 / p_2$.
- `Papers.arxiv_2402_13214.primeSubseq2_upper_bound_lt_twinPrime_upper_bound`: strict comparison
  between the asymptotic upper-bound expressions in Eq. (15) and Eq. (20) for $x > e$.
- `Papers.arxiv_2402_13214.sum_one_div_primeSubseq2_le_100`,
  `Papers.arxiv_2402_13214.sum_one_div_twinPrimeMemberSet_le_100`,
  `Papers.arxiv_2402_13214.sum_one_div_primeSubseq2_lt_twinPrimeMemberSet_le_100`: exact
  reciprocal-sum evaluations and strict comparison at $x = 100$ (Table 3, row `1E02`).

## Source correspondence

- `EJPAM_4979.tex` (`arXiv:2402.13214v1`):
  - Section 5 (`lines 505–510`): Eq. (15) and convergence of $\sum_{p'' \in \mathbb{P}''} 1/p''$.
  - Section 6 (`lines 553–564`): Eq. (17) and divergence of $\sum_{p' \in \mathbb{P}'} 1/p'$.
  - Section 7 (`lines 623–628`): Eq. (20), Brun's theorem, and comparison of Eq. (15) with
    Eq. (20).
  - Section 8 (`lines 629–670`): Table 3 reciprocal-sum comparison and small-prime checks.
-/

public section

open Filter Finset Set

namespace Papers.arxiv_2402_13214

/-! ### 1. Logarithmic Growth and Dyadic Reciprocal Summability Helpers -/

/-- Numerical Chebyshev constant bound `Real.log 4 + 1 / 2 < 2`. -/
private lemma log_four_add_half_lt_two : Real.log 4 + 1 / 2 < 2 := by
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq1 : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have hpow : (16 : ℝ) < Real.exp 1 ^ 3 := by nlinarith
  have hexp3 : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  have hlog4 : Real.log 4 < 3 / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp3
  linarith

/-- Monotonicity of `t ↦ t / Real.log t` on `[Real.exp 1, ∞)`. -/
private lemma div_log_mono_of_exp_le {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga_ge1 : 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha_pos).mpr ha
  have hloga_pos : 0 < Real.log a := by linarith
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hloga_pos (Real.log_le_log ha_pos hab)
  have hlog_ba : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog_ba
  have h1 : a * Real.log b - a * Real.log a ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hlog_ba ha_pos.le
    have hdiv : a * (b / a - 1) = b - a := by
      field_simp [ha_pos.ne']
    linarith
  have h2 : b - a ≤ (b - a) * Real.log a :=
    le_mul_of_one_le_right (sub_nonneg.mpr hab) hloga_ge1
  have hcross : a * Real.log b ≤ b * Real.log a := by linarith
  exact (div_le_div_iff₀ hloga_pos hlogb_pos).mpr hcross

/-- Eventually `2 ≤ Real.log (Real.log x)` as `x → ∞`. -/
private lemma eventually_log_log_ge_two :
    ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (Real.log x) := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 2))] with x hx
  have hexp2_pos : 0 < Real.exp (Real.exp 2) := Real.exp_pos _
  have hx_pos : 0 < x := lt_of_lt_of_le hexp2_pos hx
  have hlog1 : Real.exp 2 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlog1_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 2) hlog1
  exact (Real.le_log_iff_exp_le hlog1_pos).mpr hlog1

/-- Eventually `Real.log (Real.log x) ≤ Real.log x / 2` as `x → ∞`. -/
private lemma eventually_log_log_le_half_log :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ Real.log x / 2 := by
  filter_upwards [eventually_ge_atTop (Real.exp 16)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 16) hx
  have hlog_ge : 16 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  set u := Real.log x
  have hu_pos : 0 < u := by linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_ge : 4 ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hu_pos.le] at hlog_sqrt
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
  nlinarith

/-- Eventually `Real.log x / 2 ≤ Real.log (x / Real.log x)` as `x → ∞`. -/
private lemma eventually_log_div_log_ge_half_log :
    ∀ᶠ x : ℝ in atTop, Real.log x / 2 ≤ Real.log (x / Real.log x) := by
  filter_upwards [eventually_gt_atTop (Real.exp 1), eventually_log_log_le_half_log] with x hx hll
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hx_gt1 : 1 < x := by linarith [Real.exp_one_gt_d9]
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
  rw [Real.log_div hx_pos.ne' hlog_pos.ne']
  linarith

/-- Dyadic block bound: for `1 ≤ m`, the sum of `Set.indicator S (1 / n)` over `[2^m, 2^(m+1))`
is at most `(((Finset.Icc 1 (2 ^ (m + 1))).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ m`. -/
private lemma sum_Ico_two_pow_le_of_filter_card
    (S : Set ℕ) [DecidablePred (· ∈ S)] (m : ℕ) :
    (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), Set.indicator S (fun k : ℕ ↦ (1 : ℝ) / k) n) ≤
      (((Finset.Icc 1 (2 ^ (m + 1))).filter (· ∈ S)).card : ℝ) / (2 : ℝ) ^ m := by
  have hrew :
      (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), Set.indicator S (fun k : ℕ ↦ (1 : ℝ) / k) n) =
        ∑ n ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ S), (1 : ℝ) / n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n ∈ S <;> simp [hn]
  rw [hrew]
  have hterm :
      (∑ n ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ S), (1 : ℝ) / n) ≤
        ∑ _n ∈ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ S), (1 : ℝ) / (2 : ℝ) ^ m := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_ge : 2 ^ m ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hn_ge_real : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hn_ge
    exact one_div_le_one_div_of_le hpow_pos hn_ge_real
  refine hterm.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
  have h1_le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact ⟨⟨by omega, by omega⟩, hn.2⟩

/-- General summability criterion: if every element of `S` is `≥ 2` and a counting function `cnt`
majorizes `((Finset.Icc 1 M).filter (· ∈ S)).card` with `(cnt ⌊x⌋₊ : ℝ) ≤ K * x / (Real.log x) ^ 2`
for large `x`, then `Set.indicator S (fun n : ℕ ↦ (1 : ℝ) / n)` is summable. -/
private lemma summable_one_div_indicator_of_count_le_div_log_sq
    {S : Set ℕ} [DecidablePred (· ∈ S)] (cnt : ℕ → ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n)
    (hcnt_ge : ∀ M : ℕ, ((Finset.Icc 1 M).filter (· ∈ S)).card ≤ cnt M)
    (hbound : ∃ K > 0, ∀ᶠ x : ℝ in atTop,
      (cnt ⌊x⌋₊ : ℝ) ≤ K * x / (Real.log x) ^ 2) :
    Summable (Set.indicator S (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  obtain ⟨K, hK_pos, hev⟩ := hbound
  rw [eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  set m₀ : ℕ := max 2 (⌊X₀⌋₊ + 1)
  have hpser : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  set C_blk : ℝ := 2 * K / (Real.log 2) ^ 2
  have hC_blk_nonneg : 0 ≤ C_blk := by positivity
  set B : ℝ :=
    (∑ m ∈ Finset.Ico 1 m₀, (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m) +
    C_blk * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)
  refine summable_of_sum_range_le
    (fun n ↦ Set.indicator_nonneg (fun k _ ↦ by positivity) n)
    fun N ↦ (?_ : (∑ n ∈ Finset.range N, Set.indicator S (fun k : ℕ ↦ (1 : ℝ) / k) n) ≤ B)
  let f : ℕ → ℝ := Set.indicator S (fun k : ℕ ↦ (1 : ℝ) / k)
  change ∑ n ∈ Finset.range N, f n ≤ B
  have hf0 : f 0 = 0 := Set.indicator_of_notMem (fun h ↦ by have := hS 0 h; omega) _
  have hf1 : f 1 = 0 := Set.indicator_of_notMem (fun h ↦ by have := hS 1 h; omega) _
  have hN_le : N ≤ 2 ^ (N + 1) :=
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ N))).le
  have hsplit_head :
      (∑ n ∈ Finset.range N, f n) ≤ ∑ n ∈ Finset.Ico 2 (2 ^ (N + 1)), f n := by
    have hsub : Finset.range N ⊆ insert 0 (insert 1 (Finset.Ico 2 (2 ^ (N + 1)))) := by
      intro n hn
      rw [Finset.mem_range] at hn
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    calc ∑ n ∈ Finset.range N, f n
      _ ≤ ∑ n ∈ insert 0 (insert 1 (Finset.Ico 2 (2 ^ (N + 1)))), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            Set.indicator_nonneg (fun k _ ↦ by positivity) n
      _ = ∑ n ∈ Finset.Ico 2 (2 ^ (N + 1)), f n := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), hf0, hf1, zero_add,
            zero_add]
  have hdyadic :
      (∑ n ∈ Finset.Ico 2 (2 ^ (N + 1)), f n) =
        ∑ m ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n := by
    have hind : ∀ M : ℕ, 1 ≤ M →
        (∑ n ∈ Finset.Ico 2 (2 ^ M), f n) =
          ∑ m ∈ Finset.Ico 1 M, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIco_k : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
          ext i
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hIco_pow :
            Finset.Ico 2 (2 ^ (k + 1)) =
              Finset.Ico 2 (2 ^ k) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
          ext n
          simp only [Finset.mem_Ico, Finset.mem_union]
          have h2le : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        rw [hIco_k, Finset.sum_insert (by simp), hIco_pow,
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 2 (2 ^ k) (2 ^ (k + 1))),
          ih, add_comm]
    exact hind (N + 1) (by omega)
  have hblock_le : ∀ m : ℕ,
      (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n) ≤
        (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m := by
    intro m
    refine (sum_Ico_two_pow_le_of_filter_card S m).trans ?_
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcnt_ge (2 ^ (m + 1)))) (by positivity)
  have hstep1 :
      (∑ m ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n) ≤
        ∑ m ∈ Finset.Ico 1 (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m := by
    calc ∑ m ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n
      _ ≤ ∑ m ∈ Finset.Ico 1 (N + 1), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m :=
          Finset.sum_le_sum fun m _ ↦ hblock_le m
      _ ≤ ∑ m ∈ Finset.Ico 1 (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.le_max_right m₀ (N + 1)))
            fun _ _ _ ↦ by positivity
  have hsplit_m₀ :
      (∑ m ∈ Finset.Ico 1 (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m) =
        (∑ m ∈ Finset.Ico 1 m₀, (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m) +
        (∑ m ∈ Finset.Ico m₀ (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m) := by
    have hm₀1 : 1 ≤ m₀ := le_trans (by omega) (Nat.le_max_left 2 _)
    exact (Finset.sum_Ico_consecutive _ hm₀1 (Nat.le_max_left m₀ (N + 1))).symm
  have htail_le :
      (∑ m ∈ Finset.Ico m₀ (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m) ≤
        C_blk * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) := by
    have hterm_tail : ∀ m ∈ Finset.Ico m₀ (max m₀ (N + 1)),
        (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m ≤ C_blk * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      intro m hm
      have hm_ge : m₀ ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2 : 2 ≤ m := le_trans (Nat.le_max_left 2 _) hm_ge
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hX₀_le : X₀ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        have hfl : ⌊X₀⌋₊ + 1 ≤ m := le_trans (Nat.le_max_right 2 _) hm_ge
        have h1 : X₀ < (⌊X₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X₀
        have h2 : ((⌊X₀⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hfl
        have h3 : (m : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.lt_two_pow_self.le.trans
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)))
        push_cast at h2
        linarith
      have hcnt_bound := hX₀ ((2 ^ (m + 1) : ℕ) : ℝ) hX₀_le
      rw [Nat.floor_natCast] at hcnt_bound
      have hlog_eq : Real.log ((2 ^ (m + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hm_le_m1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hden_ge : ((m : ℝ) * Real.log 2) ^ 2 ≤
          (Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) ^ 2 := by
        rw [hlog_eq]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right hm_le_m1 hlog2_pos.le) 2
      have hpow_split : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      rw [hpow_split] at hden_ge
      calc (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m
        _ ≤ (K * ((2 ^ (m + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (m + 1) : ℕ) : ℝ)) ^ 2) /
              (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_right hcnt_bound (by positivity)
        _ ≤ (K * (2 * (2 : ℝ) ^ m) / ((m : ℝ) * Real.log 2) ^ 2) / (2 : ℝ) ^ m := by
            rw [hpow_split]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = C_blk * ((1 : ℝ) / (m : ℝ) ^ 2) := by
            dsimp only [C_blk]
            have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
            have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
            have hl_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
            field_simp [h2m, hm_ne, hl_ne]
    calc ∑ m ∈ Finset.Ico m₀ (max m₀ (N + 1)), (cnt (2 ^ (m + 1)) : ℝ) / (2 : ℝ) ^ m
      _ ≤ ∑ m ∈ Finset.Ico m₀ (max m₀ (N + 1)), C_blk * ((1 : ℝ) / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_tail
      _ = C_blk * ∑ m ∈ Finset.Ico m₀ (max m₀ (N + 1)), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ C_blk * ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hpser.sum_le_tsum _ (fun _ _ ↦ by positivity)) hC_blk_nonneg
  linarith

/-! ### 2. Section 5: Upper Bound on $\pi''(x)$ (Eq. 15) and Convergence of $\sum 1 / p''$ -/

/-- Section 5 index bound: for sufficiently large $n$, every $p \in \mathbb{P}''$ with $p \le n$
has prime index $k = \pi(p) \le \lfloor 2 n / \log n \rfloor$, so
$\pi''(n) \le \pi(\lfloor 2 n / \log n \rfloor)$. -/
theorem primeSubseq2Counting_le_primeCounting_div_log :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      primeSubseq2Counting n ≤ Nat.primeCounting ⌊2 * (n : ℝ) / Real.log n⌋₊ := by
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  rw [eventually_atTop] at hcheb
  obtain ⟨X₁, hX₁⟩ := hcheb
  set K₀ : ℕ := max 16 (⌊X₁⌋₊ + 1)
  have hlog_sub_le : ∀ n : ℕ, 16 ≤ n → Real.log n ≤ 2 * Real.sqrt n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    rw [Real.log_sqrt hn_pos.le] at h1
    linarith
  refine ⟨max K₀ (K₀ ^ 2), fun n hn ↦ ?_⟩
  classical
  have hn_ge_K₀ : K₀ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn_ge_K₀sq : K₀ ^ 2 ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hn16 : 16 ≤ n := le_trans (Nat.le_max_left 16 _) hn_ge_K₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hK₀_le_ratio : (K₀ : ℝ) ≤ 2 * (n : ℝ) / Real.log n := by
    have hsqrt_ge : (K₀ : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (K₀ : ℝ))]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hn_ge_K₀sq)
    have hlog_le := hlog_sub_le n hn16
    have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le
      (by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 16) (Nat.le_max_left 16 _))) hsqrt_ge
    have hmul : (K₀ : ℝ) * Real.log n ≤ 2 * (n : ℝ) := by
      calc (K₀ : ℝ) * Real.log n
        _ ≤ Real.sqrt n * (2 * Real.sqrt n) :=
            mul_le_mul hsqrt_ge hlog_le hlogn_pos.le (by positivity)
        _ = 2 * (Real.sqrt n ^ 2) := by ring
        _ = 2 * (n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    exact (le_div_iff₀ hlogn_pos).mpr hmul
  rw [primeSubseq2Counting_eq_card, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card_of_injOn Nat.primeCounting ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_Icc, mem_ofPred_eq] at hp
    rcases hp with ⟨⟨_, hpn⟩, hp_sub2⟩
    have hp_prime : p.Prime := prime_of_mem_primeSubseq2 hp_sub2
    have hcnt_prime : (Nat.primeCounting p).Prime := by
      rw [primeSubseq2_eq_image_primeSubseq1, Set.mem_image] at hp_sub2
      rcases hp_sub2 with ⟨k, hk_sub1, rfl⟩
      have hk1 : 1 ≤ k := (prime_of_mem_primeSubseq1 hk_sub1).one_le
      rw [primeCounting_nthPrimeOne hk1]
      exact prime_of_mem_primeSubseq1 hk_sub1
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hcnt_prime⟩
    by_cases hp_small : p ≤ K₀
    · have hpi_le_p : Nat.primeCounting p ≤ p := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        have hsub : Nat.primesLE p ⊆ Finset.Icc 1 p := fun q hq ↦
          Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.one_le, (Nat.mem_primesLE.mp hq).1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      calc (Nat.primeCounting p : ℝ)
        _ ≤ (p : ℝ) := by exact_mod_cast hpi_le_p
        _ ≤ (K₀ : ℝ) := by exact_mod_cast hp_small
        _ ≤ 2 * (n : ℝ) / Real.log n := hK₀_le_ratio
    · push Not at hp_small
      have hX₁_le_p : X₁ ≤ (p : ℝ) := by
        have hfl : ⌊X₁⌋₊ + 1 ≤ p := le_trans (Nat.le_max_right 16 _) hp_small.le
        have h1 : X₁ < (⌊X₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X₁
        have h2 : ((⌊X₁⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hfl
        push_cast at h2
        linarith
      have hcheb_p := hX₁ (p : ℝ) hX₁_le_p
      rw [Nat.floor_natCast] at hcheb_p
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
      have hconst_lt : Real.log 4 + 1 / 2 ≤ 2 := log_four_add_half_lt_two.le
      have hexp_le_p : Real.exp 1 ≤ (p : ℝ) := by
        have hp16 : 16 ≤ p := le_trans (Nat.le_max_left 16 _) hp_small.le
        have hp16_real : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
        linarith [Real.exp_one_lt_three]
      calc (Nat.primeCounting p : ℝ)
        _ ≤ (Real.log 4 + 1 / 2) * (p : ℝ) / Real.log p := hcheb_p
        _ ≤ 2 * ((p : ℝ) / Real.log p) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hconst_lt (div_nonneg hp_pos.le hlogp_pos.le)
        _ ≤ 2 * ((n : ℝ) / Real.log n) :=
            mul_le_mul_of_nonneg_left
              (div_log_mono_of_exp_le hexp_le_p (by exact_mod_cast hpn)) (by norm_num)
        _ = 2 * (n : ℝ) / Real.log n := by ring
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, mem_ofPred_eq] at hp hq
    have hp_prime : p.Prime := prime_of_mem_primeSubseq2 hp.2
    have hq_prime : q.Prime := prime_of_mem_primeSubseq2 hq.2
    rw [← nthPrimeOne_primeCounting hp_prime, ← nthPrimeOne_primeCounting hq_prime, hpq]

/-- Auxiliary $O(x / (\log x)^2)$ upper bound on $\pi''(\lfloor x \rfloor)$ for large $x$. -/
private lemma exists_primeSubseq2Counting_le_div_log_sq :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      (primeSubseq2Counting ⌊x⌋₊ : ℝ) ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := primeSubseq2Counting_le_primeCounting_div_log
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  rw [eventually_atTop] at hcheb
  obtain ⟨X₁, hX₁⟩ := hcheb
  refine ⟨16, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (max (max 16 (N₀ : ℝ)) (Real.exp (2 * max 1 X₁))),
    eventually_log_div_log_ge_half_log] with x hx hlog_div
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_left 16 _) (le_max_left _ _)) hx
  have hxN₀ : (N₀ : ℝ) ≤ x := le_trans (le_trans (le_max_right 16 _) (le_max_left _ _)) hx
  have hx_exp : Real.exp (2 * max 1 X₁) ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hn_ge_N₀ : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hxN₀
  have hn_le_x : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hn_gt_half_x : x / 2 < (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  have hlogn_le_logx : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
  have hlogn_ge_half : Real.log x / 2 ≤ Real.log ⌊x⌋₊ := by
    have hsqrt_le : Real.sqrt x ≤ (⌊x⌋₊ : ℝ) := by
      have h1 : Real.sqrt x ≤ x / 2 := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
        nlinarith [Real.sqrt_nonneg x]
      linarith
    calc Real.log x / 2
      _ = Real.log (Real.sqrt x) := (Real.log_sqrt hx_pos.le).symm
      _ ≤ Real.log ⌊x⌋₊ := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hsqrt_le
  have hlogn_pos : 0 < Real.log ⌊x⌋₊ := by linarith
  set y : ℝ := 2 * (⌊x⌋₊ : ℝ) / Real.log ⌊x⌋₊
  have hy_pos : 0 < y := div_pos (by positivity) hlogn_pos
  have hy_ge : x / Real.log x ≤ y := by
    dsimp only [y]
    rw [div_le_div_iff₀ hlogx_pos hlogn_pos]
    nlinarith
  have hlogy_ge : Real.log x / 2 ≤ Real.log y :=
    hlog_div.trans (Real.log_le_log (div_pos hx_pos hlogx_pos) hy_ge)
  have hlogy_pos : 0 < Real.log y := by linarith
  have hy_ge_X₁ : X₁ ≤ y := by
    have hlogx_ge : 2 * max 1 X₁ ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_exp
    have hlogy_ge1 : 1 ≤ Real.log y := by
      have : 1 ≤ max 1 X₁ := le_max_left 1 X₁
      linarith
    have hlogy_le_y : Real.log y ≤ y :=
      (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
    have : X₁ ≤ max 1 X₁ := le_max_right 1 X₁
    linarith
  have hstep1 : (primeSubseq2Counting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) :=
    Nat.cast_le.mpr (hN₀ ⌊x⌋₊ hn_ge_N₀)
  have hstep2 : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 2 * y / Real.log y := by
    calc (Nat.primeCounting ⌊y⌋₊ : ℝ)
      _ ≤ (Real.log 4 + 1 / 2) * y / Real.log y := hX₁ y hy_ge_X₁
      _ ≤ 2 * y / Real.log y := by
          refine div_le_div_of_nonneg_right ?_ hlogy_pos.le
          exact mul_le_mul_of_nonneg_right log_four_add_half_lt_two.le hy_pos.le
  have hy_le : y ≤ 4 * x / Real.log x := by
    dsimp only [y]
    rw [div_le_div_iff₀ hlogn_pos hlogx_pos]
    nlinarith
  calc (primeSubseq2Counting ⌊x⌋₊ : ℝ)
    _ ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := hstep1
    _ ≤ 2 * y / Real.log y := hstep2
    _ ≤ 2 * (4 * x / Real.log x) / (Real.log x / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hy_le (by norm_num)) (by linarith) hlogy_ge
    _ = 16 * x / (Real.log x) ^ 2 := by
        have hl : Real.log x ≠ 0 := hlogx_pos.ne'
        field_simp [hl]
        norm_num

/-- Section 5 upper bound on $\pi''(x)$ (Eq. 15): there exists $C > 0$ such that for all
sufficiently large $x$,
$\pi''(\lfloor x \rfloor) <
  C \cdot x \cdot \frac{(\ln \ln x)^2}{(\ln x)^2 + \ln \ln x \cdot \ln x}$. -/
theorem exists_primeSubseq2Counting_lt :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      (primeSubseq2Counting ⌊x⌋₊ : ℝ) <
        C * x * ((Real.log (Real.log x)) ^ 2 /
          ((Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x)) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_primeSubseq2Counting_le_div_log_sq
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [hK, eventually_gt_atTop (Real.exp 1), eventually_log_log_ge_two,
    eventually_log_log_le_half_log] with x hcnt hx hll2 hll_half
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hx_gt1 : 1 < x := by linarith [Real.exp_one_gt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hll_le_logx : Real.log (Real.log x) ≤ Real.log x := by linarith
  have hden_pos : 0 < (Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x := by positivity
  have hden_le : (Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x ≤ 2 * (Real.log x) ^ 2 := by
    nlinarith
  have hnum_ge : 4 ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
  have hfrac_ge :
      2 / (Real.log x) ^ 2 ≤
        (Real.log (Real.log x)) ^ 2 /
          ((Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hstrict :
      K * x / (Real.log x) ^ 2 <
        (K + 1) * x * ((Real.log (Real.log x)) ^ 2 /
          ((Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x)) := by
    calc K * x / (Real.log x) ^ 2
      _ < (2 * (K + 1)) * x / (Real.log x) ^ 2 := by
          refine div_lt_div_of_pos_right ?_ (by positivity)
          nlinarith
      _ = (K + 1) * x * (2 / (Real.log x) ^ 2) := by ring
      _ ≤ (K + 1) * x * ((Real.log (Real.log x)) ^ 2 /
            ((Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x)) :=
          mul_le_mul_of_nonneg_left hfrac_ge (by positivity)
  exact lt_of_le_of_lt hcnt hstrict

/-- Section 5: the sum of the reciprocals of $\mathbb{P}''$ converges:
$\sum_{p'' \in \mathbb{P}''} 1 / p'' < \infty$. -/
theorem summable_one_div_primeSubseq2 :
    Summable (Set.indicator primeSubseq2 (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  classical
  exact summable_one_div_indicator_of_count_le_div_log_sq primeSubseq2Counting
    (fun p hp ↦ (prime_of_mem_primeSubseq2 hp).two_le)
    (fun M ↦ (primeSubseq2Counting_eq_card M).ge)
    exists_primeSubseq2Counting_le_div_log_sq

/-! ### 3. Section 6: Upper Bound on $\pi'(x)$ (Eq. 17) and Divergence of $\sum 1 / p'$ -/

/-- Section 6 upper bound on $\pi'(x)$ (Eq. 17): there exists $C > 0$ such that for all
sufficiently large $x$,
$\pi'(\lfloor x \rfloor) < C \cdot x \cdot \frac{\ln \ln x}{\ln x + \ln \ln x}$. -/
theorem exists_primeSubseq1Counting_lt :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      (primeSubseq1Counting ⌊x⌋₊ : ℝ) <
        C * x * (Real.log (Real.log x) / (Real.log x + Real.log (Real.log x))) := by
  have hcheb := Chebyshev.eventually_primeCounting_le (ε := 1 / 2) (by norm_num)
  refine ⟨5, by norm_num, ?_⟩
  filter_upwards [hcheb, eventually_gt_atTop (Real.exp 1), eventually_log_log_ge_two,
    eventually_log_log_le_half_log] with x hpi hx hll2 hll_half
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hx_gt1 : 1 < x := by linarith [Real.exp_one_gt_d9]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hll_pos : 0 < Real.log (Real.log x) := by linarith
  have hll_le_logx : Real.log (Real.log x) ≤ Real.log x := by linarith
  have hsub1_le : (primeSubseq1Counting ⌊x⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast primeSubseq1Counting_le_primeCounting ⌊x⌋₊
  have hpi_le : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
    calc (Nat.primeCounting ⌊x⌋₊ : ℝ)
      _ ≤ (Real.log 4 + 1 / 2) * x / Real.log x := hpi
      _ ≤ 2 * x / Real.log x := by
          refine div_le_div_of_nonneg_right ?_ hlogx_pos.le
          exact mul_le_mul_of_nonneg_right log_four_add_half_lt_two.le hx_pos.le
  have hden_pos : 0 < Real.log x + Real.log (Real.log x) := by linarith
  have hfrac_ge :
      1 / (2 * Real.log x) ≤
        Real.log (Real.log x) / (Real.log x + Real.log (Real.log x)) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  calc (primeSubseq1Counting ⌊x⌋₊ : ℝ)
    _ ≤ 2 * x / Real.log x := hsub1_le.trans hpi_le
    _ < (5 / 2) * x / Real.log x := by
        refine div_lt_div_of_pos_right ?_ hlogx_pos
        linarith
    _ = 5 * x * (1 / (2 * Real.log x)) := by ring
    _ ≤ 5 * x * (Real.log (Real.log x) / (Real.log x + Real.log (Real.log x))) :=
        mul_le_mul_of_nonneg_left hfrac_ge (by positivity)

/-- Section 6: the sum of the reciprocals of $\mathbb{P}'$ diverges, deduced from
$\mathbb{P} = \mathbb{P}' \sqcup \mathbb{P}''$, the convergence of
$\sum_{p'' \in \mathbb{P}''} 1/p''$, and Euler's theorem on $\sum_{p \in \mathbb{P}} 1/p$. -/
theorem not_summable_one_div_primeSubseq1 :
    ¬ Summable (Set.indicator primeSubseq1 (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  intro hsum1
  have hunion :
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) =
        Set.indicator primeSubseq1 (fun n : ℕ ↦ (1 : ℝ) / n) +
          Set.indicator primeSubseq2 (fun n : ℕ ↦ (1 : ℝ) / n) := by
    rw [← primeSubseq1_union_primeSubseq2]
    exact Set.indicator_union_of_disjoint disjoint_primeSubseq1_primeSubseq2 _
  have hprimes : Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n)) := by
    rw [hunion]
    exact hsum1.add summable_one_div_primeSubseq2
  exact not_summable_one_div_on_primes hprimes

/-! ### 4. Section 7: Upper Bound on $\pi_2(x)$ (Eq. 20) and Brun's Theorem -/

/-- Each lower twin prime `p ≤ ⌊x⌋₊` shifts by `+ 2` to an upper twin prime `p + 2 ≤ ⌊x + 2⌋₊`
counted by `Nat.twinPrimesModCount (x + 2) 1 0`. -/
theorem count_isLowerTwinPrime_le_twinPrimesModCount {x : ℝ} (hx : 0 ≤ x) :
    Nat.count (fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime) (⌊x⌋₊ + 1) ≤
      Nat.twinPrimesModCount (x + 2) 1 0 := by
  classical
  rw [Nat.count_eq_card_filter_range, Nat.twinPrimesModCount_def]
  refine Finset.card_le_card_of_injOn (· + 2) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq, Finset.mem_Ioc] at hp ⊢
    rcases hp with ⟨hplt, hlow⟩
    have hp_le_fl : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp hplt
    have hp_le_x : (p : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hp_le_fl
    have hp2_le_fl : p + 2 ≤ ⌊x + 2⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      linarith
    refine ⟨⟨by omega, hp2_le_fl⟩, ?_, Int.modEq_one⟩
    rw [Nat.isTwinPrimeLarger_iff]
    exact ⟨hlow.2, by simpa only [Nat.add_sub_cancel] using hlow.1⟩
  · intro p _ q _ hpq
    dsimp only at hpq
    omega

/-- A prime `p` is a twin prime member (`p ∈ ℙ₂`) if either `p + 2` is prime or
`p > 2` and `p - 2` is prime. -/
structure IsTwinPrimeMember (p : ℕ) : Prop where
  /-- `p` itself is prime. -/
  prime : p.Prime
  /-- Either `p + 2` or `p - 2` (with `2 < p`) is prime. -/
  twin : (p + 2).Prime ∨ (2 < p ∧ (p - 2).Prime)

/-- Decidability of `IsTwinPrimeMember`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsTwinPrimeMember : DecidablePred IsTwinPrimeMember := fun p ↦
  if hp : p.Prime then
    if h1 : (p + 2).Prime then isTrue ⟨hp, Or.inl h1⟩
    else if h2 : 2 < p ∧ (p - 2).Prime then isTrue ⟨hp, Or.inr h2⟩
    else isFalse fun h ↦ match h.twin with
      | Or.inl h1' => h1 h1'
      | Or.inr h2' => h2 h2'
  else isFalse fun h ↦ hp h.prime

/-- The set $\mathbb{P}_2$ of all twin prime members. -/
@[expose, nolint defsWithUnderscore] def twinPrimeMemberSet : Set ℕ :=
  {p : ℕ | IsTwinPrimeMember p}

/-- Decidability of membership in `twinPrimeMemberSet`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredMemTwinPrimeMemberSet :
    DecidablePred (· ∈ twinPrimeMemberSet) :=
  instDecidablePredIsTwinPrimeMember

/-- Counting function $\pi_2(n) = \#\{1 \le p \le n \mid p \in \mathbb{P}_2\}$. -/
@[nolint defsWithUnderscore]
def twinPrimeMemberCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (· ∈ twinPrimeMemberSet)).card

/-- Definitional unfolding of `twinPrimeMemberCount`. -/
lemma twinPrimeMemberCount_def (n : ℕ) :
    twinPrimeMemberCount n = ((Finset.Icc 1 n).filter (· ∈ twinPrimeMemberSet)).card := by
  rfl

/-- Each twin prime member `p ≤ n` is either a lower twin prime `p ≤ n` or `q + 2` for a lower
twin prime `q ≤ n`, so
`twinPrimeMemberCount n ≤ 2 * Nat.count (fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime) (n + 1)`. -/
theorem twinPrimeMemberCount_le_two_mul_count_lower (n : ℕ) :
    twinPrimeMemberCount n ≤ 2 * Nat.count (fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime) (n + 1) := by
  rw [twinPrimeMemberCount, Nat.count_eq_card_filter_range]
  set L := (Finset.range (n + 1)).filter (fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime)
  have hsub : (Finset.Icc 1 n).filter (· ∈ twinPrimeMemberSet) ⊆ L ∪ L.image (· + 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      twinPrimeMemberSet, Set.mem_ofPred_eq, L, Finset.mem_range] at hp ⊢
    rcases hp with ⟨⟨_, hpn⟩, ⟨hp_prime, htwin⟩⟩
    rcases htwin with hp2 | ⟨hp_gt2, hpm2⟩
    · exact Or.inl ⟨by omega, ⟨hp_prime, hp2⟩⟩
    · refine Or.inr ⟨p - 2, ⟨by omega, ⟨hpm2, ?_⟩⟩, by omega⟩
      rwa [Nat.sub_add_cancel (by omega)]
  calc ((Finset.Icc 1 n).filter (· ∈ twinPrimeMemberSet)).card
      ≤ (L ∪ L.image (· + 2)).card := Finset.card_le_card hsub
    _ ≤ L.card + (L.image (· + 2)).card := Finset.card_union_le _ _
    _ ≤ L.card + L.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * L.card := by ring

/-- Bound `twinPrimeMemberCount ⌊x⌋₊ ≤ 2 * Nat.twinPrimesModCount (x + 2) 1 0` for `0 ≤ x`. -/
theorem twinPrimeMemberCount_le_two_mul_twinPrimesModCount {x : ℝ} (hx : 0 ≤ x) :
    twinPrimeMemberCount ⌊x⌋₊ ≤ 2 * Nat.twinPrimesModCount (x + 2) 1 0 :=
  (twinPrimeMemberCount_le_two_mul_count_lower ⌊x⌋₊).trans
    (Nat.mul_le_mul_left 2 (count_isLowerTwinPrime_le_twinPrimesModCount hx))

/-- Explicit Selberg sieve upper bound `(twinPrimeMemberCount ⌊x⌋₊ : ℝ) ≤ 2^21 * x / (log x)^2`
for all `9 ≤ x`. -/
theorem twinPrimeMemberCount_le_const_mul_div_log_sq {x : ℝ} (hx : 9 ≤ x) :
    (twinPrimeMemberCount ⌊x⌋₊ : ℝ) ≤ (2 : ℝ) ^ 21 * x / (Real.log x) ^ 2 := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx2_pos : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ Real.log (x + 2) := Real.log_le_log hx_pos (by linarith)
  have hsieve := Nat.twinPrimesModCount_le_mul_div_totient_log_div_sq
    (q := 1) (by omega) 0 (x := x + 2) (by norm_num; linarith)
  simp only [Nat.cast_one, Nat.totient_one, div_one, one_mul, mul_one] at hsieve
  have hcnt_le : (twinPrimeMemberCount ⌊x⌋₊ : ℝ) ≤
      2 * (Nat.twinPrimesModCount (x + 2) 1 0 : ℝ) := by
    exact_mod_cast twinPrimeMemberCount_le_two_mul_twinPrimesModCount hx_pos.le
  have hdiv : (x + 2) / (Real.log (x + 2)) ^ 2 ≤ (2 * x) / (Real.log x) ^ 2 :=
    div_le_div₀ (by linarith) (by linarith) (sq_pos_of_pos hlogx_pos)
      (pow_le_pow_left₀ hlogx_pos.le hlog_le 2)
  calc (twinPrimeMemberCount ⌊x⌋₊ : ℝ)
    _ ≤ 2 * (Nat.twinPrimesModCount (x + 2) 1 0 : ℝ) := hcnt_le
    _ ≤ 2 * ((2 : ℝ) ^ 19 * ((x + 2) / (Real.log (x + 2)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsieve (by norm_num : (0 : ℝ) ≤ 2)
    _ ≤ 2 * ((2 : ℝ) ^ 19 * ((2 * x) / (Real.log x) ^ 2)) := by
        have h1 : (2 : ℝ) ^ 19 * ((x + 2) / (Real.log (x + 2)) ^ 2) ≤
            (2 : ℝ) ^ 19 * ((2 * x) / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = (2 : ℝ) ^ 21 * x / (Real.log x) ^ 2 := by ring

/-- Section 7 upper bound on $\pi_2(x)$ (Eq. 20): there exists $C > 0$ such that for all
sufficiently large $x$,
$\pi_2(\lfloor x \rfloor) < C \cdot x \cdot \frac{(\ln \ln x)^2}{(\ln x)^2}$. -/
theorem exists_twinPrimeMemberCount_lt :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      (twinPrimeMemberCount ⌊x⌋₊ : ℝ) <
        C * x * ((Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) := by
  refine ⟨(2 : ℝ) ^ 21 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 9, eventually_log_log_ge_two] with x hx9 hll2
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hll_sq : 1 ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
  calc (twinPrimeMemberCount ⌊x⌋₊ : ℝ)
    _ ≤ (2 : ℝ) ^ 21 * x / (Real.log x) ^ 2 := twinPrimeMemberCount_le_const_mul_div_log_sq hx9
    _ < ((2 : ℝ) ^ 21 + 1) * x / (Real.log x) ^ 2 := by
        refine div_lt_div_of_pos_right ?_ (by positivity)
        linarith
    _ = ((2 : ℝ) ^ 21 + 1) * x * (1 / (Real.log x) ^ 2) := by ring
    _ ≤ ((2 : ℝ) ^ 21 + 1) * x * ((Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hll_sq (by positivity)) (by positivity)

/-- Section 7 (Brun's theorem): the sum of the reciprocals of all twin prime members $\mathbb{P}_2$
converges: $\sum_{p_2 \in \mathbb{P}_2} 1 / p_2 < \infty$. -/
theorem summable_one_div_twinPrimeMemberSet :
    Summable (Set.indicator twinPrimeMemberSet (fun n : ℕ ↦ (1 : ℝ) / n)) := by
  refine @summable_one_div_indicator_of_count_le_div_log_sq
    twinPrimeMemberSet instDecidablePredMemTwinPrimeMemberSet twinPrimeMemberCount
    (fun t ht ↦ ht.prime.two_le)
    (fun _ ↦ le_rfl) ?_
  refine ⟨(2 : ℝ) ^ 21, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 9] with x hx9
  exact twinPrimeMemberCount_le_const_mul_div_log_sq hx9

/-- Section 7 upper-bound comparison (`EJPAM_4979.tex:627`): for all $x > e$ and $C > 0$, the
upper-bound function for $\pi''(x)$ in Eq. (15) is strictly smaller than the upper-bound function
for $\pi_2(x)$ in Eq. (20). Note that the source paper's further inference $\pi''(x) < \pi_2(x)$
does not follow from comparing upper bounds (see `Errata.lean` and `README.md`). -/
theorem primeSubseq2_upper_bound_lt_twinPrime_upper_bound
    {x C : ℝ} (hx : Real.exp 1 < x) (hC : 0 < C) :
    C * x * ((Real.log (Real.log x)) ^ 2 /
        ((Real.log x) ^ 2 + Real.log (Real.log x) * Real.log x)) <
      C * x * ((Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) := by
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
  have hlogx_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hC hx_pos)
  refine div_lt_div_of_pos_left (sq_pos_of_pos hll_pos) (sq_pos_of_pos hlogx_pos) ?_
  have hprod_pos : 0 < Real.log (Real.log x) * Real.log x := mul_pos hll_pos hlogx_pos
  linarith

/-! ### 5. Section 8: Finite Verification of Small $\mathbb{P}''$ vs $\mathbb{P}_2$ Memberships -/

/-- `primeOrder 2 = 1`. -/
theorem primeOrder_two : primeOrder 2 = 1 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 2 = 1 by decide,
    primeOrder_eq_zero_of_not_prime (by decide)]

/-- `primeOrder 3 = 2`. -/
theorem primeOrder_three : primeOrder 3 = 2 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 3 = 2 by decide, primeOrder_two]

/-- `primeOrder 5 = 3`. -/
theorem primeOrder_five : primeOrder 5 = 3 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 5 = 3 by decide, primeOrder_three]

/-- `primeOrder 11 = 4`. -/
theorem primeOrder_eleven : primeOrder 11 = 4 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 11 = 5 by decide, primeOrder_five]

/-- `primeOrder 7 = 1`. -/
theorem primeOrder_seven : primeOrder 7 = 1 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 7 = 4 by decide,
    primeOrder_eq_zero_of_not_prime (by decide)]

/-- `primeOrder 17 = 2`. -/
theorem primeOrder_seventeen : primeOrder 17 = 2 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 17 = 7 by decide, primeOrder_seven]

/-- `primeOrder 19 = 1`. -/
theorem primeOrder_nineteen : primeOrder 19 = 1 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 19 = 8 by decide,
    primeOrder_eq_zero_of_not_prime (by decide)]

/-- `primeOrder 67 = 2`. -/
theorem primeOrder_sixtySeven : primeOrder 67 = 2 := by
  rw [primeOrder_of_prime (by decide), show Nat.primeCounting 67 = 19 by decide,
    primeOrder_nineteen]

/-- Table 3 small-prime comparison: `3, 11, 17` lie in both $\mathbb{P}''$ and $\mathbb{P}_2$,
whereas `5 ∈ \mathbb{P}_2 \setminus \mathbb{P}''` and `67 ∈ \mathbb{P}'' \setminus \mathbb{P}_2`. -/
theorem table3_small_prime_comparison :
    (3 ∈ primeSubseq2 ∧ IsTwinPrimeMember 3) ∧
    (11 ∈ primeSubseq2 ∧ IsTwinPrimeMember 11) ∧
    (17 ∈ primeSubseq2 ∧ IsTwinPrimeMember 17) ∧
    (5 ∈ primeSubseq1 ∧ 5 ∉ primeSubseq2 ∧ IsTwinPrimeMember 5) ∧
    (67 ∈ primeSubseq2 ∧ ¬ IsTwinPrimeMember 67) := by
  refine ⟨⟨mem_primeSubseq2_iff.mpr ⟨by decide, by rw [primeOrder_three]; decide⟩, by decide⟩,
    ⟨mem_primeSubseq2_iff.mpr ⟨by decide, by rw [primeOrder_eleven]; decide⟩, by decide⟩,
    ⟨mem_primeSubseq2_iff.mpr ⟨by decide, by rw [primeOrder_seventeen]; decide⟩, by decide⟩,
    ⟨?_, ?_, by decide⟩,
    ⟨mem_primeSubseq2_iff.mpr ⟨by decide, by rw [primeOrder_sixtySeven]; decide⟩, by decide⟩⟩
  · rw [mem_primeSubseq1_iff, primeOrder_five]
    decide
  · intro h5
    rw [mem_primeSubseq2_iff, primeOrder_five] at h5
    exact absurd h5.2 (by decide)

private def primesUpTo100 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
    83, 89, 97}

private lemma filter_Icc_100_prime :
    (Finset.Icc 1 100).filter Nat.Prime = primesUpTo100 := by
  decide

private lemma primeCounting_eq_card_filter_primesUpTo100 {n : ℕ} (hn : n ≤ 100) :
    Nat.primeCounting n = (primesUpTo100.filter (· ≤ n)).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← filter_Icc_100_prime,
    Nat.primesLE_eq_filter_Icc_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨hp1, hpn⟩, hpp⟩ ↦ ⟨⟨⟨hp1, hpn.trans hn⟩, hpp⟩, hpn⟩,
    fun ⟨⟨⟨hp1, _⟩, hpp⟩, hpn⟩ ↦ ⟨⟨hp1, hpn⟩, hpp⟩⟩

private lemma primeOrder_thirteen : primeOrder 13 = 1 := by
  rw [primeOrder_of_prime (by decide), primeCounting_eq_card_filter_primesUpTo100 (by omega),
    show (primesUpTo100.filter (· ≤ 13)).card = 6 by decide,
    primeOrder_eq_zero_of_not_prime (by decide)]

private lemma primeOrder_twentyThree : primeOrder 23 = 1 := by
  rw [primeOrder_of_prime (by decide), primeCounting_eq_card_filter_primesUpTo100 (by omega),
    show (primesUpTo100.filter (· ≤ 23)).card = 9 by decide,
    primeOrder_eq_zero_of_not_prime (by decide)]

private lemma primeOrder_odd_le_25 {k : ℕ} (hk1 : 1 ≤ k) (hk25 : k ≤ 25) :
    Odd (primeOrder k) ↔ k ∈ ({2, 5, 7, 13, 19, 23} : Finset ℕ) := by
  by_cases hkp : k.Prime
  · have hmem : k ∈ (Finset.Icc 1 25).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk25⟩, hkp⟩
    have hset : (Finset.Icc 1 25).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
      decide
    rw [hset] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [primeOrder_two]; decide
    · rw [primeOrder_three]; decide
    · rw [primeOrder_five]; decide
    · rw [primeOrder_seven]; decide
    · rw [primeOrder_eleven]; decide
    · rw [primeOrder_thirteen]; decide
    · rw [primeOrder_seventeen]; decide
    · rw [primeOrder_nineteen]; decide
    · rw [primeOrder_twentyThree]; decide
  · rw [primeOrder_eq_zero_of_not_prime hkp]
    constructor
    · intro h0
      exact absurd h0 (by decide)
    · intro hk
      exfalso
      have hpr : ∀ n ∈ ({2, 5, 7, 13, 19, 23} : Finset ℕ), n.Prime := by decide
      exact hkp (hpr k hk)

/-- Exact enumeration of $\mathbb{P}'' \cap [1, 100]$. -/
theorem filter_Icc_100_primeSubseq2 [DecidablePred (· ∈ primeSubseq2)] :
    (Finset.Icc 1 100).filter (· ∈ primeSubseq2) = {3, 11, 17, 41, 67, 83} := by
  have hsub :
      primesUpTo100.filter
          (fun p ↦ (primesUpTo100.filter (· ≤ p)).card ∈ ({2, 5, 7, 13, 19, 23} : Finset ℕ)) =
        {3, 11, 17, 41, 67, 83} := by
    decide
  rw [← hsub]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_primeSubseq2_iff]
  have hp_iff : 1 ≤ p ∧ p ≤ 100 ∧ p.Prime ↔ p ∈ primesUpTo100 := by
    rw [← filter_Icc_100_prime, Finset.mem_filter, Finset.mem_Icc]
    tauto
  constructor
  · rintro ⟨⟨hp1, hp100⟩, hpp, heven⟩
    have hpmem : p ∈ primesUpTo100 := hp_iff.mp ⟨hp1, hp100, hpp⟩
    have hcnt1 : 1 ≤ Nat.primeCounting p := by
      rw [← nthPrimeOne_le_iff_le_primeCounting le_rfl, nthPrimeOne_one]
      exact hpp.two_le
    have hcnt25 : Nat.primeCounting p ≤ 25 := by
      rw [primeCounting_eq_card_filter_primesUpTo100 hp100]
      exact (Finset.card_filter_le _ _).trans (by decide)
    rw [primeOrder_of_prime hpp, Nat.even_add_one, Nat.not_even_iff_odd,
      primeOrder_odd_le_25 hcnt1 hcnt25, primeCounting_eq_card_filter_primesUpTo100 hp100] at heven
    exact ⟨hpmem, heven⟩
  · rintro ⟨hpmem, hcard⟩
    obtain ⟨hp1, hp100, hpp⟩ := hp_iff.mpr hpmem
    have hcnt1 : 1 ≤ Nat.primeCounting p := by
      rw [← nthPrimeOne_le_iff_le_primeCounting le_rfl, nthPrimeOne_one]
      exact hpp.two_le
    have hcnt25 : Nat.primeCounting p ≤ 25 := by
      rw [primeCounting_eq_card_filter_primesUpTo100 hp100]
      exact (Finset.card_filter_le _ _).trans (by decide)
    refine ⟨⟨hp1, hp100⟩, hpp, ?_⟩
    rw [primeOrder_of_prime hpp, Nat.even_add_one, Nat.not_even_iff_odd,
      primeOrder_odd_le_25 hcnt1 hcnt25, primeCounting_eq_card_filter_primesUpTo100 hp100]
    exact hcard

/-- Exact Table 3 (`EJPAM_4979.tex:641`, row `1E02`) reciprocal sum for $\mathbb{P}''$ up to
`100`: $\sum_{p'' \le 100} \frac{1}{p''} = \frac{68358142}{127908561} \approx 0.534430$. -/
theorem sum_one_div_primeSubseq2_le_100 [DecidablePred (· ∈ primeSubseq2)] :
    (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ primeSubseq2), (1 : ℝ) / p) =
      (68358142 : ℝ) / 127908561 := by
  rw [filter_Icc_100_primeSubseq2]
  norm_num

/-- Six-decimal-place verification of Table 3 row `1E02` (`0.534430`) for $\mathbb{P}''$:
$0.534429 < \sum_{p'' \le 100} \frac{1}{p''} < 0.534430$. -/
theorem sum_one_div_primeSubseq2_le_100_bounds [DecidablePred (· ∈ primeSubseq2)] :
    (0.534429 : ℝ) < (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ primeSubseq2), (1 : ℝ) / p) ∧
      (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ primeSubseq2), (1 : ℝ) / p) < 0.534430 := by
  rw [sum_one_div_primeSubseq2_le_100]
  norm_num

/-- Exact enumeration of $\mathbb{P}_2 \cap [1, 100]$. -/
theorem filter_Icc_100_twinPrimeMemberSet :
    (Finset.Icc 1 100).filter (· ∈ twinPrimeMemberSet) =
      {3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61, 71, 73} := by
  decide

/-- Exact reciprocal sum for twin prime members $\mathbb{P}_2$ up to `100`:
$\sum_{p_2 \le 100} \frac{1}{p_2} = \frac{162166754017978574831}{143384735125371745005}
\approx 1.130990$. -/
theorem sum_one_div_twinPrimeMemberSet_le_100 :
    (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ twinPrimeMemberSet), (1 : ℝ) / p) =
      (162166754017978574831 : ℝ) / 143384735125371745005 := by
  rw [filter_Icc_100_twinPrimeMemberSet]
  norm_num

/-- Bounds on $\sum_{p_2 \le 100} \frac{1}{p_2}$ ($1.130990 < \sum_{p_2 \le 100} 1/p_2 <
1.130991$). -/
theorem sum_one_div_twinPrimeMemberSet_le_100_bounds :
    (1.130990 : ℝ) < (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ twinPrimeMemberSet), (1 : ℝ) / p) ∧
      (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ twinPrimeMemberSet), (1 : ℝ) / p) < 1.130991 := by
  rw [sum_one_div_twinPrimeMemberSet_le_100]
  norm_num

/-- Table 3 (`x = 100`) comparison: $\sum_{p'' \le 100} \frac{1}{p''} <
\sum_{p_2 \le 100} \frac{1}{p_2}$. -/
theorem sum_one_div_primeSubseq2_lt_twinPrimeMemberSet_le_100 [DecidablePred (· ∈ primeSubseq2)] :
    (∑ p ∈ (Finset.Icc 1 100).filter (· ∈ primeSubseq2), (1 : ℝ) / p) <
      ∑ p ∈ (Finset.Icc 1 100).filter (· ∈ twinPrimeMemberSet), (1 : ℝ) / p := by
  rw [sum_one_div_primeSubseq2_le_100, sum_one_div_twinPrimeMemberSet_le_100]
  norm_num

end Papers.arxiv_2402_13214

