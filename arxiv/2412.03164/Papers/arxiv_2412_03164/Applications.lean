module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer,
   "Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence",
   arXiv:2412.03164, https://arxiv.org/abs/2412.03164, DOI:
   https://doi.org/10.1007/s00013-024-02087-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03164.AstashkinSemenov
public import Papers.arxiv_2412_03164.CentralLimitBase
public import Papers.arxiv_2412_03164.FineTheorem
public import Papers.arxiv_2412_03164.VanDerCorputDiscrepancy
public import Papers.arxiv_2412_03164.WalshSystem

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coincidence Theorem (`d_n = L_n`) and Bidirectional Transfers

Formalizes Dick–Pillichshammer Theorem 2 (`d_n = L_n`) via Fine's binary formula and all
applications in Section "Applications" (`main.tex` L137–171) under standard Lean axioms:

- **Theorem 2 (`thm2`)**: `exists_strictAnti_two_pow_eq`,
  `vanDerCorputNonnormDisc_eq_walshLebesgueConst`, `vanDerCorputStarDisc_eq_walshLebesgueConst_div`.
- **Béjian–Faure bounds & Faure Lemme 4.1**: `vanDerCorputNonnormDisc_le_log_div_add_one`,
  `vanDerCorputNonnormDisc_isBigO_log`, `vanDerCorputNonnormDisc_cesaro_isBigO_one`,
  `vanDerCorputNonnormDisc_limsup`, `vanDerCorputNonnormDisc_isGreatest_faure_max`,
  `walshLebesgueConst_isGreatest_faure_max`, `vanDerCorputNonnormDisc_faureExtremizer_asymptotic`.
- **Two new Walsh representations of `D_n^*(Y^{vdC})`**:
  `vanDerCorputStarDisc_eq_integral_walsh_avg`, `walshFn_eq_walshFn_revBinary_vanDerCorput`,
  `vanDerCorputStarDisc_eq_sum_integral_dyadic`, `vanDerCorputStarDisc_eq_sum_walsh_revBinary`.
- **Béjian–Faure nearest-integer representations & recurrences**:
  `vanDerCorputStarDisc_eq_nearestIntDyadicSum_div`,
  `vanDerCorputStarDisc_eq_nearestIntDyadicSum_finset_div`, `vanDerCorputNonnormDisc_one`,
  `walshLebesgueConst_eq_nearestIntDyadicSum_finset`,
  `walshLebesgueConst_two_mul_of_nearestInt`, `walshLebesgueConst_two_mul_add_one_of_nearestInt`.
- **Generating function for `d_n`**: `vanDerCorputNonnormDisc_genFun_complex`,
  `vanDerCorputNonnormDisc_genFun_complex_from_zero`, `vanDerCorputNonnormDisc_genFun_real`,
  `vanDerCorputNonnormDisc_genFun_real_from_zero`.
- **CLT transfer to `L_n`**: `walshLebesgueConst_clt`, `walshLebesgueConst_clt_integral`,
  `walshLebesgueConst_clt_Ico`, `walshLebesgueConst_clt_Ico_integral`.
- **Astashkin–Semenov transfer to `L_n` and Weyl convergence**:
  `walshLebesgueConst_astashkin_ae_tendsto`, `walshLebesgueConst_astashkin_dyadic_tendsto`,
  `walshLebesgueConst_astashkin_dense_extremal`, `vanDerCorputStarDisc_tendsto_zero`.

## Source correspondence

- `main.tex` (`arXiv:2412.03164`), Theorem 2 (L114–135) and
  "Applications" (L137–171).
-/

public section

namespace Papers.arxiv_2412_03164

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### 1. Theorem 2: Coincidence `d_n = L_n` -/

/-- Every nonnegative integer `n` has a binary representation `n = ∑ i : Fin ν, 2 ^ exps i`
with strictly decreasing exponents `exps 0 > exps 1 > ⋯ > exps (ν - 1) ≥ 0`. -/
theorem exists_strictAnti_two_pow_eq (n : ℕ) :
    ∃ (ν : ℕ) (exps : Fin ν → ℕ), StrictAnti exps ∧ n = ∑ i : Fin ν, 2 ^ exps i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    · set a : ℕ := Nat.log 2 n
      have ha_le : 2 ^ a ≤ n := Nat.pow_log_le_self 2 hn.ne'
      have ha_lt : n < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      set r : ℕ := n - 2 ^ a
      have hr_lt_pow : r < 2 ^ a := by rw [pow_succ'] at ha_lt; omega
      have hr_lt_n : r < n := by have := Nat.one_le_two_pow (n := a); omega
      obtain ⟨ν', exps', hexps', hr_eq⟩ := ih r hr_lt_n
      have hexps'_lt : ∀ i : Fin ν', exps' i < a := fun i ↦ by
        have hle : 2 ^ exps' i ≤ ∑ j : Fin ν', 2 ^ exps' j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (2 ^ exps' j)) (Finset.mem_univ i)
        have hpow_lt : 2 ^ exps' i < 2 ^ a := (hle.trans_eq hr_eq.symm).trans_lt hr_lt_pow
        exact (Nat.pow_lt_pow_iff_right one_lt_two).1 hpow_lt
      refine ⟨ν' + 1, Fin.cons a exps', ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd hij (lt_irrefl 0)
        · exact hexps'_lt j'
        · exact absurd hij (Fin.succ_pos i').not_gt
        · exact hexps' (Fin.succ_lt_succ_iff.1 hij)
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        rw [← hr_eq, Nat.add_sub_of_le ha_le]

/-- **Theorem 2** (`thm2`, `main.tex` L114–133): the `n`-th Lebesgue constant `L_n` of the Walsh
system equals the non-normalized star discrepancy `d_n` of the first `n` terms of the van der
Corput sequence for every `n : ℕ`. -/
theorem vanDerCorputNonnormDisc_eq_walshLebesgueConst (n : ℕ) :
    vanDerCorputNonnormDisc n = walshLebesgueConst n := by
  obtain ⟨ν, exps, hexps, hn⟩ := exists_strictAnti_two_pow_eq n
  rw [vanDerCorputNonnormDisc_eq_fine_sum exps hexps hn,
    walshLebesgueConst_eq_fine_sum exps hexps hn]

/-- Normalized star discrepancy `D_n^*(Y^{vdC}) = L_n / n` (`main.tex` L141). -/
theorem vanDerCorputStarDisc_eq_walshLebesgueConst_div (n : ℕ) :
    vanDerCorputStarDisc n = walshLebesgueConst n / (n : ℝ) := by
  rw [vanDerCorputStarDisc_def, seqStarDisc_def, ← vanDerCorputNonnormDisc_def,
    vanDerCorputNonnormDisc_eq_walshLebesgueConst]

/-- Weyl equidistribution limit `D_n^*(Y^{vdC}) → 0` (`main.tex` L101, L104). -/
theorem vanDerCorputStarDisc_tendsto_zero :
    Filter.Tendsto vanDerCorputStarDisc Filter.atTop (nhds 0) := by
  have hdef : vanDerCorputStarDisc = seqStarDisc vanDerCorput := funext vanDerCorputStarDisc_def
  rw [hdef]
  exact (isEquidistributedModOne_iff_tendsto_seqStarDisc vanDerCorput_mem_Ico).mp
    vanDerCorput_isEquidistributed

/-! ### 2. Transfer of Béjian–Faure Bounds, Cesàro Average, and Faure Lemme 4.1 -/

/-- Béjian–Faure sharp upper bound transferred to `d_n` (`main.tex` L137, Théorème 3):
`d_n ≤ log n / (3 log 2) + 1` for every `n ≥ 1`. -/
theorem vanDerCorputNonnormDisc_le_log_div_add_one {n : ℕ} (hn : 1 ≤ n) :
    vanDerCorputNonnormDisc n ≤ Real.log (n : ℝ) / (3 * Real.log 2) + 1 := by
  rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  exact walshLebesgueConst_le_log_div_add_one hn

/-- Fine Theorem 1 Item 2 transferred to `d_n` (`main.tex` L137): `d_n = O(log n)`. -/
theorem vanDerCorputNonnormDisc_isBigO_log :
    (fun n : ℕ ↦ vanDerCorputNonnormDisc n) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using walshLebesgueConst_isBigO_log

/-- Fine Theorem 1 Item 3 transferred to `d_n` (`main.tex` L137):
`|(1/n) ∑_{k=1}^n d_k - log n / (4 log 2)| ≤ 3` for all `n ≥ 1`. -/
theorem vanDerCorputNonnormDisc_cesaro_sub_abs_le {n : ℕ} (hn : 1 ≤ n) :
    |(∑ k ∈ Finset.Icc 1 n, vanDerCorputNonnormDisc k) / (n : ℝ) -
        Real.log (n : ℝ) / (4 * Real.log 2)| ≤ 3 := by
  simp_rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  exact walshLebesgueConst_cesaro_sub_abs_le hn

/-- Fine Theorem 1 Item 3 transferred to `d_n` (`main.tex` L137):
`(1/n) ∑_{k=1}^n d_k = log n / (4 log 2) + O(1)`. -/
theorem vanDerCorputNonnormDisc_cesaro_isBigO_one :
    (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, vanDerCorputNonnormDisc k) / (n : ℝ) -
          Real.log (n : ℝ) / (4 * Real.log 2)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  simp_rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  exact walshLebesgueConst_cesaro_isBigO_one

/-- Fine Theorem 1 Item 4 transferred to `d_n` (`main.tex` L137):
`limsup_{n → ∞} [d_n - (4/9 + log 3 / (3 log 2) + log n / (3 log 2))] = 0`. -/
theorem vanDerCorputNonnormDisc_limsup :
    limsup (fun n : ℕ ↦
        vanDerCorputNonnormDisc n -
          (4 / 9 + Real.log 3 / (3 * Real.log 2) + Real.log (n : ℝ) / (3 * Real.log 2)))
      atTop = 0 := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using walshLebesgueConst_limsup

/-- Upper bound half of Faure's Lemme 4.1 (`main.tex` L137) for `d_n`:
for `r ≥ 1` and `2^(r-1) ≤ n ≤ 2^r`, `d_n ≤ r/3 + 7/9 + (-1)^r / (9 * 2^(r-1))`. -/
theorem vanDerCorputNonnormDisc_le_faure_max {r n : ℕ} (hr : 1 ≤ r) (hn1 : 2 ^ (r - 1) ≤ n)
    (hn2 : n ≤ 2 ^ r) :
    vanDerCorputNonnormDisc n ≤
      (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  exact walshLebesgueConst_le_faure_max hr hn1 hn2

/-- Exact attainment of Faure's Lemme 4.1 for `d_n`:
`d_{faureExtremizer r} = r/3 + 7/9 + (-1)^r / (9 * 2^(r-1))` for all `r ≥ 1`. -/
theorem vanDerCorputNonnormDisc_faureExtremizer {r : ℕ} (hr : 1 ≤ r) :
    vanDerCorputNonnormDisc (faureExtremizer r) =
      (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst]
  exact walshLebesgueConst_faureExtremizer hr

/-- Faure's Lemme 4.1 (`main.tex` L137) in maximum form for `d_n`: for every `r ≥ 1`,
`max_{n ∈ [2^(r-1), 2^r]} d_n = r/3 + 7/9 + (-1)^r / (9 * 2^(r-1))`, attained at
`faureExtremizer r = (2^(r+1) + (-1)^r) / 3`. -/
theorem vanDerCorputNonnormDisc_isGreatest_faure_max {r : ℕ} (hr : 1 ≤ r) :
    IsGreatest (vanDerCorputNonnormDisc '' Set.Icc (2 ^ (r - 1)) (2 ^ r))
        ((r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))) ∧
      faureExtremizer r ∈ Set.Icc (2 ^ (r - 1)) (2 ^ r) ∧
        vanDerCorputNonnormDisc (faureExtremizer r) =
          (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  have hmem := faureExtremizer_mem_Icc hr
  have hval := vanDerCorputNonnormDisc_faureExtremizer hr
  refine ⟨⟨⟨faureExtremizer r, hmem, hval⟩, ?_⟩, hmem, hval⟩
  rintro _ ⟨n, hn, rfl⟩
  exact vanDerCorputNonnormDisc_le_faure_max hr hn.1 hn.2

/-- Faure's Lemme 4.1 (`main.tex` L137) in maximum form transferred to `L_n`. -/
theorem walshLebesgueConst_isGreatest_faure_max {r : ℕ} (hr : 1 ≤ r) :
    IsGreatest (walshLebesgueConst '' Set.Icc (2 ^ (r - 1)) (2 ^ r))
        ((r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1))) ∧
      faureExtremizer r ∈ Set.Icc (2 ^ (r - 1)) (2 ^ r) ∧
        walshLebesgueConst (faureExtremizer r) =
          (r : ℝ) / 3 + 7 / 9 + (-1 : ℝ) ^ r / (9 * (2 : ℝ) ^ (r - 1)) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    vanDerCorputNonnormDisc_isGreatest_faure_max hr

/-- Asymptotic exactness and lower bound along Faure's extremizer (`main.tex` L137,
`[AS2, Theorem 2]`): `d_{n_r} - (4/9 + log 3/(3 log 2) + log n_r/(3 log 2)) → 0`, and in
particular `d_{n_r} ≥ log n_r / (3 log 2) + O(1)` uniformly for `r ≥ 1`. -/
theorem vanDerCorputNonnormDisc_faureExtremizer_asymptotic :
    Tendsto (fun r : ℕ ↦
        vanDerCorputNonnormDisc (faureExtremizer r) -
          (4 / 9 + Real.log 3 / (3 * Real.log 2) +
            Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2)))
      atTop (𝓝 0) ∧
      ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
        Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2) + C ≤
          vanDerCorputNonnormDisc (faureExtremizer r) := by
  have htend : Tendsto (fun r : ℕ ↦
      vanDerCorputNonnormDisc (faureExtremizer r) -
        (4 / 9 + Real.log 3 / (3 * Real.log 2) +
          Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2)))
      atTop (𝓝 0) := by
    simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
      walshLebesgueConst_faureExtremizer_sub_tendsto
  refine ⟨htend, ?_⟩
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 htend 1 one_pos
  let c₀ : ℝ := (Finset.Ico 1 (R + 2)).inf' ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    (fun r ↦ vanDerCorputNonnormDisc (faureExtremizer r) -
      Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2))
  refine ⟨min c₀ (-1), fun r hr ↦ ?_⟩
  by_cases hrR : r ≤ R
  · have hle : c₀ ≤ vanDerCorputNonnormDisc (faureExtremizer r) -
        Real.log (faureExtremizer r : ℝ) / (3 * Real.log 2) :=
      Finset.inf'_le _ (Finset.mem_Ico.2 ⟨hr, by omega⟩)
    linarith [min_le_left c₀ (-1)]
  · have hdist := hR r (by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hc_pos : 0 ≤ 4 / 9 + Real.log 3 / (3 * Real.log 2) := by positivity
    linarith [min_le_right c₀ (-1), hdist.1]

/-! ### 3. Two New Walsh Representations of `D_n^*(Y^{vdC})` (`main.tex` L139–150) -/

/-- First new Walsh representation of the star discrepancy of the van der Corput sequence
(`main.tex` L141): for `1 ≤ n`, `D_n^*(Y^{vdC}) = ∫_0^1 |(1/n) ∑_{k < n} wal_k(x)| dx`. -/
theorem vanDerCorputStarDisc_eq_integral_walsh_avg {n : ℕ} (hn : 1 ≤ n) :
    vanDerCorputStarDisc n =
      ∫ x in (0 : ℝ)..1, |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [vanDerCorputStarDisc_eq_walshLebesgueConst_div, walshLebesgueConst_eq_integral_sum,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [abs_mul, abs_of_pos (div_pos one_pos hn_pos)]
  ring

/-- Pointwise digit-reversal duality between Walsh functions on dyadic subintervals and at
van der Corput points (`main.tex` L147): for `k < n`, `n₁ = Nat.log 2 n`, `m < 2^(n₁+1)`, and
`x ∈ [m / 2^(n₁+1), (m+1) / 2^(n₁+1))`, we have `wal_k(x) = wal_{m'}(y_k)` where
`m' = revBinary (n₁ + 1) m = m_{n₁} + m_{n₁-1} 2 + ⋯ + m_0 2^{n₁}`. -/
theorem walshFn_eq_walshFn_revBinary_vanDerCorput {n m k : ℕ}
    (hm : m < 2 ^ (Nat.log 2 n + 1)) (hk : k < n) {x : ℝ}
    (hx1 : (m : ℝ) / (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ x)
    (hx2 : x < ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 n + 1)) :
    walshFn k x = walshFn (revBinary (Nat.log 2 n + 1) m) (vanDerCorput k) := by
  set M : ℕ := Nat.log 2 n + 1
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hm1 : m + 1 ≤ 2 ^ M := hm
  have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨le_trans (by positivity) hx1,
      hx2.trans_le ((div_le_one h2M).2 (by exact_mod_cast hm1))⟩
  have hn_lt : n < 2 ^ M := Nat.lt_pow_succ_log_self one_lt_two n
  have hk_lt : k < 2 ^ M := hk.trans hn_lt
  have hm'_lt : revBinary M m < 2 ^ M := revBinary_lt M m
  rw [walshFn_eq_neg_one_pow_sum hk_lt hx_mem,
    walshFn_eq_neg_one_pow_sum hm'_lt (vanDerCorput_mem_Ico k)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjM : j < M := Finset.mem_range.1 hj
  have hdx : QMC.realDigit 2 x j = QMC.digit 2 m (M - 1 - j) :=
    QMC.realDigit_of_mem_cell one_lt_two hjM (by simpa using hx1) (by simpa using hx2)
  rw [hdx, digit_revBinary hjM, realDigit_vanDerCorput, mul_comm]

/-- Intermediate dyadic-cell decomposition of `D_n^*(Y^{vdC})` (`main.tex` L145): for `1 ≤ n` with
`n₁ = Nat.log 2 n`, `D_n^*(Y^{vdC})` splits over `[m 2^{-n₁-1}, (m+1) 2^{-n₁-1})`. -/
theorem vanDerCorputStarDisc_eq_sum_integral_dyadic {n : ℕ} (hn : 1 ≤ n) :
    vanDerCorputStarDisc n =
      ∑ m ∈ Finset.range (2 ^ (Nat.log 2 n + 1)),
        ∫ x in ((m : ℝ) / (2 : ℝ) ^ (Nat.log 2 n + 1))..
            (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 n + 1)),
          |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x| := by
  set M : ℕ := Nat.log 2 n + 1
  set N : ℕ := 2 ^ M
  have hN : 0 < N := pow_pos two_pos M
  have hint0 : IntervalIntegrable
      (fun x ↦ |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x|) volume 0 1 := by
    have hsum : (fun x ↦ ∑ k ∈ Finset.range n, walshFn k x) = ∑ k ∈ Finset.range n, walshFn k := by
      ext x; simp
    have hint_sum : IntervalIntegrable (fun x ↦ ∑ k ∈ Finset.range n, walshFn k x) volume 0 1 := by
      rw [hsum]
      exact IntervalIntegrable.sum (Finset.range n) fun k _ ↦ intervalIntegrable_walshFn k
    exact (hint_sum.const_mul (1 / (n : ℝ))).abs
  have hint_sub : ∀ c < N, IntervalIntegrable
      (fun x ↦ |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x|)
      volume ((c : ℝ) / N) (((c + 1 : ℕ) : ℝ) / N) := by
    intro c hc
    have hle : (c : ℝ) / N ≤ ((c + 1 : ℕ) : ℝ) / N := by gcongr; omega
    refine hint0.mono_set ?_
    rw [Set.uIcc_of_le hle, Set.uIcc_of_le zero_le_one]
    exact fun x hx ↦ ⟨le_trans (by positivity) hx.1,
      hx.2.trans ((div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hc))⟩
  rw [vanDerCorputStarDisc_eq_integral_walsh_avg hn, QMC.intervalIntegral_unit_eq_sum hN hint_sub]
  simp [N, M]

/-- Second new Walsh representation of the star discrepancy of the van der Corput sequence
(`main.tex` L149): for `1 ≤ n` with `n₁ = Nat.log 2 n`,
`D_n^*(Y^{vdC}) = (1 / 2^{n₁+1}) ∑_{m'=0}^{2^{n₁+1}-1} |(1/n) ∑_{k=0}^{n-1} wal_{m'}(y_k)|`. -/
theorem vanDerCorputStarDisc_eq_sum_walsh_revBinary {n : ℕ} (hn : 1 ≤ n) :
    vanDerCorputStarDisc n =
      (1 / (2 : ℝ) ^ (Nat.log 2 n + 1)) *
        ∑ m' ∈ Finset.range (2 ^ (Nat.log 2 n + 1)),
          |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn m' (vanDerCorput k)| := by
  set M : ℕ := Nat.log 2 n + 1
  have hcell : ∀ m ∈ Finset.range (2 ^ M),
      ∫ x in ((m : ℝ) / (2 : ℝ) ^ M)..(((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M),
          |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x| =
        (1 / (2 : ℝ) ^ M) *
          |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn (revBinary M m) (vanDerCorput k)| := by
    intro m hm
    have hm_lt : m < 2 ^ M := Finset.mem_range.1 hm
    have hle : (m : ℝ) / (2 : ℝ) ^ M ≤ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by gcongr; omega
    have hEq : Set.EqOn (fun x ↦ |(1 / (n : ℝ)) * ∑ k ∈ Finset.range n, walshFn k x|)
        (fun _ ↦ |(1 / (n : ℝ)) *
          ∑ k ∈ Finset.range n, walshFn (revBinary M m) (vanDerCorput k)|)
        (Set.Ico ((m : ℝ) / (2 : ℝ) ^ M) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)) := by
      intro x hx
      dsimp only
      congr 2
      exact Finset.sum_congr rfl fun k hk ↦
        walshFn_eq_walshFn_revBinary_vanDerCorput hm_lt (Finset.mem_range.1 hk) hx.1 hx.2
    rw [intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico hEq, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le hle]
    congr 1
    push_cast
    ring
  rw [vanDerCorputStarDisc_eq_sum_integral_dyadic hn, Finset.sum_congr rfl hcell,
    ← Finset.mul_sum]
  congr 1
  exact Finset.sum_nbij' (revBinary M) (revBinary M)
    (fun _ _ ↦ Finset.mem_range.2 (revBinary_lt M _))
    (fun _ _ ↦ Finset.mem_range.2 (revBinary_lt M _))
    (fun k hk ↦ revBinary_revBinary (Finset.mem_range.1 hk))
    (fun k hk ↦ revBinary_revBinary (Finset.mem_range.1 hk))
    (fun _ _ ↦ rfl)

/-! ### 4. Béjian–Faure Nearest-Integer Series and Generating Function for `d_n` -/

/-- Exact value `d_1 = 1` (`main.tex` L156). -/
theorem vanDerCorputNonnormDisc_one : vanDerCorputNonnormDisc 1 = 1 := by
  rw [vanDerCorputNonnormDisc_eq_walshLebesgueConst, walshLebesgueConst_one]

/-- Béjian–Faure nearest-integer series for `D_n^*(Y^{vdC})` (`main.tex` L153):
`D_n^*(Y^{vdC}) = (∑_{r=1}^∞ ‖n / 2^r‖) / n` for all `n : ℕ`. -/
theorem vanDerCorputStarDisc_eq_nearestIntDyadicSum_div (n : ℕ) :
    vanDerCorputStarDisc n = nearestIntDyadicSum n / (n : ℝ) := by
  rw [vanDerCorputStarDisc_def, seqStarDisc_def, ← vanDerCorputNonnormDisc_def,
    vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self]

/-- Finite Béjian–Faure nearest-integer truncation for `D_n^*(Y^{vdC})` (`main.tex` L153–155):
whenever `1 ≤ n ≤ 2 ^ m`, `D_n^*(Y^{vdC}) = (∑_{r=1}^m ‖n / 2^r‖ + n / 2^m) / n`. -/
theorem vanDerCorputStarDisc_eq_nearestIntDyadicSum_finset_div {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) :
    vanDerCorputStarDisc n =
      (∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) +
        (n : ℝ) / (2 : ℝ) ^ m) / (n : ℝ) := by
  rw [vanDerCorputStarDisc_eq_nearestIntDyadicSum_div n, nearestIntDyadicSum_eq_finset hn hnm]

/-- Finite Béjian–Faure nearest-integer truncation transferred to `L_n` (`main.tex` L153–155):
whenever `1 ≤ n ≤ 2 ^ m`, `L_n = ∑_{r=1}^m ‖n / 2^r‖ + n / 2^m`. -/
theorem walshLebesgueConst_eq_nearestIntDyadicSum_finset {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) :
    walshLebesgueConst n =
      ∑ r ∈ Finset.range m, Real.distInt ((n : ℝ) / (2 : ℝ) ^ (r + 1)) +
        (n : ℝ) / (2 : ℝ) ^ m := by
  rw [walshLebesgueConst_eq_nearestIntDyadicSum, nearestIntDyadicSum_eq_finset hn hnm]

/-- Direct derivation of Fine's recursion `L_{2n} = L_n` from the Béjian–Faure series
(`main.tex` L156). -/
theorem walshLebesgueConst_two_mul_of_nearestInt (n : ℕ) :
    walshLebesgueConst (2 * n) = walshLebesgueConst n := by
  rw [walshLebesgueConst_eq_nearestIntDyadicSum, walshLebesgueConst_eq_nearestIntDyadicSum,
    nearestIntDyadicSum_two_mul]

/-- Direct derivation of Fine's recursion `L_{2n+1} = (1 + L_n + L_{n+1})/2` from the
Béjian–Faure series (`main.tex` L156). -/
theorem walshLebesgueConst_two_mul_add_one_of_nearestInt (n : ℕ) :
    walshLebesgueConst (2 * n + 1) =
      (1 + walshLebesgueConst n + walshLebesgueConst (n + 1)) / 2 := by
  rw [walshLebesgueConst_eq_nearestIntDyadicSum, walshLebesgueConst_eq_nearestIntDyadicSum,
    walshLebesgueConst_eq_nearestIntDyadicSum, nearestIntDyadicSum_two_mul_add_one]

/-- Generating function for `d_n` on the complex unit disc (`main.tex` L158):
`∑_{n=1}^∞ d_n z^n = (1/2) (z/(1-z)^2) ∑_{k=0}^∞ (1/2^k) (1 - z^(2^k))/(1 + z^(2^k))`
for all `z : ℂ` with `‖z‖ < 1`. -/
theorem vanDerCorputNonnormDisc_genFun_complex {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (vanDerCorputNonnormDisc (n + 1) : ℂ) * z ^ (n + 1))
      ((1 / 2 : ℂ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    walshLebesgueConst_genFun_complex hz

/-- Generating function for `d_n` on `‖z‖ < 1` starting at `n = 0`. -/
theorem vanDerCorputNonnormDisc_genFun_complex_from_zero {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (vanDerCorputNonnormDisc n : ℂ) * z ^ n)
      ((1 / 2 : ℂ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℂ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    walshLebesgueConst_genFun_complex_from_zero hz

/-- Real-variable generating function for `d_n` (`main.tex` L158, `|z| < 1`). -/
theorem vanDerCorputNonnormDisc_genFun_real {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ vanDerCorputNonnormDisc (n + 1) * z ^ (n + 1))
      ((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    walshLebesgueConst_genFun_real hz

/-- Real-variable generating function for `d_n` starting at `n = 0` (`|z| < 1`). -/
theorem vanDerCorputNonnormDisc_genFun_real_from_zero {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ vanDerCorputNonnormDisc n * z ^ n)
      ((1 / 2 : ℝ) * (z / (1 - z) ^ 2) *
        ∑' k : ℕ, (1 / (2 : ℝ) ^ k) * ((1 - z ^ (2 ^ k)) / (1 + z ^ (2 ^ k)))) := by
  simpa only [vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    walshLebesgueConst_genFun_real_from_zero hz

/-! ### 5. Central Limit Theorem and Astashkin–Semenov Transfers to `L_n` -/

/-- Central limit theorem for the Walsh Lebesgue constants `L_n` (`main.tex` L160–164):
for every `y : ℝ`,
`#{n < N : L_n ≤ log n / (4 log 2) + (y/4) √(log n / (3 log 2))} / N → Φ(y)`. -/
theorem walshLebesgueConst_clt (y : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y)) := by
  simpa only [← vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    vanDerCorputNonnormDisc_clt y

/-- Explicit integral Gaussian CDF form of the central limit theorem for `L_n`
(`main.tex` L161–163). -/
theorem walshLebesgueConst_clt_integral (y : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ)))
      Filter.atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic y, Real.exp (-t ^ 2 / 2))) := by
  rw [← cdf_gaussianReal_zero_one_eq_integral]
  exact walshLebesgueConst_clt y

/-- Positive-index (`1 ≤ n < N`, avoiding `log 0`) central limit theorem for `L_n`. -/
theorem walshLebesgueConst_clt_Ico (y : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.Ico 1 N)).card : ℝ) / (N : ℝ)))
      Filter.atTop (nhds (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y)) := by
  have hclt := walshLebesgueConst_clt y
  have hdiff : Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.range N)).card : ℝ) / (N : ℝ) -
      ((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.Ico 1 N)).card : ℝ) / (N : ℝ)))
      atTop (𝓝 0) := by
    let P : ℕ → Prop := fun n ↦ walshLebesgueConst n ≤
      Real.log (n : ℝ) / (4 * Real.log 2) +
        (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2))
    have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
    · rw [sub_nonneg]
      have hsub0 : @Finset.filter ℕ P (Classical.decPred _) (Finset.Ico 1 N) ⊆
          @Finset.filter ℕ P (Classical.decPred _) (Finset.range N) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hk.1.2, hk.2⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub0)
        (Nat.cast_nonneg N)
    · rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      by_cases hN : N = 0
      · subst hN; simp
      · have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hsub : (@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)) ⊆
            insert 0 (@Finset.filter ℕ P (Classical.decPred _) (Finset.Ico 1 N)) := by
          intro k hk
          rw [Finset.mem_filter, hsplit, Finset.mem_insert] at hk
          rcases hk.1 with rfl | hkIco
          · exact Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hkIco, hk.2⟩)
        have hcard : (@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card ≤
            (@Finset.filter ℕ P (Classical.decPred _) (Finset.Ico 1 N)).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hcardR :
            ((@Finset.filter ℕ P (Classical.decPred _) (Finset.range N)).card : ℝ) ≤
              ((@Finset.filter ℕ P (Classical.decPred _) (Finset.Ico 1 N)).card : ℝ) + 1 := by
          exact_mod_cast hcard
        linarith
  simpa using hclt.sub hdiff

/-- Positive-index (`1 ≤ n < N`) integral Gaussian CDF form of the CLT for `L_n`. -/
theorem walshLebesgueConst_clt_Ico_integral (y : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((@Finset.filter ℕ (fun n : ℕ ↦
        walshLebesgueConst n ≤
          Real.log (n : ℝ) / (4 * Real.log 2) +
            (y / 4) * Real.sqrt (Real.log (n : ℝ) / (3 * Real.log 2)))
        (Classical.decPred _) (Finset.Ico 1 N)).card : ℝ) / (N : ℝ)))
      Filter.atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic y, Real.exp (-t ^ 2 / 2))) := by
  rw [← cdf_gaussianReal_zero_one_eq_integral]
  exact walshLebesgueConst_clt_Ico y

/-- **Astashkin–Semenov Theorem 5 Item 1** (`[AS2, Theorem 5]`, `main.tex` L168) for `L_n`:
for Lebesgue-a.e. `t ∈ [0, 1]`, `L_{n_t(m)} / log n_t(m) → 1 / (4 log 2)`. -/
theorem walshLebesgueConst_astashkin_ae_tendsto :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), Filter.Tendsto (fun m : ℕ ↦
      walshLebesgueConst (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
      Filter.atTop (nhds (1 / (4 * Real.log 2))) := by
  simpa only [← vanDerCorputNonnormDisc_eq_walshLebesgueConst] using astashkin_ae_tendsto

/-- **Astashkin–Semenov Theorem 5 Item 2** (`[AS2, Theorem 5]`, `main.tex` L169) for `L_n`:
for every dyadic rational `t ∈ [0, 1]`, `L_{n_t(m)} / log n_t(m) → 0`. -/
theorem walshLebesgueConst_astashkin_dyadic_tendsto {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_dyad : ∃ q ∈ Dynamics.dyadicRationals, (q : ℝ) = t) :
    Filter.Tendsto (fun m : ℕ ↦
      walshLebesgueConst (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [← vanDerCorputNonnormDisc_eq_walshLebesgueConst] using
    astashkin_dyadic_tendsto ht ht_dyad

/-- **Astashkin–Semenov Theorem 5 Item 3** (`[AS2, Theorem 5]`, `main.tex` L170) for `L_n`:
there exists a dense subset `A ⊆ [0, 1]` on which
`liminf L_{n_t(m)} / log n_t(m) = 0` and `limsup L_{n_t(m)} / log n_t(m) = 1 / (3 log 2)`. -/
theorem walshLebesgueConst_astashkin_dense_extremal :
    ∃ A ⊆ Set.Icc (0 : ℝ) 1,
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ A, a ≤ t ∧ t ≤ b) ∧
      Dense (Subtype.val ⁻¹' A : Set (Set.Icc (0 : ℝ) 1)) ∧
      ∀ t ∈ A, Filter.liminf (fun m : ℕ ↦
          walshLebesgueConst (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
          Filter.atTop = 0 ∧
        Filter.limsup (fun m : ℕ ↦
          walshLebesgueConst (astashkinIndex t m) / Real.log (astashkinIndex t m : ℝ))
          Filter.atTop = 1 / (3 * Real.log 2) := by
  simpa only [← vanDerCorputNonnormDisc_eq_walshLebesgueConst] using astashkin_dense_extremal

end Papers.arxiv_2412_03164
