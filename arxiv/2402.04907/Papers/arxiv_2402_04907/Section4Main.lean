module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brigt Håvardstun, Jan Kratochvíl, Joakim
   Sunde, Jan Arne Telle, "On a Combinatorial Problem Arising in Machine Teaching",
   arXiv:2402.04907, https://arxiv.org/abs/2402.04907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04907.Section3
public import Papers.arxiv_2402_04907.Section4Binomial
public import Papers.arxiv_2402_04907.Section4Bijection

/-!
# Binomial Sum Inequalities, Theorem 3.1, and Main Optimality Theorem

This module completes the formalization of *On a Combinatorial Problem Arising in Machine
Teaching* (`arXiv:2402.04907`), proving Lemma 4.7, Theorem 3.1
(`\label{conjecture_A}`, repaired to `2 ≤ k`), and Theorem 2.1,
together with compiling witnesses at `k = 1` for the empty-range errata in Theorem 3.1 and
Lemma 3.3, and a concrete non-vacuity check on `H_{3,5}`.

## Main declarations

* `Papers.arxiv_2402_04907.sum_intChoose_ge_sum_pred`,
  `Papers.arxiv_2402_04907.sum_intChoose_ge_sum_pred_sub_one`: Lemma 4.7.
* `Papers.arxiv_2402_04907.conjecture_A_pointwise`, `Papers.arxiv_2402_04907.conjecture_A`:
  Theorem 3.1 (`\label{conjecture_A}`, for `2 ≤ k`).
* `Papers.arxiv_2402_04907.main_theorem`: Theorem 2.1, proving
  `m_q(n, k) = h_q(n, k)` for all positive integers `q ≤ n` and `k ≤ 2 ^ n`.
* `Papers.arxiv_2402_04907.conjecture_A_empty_range_at_one`,
  `Papers.arxiv_2402_04907.m_recurrence_empty_range_at_one`: `k = 1` empty-domain errata
  witnesses for Theorem 3.1 and Lemma 3.3.

## Source correspondence

* `main.tex`:
  * `\label{finally}`: `sum_intChoose_ge_sum_pred`, `sum_intChoose_ge_sum_pred_sub_one`.
  * `\label{conjecture_A}`: `conjecture_A_pointwise`, `conjecture_A`.
  * `\label{main_theorem}`: `main_theorem`.

## Formalization Notes

* `\label{conjecture_A}` and `\label{m_reccurence}` include `k = 1` where the minimization
  interval `[⌈k / 2⌉, k - 1] = [1, 0]` is empty; repaired by requiring `2 ≤ k`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04907

section LemmaFinally

private lemma sum_Icc_equiv_le {A B : Finset ℕ} (θ : A ≃ B) (f g : ℕ → ℕ)
    (hfg : ∀ x : A, g (θ x).1 ≤ f x.1) :
    ∑ y ∈ B, g y ≤ ∑ x ∈ A, f x := by
  rw [← Finset.sum_attach B g, ← Finset.sum_attach A f,
    ← Finset.univ_eq_attach, ← Finset.univ_eq_attach]
  have hcomp : ∑ y : B, g y.1 = ∑ x : A, g (θ x).1 :=
    (Equiv.sum_comp θ (fun y : B ↦ g y.1)).symm
  rw [hcomp]
  exact Finset.sum_le_sum fun x _ ↦ hfg x

/-- First binomial-sum inequality for shifted intervals: for any `q, n, x, j : ℕ` with `1 ≤ j`
and `j ≤ x`,
`∑ i ∈ [x - j, x - 1], C(n - 1 - |i|, q - 1 - |i|) ≤ ∑ i ∈ [x, x + j - 1], C(n - |i|, q - |i|)`.
-/
theorem sum_intChoose_ge_sum_pred {q n x j : ℕ} (hj : 1 ≤ j) (hjx : j ≤ x) :
    ∑ i ∈ Finset.Icc (x - j) (x - 1),
        intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) ≤
      ∑ i ∈ Finset.Icc x (x + j - 1),
        intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)) := by
  obtain ⟨θ, hθ⟩ := hammingWeight_shift_bijection_one hj hjx
  refine sum_Icc_equiv_le θ
    (fun i ↦ intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)))
    (fun i ↦ intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)))
    fun i ↦ ?_
  exact intChoose_sub_one_le_of_sub_one_le (hθ i)

/-- Second binomial-sum inequality for shifted intervals: for any `q, n, x, j : ℕ` with `1 ≤ j`
and `j + 1 ≤ x`,
`∑ i ∈ [x - j - 1, x - 2], C(n - 1 - |i|, q - 1 - |i|) ≤ ∑ i ∈ [x, x + j - 1], C(n - |i|, q - |i|)`.
-/
theorem sum_intChoose_ge_sum_pred_sub_one {q n x j : ℕ} (hj : 1 ≤ j) (hjx : j + 1 ≤ x) :
    ∑ i ∈ Finset.Icc (x - j - 1) (x - 2),
        intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)) ≤
      ∑ i ∈ Finset.Icc x (x + j - 1),
        intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)) := by
  obtain ⟨θ, hθ⟩ := hammingWeight_shift_bijection_two hj hjx
  refine sum_Icc_equiv_le θ
    (fun i ↦ intChoose ((n : ℤ) - (i.popcount : ℤ)) ((q : ℤ) - (i.popcount : ℤ)))
    (fun i ↦ intChoose ((n : ℤ) - 1 - (i.popcount : ℤ)) ((q : ℤ) - 1 - (i.popcount : ℤ)))
    fun i ↦ ?_
  exact intChoose_sub_one_le_of_sub_one_le (hθ i)

end LemmaFinally

section TheoremConjectureA

/-- Pointwise sufficient-condition inequality: for `1 ≤ q ≤ n` and `2 ≤ k ≤ 2 ^ n`, every
`y ∈ [⌈k / 2⌉, k - 1]` satisfies
`h_q(n, ⌈k / 2⌉) + h_{q - 1}(n - 1, ⌊k / 2⌋) ≤ h_q(n, y) + h_{q - 1}(n - 1, k - y)`. -/
theorem conjecture_A_pointwise {q n k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (hk : 2 ≤ k) (hk_le : k ≤ 2 ^ n) {y : ℕ}
    (hy : y ∈ Finset.Icc ((k + 1) / 2) (k - 1)) :
    canonicalProjSum q n ((k + 1) / 2) + canonicalProjSum (q - 1) (n - 1) (k / 2) ≤
      canonicalProjSum q n y + canonicalProjSum (q - 1) (n - 1) (k - y) := by
  rw [Finset.mem_Icc] at hy
  set x : ℕ := (k + 1) / 2
  by_cases hyx : y = x
  · subst hyx
    have hkx : k - x = k / 2 := by omega
    rw [hkx]
  · have hy_gt : x < y := lt_of_le_of_ne hy.1 (Ne.symm hyx)
    let j : ℕ := y - x
    have hj : 1 ≤ j := by omega
    have hy_eq : x + j = y := by omega
    have hxj_le : x + j ≤ 2 ^ n := by omega
    have hn_pos : 1 ≤ n := by omega
    have hpow_half : 2 ^ (n - 1) = 2 ^ n / 2 := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      omega
    have hadd := canonicalProjSum_add_rows_Icc (q := q) (n := n) (x := x) (j := j) hj hxj_le
    rw [hy_eq] at hadd
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hx_eq : x = m := by omega
      have hhalf_eq : (m + m) / 2 = m := by omega
      have hx_le_pow : x ≤ 2 ^ (n - 1) := by omega
      have hjx : j ≤ x := by omega
      have hsub := canonicalProjSum_sub_rows_Icc_add hq hqn hj hjx hx_le_pow
      have hfin := sum_intChoose_ge_sum_pred (q := q) (n := n) hj hjx
      rw [show x + j - 1 = y - 1 from by omega] at hfin
      rw [hhalf_eq, ← hx_eq]
      rw [show x + x - y = x - j from by omega]
      omega
    · have hx_eq : x = m + 1 := by omega
      have hhalf_eq : (2 * m + 1) / 2 = m := by omega
      have hx_sub_one_eq : x - 1 = m := by omega
      have hx_sub_one_le_pow : x - 1 ≤ 2 ^ (n - 1) := by omega
      have hjx : j + 1 ≤ x := by omega
      have hsub := canonicalProjSum_sub_sub_one_rows_add hq hqn hj (by omega) hx_sub_one_le_pow
      have hfin := sum_intChoose_ge_sum_pred_sub_one (q := q) (n := n) hj hjx
      rw [show x + j - 1 = y - 1 from by omega] at hfin
      rw [hhalf_eq, ← hx_sub_one_eq]
      rw [show 2 * (x - 1) + 1 - y = x - j - 1 from by omega]
      omega

/-- Minimization identity for the canonical projection sums: for `1 ≤ q ≤ n` and `2 ≤ k ≤ 2 ^ n`,
the minimum of `h_q(n, x) + h_{q - 1}(n - 1, k - x)` over `⌈k / 2⌉ ≤ x ≤ k - 1` is attained at
`x = ⌈k / 2⌉`. -/
theorem conjecture_A {q n k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (hk : 2 ≤ k) (hk_le : k ≤ 2 ^ n) :
    (Finset.Icc ((k + 1) / 2) (k - 1)).inf' (Icc_ceil_half_sub_one_nonempty hk)
        (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) =
      canonicalProjSum q n ((k + 1) / 2) + canonicalProjSum (q - 1) (n - 1) (k / 2) := by
  refine le_antisymm ?_ ?_
  · have hmem : (k + 1) / 2 ∈ Finset.Icc ((k + 1) / 2) (k - 1) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.inf'_le
      (fun x ↦ canonicalProjSum q n x + canonicalProjSum (q - 1) (n - 1) (k - x)) hmem
    rwa [show k - (k + 1) / 2 = k / 2 by omega] at hle
  · exact Finset.le_inf' (Icc_ceil_half_sub_one_nonempty hk) _
      (fun y hy ↦ conjecture_A_pointwise hq hqn hk hk_le hy)

end TheoremConjectureA

section MainTheorem

/-- Optimality of the canonical binary-representation matrix: for any positive integers `q, n, k`
with `q ≤ n` and `k ≤ 2 ^ n`, `canonicalMatrix n k` minimizes `projUniqueRowSum q M` over
`distinctRowMatrices n k`, i.e. `minProjUniqueRowSum q n k = canonicalProjSum q n k`. -/
theorem main_theorem {q n k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hqn : q ≤ n) (hkn : k ≤ 2 ^ n) :
    minProjUniqueRowSum q n k = canonicalProjSum q n k :=
  main_of_sufficient_condition_forall
    (fun _ _ _ hq' hqn' hk' hk_le' _ hy ↦ conjecture_A_pointwise hq' hqn' hk' hk_le' hy)
    hq hqn hk hkn

/-- Concrete non-vacuity check on the non-degenerate intended-domain matrix `H_{3,5}` with
`q = 2, n = 3, k = 5`: `canonicalMatrix 3 5 ∈ distinctRowMatrices 3 5` and
`minProjUniqueRowSum 2 3 5 = canonicalProjSum 2 3 5`. -/
theorem main_theorem_two_three_five :
    canonicalMatrix 3 5 ∈ distinctRowMatrices 3 5 ∧
      minProjUniqueRowSum 2 3 5 = canonicalProjSum 2 3 5 ∧
      canonicalProjSum 2 3 5 = canonicalProjSum 2 3 4 + 2 :=
  ⟨canonicalMatrix_three_five_mem,
    main_theorem (by omega) (by omega) (by omega) (by decide),
    canonicalProjSum_two_three_five_eq⟩

end MainTheorem

section ErrataWitnesses

/-- Witness at `(q, n, k) = (1, 1, 1)` showing the `WithTop ℕ` minimization over `[⌈k / 2⌉, k - 1]`
of `h_q(n, x) + h_{q - 1}(n - 1, k - x)` fails at `k = 1`: `1 ≤ q ≤ n` and `1 ≤ k ≤ 2 ^ n`, yet
the index interval is empty, so its `WithTop ℕ` infimum is `⊤` while the RHS equals `1`. -/
theorem conjecture_A_empty_range_at_one :
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ^ 1 ∧
      Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1) = ∅ ∧
      (Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1)).inf
        (fun x ↦ ((canonicalProjSum 1 1 x + canonicalProjSum 0 0 (1 - x) : ℕ) : WithTop ℕ)) ≠
        ((canonicalProjSum 1 1 ((1 + 1) / 2) + canonicalProjSum 0 0 (1 / 2) : ℕ) : WithTop ℕ) := by
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, by decide, ?_⟩
  have hIcc : Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1) = ∅ := by decide
  rw [hIcc, Finset.inf_empty]
  exact WithTop.top_ne_coe

/-- Witness at `(q, n, k) = (1, 1, 1)` showing the `WithTop ℕ` minimization over `[⌈k / 2⌉, k - 1]`
of `m_q(n, x) + m_{q - 1}(n - 1, k - x)` fails at `k = 1`: `1 ≤ q ≤ n` and `1 ≤ k ≤ 2 ^ n`, yet
the index interval is empty, so in `WithTop ℕ` the RHS infimum is `⊤` while `m_1(1, 1) = 1 < ⊤`. -/
theorem m_recurrence_empty_range_at_one :
    1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 1 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 ^ 1 ∧
      Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1) = ∅ ∧
      (minProjUniqueRowSum 1 1 1 : WithTop ℕ) <
        (Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1)).inf
          (fun x ↦ ((minProjUniqueRowSum 1 1 x + minProjUniqueRowSum 0 0 (1 - x) : ℕ) :
            WithTop ℕ)) := by
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, by decide, ?_⟩
  have hIcc : Finset.Icc (((1 : ℕ) + 1) / 2) (1 - 1) = ∅ := by decide
  rw [hIcc, Finset.inf_empty, minProjUniqueRowSum_one_row, Nat.choose_self]
  exact WithTop.coe_lt_top 1

end ErrataWitnesses

end Papers.arxiv_2402_04907
