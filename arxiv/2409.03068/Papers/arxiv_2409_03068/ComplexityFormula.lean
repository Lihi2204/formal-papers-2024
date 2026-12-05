module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2409_03068.Recursions

/-!
# Simplified Complexity Recursions and Closed-Form Pattern Complexity Formula

This module derives the simplified parity recursions for the square pattern complexity `A_n`
(`patternComplexity n`) of the 2-dimensional paperfolding sequence from the phase-split `termA`
and `termB` recursion systems, and proves the closed-form formula for `A_n` across `ℕ`, `ℤ`, and
`ℝ` in Lean under standard Lean axioms:

1. Secondary phase-count equalities `a_{1,2}(2n) = a_{2,1}(2n) = a_{2,2}(2n)` and
   `a_{1,1}(2n + 1) = b_{1,2}(2n + 1)` for all `n ≥ 1`.
2. Constant-offset `+ 4` phase relations `a_{1,1}(2n) + 4 = a_{1,2}(2n)` and
   `a_{2,1}(2n + 1) + 4 = b_{2,2}(2n + 1)` for all `n ≥ 1`.
3. Simplified even and odd complexity recursions `A_{2n} = 4 A_n + 12` and
   `A_{2n + 1} = 2 A_n + 2 A_{n + 1}` for all `n ≥ 3`, together with the complete recursion
   system including `A_1` through `A_5`.
4. Exact closed-form solution `A_1 = 4`, `A_2 = 68`, and
   `A_n = 12 n^2 + 24 n · 2^α - 16 · 4^α - 4` for `n ≥ 3` where `α = ⌊log_2 (n - 1)⌋`, proved
   free of truncated-subtraction underflow in `ℕ` and stated over `ℕ`, `ℤ`, and `ℝ`.

## Main declarations

* `Papers.«arxiv-2409.03068».termA_one_two_two_mul_eq_two_one`,
  `Papers.«arxiv-2409.03068».termA_two_one_two_mul_eq_two_two`,
  `Papers.«arxiv-2409.03068».termA_one_one_two_mul_add_one_eq_termB`,
  `Papers.«arxiv-2409.03068».second_abc_equalities`
* `Papers.«arxiv-2409.03068».termA_one_one_two_mul_add_four`,
  `Papers.«arxiv-2409.03068».termA_two_one_two_mul_add_one_add_four`,
  `Papers.«arxiv-2409.03068».termA_plus_four_equalities`
* `Papers.«arxiv-2409.03068».termA_one_one_two_mul_eq_patternComplexity`,
  `Papers.«arxiv-2409.03068».patternComplexity_two_mul`,
  `Papers.«arxiv-2409.03068».patternComplexity_two_mul_add_one`,
  `Papers.«arxiv-2409.03068».patternComplexity_recursion_system`
* `Papers.«arxiv-2409.03068».floor_logb_two_sub_one`,
  `Papers.«arxiv-2409.03068».natFloor_logb_two_sub_one`,
  `Papers.«arxiv-2409.03068».patternComplexity_nat_formula_no_underflow`,
  `Papers.«arxiv-2409.03068».patternComplexity_eq_nat_formula`,
  `Papers.«arxiv-2409.03068».patternComplexity_int_eq`,
  `Papers.«arxiv-2409.03068».patternComplexity_real_eq`,
  `Papers.«arxiv-2409.03068».main_patternComplexity`

## Source correspondence

* Section 1: Theorem 1.1 (`\label{thm:main}`, `\label{eq:AnSolution}`) (`arXiv:2409.03068v1`).
* Section 6 (`\label{sec:proofofmainthm}`): Lemma 6.1 (`\label{lemma:second_abc_equalties}`),
  Lemma 6.2 (`\label{lemma:plus4}`), Lemma 6.3 (`\label{lemma:recAnEven}`), Lemma 6.4
  (`\label{lemma:recAnOdd}`), system `\label{eq:Aeqsys}`, and Proof of Theorem 1.1
  (`\label{eq:SolvingAnOdd}`) (`arXiv:2409.03068v1`).
-/

public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Secondary Phase-Count Equalities -/

private theorem second_abc_equalities_aux :
    ∀ n : ℕ, 1 ≤ n →
      termA 1 2 (2 * n) = termA 2 1 (2 * n) ∧
        termA 2 1 (2 * n) = termA 2 2 (2 * n) ∧
        termA 1 1 (2 * n + 1) = termB 1 2 (2 * n + 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p := ⟨n / 2, by omega⟩
        have hp1 : 1 ≤ p := by omega
        obtain ⟨ih1, _, ih3⟩ := ih p (by omega) hp1
        have h12 := termA_one_two_four_mul hp1
        have h21 := termA_two_one_four_mul hp1
        have h22 := termA_two_two_four_mul hp1
        have ha41 := termA_one_one_four_mul_add_one hp1
        have hb41 := termB_one_two_four_mul_add_one hp1
        rw [show 2 * (2 * p) = 4 * p by omega]
        omega
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p + 1 := ⟨n / 2, by omega⟩
        have hp1 : 1 ≤ p := by omega
        obtain ⟨_, _, ih3⟩ := ih p (by omega) hp1
        obtain ⟨ih1_succ, _, _⟩ := ih (p + 1) (by omega) (by omega)
        rw [show 2 * (p + 1) = 2 * p + 2 by omega] at ih1_succ
        have h12 := termA_one_two_four_mul_add_two hp1
        have h21 := termA_two_one_four_mul_add_two hp1
        have h22 := termA_two_two_four_mul_add_two hp1
        have ha43 := termA_one_one_four_mul_add_three hp1
        have hb43 := termB_one_two_four_mul_add_three hp1
        rw [show 2 * (2 * p + 1) = 4 * p + 2 by omega, show 4 * p + 2 + 1 = 4 * p + 3 by omega]
        omega

/-- For every `n ≥ 1`, the `(1, 2)` and `(2, 1)` square phase counts agree at `2 * n`. -/
theorem termA_one_two_two_mul_eq_two_one {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (2 * n) = termA 2 1 (2 * n) :=
  (second_abc_equalities_aux n hn).1

/-- For every `n ≥ 1`, the `(2, 1)` and `(2, 2)` square phase counts agree at `2 * n`. -/
theorem termA_two_one_two_mul_eq_two_two {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (2 * n) = termA 2 2 (2 * n) :=
  (second_abc_equalities_aux n hn).2.1

/-- For every `n ≥ 1`, `a_{1,1}(2n + 1) = b_{1,2}(2n + 1)`. -/
theorem termA_one_one_two_mul_add_one_eq_termB {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (2 * n + 1) = termB 1 2 (2 * n + 1) :=
  (second_abc_equalities_aux n hn).2.2

/-- Bundled secondary phase-count equalities `a_{1,2}(2n) = a_{2,1}(2n) = a_{2,2}(2n)` and
`a_{1,1}(2n + 1) = b_{1,2}(2n + 1)` for `n ≥ 1`. -/
theorem second_abc_equalities {n : ℕ} (hn : 1 ≤ n) :
    termA 1 2 (2 * n) = termA 2 1 (2 * n) ∧
      termA 2 1 (2 * n) = termA 2 2 (2 * n) ∧
      termA 1 1 (2 * n + 1) = termB 1 2 (2 * n + 1) :=
  second_abc_equalities_aux n hn

/-! ### 2. Constant-Offset `+ 4` Phase Relations -/

private theorem termA_plus_four_equalities_aux :
    ∀ n : ℕ, 1 ≤ n →
      termA 1 1 (2 * n) + 4 = termA 1 2 (2 * n) ∧
        termA 2 1 (2 * n + 1) + 4 = termB 2 2 (2 * n + 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p := ⟨n / 2, by omega⟩
        have hp1 : 1 ≤ p := by omega
        obtain ⟨ih_even, ih_odd⟩ := ih p (by omega) hp1
        obtain ⟨hs1, hs2, hs3⟩ := second_abc_equalities hp1
        have ha11_4p := termA_one_one_four_mul hp1
        have ha12_4p := termA_one_two_four_mul hp1
        have ha21_4p1 := termA_two_one_four_mul_add_one hp1
        have hb22_4p1 := termB_two_two_four_mul_add_one hp1
        have ha12_4p2 := termA_one_two_four_mul_add_two hp1
        have hext1 := termA_one_one_two_mul_add_two hp1
        have hext2 := termB_two_two_two_mul_sub_one (n := p + 1) (by omega)
        rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega,
          show 2 * (p + 1) = 2 * p + 2 by omega] at hext2
        rw [show 2 * (2 * p) = 4 * p by omega]
        omega
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p + 1 := ⟨n / 2, by omega⟩
        have hp1 : 1 ≤ p := by omega
        obtain ⟨_, ih_odd⟩ := ih p (by omega) hp1
        have hs3 := termA_one_one_two_mul_add_one_eq_termB hp1
        have hs1_succ := termA_one_two_two_mul_eq_two_one (n := p + 1) (by omega)
        rw [show 2 * (p + 1) = 2 * p + 2 by omega] at hs1_succ
        have ha11_4p2 := termA_one_one_four_mul_add_two hp1
        have ha21_4p1 := termA_two_one_four_mul_add_one hp1
        have ha12_4p2 := termA_one_two_four_mul_add_two hp1
        have ha21_4p3 := termA_two_one_four_mul_add_three hp1
        have hb22_4p3 := termB_two_two_four_mul_add_three hp1
        have hext1 := termA_one_one_two_mul_add_two hp1
        have hext2 := termB_two_two_two_mul_sub_one (n := p + 1) (by omega)
        rw [show 2 * (p + 1) - 1 = 2 * p + 1 by omega,
          show 2 * (p + 1) = 2 * p + 2 by omega] at hext2
        rw [show 2 * (2 * p + 1) = 4 * p + 2 by omega, show 4 * p + 2 + 1 = 4 * p + 3 by omega]
        omega

/-- Offset identity `a_{1,1}(2n) + 4 = a_{1,2}(2n)` for `n ≥ 1`. -/
theorem termA_one_one_two_mul_add_four {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (2 * n) + 4 = termA 1 2 (2 * n) :=
  (termA_plus_four_equalities_aux n hn).1

/-- Offset identity `a_{2,1}(2n + 1) + 4 = b_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termA_two_one_two_mul_add_one_add_four {n : ℕ} (hn : 1 ≤ n) :
    termA 2 1 (2 * n + 1) + 4 = termB 2 2 (2 * n + 1) :=
  (termA_plus_four_equalities_aux n hn).2

/-- Bundled `+ 4` phase relations `a_{1,1}(2n) + 4 = a_{1,2}(2n)` and
`a_{2,1}(2n + 1) + 4 = b_{2,2}(2n + 1)` for `n ≥ 1`. -/
theorem termA_plus_four_equalities {n : ℕ} (hn : 1 ≤ n) :
    termA 1 1 (2 * n) + 4 = termA 1 2 (2 * n) ∧
      termA 2 1 (2 * n + 1) + 4 = termB 2 2 (2 * n + 1) :=
  termA_plus_four_equalities_aux n hn

/-! ### 3. Even-Index Complexity Recursion -/

/-- For every `n ≥ 3`, the `(1, 1)` phase count at `2 * n` equals the square pattern complexity
`patternComplexity n`. -/
theorem termA_one_one_two_mul_eq_patternComplexity {n : ℕ} (hn : 3 ≤ n) :
    termA 1 1 (2 * n) = patternComplexity n := by
  rw [patternComplexity_eq_sum_termA hn]
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [show 2 * (2 * k) = 4 * k by omega, termA_one_one_four_mul (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hk : 1 ≤ k := by omega
    have h1 := termA_one_one_four_mul_add_two hk
    have h2 := termA_two_one_four_mul_add_one hk
    have h3 := termA_one_two_two_mul_add_one hk
    obtain ⟨h4, h5, _⟩ := second_abc_equalities hk
    have h6 := termA_one_one_two_mul_add_two hk
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by omega]
    omega

/-- Even-index complexity recursion `A_{2n} = 4 A_n + 12` for `n ≥ 3`. -/
theorem patternComplexity_two_mul {n : ℕ} (hn : 3 ≤ n) :
    patternComplexity (2 * n) = 4 * patternComplexity n + 12 := by
  have hsum := patternComplexity_eq_sum_termA (n := 2 * n) (by omega)
  obtain ⟨hs1, hs2, _⟩ := second_abc_equalities (n := n) (by omega)
  have hp4 := termA_one_one_two_mul_add_four (n := n) (by omega)
  have ha11 := termA_one_one_two_mul_eq_patternComplexity hn
  omega

/-! ### 4. Odd-Index Complexity Recursion and Full Recursion System -/

private theorem pc_five : patternComplexity 5 = 520 := by
  have hsum := patternComplexity_eq_sum_termA (n := 5) (by decide)
  have hrec := recursion_system_A (n := 1) (by decide)
  simp at hrec
  omega

private theorem pc_six : patternComplexity 6 = 748 := by
  rw [show 6 = 2 * 3 by rfl, patternComplexity_two_mul (by decide), patternComplexity_three]

private theorem pc_seven : patternComplexity 7 = 1000 := by
  have hsum := patternComplexity_eq_sum_termA (n := 7) (by decide)
  have hrec := recursion_system_A (n := 1) (by decide)
  simp at hrec
  omega

private theorem pc_nine : patternComplexity 9 = 1672 := by
  have hsum := patternComplexity_eq_sum_termA (n := 9) (by decide)
  have hrec1 := recursion_system_A (n := 1) (by decide)
  have hrec2 := recursion_system_A (n := 2) (by decide)
  simp at hrec1 hrec2
  omega

private theorem pc_eleven : patternComplexity 11 = 2536 := by
  have hsum := patternComplexity_eq_sum_termA (n := 11) (by decide)
  have hrec1 := recursion_system_A (n := 1) (by decide)
  have hrec2 := recursion_system_A (n := 2) (by decide)
  have hb5 := termA_one_one_two_mul_add_one_eq_termB (n := 2) (by decide)
  simp at hrec1 hrec2 hb5
  omega

private theorem termA_even_helpers {m : ℕ} (hm : 3 ≤ m) :
    termA 1 1 (2 * m) = patternComplexity m ∧
      termA 1 2 (2 * m) = patternComplexity m + 4 ∧
      termA 2 1 (2 * m) = patternComplexity m + 4 ∧
      termA 2 2 (2 * m) = patternComplexity m + 4 := by
  have h11 := termA_one_one_two_mul_eq_patternComplexity hm
  have hp4 := termA_one_one_two_mul_add_four (n := m) (by omega)
  obtain ⟨hs1, hs2, _⟩ := second_abc_equalities (n := m) (by omega)
  omega

private theorem termA_odd_bridge {p : ℕ} (hp : 3 ≤ p) :
    termA 1 2 (2 * p + 1) = patternComplexity p + 4 ∧
      termA 2 1 (2 * p + 1) = patternComplexity (p + 1) := by
  obtain ⟨_, _, _, h22⟩ := termA_even_helpers hp
  obtain ⟨h11_succ, _, _, _⟩ := termA_even_helpers (m := p + 1) (by omega)
  rw [termA_one_two_two_mul_add_one (by omega), ← termA_one_one_two_mul_add_two (by omega)]
  rw [show 2 * (p + 1) = 2 * p + 2 by omega] at h11_succ
  exact ⟨h22, h11_succ⟩

/-- Odd-index complexity recursion `A_{2n + 1} = 2 A_n + 2 A_{n + 1}` for `n ≥ 3`. -/
theorem patternComplexity_two_mul_add_one {n : ℕ} (hn : 3 ≤ n) :
    patternComplexity (2 * n + 1) = 2 * patternComplexity n + 2 * patternComplexity (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · simp [pc_seven]
    · simp [pc_five, pc_nine]
    · simp [pc_five, pc_six, pc_eleven]
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p := ⟨n / 2, by omega⟩
        have hp3 : 3 ≤ p := by omega
        have ihp := ih p (by omega) hp3
        have hsum_4p1 := patternComplexity_eq_sum_termA (n := 4 * p + 1) (by omega)
        have hsum_2p1 := patternComplexity_eq_sum_termA (n := 2 * p + 1) (by omega)
        have ha11_4p1 := termA_one_one_four_mul_add_one (n := p) (by omega)
        have ha12_4p1 := termA_one_two_four_mul_add_one (n := p) (by omega)
        have ha22_4p := termA_two_two_four_mul (n := p) (by omega)
        have ha21_4p1 : termA 2 1 (4 * p + 1) = patternComplexity (2 * p + 1) := by
          rw [← termA_one_one_four_mul_add_two (by omega),
            show 4 * p + 2 = 2 * (2 * p + 1) by omega,
            termA_one_one_two_mul_eq_patternComplexity (by omega)]
        have ha22_4p1 := termA_two_two_four_mul_add_one (n := p) (by omega)
        obtain ⟨_, ha12_2p, _, _⟩ := termA_even_helpers hp3
        obtain ⟨ha12_2p1, ha21_2p1⟩ := termA_odd_bridge hp3
        have hpc_2p := patternComplexity_two_mul hp3
        rw [show 2 * (2 * p) + 1 = 4 * p + 1 by omega]
        omega
      · obtain ⟨p, rfl⟩ : ∃ p, n = 2 * p + 1 := ⟨n / 2, by omega⟩
        have hp3 : 3 ≤ p := by omega
        have ihp := ih p (by omega) hp3
        have hsum_4p3 := patternComplexity_eq_sum_termA (n := 4 * p + 3) (by omega)
        have hsum_2p1 := patternComplexity_eq_sum_termA (n := 2 * p + 1) (by omega)
        have ha11_4p3 := termA_one_one_four_mul_add_three (n := p) (by omega)
        have ha12_4p3 := termA_one_two_four_mul_add_three (n := p) (by omega)
        have ha22_4p2 := termA_two_two_four_mul_add_two (n := p) (by omega)
        have ha21_4p3 := termA_two_one_four_mul_add_three (n := p) (by omega)
        have ha22_4p3 := termA_two_two_four_mul_add_three (n := p) (by omega)
        have hb12_2p1 := termA_one_one_two_mul_add_one_eq_termB (n := p) (by omega)
        obtain ⟨_, ha12_2p, _, _⟩ := termA_even_helpers hp3
        obtain ⟨ha11_2p2, ha12_2p2, ha21_2p2, _⟩ :=
          termA_even_helpers (m := p + 1) (by omega)
        rw [show 2 * (p + 1) = 2 * p + 2 by omega] at ha11_2p2 ha12_2p2 ha21_2p2
        obtain ⟨ha12_2p1, ha21_2p1⟩ := termA_odd_bridge hp3
        have hpc_2p2 := patternComplexity_two_mul (n := p + 1) (by omega)
        rw [show 2 * (p + 1) = 2 * p + 2 by omega] at hpc_2p2
        rw [show 2 * (2 * p + 1) + 1 = 4 * p + 3 by omega,
          show 2 * p + 1 + 1 = 2 * p + 2 by omega]
        omega

/-- Complete simplified recursion system for `patternComplexity`: initial values `A_1 = 4`,
`A_2 = 68`, `A_3 = 184`, `A_4 = 316`, `A_5 = 520`, together with `A_{2n} = 4 A_n + 12` and
`A_{2n + 1} = 2 A_n + 2 A_{n + 1}` for all `n ≥ 3`. -/
theorem patternComplexity_recursion_system :
    patternComplexity 1 = 4 ∧
      patternComplexity 2 = 68 ∧
      patternComplexity 3 = 184 ∧
      patternComplexity 4 = 316 ∧
      patternComplexity 5 = 520 ∧
      ∀ {n : ℕ}, 3 ≤ n →
        patternComplexity (2 * n) = 4 * patternComplexity n + 12 ∧
          patternComplexity (2 * n + 1) =
            2 * patternComplexity n + 2 * patternComplexity (n + 1) :=
  ⟨patternComplexity_one, patternComplexity_two, patternComplexity_three, patternComplexity_four,
    pc_five, fun hn ↦ ⟨patternComplexity_two_mul hn, patternComplexity_two_mul_add_one hn⟩⟩

/-! ### 5. Binary-Logarithm Bridges and Closed-Form Complexity Formula -/

/-- For every `n ≥ 2`, the integer floor `⌊log_2 (n - 1)⌋` over `ℝ` coincides with
`(Nat.log 2 (n - 1) : ℤ)`. -/
theorem floor_logb_two_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ⌊Real.logb 2 ((n : ℝ) - 1)⌋ = (Nat.log 2 (n - 1) : ℤ) := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.floor_logb_natCast (Nat.cast_nonneg (n - 1)), Int.log_natCast]

/-- For every `n ≥ 2`, the natural floor `⌊log_2 (n - 1)⌋₊` over `ℝ` coincides with
`Nat.log 2 (n - 1)`. -/
theorem natFloor_logb_two_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ⌊Real.logb 2 ((n : ℝ) - 1)⌋₊ = Nat.log 2 (n - 1) := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hsub, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
  exact Real.natFloor_logb_natCast 2 (n - 1)

/-- Non-underflow bound guaranteeing that `12 * n ^ 2 + 24 * n * 2 ^ α - 16 * 4 ^ α - 4`
(`α = Nat.log 2 (n - 1)`) incurs zero truncated subtraction in `ℕ` for all `n ≥ 3`. -/
theorem patternComplexity_nat_formula_no_underflow {n : ℕ} (hn : 3 ≤ n) :
    16 * 4 ^ Nat.log 2 (n - 1) + 4 ≤ 12 * n ^ 2 + 24 * n * 2 ^ Nat.log 2 (n - 1) := by
  set α := Nat.log 2 (n - 1)
  have hpow : 2 ^ α ≤ n - 1 := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
  have h4 : 4 ^ α = 2 ^ α * 2 ^ α := by
    rw [← Nat.mul_pow]
  have hmul : 4 ^ α ≤ n * 2 ^ α := by
    rw [h4]
    exact Nat.mul_le_mul_right (2 ^ α) (by omega)
  have hn2 : 9 ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hn hn
  rw [Nat.mul_assoc 24 n (2 ^ α)]
  omega

private theorem natLog_two_mul_sub_one {m : ℕ} (hm : 2 ≤ m) :
    Nat.log 2 (2 * m - 1) = Nat.log 2 (m - 1) + 1 := by
  set α := Nat.log 2 (m - 1)
  have hlo : 2 ^ α ≤ m - 1 := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0)
  have hhi : m - 1 < 2 ^ (α + 1) := Nat.lt_pow_succ_log_self (by decide) (m - 1)
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · rw [pow_succ']
    omega
  · rw [pow_succ' 2 (α + 1)]
    omega

private theorem natLog_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
  rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]

private theorem patternComplexity_int_eq_natLog {n : ℕ} (hn : 3 ≤ n) :
    (patternComplexity n : ℤ) =
      12 * (n : ℤ) ^ 2 + 24 * (n : ℤ) * (2 : ℤ) ^ Nat.log 2 (n - 1) -
        16 * (4 : ℤ) ^ Nat.log 2 (n - 1) - 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | rfl | hn6
    · have hlog : Nat.log 2 2 = 1 := Nat.log_pow (by decide) 1
      simp [hlog]
    · have hlog : Nat.log 2 3 = 1 :=
        Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      simp [hlog]
    · have hlog : Nat.log 2 4 = 2 := by
        simpa using Nat.log_pow (b := 2) (by decide) 2
      simp [pc_five, hlog]
    · rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hpar | hpar
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hm3 : 3 ≤ m := by omega
        have ihm := ih m (by omega) hm3
        have hlog := natLog_two_mul_sub_one (m := m) (by omega)
        rw [patternComplexity_two_mul hm3, Nat.cast_add, Nat.cast_mul, ihm, hlog]
        push_cast [pow_succ]
        ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hm3 : 3 ≤ m := by omega
        have ihm := ih m (by omega) hm3
        have ihm1 := ih (m + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at ihm1 ⊢
        rw [patternComplexity_two_mul_add_one hm3, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          ihm, ihm1, natLog_two_mul (by omega)]
        by_cases hpow : 2 ^ Nat.log 2 m = m
        · set α := Nat.log 2 (m - 1)
          have hlog_m : Nat.log 2 m = α + 1 := by
            have hlo : 2 ^ α ≤ m - 1 := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0)
            have hhi : m - 1 < 2 ^ (α + 1) := Nat.lt_pow_succ_log_self (by decide) (m - 1)
            have hlt : α < Nat.log 2 m := by
              by_contra hle
              have hpow_le : 2 ^ Nat.log 2 m ≤ 2 ^ α :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have hle : Nat.log 2 m ≤ α + 1 := by
              have hm_le : m ≤ 2 ^ (α + 1) := by omega
              rw [← hpow] at hm_le
              exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hm_le
            omega
          have hm_eq : (m : ℤ) = 2 * (2 : ℤ) ^ α := by
            have hpow' : m = 2 * 2 ^ α := by
              rw [← hpow, hlog_m, pow_succ']
            exact_mod_cast hpow'
          have h4_eq : ∀ k : ℕ, (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := fun k ↦ by
            rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
          rw [hlog_m]
          simp only [h4_eq, pow_succ]
          push_cast
          rw [hm_eq]
          ring
        · have hlog_eq : Nat.log 2 (m - 1) = Nat.log 2 m := by
            have hlo : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
            have hhi : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
            exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
          rw [← hlog_eq]
          push_cast [pow_succ]
          ring

/-- Closed-form natural-number formula for the square pattern complexity `patternComplexity n`
for all `n ≥ 3`, expressed via `Nat.log 2 (n - 1)`. -/
theorem patternComplexity_eq_nat_formula {n : ℕ} (hn : 3 ≤ n) :
    patternComplexity n =
      12 * n ^ 2 + 24 * n * 2 ^ Nat.log 2 (n - 1) - 16 * 4 ^ Nat.log 2 (n - 1) - 4 := by
  have hno := patternComplexity_nat_formula_no_underflow hn
  have hint := patternComplexity_int_eq_natLog hn
  apply Int.ofNat_inj.mp
  rw [hint, Nat.sub_sub, Nat.cast_sub hno]
  push_cast
  ring

/-- Closed-form integer formula for `(patternComplexity n : ℤ)` for all `n ≥ 3`, with exponent
`α = ⌊Real.logb 2 ((n : ℝ) - 1)⌋₊`. -/
theorem patternComplexity_int_eq {n : ℕ} (hn : 3 ≤ n) :
    (patternComplexity n : ℤ) =
      12 * (n : ℤ) ^ 2 + 24 * (n : ℤ) * (2 : ℤ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋₊ -
        16 * (4 : ℤ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋₊ - 4 := by
  rw [natFloor_logb_two_sub_one (by omega)]
  exact patternComplexity_int_eq_natLog hn

/-- Closed-form real-number formula for `(patternComplexity n : ℝ)` for all `n ≥ 3`, with
exponent `α = ⌊Real.logb 2 ((n : ℝ) - 1)⌋`. -/
theorem patternComplexity_real_eq {n : ℕ} (hn : 3 ≤ n) :
    (patternComplexity n : ℝ) =
      12 * (n : ℝ) ^ 2 + 24 * (n : ℝ) * (2 : ℝ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋ -
        16 * (4 : ℝ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋ - 4 := by
  have hint : ((patternComplexity n : ℤ) : ℝ) =
      ((12 * (n : ℤ) ^ 2 + 24 * (n : ℤ) * (2 : ℤ) ^ Nat.log 2 (n - 1) -
        16 * (4 : ℤ) ^ Nat.log 2 (n - 1) - 4 : ℤ) : ℝ) :=
    congr_arg Int.cast (patternComplexity_int_eq_natLog hn)
  rw [floor_logb_two_sub_one (by omega), zpow_natCast, zpow_natCast]
  simpa using hint

/-- Main pattern complexity theorem for the 2-dimensional paperfolding sequence of infinite order:
`A_1 = 4`, `A_2 = 68`, and `A_n = 12 n^2 + 24 n · 2^α - 16 · 4^α - 4` for all `n ≥ 3`, where
`α = ⌊log_2 (n - 1)⌋`. -/
theorem main_patternComplexity :
    patternComplexity 1 = 4 ∧
      patternComplexity 2 = 68 ∧
      ∀ {n : ℕ}, 3 ≤ n →
        (patternComplexity n : ℝ) =
          12 * (n : ℝ) ^ 2 + 24 * (n : ℝ) * (2 : ℝ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋ -
            16 * (4 : ℝ) ^ ⌊Real.logb 2 ((n : ℝ) - 1)⌋ - 4 :=
  ⟨patternComplexity_one, patternComplexity_two, fun hn ↦ patternComplexity_real_eq hn⟩

end Papers.arxiv_2409_03068
