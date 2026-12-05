module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Squiral Tiling", arXiv:2409.09847, https://arxiv.org/abs/2409.09847v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09847.CoupledRecurrence
import Mathlib.Tactic.Linarith

/-!
# Reduced Recurrences and Uniqueness of Square Pattern Complexity

This module formalizes Section 4 part 1 of Johan Nilsson, *The Pattern Complexity of the Squiral
Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean axioms:

1. **Three-case strong-induction proof of $B_n = C_n$** (`lemma:BequalsC`, `eq:BequalsC`):
   proved directly from initial values $n = 1, \dots, 6$ and the coupled $B$/$C$ recurrences
   (`n ≥ 2`), without invoking `squiralB_eq_squiralC`.
2. **Reduced $9$-equation recurrence over $\mathbb{Q}$** (`eq:rec`) for $n \ge 2$.
3. **Difference step and simplified $5$-equation recurrence over $\mathbb{Z}$** (`eq:simprec`):
   $A_{3k} = A_{3k-1} + 3(A_{k+1} - A_k)$ for $k \ge 2$ (plus sharpness at $k = 1$, discrepancy
   $20 \ne 0$) and all five integer recurrences of `eq:simprec` for $n \ge 2$.
4. **Strong-induction uniqueness** (`squiralA_eq_of_simprec`) from $A_1, \dots, A_8$ and
   `eq:simprec` for $n \ge 2$.

## Main declarations

- `Papers.arxiv_2409_09847.eq_of_coupled_BC_recurrence_triple`,
  `Papers.arxiv_2409_09847.eq_of_coupled_BC_recurrence`,
  `Papers.arxiv_2409_09847.squiralB_eq_squiralC_triple_of_induction`,
  `Papers.arxiv_2409_09847.squiralB_eq_squiralC_of_induction`,
  `Papers.arxiv_2409_09847.lemma_BequalsC`.
- `Papers.arxiv_2409_09847.squiralA_nine_mul_sub_eight` ..
  `Papers.arxiv_2409_09847.squiralA_nine_mul`, `Papers.arxiv_2409_09847.squiralA_rec_nine`.
- `Papers.arxiv_2409_09847.squiralA_three_mul_diff`,
  `Papers.arxiv_2409_09847.squiralA_three_mul_diff_one_gap`,
  `Papers.arxiv_2409_09847.squiralA_three_mul_diff_one_ne`.
- `Papers.arxiv_2409_09847.squiralA_simprec_one` ..
  `Papers.arxiv_2409_09847.squiralA_simprec_five`, `Papers.arxiv_2409_09847.squiralA_simprec`.
- `Papers.arxiv_2409_09847.eq_of_simprec`, `Papers.arxiv_2409_09847.squiralA_eq_of_simprec`.

## Source correspondence

- `squiral.tex`:
  - Section 4:
    `eq_of_coupled_BC_recurrence_triple`, `eq_of_coupled_BC_recurrence`,
    `squiralB_eq_squiralC_triple_of_induction`, `squiralB_eq_squiralC_of_induction`.
  - Section 4: `squiralA_nine_mul_sub_eight` .. `squiralA_nine_mul`,
    `squiralA_rec_nine`.
  - Section 4: `squiralA_three_mul_diff`, `squiralA_simprec_one` ..
    `squiralA_simprec_five`, `squiralA_simprec`, `squiralA_eq_of_simprec`.

## Formalization Notes

None. Note that `eq:simprec` holds for $n \ge 2$ (`squiral.tex:1225`) and fails at $n = 1$, as
verified in `squiralA_three_mul_diff_one_gap`.
-/

public section

namespace Papers.arxiv_2409_09847

/-! ### Three-Case Strong-Induction Proof of $B_n = C_n$ (`lemma:BequalsC`, `eq:BequalsC`) -/

/-- General three-case strong induction (`eq:BequalsC`): any sequences `A, B, C : ℕ → ℕ` agreeing
between `B` and `C` on `1 ≤ n ≤ 6` and satisfying the six coupled `B`/`C` recurrences for `n ≥ 2`
satisfy `B (3 * k - 2) = C (3 * k - 2)`, `B (3 * k - 1) = C (3 * k - 1)`, and
`B (3 * k) = C (3 * k)` for all `k ≥ 1`. -/
theorem eq_of_coupled_BC_recurrence_triple {A B C : ℕ → ℕ}
    (hinit : ∀ n, 1 ≤ n → n ≤ 6 → B n = C n)
    (hB1 : ∀ n, 2 ≤ n → B (3 * n - 2) = 6 * A n + 3 * B n)
    (hB2 : ∀ n, 2 ≤ n → B (3 * n - 1) = 2 * A n + 4 * B n + C n + 2 * A (n + 1))
    (hB3 : ∀ n, 2 ≤ n → B (3 * n) = 3 * B n + 6 * A (n + 1))
    (hC1 : ∀ n, 2 ≤ n → C (3 * n - 2) = 6 * A n + 3 * C n)
    (hC2 : ∀ n, 2 ≤ n → C (3 * n - 1) = 2 * A n + B n + 4 * C n + 2 * A (n + 1))
    (hC3 : ∀ n, 2 ≤ n → C (3 * n) = 3 * C n + 6 * A (n + 1))
    {k : ℕ} (hk : 1 ≤ k) :
    B (3 * k - 2) = C (3 * k - 2) ∧ B (3 * k - 1) = C (3 * k - 1) ∧ B (3 * k) = C (3 * k) := by
  induction k using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.lt_trichotomy p 2 with hp1 | rfl | hp3
    · have hp : p = 1 := by omega
      subst hp
      exact ⟨hinit 1 (by omega) (by omega), hinit 2 (by omega) (by omega),
        hinit 3 (by omega) (by omega)⟩
    · exact ⟨hinit 4 (by omega) (by omega), hinit 5 (by omega) (by omega),
        hinit 6 (by omega) (by omega)⟩
    · obtain ⟨h1, h2, h3⟩ := ih ((p + 2) / 3) (by omega) (by omega)
      have hBC : B p = C p := by
        rcases (by omega : p = 3 * ((p + 2) / 3) - 2 ∨ p = 3 * ((p + 2) / 3) - 1 ∨
            p = 3 * ((p + 2) / 3)) with hp' | hp' | hp' <;> rw [hp']
        · exact h1
        · exact h2
        · exact h3
      have hp2 : 2 ≤ p := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hB1 p hp2, hC1 p hp2, hBC]
      · rw [hB2 p hp2, hC2 p hp2, hBC]
        omega
      · rw [hB3 p hp2, hC3 p hp2, hBC]

/-- General `B n = C n` deduction for `n ≥ 1` from `eq_of_coupled_BC_recurrence_triple`. -/
theorem eq_of_coupled_BC_recurrence {A B C : ℕ → ℕ}
    (hinit : ∀ n, 1 ≤ n → n ≤ 6 → B n = C n)
    (hB1 : ∀ n, 2 ≤ n → B (3 * n - 2) = 6 * A n + 3 * B n)
    (hB2 : ∀ n, 2 ≤ n → B (3 * n - 1) = 2 * A n + 4 * B n + C n + 2 * A (n + 1))
    (hB3 : ∀ n, 2 ≤ n → B (3 * n) = 3 * B n + 6 * A (n + 1))
    (hC1 : ∀ n, 2 ≤ n → C (3 * n - 2) = 6 * A n + 3 * C n)
    (hC2 : ∀ n, 2 ≤ n → C (3 * n - 1) = 2 * A n + B n + 4 * C n + 2 * A (n + 1))
    (hC3 : ∀ n, 2 ≤ n → C (3 * n) = 3 * C n + 6 * A (n + 1))
    {n : ℕ} (hn : 1 ≤ n) : B n = C n := by
  obtain ⟨h1, h2, h3⟩ := eq_of_coupled_BC_recurrence_triple hinit hB1 hB2 hB3 hC1 hC2 hC3
    (k := (n + 2) / 3) (by omega)
  rcases (by omega : n = 3 * ((n + 2) / 3) - 2 ∨ n = 3 * ((n + 2) / 3) - 1 ∨
      n = 3 * ((n + 2) / 3)) with hn' | hn' | hn' <;> rw [hn']
  · exact h1
  · exact h2
  · exact h3

private theorem phase_one_one_rewrites {n : ℕ} (hn : 1 ≤ n) :
    (phasePatterns 1 1 (3 * n) (3 * n)).ncard = squiralA n ∧
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard = squiralB n ∧
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard = squiralC n ∧
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard = squiralA (n + 1) := by
  rw [squiralA_def, squiralB_def, squiralC_def, squiralA_def]
  have h3p : 3 * n + 3 = 3 * (n + 1) := by omega
  refine ⟨ncard_phasePatterns_one_one_mul_three (p := n) (q := n) hn hn, ?_, ?_, ?_⟩
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n) (q := n + 1) hn (by omega)
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n + 1) (q := n) (by omega) hn
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n + 1) (q := n + 1) (by omega) (by omega)

private theorem squiralC_block_direct {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n - 2) = 6 * squiralA n + 3 * squiralC n ∧
      squiralC (3 * n - 1) =
        2 * squiralA n + squiralB n + 4 * squiralC n + 2 * squiralA (n + 1) ∧
      squiralC (3 * n) = 3 * squiralC n + 6 * squiralA (n + 1) := by
  have h1 := squiralC_three_mul_sub_two_phase_sum hn
  have h2 := squiralC_three_mul_sub_one_phase_sum hn
  have h3 := squiralC_three_mul_phase_sum hn
  obtain ⟨hAA, hAB, hCA, hAA1⟩ := phase_one_one_rewrites (by omega : 1 ≤ n)
  rw [hAA, hCA] at h1
  rw [hAA, hAB, hCA, hAA1] at h2
  rw [hCA, hAA1] at h3
  exact ⟨by omega, by omega, by omega⟩

private theorem squiralC_le_three_card {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    squiralC n = (tileTrie 3 (n + 1) n).card := by
  rw [squiralC_def, squiralPatterns_eq_finitePatterns_three_of_le_four (by omega) (by omega),
    ncard_finitePatterns_eq_trie_card (by omega) (by omega)]

private theorem squiralB_eq_squiralC_le_six {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    squiralB n = squiralC n := by
  have hA2 := squiralA_one_to_four.2.1
  have hA3 := squiralA_one_to_four.2.2.1
  have hB1 := squiralB_one_to_three.1
  have hB2 := squiralB_one_to_three.2.1
  have hB3 := squiralB_one_to_three.2.2
  have hC1 : squiralC 1 = 4 := by rw [squiralC_le_three_card (by omega) (by omega)]; decide
  have hC2 : squiralC 2 = 36 := by rw [squiralC_le_three_card (by omega) (by omega)]; decide
  have hC3 : squiralC 3 = 96 := by rw [squiralC_le_three_card (by omega) (by omega)]; decide
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · have hC4 := (squiralC_block_direct (n := 2) (by omega)).1
    have hB4 := squiralB_four
    simp only [Nat.reduceMul, Nat.reduceSub] at hC4
    omega
  · have hB5 := squiralB_three_mul_sub_one (n := 2) (by omega)
    have hC5 := (squiralC_block_direct (n := 2) (by omega)).2.1
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd] at hB5 hC5
    omega
  · have hB6 := squiralB_three_mul (n := 2) (by omega)
    have hC6 := (squiralC_block_direct (n := 2) (by omega)).2.2
    simp only [Nat.reduceMul, Nat.reduceAdd] at hB6 hC6
    omega

/-- Three-case identity (`eq:BequalsC`): `squiralB (3 * k - 2) = squiralC (3 * k - 2)`,
`squiralB (3 * k - 1) = squiralC (3 * k - 1)`, and `squiralB (3 * k) = squiralC (3 * k)` for all
`k ≥ 1`, proved by strong induction without invoking `squiralB_eq_squiralC`. -/
theorem squiralB_eq_squiralC_triple_of_induction {k : ℕ} (hk : 1 ≤ k) :
    squiralB (3 * k - 2) = squiralC (3 * k - 2) ∧
      squiralB (3 * k - 1) = squiralC (3 * k - 1) ∧
      squiralB (3 * k) = squiralC (3 * k) :=
  eq_of_coupled_BC_recurrence_triple (fun _ hm1 hm6 ↦ squiralB_eq_squiralC_le_six hm1 hm6)
    (fun m hm ↦ squiralB_three_mul_sub_two (n := m) hm)
    (fun m hm ↦ squiralB_three_mul_sub_one (n := m) hm)
    (fun m hm ↦ squiralB_three_mul (n := m) hm)
    (fun _ hm ↦ (squiralC_block_direct hm).1)
    (fun _ hm ↦ (squiralC_block_direct hm).2.1)
    (fun _ hm ↦ (squiralC_block_direct hm).2.2) hk

/-- Lemma `lemma:BequalsC` proved via three-case strong induction from initial values `n = 1..6`
and the coupled `B`/`C` recurrences for `n ≥ 2`, without invoking transpose symmetry. -/
theorem squiralB_eq_squiralC_of_induction {n : ℕ} (hn : 1 ≤ n) : squiralB n = squiralC n := by
  obtain ⟨h1, h2, h3⟩ := squiralB_eq_squiralC_triple_of_induction (k := (n + 2) / 3) (by omega)
  rcases (by omega : n = 3 * ((n + 2) / 3) - 2 ∨ n = 3 * ((n + 2) / 3) - 1 ∨
      n = 3 * ((n + 2) / 3)) with hn' | hn' | hn' <;> rw [hn']
  · exact h1
  · exact h2
  · exact h3

/-- Alias for `squiralB_eq_squiralC_of_induction` (`lemma:BequalsC`): `squiralB n = squiralC n`
for all `n ≥ 1`. -/
theorem lemma_BequalsC {n : ℕ} (hn : 1 ≤ n) : squiralB n = squiralC n :=
  squiralB_eq_squiralC_of_induction hn

/-! ### Reduced 9-Equation Recurrence over $\mathbb{Q}$ (`eq:rec`) -/

private theorem squiralA_block_rat {m : ℕ} (hm : 2 ≤ m) :
    (squiralA (3 * m - 2) : ℚ) = 9 * (squiralA m : ℚ) ∧
      (squiralA (3 * m - 1) : ℚ) =
        4 * (squiralA m : ℚ) + 4 * (squiralB m : ℚ) + (squiralA (m + 1) : ℚ) ∧
      (squiralA (3 * m) : ℚ) =
        (squiralA m : ℚ) + 4 * (squiralB m : ℚ) + 4 * (squiralA (m + 1) : ℚ) := by
  have h1 := squiralA_three_mul_sub_two hm
  have h2 := squiralA_three_mul_sub_one hm
  have h3 := squiralA_three_mul hm
  have hBC := squiralB_eq_squiralC_of_induction (n := m) (by omega)
  have h2' : squiralA (3 * m - 1) = 4 * squiralA m + 4 * squiralB m + squiralA (m + 1) := by
    omega
  have h3' : squiralA (3 * m) = squiralA m + 4 * squiralB m + 4 * squiralA (m + 1) := by
    omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2', by exact_mod_cast h3'⟩

private theorem squiralB_block_rat {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (3 * n + 1) : ℚ) = 9 * (squiralA (n + 1) : ℚ) ∧
      (squiralB (3 * n - 2) : ℚ) = 6 * (squiralA n : ℚ) + 3 * (squiralB n : ℚ) ∧
      (squiralB (3 * n - 1) : ℚ) =
        2 * (squiralA n : ℚ) + 5 * (squiralB n : ℚ) + 2 * (squiralA (n + 1) : ℚ) ∧
      (squiralB (3 * n) : ℚ) = 3 * (squiralB n : ℚ) + 6 * (squiralA (n + 1) : ℚ) := by
  have hA4 : squiralA (3 * n + 1) = 9 * squiralA (n + 1) := by
    have h := squiralA_three_mul_sub_two (n := n + 1) (by omega)
    rwa [show 3 * (n + 1) - 2 = 3 * n + 1 by omega] at h
  have hB1 := squiralB_three_mul_sub_two hn
  have hB2 : squiralB (3 * n - 1) =
      2 * squiralA n + 5 * squiralB n + 2 * squiralA (n + 1) := by
    have h := squiralB_three_mul_sub_one hn
    have hBC := squiralB_eq_squiralC_of_induction (n := n) (by omega)
    omega
  have hB3 := squiralB_three_mul hn
  exact ⟨by exact_mod_cast hA4, by exact_mod_cast hB1,
    by exact_mod_cast hB2, by exact_mod_cast hB3⟩

private theorem squiralA_nine_block_one_rat {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 8) : ℚ) = 9 * (squiralA (3 * n - 2) : ℚ) ∧
      (squiralA (9 * n - 7) : ℚ) = (19 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 6) : ℚ) = (10 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) := by
  obtain ⟨hA1, hA2, hA3⟩ := squiralA_block_rat hn
  obtain ⟨hA4, hB1, hB2, hB3⟩ := squiralB_block_rat hn
  obtain ⟨k1, k2, k3⟩ := squiralA_block_rat (m := 3 * n - 2) (by omega)
  rw [show 3 * (3 * n - 2) - 2 = 9 * n - 8 by omega] at k1
  rw [show 3 * (3 * n - 2) - 1 = 9 * n - 7 by omega,
    show 3 * n - 2 + 1 = 3 * n - 1 by omega] at k2
  rw [show 3 * (3 * n - 2) = 9 * n - 6 by omega,
    show 3 * n - 2 + 1 = 3 * n - 1 by omega] at k3
  exact ⟨k1, by linarith, by linarith⟩

private theorem squiralA_nine_block_two_rat {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 5) : ℚ) = 9 * (squiralA (3 * n - 1) : ℚ) ∧
      (squiralA (9 * n - 4) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n - 1) : ℚ) + 6 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 3) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        (squiralA (3 * n - 1) : ℚ) + 9 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) := by
  obtain ⟨hA1, hA2, hA3⟩ := squiralA_block_rat hn
  obtain ⟨hA4, hB1, hB2, hB3⟩ := squiralB_block_rat hn
  obtain ⟨k1, k2, k3⟩ := squiralA_block_rat (m := 3 * n - 1) (by omega)
  rw [show 3 * (3 * n - 1) - 2 = 9 * n - 5 by omega] at k1
  rw [show 3 * (3 * n - 1) - 1 = 9 * n - 4 by omega,
    show 3 * n - 1 + 1 = 3 * n by omega] at k2
  rw [show 3 * (3 * n - 1) = 9 * n - 3 by omega,
    show 3 * n - 1 + 1 = 3 * n by omega] at k3
  exact ⟨k1, by linarith, by linarith⟩

private theorem squiralA_nine_block_three_rat {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 2) : ℚ) = 9 * (squiralA (3 * n) : ℚ) ∧
      (squiralA (9 * n - 1) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        7 * (squiralA (3 * n) : ℚ) + (7 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n) : ℚ) + (16 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) := by
  obtain ⟨hA1, hA2, hA3⟩ := squiralA_block_rat hn
  obtain ⟨hA4, hB1, hB2, hB3⟩ := squiralB_block_rat hn
  obtain ⟨k1, k2, k3⟩ := squiralA_block_rat (m := 3 * n) (by omega)
  rw [show 3 * (3 * n) - 2 = 9 * n - 2 by omega] at k1
  rw [show 3 * (3 * n) - 1 = 9 * n - 1 by omega] at k2
  rw [show 3 * (3 * n) = 9 * n by omega] at k3
  exact ⟨k1, by linarith, by linarith⟩

/-- Reduced recurrence (`eq:rec`, equation 1): $A_{9n-8} = 9 A_{3n-2}$ over $\mathbb{Q}$ for
$n \ge 2$. -/
theorem squiralA_nine_mul_sub_eight {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 8) : ℚ) = 9 * (squiralA (3 * n - 2) : ℚ) :=
  (squiralA_nine_block_one_rat hn).1

/-- Reduced recurrence (`eq:rec`, equation 2):
$A_{9n-7} = \frac{19}{3} A_{3n-2} + A_{3n-1} + 3 A_{3n} - \frac{4}{3} A_{3n+1}$ over $\mathbb{Q}$
for $n \ge 2$. -/
theorem squiralA_nine_mul_sub_seven {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 7) : ℚ) = (19 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
      (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_one_rat hn).2.1

/-- Reduced recurrence (`eq:rec`, equation 3):
$A_{9n-6} = \frac{10}{3} A_{3n-2} + 4 A_{3n-1} + 3 A_{3n} - \frac{4}{3} A_{3n+1}$ over
$\mathbb{Q}$ for $n \ge 2$. -/
theorem squiralA_nine_mul_sub_six {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 6) : ℚ) = (10 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      4 * (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
      (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_one_rat hn).2.2

/-- Reduced recurrence (`eq:rec`, equation 4): $A_{9n-5} = 9 A_{3n-1}$ over $\mathbb{Q}$ for
$n \ge 2$. -/
theorem squiralA_nine_mul_sub_five {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 5) : ℚ) = 9 * (squiralA (3 * n - 1) : ℚ) :=
  (squiralA_nine_block_two_rat hn).1

/-- Reduced recurrence (`eq:rec`, equation 5):
$A_{9n-4} = \frac{1}{3} A_{3n-2} + 4 A_{3n-1} + 6 A_{3n} - \frac{4}{3} A_{3n+1}$ over $\mathbb{Q}$
for $n \ge 2$. -/
theorem squiralA_nine_mul_sub_four {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 4) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      4 * (squiralA (3 * n - 1) : ℚ) + 6 * (squiralA (3 * n) : ℚ) -
      (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_two_rat hn).2.1

/-- Reduced recurrence (`eq:rec`, equation 6):
$A_{9n-3} = \frac{1}{3} A_{3n-2} + A_{3n-1} + 9 A_{3n} - \frac{4}{3} A_{3n+1}$ over $\mathbb{Q}$
for $n \ge 2$. -/
theorem squiralA_nine_mul_sub_three {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 3) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      (squiralA (3 * n - 1) : ℚ) + 9 * (squiralA (3 * n) : ℚ) -
      (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_two_rat hn).2.2

/-- Reduced recurrence (`eq:rec`, equation 7): $A_{9n-2} = 9 A_{3n}$ over $\mathbb{Q}$ for
$n \ge 2$. -/
theorem squiralA_nine_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 2) : ℚ) = 9 * (squiralA (3 * n) : ℚ) :=
  (squiralA_nine_block_three_rat hn).1

/-- Reduced recurrence (`eq:rec`, equation 8):
$A_{9n-1} = -\frac{1}{3} A_{3n-2} + 7 A_{3n} + \frac{7}{3} A_{3n+1}$ over $\mathbb{Q}$ for
$n \ge 2$. -/
theorem squiralA_nine_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 1) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      7 * (squiralA (3 * n) : ℚ) + (7 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_three_rat hn).2.1

/-- Reduced recurrence (`eq:rec`, equation 9):
$A_{9n} = -\frac{1}{3} A_{3n-2} + 4 A_{3n} + \frac{16}{3} A_{3n+1}$ over $\mathbb{Q}$ for
$n \ge 2$. -/
theorem squiralA_nine_mul {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
      4 * (squiralA (3 * n) : ℚ) + (16 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  (squiralA_nine_block_three_rat hn).2.2

/-- Full 9-equation reduced recurrence system (`eq:rec`) over $\mathbb{Q}$ for $n \ge 2$. -/
theorem squiralA_rec_nine {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 8) : ℚ) = 9 * (squiralA (3 * n - 2) : ℚ) ∧
      (squiralA (9 * n - 7) : ℚ) = (19 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 6) : ℚ) = (10 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n - 1) : ℚ) + 3 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 5) : ℚ) = 9 * (squiralA (3 * n - 1) : ℚ) ∧
      (squiralA (9 * n - 4) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n - 1) : ℚ) + 6 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 3) : ℚ) = (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        (squiralA (3 * n - 1) : ℚ) + 9 * (squiralA (3 * n) : ℚ) -
        (4 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n - 2) : ℚ) = 9 * (squiralA (3 * n) : ℚ) ∧
      (squiralA (9 * n - 1) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        7 * (squiralA (3 * n) : ℚ) + (7 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) ∧
      (squiralA (9 * n) : ℚ) = -(1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) +
        4 * (squiralA (3 * n) : ℚ) + (16 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) :=
  ⟨squiralA_nine_mul_sub_eight hn, squiralA_nine_mul_sub_seven hn, squiralA_nine_mul_sub_six hn,
    squiralA_nine_mul_sub_five hn, squiralA_nine_mul_sub_four hn, squiralA_nine_mul_sub_three hn,
    squiralA_nine_mul_sub_two hn, squiralA_nine_mul_sub_one hn, squiralA_nine_mul hn⟩

/-! ### Difference Identity and Simplified 5-Equation Recurrence over $\mathbb{Z}$ (`eq:simprec`) -/

/-- Difference identity $A_{3k} = A_{3k-1} + 3 (A_{k+1} - A_k)$ for $k \ge 2$, proved for
$k = 2, 3$ from `squiralA_initial_values` and for $k \ge 4$ from the differences
$A_{9n-i} - A_{9n-i-1}$ ($i \in \{0, 3, 6\}$) in `eq:rec`. -/
theorem squiralA_three_mul_diff {k : ℕ} (hk : 2 ≤ k) :
    (squiralA (3 * k) : ℤ) =
      (squiralA (3 * k - 1) : ℤ) + 3 * ((squiralA (k + 1) : ℤ) - (squiralA k : ℤ)) := by
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · have ha := squiralA_initial_values
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · have h2 := ha.2.1; have h3 := ha.2.2.1
      have h5 := ha.2.2.2.2.1; have h6 := ha.2.2.2.2.2.1
      rw [show 3 * 2 = 6 by omega, show 6 - 1 = 5 by omega, show 2 + 1 = 3 by omega]; omega
    · have h3 := ha.2.2.1; have h4 := ha.2.2.2.1
      have h8 := ha.2.2.2.2.2.2.2.1; have h9 := ha.2.2.2.2.2.2.2.2.1
      rw [show 3 * 3 = 9 by omega, show 9 - 1 = 8 by omega, show 3 + 1 = 4 by omega]; omega
  · set n : ℕ := (k + 2) / 3
    have hn : 2 ≤ n := by omega
    have hq : (squiralA (3 * k) : ℚ) =
        (squiralA (3 * k - 1) : ℚ) + 3 * ((squiralA (k + 1) : ℚ) - (squiralA k : ℚ)) := by
      rcases (by omega : k = 3 * n - 2 ∨ k = 3 * n - 1 ∨ k = 3 * n) with hk' | hk' | hk'
      · have hhi := squiralA_nine_mul_sub_six hn
        have hlo := squiralA_nine_mul_sub_seven hn
        rw [show 3 * k - 1 = 9 * n - 7 by omega, show 3 * k = 9 * n - 6 by omega,
          show k + 1 = 3 * n - 1 by omega, show k = 3 * n - 2 by omega]
        linarith
      · have hhi := squiralA_nine_mul_sub_three hn
        have hlo := squiralA_nine_mul_sub_four hn
        rw [show 3 * k - 1 = 9 * n - 4 by omega, show 3 * k = 9 * n - 3 by omega,
          show k + 1 = 3 * n by omega, show k = 3 * n - 1 by omega]
        linarith
      · have hhi := squiralA_nine_mul hn
        have hlo := squiralA_nine_mul_sub_one hn
        rw [show 3 * k - 1 = 9 * n - 1 by omega, show 3 * k = 9 * n by omega,
          show k + 1 = 3 * n + 1 by omega, show k = 3 * n by omega]
        linarith
    exact_mod_cast hq

/-- Sharpness check at $k = 1$: $A_3 - (A_2 + 3(A_2 - A_1)) = 70 - 50 = 20$. -/
theorem squiralA_three_mul_diff_one_gap :
    (squiralA 3 : ℤ) - ((squiralA 2 : ℤ) + 3 * ((squiralA 2 : ℤ) - (squiralA 1 : ℤ))) = 20 := by
  have h1 := squiralA_initial_values.1
  have h2 := squiralA_initial_values.2.1
  have h3 := squiralA_initial_values.2.2.1
  omega

/-- Non-vacuity remark: the $k \ge 2$ restriction in `squiralA_three_mul_diff` (and `eq:simprec`)
is sharp, since the identity fails at $k = 1$. -/
theorem squiralA_three_mul_diff_one_ne :
    (squiralA 3 : ℤ) ≠ (squiralA 2 : ℤ) + 3 * ((squiralA 2 : ℤ) - (squiralA 1 : ℤ)) := by
  have h := squiralA_three_mul_diff_one_gap
  omega

private theorem simprec_diff_rat {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (3 * n) : ℚ) - (squiralA (3 * n - 1) : ℚ) -
      (1 / 3 : ℚ) * (squiralA (3 * n + 1) : ℚ) +
      (1 / 3 : ℚ) * (squiralA (3 * n - 2) : ℚ) = 0 := by
  have hdiff : (squiralA (3 * n) : ℚ) =
      (squiralA (3 * n - 1) : ℚ) + 3 * ((squiralA (n + 1) : ℚ) - (squiralA n : ℚ)) := by
    exact_mod_cast squiralA_three_mul_diff hn
  have hA0 : (squiralA (3 * n - 2) : ℚ) = 9 * (squiralA n : ℚ) := by
    exact_mod_cast squiralA_three_mul_sub_two hn
  have hA1 : (squiralA (3 * n + 1) : ℚ) = 9 * (squiralA (n + 1) : ℚ) := by
    have h := squiralA_three_mul_sub_two (n := n + 1) (by omega)
    rw [show 3 * (n + 1) - 2 = 3 * n + 1 by omega] at h
    exact_mod_cast h
  linarith

/-- Simplified recurrence (`eq:simprec`, equation 1): $A_{3n-2} = 9 A_n$ over $\mathbb{Z}$ for
$n \ge 2$. -/
theorem squiralA_simprec_one {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (3 * n - 2) : ℤ) = 9 * (squiralA n : ℤ) := by
  exact_mod_cast squiralA_three_mul_sub_two hn

/-- Simplified recurrence (`eq:simprec`, equation 2):
$A_{9n-7} = 5 A_{3n+1} - 16 A_{3n} + 20 A_{3n-1}$ over $\mathbb{Z}$ for $n \ge 2$. -/
theorem squiralA_simprec_two {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 7) : ℤ) =
      5 * (squiralA (3 * n + 1) : ℤ) - 16 * (squiralA (3 * n) : ℤ) +
        20 * (squiralA (3 * n - 1) : ℤ) := by
  have hq := squiralA_nine_mul_sub_seven hn
  have hd := simprec_diff_rat hn
  exact_mod_cast (by linarith : (squiralA (9 * n - 7) : ℚ) =
    5 * (squiralA (3 * n + 1) : ℚ) - 16 * (squiralA (3 * n) : ℚ) +
      20 * (squiralA (3 * n - 1) : ℚ))

/-- Simplified recurrence (`eq:simprec`, equation 3):
$A_{9n-4} = -A_{3n+1} + 5 A_{3n} + 5 A_{3n-1}$ over $\mathbb{Z}$ for $n \ge 2$. -/
theorem squiralA_simprec_three {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 4) : ℤ) =
      -(squiralA (3 * n + 1) : ℤ) + 5 * (squiralA (3 * n) : ℤ) +
        5 * (squiralA (3 * n - 1) : ℤ) := by
  have hq := squiralA_nine_mul_sub_four hn
  have hd := simprec_diff_rat hn
  exact_mod_cast (by linarith : (squiralA (9 * n - 4) : ℚ) =
    -(squiralA (3 * n + 1) : ℚ) + 5 * (squiralA (3 * n) : ℚ) +
      5 * (squiralA (3 * n - 1) : ℚ))

/-- Simplified recurrence (`eq:simprec`, equation 4):
$A_{9n-1} = 2 A_{3n+1} + 8 A_{3n} - A_{3n-1}$ over $\mathbb{Z}$ for $n \ge 2$. -/
theorem squiralA_simprec_four {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (9 * n - 1) : ℤ) =
      2 * (squiralA (3 * n + 1) : ℤ) + 8 * (squiralA (3 * n) : ℤ) -
        (squiralA (3 * n - 1) : ℤ) := by
  have hq := squiralA_nine_mul_sub_one hn
  have hd := simprec_diff_rat hn
  exact_mod_cast (by linarith : (squiralA (9 * n - 1) : ℚ) =
    2 * (squiralA (3 * n + 1) : ℚ) + 8 * (squiralA (3 * n) : ℚ) -
      (squiralA (3 * n - 1) : ℚ))

/-- Simplified recurrence (`eq:simprec`, equation 5):
$A_{3n} = A_{3n-1} + 3 A_{n+1} - 3 A_n$ over $\mathbb{Z}$ for $n \ge 2$. -/
theorem squiralA_simprec_five {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (3 * n) : ℤ) =
      (squiralA (3 * n - 1) : ℤ) + 3 * (squiralA (n + 1) : ℤ) - 3 * (squiralA n : ℤ) := by
  have h := squiralA_three_mul_diff hn
  omega

/-- Full 5-equation simplified recurrence system (`eq:simprec`) over $\mathbb{Z}$ for $n \ge 2$. -/
theorem squiralA_simprec {n : ℕ} (hn : 2 ≤ n) :
    (squiralA (3 * n - 2) : ℤ) = 9 * (squiralA n : ℤ) ∧
      (squiralA (9 * n - 7) : ℤ) =
        5 * (squiralA (3 * n + 1) : ℤ) - 16 * (squiralA (3 * n) : ℤ) +
          20 * (squiralA (3 * n - 1) : ℤ) ∧
      (squiralA (9 * n - 4) : ℤ) =
        -(squiralA (3 * n + 1) : ℤ) + 5 * (squiralA (3 * n) : ℤ) +
          5 * (squiralA (3 * n - 1) : ℤ) ∧
      (squiralA (9 * n - 1) : ℤ) =
        2 * (squiralA (3 * n + 1) : ℤ) + 8 * (squiralA (3 * n) : ℤ) -
          (squiralA (3 * n - 1) : ℤ) ∧
      (squiralA (3 * n) : ℤ) =
        (squiralA (3 * n - 1) : ℤ) + 3 * (squiralA (n + 1) : ℤ) - 3 * (squiralA n : ℤ) :=
  ⟨squiralA_simprec_one hn, squiralA_simprec_two hn, squiralA_simprec_three hn,
    squiralA_simprec_four hn, squiralA_simprec_five hn⟩

/-! ### Strong-Induction Uniqueness from `eq:simprec` -/

/-- General strong-induction uniqueness for `eq:simprec`: any two sequences `f g : ℕ → ℤ` that
agree on `1 ≤ m ≤ 8` and both satisfy the five equations of `eq:simprec` for all `n ≥ 2` agree
for all `m ≥ 1`. -/
theorem eq_of_simprec (f g : ℕ → ℤ)
    (hinit : ∀ m, 1 ≤ m → m ≤ 8 → f m = g m)
    (hf1 : ∀ n, 2 ≤ n → f (3 * n - 2) = 9 * f n)
    (hf2 : ∀ n, 2 ≤ n → f (9 * n - 7) = 5 * f (3 * n + 1) - 16 * f (3 * n) + 20 * f (3 * n - 1))
    (hf3 : ∀ n, 2 ≤ n → f (9 * n - 4) = -f (3 * n + 1) + 5 * f (3 * n) + 5 * f (3 * n - 1))
    (hf4 : ∀ n, 2 ≤ n → f (9 * n - 1) = 2 * f (3 * n + 1) + 8 * f (3 * n) - f (3 * n - 1))
    (hf5 : ∀ n, 2 ≤ n → f (3 * n) = f (3 * n - 1) + 3 * f (n + 1) - 3 * f n)
    (hg1 : ∀ n, 2 ≤ n → g (3 * n - 2) = 9 * g n)
    (hg2 : ∀ n, 2 ≤ n → g (9 * n - 7) = 5 * g (3 * n + 1) - 16 * g (3 * n) + 20 * g (3 * n - 1))
    (hg3 : ∀ n, 2 ≤ n → g (9 * n - 4) = -g (3 * n + 1) + 5 * g (3 * n) + 5 * g (3 * n - 1))
    (hg4 : ∀ n, 2 ≤ n → g (9 * n - 1) = 2 * g (3 * n + 1) + 8 * g (3 * n) - g (3 * n - 1))
    (hg5 : ∀ n, 2 ≤ n → g (3 * n) = g (3 * n - 1) + 3 * g (n + 1) - 3 * g n) :
    ∀ m, 1 ≤ m → f m = g m := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k 8 with hk8 | hk9
    · exact hinit k hm hk8
    · rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
      · set n : ℕ := k / 3
        rw [show k = 3 * n by omega, hf5 n (by omega), hg5 n (by omega),
          ih (3 * n - 1) (by omega) (by omega), ih (n + 1) (by omega) (by omega),
          ih n (by omega) (by omega)]
      · set n : ℕ := (k + 2) / 3
        rw [show k = 3 * n - 2 by omega, hf1 n (by omega), hg1 n (by omega),
          ih n (by omega) (by omega)]
      · rcases (by omega : k % 9 = 2 ∨ k % 9 = 5 ∨ k % 9 = 8) with h92 | h95 | h98
        · set n : ℕ := (k + 7) / 9
          rw [show k = 9 * n - 7 by omega, hf2 n (by omega), hg2 n (by omega),
            ih (3 * n + 1) (by omega) (by omega), ih (3 * n) (by omega) (by omega),
            ih (3 * n - 1) (by omega) (by omega)]
        · set n : ℕ := (k + 4) / 9
          rw [show k = 9 * n - 4 by omega, hf3 n (by omega), hg3 n (by omega),
            ih (3 * n + 1) (by omega) (by omega), ih (3 * n) (by omega) (by omega),
            ih (3 * n - 1) (by omega) (by omega)]
        · set n : ℕ := (k + 1) / 9
          rw [show k = 9 * n - 1 by omega, hf4 n (by omega), hg4 n (by omega),
            ih (3 * n + 1) (by omega) (by omega), ih (3 * n) (by omega) (by omega),
            ih (3 * n - 1) (by omega) (by omega)]

/-- Strong-induction uniqueness for $A_m$: any sequence `f : ℕ → ℤ` matching the initial values
$A_1, \dots, A_8$ and satisfying all five simplified recurrences of `eq:simprec` for $n \ge 2$
equals `(squiralA m : ℤ)` for all $m \ge 1$. -/
theorem squiralA_eq_of_simprec (f : ℕ → ℤ)
    (hf1 : f 1 = 2) (hf2 : f 2 = 14) (hf3 : f 3 = 70) (hf4 : f 4 = 126)
    (hf5 : f 5 = 270) (hf6 : f 6 = 438) (hf7 : f 7 = 630) (hf8 : f 8 = 790)
    (h1 : ∀ n, 2 ≤ n → f (3 * n - 2) = 9 * f n)
    (h2 : ∀ n, 2 ≤ n → f (9 * n - 7) = 5 * f (3 * n + 1) - 16 * f (3 * n) + 20 * f (3 * n - 1))
    (h3 : ∀ n, 2 ≤ n → f (9 * n - 4) = -f (3 * n + 1) + 5 * f (3 * n) + 5 * f (3 * n - 1))
    (h4 : ∀ n, 2 ≤ n → f (9 * n - 1) = 2 * f (3 * n + 1) + 8 * f (3 * n) - f (3 * n - 1))
    (h5 : ∀ n, 2 ≤ n → f (3 * n) = f (3 * n - 1) + 3 * f (n + 1) - 3 * f n) :
    ∀ m, 1 ≤ m → f m = (squiralA m : ℤ) := by
  refine eq_of_simprec f (fun m ↦ (squiralA m : ℤ)) ?_ h1 h2 h3 h4 h5
    (fun n hn ↦ squiralA_simprec_one (n := n) hn)
    (fun n hn ↦ squiralA_simprec_two (n := n) hn)
    (fun n hn ↦ squiralA_simprec_three (n := n) hn)
    (fun n hn ↦ squiralA_simprec_four (n := n) hn)
    (fun n hn ↦ squiralA_simprec_five (n := n) hn)
  intro m hm1 hm8
  have ha := squiralA_initial_values
  have h1' := ha.1; have h2' := ha.2.1; have h3' := ha.2.2.1; have h4' := ha.2.2.2.1
  have h5' := ha.2.2.2.2.1; have h6' := ha.2.2.2.2.2.1
  have h7' := ha.2.2.2.2.2.2.1; have h8' := ha.2.2.2.2.2.2.2.1
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Papers.arxiv_2409_09847
