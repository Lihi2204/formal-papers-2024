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

public import Papers.arxiv_2409_09847.PhaseDisjointness

/-!
# Coupled Ternary Pattern-Complexity Recurrences and Initial Values

This module defines the square and rectangular pattern-complexity sequences
$A_n := |P(T, n \times n)|$, $B_n := |P(T, n \times (n + 1))|$, and
$C_n := |P(T, (n + 1) \times n)|$, derives the full $9$-equation coupled ternary recurrence
system (`eq:recA3n2` through `eq:recC3n`) together with their intermediate $P_{1,1}$ sums,
documents and refutes the typographical middle-sum mismatch in `eq:recA3n` at $n = 2$ (with the
sharp repair matching `fig:recA3n`), and verifies all $30$ initial values in
`table:initialvalues` ($n = 1, \dots, 10$) from Section 3 of Johan Nilsson,
*The Pattern Complexity of the Squiral Tiling* (`arXiv:2409.09847v1`), in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2409_09847.squiralA`, `Papers.arxiv_2409_09847.squiralB`,
  `Papers.arxiv_2409_09847.squiralC`, `Papers.arxiv_2409_09847.squiralB_eq_squiralC`.
- Coupled recurrences (`eq:recA3n2`–`eq:recC3n`) and intermediate $P_{1,1}$ sums:
  `Papers.arxiv_2409_09847.squiralA_three_mul_sub_two`,
  `Papers.arxiv_2409_09847.squiralA_three_mul_sub_one_phase_sum`,
  `Papers.arxiv_2409_09847.squiralA_three_mul_sub_one`,
  `Papers.arxiv_2409_09847.erratum_recA3n_middle_sum_false`,
  `Papers.arxiv_2409_09847.squiralA_three_mul_middle_repair`,
  `Papers.arxiv_2409_09847.squiralA_three_mul`,
  `Papers.arxiv_2409_09847.squiralB_three_mul_sub_two`,
  `Papers.arxiv_2409_09847.squiralB_three_mul_sub_one`,
  `Papers.arxiv_2409_09847.squiralB_three_mul`,
  `Papers.arxiv_2409_09847.squiralC_three_mul_sub_two`,
  `Papers.arxiv_2409_09847.squiralC_three_mul_sub_one`,
  `Papers.arxiv_2409_09847.squiralC_three_mul`.
- Initial values (`table:initialvalues`):
  `Papers.arxiv_2409_09847.squiralA_initial_values`,
  `Papers.arxiv_2409_09847.squiralB_initial_values`,
  `Papers.arxiv_2409_09847.squiralC_initial_values`.

## Source correspondence

- `squiral.tex`:
  - Section 3 (`\label{eq:recA3n2}`–`\label{eq:recC3n}`):
    all nine coupled recurrences, intermediate $|P_{1,1}|$ sums, and $30$ table entries.

## Formalization Notes

- In `squiral.tex:484–488`, the middle sum
  writes $|P_{1,1}(T, (3n) \times (3n + 3))|$ in positions $(2,1)$ and $(2,3)$ (lines 485–486),
  yielding $A_n + 4 B_n + C_n + 3 A_{n+1} = 404 \ne 438 = A_6$ at $n = 2$. Disproved in
  `erratum_recA3n_middle_sum_false` and repaired per `fig:recA3n` in
  `squiralA_three_mul_middle_repair`.
-/

public section

namespace Papers.arxiv_2409_09847

/-- Square pattern complexity $A_n := |P(T, n \times n)|$. -/
noncomputable def squiralA (n : ℕ) : ℕ :=
  (squiralPatterns n n).ncard

/-- Horizontal off-diagonal pattern complexity $B_n := |P(T, n \times (n + 1))|$. -/
noncomputable def squiralB (n : ℕ) : ℕ :=
  (squiralPatterns n (n + 1)).ncard

/-- Vertical off-diagonal pattern complexity $C_n := |P(T, (n + 1) \times n)|$. -/
noncomputable def squiralC (n : ℕ) : ℕ :=
  (squiralPatterns (n + 1) n).ncard

/-- Definitional unfolding of `squiralA`. -/
theorem squiralA_def (n : ℕ) : squiralA n = (squiralPatterns n n).ncard := (rfl)

/-- Definitional unfolding of `squiralB`. -/
theorem squiralB_def (n : ℕ) : squiralB n = (squiralPatterns n (n + 1)).ncard := (rfl)

/-- Definitional unfolding of `squiralC`. -/
theorem squiralC_def (n : ℕ) : squiralC n = (squiralPatterns (n + 1) n).ncard := (rfl)

/-- Transpose symmetry $B_n = C_n$ for all $n \in \mathbb{N}$. -/
theorem squiralB_eq_squiralC (n : ℕ) : squiralB n = squiralC n :=
  ncard_squiralPatterns_comm n (n + 1)

private theorem sum_Icc_one_three {f : ℕ → ℕ} :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  have h : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [h]
  simp [add_assoc]

private theorem phase_card_step {p r i j m q : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm₁ : 1 ≤ m) (hq₁ : 1 ≤ q)
    (hm : i + m - 1 = 3 * p - 2 ∨ i + m - 1 = 3 * p - 1 ∨ i + m - 1 = 3 * p)
    (hq : j + q - 1 = 3 * r - 2 ∨ j + q - 1 = 3 * r - 1 ∨ j + q - 1 = 3 * r) :
    (phasePatterns i j m q).ncard = (squiralPatterns p r).ncard :=
  ncard_phasePatterns_eq_squiralPatterns hp hr hi hj hm₁ hq₁
    (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hm)
    (by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hq)

private theorem phase_one_one_card_step {p r i j m q : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    (hm₁ : 1 ≤ m) (hq₁ : 1 ≤ q)
    (hm : i + m - 1 = 3 * p - 2 ∨ i + m - 1 = 3 * p - 1 ∨ i + m - 1 = 3 * p)
    (hq : j + q - 1 = 3 * r - 2 ∨ j + q - 1 = 3 * r - 1 ∨ j + q - 1 = 3 * r) :
    (phasePatterns i j m q).ncard = (phasePatterns 1 1 (3 * p) (3 * r)).ncard :=
  (phase_card_step hp hr hi hj hm₁ hq₁ hm hq).trans
    (ncard_phasePatterns_one_one_mul_three hp hr).symm

/-- Recurrence $A_{3n-2} = 9 A_n$ (`eq:recA3n2`) for $n \ge 2$. -/
theorem squiralA_three_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    squiralA (3 * n - 2) = 9 * squiralA n := by
  rw [squiralA_def, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have h (i j : ℕ) (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3) :
      (phasePatterns i j (3 * n - 2) (3 * n - 2)).ncard = squiralA n := by
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    exact phase_card_step (p := n) (r := n) (by omega) (by omega) hi hj (by omega) (by omega)
      (by omega) (by omega)
  rw [h 1 1 (by decide) (by decide), h 1 2 (by decide) (by decide), h 1 3 (by decide) (by decide),
    h 2 1 (by decide) (by decide), h 2 2 (by decide) (by decide), h 2 3 (by decide) (by decide),
    h 3 1 (by decide) (by decide), h 3 2 (by decide) (by decide), h 3 3 (by decide) (by decide)]
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recA3n1` for $n \ge 2$. -/
theorem squiralA_three_mul_sub_one_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralA (3 * n - 1) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  rw [squiralA_def, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have h11 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 1)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h12 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 2)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h13 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 3)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h21 := phase_one_one_card_step (p := n) (r := n) (i := 2) (j := 1)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h22 := phase_one_one_card_step (p := n) (r := n) (i := 2) (j := 2)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h23 := phase_one_one_card_step (p := n) (r := n + 1) (i := 2) (j := 3)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h31 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 1)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h32 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 2)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h33 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 3)
    (m := 3 * n - 1) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h3p : 3 * (n + 1) = 3 * n + 3 := by omega
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33, h3p]
  omega

private theorem phasePatterns_one_one_triple_rewrites {n : ℕ} (hn : 1 ≤ n) :
    (phasePatterns 1 1 (3 * n) (3 * n)).ncard = squiralA n ∧
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard = squiralB n ∧
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard = squiralC n ∧
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard = squiralA (n + 1) := by
  have h3p : 3 * n + 3 = 3 * (n + 1) := by omega
  refine ⟨ncard_phasePatterns_one_one_mul_three (p := n) (q := n) (by omega) (by omega),
    ?_, ?_, ?_⟩
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n) (q := n + 1) (by omega) (by omega)
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n + 1) (q := n) (by omega) (by omega)
  · rw [h3p]
    exact ncard_phasePatterns_one_one_mul_three (p := n + 1) (q := n + 1) (by omega) (by omega)

/-- Recurrence $A_{3n-1} = 4 A_n + 2 B_n + 2 C_n + A_{n+1}$ (`eq:recA3n1`) for $n \ge 2$. -/
theorem squiralA_three_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    squiralA (3 * n - 1) =
      4 * squiralA n + 2 * squiralB n + 2 * squiralC n + squiralA (n + 1) := by
  have hsum := squiralA_three_mul_sub_one_phase_sum hn
  obtain ⟨hAA, hAB, hCA, hAA1⟩ := phasePatterns_one_one_triple_rewrites (by omega : 1 ≤ n)
  rw [hAA, hAB, hCA, hAA1] at hsum
  omega

/-- Repaired intermediate $P_{1,1}$ decomposition matching `fig:recA3n` for $n \ge 2$:
positions $(2,1)$ and $(2,3)$ extend to $(3n+3) \times (3n)$ and $(3n+3) \times (3n+3)$,
respectively. -/
theorem squiralA_three_mul_middle_repair {n : ℕ} (hn : 2 ≤ n) :
    squiralA (3 * n) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  rw [squiralA_def, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have h11 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 1)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h12 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 2)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h13 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 3)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h21 := phase_one_one_card_step (p := n + 1) (r := n) (i := 2) (j := 1)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h22 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 2) (j := 2)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h23 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 2) (j := 3)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h31 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 1)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h32 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 2)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h33 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 3)
    (m := 3 * n) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h3p : 3 * (n + 1) = 3 * n + 3 := by omega
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33, h3p]
  omega

/-- Recurrence $A_{3n} = A_n + 2 B_n + 2 C_n + 4 A_{n+1}$ (`eq:recA3n`) for $n \ge 2$. -/
theorem squiralA_three_mul {n : ℕ} (hn : 2 ≤ n) :
    squiralA (3 * n) =
      squiralA n + 2 * squiralB n + 2 * squiralC n + 4 * squiralA (n + 1) := by
  have hsum := squiralA_three_mul_middle_repair hn
  obtain ⟨hAA, hAB, hCA, hAA1⟩ := phasePatterns_one_one_triple_rewrites (by omega : 1 ≤ n)
  rw [hAA, hAB, hCA, hAA1] at hsum
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recB3n2` for $n \ge 2$. -/
theorem squiralB_three_mul_sub_two_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n - 2) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard := by
  have hm : 3 * n - 2 + 1 = 3 * n - 1 := by omega
  rw [squiralB_def, hm, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have hA (i j : ℕ) (hi : i ∈ Finset.Icc 1 3) (hj : j = 1 ∨ j = 2) :
      (phasePatterns i j (3 * n - 2) (3 * n - 1)).ncard =
        (phasePatterns 1 1 (3 * n) (3 * n)).ncard := by
    have hi' := Finset.mem_Icc.mp hi
    exact phase_one_one_card_step (p := n) (r := n) (by omega) (by omega) hi
      (by rcases hj with rfl | rfl <;> decide) (by omega) (by omega) (by omega) (by omega)
  have hB (i : ℕ) (hi : i ∈ Finset.Icc 1 3) :
      (phasePatterns i 3 (3 * n - 2) (3 * n - 1)).ncard =
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard := by
    have hi' := Finset.mem_Icc.mp hi
    have h := phase_one_one_card_step (p := n) (r := n + 1) (i := i) (j := 3)
      (m := 3 * n - 2) (q := 3 * n - 1) (by omega) (by omega) hi (by decide)
      (by omega) (by omega) (by omega) (by omega)
    rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  rw [hA 1 1 (by decide) (Or.inl rfl), hA 1 2 (by decide) (Or.inr rfl), hB 1 (by decide),
    hA 2 1 (by decide) (Or.inl rfl), hA 2 2 (by decide) (Or.inr rfl), hB 2 (by decide),
    hA 3 1 (by decide) (Or.inl rfl), hA 3 2 (by decide) (Or.inr rfl), hB 3 (by decide)]
  omega

/-- Recurrence $B_{3n-2} = 6 A_n + 3 B_n$ (`eq:recB3n2`) for $n \ge 2$. -/
theorem squiralB_three_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n - 2) = 6 * squiralA n + 3 * squiralB n := by
  have hsum := squiralB_three_mul_sub_two_phase_sum hn
  have h3p : 3 * n + 3 = 3 * (n + 1) := by omega
  rw [h3p,
    ncard_phasePatterns_one_one_mul_three (p := n) (q := n) (by omega) (by omega),
    ncard_phasePatterns_one_one_mul_three (p := n) (q := n + 1) (by omega) (by omega)] at hsum
  change squiralB (3 * n - 2) =
    squiralA n + squiralA n + squiralB n + squiralA n + squiralA n + squiralB n +
      squiralA n + squiralA n + squiralB n at hsum
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recB3n1` for $n \ge 2$. -/
theorem squiralB_three_mul_sub_one_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n - 1) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  have hm : 3 * n - 1 + 1 = 3 * n := by omega
  rw [squiralB_def, hm, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have h11 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 1)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h12 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 2)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h13 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 3)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h21 := phase_one_one_card_step (p := n) (r := n) (i := 2) (j := 1)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h22 := phase_one_one_card_step (p := n) (r := n + 1) (i := 2) (j := 2)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h23 := phase_one_one_card_step (p := n) (r := n + 1) (i := 2) (j := 3)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h31 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 1)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h32 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 2)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h33 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 3)
    (m := 3 * n - 1) (q := 3 * n) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h3p : 3 * (n + 1) = 3 * n + 3 := by omega
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33, h3p]
  omega

/-- Recurrence $B_{3n-1} = 2 A_n + 4 B_n + C_n + 2 A_{n+1}$ (`eq:recB3n1`) for $n \ge 2$. -/
theorem squiralB_three_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n - 1) =
      2 * squiralA n + 4 * squiralB n + squiralC n + 2 * squiralA (n + 1) := by
  have hsum := squiralB_three_mul_sub_one_phase_sum hn
  obtain ⟨hAA, hAB, hCA, hAA1⟩ := phasePatterns_one_one_triple_rewrites (by omega : 1 ≤ n)
  rw [hAA, hAB, hCA, hAA1] at hsum
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recB3n` for $n \ge 2$. -/
theorem squiralB_three_mul_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n) =
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  rw [squiralB_def, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have hB (j : ℕ) (hj : j ∈ Finset.Icc 1 3) :
      (phasePatterns 1 j (3 * n) (3 * n + 1)).ncard =
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard := by
    have hj' := Finset.mem_Icc.mp hj
    have h := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := j)
      (m := 3 * n) (q := 3 * n + 1) (by omega) (by omega) (by decide) hj
      (by omega) (by omega) (by omega) (by omega)
    rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  have hA (i j : ℕ) (hi : i = 2 ∨ i = 3) (hj : j ∈ Finset.Icc 1 3) :
      (phasePatterns i j (3 * n) (3 * n + 1)).ncard =
        (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
    have hj' := Finset.mem_Icc.mp hj
    rcases hi with rfl | rfl
    · have h := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 2) (j := j)
        (m := 3 * n) (q := 3 * n + 1) (by omega) (by omega) (by decide) hj
        (by omega) (by omega) (by omega) (by omega)
      rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
    · have h := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := j)
        (m := 3 * n) (q := 3 * n + 1) (by omega) (by omega) (by decide) hj
        (by omega) (by omega) (by omega) (by omega)
      rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  rw [hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hA 2 1 (Or.inl rfl) (by decide), hA 2 2 (Or.inl rfl) (by decide),
    hA 2 3 (Or.inl rfl) (by decide),
    hA 3 1 (Or.inr rfl) (by decide), hA 3 2 (Or.inr rfl) (by decide),
    hA 3 3 (Or.inr rfl) (by decide)]
  omega

/-- Recurrence $B_{3n} = 3 B_n + 6 A_{n+1}$ (`eq:recB3n`) for $n \ge 2$. -/
theorem squiralB_three_mul {n : ℕ} (hn : 2 ≤ n) :
    squiralB (3 * n) = 3 * squiralB n + 6 * squiralA (n + 1) := by
  have hsum := squiralB_three_mul_phase_sum hn
  have h3p : 3 * n + 3 = 3 * (n + 1) := by omega
  rw [h3p,
    ncard_phasePatterns_one_one_mul_three (p := n) (q := n + 1) (by omega) (by omega),
    ncard_phasePatterns_one_one_mul_three (p := n + 1) (q := n + 1) (by omega) (by omega)] at hsum
  change squiralB (3 * n) =
    squiralB n + squiralB n + squiralB n + squiralA (n + 1) + squiralA (n + 1) +
      squiralA (n + 1) + squiralA (n + 1) + squiralA (n + 1) + squiralA (n + 1) at hsum
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recC3n2` for $n \ge 2$. -/
theorem squiralC_three_mul_sub_two_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n - 2) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard := by
  have hm : 3 * n - 2 + 1 = 3 * n - 1 := by omega
  rw [squiralC_def, hm, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have hA (i j : ℕ) (hi : i = 1 ∨ i = 2) (hj : j ∈ Finset.Icc 1 3) :
      (phasePatterns i j (3 * n - 1) (3 * n - 2)).ncard =
        (phasePatterns 1 1 (3 * n) (3 * n)).ncard := by
    have hj' := Finset.mem_Icc.mp hj
    exact phase_one_one_card_step (p := n) (r := n) (by omega) (by omega)
      (by rcases hi with rfl | rfl <;> decide) hj (by omega) (by omega) (by omega) (by omega)
  have hC (j : ℕ) (hj : j ∈ Finset.Icc 1 3) :
      (phasePatterns 3 j (3 * n - 1) (3 * n - 2)).ncard =
        (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard := by
    have hj' := Finset.mem_Icc.mp hj
    have h := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := j)
      (m := 3 * n - 1) (q := 3 * n - 2) (by omega) (by omega) (by decide) hj
      (by omega) (by omega) (by omega) (by omega)
    rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  rw [hA 1 1 (Or.inl rfl) (by decide), hA 1 2 (Or.inl rfl) (by decide),
    hA 1 3 (Or.inl rfl) (by decide),
    hA 2 1 (Or.inr rfl) (by decide), hA 2 2 (Or.inr rfl) (by decide),
    hA 2 3 (Or.inr rfl) (by decide),
    hC 1 (by decide), hC 2 (by decide), hC 3 (by decide)]
  omega

/-- Recurrence $C_{3n-2} = 6 A_n + 3 C_n$ (`eq:recC3n2`) for $n \ge 2$. -/
theorem squiralC_three_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n - 2) = 6 * squiralA n + 3 * squiralC n := by
  rw [← squiralB_eq_squiralC (3 * n - 2), squiralB_three_mul_sub_two hn, squiralB_eq_squiralC n]

/-- Intermediate $P_{1,1}$ decomposition in `eq:recC3n1` for $n \ge 2$. -/
theorem squiralC_three_mul_sub_one_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n - 1) =
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  have hm : 3 * n - 1 + 1 = 3 * n := by omega
  rw [squiralC_def, hm, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have h11 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 1)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h12 := phase_one_one_card_step (p := n) (r := n) (i := 1) (j := 2)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h13 := phase_one_one_card_step (p := n) (r := n + 1) (i := 1) (j := 3)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h21 := phase_one_one_card_step (p := n + 1) (r := n) (i := 2) (j := 1)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h22 := phase_one_one_card_step (p := n + 1) (r := n) (i := 2) (j := 2)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h23 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 2) (j := 3)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h31 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 1)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h32 := phase_one_one_card_step (p := n + 1) (r := n) (i := 3) (j := 2)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h33 := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := 3) (j := 3)
    (m := 3 * n) (q := 3 * n - 1) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h3p : 3 * (n + 1) = 3 * n + 3 := by omega
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33, h3p]
  omega

/-- Recurrence $C_{3n-1} = 2 A_n + B_n + 4 C_n + 2 A_{n+1}$ (`eq:recC3n1`) for $n \ge 2$. -/
theorem squiralC_three_mul_sub_one {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n - 1) =
      2 * squiralA n + squiralB n + 4 * squiralC n + 2 * squiralA (n + 1) := by
  rw [← squiralB_eq_squiralC (3 * n - 1), squiralB_three_mul_sub_one hn, squiralB_eq_squiralC n]
  omega

/-- Intermediate $P_{1,1}$ decomposition in `eq:recC3n` for $n \ge 2$. -/
theorem squiralC_three_mul_phase_sum {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n) =
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
      (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
  rw [squiralC_def, ncard_squiralPatterns_eq_sum_phasePatterns (by omega) (by omega)]
  simp only [sum_Icc_one_three]
  have hC (i : ℕ) (hi : i ∈ Finset.Icc 1 3) :
      (phasePatterns i 1 (3 * n + 1) (3 * n)).ncard =
        (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard := by
    have hi' := Finset.mem_Icc.mp hi
    have h := phase_one_one_card_step (p := n + 1) (r := n) (i := i) (j := 1)
      (m := 3 * n + 1) (q := 3 * n) (by omega) (by omega) hi (by decide)
      (by omega) (by omega) (by omega) (by omega)
    rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  have hA (i j : ℕ) (hi : i ∈ Finset.Icc 1 3) (hj : j = 2 ∨ j = 3) :
      (phasePatterns i j (3 * n + 1) (3 * n)).ncard =
        (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard := by
    have hi' := Finset.mem_Icc.mp hi
    rcases hj with rfl | rfl
    · have h := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := i) (j := 2)
        (m := 3 * n + 1) (q := 3 * n) (by omega) (by omega) hi (by decide)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
    · have h := phase_one_one_card_step (p := n + 1) (r := n + 1) (i := i) (j := 3)
        (m := 3 * n + 1) (q := 3 * n) (by omega) (by omega) hi (by decide)
        (by omega) (by omega) (by omega) (by omega)
      rw [show 3 * (n + 1) = 3 * n + 3 by omega] at h; exact h
  rw [hC 1 (by decide), hA 1 2 (by decide) (Or.inl rfl), hA 1 3 (by decide) (Or.inr rfl),
    hC 2 (by decide), hA 2 2 (by decide) (Or.inl rfl), hA 2 3 (by decide) (Or.inr rfl),
    hC 3 (by decide), hA 3 2 (by decide) (Or.inl rfl), hA 3 3 (by decide) (Or.inr rfl)]
  omega

/-- Recurrence $C_{3n} = 3 C_n + 6 A_{n+1}$ (`eq:recC3n`) for $n \ge 2$. -/
theorem squiralC_three_mul {n : ℕ} (hn : 2 ≤ n) :
    squiralC (3 * n) = 3 * squiralC n + 6 * squiralA (n + 1) := by
  rw [← squiralB_eq_squiralC (3 * n), squiralB_three_mul hn, squiralB_eq_squiralC n]

/-- Exact values of $A_1, A_2, A_3, A_4$: $2, 14, 70, 126$. -/
theorem squiralA_one_to_four :
    squiralA 1 = 2 ∧ squiralA 2 = 14 ∧ squiralA 3 = 70 ∧ squiralA 4 = 126 :=
  ⟨ncard_squiralPatterns_one_one, ncard_squiralPatterns_two_two,
    ncard_squiralPatterns_three_three, ncard_squiralPatterns_four_four⟩

/-- Exact values of $B_1, B_2, B_3$: $4, 36, 96$. -/
theorem squiralB_one_to_three :
    squiralB 1 = 4 ∧ squiralB 2 = 36 ∧ squiralB 3 = 96 :=
  ⟨ncard_squiralPatterns_one_two, ncard_squiralPatterns_two_three,
    ncard_squiralPatterns_three_four⟩

/-- Exact value $B_4 = 192$, derived from $B_{3 \cdot 2 - 2} = 6 A_2 + 3 B_2$. -/
theorem squiralB_four : squiralB 4 = 192 := by
  have h := squiralB_three_mul_sub_two (n := 2) (by omega)
  change squiralB 4 = 6 * squiralA 2 + 3 * squiralB 2 at h
  have hA := squiralA_one_to_four.2.1
  have hB := squiralB_one_to_three.2.1
  omega

/-- Exact values of $A_n$ for $n = 1, \dots, 10$ (`table:initialvalues`):
$2, 14, 70, 126, 270, 438, 630, 790, 958, 1134$. -/
theorem squiralA_initial_values :
    squiralA 1 = 2 ∧ squiralA 2 = 14 ∧ squiralA 3 = 70 ∧ squiralA 4 = 126 ∧
      squiralA 5 = 270 ∧ squiralA 6 = 438 ∧ squiralA 7 = 630 ∧ squiralA 8 = 790 ∧
      squiralA 9 = 958 ∧ squiralA 10 = 1134 := by
  obtain ⟨hA1, hA2, hA3, hA4⟩ := squiralA_one_to_four
  obtain ⟨hB1, hB2, hB3⟩ := squiralB_one_to_three
  have hC2 : squiralC 2 = 36 := (squiralB_eq_squiralC 2).symm.trans hB2
  have hC3 : squiralC 3 = 96 := (squiralB_eq_squiralC 3).symm.trans hB3
  have hA5 : squiralA 5 = 270 := by
    have h : squiralA 5 = 4 * squiralA 2 + 2 * squiralB 2 + 2 * squiralC 2 + squiralA 3 :=
      squiralA_three_mul_sub_one (n := 2) (by omega)
    omega
  have hA6 : squiralA 6 = 438 := by
    have h : squiralA 6 = squiralA 2 + 2 * squiralB 2 + 2 * squiralC 2 + 4 * squiralA 3 :=
      squiralA_three_mul (n := 2) (by omega)
    omega
  have hA7 : squiralA 7 = 630 := by
    have h : squiralA 7 = 9 * squiralA 3 := squiralA_three_mul_sub_two (n := 3) (by omega)
    omega
  have hA8 : squiralA 8 = 790 := by
    have h : squiralA 8 = 4 * squiralA 3 + 2 * squiralB 3 + 2 * squiralC 3 + squiralA 4 :=
      squiralA_three_mul_sub_one (n := 3) (by omega)
    omega
  have hA9 : squiralA 9 = 958 := by
    have h : squiralA 9 = squiralA 3 + 2 * squiralB 3 + 2 * squiralC 3 + 4 * squiralA 4 :=
      squiralA_three_mul (n := 3) (by omega)
    omega
  have hA10 : squiralA 10 = 1134 := by
    have h : squiralA 10 = 9 * squiralA 4 := squiralA_three_mul_sub_two (n := 4) (by omega)
    omega
  exact ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩

/-- Exact values of $B_n$ for $n = 1, \dots, 10$ (`table:initialvalues`):
$4, 36, 96, 192, 348, 528, 708, 872, 1044, 1332$. -/
theorem squiralB_initial_values :
    squiralB 1 = 4 ∧ squiralB 2 = 36 ∧ squiralB 3 = 96 ∧ squiralB 4 = 192 ∧
      squiralB 5 = 348 ∧ squiralB 6 = 528 ∧ squiralB 7 = 708 ∧ squiralB 8 = 872 ∧
      squiralB 9 = 1044 ∧ squiralB 10 = 1332 := by
  obtain ⟨hA1, hA2, hA3, hA4, hA5, _, _, _, _, _⟩ := squiralA_initial_values
  obtain ⟨hB1, hB2, hB3⟩ := squiralB_one_to_three
  have hB4 := squiralB_four
  have hC2 : squiralC 2 = 36 := (squiralB_eq_squiralC 2).symm.trans hB2
  have hC3 : squiralC 3 = 96 := (squiralB_eq_squiralC 3).symm.trans hB3
  have hB5 : squiralB 5 = 348 := by
    have h : squiralB 5 = 2 * squiralA 2 + 4 * squiralB 2 + squiralC 2 + 2 * squiralA 3 :=
      squiralB_three_mul_sub_one (n := 2) (by omega)
    omega
  have hB6 : squiralB 6 = 528 := by
    have h : squiralB 6 = 3 * squiralB 2 + 6 * squiralA 3 :=
      squiralB_three_mul (n := 2) (by omega)
    omega
  have hB7 : squiralB 7 = 708 := by
    have h : squiralB 7 = 6 * squiralA 3 + 3 * squiralB 3 :=
      squiralB_three_mul_sub_two (n := 3) (by omega)
    omega
  have hB8 : squiralB 8 = 872 := by
    have h : squiralB 8 = 2 * squiralA 3 + 4 * squiralB 3 + squiralC 3 + 2 * squiralA 4 :=
      squiralB_three_mul_sub_one (n := 3) (by omega)
    omega
  have hB9 : squiralB 9 = 1044 := by
    have h : squiralB 9 = 3 * squiralB 3 + 6 * squiralA 4 :=
      squiralB_three_mul (n := 3) (by omega)
    omega
  have hB10 : squiralB 10 = 1332 := by
    have h : squiralB 10 = 6 * squiralA 4 + 3 * squiralB 4 :=
      squiralB_three_mul_sub_two (n := 4) (by omega)
    omega
  exact ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10⟩

/-- Exact values of $C_n$ for $n = 1, \dots, 10$ (`table:initialvalues`):
$4, 36, 96, 192, 348, 528, 708, 872, 1044, 1332$. -/
theorem squiralC_initial_values :
    squiralC 1 = 4 ∧ squiralC 2 = 36 ∧ squiralC 3 = 96 ∧ squiralC 4 = 192 ∧
      squiralC 5 = 348 ∧ squiralC 6 = 528 ∧ squiralC 7 = 708 ∧ squiralC 8 = 872 ∧
      squiralC 9 = 1044 ∧ squiralC 10 = 1332 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := squiralB_initial_values
  exact ⟨(squiralB_eq_squiralC 1).symm.trans h1,
    (squiralB_eq_squiralC 2).symm.trans h2,
    (squiralB_eq_squiralC 3).symm.trans h3,
    (squiralB_eq_squiralC 4).symm.trans h4,
    (squiralB_eq_squiralC 5).symm.trans h5,
    (squiralB_eq_squiralC 6).symm.trans h6,
    (squiralB_eq_squiralC 7).symm.trans h7,
    (squiralB_eq_squiralC 8).symm.trans h8,
    (squiralB_eq_squiralC 9).symm.trans h9,
    (squiralB_eq_squiralC 10).symm.trans h10⟩

/-- Disproof of the printed middle sum in `eq:recA3n` (`squiral.tex:484–488`): at $n = 2$,
the left-hand side is $A_6 = 438$, whereas the printed sum evaluates to
$A_2 + 4 B_2 + C_2 + 3 A_3 = 404$. -/
theorem erratum_recA3n_middle_sum_false :
    ¬ (∀ n : ℕ, 2 ≤ n →
      squiralA (3 * n) =
        (phasePatterns 1 1 (3 * n) (3 * n)).ncard +
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n + 3) (3 * n)).ncard +
        (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard +
        (phasePatterns 1 1 (3 * n + 3) (3 * n + 3)).ncard) := by
  intro h
  have h2 := h 2 (by omega)
  obtain ⟨hAA, hAB, hCA, hAA1⟩ := phasePatterns_one_one_triple_rewrites (n := 2) (by omega)
  rw [hAA, hAB, hCA, hAA1, show 3 * 2 = 6 by rfl, show 2 + 1 = 3 by rfl] at h2
  clear hAA hAB hCA hAA1
  have hA2 := squiralA_initial_values.2.1
  have hA3 := squiralA_initial_values.2.2.1
  have hA6 := squiralA_initial_values.2.2.2.2.2.1
  have hB2 := squiralB_initial_values.2.1
  have hC2 := squiralC_initial_values.2.1
  omega

end Papers.arxiv_2409_09847
