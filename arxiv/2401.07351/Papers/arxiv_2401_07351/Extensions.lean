module

/- Source paper attribution (adapted work):
   Adapted from: Donald L. Kreher and Douglas R. Stinson,
   "On min-base palindromic representations of powers of 2", arXiv:2401.07351 (2024-01-14),
   https://arxiv.org/abs/2401.07351. Copyright (c) 2024 Donald L. Kreher and Douglas R. Stinson,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.NagellLjunggren
public import Papers.arxiv_2401_07351.Basic

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Extensions, Nagell--Ljunggren Classification, Conjectures, and Appendix Tables

Formalization of Sections 3 and 4 and Appendix Table 4 (`\label{tab5}`) and Table 5
(`\label{tab4}`) of Donald L. Kreher and Douglas R. Stinson, *On min-base palindromic
representations of powers of 2* (`arXiv:2401.07351`, 2024-01-14). All declarations — including
`Papers.arxiv_2401_07351.theorem_bugeaud_mihailescu` via
`PaperLib.Nat.bugeaudMihailescu_nagellLjunggren` — are proved unconditionally under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_07351.theorem_leonard_p`,
  `Papers.arxiv_2401_07351.theorem_leonard_p_odd_k`: prime-power base characterization
  `b = p ^ x - 1` for even-length palindromic representations of `p ^ n`.
- `Papers.arxiv_2401_07351.theorem_easy_I`, `Papers.arxiv_2401_07351.theorem_easy_II`,
  `Papers.arxiv_2401_07351.theorem_easy_III`,
  `Papers.arxiv_2401_07351.corollary_easy_two_pow_pm_one`,
  `Papers.arxiv_2401_07351.theorem_easy_III_counterexample`,
  `Papers.arxiv_2401_07351.corollary_easy_zero_counterexample`: base-`z` expansions of `z ^ n`,
  `z ^ n + 1`, and `z ^ n - 1`, `PaperLib.Nat.minPalindromicBase (2 ^ n ± 1) = 2` for `1 ≤ n`, and
  statement-discrepancy witnesses.
- `Papers.arxiv_2401_07351.nagellLjunggren_iff_palindromic_repunit`,
  `Papers.arxiv_2401_07351.theorem_bugeaud_mihailescu`,
  `Papers.arxiv_2401_07351.sporadic_nagellLjunggren_digits`: equivalence between Nagell--Ljunggren
  solutions and base-`x` repunits, the Bugeaud--Mihăilescu classification, and the three sporadic
  digit expansions.
- `Papers.arxiv_2401_07351.table5Entries`, `Papers.arxiv_2401_07351.table5Entries_def`,
  `Papers.arxiv_2401_07351.table5_verified`, `Papers.arxiv_2401_07351.table5_exhaustive`: exact
  verification and completeness of Appendix Table 4 (`\label{tab5}`, `1 ≤ n ≤ 30` in base `3`).
- `Papers.arxiv_2401_07351.table4Entries`, `Papers.arxiv_2401_07351.table4Entries_def`,
  `Papers.arxiv_2401_07351.table4_verified`, `Papers.arxiv_2401_07351.table4_exhaustive`: exact
  verification and completeness of Appendix Table 5 (`\label{tab4}`, `p ^ n < 2 ^ 30` for primes
  `3 ≤ p ≤ 29`).
- `Papers.arxiv_2401_07351.ConjectureA`, `Papers.arxiv_2401_07351.conjectureA_def`,
  `Papers.arxiv_2401_07351.ConjectureB`, `Papers.arxiv_2401_07351.conjectureB_def`,
  `Papers.arxiv_2401_07351.ConjectureC`, `Papers.arxiv_2401_07351.conjectureC_def`,
  `Papers.arxiv_2401_07351.ConjectureD`, `Papers.arxiv_2401_07351.conjectureD_def`,
  `Papers.arxiv_2401_07351.ConjectureE`, `Papers.arxiv_2401_07351.conjectureE_def`,
  `Papers.arxiv_2401_07351.conjectureB_implies_conjectureA`,
  `Papers.arxiv_2401_07351.conjectureB_implies_conjectureE`,
  `Papers.arxiv_2401_07351.minPalindromicBase_two_pow_sq_le`,
  `Papers.arxiv_2401_07351.conjectureC_boundary_sharpness`: Conjectures (a)--(e), conditional
  implications, and unconditional bounds and sharpness witnesses.

## Source correspondence

- `main.tex`, Section 3 (lines 673--731):
  - Theorem 3.1 (`\label{Leonard-p}`, lines 675--683): `theorem_leonard_p`,
    `theorem_leonard_p_odd_k`.
  - Theorem 3.2 (`\label{Easy}`, lines 687--694) and remark (line 697): `theorem_easy_I`,
    `theorem_easy_II`, `theorem_easy_III`, `corollary_easy_two_pow_pm_one`,
    `theorem_easy_III_counterexample`, `corollary_easy_zero_counterexample`.
  - Nagell--Ljunggren equation `(4)` (`\label{NL}`, lines 701--709) and Theorem 3.3
    (`[Bugeaud and Mihăilescu]`, lines 712--728): `nagellLjunggren_iff_palindromic_repunit`,
    `theorem_bugeaud_mihailescu`, `sporadic_nagellLjunggren_digits`.
- `main.tex`, Section 4 (lines 736--749):
  - Conjectures (a)--(e): `ConjectureA`, `conjectureA_def`, `ConjectureB`, `conjectureB_def`,
    `ConjectureC`, `conjectureC_def`, `ConjectureD`, `conjectureD_def`, `ConjectureE`,
    `conjectureE_def`, `conjectureB_implies_conjectureA`, `conjectureB_implies_conjectureE`,
    `minPalindromicBase_two_pow_sq_le`, `conjectureC_boundary_sharpness`.
- `main.tex`, Appendix (lines 805--969):
  - Table 4 (`\label{tab5}`, lines 810--851): `table5Entries`, `table5Entries_def`,
    `table5_verified`, `table5_exhaustive`.
  - Table 5 (`\label{tab4}`, lines 854--969): `table4Entries`, `table4Entries_def`,
    `table4_verified`, `table4_exhaustive`.

## Formalization notes

1. In Section 3, Theorem 3.2 (`\label{Easy}`, lines 687--694) and its remark (line 697):
   - Base `z ≥ 2` is required (`z = 1` is not a valid radix).
   - Parts (II) and (III) and `b(2 ^ n ± 1) = 2` require `1 ≤ n`; at `n = 0`, `2 ^ 0 + 1 = 2` has
     `PaperLib.Nat.minPalindromicBase 2 = 3 ≠ 2` (`corollary_easy_zero_counterexample`).
   - Part (III) writes `z ^ n - 1 = (1, 1, ..., 1)_z`, whereas `(1, 1, ..., 1)_z` equals
     `(z ^ n - 1) / (z - 1)` and `z ^ n - 1` has `n` digits equal to `z - 1` (`theorem_easy_III`,
     `theorem_easy_III_counterexample`). The left-hand sides of (I)--(III) also print `z = (...)_z`
     in place of `z ^ n`, `z ^ n + 1`, and `z ^ n - 1`.
2. On line 708, the repunit base subscript is printed as `z` instead of `x` from equation `(4)`
   (`\label{NL}`).
3. In Appendix Table 4 (`\label{tab5}`, line 813), the caption states `n ≤ 25` whereas the table
   rows (lines 818--847) list `1 ≤ n ≤ 30`. (The Appendix tables also place `\label{tab5}` before
   `\label{tab4}`, so they compile as Table 4 and Table 5 respectively.)
4. In Section 4 (lines 740--749), Conjectures (a) and (b) apply to `1 ≤ n` (at `n = 0`,
   `PaperLib.Nat.minPalindromicBase 1 = 2 ≠ 2 ^ x - 1`), and Conjecture (c) applies to `2 ≤ a`
   (`conjectureC_boundary_sharpness`).
-/

@[expose] public section

namespace Papers.arxiv_2401_07351

/-! ### Section 3: Prime-Power Even-Length Theorem and Base-`z` Representations -/

/-- If a prime power `p ^ n` has an even-length palindromic representation in base `b`, then
`b = p ^ x - 1` for some `1 ≤ x ≤ n`. -/
theorem theorem_leonard_p {p n b : ℕ} (hp : p.Prime)
    (hpal : PaperLib.Nat.IsPalindromicInBase b (p ^ n))
    (hlen : Even (Nat.digits b (p ^ n)).length) :
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ b = p ^ x - 1 :=
  PaperLib.Nat.exists_base_eq_prime_pow_sub_one_of_even_digits hp hpal hlen

/-- Variant of `theorem_leonard_p` indexed by the leading digit position `k` (with `k + 1`
digits and `Odd k`). -/
theorem theorem_leonard_p_odd_k {p n b k : ℕ} (hp : p.Prime)
    (hpal : PaperLib.Nat.IsPalindromicInBase b (p ^ n))
    (hlen : (Nat.digits b (p ^ n)).length = k + 1) (hk : Odd k) :
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ b = p ^ x - 1 := by
  have heven : Even (Nat.digits b (p ^ n)).length := by
    rw [hlen]
    exact hk.add_odd odd_one
  exact theorem_leonard_p hp hpal heven

/-- For `2 ≤ z`, the base-`z` digit expansion of `z ^ n` has `n` trailing zeros followed by `1`. -/
theorem theorem_easy_I {z n : ℕ} (hz : 2 ≤ z) :
    Nat.digits z (z ^ n) = List.replicate n 0 ++ [1] :=
  PaperLib.Nat.digits_pow hz

/-- For `2 ≤ z` and `1 ≤ n`, `z ^ n + 1` is an `(n + 1)`-digit palindrome in base `z` with
digits `[1] ++ List.replicate (n - 1) 0 ++ [1]`. -/
theorem theorem_easy_II {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    PaperLib.Nat.IsPalindromicOfDigitsLen z (n + 1) (z ^ n + 1) ∧
      Nat.digits z (z ^ n + 1) = [1] ++ List.replicate (n - 1) 0 ++ [1] :=
  ⟨PaperLib.Nat.isPalindromicOfDigitsLen_pow_add_one hz hn, PaperLib.Nat.digits_pow_add_one hz hn⟩

/-- Base-`z` digit expansion of `z ^ n - 1` for `2 ≤ z` and `1 ≤ n`: `z ^ n - 1` is an
`n`-digit palindrome in base `z` with all digits equal to `z - 1`. -/
theorem theorem_easy_III {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    PaperLib.Nat.IsPalindromicOfDigitsLen z n (z ^ n - 1) ∧
      Nat.digits z (z ^ n - 1) = List.replicate n (z - 1) :=
  ⟨PaperLib.Nat.isPalindromicOfDigitsLen_pow_sub_one hz hn, PaperLib.Nat.digits_pow_sub_one hz hn⟩

/-- For every `1 ≤ n`, both `2 ^ n + 1` and `2 ^ n - 1` have minimum palindromic base `2`. -/
theorem corollary_easy_two_pow_pm_one {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Nat.minPalindromicBase (2 ^ n + 1) = 2 ∧
      PaperLib.Nat.minPalindromicBase (2 ^ n - 1) = 2 :=
  ⟨PaperLib.Nat.minPalindromicBase_two_pow_add_one hn,
    PaperLib.Nat.minPalindromicBase_two_pow_sub_one hn⟩

/-- Witness showing that `(1, 1)_3 ≠ 3 ^ 2 - 1` while `3 ^ 2 - 1 = (2, 2)_3`. -/
theorem theorem_easy_III_counterexample :
    Nat.ofDigits 3 (List.replicate 2 1) ≠ 3 ^ 2 - 1 ∧ Nat.digits 3 (3 ^ 2 - 1) = [2, 2] :=
  ⟨by decide, PaperLib.Nat.digits_pow_sub_one (z := 3) (n := 2) (by decide) (by decide)⟩

/-- Witness showing `1 ≤ n` cannot be dropped in `corollary_easy_two_pow_pm_one`:
`PaperLib.Nat.minPalindromicBase (2 ^ 0 + 1) = 3 ≠ 2`. -/
theorem corollary_easy_zero_counterexample : PaperLib.Nat.minPalindromicBase (2 ^ 0 + 1) ≠ 2 := by
  rw [show 2 ^ 0 + 1 = 2 by rfl, PaperLib.Nat.minPalindromicBase_two]
  decide

/-! ### Section 3 (continued): Nagell--Ljunggren Equation and Bugeaud--Mihăilescu -/

/-- Equivalence between Nagell--Ljunggren solutions `(x, y, n, q)` and `n`-digit base-`x`
repunit representations of `y ^ q` for `2 ≤ x`, `3 ≤ n`, `2 ≤ q`. -/
theorem nagellLjunggren_iff_palindromic_repunit {x y n q : ℕ}
    (hx : 2 ≤ x) (hn : 3 ≤ n) (hq : 2 ≤ q) :
    PaperLib.Nat.IsNagellLjunggrenSolution x y n q ↔ Nat.digits x (y ^ q) = List.replicate n 1 :=
  PaperLib.Nat.isNagellLjunggrenSolution_iff_digits hx hn hq

/-- Bugeaud--Mihăilescu classification: every base-`x` repunit `n`-digit representation of `y ^ q`
with `2 ≤ x`, `3 ≤ n`, `2 ≤ q` satisfying `q = 2`, `3 ∣ n`, `4 ∣ n`, or `q = 3 ∧ n % 6 ≠ 5` is
one of `(3, 11, 5, 2)`, `(7, 20, 4, 2)`, or `(18, 7, 3, 3)`. -/
theorem theorem_bugeaud_mihailescu {x y n q : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n) (hq : 2 ≤ q)
    (hdigits : Nat.digits x (y ^ q) = List.replicate n 1)
    (hcase : q = 2 ∨ 3 ∣ n ∨ 4 ∣ n ∨ (q = 3 ∧ n % 6 ≠ 5)) :
    PaperLib.Nat.IsSporadicNagellLjunggrenSolution x y n q :=
  PaperLib.Nat.nagellLjunggren_of_digits_eq_replicate_one hx hn hq hdigits hcase

/-- Explicit base-`x` digit lists of the three sporadic Nagell--Ljunggren solutions
`11 ^ 2 = (1,1,1,1,1)_3`, `20 ^ 2 = (1,1,1,1)_7`, and `7 ^ 3 = (1,1,1)_{18}`. -/
theorem sporadic_nagellLjunggren_digits :
    Nat.digits 3 (11 ^ 2) = [1, 1, 1, 1, 1] ∧
      Nat.digits 7 (20 ^ 2) = [1, 1, 1, 1] ∧
      Nat.digits 18 (7 ^ 3) = [1, 1, 1] :=
  ⟨PaperLib.Nat.isNagellLjunggrenSolution_three_eleven_five_two.digits_eq,
    PaperLib.Nat.isNagellLjunggrenSolution_seven_twenty_four_two.digits_eq,
    PaperLib.Nat.isNagellLjunggrenSolution_eighteen_seven_three_three.digits_eq⟩

/-! ### Appendix Table 4 (`\label{tab5}`): Base-3 Expansions of `2 ^ n` (`1 ≤ n ≤ 30`) -/

/-- All 30 rows `(n, α, beDigits)` representing `2 ^ n` in base `3` for `1 ≤ n ≤ 30`
(big-endian digit lists scaled by `α`). -/
def table5Entries : List (ℕ × ℕ × List ℕ) :=
  [ (1, 2, [1]),
    (2, 1, [1, 1]),
    (3, 2, [1, 1]),
    (4, 1, [1, 2, 1]),
    (5, 1, [1, 0, 1, 2]),
    (6, 1, [2, 1, 0, 1]),
    (7, 1, [1, 1, 2, 0, 2]),
    (8, 1, [1, 0, 0, 1, 1, 1]),
    (9, 2, [1, 0, 0, 1, 1, 1]),
    (10, 1, [1, 1, 0, 1, 2, 2, 1]),
    (11, 1, [2, 2, 1, 0, 2, 1, 2]),
    (12, 1, [1, 2, 1, 2, 1, 2, 0, 1]),
    (13, 1, [1, 0, 2, 0, 2, 0, 1, 0, 2]),
    (14, 1, [2, 1, 1, 1, 1, 0, 2, 1, 1]),
    (15, 1, [1, 1, 2, 2, 2, 2, 1, 1, 2, 2]),
    (16, 1, [1, 0, 0, 2, 2, 2, 2, 0, 0, 2, 1]),
    (17, 1, [2, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2]),
    (18, 1, [1, 1, 1, 0, 2, 2, 1, 2, 1, 0, 0, 1]),
    (19, 1, [2, 2, 2, 1, 2, 2, 0, 1, 2, 0, 0, 2]),
    (20, 1, [1, 2, 2, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1]),
    (21, 1, [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 2]),
    (22, 1, [2, 1, 2, 2, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1]),
    (23, 1, [1, 2, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2]),
    (24, 1, [1, 0, 1, 1, 1, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1]),
    (25, 1, [2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2]),
    (26, 1, [1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]),
    (27, 1, [1, 0, 0, 1, 0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2]),
    (28, 1, [2, 0, 0, 2, 0, 1, 0, 0, 2, 2, 2, 1, 0, 1, 2, 2, 2, 1]),
    (29, 1, [1, 1, 0, 1, 1, 0, 2, 0, 1, 2, 2, 1, 2, 1, 0, 2, 2, 1, 2]),
    (30, 1, [2, 2, 0, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 2, 0, 1]) ]

/-- Definitional equality for `table5Entries`. -/
theorem table5Entries_def :
    table5Entries =
      [ (1, 2, [1]), (2, 1, [1, 1]), (3, 2, [1, 1]), (4, 1, [1, 2, 1]),
        (5, 1, [1, 0, 1, 2]), (6, 1, [2, 1, 0, 1]), (7, 1, [1, 1, 2, 0, 2]),
        (8, 1, [1, 0, 0, 1, 1, 1]), (9, 2, [1, 0, 0, 1, 1, 1]),
        (10, 1, [1, 1, 0, 1, 2, 2, 1]), (11, 1, [2, 2, 1, 0, 2, 1, 2]),
        (12, 1, [1, 2, 1, 2, 1, 2, 0, 1]), (13, 1, [1, 0, 2, 0, 2, 0, 1, 0, 2]),
        (14, 1, [2, 1, 1, 1, 1, 0, 2, 1, 1]), (15, 1, [1, 1, 2, 2, 2, 2, 1, 1, 2, 2]),
        (16, 1, [1, 0, 0, 2, 2, 2, 2, 0, 0, 2, 1]),
        (17, 1, [2, 0, 1, 2, 2, 2, 1, 0, 1, 1, 2]),
        (18, 1, [1, 1, 1, 0, 2, 2, 1, 2, 1, 0, 0, 1]),
        (19, 1, [2, 2, 2, 1, 2, 2, 0, 1, 2, 0, 0, 2]),
        (20, 1, [1, 2, 2, 2, 0, 2, 1, 1, 0, 1, 0, 1, 1]),
        (21, 1, [1, 0, 2, 2, 1, 1, 1, 2, 2, 0, 2, 0, 2, 2]),
        (22, 1, [2, 1, 2, 2, 0, 0, 0, 2, 1, 1, 1, 1, 2, 1]),
        (23, 1, [1, 2, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2]),
        (24, 1, [1, 0, 1, 1, 1, 2, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1]),
        (25, 1, [2, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2]),
        (26, 1, [1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1]),
        (27, 1, [1, 0, 0, 1, 0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2]),
        (28, 1, [2, 0, 0, 2, 0, 1, 0, 0, 2, 2, 2, 1, 0, 1, 2, 2, 2, 1]),
        (29, 1, [1, 1, 0, 1, 1, 0, 2, 0, 1, 2, 2, 1, 2, 1, 0, 2, 2, 1, 2]),
        (30, 1, [2, 2, 0, 2, 2, 1, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 2, 0, 1]) ] :=
  rfl

private lemma digits_reverse_eq_scaled_of_checks {b α val : ℕ} {beDigits : List ℕ}
    (hb : 1 < b) (hα : 0 < α)
    (hhead : (match beDigits with | [] => false | d₀ :: _ => decide (0 < d₀)) = true)
    (hlt : beDigits.all (fun d ↦ decide (α * d < b)) = true)
    (hof : Nat.ofDigits b (beDigits.map (α * ·)).reverse = val) :
    (Nat.digits b val).reverse = beDigits.map (α * ·) := by
  cases beDigits with
  | nil => simp at hhead
  | cons d₀ ds =>
    simp only [decide_eq_true_eq] at hhead
    set scaled : List ℕ := (d₀ :: ds).map (α * ·)
    set leDigits : List ℕ := scaled.reverse
    have hlt_le : ∀ d ∈ leDigits, d < b := by
      intro d hd
      rw [List.mem_reverse, List.mem_map] at hd
      obtain ⟨x, hx, rfl⟩ := hd
      simpa using List.all_eq_true.mp hlt x hx
    have hlast_le : ∀ hne : leDigits ≠ [], leDigits.getLast hne ≠ 0 := by
      intro hne
      have hlast_eq : leDigits.getLast hne = α * d₀ := by
        simp [leDigits, scaled]
      rw [hlast_eq]
      exact Nat.mul_ne_zero hα.ne' hhead.ne'
    have hdig : Nat.digits b val = leDigits := by
      rw [← hof]
      exact Nat.digits_ofDigits b hb leDigits hlt_le hlast_le
    rw [hdig, List.reverse_reverse]

private def checkTable5Entry (e : ℕ × ℕ × List ℕ) : Bool :=
  let (n, α, beDigits) := e
  let scaled := beDigits.map (α * ·)
  decide (1 ≤ n) && decide (n ≤ 30) && decide (0 < α) &&
    (match beDigits with
    | [] => false
    | d₀ :: _ => decide (0 < d₀)) &&
    beDigits.all (fun d ↦ decide (α * d < 3)) &&
    (Nat.ofDigits 3 scaled.reverse == 2 ^ n) &&
    ((scaled == scaled.reverse) == decide (n ≤ 4))

/-- Exact verification of every row of `table5Entries` (`1 ≤ n ≤ 30`): `2 ^ n` has base-`3`
big-endian digits `beDigits.map (α * ·)`, and is palindromic in base `3` iff `n ≤ 4`. -/
theorem table5_verified {n α : ℕ} {beDigits : List ℕ}
    (h : (n, α, beDigits) ∈ table5Entries) :
    1 ≤ n ∧ n ≤ 30 ∧ (Nat.digits 3 (2 ^ n)).reverse = beDigits.map (α * ·) ∧
      (PaperLib.Nat.IsPalindromicInBase 3 (2 ^ n) ↔ n ≤ 4) := by
  have hall : table5Entries.all checkTable5Entry = true := by decide
  have hchk : checkTable5Entry (n, α, beDigits) = true := List.all_eq_true.mp hall _ h
  simp only [checkTable5Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hn1, hn30⟩, hα⟩, hhead⟩, hlt⟩, hof⟩, hpal_bool⟩
  have hrev : (Nat.digits 3 (2 ^ n)).reverse = beDigits.map (α * ·) :=
    digits_reverse_eq_scaled_of_checks (by decide) hα
      (by simpa [decide_eq_true_eq] using hhead) (by simpa using hlt) hof
  refine ⟨hn1, hn30, hrev, ?_⟩
  rw [PaperLib.Nat.isPalindromicInBase_iff_reverse_eq]
  have hdig_eq : Nat.digits 3 (2 ^ n) = (beDigits.map (α * ·)).reverse := by
    rw [← hrev, List.reverse_reverse]
  have hrev_iff :
      (Nat.digits 3 (2 ^ n)).reverse = Nat.digits 3 (2 ^ n) ↔
        (beDigits.map (α * ·) == (beDigits.map (α * ·)).reverse) = true := by
    rw [hrev, hdig_eq, beq_iff_eq]
  have hbool_iff :
      (beDigits.map (α * ·) == (beDigits.map (α * ·)).reverse) = true ↔ n ≤ 4 := by
    rw [hpal_bool, decide_eq_true_eq]
  constructor
  · intro ⟨_, _, heq⟩
    exact hbool_iff.mp (hrev_iff.mp heq)
  · intro hn4
    exact ⟨by decide, pow_pos two_pos n, hrev_iff.mpr (hbool_iff.mpr hn4)⟩

/-- Completeness of `table5Entries`: every `1 ≤ n ≤ 30` appears as the first coordinate of a row
in `table5Entries`. -/
theorem table5_exhaustive {n : ℕ} (h1 : 1 ≤ n) (h30 : n ≤ 30) :
    ∃ α beDigits, (n, α, beDigits) ∈ table5Entries := by
  have hcov : (List.range' 1 30).all (fun m ↦ table5Entries.any (fun e ↦ e.1 == m)) = true := by
    decide
  have hmem : n ∈ List.range' 1 30 := List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩
  have hany := List.all_eq_true.mp hcov n hmem
  obtain ⟨⟨m, α, beDigits⟩, hm_mem, hm_eq⟩ := List.any_eq_true.mp hany
  have hm_n : m = n := beq_iff_eq.mp hm_eq
  subst hm_n
  exact ⟨α, beDigits, hm_mem⟩

/-! ### Appendix Table 5 (`\label{tab4}`): Prime Powers `p ^ n < 2 ^ 30` (`3 ≤ p ≤ 29`) -/

/-- All 82 rows `(p, n, b, α, beDigits)` covering every prime power `p ^ n < 2 ^ 30` with
`3 ≤ p ≤ 29` prime and `1 ≤ n`, giving its minimum palindromic base `b`, multiplier `α`, and
scaled big-endian base-`b` digits. -/
def table4Entries : List (ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [ (3, 1, 2, 1, [1, 1]), (3, 2, 2, 1, [1, 0, 0, 1]), (3, 3, 2, 1, [1, 1, 0, 1, 1]),
    (3, 4, 8, 1, [1, 2, 1]), (3, 5, 8, 3, [1, 2, 1]), (3, 6, 8, 1, [1, 3, 3, 1]),
    (3, 7, 24, 1, [3, 19, 3]), (3, 8, 8, 1, [1, 4, 6, 4, 1]), (3, 9, 26, 1, [1, 3, 3, 1]),
    (3, 10, 26, 3, [1, 3, 3, 1]), (3, 11, 80, 27, [1, 2, 1]), (3, 12, 26, 1, [1, 4, 6, 4, 1]),
    (3, 13, 26, 3, [1, 4, 6, 4, 1]), (3, 14, 80, 9, [1, 3, 3, 1]),
    (3, 15, 26, 1, [1, 5, 10, 10, 5, 1]), (3, 16, 80, 1, [1, 4, 6, 4, 1]),
    (3, 17, 80, 3, [1, 4, 6, 4, 1]), (3, 18, 26, 1, [1, 6, 15, 20, 15, 6, 1]),
    (5, 1, 2, 1, [1, 0, 1]), (5, 2, 4, 1, [1, 2, 1]), (5, 3, 4, 1, [1, 3, 3, 1]),
    (5, 4, 24, 1, [1, 2, 1]), (5, 5, 24, 5, [1, 2, 1]), (5, 6, 24, 1, [1, 3, 3, 1]),
    (5, 7, 24, 5, [1, 3, 3, 1]), (5, 8, 24, 1, [1, 4, 6, 4, 1]), (5, 9, 124, 1, [1, 3, 3, 1]),
    (5, 10, 24, 1, [1, 5, 10, 10, 5, 1]), (5, 11, 124, 25, [1, 3, 3, 1]),
    (5, 12, 24, 1, [1, 6, 15, 20, 15, 6, 1]), (7, 1, 2, 1, [1, 1, 1]), (7, 2, 6, 1, [1, 2, 1]),
    (7, 3, 6, 1, [1, 3, 3, 1]), (7, 4, 18, 7, [1, 1, 1]), (7, 5, 38, 1, [11, 24, 11]),
    (7, 6, 18, 1, [1, 2, 3, 2, 1]), (7, 7, 48, 7, [1, 3, 3, 1]), (7, 8, 48, 1, [1, 4, 6, 4, 1]),
    (7, 9, 18, 1, [1, 3, 6, 7, 6, 3, 1]), (7, 10, 48, 1, [1, 5, 10, 10, 5, 1]),
    (11, 1, 10, 1, [1, 1]), (11, 2, 3, 1, [1, 1, 1, 1, 1]), (11, 3, 10, 1, [1, 3, 3, 1]),
    (11, 4, 10, 1, [1, 4, 6, 4, 1]), (11, 5, 56, 1, [51, 19, 51]),
    (11, 6, 35, 1, [1, 6, 11, 6, 1]), (11, 7, 120, 11, [1, 3, 3, 1]),
    (11, 8, 120, 1, [1, 4, 6, 4, 1]), (13, 1, 3, 1, [1, 1, 1]), (13, 2, 12, 1, [1, 2, 1]),
    (13, 3, 12, 1, [1, 3, 3, 1]), (13, 4, 12, 1, [1, 4, 6, 4, 1]),
    (13, 5, 12, 1, [1, 5, 10, 10, 5, 1]), (13, 6, 168, 1, [1, 3, 3, 1]),
    (13, 7, 168, 13, [1, 3, 3, 1]), (13, 8, 168, 1, [1, 4, 6, 4, 1]),
    (17, 1, 2, 1, [1, 0, 0, 0, 1]), (17, 2, 4, 1, [1, 0, 2, 0, 1]),
    (17, 3, 4, 1, [1, 0, 3, 0, 3, 0, 1]), (17, 4, 16, 1, [1, 4, 6, 4, 1]),
    (17, 5, 16, 1, [1, 5, 10, 10, 5, 1]), (17, 6, 63, 1, [1, 33, 33, 33, 1]),
    (17, 7, 288, 17, [1, 3, 3, 1]), (19, 1, 18, 1, [1, 1]), (19, 2, 15, 1, [1, 9, 1]),
    (19, 3, 18, 1, [1, 3, 3, 1]), (19, 4, 18, 1, [1, 4, 6, 4, 1]),
    (19, 5, 18, 1, [1, 5, 10, 10, 5, 1]), (19, 6, 360, 1, [1, 3, 3, 1]),
    (19, 7, 360, 19, [1, 3, 3, 1]), (23, 1, 3, 1, [2, 1, 2]), (23, 2, 22, 1, [1, 2, 1]),
    (23, 3, 22, 1, [1, 3, 3, 1]), (23, 4, 22, 1, [1, 4, 6, 4, 1]),
    (23, 5, 22, 1, [1, 5, 10, 10, 5, 1]), (23, 6, 22, 1, [1, 6, 15, 20, 15, 6, 1]),
    (29, 1, 4, 1, [1, 3, 1]), (29, 2, 21, 1, [1, 19, 1]), (29, 3, 28, 1, [1, 3, 3, 1]),
    (29, 4, 28, 1, [1, 4, 6, 4, 1]), (29, 5, 28, 1, [1, 5, 10, 10, 5, 1]),
    (29, 6, 28, 1, [1, 6, 15, 20, 15, 6, 1]) ]

/-- Definitional equality for `table4Entries`. -/
theorem table4Entries_def :
    table4Entries =
      [ (3, 1, 2, 1, [1, 1]), (3, 2, 2, 1, [1, 0, 0, 1]), (3, 3, 2, 1, [1, 1, 0, 1, 1]),
        (3, 4, 8, 1, [1, 2, 1]), (3, 5, 8, 3, [1, 2, 1]), (3, 6, 8, 1, [1, 3, 3, 1]),
        (3, 7, 24, 1, [3, 19, 3]), (3, 8, 8, 1, [1, 4, 6, 4, 1]), (3, 9, 26, 1, [1, 3, 3, 1]),
        (3, 10, 26, 3, [1, 3, 3, 1]), (3, 11, 80, 27, [1, 2, 1]), (3, 12, 26, 1, [1, 4, 6, 4, 1]),
        (3, 13, 26, 3, [1, 4, 6, 4, 1]), (3, 14, 80, 9, [1, 3, 3, 1]),
        (3, 15, 26, 1, [1, 5, 10, 10, 5, 1]), (3, 16, 80, 1, [1, 4, 6, 4, 1]),
        (3, 17, 80, 3, [1, 4, 6, 4, 1]), (3, 18, 26, 1, [1, 6, 15, 20, 15, 6, 1]),
        (5, 1, 2, 1, [1, 0, 1]), (5, 2, 4, 1, [1, 2, 1]), (5, 3, 4, 1, [1, 3, 3, 1]),
        (5, 4, 24, 1, [1, 2, 1]), (5, 5, 24, 5, [1, 2, 1]), (5, 6, 24, 1, [1, 3, 3, 1]),
        (5, 7, 24, 5, [1, 3, 3, 1]), (5, 8, 24, 1, [1, 4, 6, 4, 1]), (5, 9, 124, 1, [1, 3, 3, 1]),
        (5, 10, 24, 1, [1, 5, 10, 10, 5, 1]), (5, 11, 124, 25, [1, 3, 3, 1]),
        (5, 12, 24, 1, [1, 6, 15, 20, 15, 6, 1]), (7, 1, 2, 1, [1, 1, 1]), (7, 2, 6, 1, [1, 2, 1]),
        (7, 3, 6, 1, [1, 3, 3, 1]), (7, 4, 18, 7, [1, 1, 1]), (7, 5, 38, 1, [11, 24, 11]),
        (7, 6, 18, 1, [1, 2, 3, 2, 1]), (7, 7, 48, 7, [1, 3, 3, 1]), (7, 8, 48, 1, [1, 4, 6, 4, 1]),
        (7, 9, 18, 1, [1, 3, 6, 7, 6, 3, 1]), (7, 10, 48, 1, [1, 5, 10, 10, 5, 1]),
        (11, 1, 10, 1, [1, 1]), (11, 2, 3, 1, [1, 1, 1, 1, 1]), (11, 3, 10, 1, [1, 3, 3, 1]),
        (11, 4, 10, 1, [1, 4, 6, 4, 1]), (11, 5, 56, 1, [51, 19, 51]),
        (11, 6, 35, 1, [1, 6, 11, 6, 1]), (11, 7, 120, 11, [1, 3, 3, 1]),
        (11, 8, 120, 1, [1, 4, 6, 4, 1]), (13, 1, 3, 1, [1, 1, 1]), (13, 2, 12, 1, [1, 2, 1]),
        (13, 3, 12, 1, [1, 3, 3, 1]), (13, 4, 12, 1, [1, 4, 6, 4, 1]),
        (13, 5, 12, 1, [1, 5, 10, 10, 5, 1]), (13, 6, 168, 1, [1, 3, 3, 1]),
        (13, 7, 168, 13, [1, 3, 3, 1]), (13, 8, 168, 1, [1, 4, 6, 4, 1]),
        (17, 1, 2, 1, [1, 0, 0, 0, 1]), (17, 2, 4, 1, [1, 0, 2, 0, 1]),
        (17, 3, 4, 1, [1, 0, 3, 0, 3, 0, 1]), (17, 4, 16, 1, [1, 4, 6, 4, 1]),
        (17, 5, 16, 1, [1, 5, 10, 10, 5, 1]), (17, 6, 63, 1, [1, 33, 33, 33, 1]),
        (17, 7, 288, 17, [1, 3, 3, 1]), (19, 1, 18, 1, [1, 1]), (19, 2, 15, 1, [1, 9, 1]),
        (19, 3, 18, 1, [1, 3, 3, 1]), (19, 4, 18, 1, [1, 4, 6, 4, 1]),
        (19, 5, 18, 1, [1, 5, 10, 10, 5, 1]), (19, 6, 360, 1, [1, 3, 3, 1]),
        (19, 7, 360, 19, [1, 3, 3, 1]), (23, 1, 3, 1, [2, 1, 2]), (23, 2, 22, 1, [1, 2, 1]),
        (23, 3, 22, 1, [1, 3, 3, 1]), (23, 4, 22, 1, [1, 4, 6, 4, 1]),
        (23, 5, 22, 1, [1, 5, 10, 10, 5, 1]), (23, 6, 22, 1, [1, 6, 15, 20, 15, 6, 1]),
        (29, 1, 4, 1, [1, 3, 1]), (29, 2, 21, 1, [1, 19, 1]), (29, 3, 28, 1, [1, 3, 3, 1]),
        (29, 4, 28, 1, [1, 4, 6, 4, 1]), (29, 5, 28, 1, [1, 5, 10, 10, 5, 1]),
        (29, 6, 28, 1, [1, 6, 15, 20, 15, 6, 1]) ] :=
  rfl

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29]

private lemma prime_bounds_of_mem_smallPrimes {p : ℕ} (hp : p ∈ smallPrimes) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 29 := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide⟩

private def noPalLoopChunked (fuel N b k : ℕ) : Bool :=
  if k ≤ 150 then noPalLoop fuel N b k
  else if k ≤ 300 then noPalLoop fuel N b 150 && noPalLoop fuel N (b + 150) (k - 150)
  else noPalLoop fuel N b 150 && noPalLoop fuel N (b + 150) 150 &&
    noPalLoop fuel N (b + 300) (k - 300)

private lemma noPalLoop_of_noPalLoopChunked {fuel N b k : ℕ} (hk : k ≤ 450)
    (h : noPalLoopChunked fuel N b k = true) : noPalLoop fuel N b k = true := by
  dsimp only [noPalLoopChunked] at h
  split_ifs at h with h150 h300
  · exact h
  · have hk_eq : k = 150 + (k - 150) := by omega
    rw [hk_eq, noPalLoop_add]
    exact h
  · have hk_eq : k = 300 + (k - 300) := by omega
    have h300_eq : (300 : ℕ) = 150 + 150 := by decide
    rw [hk_eq, noPalLoop_add, h300_eq, noPalLoop_add]
    simpa [Nat.add_assoc] using h

private def checkTable4Entry (e : ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (p, n, b, α, beDigits) := e
  let val := p ^ n
  let scaled := beDigits.map (α * ·)
  smallPrimes.elem p && decide (1 < b) && decide (b ≤ 450) && decide (0 < α) &&
    decide (val < 2 ^ 30) &&
    (match beDigits with
    | [] => false
    | d₀ :: _ => decide (0 < d₀)) &&
    beDigits.all (fun d ↦ decide (α * d < b)) &&
    (Nat.ofDigits b scaled.reverse == val) &&
    (scaled == scaled.reverse) &&
    noPalLoopChunked 30 val 2 (b - 2)

private lemma table4_row_sound {p n b α : ℕ} {beDigits : List ℕ}
    (hchk : checkTable4Entry (p, n, b, α, beDigits) = true) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 29 ∧ p ^ n < 2 ^ 30 ∧
      PaperLib.Nat.IsPalindromicInBase b (p ^ n) ∧
      (Nat.digits b (p ^ n)).reverse = beDigits.map (α * ·) ∧
      PaperLib.Nat.minPalindromicBase (p ^ n) = b := by
  simp only [checkTable4Entry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp_mem, hb1⟩, hb450⟩, hα⟩, hlt30⟩, hhead⟩, hlt_b⟩, hof⟩, hrev_eq⟩,
    hloop_chunk⟩
  obtain ⟨hp_prime, hp3, hp29⟩ := prime_bounds_of_mem_smallPrimes (List.mem_of_elem_eq_true hp_mem)
  have hrev : (Nat.digits b (p ^ n)).reverse = beDigits.map (α * ·) :=
    digits_reverse_eq_scaled_of_checks hb1 hα
      (by simpa [decide_eq_true_eq] using hhead) (by simpa using hlt_b) hof
  have hpal_rev : (Nat.digits b (p ^ n)).reverse = Nat.digits b (p ^ n) := by
    rw [hrev]
    calc
      beDigits.map (α * ·) = (beDigits.map (α * ·)).reverse := hrev_eq
      _ = Nat.digits b (p ^ n) := by rw [← hrev, List.reverse_reverse]
  have hpal : PaperLib.Nat.IsPalindromicInBase b (p ^ n) :=
    PaperLib.Nat.isPalindromicInBase_iff_reverse_eq.mpr ⟨hb1, pow_pos hp_prime.pos n, hpal_rev⟩
  have hloop : noPalLoop 30 (p ^ n) 2 (b - 2) = true :=
    noPalLoop_of_noPalLoopChunked (by omega) hloop_chunk
  exact ⟨hp_prime, hp3, hp29, hlt30, hpal, hrev,
    minPalindromicBase_eq_of_noPalLoop hpal hlt30 hloop⟩

private lemma table4Entries_all_check : table4Entries.all checkTable4Entry = true := by
  have hprimes : table4Entries.all (fun e ↦ smallPrimes.elem e.1) = true := by decide
  have h3 : (table4Entries.filter (fun e ↦ e.1 == 3)).all checkTable4Entry = true := by decide
  have h5 : (table4Entries.filter (fun e ↦ e.1 == 5)).all checkTable4Entry = true := by decide
  have h7 : (table4Entries.filter (fun e ↦ e.1 == 7)).all checkTable4Entry = true := by decide
  have h11 : (table4Entries.filter (fun e ↦ e.1 == 11)).all checkTable4Entry = true := by decide
  have h13 : (table4Entries.filter (fun e ↦ e.1 == 13)).all checkTable4Entry = true := by decide
  have h17 : (table4Entries.filter (fun e ↦ e.1 == 17)).all checkTable4Entry = true := by decide
  have h19 : (table4Entries.filter (fun e ↦ e.1 == 19)).all checkTable4Entry = true := by decide
  have h23 : (table4Entries.filter (fun e ↦ e.1 == 23)).all checkTable4Entry = true := by decide
  have h29 : (table4Entries.filter (fun e ↦ e.1 == 29)).all checkTable4Entry = true := by decide
  rw [List.all_eq_true]
  intro e he
  have hmem_sp : e.1 ∈ smallPrimes :=
    List.mem_of_elem_eq_true (List.all_eq_true.mp hprimes e he)
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hmem_sp
  rcases hmem_sp with hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact List.all_eq_true.mp h3 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h5 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h7 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h11 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h13 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h17 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h19 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h23 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)
  · exact List.all_eq_true.mp h29 e (List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hp⟩)

/-- Exact verification of every row `(p, n, b, α, beDigits) ∈ table4Entries`: `p` is prime with
`3 ≤ p ≤ 29`, `p ^ n < 2 ^ 30`, `p ^ n` has base-`b` big-endian digits `beDigits.map (α * ·)`,
and `PaperLib.Nat.minPalindromicBase (p ^ n) = b`. -/
theorem table4_verified {p n b α : ℕ} {beDigits : List ℕ}
    (h : (p, n, b, α, beDigits) ∈ table4Entries) :
    p.Prime ∧ 3 ≤ p ∧ p ≤ 29 ∧ p ^ n < 2 ^ 30 ∧
      PaperLib.Nat.IsPalindromicInBase b (p ^ n) ∧
      (Nat.digits b (p ^ n)).reverse = beDigits.map (α * ·) ∧
      PaperLib.Nat.minPalindromicBase (p ^ n) = b :=
  table4_row_sound (List.all_eq_true.mp table4Entries_all_check _ h)

/-- Completeness of `table4Entries`: every `(p, n)` with `p` prime, `3 ≤ p ≤ 29`, `1 ≤ n`, and
`p ^ n < 2 ^ 30` appears in `table4Entries`. -/
theorem table4_exhaustive {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp29 : p ≤ 29)
    (hn1 : 1 ≤ n) (hlt : p ^ n < 2 ^ 30) :
    ∃ b α beDigits, (p, n, b, α, beDigits) ∈ table4Entries := by
  have hp_mem : p ∈ smallPrimes := by
    have hlist :
        (List.range 30).all (fun q ↦ !decide (Nat.Prime q ∧ 3 ≤ q) || smallPrimes.elem q) =
          true := by
      decide
    have hq := List.all_eq_true.mp hlist p (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
      not_le] at hq
    rcases hq with hnot | helem
    · exact False.elim (by have hlt3 : p < 3 := hnot hp; omega)
    · exact List.mem_of_elem_eq_true helem
  have hn18 : n ≤ 18 := by
    by_contra! hn19
    have hpow3 : 3 ^ 19 ≤ p ^ 19 := Nat.pow_le_pow_left hp3 19
    have hpow_n : p ^ 19 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn19
    have h230 : 2 ^ 30 ≤ 3 ^ 19 := by decide
    omega
  have hcov :
      smallPrimes.all (fun q ↦ (List.range' 1 18).all (fun m ↦
        !decide (q ^ m < 2 ^ 30) || table4Entries.any (fun e ↦ e.1 == q && e.2.1 == m))) =
        true := by
    decide
  have hq := List.all_eq_true.mp hcov p hp_mem
  have hm := List.all_eq_true.mp hq n (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  have hlt_b : decide (p ^ n < 2 ^ 30) = true := decide_eq_true hlt
  rw [hlt_b] at hm
  simp only [Bool.not_true, Bool.false_or] at hm
  obtain ⟨⟨p', n', b, α, beDigits⟩, hmem, heq⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact ⟨b, α, beDigits, hmem⟩

/-! ### Section 4: Conjectures (a)--(e) and Implications -/

/-- Kreher--Stinson Conjecture (a): for every `n ≥ 1`,
`PaperLib.Nat.minPalindromicBase (2 ^ n)` has the form `2 ^ x - 1` for some `x`. -/
def ConjectureA : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1

/-- Definitional equality for `ConjectureA`. -/
theorem conjectureA_def :
    ConjectureA = (∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, PaperLib.Nat.minPalindromicBase (2 ^ n) = 2 ^ x - 1) :=
  rfl

/-- Kreher--Stinson Conjecture (b): for every `n ≥ 1`, `2 ^ n` has binomial form in its minimum
palindromic base. -/
def ConjectureB : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    PaperLib.Nat.IsBinomialFormInBase (PaperLib.Nat.minPalindromicBase (2 ^ n)) (2 ^ n)

/-- Definitional equality for `ConjectureB`. -/
theorem conjectureB_def :
    ConjectureB =
      (∀ n : ℕ, 1 ≤ n →
        PaperLib.Nat.IsBinomialFormInBase (PaperLib.Nat.minPalindromicBase (2 ^ n)) (2 ^ n)) :=
  rfl

/-- Kreher--Stinson Conjecture (c): for every `a ≥ 2`,
`PaperLib.Nat.minPalindromicBase (2 ^ (a ^ 2)) = 2 ^ a - 1`. -/
def ConjectureC : Prop :=
  ∀ a : ℕ, 2 ≤ a → PaperLib.Nat.minPalindromicBase (2 ^ (a ^ 2)) = 2 ^ a - 1

/-- Definitional equality for `ConjectureC`. -/
theorem conjectureC_def :
    ConjectureC = (∀ a : ℕ, 2 ≤ a → PaperLib.Nat.minPalindromicBase (2 ^ (a ^ 2)) = 2 ^ a - 1) :=
  rfl

/-- Kreher--Stinson Conjecture (d): for every base `b > 1`, only finitely many powers `2 ^ n` have
minimum palindromic base `b`. -/
def ConjectureD : Prop :=
  ∀ b : ℕ, 1 < b → {n : ℕ | PaperLib.Nat.minPalindromicBase (2 ^ n) = b}.Finite

/-- Definitional equality for `ConjectureD`. -/
theorem conjectureD_def :
    ConjectureD = (∀ b : ℕ, 1 < b → {n : ℕ | PaperLib.Nat.minPalindromicBase (2 ^ n) = b}.Finite) :=
  rfl

/-- Kreher--Stinson Conjecture (e): `PaperLib.Nat.minPalindromicBase (2 ^ n) = 3` if and only if
`n ∈ {1, 2, 3, 4}`. -/
def ConjectureE : Prop :=
  ∀ n : ℕ, PaperLib.Nat.minPalindromicBase (2 ^ n) = 3 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4

/-- Definitional equality for `ConjectureE`. -/
theorem conjectureE_def :
    ConjectureE =
      (∀ n : ℕ, PaperLib.Nat.minPalindromicBase (2 ^ n) = 3 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) :=
  rfl

/-- Conditional implication `ConjectureB → ConjectureA`. -/
theorem conjectureB_implies_conjectureA : ConjectureB → ConjectureA := by
  intro hB n hn1
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · refine ⟨2, ?_⟩
    simpa using PaperLib.Nat.minPalindromicBase_two
  · set b : ℕ := PaperLib.Nat.minPalindromicBase (2 ^ n)
    have hbin : PaperLib.Nat.IsBinomialFormInBase b (2 ^ n) := hB n hn1
    have hpow4 : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn2
    have hble : b ≤ 2 ^ n - 1 := PaperLib.Nat.minPalindromicBase_le_sub_one (by omega)
    have hlen_ge2 : 2 ≤ (Nat.digits b (2 ^ n)).length := by
      by_contra! hlt2
      have hne : Nat.digits b (2 ^ n) ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr (pow_pos two_pos n).ne'
      have hlen1 : (Nat.digits b (2 ^ n)).length = 1 := by
        have hpos : 0 < (Nat.digits b (2 ^ n)).length := List.length_pos_iff_ne_nil.mpr hne
        omega
      obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen1
      have hof : 2 ^ n = d := by
        calc
          2 ^ n = Nat.ofDigits b (Nat.digits b (2 ^ n)) := (Nat.ofDigits_digits b (2 ^ n)).symm
          _ = Nat.ofDigits b [d] := by rw [hd]
          _ = d := by simp [Nat.ofDigits_cons]
      have hd_lt : d < b := Nat.digits_lt_base hbin.one_lt_base (by rw [hd]; simp)
      omega
    obtain ⟨x, _, _, hbx, _⟩ :=
      PaperLib.Nat.exists_base_eq_two_pow_sub_one_of_isBinomialFormInBase hbin hlen_ge2
    exact ⟨x, hbx⟩

private lemma id_le_choose_ceil_half (k : ℕ) : k ≤ k.choose ((k + 1) / 2) := by
  have hmid : k.choose 1 ≤ k.choose (k / 2) := Nat.choose_le_middle 1 k
  rw [Nat.choose_one_right] at hmid
  have hdiv : (k + 1) / 2 = k / 2 ∨ (k + 1) / 2 = k - k / 2 := by omega
  rcases hdiv with h1 | h2
  · rwa [h1]
  · rwa [h2, Nat.choose_symm (Nat.div_le_self k 2)]

/-- Conditional implication `ConjectureB → ConjectureE`. -/
theorem conjectureB_implies_conjectureE : ConjectureB → ConjectureE := by
  intro hB n
  constructor
  · intro h3
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, PaperLib.Nat.minPalindromicBase_one] at h3
      contradiction
    have hbin : PaperLib.Nat.IsBinomialFormInBase 3 (2 ^ n) :=
      h3 ▸ hB n (Nat.pos_of_ne_zero hn0)
    obtain ⟨α, k, hα, hlt, hpow⟩ :=
      PaperLib.Nat.isBinomialFormInBase_iff_exists_mul_choose_lt.mp hbin
    have hk_le : k ≤ k.choose ((k + 1) / 2) := id_le_choose_ceil_half k
    have hk_mul : k ≤ α * k.choose ((k + 1) / 2) := by
      calc
        k = 1 * k := (one_mul k).symm
        _ ≤ α * k.choose ((k + 1) / 2) := Nat.mul_le_mul hα hk_le
    have hk3 : k < 3 := lt_of_le_of_lt hk_mul hlt
    interval_cases k
    · have hα_lt : α < 3 := by simpa using hlt
      have hpow' : 2 ^ n = α := by simpa using hpow
      interval_cases α
      · exfalso
        exact hn0 ((Nat.pow_eq_one (a := 2) (n := n)).mp hpow' |>.resolve_left (by decide))
      · left
        exact Nat.pow_right_injective le_rfl (by simpa using hpow')
    · have hα_lt : α < 3 := by simpa using hlt
      have hpow' : 2 ^ n = 4 * α := by
        rw [hpow]
        ring
      interval_cases α
      · right; left
        have heq : 2 ^ n = 2 ^ 2 := by omega
        exact Nat.pow_right_injective le_rfl heq
      · right; right; left
        have heq : 2 ^ n = 2 ^ 3 := by omega
        exact Nat.pow_right_injective le_rfl heq
    · have h21 : (2 + 1) / 2 = 1 := by decide
      rw [h21, Nat.choose_one_right] at hlt
      have hα1 : α = 1 := by omega
      subst hα1
      right; right; right
      have heq : 2 ^ n = 2 ^ 4 := by
        rw [hpow]
        decide
      exact Nat.pow_right_injective le_rfl heq
  · rintro (rfl | rfl | rfl | rfl)
    · simpa using PaperLib.Nat.minPalindromicBase_two
    · simpa using PaperLib.Nat.minPalindromicBase_four
    · exact table1_exact 8 (by decide) (by decide)
    · exact table1_exact 16 (by decide) (by decide)

/-- Unconditional upper bound `PaperLib.Nat.minPalindromicBase (2 ^ (a ^ 2)) ≤ 2 ^ a - 1` for every
`a ≥ 2`. -/
theorem minPalindromicBase_two_pow_sq_le {a : ℕ} (ha : 2 ≤ a) :
    PaperLib.Nat.minPalindromicBase (2 ^ (a ^ 2)) ≤ 2 ^ a - 1 := by
  have hlt : 2 ^ 0 * a.choose ((a + 1) / 2) < 2 ^ a - 1 :=
    PaperLib.Nat.two_pow_mul_choose_ceil_half_lt_two_pow_sub_one ha
      (Or.inl ⟨by omega, fun h0 ↦ absurd h0 (by omega)⟩)
  have hbin : PaperLib.Nat.IsBinomialFormInBase (2 ^ a - 1) (2 ^ (a ^ 2)) :=
    (PaperLib.Nat.isBinomialFormInBase_two_pow_of_le (n := a ^ 2) (x := a) (k := a) (r := 0)
      (b := 2 ^ a - 1) (by ring) rfl hlt).1
  exact PaperLib.Nat.minPalindromicBase_le hbin.isPalindromicInBase

/-- Boundary sharpness for `ConjectureC`: `2 ≤ a` cannot be relaxed to `a = 0` or `a = 1`. -/
theorem conjectureC_boundary_sharpness :
    PaperLib.Nat.minPalindromicBase (2 ^ (0 ^ 2)) ≠ 2 ^ 0 - 1 ∧
      PaperLib.Nat.minPalindromicBase (2 ^ (1 ^ 2)) ≠ 2 ^ 1 - 1 := by
  refine ⟨?_, ?_⟩
  · rw [show 2 ^ (0 ^ 2) = 1 by decide, PaperLib.Nat.minPalindromicBase_one]
    decide
  · rw [show 2 ^ (1 ^ 2) = 2 by decide, PaperLib.Nat.minPalindromicBase_two]
    decide

end Papers.arxiv_2401_07351
