module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.MainTheorems

/-!
# Formalization Notes Counterexamples for `arXiv:2404.04389v1`

This module formalizes concrete refutations on `X7`, `Nat.fib`, and `Real.goldenRatio` for the five
mathematical discrepancies in `main.tex` (`arXiv:2404.04389v1`):

1. **Table 1 perimeter values (`main.tex` lines 90–95)**: prints $P_7(4) = 91$ and
   $P_7(6) = 938$, whereas `combPerimeter X7 .center 4 = 147` and
   `combPerimeter X7 .center 6 = 1008`.
2. **Boundary vertex-sum identity (`main.tex` lines 128–132)**: states that the sum of
   $\#\{\text{belongs to } v\} + \frac{1}{2}\#\{\text{partially belongs to } v\}$ over
   $v \in \partial D(r)$ equals the total number of vertices in $D(r + 1)$, whereas the sum equals
   $|\partial D(r + 1)|$ (at $r = 1$, $21 \ne 29 = |V(D(2))|$, and strictly less for all
   $r \ge 1$).
3. **Table 2 shell area differences (`main.tex` lines 199–204)**: prints $315, 847, 2240$ for
   $A(r) - A(r - 1)$ at $r = 4, 5, 6$, which are the cumulative areas $A(r)$ rather than the true
   shell differences $203, 532, 1393$.
4. **Binet's formula denominator (`main.tex` line 243)**: prints $F_r = (\phi^r - \psi^r) / 2$
   with denominator $2$ instead of $\sqrt{5}$ (`fib_ne_sub_div_two`).
5. **Limit display algebra (`main.tex` line 245)**: prints the term $-2 \frac{-2}{F_{2r}}$
   ($= +4 / F_{2r}$) in place of $-2 / F_{2r}$ (`A(2)/P(2) = 5/3 ≠ 11/3`, and unequal for all
   $r \ge 2$).

## Main declarations

- `Papers.arxiv_2404_04389.erratum_table1_r4_ne_91`,
  `Papers.arxiv_2404_04389.erratum_table1_r6_ne_938`: Table 1 refutations at $r = 4, 6$.
- `Papers.arxiv_2404_04389.erratum_vertex_sum_r1_ne_diskVertices`,
  `Papers.arxiv_2404_04389.erratum_vertex_sum_lt_diskVertices`: boundary vs. full-disk vertex
  count refutations for `r = 1` (`21 ≠ 29`) and all `k : ℕ`.
- `Papers.arxiv_2404_04389.erratum_table2_diff_r4_ne_315`,
  `Papers.arxiv_2404_04389.erratum_table2_diff_r5_ne_847`,
  `Papers.arxiv_2404_04389.erratum_table2_diff_r6_ne_2240`: Table 2 shell difference
  refutations at $r = 4, 5, 6$.
- `Papers.arxiv_2404_04389.erratum_binet_div_two_refutation`: denominator-`2` Binet refutation.
- `Papers.arxiv_2404_04389.erratum_limit_expr_r2_ne`,
  `Papers.arxiv_2404_04389.erratum_limit_expr_ne_for_all`: algebraic expression refutation at
  $r = 2$ and for all $r \ge 2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), lines 90–95,
128–132, 199–204, 243, and 245. See `README.md#formalization-notes`.

## Formalization Notes

All declarations in this file construct verified counterexamples to the five source
discrepancies listed
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_04389

/-! ### 1. Table 1 Perimeter Values (`main.tex` lines 90–95) -/

/-- Counterexample to Table 1 (`main.tex` line 93) at `r = 4`:
`combPerimeter X7 .center 4 = 147 ≠ 91`. -/
theorem erratum_table1_r4_ne_91 :
    combPerimeter X7 .center 4 = 147 ∧ combPerimeter X7 .center 4 ≠ 91 := by
  have h := combPerimeter_X7_small_values.2.2.2.1
  exact ⟨h, by omega⟩

/-- Counterexample to Table 1 (`main.tex` line 93) at `r = 6`:
`combPerimeter X7 .center 6 = 1008 ≠ 938`. -/
theorem erratum_table1_r6_ne_938 :
    combPerimeter X7 .center 6 = 1008 ∧ combPerimeter X7 .center 6 ≠ 938 := by
  have h := combPerimeter_X7_small_values.2.2.2.2.2
  exact ⟨h, by omega⟩

/-! ### 2. Boundary Vertex Sum vs. Total Disk Vertices (`main.tex` lines 128–132) -/

/-- Counterexample to `main.tex` lines 128–132 at `r = 1`: the weighted belonging sum over
`∂D(1)` equals `|∂D(2)| = 21`, whereas the total number of vertices in `D(2)` is `29`. -/
theorem erratum_vertex_sum_r1_ne_diskVertices :
    (∑ i : Fin (shellLen 0),
        (({v : X7Vertex | belongsTo X7 .center 1 v (.shell 0 i)}.ncard : ℚ) +
          (1 / 2 : ℚ) *
            ({v : X7Vertex | partiallyBelongsTo X7 .center 1 v (.shell 0 i)}.ncard : ℚ))) =
        21 ∧
      ((diskVertices X7 .center 2).ncard : ℚ) = 29 ∧
      (∑ i : Fin (shellLen 0),
        (({v : X7Vertex | belongsTo X7 .center 1 v (.shell 0 i)}.ncard : ℚ) +
          (1 / 2 : ℚ) *
            ({v : X7Vertex | partiallyBelongsTo X7 .center 1 v (.shell 0 i)}.ncard : ℚ))) ≠
        ((diskVertices X7 .center 2).ncard : ℚ) := by
  have hsum := sum_belongsTo_add_half_partiallyBelongsTo 0
  rw [combBoundaryVertices_X7_succ_ncard 1, shellLen_succ 0, shellColors_zero] at hsum
  have hval : ((List.replicate 7 true).map stepLen).sum = 21 := by decide
  rw [hval] at hsum
  have hd1 : (diskVertices X7 .center 1).ncard = 8 := by
    rw [diskVertices_X7_ncard_succ 0, diskVertices_X7_zero_ncard, shellLen_zero]
  have hd2 : (diskVertices X7 .center 2).ncard = 29 := by
    rw [diskVertices_X7_ncard_succ 1, hd1, shellLen_succ 0, shellColors_zero, hval]
  refine ⟨by exact_mod_cast hsum, by exact_mod_cast hd2, ?_⟩
  rw [hsum, hd2]
  norm_num

/-- All-radius refutation of `main.tex` lines 128–132: for every `k : ℕ`, the weighted belonging
sum over `∂D(k + 1)` equals `|∂D(k + 2)|`, which is strictly smaller than `|V(D(k + 2))|`
because `diskVertices X7 .center (k + 1)` is nonempty. -/
theorem erratum_vertex_sum_lt_diskVertices (k : ℕ) :
    (∑ i : Fin (shellLen k),
        (({v : X7Vertex | belongsTo X7 .center (k + 1) v (.shell k i)}.ncard : ℚ) +
          (1 / 2 : ℚ) *
            ({v : X7Vertex | partiallyBelongsTo X7 .center (k + 1) v (.shell k i)}.ncard :
              ℚ))) <
      ((diskVertices X7 .center (k + 2)).ncard : ℚ) := by
  rw [sum_belongsTo_add_half_partiallyBelongsTo k, combBoundaryVertices_X7_succ_ncard (k + 1),
    diskVertices_X7_ncard_succ (k + 1)]
  have hpos : 0 < (diskVertices X7 .center (k + 1)).ncard := by
    rw [diskVertices_X7_ncard_succ k]
    have h7 := seven_le_shellLen k
    omega
  exact_mod_cast Nat.lt_add_of_pos_left hpos

/-! ### 3. Table 2 Shell Area Differences (`main.tex` lines 199–204) -/

/-- Counterexample to Table 2 (`main.tex` line 202) at `r = 4`:
`A(4) - A(3) = 203 ≠ 315`, while `A(4) = 315`. -/
theorem erratum_table2_diff_r4_ne_315 :
    combArea X7 .center 4 - combArea X7 .center 3 = 203 ∧
      combArea X7 .center 4 - combArea X7 .center 3 ≠ 315 ∧
      combArea X7 .center 4 = 315 := by
  have hd := combArea_X7_diff_small_values.2.2.2.1
  have ha := combArea_X7_small_values.2.2.2.2.1
  exact ⟨hd, by omega, ha⟩

/-- Counterexample to Table 2 (`main.tex` line 202) at `r = 5`:
`A(5) - A(4) = 532 ≠ 847`, while `A(5) = 847`. -/
theorem erratum_table2_diff_r5_ne_847 :
    combArea X7 .center 5 - combArea X7 .center 4 = 532 ∧
      combArea X7 .center 5 - combArea X7 .center 4 ≠ 847 ∧
      combArea X7 .center 5 = 847 := by
  have hd := combArea_X7_diff_small_values.2.2.2.2.1
  have ha := combArea_X7_small_values.2.2.2.2.2.1
  exact ⟨hd, by omega, ha⟩

/-- Counterexample to Table 2 (`main.tex` line 202) at `r = 6`:
`A(6) - A(5) = 1393 ≠ 2240`, while `A(6) = 2240`. -/
theorem erratum_table2_diff_r6_ne_2240 :
    combArea X7 .center 6 - combArea X7 .center 5 = 1393 ∧
      combArea X7 .center 6 - combArea X7 .center 5 ≠ 2240 ∧
      combArea X7 .center 6 = 2240 := by
  have hd := combArea_X7_diff_small_values.2.2.2.2.2
  have ha := combArea_X7_small_values.2.2.2.2.2.2
  exact ⟨hd, by omega, ha⟩

/-! ### 4. Binet Formula Denominator (`main.tex` line 243) -/

/-- Counterexample to `main.tex` line 243: for every `r ≥ 1` (and specifically at `r = 1`),
`Nat.fib r` differs from `(Real.goldenRatio ^ r - Real.goldenConj ^ r) / 2`. -/
theorem erratum_binet_div_two_refutation :
    (Nat.fib 1 : ℝ) ≠ (Real.goldenRatio ^ 1 - Real.goldenConj ^ 1) / 2 ∧
      ∀ r : ℕ, 1 ≤ r →
        (Nat.fib r : ℝ) ≠ (Real.goldenRatio ^ r - Real.goldenConj ^ r) / 2 :=
  ⟨fib_one_ne_sub_div_two, fun _ hr ↦ fib_ne_sub_div_two hr⟩

/-! ### 5. Algebraic Expression in the Limit Display (`main.tex` line 245) -/

/-- Counterexample to `main.tex` line 245 at `r = 2`: `A(2) / P(2) = 5 / 3`, whereas the printed
expression with `- 2 * (-2 / F_4)` evaluates to `11 / 3`. -/
theorem erratum_limit_expr_r2_ne :
    (combArea X7 .center 2 : ℝ) / (combPerimeter X7 .center 2 : ℝ) = 5 / 3 ∧
      4 * ((Nat.fib (2 * 2 - 2) : ℝ) / (Nat.fib (2 * 2) : ℝ)) +
          3 * ((Nat.fib (2 * 2 - 3) : ℝ) / (Nat.fib (2 * 2) : ℝ)) -
          2 * (-2 / (Nat.fib (2 * 2) : ℝ)) =
        11 / 3 ∧
      (combArea X7 .center 2 : ℝ) / (combPerimeter X7 .center 2 : ℝ) ≠
        4 * ((Nat.fib (2 * 2 - 2) : ℝ) / (Nat.fib (2 * 2) : ℝ)) +
          3 * ((Nat.fib (2 * 2 - 3) : ℝ) / (Nat.fib (2 * 2) : ℝ)) -
          2 * (-2 / (Nat.fib (2 * 2) : ℝ)) := by
  have hA2 : combArea X7 .center 2 = 35 := combArea_X7_small_values.2.2.1
  have hP2 : combPerimeter X7 .center 2 = 21 := combPerimeter_X7_small_values.2.1
  have hf1 : Nat.fib 1 = 1 := rfl
  have hf2 : Nat.fib 2 = 1 := rfl
  have hf4 : Nat.fib 4 = 3 := rfl
  rw [hA2, hP2, show 2 * 2 - 2 = 2 by decide, show 2 * 2 - 3 = 1 by decide,
    show 2 * 2 = 4 by decide, hf1, hf2, hf4]
  norm_num

/-- All-radius (`2 ≤ r`) refutation of the algebraic identity printed in `main.tex` line 245:
because `- 2 * (-2 / F_{2r}) = +4 / F_{2r}` differs from `- 2 / F_{2r}` by `6 / F_{2r} > 0`, the
printed middle expression is strictly larger than `A(r) / P(r)` for every `r ≥ 2`. -/
theorem erratum_limit_expr_ne_for_all {r : ℕ} (hr : 2 ≤ r) :
    (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ) ≠
      4 * ((Nat.fib (2 * r - 2) : ℝ) / (Nat.fib (2 * r) : ℝ)) +
        3 * ((Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r) : ℝ)) -
        2 * (-2 / (Nat.fib (2 * r) : ℝ)) := by
  rw [combArea_X7_eq hr, combPerimeter_X7_eq r]
  have hguard := two_le_four_mul_fib_add_three_mul_fib hr
  have hfib_pos : (0 : ℝ) < Nat.fib (2 * r) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hA_cast :
      ((7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) : ℕ) : ℝ) =
        7 * (4 * (Nat.fib (2 * r - 2) : ℝ) + 3 * (Nat.fib (2 * r - 3) : ℝ) - 2) := by
    rw [Nat.cast_mul, Nat.cast_sub hguard]
    push_cast
    ring
  rw [hA_cast, Nat.cast_mul, Nat.cast_ofNat]
  intro heq
  have hdiff : (6 : ℝ) / (Nat.fib (2 * r) : ℝ) = 0 := by
    have heq' :
        (4 * (Nat.fib (2 * r - 2) : ℝ) + 3 * (Nat.fib (2 * r - 3) : ℝ) - 2) /
            (Nat.fib (2 * r) : ℝ) =
          4 * ((Nat.fib (2 * r - 2) : ℝ) / (Nat.fib (2 * r) : ℝ)) +
            3 * ((Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r) : ℝ)) -
            2 * (-2 / (Nat.fib (2 * r) : ℝ)) := by
      have h7 : (7 : ℝ) ≠ 0 := by norm_num
      calc
        (4 * (Nat.fib (2 * r - 2) : ℝ) + 3 * (Nat.fib (2 * r - 3) : ℝ) - 2) /
            (Nat.fib (2 * r) : ℝ)
          = 7 * (4 * (Nat.fib (2 * r - 2) : ℝ) + 3 * (Nat.fib (2 * r - 3) : ℝ) - 2) /
              (7 * (Nat.fib (2 * r) : ℝ)) := by
            field_simp [h7, hfib_pos.ne']
        _ = _ := heq
    have h6 : (6 : ℝ) / (Nat.fib (2 * r) : ℝ) =
        (4 * ((Nat.fib (2 * r - 2) : ℝ) / (Nat.fib (2 * r) : ℝ)) +
          3 * ((Nat.fib (2 * r - 3) : ℝ) / (Nat.fib (2 * r) : ℝ)) -
          2 * (-2 / (Nat.fib (2 * r) : ℝ))) -
        (4 * (Nat.fib (2 * r - 2) : ℝ) + 3 * (Nat.fib (2 * r - 3) : ℝ) - 2) /
          (Nat.fib (2 * r) : ℝ) := by
      field_simp [hfib_pos.ne']
      ring
    linarith
  have hpos : (0 : ℝ) < 6 / (Nat.fib (2 * r) : ℝ) := div_pos (by norm_num) hfib_pos
  linarith

end Papers.arxiv_2404_04389
