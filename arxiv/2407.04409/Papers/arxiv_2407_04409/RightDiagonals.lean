module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yahia Djemmada, Abdelghani Mehdaoui,
László Németh, and László Szalay, "The Fibonacci-Fubini and Lucas-Fubini numbers",
arXiv:2407.04409 (v1), https://arxiv.org/abs/2407.04409. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Minimal
public import Papers.arxiv_2407_04409.Defs

/-!
# Right-Down Diagonal Sequences of the Fibonacci-Fubini Triangle

This module formalizes Section 4.2 of Djemmada, Mehdaoui, Németh, and Szalay
(`arXiv:2407.04409v1`), analyzing the right-down diagonal sequences
$d_n^{(r)} = \mathcal{F}(n, n - r + 1)$ ($r \ge 1$, $n \ge r$) of the Fibonacci-Fubini arithmetic
triangle $\mathcal{T}_{FF}$:

1. **Right-down diagonal sequences and two-variable recurrence**: `rightDiag`, the $0$-indexed
   rational sequence `rightDiagSeq`, initial sequence evaluations for $1 \le r \le 6$
   (`rightDiag_examples`), and both the division-free (`fib_mul_rightDiag_eq`) and rational
   quotient (`coe_rightDiag_eq_div_add`) forms of the adjacent-diagonal recurrence.
2. **Difference-equation polynomials, Binet closed form, and low-rank examples**: the rational
   Stirling-diagonal polynomials `rightDiagRatPoly` constructed via falling-Pochhammer
   antidifferences, the real coefficient polynomials `rightDiagPoly`, their degree $2r - 2$
   (`natDegree_rightDiagPoly`), existence and uniqueness for the difference equation
   $p_{r+1}(X + 1) - p_{r+1}(X) = (X + 1 - r) p_r(X)$ with $p_{r+1}(r + 1) = 1 / \sqrt{5}$
   (`existsUnique_rightDiagPoly_succ`), the Binet-polynomial formula
   `coe_rightDiag_eq_eval_rightDiagPoly`, and explicit formulas for $p_1, p_2, p_3$.
3. **Minimal characteristic polynomial**: `rightDiagCharPoly` given by
   $q^{(r)}(X) = (X^2 - X - 1)^{2r - 1}$, proving both solution membership
   (`isSolution_rightDiagSeq`) and exact minimal-polynomial optimality over $\mathbb{Q}$ and
   $\mathbb{R}$ (`minCharPoly_rightDiagSeq`, `minRecurrence_rightDiagSeq_order`,
   `minCharPoly_rightDiagSeq_real`).
4. **Coefficient triangle and concrete recurrences**: polynomial and descending-coefficient
   verifications of the odd-power coefficient triangle for $1 \le r \le 4$, homogeneous linear
   recurrences for $r = 1, 2, 3$ (`rightDiag_one_rec`, `rightDiag_two_rec`, `rightDiag_three_rec`),
   and a concrete witness at $n = 13$ for the typographical subscript slip in the displayed $r = 3$
   recurrence (`not_rightDiag_three_printed_rec`).

## Main declarations

- `Papers.arxiv_2407_04409.rightDiag`,
  `Papers.arxiv_2407_04409.rightDiagSeq`,
  `Papers.arxiv_2407_04409.rightDiag_examples`,
  `Papers.arxiv_2407_04409.fib_mul_rightDiag_eq`,
  `Papers.arxiv_2407_04409.coe_rightDiag_eq_div_add`.
- `Papers.arxiv_2407_04409.rightDiagRatPoly`,
  `Papers.arxiv_2407_04409.rightDiagRatPoly_eval_eq_stirlingSecond`,
  `Papers.arxiv_2407_04409.rightDiagPoly`,
  `Papers.arxiv_2407_04409.rightDiagPoly_ne_zero`,
  `Papers.arxiv_2407_04409.natDegree_rightDiagPoly`,
  `Papers.arxiv_2407_04409.rightDiagPoly_succ_comp_sub`,
  `Papers.arxiv_2407_04409.rightDiagPoly_eval_self`,
  `Papers.arxiv_2407_04409.existsUnique_rightDiagPoly_succ`,
  `Papers.arxiv_2407_04409.coe_rightDiag_eq_eval_rightDiagPoly`,
  `Papers.arxiv_2407_04409.rightDiagPoly_one`,
  `Papers.arxiv_2407_04409.rightDiagPoly_two`,
  `Papers.arxiv_2407_04409.rightDiagPoly_three`,
  `Papers.arxiv_2407_04409.rightDiagPoly_three_expanded`.
- `Papers.arxiv_2407_04409.rightDiagCharPoly`,
  `Papers.arxiv_2407_04409.monic_rightDiagCharPoly`,
  `Papers.arxiv_2407_04409.natDegree_rightDiagCharPoly`,
  `Papers.arxiv_2407_04409.isSolution_rightDiagSeq`,
  `Papers.arxiv_2407_04409.minCharPoly_rightDiagSeq`,
  `Papers.arxiv_2407_04409.minRecurrence_rightDiagSeq_order`,
  `Papers.arxiv_2407_04409.minCharPoly_rightDiagSeq_real`.
- `Papers.arxiv_2407_04409.rightDiag_one_rec`,
  `Papers.arxiv_2407_04409.rightDiag_two_rec`,
  `Papers.arxiv_2407_04409.rightDiag_three_rec`,
  `Papers.arxiv_2407_04409.rightDiag_three_thirteen_ne_printed`,
  `Papers.arxiv_2407_04409.not_rightDiag_three_printed_rec`,
  `Papers.arxiv_2407_04409.rightDiagCharPoly_coeff_table`.

## Source correspondence

- Section 4.2, definition and initial sequences of $(d_n^{(r)})_{n=r}^\infty$ (lines 650–662):
  `rightDiag`, `rightDiagSeq`, `rightDiag_one_eq_fib`, `rightDiag_examples`.
- Section 4.2, Equation (12) (`\label{cica}`, line 666):
  `fib_mul_rightDiag_eq`, `coe_rightDiag_eq_div_add`.
- Section 4.2, displayed recurrences for $r = 1, 2, 3$ (lines 670–677):
  `rightDiag_one_rec`, `rightDiag_two_rec`, `rightDiag_three_rec`,
  `rightDiag_three_thirteen_ne_printed`, `not_rightDiag_three_printed_rec`.
- Section 4.2, Theorem 11 (lines 679–681) and Binet-difference proof (`\label{marc4}`,
  lines 682–725): `rightDiagCharPoly`, `isSolution_rightDiagSeq`, `minCharPoly_rightDiagSeq`,
  `minRecurrence_rightDiagSeq_order`, `minCharPoly_rightDiagSeq_real`, `rightDiagRatPoly`,
  `rightDiagPoly`, `natDegree_rightDiagPoly`, `rightDiagPoly_succ_comp_sub`,
  `rightDiagPoly_eval_self`, `existsUnique_rightDiagPoly_succ`,
  `coe_rightDiag_eq_eval_rightDiagPoly`.
- Section 4.2, Example 2 (`\label{r1}`, `\label{r2}`, lines 727–754):
  `rightDiagPoly_one`, `rightDiagPoly_two`, `rightDiagPoly_three`,
  `rightDiagPoly_three_expanded`.
- Section 4.2, Table 3 (`\label{fig:Triangle_coeff2}`, lines 758–805):
  `rightDiagCharPoly_one`, `rightDiagCharPoly_two`, `rightDiagCharPoly_three`,
  `rightDiagCharPoly_four`, `rightDiagCharPoly_coeff_table`.

## Formalization notes

In `arXiv:2407.04409v1`, Section 4.2 (lines 674–675), the illustrative homogeneous recurrence for
$r = 3$ contains a typographical subscript slip in its third right-hand term, printing
$-10 d_{n-2}^{(3)}$ immediately after $-5 d_{n-2}^{(3)}$ in place of $-10 d_{n-3}^{(3)}$. Both the
characteristic polynomial $q^{(3)}(x) = (x^2 - x - 1)^5$ and the $r = 3$ row of the coefficient
triangle (`\label{fig:Triangle_coeff2}`, lines 775–785) give the degree-$7$ coefficient $+10$,
corresponding to $-10 d_{n-3}^{(3)}$ on the right-hand side. At $n = 13$, $d_{13}^{(3)} = 350064$
whereas the printed expression evaluates to $-30186$ (`rightDiag_three_thirteen_ne_printed`,
`not_rightDiag_three_printed_rec`); the repaired recurrence holds for all $n \ge 13$
(`rightDiag_three_rec`).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2407_04409

/-! ### 1. Right-down diagonal sequences and adjacent-diagonal recurrence -/

section RightDiagBasic

/-- The $r$-th right-down diagonal sequence $d_n^{(r)} = \mathcal{F}(n, n - r + 1)$ of the
Fibonacci-Fubini triangle $\mathcal{T}_{FF}$, defined via `fibFubiniTriangle n (n + 1 - r)`. -/
def rightDiag (r n : ℕ) : ℕ :=
  fibFubiniTriangle n (n + 1 - r)

/-- Unfolding formula for `rightDiag`. -/
theorem rightDiag_def (r n : ℕ) :
    rightDiag r n = fibFubiniTriangle n (n + 1 - r) := by
  rfl

@[simp]
theorem rightDiag_add (r m : ℕ) :
    rightDiag r (r + m) = fibFubiniTriangle (r + m) (m + 1) := by
  rw [rightDiag_def]
  congr 1
  omega

/-- For $r \le n$, `rightDiag r n` coincides with $\mathcal{F}(n, n - r + 1)$. -/
theorem rightDiag_of_le {r n : ℕ} (h : r ≤ n) :
    rightDiag r n = fibFubiniTriangle n (n - r + 1) := by
  rw [rightDiag_def]
  congr 1
  omega

/-- Every right-down diagonal sequence $d_n^{(r)}$ ($r \ge 1$) starts at $d_r^{(r)} = 1$. -/
theorem rightDiag_self {r : ℕ} (hr : 1 ≤ r) : rightDiag r r = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [rightDiag_of_le le_rfl, Nat.sub_self, zero_add, fibFubiniTriangle_succ_one]

/-- The first right-down diagonal $d_n^{(1)}$ ($n \ge 1$) equals the shifted Fibonacci sequence
$F_{n+1}$. -/
@[simp]
theorem rightDiag_one_eq_fib {n : ℕ} (hn : 1 ≤ n) :
    rightDiag 1 n = Nat.fib (n + 1) := by
  rw [rightDiag_of_le hn, Nat.sub_add_cancel hn, fibFubiniTriangle_self]

/-- The $0$-indexed rational sequence $m \mapsto d_{r + m}^{(r)} \in \mathbb{Q}$ parameterizing the
$r$-th right-down diagonal starting at $n = r$. -/
def rightDiagSeq (r m : ℕ) : ℚ :=
  (rightDiag r (r + m) : ℚ)

/-- Unfolding formula for `rightDiagSeq`. -/
theorem rightDiagSeq_def (r m : ℕ) :
    rightDiagSeq r m = (rightDiag r (r + m) : ℚ) := by
  rfl

@[simp]
theorem rightDiagSeq_zero {r : ℕ} (hr : 1 ≤ r) : rightDiagSeq r 0 = 1 := by
  rw [rightDiagSeq_def, add_zero, rightDiag_self hr, Nat.cast_one]

/-- Verification of the initial terms of the first six right-down diagonal sequences
$(d_n^{(r)})_{n \ge r}$ ($1 \le r \le 6$). -/
theorem rightDiag_examples :
    (List.range' 1 13).map (rightDiag 1) =
      [1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377] ∧
    (List.range' 2 10).map (rightDiag 2) =
      [1, 6, 18, 50, 120, 273, 588, 1224, 2475, 4895] ∧
    (List.range' 3 9).map (rightDiag 3) =
      [1, 14, 75, 325, 1120, 3458, 9702, 25500, 63525] ∧
    (List.range' 4 8).map (rightDiag 4) =
      [1, 30, 270, 1750, 8400, 34398, 123480, 403920] ∧
    (List.range' 5 8).map (rightDiag 5) =
      [1, 62, 903, 8505, 55608, 296751, 1343727, 5406918] ∧
    (List.range' 6 7).map (rightDiag 6) =
      [1, 126, 2898, 38850, 340200, 2333331, 13175316] := by
  simp only [List.range', List.map_cons, List.map_nil, rightDiag_def, fibFubiniTriangle_def]
  decide

/-- Division-free adjacent-diagonal recurrence for $d_n^{(r)}$: for all $r \ge 2$ and
$n \ge r + 1$,
$F_{n - r + 1}\, d_n^{(r)} = F_{n - r + 2}\, d_{n - 1}^{(r)} +
(n - r + 1) F_{n - r + 1}\, d_{n - 1}^{(r - 1)}$. -/
theorem fib_mul_rightDiag_eq {r n : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    Nat.fib (n - r + 1) * rightDiag r n =
      Nat.fib (n - r + 2) * rightDiag r (n - 1) +
        (n - r + 1) * Nat.fib (n - r + 1) * rightDiag (r - 1) (n - 1) := by
  obtain ⟨r₀, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : m + (r₀ + 2 + 1) - (r₀ + 2) + 1 = m + 2 := by omega
  have h2 : m + (r₀ + 2 + 1) - (r₀ + 2) + 2 = m + 3 := by omega
  have h3 : m + (r₀ + 2 + 1) + 1 - (r₀ + 2) = m + 2 := by omega
  have h4 : m + (r₀ + 2 + 1) - 1 = m + r₀ + 2 := by omega
  have h5 : m + r₀ + 2 + 1 - (r₀ + 2) = m + 1 := by omega
  have h6 : r₀ + 2 - 1 = r₀ + 1 := by omega
  have h7 : m + r₀ + 2 + 1 - (r₀ + 1) = m + 2 := by omega
  have h8 : m + (r₀ + 2 + 1) = m + r₀ + 2 + 1 := by omega
  rw [h1, h2, h4, h6, rightDiag_def, rightDiag_def, rightDiag_def, h3, h5, h7, h8,
    fibFubiniTriangle_def, fibFubiniTriangle_def, fibFubiniTriangle_def,
    Nat.stirlingSecond_succ_succ]
  ring

/-- Rational quotient form of the adjacent-diagonal recurrence for $d_n^{(r)}$: for all $r \ge 2$
and $n \ge r + 1$,
$d_n^{(r)} = \frac{F_{n - r + 2}}{F_{n - r + 1}}\, d_{n - 1}^{(r)} +
(n - r + 1)\, d_{n - 1}^{(r - 1)}$ in $\mathbb{Q}$. -/
theorem coe_rightDiag_eq_div_add {r n : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    (rightDiag r n : ℚ) =
      (Nat.fib (n - r + 2) : ℚ) / (Nat.fib (n - r + 1) : ℚ) * (rightDiag r (n - 1) : ℚ) +
        ((n - r + 1 : ℕ) : ℚ) * (rightDiag (r - 1) (n - 1) : ℚ) := by
  have hpos : 0 < Nat.fib (n - r + 1) := Nat.fib_pos.mpr (by omega)
  have hne : (Nat.fib (n - r + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmul : (Nat.fib (n - r + 1) : ℚ) * (rightDiag r n : ℚ) =
      (Nat.fib (n - r + 2) : ℚ) * (rightDiag r (n - 1) : ℚ) +
        ((n - r + 1 : ℕ) : ℚ) * (Nat.fib (n - r + 1) : ℚ) * (rightDiag (r - 1) (n - 1) : ℚ) := by
    exact_mod_cast fib_mul_rightDiag_eq hr hn
  calc
    (rightDiag r n : ℚ) =
        ((Nat.fib (n - r + 1) : ℚ) * (rightDiag r n : ℚ)) / (Nat.fib (n - r + 1) : ℚ) := by
      rw [mul_div_cancel_left₀ _ hne]
    _ = ((Nat.fib (n - r + 2) : ℚ) * (rightDiag r (n - 1) : ℚ) +
          ((n - r + 1 : ℕ) : ℚ) * (Nat.fib (n - r + 1) : ℚ) *
            (rightDiag (r - 1) (n - 1) : ℚ)) / (Nat.fib (n - r + 1) : ℚ) := by
      rw [hmul]
    _ = (Nat.fib (n - r + 2) : ℚ) / (Nat.fib (n - r + 1) : ℚ) * (rightDiag r (n - 1) : ℚ) +
          ((n - r + 1 : ℕ) : ℚ) * (rightDiag (r - 1) (n - 1) : ℚ) := by
      have hcancel :
          ((n - r + 1 : ℕ) : ℚ) * (Nat.fib (n - r + 1) : ℚ) *
              (rightDiag (r - 1) (n - 1) : ℚ) / (Nat.fib (n - r + 1) : ℚ) =
            ((n - r + 1 : ℕ) : ℚ) * (rightDiag (r - 1) (n - 1) : ℚ) := by
        rw [mul_comm ((n - r + 1 : ℕ) : ℚ), mul_assoc, mul_div_cancel_left₀ _ hne]
      rw [add_div, mul_div_right_comm, hcancel]

end RightDiagBasic

/-! ### 2. Difference-equation polynomials, Binet closed form, and low-rank examples -/

section RightDiagPoly

private lemma descPochhammer_rat_succ_comp_sub (k : ℕ) :
    (descPochhammer ℚ (k + 1)).comp (Polynomial.X + 1) - descPochhammer ℚ (k + 1) =
      Polynomial.C ((k : ℚ) + 1) * descPochhammer ℚ k := by
  have hcomp : (descPochhammer ℚ (k + 1)).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) * descPochhammer ℚ k := by
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.comp_assoc]
    have hsub : (Polynomial.X - 1 : ℚ[X]).comp (Polynomial.X + 1) = Polynomial.X := by simp
    rw [hsub, Polynomial.comp_X]
  rw [hcomp, descPochhammer_succ_right, ← Polynomial.C_eq_natCast, ← Polynomial.C_1, map_add]
  ring

private noncomputable def ratPolyAntidiff (f : ℚ[X]) : ℚ[X] :=
  ∑ m ∈ Finset.range (f.natDegree + 1),
    Polynomial.C (f.coeff m) *
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) * descPochhammer ℚ (k + 1)

private lemma ratPolyAntidiff_comp_sub (f : ℚ[X]) :
    (ratPolyAntidiff f).comp (Polynomial.X + 1) - ratPolyAntidiff f = f := by
  have hinner (m : ℕ) :
      (∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
            descPochhammer ℚ (k + 1)).comp (Polynomial.X + 1) -
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
            descPochhammer ℚ (k + 1) =
        (Polynomial.X : ℚ[X]) ^ m := by
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib,
      X_pow_eq_sum_stirlingSecond_descPochhammer ℚ m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, descPochhammer_rat_succ_comp_sub,
      ← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hk, Polynomial.smul_eq_C_mul]
  rw [ratPolyAntidiff, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hinner]

private lemma ratPolyAntidiff_coeff_eq_zero_of_lt {f : ℚ[X]} {j : ℕ}
    (hj : f.natDegree + 1 < j) : (ratPolyAntidiff f).coeff j = 0 := by
  rw [ratPolyAntidiff, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hm_le : m ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsum0 :
      ∑ k ∈ Finset.range (m + 1),
        (Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
          descPochhammer ℚ (k + 1)).coeff j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]
    omega
  rw [hsum0, mul_zero]

private lemma ratPolyAntidiff_coeff_succ_natDegree {f : ℚ[X]} :
    (ratPolyAntidiff f).coeff (f.natDegree + 1) =
      f.leadingCoeff / ((f.natDegree : ℚ) + 1) := by
  set D := f.natDegree
  rw [ratPolyAntidiff, Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
  have hlow_m :
      ∑ m ∈ Finset.range D,
        (Polynomial.C (f.coeff m) *
          ∑ k ∈ Finset.range (m + 1),
            Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
              descPochhammer ℚ (k + 1)).coeff (D + 1) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < D := Finset.mem_range.mp hm
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have h0 :
        ∑ k ∈ Finset.range (m + 1),
          (Polynomial.C ((m.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
            descPochhammer ℚ (k + 1)).coeff (D + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [descPochhammer_natDegree]
      omega
    rw [h0, mul_zero]
  rw [hlow_m, zero_add, Polynomial.coeff_C_mul, Finset.sum_range_succ, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff]
  have hlow_k :
      ∑ k ∈ Finset.range D,
        (Polynomial.C ((D.stirlingSecond k : ℚ) / ((k : ℚ) + 1)) *
          descPochhammer ℚ (k + 1)).coeff (D + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < D := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [descPochhammer_natDegree]
    omega
  have hmonic : (descPochhammer ℚ (D + 1)).coeff (D + 1) = 1 := by
    have hm := monic_descPochhammer ℚ (D + 1)
    rwa [Polynomial.Monic.def, Polynomial.leadingCoeff, descPochhammer_natDegree] at hm
  rw [hlow_k, zero_add, Polynomial.coeff_C_mul, hmonic, Nat.stirlingSecond_self, Nat.cast_one,
    mul_one, Polynomial.coeff_natDegree, mul_one_div]

private lemma eq_C_of_comp_X_add_one_sub_eq_zero {K : Type*} [Field K] [CharZero K] {p : K[X]}
    (hp : p.comp (Polynomial.X + 1) - p = 0) : p = Polynomial.C (p.eval 0) := by
  have heq : p.comp (Polynomial.X + 1) = p := sub_eq_zero.mp hp
  have hnat (n : ℕ) : p.eval (n : K) = p.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := congrArg (Polynomial.eval (n : K)) heq
      simpa [Polynomial.eval_comp, Nat.cast_add, Nat.cast_one, ih] using hstep
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
  rintro _ ⟨n, rfl⟩
  simp [Polynomial.IsRoot.def, hnat n]

private lemma poly_eq_of_comp_sub_eq_and_eval_eq {K : Type*} [Field K] [CharZero K]
    {p q : K[X]} {x₀ : K}
    (hdiff : p.comp (Polynomial.X + 1) - p = q.comp (Polynomial.X + 1) - q)
    (heval : p.eval x₀ = q.eval x₀) : p = q := by
  have hd0 : (p - q).comp (Polynomial.X + 1) - (p - q) = 0 := by
    rw [Polynomial.sub_comp, sub_sub_sub_comm, hdiff, sub_self]
  have hdC := eq_C_of_comp_X_add_one_sub_eq_zero hd0
  have hev0 : (p - q).eval 0 = 0 := by
    have h := congrArg (Polynomial.eval x₀) hdC
    simpa [Polynomial.eval_sub, heval] using h.symm
  rw [hev0, map_zero] at hdC
  exact sub_eq_zero.mp hdC

/-- Rational Stirling-diagonal polynomial $P_r(X) \in \mathbb{Q}[X]$ satisfying
$P_r(n) = \genfrac{\{}{\}}{0pt}{}{n}{n + 1 - r}$ for all $r \ge 1$ and $n \ge r$, constructed
recursively via falling-Pochhammer antidifferences with $P_0 = 0$, $P_1 = 1$, and
$P_{r+1}(r) = 0$ for $r \ge 1$. -/
noncomputable def rightDiagRatPoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | r + 2 =>
    let g := ratPolyAntidiff
      ((Polynomial.X + Polynomial.C (1 - ((r + 1 : ℕ) : ℚ))) * rightDiagRatPoly (r + 1))
    g - Polynomial.C (g.eval ((r + 1 : ℕ) : ℚ))

@[simp]
theorem rightDiagRatPoly_zero : rightDiagRatPoly 0 = 0 := by rfl

@[simp]
theorem rightDiagRatPoly_one : rightDiagRatPoly 1 = 1 := by rfl

private lemma rightDiagRatPoly_succ_eq {r : ℕ} (hr : 1 ≤ r) :
    rightDiagRatPoly (r + 1) =
      let g := ratPolyAntidiff
        ((Polynomial.X + Polynomial.C (1 - (r : ℚ))) * rightDiagRatPoly r)
      g - Polynomial.C (g.eval (r : ℚ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rfl

/-- Difference equation $P_{r+1}(X + 1) - P_{r+1}(X) = (X + 1 - r) P_r(X)$ in $\mathbb{Q}[X]$ for
all $r \ge 1$. -/
theorem rightDiagRatPoly_succ_comp_sub {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagRatPoly (r + 1)).comp (Polynomial.X + 1) - rightDiagRatPoly (r + 1) =
      (Polynomial.X + Polynomial.C (1 - (r : ℚ))) * rightDiagRatPoly r := by
  rw [rightDiagRatPoly_succ_eq hr]
  dsimp only
  rw [Polynomial.sub_comp, Polynomial.C_comp, sub_sub_sub_cancel_right, ratPolyAntidiff_comp_sub]

private lemma rightDiagRatPoly_succ_eval_prev {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagRatPoly (r + 1)).eval (r : ℚ) = 0 := by
  rw [rightDiagRatPoly_succ_eq hr]
  simp

/-- Diagonal normalization $P_r(r) = 1$ in $\mathbb{Q}$ for all $r \ge 1$. -/
theorem rightDiagRatPoly_eval_self {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagRatPoly r).eval (r : ℚ) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hstep := congrArg (Polynomial.eval ((k + 1 : ℕ) : ℚ))
      (rightDiagRatPoly_succ_comp_sub hk1)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_mul,
      rightDiagRatPoly_succ_eval_prev hk1, sub_zero, ih hk1, mul_one] at hstep
    have hcast : (((k + 1 + 1 : ℕ) : ℚ)) = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [hcast, hstep]
    ring

/-- Polynomial interpolation of subdiagonal Stirling numbers of the second kind: for all $r \ge 1$
and $n \ge r$, evaluating `rightDiagRatPoly r` at $n$ yields
$\genfrac{\{}{\}}{0pt}{}{n}{n + 1 - r}$. -/
theorem rightDiagRatPoly_eval_eq_stirlingSecond {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    (rightDiagRatPoly r).eval (n : ℚ) = (n.stirlingSecond (n + 1 - r) : ℚ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k generalizing n with
  | zero =>
    have hsub : n + 1 - 1 = n := by omega
    rw [Nat.zero_add, rightDiagRatPoly_one, Polynomial.eval_one, hsub, Nat.stirlingSecond_self,
      Nat.cast_one]
  | succ k ihk =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero =>
      have hsub : k + 1 + 1 + 0 + 1 - (k + 1 + 1) = 1 := by omega
      rw [add_zero, rightDiagRatPoly_eval_self (by omega), hsub, Nat.stirlingSecond_one_right,
        Nat.cast_one]
    | succ m ihm =>
      set N := k + 1 + 1 + m
      have hN_ge_k1 : k + 1 ≤ N := by omega
      have hN_ge_k2 : k + 1 + 1 ≤ N := by omega
      have hstep := congrArg (Polynomial.eval (N : ℚ)) (rightDiagRatPoly_succ_comp_sub hk1)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_mul] at hstep
      have hN1 : (k + 1 + 1 + (m + 1) : ℕ) = N + 1 := by omega
      have hcast : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
      have hsub1 : N + 1 - (k + 1 + 1) = m + 1 := by omega
      have hsub2 : N + 1 - (k + 1) = m + 2 := by omega
      have hsub3 : N + 1 + 1 - (k + 1 + 1) = m + 2 := by omega
      have hlin : (N : ℚ) + (1 - ((k + 1 : ℕ) : ℚ)) = ((m + 2 : ℕ) : ℚ) := by
        dsimp [N]
        push_cast
        ring
      rw [hN1, hsub3, hcast, sub_eq_iff_eq_add.mp hstep, ihm hN_ge_k2, ihk hk1 hN_ge_k1,
        hsub1, hsub2, hlin, Nat.stirlingSecond_succ_succ]
      push_cast
      ring

private lemma rightDiagRatPoly_ne_zero_and_natDegree {r : ℕ} (hr : 1 ≤ r) :
    rightDiagRatPoly r ≠ 0 ∧ (rightDiagRatPoly r).natDegree = 2 * r - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    obtain ⟨hne, hdeg⟩ := ih hk1
    set lin : ℚ[X] := Polynomial.X + Polynomial.C (1 - ((k + 1 : ℕ) : ℚ))
    have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_add_C _
    have hlin_ne : lin ≠ 0 := Polynomial.X_add_C_ne_zero _
    set f : ℚ[X] := lin * rightDiagRatPoly (k + 1)
    have hf_ne : f ≠ 0 := mul_ne_zero hlin_ne hne
    have hf_deg : f.natDegree = 2 * k + 1 := by
      rw [Polynomial.natDegree_mul hlin_ne hne, hlin_deg, hdeg]
      omega
    set g := ratPolyAntidiff f
    have hp_eq : rightDiagRatPoly (k + 1 + 1) = g - Polynomial.C (g.eval ((k + 1 : ℕ) : ℚ)) :=
      rightDiagRatPoly_succ_eq hk1
    have htop_ne : (rightDiagRatPoly (k + 1 + 1)).coeff (2 * k + 2) ≠ 0 := by
      have h2k2 : 2 * k + 2 = f.natDegree + 1 := by omega
      rw [hp_eq, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero, h2k2,
        ratPolyAntidiff_coeff_succ_natDegree]
      exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne) (by positivity)
    have hp_ne : rightDiagRatPoly (k + 1 + 1) ≠ 0 := fun h0 ↦
      htop_ne (by rw [h0, Polynomial.coeff_zero])
    have hp_le : (rightDiagRatPoly (k + 1 + 1)).natDegree ≤ 2 * k + 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hp_eq, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
      exact ratPolyAntidiff_coeff_eq_zero_of_lt (by omega)
    have hp_deg : (rightDiagRatPoly (k + 1 + 1)).natDegree = 2 * (k + 1 + 1) - 2 := by
      have h := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hp_le htop_ne
      omega
    exact ⟨hp_ne, hp_deg⟩

/-- For every $r \ge 1$, the rational Stirling-diagonal polynomial `rightDiagRatPoly r` is
nonzero. -/
theorem rightDiagRatPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) : rightDiagRatPoly r ≠ 0 :=
  (rightDiagRatPoly_ne_zero_and_natDegree hr).1

/-- For every $r \ge 1$, `rightDiagRatPoly r` has exact degree $2r - 2$. -/
theorem natDegree_rightDiagRatPoly {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagRatPoly r).natDegree = 2 * r - 2 :=
  (rightDiagRatPoly_ne_zero_and_natDegree hr).2

/-- The real Binet-coefficient polynomial $p_r(X) = \frac{1}{\sqrt{5}} P_r(X) \in \mathbb{R}[X]$
for the $r$-th right-down diagonal sequence $d_n^{(r)}$. -/
noncomputable def rightDiagPoly (r : ℕ) : ℝ[X] :=
  Polynomial.C (1 / √5) * (rightDiagRatPoly r).map (algebraMap ℚ ℝ)

/-- Unfolding formula for `rightDiagPoly`. -/
theorem rightDiagPoly_def (r : ℕ) :
    rightDiagPoly r = Polynomial.C (1 / √5) * (rightDiagRatPoly r).map (algebraMap ℚ ℝ) := by
  rfl

private lemma one_div_sqrt_five_ne_zero : (1 / √5 : ℝ) ≠ 0 :=
  one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- For every $r \ge 1$, `rightDiagPoly r` is nonzero. -/
theorem rightDiagPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) : rightDiagPoly r ≠ 0 := by
  rw [rightDiagPoly_def]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr one_div_sqrt_five_ne_zero)
    (Polynomial.map_ne_zero (rightDiagRatPoly_ne_zero hr))

/-- For every $r \ge 1$, `rightDiagPoly r` has exact degree $2r - 2$. -/
theorem natDegree_rightDiagPoly {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagPoly r).natDegree = 2 * r - 2 := by
  rw [rightDiagPoly_def, Polynomial.natDegree_C_mul one_div_sqrt_five_ne_zero,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
    natDegree_rightDiagRatPoly hr]

/-- Difference equation $p_{r+1}(X + 1) - p_{r+1}(X) = (X + 1 - r) p_r(X)$ in $\mathbb{R}[X]$ for
all $r \ge 1$. -/
theorem rightDiagPoly_succ_comp_sub {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagPoly (r + 1)).comp (Polynomial.X + 1) - rightDiagPoly (r + 1) =
      (Polynomial.X + Polynomial.C (1 - (r : ℝ))) * rightDiagPoly r := by
  have hmap := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (rightDiagRatPoly_succ_comp_sub hr)
  have hX1 : ((Polynomial.X + 1 : ℚ[X]).map (algebraMap ℚ ℝ)) = Polynomial.X + 1 := by simp
  have hlin :
      ((Polynomial.X + Polynomial.C (1 - (r : ℚ)) : ℚ[X]).map (algebraMap ℚ ℝ)) =
        Polynomial.X + Polynomial.C (1 - (r : ℝ)) := by simp
  rw [Polynomial.map_sub, Polynomial.map_comp, hX1, Polynomial.map_mul, hlin] at hmap
  rw [rightDiagPoly_def, rightDiagPoly_def, Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub,
    hmap]
  ring

/-- Boundary value $p_r(r) = 1 / \sqrt{5}$ for all $r \ge 1$. -/
theorem rightDiagPoly_eval_self {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagPoly r).eval (r : ℝ) = 1 / √5 := by
  have hev : ((rightDiagRatPoly r).map (algebraMap ℚ ℝ)).eval (r : ℝ) = 1 := by
    have h := congrArg (algebraMap ℚ ℝ) (rightDiagRatPoly_eval_self hr)
    simpa [Polynomial.eval_map] using h
  rw [rightDiagPoly_def, Polynomial.eval_mul, Polynomial.eval_C, hev, mul_one]

/-- Unique characterization of `rightDiagPoly (r + 1)` ($r \ge 1$) by the difference equation
$q(X + 1) - q(X) = (X + 1 - r) p_r(X)$ together with the boundary condition
$q(r + 1) = 1 / \sqrt{5}$. -/
theorem rightDiagPoly_succ_unique {r : ℕ} (hr : 1 ≤ r) (q : ℝ[X]) :
    (q.comp (Polynomial.X + 1) - q =
        (Polynomial.X + Polynomial.C (1 - (r : ℝ))) * rightDiagPoly r ∧
      q.eval ((r + 1 : ℕ) : ℝ) = 1 / √5) ↔
      q = rightDiagPoly (r + 1) := by
  constructor
  · rintro ⟨hdiff, heval⟩
    exact poly_eq_of_comp_sub_eq_and_eval_eq
      (hdiff.trans (rightDiagPoly_succ_comp_sub hr).symm)
      (heval.trans (rightDiagPoly_eval_self (Nat.le_add_left 1 r)).symm)
  · rintro rfl
    exact ⟨rightDiagPoly_succ_comp_sub hr, rightDiagPoly_eval_self (Nat.le_add_left 1 r)⟩

/-- Existence and uniqueness of the polynomial $p_{r+1} \in \mathbb{R}[X]$ ($r \ge 1$) satisfying
$q(X + 1) - q(X) = (X + 1 - r) p_r(X)$ and $q(r + 1) = 1 / \sqrt{5}$. -/
theorem existsUnique_rightDiagPoly_succ {r : ℕ} (hr : 1 ≤ r) :
    ∃! q : ℝ[X],
      q.comp (Polynomial.X + 1) - q =
        (Polynomial.X + Polynomial.C (1 - (r : ℝ))) * rightDiagPoly r ∧
      q.eval ((r + 1 : ℕ) : ℝ) = 1 / √5 :=
  ⟨rightDiagPoly (r + 1), (rightDiagPoly_succ_unique hr _).mpr rfl,
    fun q hq ↦ (rightDiagPoly_succ_unique hr q).mp hq⟩

/-- **Binet-polynomial closed form for right-down diagonals**: for all $r \ge 1$ and $n \ge r$,
$d_n^{(r)} = p_r(n)\, \varphi^{n + 2 - r} - p_r(n)\, \psi^{n + 2 - r}$, where
$\varphi = (1 + \sqrt{5}) / 2$ and $\psi = (1 - \sqrt{5}) / 2$ (and $\bar{p}_r = -p_r$). -/
theorem coe_rightDiag_eq_eval_rightDiagPoly {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    (rightDiag r n : ℝ) =
      (rightDiagPoly r).eval (n : ℝ) * Real.goldenRatio ^ (n + 2 - r) -
        (rightDiagPoly r).eval (n : ℝ) * Real.goldenConj ^ (n + 2 - r) := by
  have hev : (rightDiagPoly r).eval (n : ℝ) =
      (1 / √5 : ℝ) * (n.stirlingSecond (n + 1 - r) : ℝ) := by
    have hrat := congrArg (algebraMap ℚ ℝ) (rightDiagRatPoly_eval_eq_stirlingSecond hr hn)
    rw [rightDiagPoly_def, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    simpa [Polynomial.eval_map] using hrat
  have hidx : n + 1 - r + 1 = n + 2 - r := by omega
  rw [rightDiag_def, fibFubiniTriangle_def, Nat.cast_mul, hidx, Real.coe_fib_eq, hev]
  ring

private lemma rightDiagRatPoly_two :
    rightDiagRatPoly 2 = Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * Polynomial.X := by
  refine poly_eq_of_comp_sub_eq_and_eval_eq (x₀ := (2 : ℚ)) ?_ ?_
  · rw [rightDiagRatPoly_succ_comp_sub (r := 1) le_rfl, rightDiagRatPoly_one]
    have hdiff :
        (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * Polynomial.X).comp (Polynomial.X + 1) -
          Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * Polynomial.X = Polynomial.X := by
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.one_comp, Polynomial.C_comp]
      have h2_ne : Polynomial.C (2 : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
      have hc : Polynomial.C (2 : ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
        rw [← Polynomial.C_mul]; norm_num
      have h2 : Polynomial.C (2 : ℚ) = 2 := map_ofNat Polynomial.C 2
      apply mul_left_cancel₀ h2_ne
      rw [mul_sub, ← mul_assoc (Polynomial.C (2 : ℚ)), ← mul_assoc (Polynomial.C (2 : ℚ)),
        ← mul_assoc (Polynomial.C (2 : ℚ)), ← mul_assoc (Polynomial.C (2 : ℚ)), hc, h2]
      ring
    rw [hdiff]
    simp
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, rightDiagRatPoly_eval_self (by omega)]
    norm_num

private lemma rightDiagRatPoly_three :
    rightDiagRatPoly 3 =
      Polynomial.C (1 / 24 : ℚ) * (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
        (Polynomial.X - 1) * Polynomial.X := by
  refine poly_eq_of_comp_sub_eq_and_eval_eq (x₀ := (3 : ℚ)) ?_ ?_
  · rw [rightDiagRatPoly_succ_comp_sub (r := 2) (by omega), rightDiagRatPoly_two]
    have h24_ne : Polynomial.C (24 : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
    have hc24 : Polynomial.C (24 : ℚ) * Polynomial.C (1 / 24 : ℚ) = 1 := by
      rw [← Polynomial.C_mul]; norm_num
    have hc12 : Polynomial.C (24 : ℚ) * Polynomial.C (1 / 2 : ℚ) = 12 := by
      rw [← Polynomial.C_mul]; norm_num; exact map_ofNat Polynomial.C 12
    have hn : (1 - ((2 : ℕ) : ℚ)) = -1 := by norm_num
    rw [hn, map_neg, map_one]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.ofNat_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_comp]
    apply mul_left_cancel₀ h24_ne
    calc
      Polynomial.C (24 : ℚ) * ((Polynomial.X + -1) *
          (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * Polynomial.X))
          = (Polynomial.X + -1) *
              ((Polynomial.C (24 : ℚ) * Polynomial.C (1 / 2 : ℚ)) *
                (Polynomial.X - 1) * Polynomial.X) := by ring
      _ = (Polynomial.X + -1) * (12 * (Polynomial.X - 1) * Polynomial.X) := by rw [hc12]
      _ = 1 * (3 * (Polynomial.X + 1) - 5) * (Polynomial.X + 1 - 2) *
            (Polynomial.X + 1 - 1) * (Polynomial.X + 1) -
          1 * (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
            (Polynomial.X - 1) * Polynomial.X := by ring
      _ = (Polynomial.C (24 : ℚ) * Polynomial.C (1 / 24 : ℚ)) *
            (3 * (Polynomial.X + 1) - 5) * (Polynomial.X + 1 - 2) *
            (Polynomial.X + 1 - 1) * (Polynomial.X + 1) -
          (Polynomial.C (24 : ℚ) * Polynomial.C (1 / 24 : ℚ)) *
            (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
            (Polynomial.X - 1) * Polynomial.X := by rw [hc24]
      _ = Polynomial.C (24 : ℚ) *
            (Polynomial.C (1 / 24 : ℚ) * (3 * (Polynomial.X + 1) - 5) *
              (Polynomial.X + 1 - 2) * (Polynomial.X + 1 - 1) * (Polynomial.X + 1) -
            Polynomial.C (1 / 24 : ℚ) * (3 * Polynomial.X - 5) *
              (Polynomial.X - 2) * (Polynomial.X - 1) * Polynomial.X) := by ring
  · rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, rightDiagRatPoly_eval_self (by omega)]
    norm_num

/-- Base polynomial $p_1(X) = \frac{1}{\sqrt{5}}$. -/
@[simp]
theorem rightDiagPoly_one : rightDiagPoly 1 = Polynomial.C (1 / √5) := by
  simp [rightDiagPoly_def]

/-- Second difference-equation polynomial $p_2(X) = \frac{1}{2\sqrt{5}} (X - 1) X$. -/
theorem rightDiagPoly_two :
    rightDiagPoly 2 = Polynomial.C (1 / (2 * √5)) * (Polynomial.X - 1) * Polynomial.X := by
  have hc : Polynomial.C (1 / √5) * Polynomial.C (1 / 2 : ℝ) =
      Polynomial.C (1 / (2 * √5)) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  rw [rightDiagPoly_def, rightDiagRatPoly_two]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_C, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  rw [← mul_assoc, ← mul_assoc, hc]

/-- Third difference-equation polynomial in factored form:
$p_3(X) = \frac{1}{24\sqrt{5}} (3X - 5)(X - 2)(X - 1)X$. -/
theorem rightDiagPoly_three :
    rightDiagPoly 3 =
      Polynomial.C (1 / (24 * √5)) * (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
        (Polynomial.X - 1) * Polynomial.X := by
  have hc : Polynomial.C (1 / √5) * Polynomial.C (1 / 24 : ℝ) =
      Polynomial.C (1 / (24 * √5)) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  rw [rightDiagPoly_def, rightDiagRatPoly_three]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  calc
    Polynomial.C (1 / √5) *
        (Polynomial.C (1 / 24 : ℝ) * (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
          (Polynomial.X - 1) * Polynomial.X) =
      (Polynomial.C (1 / √5) * Polynomial.C (1 / 24 : ℝ)) * (3 * Polynomial.X - 5) *
        (Polynomial.X - 2) * (Polynomial.X - 1) * Polynomial.X := by ring
    _ = Polynomial.C (1 / (24 * √5)) * (3 * Polynomial.X - 5) * (Polynomial.X - 2) *
          (Polynomial.X - 1) * Polynomial.X := by rw [hc]

/-- Expanded quartic form of $p_3(X)$:
$p_3(X) = \frac{1}{24\sqrt{5}} (3X^4 - 14X^3 + 21X^2 - 10X)$. -/
theorem rightDiagPoly_three_expanded :
    rightDiagPoly 3 =
      Polynomial.C (1 / (24 * √5)) *
        (3 * Polynomial.X ^ 4 - 14 * Polynomial.X ^ 3 +
          21 * Polynomial.X ^ 2 - 10 * Polynomial.X) := by
  rw [rightDiagPoly_three]
  ring

end RightDiagPoly

/-! ### 3. Minimal characteristic polynomial $q^{(r)}(X) = (X^2 - X - 1)^{2r - 1}$ -/

section CharacteristicPolynomial

/-- Characteristic polynomial $q^{(r)}(X) = (X^2 - X - 1)^{2r - 1} \in \mathbb{Q}[X]$ of the
$r$-th right-down diagonal sequence $(d_n^{(r)})_{n \ge r}$. -/
noncomputable def rightDiagCharPoly (r : ℕ) : ℚ[X] :=
  (Polynomial.X ^ 2 - Polynomial.X - 1) ^ (2 * r - 1)

/-- Unfolding formula for `rightDiagCharPoly`. -/
theorem rightDiagCharPoly_def (r : ℕ) :
    rightDiagCharPoly r = (Polynomial.X ^ 2 - Polynomial.X - 1) ^ (2 * r - 1) := by
  rfl

private lemma monic_X_sq_sub_X_sub_one_rat :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]).Monic := by
  have heq : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]) =
      Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
  rw [heq]
  refine (Polynomial.monic_X_pow 2).sub_of_left ?_
  rw [← Polynomial.C_1, Polynomial.degree_X_add_C, Polynomial.degree_X_pow]
  decide

private lemma natDegree_X_sq_sub_X_sub_one_rat :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]).natDegree = 2 := by
  have heq : (Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]) =
      Polynomial.X ^ 2 - (Polynomial.X + 1) := by ring
  rw [heq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 2
  · rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow]
    decide

/-- For every $r \in \mathbb{N}$, `rightDiagCharPoly r` is monic. -/
theorem monic_rightDiagCharPoly (r : ℕ) : (rightDiagCharPoly r).Monic := by
  rw [rightDiagCharPoly_def]
  exact monic_X_sq_sub_X_sub_one_rat.pow (2 * r - 1)

/-- For every $r \in \mathbb{N}$, `rightDiagCharPoly r` is nonzero. -/
theorem rightDiagCharPoly_ne_zero (r : ℕ) : rightDiagCharPoly r ≠ 0 :=
  (monic_rightDiagCharPoly r).ne_zero

/-- For every $r \ge 1$, `rightDiagCharPoly r` has degree $4r - 2$. -/
@[simp]
theorem natDegree_rightDiagCharPoly {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagCharPoly r).natDegree = 4 * r - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [rightDiagCharPoly_def, monic_X_sq_sub_X_sub_one_rat.natDegree_pow,
    natDegree_X_sq_sub_X_sub_one_rat]
  omega

private lemma mem_annihilatorIdeal_map_iff {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (u : ℕ → K) (P : K[X]) :
    P.map f ∈ LinearRecurrence.annihilatorIdeal (f ∘ u) ↔
      P ∈ LinearRecurrence.annihilatorIdeal u := by
  have heval (n : ℕ) :
      Polynomial.aeval (LinearMap.funLeft L L Nat.succ) (P.map f) (f ∘ u) n =
        f (Polynomial.aeval (LinearMap.funLeft K K Nat.succ) P u n) := by
    conv_lhs => rw [(P.map f).as_sum_range]
    conv_rhs => rw [P.as_sum_range]
    rw [Polynomial.natDegree_map_eq_of_injective f.injective, map_sum, LinearMap.sum_apply,
      Finset.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      LinearRecurrence.funLeft_succ_pow_apply]
  rw [LinearRecurrence.mem_annihilatorIdeal_iff, LinearRecurrence.mem_annihilatorIdeal_iff,
    funext_iff, funext_iff]
  simp_rw [Pi.zero_apply, heval, ← map_zero f, f.injective.eq_iff]

private lemma X_sq_sub_X_sub_one_real_eq_mul :
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℝ[X]) =
      (Polynomial.X - Polynomial.C Real.goldenRatio) *
        (Polynomial.X - Polynomial.C Real.goldenConj) := by
  have hsum : Polynomial.C Real.goldenRatio + Polynomial.C Real.goldenConj = (1 : ℝ[X]) := by
    rw [← map_add, Real.goldenRatio_add_goldenConj, map_one]
  have hprod : Polynomial.C Real.goldenRatio * Polynomial.C Real.goldenConj = (-1 : ℝ[X]) := by
    rw [← map_mul, Real.goldenRatio_mul_goldenConj, map_neg, map_one]
  calc
    (Polynomial.X ^ 2 - Polynomial.X - 1 : ℝ[X]) =
        Polynomial.X ^ 2 - (Polynomial.C Real.goldenRatio + Polynomial.C Real.goldenConj) *
          Polynomial.X + Polynomial.C Real.goldenRatio * Polynomial.C Real.goldenConj := by
      rw [hsum, hprod]
      ring
    _ = (Polynomial.X - Polynomial.C Real.goldenRatio) *
          (Polynomial.X - Polynomial.C Real.goldenConj) := by
      ring

private lemma goldenRatio_ne_goldenConj : Real.goldenRatio ≠ Real.goldenConj := by
  intro h
  have hsub : Real.goldenRatio - Real.goldenConj = 0 := sub_eq_zero.mpr h
  rw [Real.goldenRatio_sub_goldenConj] at hsub
  exact (Real.sqrt_ne_zero'.mpr (by norm_num)) hsub

private lemma map_rightDiagCharPoly_real_eq (r : ℕ) :
    (rightDiagCharPoly r).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C Real.goldenRatio) ^ (2 * r - 1) *
        (Polynomial.X - Polynomial.C Real.goldenConj) ^ (2 * r - 1) := by
  rw [rightDiagCharPoly_def, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, X_sq_sub_X_sub_one_real_eq_mul,
    mul_pow]

private lemma rootMultiplicity_map_rightDiagCharPoly_goldenRatio (r : ℕ) :
    ((rightDiagCharPoly r).map (algebraMap ℚ ℝ)).rootMultiplicity Real.goldenRatio =
      2 * r - 1 := by
  have hne2 :
      (Polynomial.X - Polynomial.C Real.goldenConj : ℝ[X]) ^ (2 * r - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne1 :
      (Polynomial.X - Polynomial.C Real.goldenRatio : ℝ[X]) ^ (2 * r - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hrm2 :
      ((Polynomial.X - Polynomial.C Real.goldenConj : ℝ[X]) ^ (2 * r - 1)).rootMultiplicity
        Real.goldenRatio = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hroot
    exact pow_ne_zero _ (sub_ne_zero.mpr goldenRatio_ne_goldenConj) hroot
  rw [map_rightDiagCharPoly_real_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
    Polynomial.rootMultiplicity_X_sub_C_pow, hrm2, add_zero]

private lemma rootMultiplicity_map_rightDiagCharPoly_goldenConj (r : ℕ) :
    ((rightDiagCharPoly r).map (algebraMap ℚ ℝ)).rootMultiplicity Real.goldenConj =
      2 * r - 1 := by
  have hne1 :
      (Polynomial.X - Polynomial.C Real.goldenRatio : ℝ[X]) ^ (2 * r - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hne2 :
      (Polynomial.X - Polynomial.C Real.goldenConj : ℝ[X]) ^ (2 * r - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hrm1 :
      ((Polynomial.X - Polynomial.C Real.goldenRatio : ℝ[X]) ^ (2 * r - 1)).rootMultiplicity
        Real.goldenConj = 0 := by
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hroot
    exact pow_ne_zero _ (sub_ne_zero.mpr goldenRatio_ne_goldenConj.symm) hroot
  rw [map_rightDiagCharPoly_real_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
    hrm1, Polynomial.rootMultiplicity_X_sub_C_pow, zero_add]

private noncomputable def rightDiagShiftPolyPos (r : ℕ) : ℝ[X] :=
  Polynomial.C (Real.goldenRatio ^ 2) * Polynomial.taylor (r : ℝ) (rightDiagPoly r)

private noncomputable def rightDiagShiftPolyNeg (r : ℕ) : ℝ[X] :=
  Polynomial.C (-Real.goldenConj ^ 2) * Polynomial.taylor (r : ℝ) (rightDiagPoly r)

private lemma rightDiagShiftPolyPos_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    rightDiagShiftPolyPos r ≠ 0 := by
  rw [rightDiagShiftPolyPos]
  refine mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 Real.goldenRatio_ne_zero)) ?_
  intro ht
  have hdeg := Polynomial.degree_taylor (rightDiagPoly r) (r : ℝ)
  rw [ht, Polynomial.degree_zero, eq_comm, Polynomial.degree_eq_bot] at hdeg
  exact rightDiagPoly_ne_zero hr hdeg

private lemma rightDiagShiftPolyNeg_ne_zero {r : ℕ} (hr : 1 ≤ r) :
    rightDiagShiftPolyNeg r ≠ 0 := by
  rw [rightDiagShiftPolyNeg]
  refine mul_ne_zero
    (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenConj_ne_zero))) ?_
  intro ht
  have hdeg := Polynomial.degree_taylor (rightDiagPoly r) (r : ℝ)
  rw [ht, Polynomial.degree_zero, eq_comm, Polynomial.degree_eq_bot] at hdeg
  exact rightDiagPoly_ne_zero hr hdeg

private lemma degree_rightDiagShiftPolyPos {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagShiftPolyPos r).degree = ((2 * r - 2 : ℕ) : WithBot ℕ) := by
  rw [rightDiagShiftPolyPos, Polynomial.degree_C_mul (pow_ne_zero 2 Real.goldenRatio_ne_zero),
    Polynomial.degree_taylor, Polynomial.degree_eq_natDegree (rightDiagPoly_ne_zero hr),
    natDegree_rightDiagPoly hr]

private lemma degree_rightDiagShiftPolyNeg {r : ℕ} (hr : 1 ≤ r) :
    (rightDiagShiftPolyNeg r).degree = ((2 * r - 2 : ℕ) : WithBot ℕ) := by
  rw [rightDiagShiftPolyNeg,
    Polynomial.degree_C_mul (neg_ne_zero.mpr (pow_ne_zero 2 Real.goldenConj_ne_zero)),
    Polynomial.degree_taylor, Polynomial.degree_eq_natDegree (rightDiagPoly_ne_zero hr),
    natDegree_rightDiagPoly hr]

private lemma coe_rightDiag_add_eq_shiftPoly {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (rightDiag r (r + m) : ℝ) =
      (rightDiagShiftPolyPos r).eval (m : ℝ) * Real.goldenRatio ^ m +
        (rightDiagShiftPolyNeg r).eval (m : ℝ) * Real.goldenConj ^ m := by
  have hbinet := coe_rightDiag_eq_eval_rightDiagPoly hr (Nat.le_add_right r m)
  have hexp : r + m + 2 - r = m + 2 := by omega
  have harg : ((r + m : ℕ) : ℝ) = (m : ℝ) + (r : ℝ) := by push_cast; ring
  rw [hbinet, hexp, rightDiagShiftPolyPos, rightDiagShiftPolyNeg]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.taylor_apply,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, harg, pow_add]
  ring

private lemma isSolution_rightDiagSeq_real {r : ℕ} (hr : 1 ≤ r) :
    (LinearRecurrence.ofMonic ((rightDiagCharPoly r).map (algebraMap ℚ ℝ))).IsSolution
      (fun m ↦ (rightDiag r (r + m) : ℝ)) := by
  set Q := (rightDiagCharPoly r).map (algebraMap ℚ ℝ)
  have hQ_monic : Q.Monic := (monic_rightDiagCharPoly r).map (algebraMap ℚ ℝ)
  set E := LinearRecurrence.ofMonic Q
  have hchar : E.charPoly = Q := LinearRecurrence.charPoly_ofMonic hQ_monic
  have hdeg_lt : ((2 * r - 2 : ℕ) : WithBot ℕ) < ((2 * r - 1 : ℕ) : WithBot ℕ) := by
    exact_mod_cast (by omega : 2 * r - 2 < 2 * r - 1)
  have hsol1 : E.IsSolution (fun m : ℕ ↦ (rightDiagShiftPolyPos r).eval (m : ℝ) *
      Real.goldenRatio ^ m) := by
    refine E.isSolution_eval_mul_pow ?_
    rw [hchar, rootMultiplicity_map_rightDiagCharPoly_goldenRatio,
      degree_rightDiagShiftPolyPos hr]
    exact hdeg_lt
  have hsol2 : E.IsSolution (fun m : ℕ ↦ (rightDiagShiftPolyNeg r).eval (m : ℝ) *
      Real.goldenConj ^ m) := by
    refine E.isSolution_eval_mul_pow ?_
    rw [hchar, rootMultiplicity_map_rightDiagCharPoly_goldenConj,
      degree_rightDiagShiftPolyNeg hr]
    exact hdeg_lt
  have hsum_eq :
      (fun m : ℕ ↦ (rightDiag r (r + m) : ℝ)) =
        (fun m : ℕ ↦ (rightDiagShiftPolyPos r).eval (m : ℝ) * Real.goldenRatio ^ m) +
          (fun m : ℕ ↦ (rightDiagShiftPolyNeg r).eval (m : ℝ) * Real.goldenConj ^ m) := by
    ext m
    exact coe_rightDiag_add_eq_shiftPoly hr m
  rw [E.is_sol_iff_mem_solSpace, hsum_eq]
  exact E.solSpace.add_mem ((E.is_sol_iff_mem_solSpace _).mp hsol1)
    ((E.is_sol_iff_mem_solSpace _).mp hsol2)

/-- Every right-down diagonal sequence `rightDiagSeq r` ($r \ge 1$) solves the monic linear
recurrence with characteristic polynomial $q^{(r)}(X) = (X^2 - X - 1)^{2r - 1}$. -/
theorem isSolution_rightDiagSeq {r : ℕ} (hr : 1 ≤ r) :
    (LinearRecurrence.ofMonic (rightDiagCharPoly r)).IsSolution (rightDiagSeq r) := by
  have hmonQ := monic_rightDiagCharPoly r
  have hmonR : ((rightDiagCharPoly r).map (algebraMap ℚ ℝ)).Monic :=
    hmonQ.map (algebraMap ℚ ℝ)
  have hsolR := isSolution_rightDiagSeq_real hr
  have hmemR :
      (rightDiagCharPoly r).map (algebraMap ℚ ℝ) ∈
        LinearRecurrence.annihilatorIdeal ((algebraMap ℚ ℝ) ∘ rightDiagSeq r) := by
    have hcomp : ((algebraMap ℚ ℝ) ∘ rightDiagSeq r) = fun m ↦ (rightDiag r (r + m) : ℝ) := by
      ext m
      simp [rightDiagSeq_def]
    rw [hcomp, ← LinearRecurrence.charPoly_ofMonic hmonR]
    exact (LinearRecurrence.charPoly_mem_annihilatorIdeal_iff _ _).mpr hsolR
  have hmemQ : rightDiagCharPoly r ∈ LinearRecurrence.annihilatorIdeal (rightDiagSeq r) :=
    (mem_annihilatorIdeal_map_iff (algebraMap ℚ ℝ) (rightDiagSeq r) (rightDiagCharPoly r)).mp
      hmemR
  rw [← LinearRecurrence.charPoly_mem_annihilatorIdeal_iff,
    LinearRecurrence.charPoly_ofMonic hmonQ]
  exact hmemQ

/-- **Minimal characteristic polynomial over $\mathbb{R}$**: for every $r \ge 1$, the minimal
characteristic polynomial of $m \mapsto (d_{r + m}^{(r)} : \mathbb{R})$ is
$(X^2 - X - 1)^{2r - 1} \in \mathbb{R}[X]$. -/
theorem minCharPoly_rightDiagSeq_real {r : ℕ} (hr : 1 ≤ r) :
    LinearRecurrence.minCharPoly (fun m ↦ (rightDiag r (r + m) : ℝ)) =
      (rightDiagCharPoly r).map (algebraMap ℚ ℝ) := by
  classical
  set u : ℕ → ℝ := fun m ↦ (rightDiag r (r + m) : ℝ)
  set Q : ℝ[X] := (rightDiagCharPoly r).map (algebraMap ℚ ℝ) with hQ_def
  set M : ℝ[X] := LinearRecurrence.minCharPoly u with hM_def
  have hQ_monic : Q.Monic := (monic_rightDiagCharPoly r).map (algebraMap ℚ ℝ)
  have hQ_deg : Q.natDegree = 4 * r - 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      natDegree_rightDiagCharPoly hr]
  have hsolQ : (LinearRecurrence.ofMonic Q).IsSolution u := isSolution_rightDiagSeq_real hr
  have hu_cf : LinearRecurrence.IsCFinite u := hsolQ.isCFinite
  have hM_monic : M.Monic := LinearRecurrence.monic_minCharPoly hu_cf
  have hM_dvd_Q : M ∣ Q := by
    have hdvd := (LinearRecurrence.minCharPoly_dvd_charPoly_iff
      (LinearRecurrence.ofMonic Q) u).mpr hsolQ
    rwa [LinearRecurrence.charPoly_ofMonic hQ_monic] at hdvd
  have hQ_splits : Q.Splits := by
    rw [hQ_def, map_rightDiagCharPoly_real_eq]
    exact ((Polynomial.Splits.X_sub_C Real.goldenRatio).pow _).mul
      ((Polynomial.Splits.X_sub_C Real.goldenConj).pow _)
  have hM_splits : M.Splits := hQ_splits.of_dvd hQ_monic.ne_zero hM_dvd_Q
  have hQ_eval0 : Q.eval 0 ≠ 0 := by
    rw [hQ_def, map_rightDiagCharPoly_real_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Real.goldenRatio_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr Real.goldenConj_ne_zero))
  have hM_c0 : (LinearRecurrence.minRecurrence u).charPoly.coeff 0 ≠ 0 := by
    rw [LinearRecurrence.charPoly_minRecurrence hu_cf, Polynomial.coeff_zero_eq_eval_zero]
    obtain ⟨R, hR⟩ := hM_dvd_Q
    intro h0
    apply hQ_eval0
    rw [hR, Polynomial.eval_mul, h0, zero_mul]
  have hmin_splits : (LinearRecurrence.minRecurrence u).charPoly.Splits := by
    rwa [LinearRecurrence.charPoly_minRecurrence hu_cf]
  obtain ⟨P, hPdeg, hPeq⟩ := (LinearRecurrence.minRecurrence u).exists_eq_sum_eval_mul_pow
    hmin_splits hM_c0 (LinearRecurrence.isSolution_minRecurrence hu_cf)
  rw [LinearRecurrence.charPoly_minRecurrence hu_cf, ← hM_def] at hPdeg hPeq
  set s : Finset ℝ := {Real.goldenRatio, Real.goldenConj}
  have hs_sub : M.roots.toFinset ⊆ s := by
    intro θ hθ
    have hrootM : Polynomial.IsRoot M θ :=
      (Polynomial.mem_roots hM_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθ)
    obtain ⟨R, hR⟩ := hM_dvd_Q
    have hrootQ : Q.eval θ = 0 := by
      rw [hR, Polynomial.eval_mul, hrootM.eq_zero, zero_mul]
    rw [hQ_def, map_rightDiagCharPoly_real_eq, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C] at hrootQ
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hrootQ with h1 | h2
    · exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1))
    · exact Or.inr (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
  let P' : ℝ → ℝ[X] := fun θ ↦ if θ ∈ M.roots.toFinset then P θ else 0
  let Rpoly : ℝ → ℝ[X] := fun θ ↦
    if θ = Real.goldenRatio then rightDiagShiftPolyPos r else rightDiagShiftPolyNeg r
  have hs_nz : ∀ θ ∈ s, θ ≠ 0 := by
    intro θ hθ
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl
    · exact Real.goldenRatio_ne_zero
    · exact Real.goldenConj_ne_zero
  have hsum_eq : ∀ m : ℕ,
      ∑ θ ∈ s, (P' θ).eval (m : ℝ) * θ ^ m = ∑ θ ∈ s, (Rpoly θ).eval (m : ℝ) * θ ^ m := by
    intro m
    have hlhs : ∑ θ ∈ s, (P' θ).eval (m : ℝ) * θ ^ m = u m := by
      have hcongr :
          ∑ θ ∈ M.roots.toFinset, (P' θ).eval (m : ℝ) * θ ^ m =
            ∑ θ ∈ M.roots.toFinset, (P θ).eval (m : ℝ) * θ ^ m :=
        Finset.sum_congr rfl fun θ hθ ↦ by dsimp [P']; rw [ite_eq_left hθ]
      have hsub_sum :
          ∑ θ ∈ M.roots.toFinset, (P' θ).eval (m : ℝ) * θ ^ m =
            ∑ θ ∈ s, (P' θ).eval (m : ℝ) * θ ^ m :=
        Finset.sum_subset hs_sub fun θ _ hnot ↦ by dsimp [P']; rw [ite_eq_right hnot]; simp
      rw [← hsub_sum, hcongr, hPeq m]
    have hrhs : ∑ θ ∈ s, (Rpoly θ).eval (m : ℝ) * θ ^ m = u m := by
      rw [Finset.sum_pair goldenRatio_ne_goldenConj]
      simp only [Rpoly, ite_true, ite_eq_right goldenRatio_ne_goldenConj.symm]
      exact (coe_rightDiag_add_eq_shiftPoly hr m).symm
    rw [hlhs, hrhs]
  have hP'_eq := (TauCeti.sum_eval_mul_pow_eq_iff hs_nz).mp hsum_eq
  have hφ_mem : Real.goldenRatio ∈ M.roots.toFinset := by
    by_contra hnot
    have heq := hP'_eq Real.goldenRatio (by simp [s])
    simp only [P', hnot, ite_false, Rpoly, ite_true] at heq
    exact rightDiagShiftPolyPos_ne_zero hr heq.symm
  have hψ_mem : Real.goldenConj ∈ M.roots.toFinset := by
    by_contra hnot
    have heq := hP'_eq Real.goldenConj (by simp [s])
    simp only [P', hnot, ite_false, Rpoly, ite_eq_right goldenRatio_ne_goldenConj.symm] at heq
    exact rightDiagShiftPolyNeg_ne_zero hr heq.symm
  have hmult_φ : 2 * r - 1 ≤ M.rootMultiplicity Real.goldenRatio := by
    have heq := hP'_eq Real.goldenRatio (by simp [s])
    simp only [P', hφ_mem, ite_true, Rpoly] at heq
    have hlt := hPdeg Real.goldenRatio (Multiset.mem_toFinset.mp hφ_mem)
    rw [heq, degree_rightDiagShiftPolyPos hr] at hlt
    have hlt_nat : 2 * r - 2 < M.rootMultiplicity Real.goldenRatio := by exact_mod_cast hlt
    omega
  have hmult_ψ : 2 * r - 1 ≤ M.rootMultiplicity Real.goldenConj := by
    have heq := hP'_eq Real.goldenConj (by simp [s])
    simp only [P', hψ_mem, ite_true, Rpoly, ite_eq_right goldenRatio_ne_goldenConj.symm] at heq
    have hlt := hPdeg Real.goldenConj (Multiset.mem_toFinset.mp hψ_mem)
    rw [heq, degree_rightDiagShiftPolyNeg hr] at hlt
    have hlt_nat : 2 * r - 2 < M.rootMultiplicity Real.goldenConj := by exact_mod_cast hlt
    omega
  have hsub_rev : s ⊆ M.roots.toFinset := by
    intro θ hθ
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl
    · exact hφ_mem
    · exact hψ_mem
  have hfin_eq : M.roots.toFinset = s := Finset.Subset.antisymm hs_sub hsub_rev
  have hdeg_ge : 4 * r - 2 ≤ M.natDegree := by
    rw [hM_splits.natDegree_eq_card_roots, ← Multiset.toFinset_sum_count_eq, hfin_eq,
      Finset.sum_pair goldenRatio_ne_goldenConj, Polynomial.count_roots, Polynomial.count_roots]
    omega
  have hdeg_le : M.natDegree ≤ 4 * r - 2 :=
    hQ_deg ▸ Polynomial.natDegree_le_of_dvd hM_dvd_Q hQ_monic.ne_zero
  have hdeg_eq : M.natDegree = Q.natDegree := by omega
  obtain ⟨R, hR⟩ := hM_dvd_Q
  have hR_monic : R.Monic := hM_monic.of_mul_monic_left (hR ▸ hQ_monic)
  have hR_deg : R.natDegree = 0 := by
    have hm := Polynomial.natDegree_mul hM_monic.ne_zero hR_monic.ne_zero
    rw [← hR, hdeg_eq] at hm
    omega
  have hR_one : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
  rw [hR, hR_one, mul_one]

/-- **Minimal characteristic polynomial of right-down diagonal sequences**: for every $r \ge 1$,
the minimal characteristic polynomial of `rightDiagSeq r` over $\mathbb{Q}$ is
$q^{(r)}(X) = (X^2 - X - 1)^{2r - 1}$. -/
theorem minCharPoly_rightDiagSeq {r : ℕ} (hr : 1 ≤ r) :
    LinearRecurrence.minCharPoly (rightDiagSeq r) = rightDiagCharPoly r := by
  set M := LinearRecurrence.minCharPoly (rightDiagSeq r)
  have hsol := isSolution_rightDiagSeq hr
  have hcf : LinearRecurrence.IsCFinite (rightDiagSeq r) := hsol.isCFinite
  have hM_monic : M.Monic := LinearRecurrence.monic_minCharPoly hcf
  have hM_dvd : M ∣ rightDiagCharPoly r := by
    have hdvd := (LinearRecurrence.minCharPoly_dvd_charPoly_iff
      (LinearRecurrence.ofMonic (rightDiagCharPoly r)) (rightDiagSeq r)).mpr hsol
    rwa [LinearRecurrence.charPoly_ofMonic (monic_rightDiagCharPoly r)] at hdvd
  have hM_mem : M ∈ LinearRecurrence.annihilatorIdeal (rightDiagSeq r) :=
    LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal.mp dvd_rfl
  have hM_map_mem :
      M.map (algebraMap ℚ ℝ) ∈
        LinearRecurrence.annihilatorIdeal (fun m ↦ (rightDiag r (r + m) : ℝ)) := by
    have hcomp : ((algebraMap ℚ ℝ) ∘ rightDiagSeq r) = fun m ↦ (rightDiag r (r + m) : ℝ) := by
      ext m
      simp [rightDiagSeq_def]
    rw [← hcomp]
    exact (mem_annihilatorIdeal_map_iff (algebraMap ℚ ℝ) (rightDiagSeq r) M).mpr hM_mem
  have hdvd_real :
      (rightDiagCharPoly r).map (algebraMap ℚ ℝ) ∣ M.map (algebraMap ℚ ℝ) := by
    rw [← minCharPoly_rightDiagSeq_real hr]
    exact LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hM_map_mem
  have hM_map_ne : M.map (algebraMap ℚ ℝ) ≠ 0 := (hM_monic.map (algebraMap ℚ ℝ)).ne_zero
  have hdeg_ge : (rightDiagCharPoly r).natDegree ≤ M.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_real hM_map_ne
    simpa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective] using hle
  have hdeg_le : M.natDegree ≤ (rightDiagCharPoly r).natDegree :=
    Polynomial.natDegree_le_of_dvd hM_dvd (rightDiagCharPoly_ne_zero r)
  have hdeg_eq : M.natDegree = (rightDiagCharPoly r).natDegree := le_antisymm hdeg_le hdeg_ge
  obtain ⟨R, hR⟩ := hM_dvd
  have hR_monic : R.Monic := hM_monic.of_mul_monic_left (hR ▸ monic_rightDiagCharPoly r)
  have hR_deg : R.natDegree = 0 := by
    have hm := Polynomial.natDegree_mul hM_monic.ne_zero hR_monic.ne_zero
    rw [← hR, hdeg_eq] at hm
    omega
  have hR_one : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
  rw [hR, hR_one, mul_one]

/-- For every $r \ge 1$, the minimal linear recurrence of `rightDiagSeq r` has order $4r - 2$. -/
theorem minRecurrence_rightDiagSeq_order {r : ℕ} (hr : 1 ≤ r) :
    (LinearRecurrence.minRecurrence (rightDiagSeq r)).order = 4 * r - 2 := by
  rw [LinearRecurrence.minRecurrence_order, minCharPoly_rightDiagSeq hr,
    natDegree_rightDiagCharPoly hr]

end CharacteristicPolynomial

/-! ### 4. Coefficient triangle and concrete homogeneous recurrences for $r = 1, 2, 3$ -/

section ConcreteRecurrencesAndTable

/-- Expanded polynomial form $q^{(1)}(X) = X^2 - X - 1$. -/
theorem rightDiagCharPoly_one :
    rightDiagCharPoly 1 = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  rw [rightDiagCharPoly_def]
  ring

/-- Expanded polynomial form $q^{(2)}(X) = X^6 - 3X^5 + 5X^3 - 3X - 1$. -/
theorem rightDiagCharPoly_two :
    rightDiagCharPoly 2 =
      Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 + 5 * Polynomial.X ^ 3 -
        3 * Polynomial.X - 1 := by
  rw [rightDiagCharPoly_def]
  ring

/-- Expanded polynomial form
$q^{(3)}(X) = X^{10} - 5X^9 + 5X^8 + 10X^7 - 15X^6 - 11X^5 + 15X^4 + 10X^3 - 5X^2 - 5X - 1$. -/
theorem rightDiagCharPoly_three :
    rightDiagCharPoly 3 =
      Polynomial.X ^ 10 - 5 * Polynomial.X ^ 9 + 5 * Polynomial.X ^ 8 +
        10 * Polynomial.X ^ 7 - 15 * Polynomial.X ^ 6 - 11 * Polynomial.X ^ 5 +
        15 * Polynomial.X ^ 4 + 10 * Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 -
        5 * Polynomial.X - 1 := by
  rw [rightDiagCharPoly_def]
  ring

/-- Expanded polynomial form
$q^{(4)}(X) = X^{14} - 7X^{13} + 14X^{12} + 7X^{11} - 49X^{10} + 14X^9 + 77X^8 - 29X^7 - 77X^6 +
14X^5 + 49X^4 + 7X^3 - 14X^2 - 7X - 1$. -/
theorem rightDiagCharPoly_four :
    rightDiagCharPoly 4 =
      Polynomial.X ^ 14 - 7 * Polynomial.X ^ 13 + 14 * Polynomial.X ^ 12 +
        7 * Polynomial.X ^ 11 - 49 * Polynomial.X ^ 10 + 14 * Polynomial.X ^ 9 +
        77 * Polynomial.X ^ 8 - 29 * Polynomial.X ^ 7 - 77 * Polynomial.X ^ 6 +
        14 * Polynomial.X ^ 5 + 49 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 -
        14 * Polynomial.X ^ 2 - 7 * Polynomial.X - 1 := by
  rw [rightDiagCharPoly_def]
  ring

/-- Verification of the descending-degree coefficient rows of
$q^{(r)}(X) = (X^2 - X - 1)^{2r - 1}$ for $1 \le r \le 4$ (together with the apex row $1$ for
$(X^2 - X - 1)^0$). -/
theorem rightDiagCharPoly_coeff_table :
    [0].map (((Polynomial.X ^ 2 - Polynomial.X - 1 : ℚ[X]) ^ 0).coeff) = [1] ∧
    (List.range 3).reverse.map (rightDiagCharPoly 1).coeff = [1, -1, -1] ∧
    (List.range 7).reverse.map (rightDiagCharPoly 2).coeff =
      [1, -3, 0, 5, 0, -3, -1] ∧
    (List.range 11).reverse.map (rightDiagCharPoly 3).coeff =
      [1, -5, 5, 10, -15, -11, 15, 10, -5, -5, -1] ∧
    (List.range 15).reverse.map (rightDiagCharPoly 4).coeff =
      [1, -7, 14, 7, -49, 14, 77, -29, -77, 14, 49, 7, -14, -7, -1] := by
  rw [rightDiagCharPoly_one, rightDiagCharPoly_two, rightDiagCharPoly_three,
    rightDiagCharPoly_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [List.range_succ, Polynomial.coeff_one, Polynomial.coeff_X]

/-- Second-order Fibonacci recurrence $d_n^{(1)} = d_{n-1}^{(1)} + d_{n-2}^{(1)}$ for the first
right-down diagonal sequence ($n \ge 3$). -/
theorem rightDiag_one_rec {n : ℕ} (hn : 3 ≤ n) :
    rightDiag 1 n = rightDiag 1 (n - 1) + rightDiag 1 (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 1 ≤ m + 3 := by omega
  have h2 : m + 3 - 1 = m + 2 := by omega
  have h3 : m + 3 - 2 = m + 1 := by omega
  rw [rightDiag_one_eq_fib h1, h2, h3, rightDiag_one_eq_fib (by omega),
    rightDiag_one_eq_fib (by omega)]
  change Nat.fib ((m + 2) + 2) = Nat.fib ((m + 2) + 1) + Nat.fib (m + 2)
  rw [Nat.fib_add_two, add_comm]

/-- Sixth-order homogeneous recurrence
$d_n^{(2)} = 3 d_{n-1}^{(2)} - 5 d_{n-3}^{(2)} + 3 d_{n-5}^{(2)} + d_{n-6}^{(2)}$ for the second
right-down diagonal sequence ($n \ge 8$). -/
theorem rightDiag_two_rec {n : ℕ} (hn : 8 ≤ n) :
    (rightDiag 2 n : ℤ) =
      3 * rightDiag 2 (n - 1) - 5 * rightDiag 2 (n - 3) +
        3 * rightDiag 2 (n - 5) + rightDiag 2 (n - 6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsol := isSolution_rightDiagSeq (r := 2) (by omega) m
  set P := rightDiagCharPoly 2 with hP_def
  have hord : (LinearRecurrence.ofMonic P).order = 6 := by
    rw [LinearRecurrence.ofMonic_order, hP_def, natDegree_rightDiagCharPoly (by omega)]
  change rightDiagSeq 2 (m + (LinearRecurrence.ofMonic P).order) =
    ∑ i : Fin (LinearRecurrence.ofMonic P).order,
      -P.coeff (i : ℕ) * rightDiagSeq 2 (m + (i : ℕ)) at hsol
  rw [hord, Fin.sum_univ_six] at hsol
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, rightDiagSeq_def] at hsol
  change (rightDiag 2 (2 + (m + 6)) : ℚ) =
    -P.coeff 0 * rightDiag 2 (2 + (m + 0)) + -P.coeff 1 * rightDiag 2 (2 + (m + 1)) +
      -P.coeff 2 * rightDiag 2 (2 + (m + 2)) + -P.coeff 3 * rightDiag 2 (2 + (m + 3)) +
      -P.coeff 4 * rightDiag 2 (2 + (m + 4)) + -P.coeff 5 * rightDiag 2 (2 + (m + 5)) at hsol
  have hc : P.coeff 0 = -1 ∧ P.coeff 1 = -3 ∧ P.coeff 2 = 0 ∧ P.coeff 3 = 5 ∧ P.coeff 4 = 0 ∧
      P.coeff 5 = -3 := by
    rw [hP_def, rightDiagCharPoly_two]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
  rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
  rw [hc0, hc1, hc2, hc3, hc4, hc5] at hsol
  have hn0 : 2 + (m + 6) = m + 8 := by omega
  have hn1 : m + 8 - 1 = 2 + (m + 5) := by omega
  have hn3 : m + 8 - 3 = 2 + (m + 3) := by omega
  have hn5 : m + 8 - 5 = 2 + (m + 1) := by omega
  have hn6 : m + 8 - 6 = 2 + (m + 0) := by omega
  suffices hrat : (rightDiag 2 (m + 8) : ℚ) =
      3 * (rightDiag 2 (m + 8 - 1) : ℚ) - 5 * (rightDiag 2 (m + 8 - 3) : ℚ) +
        3 * (rightDiag 2 (m + 8 - 5) : ℚ) + (rightDiag 2 (m + 8 - 6) : ℚ) by
    exact_mod_cast hrat
  rw [hn1, hn3, hn5, hn6, ← hn0, hsol]
  ring

/-- Sharp repaired tenth-order homogeneous recurrence for $d_n^{(3)}$ ($n \ge 13$):
$d_n^{(3)} = 5 d_{n-1}^{(3)} - 5 d_{n-2}^{(3)} - 10 d_{n-3}^{(3)} + 15 d_{n-4}^{(3)} +
11 d_{n-5}^{(3)} - 15 d_{n-6}^{(3)} - 10 d_{n-7}^{(3)} + 5 d_{n-8}^{(3)} + 5 d_{n-9}^{(3)} +
d_{n-10}^{(3)}$. -/
theorem rightDiag_three_rec {n : ℕ} (hn : 13 ≤ n) :
    (rightDiag 3 n : ℤ) =
      5 * rightDiag 3 (n - 1) - 5 * rightDiag 3 (n - 2) -
        10 * rightDiag 3 (n - 3) + 15 * rightDiag 3 (n - 4) +
        11 * rightDiag 3 (n - 5) - 15 * rightDiag 3 (n - 6) -
        10 * rightDiag 3 (n - 7) + 5 * rightDiag 3 (n - 8) +
        5 * rightDiag 3 (n - 9) + rightDiag 3 (n - 10) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsol := isSolution_rightDiagSeq (r := 3) (by omega) m
  set P := rightDiagCharPoly 3 with hP_def
  have hord : (LinearRecurrence.ofMonic P).order = 10 := by
    rw [LinearRecurrence.ofMonic_order, hP_def, natDegree_rightDiagCharPoly (by omega)]
  change rightDiagSeq 3 (m + (LinearRecurrence.ofMonic P).order) =
    ∑ i : Fin (LinearRecurrence.ofMonic P).order,
      -P.coeff (i : ℕ) * rightDiagSeq 3 (m + (i : ℕ)) at hsol
  rw [hord, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight] at hsol
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    rightDiagSeq_def] at hsol
  change (rightDiag 3 (3 + (m + 10)) : ℚ) =
    -P.coeff 0 * rightDiag 3 (3 + (m + 0)) + -P.coeff 1 * rightDiag 3 (3 + (m + 1)) +
      -P.coeff 2 * rightDiag 3 (3 + (m + 2)) + -P.coeff 3 * rightDiag 3 (3 + (m + 3)) +
      -P.coeff 4 * rightDiag 3 (3 + (m + 4)) + -P.coeff 5 * rightDiag 3 (3 + (m + 5)) +
      -P.coeff 6 * rightDiag 3 (3 + (m + 6)) + -P.coeff 7 * rightDiag 3 (3 + (m + 7)) +
      -P.coeff 8 * rightDiag 3 (3 + (m + 8)) + -P.coeff 9 * rightDiag 3 (3 + (m + 9)) at hsol
  have hc : P.coeff 0 = -1 ∧ P.coeff 1 = -5 ∧ P.coeff 2 = -5 ∧ P.coeff 3 = 10 ∧ P.coeff 4 = 15 ∧
      P.coeff 5 = -11 ∧ P.coeff 6 = -15 ∧ P.coeff 7 = 10 ∧ P.coeff 8 = 5 ∧ P.coeff 9 = -5 := by
    rw [hP_def, rightDiagCharPoly_three]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
  rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9] at hsol
  have hn0 : 3 + (m + 10) = m + 13 := by omega
  have hn1 : m + 13 - 1 = 3 + (m + 9) := by omega
  have hn2 : m + 13 - 2 = 3 + (m + 8) := by omega
  have hn3 : m + 13 - 3 = 3 + (m + 7) := by omega
  have hn4 : m + 13 - 4 = 3 + (m + 6) := by omega
  have hn5 : m + 13 - 5 = 3 + (m + 5) := by omega
  have hn6 : m + 13 - 6 = 3 + (m + 4) := by omega
  have hn7 : m + 13 - 7 = 3 + (m + 3) := by omega
  have hn8 : m + 13 - 8 = 3 + (m + 2) := by omega
  have hn9 : m + 13 - 9 = 3 + (m + 1) := by omega
  have hn10 : m + 13 - 10 = 3 + (m + 0) := by omega
  suffices hrat : (rightDiag 3 (m + 13) : ℚ) =
      5 * (rightDiag 3 (m + 13 - 1) : ℚ) - 5 * (rightDiag 3 (m + 13 - 2) : ℚ) -
        10 * (rightDiag 3 (m + 13 - 3) : ℚ) + 15 * (rightDiag 3 (m + 13 - 4) : ℚ) +
        11 * (rightDiag 3 (m + 13 - 5) : ℚ) - 15 * (rightDiag 3 (m + 13 - 6) : ℚ) -
        10 * (rightDiag 3 (m + 13 - 7) : ℚ) + 5 * (rightDiag 3 (m + 13 - 8) : ℚ) +
        5 * (rightDiag 3 (m + 13 - 9) : ℚ) + (rightDiag 3 (m + 13 - 10) : ℚ) by
    exact_mod_cast hrat
  rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, ← hn0, hsol]
  ring

private lemma coe_rightDiag_three_eq {n : ℕ} (hn : 3 ≤ n) :
    (rightDiag 3 n : ℚ) =
      (Nat.fib (n - 1) : ℚ) *
        ((1 / 24 : ℚ) * (3 * (n : ℚ) - 5) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * (n : ℚ)) := by
  have hfib : n + 1 - 3 + 1 = n - 1 := by omega
  have hstirl := (rightDiagRatPoly_eval_eq_stirlingSecond (r := 3) (by omega) hn).symm
  rw [rightDiagRatPoly_three] at hstirl
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hstirl
  rw [rightDiag_def, fibFubiniTriangle_def, Nat.cast_mul, hfib, hstirl]

/-- Concrete evaluation at $n = 13$ witnessing the discrepancy in the printed $r = 3$ recurrence:
$d_{13}^{(3)} = 350064$, whereas replacing $-10 d_{13 - 3}^{(3)}$ with $-10 d_{13 - 2}^{(3)}$
yields $-30186$. -/
theorem rightDiag_three_thirteen_ne_printed :
    (rightDiag 3 13 : ℤ) = 350064 ∧
      5 * (rightDiag 3 (13 - 1) : ℤ) - 5 * rightDiag 3 (13 - 2) -
        10 * rightDiag 3 (13 - 2) + 15 * rightDiag 3 (13 - 4) +
        11 * rightDiag 3 (13 - 5) - 15 * rightDiag 3 (13 - 6) -
        10 * rightDiag 3 (13 - 7) + 5 * rightDiag 3 (13 - 8) +
        5 * rightDiag 3 (13 - 9) + rightDiag 3 (13 - 10) = -30186 := by
  have hd (n : ℕ) (hn : 3 ≤ n) :
      ((rightDiag 3 n : ℤ) : ℚ) =
        (Nat.fib (n - 1) : ℚ) *
          ((1 / 24 : ℚ) * (3 * (n : ℚ) - 5) * ((n : ℚ) - 2) * ((n : ℚ) - 1) * (n : ℚ)) := by
    exact_mod_cast coe_rightDiag_three_eq hn
  have h13q : ((rightDiag 3 13 : ℤ) : ℚ) = (350064 : ℚ) := (hd 13 (by omega)).trans (by norm_num)
  have h13 : (rightDiag 3 13 : ℤ) = 350064 := by exact_mod_cast h13q
  have h11q : ((rightDiag 3 11 : ℤ) : ℚ) = (63525 : ℚ) := (hd 11 (by omega)).trans (by norm_num)
  have h11 : (rightDiag 3 11 : ℤ) = 63525 := by exact_mod_cast h11q
  have h10q : ((rightDiag 3 10 : ℤ) : ℚ) = (25500 : ℚ) := (hd 10 (by omega)).trans (by norm_num)
  have h10 : (rightDiag 3 10 : ℤ) = 25500 := by exact_mod_cast h10q
  have htrue := rightDiag_three_rec (n := 13) le_rfl
  refine ⟨h13, ?_⟩
  linarith

/-- Counterexample showing that the literally printed $r = 3$ recurrence with repeated lag
$-5 d_{n-2}^{(3)} - 10 d_{n-2}^{(3)}$ fails at $n = 13$. -/
theorem not_rightDiag_three_printed_rec :
    ¬ ∀ n : ℕ, 13 ≤ n →
      (rightDiag 3 n : ℤ) =
        5 * rightDiag 3 (n - 1) - 5 * rightDiag 3 (n - 2) -
          10 * rightDiag 3 (n - 2) + 15 * rightDiag 3 (n - 4) +
          11 * rightDiag 3 (n - 5) - 15 * rightDiag 3 (n - 6) -
          10 * rightDiag 3 (n - 7) + 5 * rightDiag 3 (n - 8) +
          5 * rightDiag 3 (n - 9) + rightDiag 3 (n - 10) := by
  intro h
  have h13 := h 13 le_rfl
  obtain ⟨hlhs, hrhs⟩ := rightDiag_three_thirteen_ne_printed
  omega

end ConcreteRecurrencesAndTable

end Papers.arxiv_2407_04409
