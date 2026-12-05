module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/
public import Papers.arxiv_2401_10023.Basic

/-!
# Products of Homogeneous Elements in Quadratic Algebras

This module formalizes the commutation identities and product expansions for homogeneous elements
in the three families of quadratic algebras studied in Section 2.1 of `arXiv:2401.10023v1`:
$Q(a, -1, c)$ with $1 - a c$ invertible, $Q(a, 0, 0)$, and the quantum plane $Q(0, b, 0)$.

## Main declarations

- `QuadraticSkewAlgebra.y_pow_mul_x_pow_of_even`,
  `QuadraticSkewAlgebra.y_pow_mul_x_pow_of_odd`: parity-dependent commutation formulas for
  $y^n x^m$ in $Q(a, -1, c)$ when $1 - a c$ is a unit.
- `QuadraticSkewAlgebra.y_pow_odd_mul_homogeneous_even`,
  `QuadraticSkewAlgebra.y_pow_odd_mul_homogeneous_odd`: left multiplication of homogeneous
  polynomials by odd powers $y^n$ in $Q(a, -1, c)$.
- `QuadraticSkewAlgebra.mul_homogeneous_even_a_negOne_c`,
  `QuadraticSkewAlgebra.mul_homogeneous_odd_a_negOne_c`: complete four-block PBW expansions for the
  product of two homogeneous polynomials in $Q(a, -1, c)$ according to the parity of $n$.
- `QuadraticSkewAlgebra.monomial_mul_homogeneous_a_zero_zero`,
  `QuadraticSkewAlgebra.mul_homogeneous_a_zero_zero`,
  `QuadraticSkewAlgebra.y_pow_mul_homogeneous_a_zero_zero`: homogeneous product expansions in
  $Q(a, 0, 0)$ separating the $j < n$ terms from the $j = n$ boundary terms.
- `QuadraticSkewAlgebra.monomial_mul_homogeneous_zero_b_zero`,
  `QuadraticSkewAlgebra.mul_homogeneous_zero_b_zero`: homogeneous product expansions in the quantum
  plane $Q(0, b, 0)$.

## Source correspondence

- Section 2.1.1 (Propositions 2.1–2.3): `y_pow_mul_x_pow_of_even`, `y_pow_mul_x_pow_of_odd`,
  `y_pow_odd_mul_homogeneous_even`, `y_pow_odd_mul_homogeneous_odd`,
  `mul_homogeneous_even_a_negOne_c`, `mul_homogeneous_odd_a_negOne_c`.
- Section 2.1.2 (Proposition 2.4 and Corollary 2.5):
  `monomial_mul_homogeneous_a_zero_zero`, `mul_homogeneous_a_zero_zero`,
  `y_pow_mul_homogeneous_a_zero_zero`.
- Section 2.1.3 (Proposition 2.6 and Corollary 2.7):
  `mul_homogeneous_zero_b_zero`, `monomial_mul_homogeneous_zero_b_zero`.

## Formalization notes

Two statement discrepancies in Section 2.1 of `arXiv:2401.10023v1` are repaired here (with explicit
counterexamples formalized in `Papers/arxiv-2401.10023/Errata.lean`):
- In Proposition 2.3, decomposing $f \cdot g$ by the parities of the summation indices $i$
  and $j$ produces four parity blocks `(even, even)`, `(odd, odd)`, `(even, odd)`, and
  `(odd, even)`, whereas the compiled statement retains only `(even, even)` and `(odd, odd)` and
  transcribes the middle sign in part (1) as `+ x^{(m+n)-(2i+2j+2)} y^{2i+2j+2}` rather than
  `- x^{(m+n)-(2i+2j+2)} y^{2i+2j+2}`. Both `mul_homogeneous_even_a_negOne_c` and
  `mul_homogeneous_odd_a_negOne_c` include all four parity blocks with the `-` sign in the odd-odd
  commutation term.
- In Proposition 2.4 and Corollary 2.5, the commutation rule $y^i x^k = a^i x^{i + k}$ in
  $Q(a, 0, 0)$ requires $k \ge 1$ (since $y^i x^0 = y^i \ne a^i x^i$ for $i \ge 1$). Separating the
  $j = n$ index ($k = n - j = 0$) from $0 \le j < n$ yields the boundary sum
  $\sum_{i = 0}^m e_i l_n x^{m - i} y^{i + n}$ in `mul_homogeneous_a_zero_zero` and the $l_n y^{2n}$
  term in `y_pow_mul_homogeneous_a_zero_zero`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Parity splitting helper for finite ranges -/

private theorem sum_range_succ_split_parity {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (m + 1), f k =
      (∑ i ∈ Finset.range (m / 2 + 1), f (2 * i)) +
        ∑ i ∈ Finset.range ((m + 1) / 2), f (2 * i + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · have h1 : (d + d + 1) / 2 = d := by omega
      have h2 : (d + d) / 2 = d := by omega
      have h3 : (d + d + 1 + 1) / 2 = d + 1 := by omega
      have h4 : d + d + 1 = 2 * d + 1 := by omega
      rw [h1, h2, h3, h4, add_assoc, ← Finset.sum_range_succ]
    · have h1 : (2 * d + 1 + 1) / 2 = d + 1 := by omega
      have h2 : (2 * d + 1) / 2 = d := by omega
      have h3 : (2 * d + 1 + 1 + 1) / 2 = d + 1 := by omega
      have h4 : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
      rw [h1, h2, h3, h4, add_right_comm, ← Finset.sum_range_succ]

/-! ### Case $Q(a, -1, c)$ -/

section CaseANegOneC

variable {R : Type*} [CommRing R] {a c : R}

private theorem y_mul_x_negOne :
    y R a (-1) c * x R a (-1) c =
      a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2 := by
  rw [y_mul_x R a (-1) c, neg_one_smul, ← sub_eq_add_neg]

private theorem y_mul_x_sq_aux :
    y R a (-1) c * x R a (-1) c ^ 2 =
      x R a (-1) c ^ 2 * y R a (-1) c - c • (x R a (-1) c * y R a (-1) c ^ 2) +
        c • (y R a (-1) c ^ 2 * x R a (-1) c) := by
  calc
    y R a (-1) c * x R a (-1) c ^ 2
      = (y R a (-1) c * x R a (-1) c) * x R a (-1) c := by rw [sq, mul_assoc]
    _ = (a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2) *
          x R a (-1) c := by rw [y_mul_x_negOne]
    _ = a • (x R a (-1) c ^ 2 * x R a (-1) c) -
          x R a (-1) c * (y R a (-1) c * x R a (-1) c) +
          c • (y R a (-1) c ^ 2 * x R a (-1) c) := by
        simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
    _ = a • (x R a (-1) c ^ 2 * x R a (-1) c) -
          x R a (-1) c *
            (a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2) +
          c • (y R a (-1) c ^ 2 * x R a (-1) c) := by rw [y_mul_x_negOne]
    _ = x R a (-1) c ^ 2 * y R a (-1) c - c • (x R a (-1) c * y R a (-1) c ^ 2) +
          c • (y R a (-1) c ^ 2 * x R a (-1) c) := by
        simp only [sq, mul_add, mul_sub, mul_smul_comm, mul_assoc]
        abel

private theorem one_sub_mul_smul_y_sq_mul_x :
    (1 - a * c) • (y R a (-1) c ^ 2 * x R a (-1) c) =
      (1 - a * c) • (x R a (-1) c * y R a (-1) c ^ 2) := by
  have h :
      y R a (-1) c ^ 2 * x R a (-1) c =
        (1 - a * c) • (x R a (-1) c * y R a (-1) c ^ 2) +
          (a * c) • (y R a (-1) c ^ 2 * x R a (-1) c) := by
    calc
      y R a (-1) c ^ 2 * x R a (-1) c
        = y R a (-1) c * (y R a (-1) c * x R a (-1) c) := by rw [sq, mul_assoc]
      _ = y R a (-1) c *
            (a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2) := by
          rw [y_mul_x_negOne]
      _ = a • (y R a (-1) c * x R a (-1) c ^ 2) -
            (y R a (-1) c * x R a (-1) c) * y R a (-1) c +
            c • (y R a (-1) c * y R a (-1) c ^ 2) := by
          simp only [mul_add, mul_sub, mul_smul_comm, mul_assoc]
      _ = a • (x R a (-1) c ^ 2 * y R a (-1) c - c • (x R a (-1) c * y R a (-1) c ^ 2) +
              c • (y R a (-1) c ^ 2 * x R a (-1) c)) -
            (a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2) *
              y R a (-1) c +
            c • (y R a (-1) c * y R a (-1) c ^ 2) := by
          rw [y_mul_x_sq_aux, y_mul_x_negOne]
      _ = (1 - a * c) • (x R a (-1) c * y R a (-1) c ^ 2) +
            (a * c) • (y R a (-1) c ^ 2 * x R a (-1) c) := by
          simp only [smul_add, smul_sub, smul_smul, add_mul, sub_mul, smul_mul_assoc,
            sub_smul, one_smul, sq, mul_assoc]
          abel
  rw [sub_smul, one_smul]
  exact sub_eq_of_eq_add h

private theorem y_sq_mul_x (hac : IsUnit (1 - a * c)) :
    y R a (-1) c ^ 2 * x R a (-1) c = x R a (-1) c * y R a (-1) c ^ 2 := by
  obtain ⟨u, hu⟩ := hac
  have h := congrArg ((↑u⁻¹ : R) • ·) (one_sub_mul_smul_y_sq_mul_x (R := R) (a := a) (c := c))
  simpa only [smul_smul, ← hu, Units.inv_mul, one_smul] using h

private theorem y_mul_x_sq (hac : IsUnit (1 - a * c)) :
    y R a (-1) c * x R a (-1) c ^ 2 = x R a (-1) c ^ 2 * y R a (-1) c := by
  rw [y_mul_x_sq_aux, y_sq_mul_x hac]
  abel

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, $y^n$ and $x^m$ commute whenever $m$ is even or
$n$ is even. -/
theorem y_pow_mul_x_pow_of_even {m n : ℕ} (hac : IsUnit (1 - a * c)) (h : Even m ∨ Even n) :
    y R a (-1) c ^ n * x R a (-1) c ^ m = x R a (-1) c ^ m * y R a (-1) c ^ n := by
  have hy2 : Commute (y R a (-1) c ^ 2) (x R a (-1) c) := y_sq_mul_x hac
  have hx2 : Commute (y R a (-1) c) (x R a (-1) c ^ 2) := y_mul_x_sq hac
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul]
    exact (hx2.pow_left n).pow_right k
  · rw [← two_mul, pow_mul]
    exact (hy2.pow_left k).pow_right m

private theorem y_pow_odd_mul_x {n : ℕ} (hac : IsUnit (1 - a * c)) (hn : Odd n) :
    y R a (-1) c ^ n * x R a (-1) c =
      a • (x R a (-1) c ^ 2 * y R a (-1) c ^ (n - 1)) -
        x R a (-1) c * y R a (-1) c ^ n +
        c • y R a (-1) c ^ (n + 1) := by
  obtain ⟨l, rfl⟩ := hn
  have heven : Even (2 * l) := ⟨l, two_mul l⟩
  have hcomm1 : y R a (-1) c ^ (2 * l) * x R a (-1) c ^ 2 =
      x R a (-1) c ^ 2 * y R a (-1) c ^ (2 * l) :=
    y_pow_mul_x_pow_of_even hac (Or.inr heven)
  have hcomm2 : y R a (-1) c ^ (2 * l) * x R a (-1) c =
      x R a (-1) c * y R a (-1) c ^ (2 * l) := by
    simpa using y_pow_mul_x_pow_of_even (m := 1) hac (Or.inr heven)
  calc
    y R a (-1) c ^ (2 * l + 1) * x R a (-1) c
      = y R a (-1) c ^ (2 * l) * (y R a (-1) c * x R a (-1) c) := by
        rw [pow_succ, mul_assoc]
    _ = y R a (-1) c ^ (2 * l) *
          (a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2) := by
        rw [y_mul_x_negOne]
    _ = a • (y R a (-1) c ^ (2 * l) * x R a (-1) c ^ 2) -
          (y R a (-1) c ^ (2 * l) * x R a (-1) c) * y R a (-1) c +
          c • (y R a (-1) c ^ (2 * l) * y R a (-1) c ^ 2) := by
        simp only [mul_add, mul_sub, mul_smul_comm, mul_assoc]
    _ = a • (x R a (-1) c ^ 2 * y R a (-1) c ^ (2 * l + 1 - 1)) -
          x R a (-1) c * y R a (-1) c ^ (2 * l + 1) +
          c • y R a (-1) c ^ (2 * l + 1 + 1) := by
        rw [hcomm1, hcomm2, mul_assoc, ← pow_succ, ← pow_add]
        rfl

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, for odd exponents $m$ and $n$,
$y^n x^m = a x^{m + 1} y^{n - 1} - x^m y^n + c x^{m - 1} y^{n + 1}$. -/
theorem y_pow_mul_x_pow_of_odd {m n : ℕ} (hac : IsUnit (1 - a * c)) (hm : Odd m) (hn : Odd n) :
    y R a (-1) c ^ n * x R a (-1) c ^ m =
      a • (x R a (-1) c ^ (m + 1) * y R a (-1) c ^ (n - 1)) -
        x R a (-1) c ^ m * y R a (-1) c ^ n +
        c • (x R a (-1) c ^ (m - 1) * y R a (-1) c ^ (n + 1)) := by
  obtain ⟨k, rfl⟩ := hm
  have hcomm : y R a (-1) c ^ n * x R a (-1) c ^ (2 * k) =
      x R a (-1) c ^ (2 * k) * y R a (-1) c ^ n :=
    y_pow_mul_x_pow_of_even hac (Or.inl ⟨k, two_mul k⟩)
  calc
    y R a (-1) c ^ n * x R a (-1) c ^ (2 * k + 1)
      = (y R a (-1) c ^ n * x R a (-1) c ^ (2 * k)) * x R a (-1) c := by
        rw [pow_succ, mul_assoc]
    _ = x R a (-1) c ^ (2 * k) * (y R a (-1) c ^ n * x R a (-1) c) := by
        rw [hcomm, mul_assoc]
    _ = x R a (-1) c ^ (2 * k) *
          (a • (x R a (-1) c ^ 2 * y R a (-1) c ^ (n - 1)) -
            x R a (-1) c * y R a (-1) c ^ n +
            c • y R a (-1) c ^ (n + 1)) := by
        rw [y_pow_odd_mul_x hac hn]
    _ = a • ((x R a (-1) c ^ (2 * k) * x R a (-1) c ^ 2) * y R a (-1) c ^ (n - 1)) -
          (x R a (-1) c ^ (2 * k) * x R a (-1) c) * y R a (-1) c ^ n +
          c • (x R a (-1) c ^ (2 * k) * y R a (-1) c ^ (n + 1)) := by
        simp only [mul_add, mul_sub, mul_smul_comm, mul_assoc]
    _ = a • (x R a (-1) c ^ (2 * k + 1 + 1) * y R a (-1) c ^ (n - 1)) -
          x R a (-1) c ^ (2 * k + 1) * y R a (-1) c ^ n +
          c • (x R a (-1) c ^ (2 * k + 1 - 1) * y R a (-1) c ^ (n + 1)) := by
        rw [← pow_add, ← pow_succ]
        rfl

/-- Left multiplication of an even-degree homogeneous polynomial
$\sum_{j = 0}^m e_j x^{m - j} y^j$ by an odd power $y^n$ in $Q(a, -1, c)$ when $1 - a c$ is
invertible. -/
theorem y_pow_odd_mul_homogeneous_even {m n : ℕ} (hac : IsUnit (1 - a * c)) (hn : Odd n)
    (hm : Even m) (e : ℕ → R) :
    y R a (-1) c ^ n *
        (∑ j ∈ Finset.range (m + 1), e j • (x R a (-1) c ^ (m - j) * y R a (-1) c ^ j)) =
      (∑ j ∈ Finset.range (m + 1),
        ((-1) ^ j * e j) • (x R a (-1) c ^ (m - j) * y R a (-1) c ^ (n + j))) +
      ∑ j ∈ Finset.range (m / 2),
        e (2 * j + 1) •
          (a • (x R a (-1) c ^ (m - 2 * j) * y R a (-1) c ^ (n + 2 * j)) +
            c • (x R a (-1) c ^ (m - (2 * j + 2)) * y R a (-1) c ^ (n + (2 * j + 2)))) := by
  obtain ⟨k, rfl⟩ := hm
  have hn_pos : 1 ≤ n := by obtain ⟨_, rfl⟩ := hn; omega
  have hdiv1 : (k + k + 1) / 2 = k := by omega
  have hdiv2 : (k + k) / 2 = k := by omega
  rw [Finset.mul_sum, sum_range_succ_split_parity, hdiv1, hdiv2]
  have heven_part :
      ∑ j ∈ Finset.range (k + 1),
        y R a (-1) c ^ n *
          (e (2 * j) • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (2 * j))) =
      ∑ j ∈ Finset.range (k + 1),
        e (2 * j) • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (n + 2 * j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcomm : y R a (-1) c ^ n * x R a (-1) c ^ (k + k - 2 * j) =
        x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ n :=
      y_pow_mul_x_pow_of_even hac (Or.inl ⟨k - j, by omega⟩)
    rw [mul_smul_comm, ← mul_assoc, hcomm, mul_assoc, ← pow_add]
  have hodd_part :
      ∑ j ∈ Finset.range k,
        y R a (-1) c ^ n *
          (e (2 * j + 1) •
            (x R a (-1) c ^ (k + k - (2 * j + 1)) * y R a (-1) c ^ (2 * j + 1))) =
      (∑ j ∈ Finset.range k,
        -(e (2 * j + 1) •
          (x R a (-1) c ^ (k + k - (2 * j + 1)) * y R a (-1) c ^ (n + (2 * j + 1))))) +
      ∑ j ∈ Finset.range k,
        e (2 * j + 1) •
          (a • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (n + 2 * j)) +
            c • (x R a (-1) c ^ (k + k - (2 * j + 2)) * y R a (-1) c ^ (n + (2 * j + 2)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hodd_exp : Odd (k + k - (2 * j + 1)) := ⟨k - 1 - j, by omega⟩
    rw [mul_smul_comm, ← mul_assoc, y_pow_mul_x_pow_of_odd hac hodd_exp hn]
    have hx1 : k + k - (2 * j + 1) + 1 = k + k - 2 * j := by omega
    have hx2 : k + k - (2 * j + 1) - 1 = k + k - (2 * j + 2) := by omega
    have hy1 : n - 1 + (2 * j + 1) = n + 2 * j := by omega
    have hy2 : n + 1 + (2 * j + 1) = n + (2 * j + 2) := by omega
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, ← pow_add, hx1, hx2, hy1, hy2,
      smul_add, smul_sub]
    abel
  have hsign_sum :
      ∑ j ∈ Finset.range (k + k + 1),
        ((-1) ^ j * e j) • (x R a (-1) c ^ (k + k - j) * y R a (-1) c ^ (n + j)) =
      (∑ j ∈ Finset.range (k + 1),
        e (2 * j) • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (n + 2 * j))) +
      ∑ j ∈ Finset.range k,
        -(e (2 * j + 1) •
          (x R a (-1) c ^ (k + k - (2 * j + 1)) * y R a (-1) c ^ (n + (2 * j + 1)))) := by
    rw [sum_range_succ_split_parity, hdiv1, hdiv2]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : R) ^ (2 * j) = 1 := by simp [pow_mul]
      rw [hpow, one_mul]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : R) ^ (2 * j + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hpow, neg_one_mul, neg_smul]
  rw [heven_part, hodd_part, hsign_sum, add_assoc]

/-- Left multiplication of an odd-degree homogeneous polynomial
$\sum_{j = 0}^m e_j x^{m - j} y^j$ by an odd power $y^n$ in $Q(a, -1, c)$ when $1 - a c$ is
invertible. -/
theorem y_pow_odd_mul_homogeneous_odd {m n : ℕ} (hac : IsUnit (1 - a * c)) (hn : Odd n)
    (hm : Odd m) (e : ℕ → R) :
    y R a (-1) c ^ n *
        (∑ j ∈ Finset.range (m + 1), e j • (x R a (-1) c ^ (m - j) * y R a (-1) c ^ j)) =
      (∑ j ∈ Finset.range (m / 2 + 1),
        e (2 * j) •
          (a • (x R a (-1) c ^ (m - 2 * j + 1) * y R a (-1) c ^ (2 * j + n - 1)) -
            x R a (-1) c ^ (m - 2 * j) * y R a (-1) c ^ (2 * j + n) +
            c • (x R a (-1) c ^ (m - (2 * j + 1)) * y R a (-1) c ^ (2 * j + n + 1)))) +
      ∑ j ∈ Finset.range (m / 2 + 1),
        e (2 * j + 1) •
          (x R a (-1) c ^ (m - (2 * j + 1)) * y R a (-1) c ^ (n + (2 * j + 1))) := by
  obtain ⟨k, rfl⟩ := hm
  have hn_pos : 1 ≤ n := by obtain ⟨_, rfl⟩ := hn; omega
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [Finset.mul_sum, sum_range_succ_split_parity, hdiv1, hdiv2]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hodd_exp : Odd (2 * k + 1 - 2 * j) := ⟨k - j, by omega⟩
    rw [mul_smul_comm, ← mul_assoc, y_pow_mul_x_pow_of_odd hac hodd_exp hn]
    have hx2 : 2 * k + 1 - 2 * j - 1 = 2 * k + 1 - (2 * j + 1) := by omega
    have hy1 : n - 1 + 2 * j = 2 * j + n - 1 := by omega
    have hy2 : n + 2 * j = 2 * j + n := by omega
    have hy3 : n + 1 + 2 * j = 2 * j + n + 1 := by omega
    simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc, ← pow_add, hx2, hy1, hy2, hy3]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have heven_exp : Even (2 * k + 1 - (2 * j + 1)) := ⟨k - j, by omega⟩
    rw [mul_smul_comm, ← mul_assoc, y_pow_mul_x_pow_of_even hac (Or.inl heven_exp),
      mul_assoc, ← pow_add]

private theorem monomial_mul_monomial_comm {m n i j : ℕ} (hi : i ≤ m) (hj : j ≤ n)
    (hac : IsUnit (1 - a * c)) (hpar : Even (n - j) ∨ Even i) :
    (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i) *
        (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j) =
      x R a (-1) c ^ (m + n - (i + j)) * y R a (-1) c ^ (i + j) := by
  have hexp : m - i + (n - j) = m + n - (i + j) := by omega
  calc
    (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i) *
        (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j)
      = x R a (-1) c ^ (m - i) * (y R a (-1) c ^ i * x R a (-1) c ^ (n - j)) *
          y R a (-1) c ^ j := by simp only [mul_assoc]
    _ = x R a (-1) c ^ (m - i) * (x R a (-1) c ^ (n - j) * y R a (-1) c ^ i) *
          y R a (-1) c ^ j := by rw [y_pow_mul_x_pow_of_even hac hpar]
    _ = (x R a (-1) c ^ (m - i) * x R a (-1) c ^ (n - j)) *
          (y R a (-1) c ^ i * y R a (-1) c ^ j) := by simp only [mul_assoc]
    _ = x R a (-1) c ^ (m + n - (i + j)) * y R a (-1) c ^ (i + j) := by
        rw [← pow_add, ← pow_add, hexp]

private theorem monomial_mul_monomial_odd {m n i j : ℕ} (hi : i ≤ m) (hj : j + 1 ≤ n)
    (hac : IsUnit (1 - a * c)) (hodd_x : Odd (n - j)) (hodd_y : Odd i) :
    (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i) *
        (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j) =
      a • (x R a (-1) c ^ (m + n - (i + j - 1)) * y R a (-1) c ^ (i + j - 1)) -
        x R a (-1) c ^ (m + n - (i + j)) * y R a (-1) c ^ (i + j) +
        c • (x R a (-1) c ^ (m + n - (i + j + 1)) * y R a (-1) c ^ (i + j + 1)) := by
  have hi_pos : 1 ≤ i := by obtain ⟨_, rfl⟩ := hodd_y; omega
  have hx1 : m - i + (n - j + 1) = m + n - (i + j - 1) := by omega
  have hx2 : m - i + (n - j) = m + n - (i + j) := by omega
  have hx3 : m - i + (n - j - 1) = m + n - (i + j + 1) := by omega
  have hy1 : i - 1 + j = i + j - 1 := by omega
  have hy3 : i + 1 + j = i + j + 1 := by omega
  calc
    (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i) *
        (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j)
      = x R a (-1) c ^ (m - i) * (y R a (-1) c ^ i * x R a (-1) c ^ (n - j)) *
          y R a (-1) c ^ j := by simp only [mul_assoc]
    _ = x R a (-1) c ^ (m - i) *
          (a • (x R a (-1) c ^ (n - j + 1) * y R a (-1) c ^ (i - 1)) -
            x R a (-1) c ^ (n - j) * y R a (-1) c ^ i +
            c • (x R a (-1) c ^ (n - j - 1) * y R a (-1) c ^ (i + 1))) *
          y R a (-1) c ^ j := by rw [y_pow_mul_x_pow_of_odd hac hodd_x hodd_y]
    _ = a • ((x R a (-1) c ^ (m - i) * x R a (-1) c ^ (n - j + 1)) *
            (y R a (-1) c ^ (i - 1) * y R a (-1) c ^ j)) -
          (x R a (-1) c ^ (m - i) * x R a (-1) c ^ (n - j)) *
            (y R a (-1) c ^ i * y R a (-1) c ^ j) +
          c • ((x R a (-1) c ^ (m - i) * x R a (-1) c ^ (n - j - 1)) *
            (y R a (-1) c ^ (i + 1) * y R a (-1) c ^ j)) := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = a • (x R a (-1) c ^ (m + n - (i + j - 1)) * y R a (-1) c ^ (i + j - 1)) -
          x R a (-1) c ^ (m + n - (i + j)) * y R a (-1) c ^ (i + j) +
          c • (x R a (-1) c ^ (m + n - (i + j + 1)) * y R a (-1) c ^ (i + j + 1)) := by
        simp only [← pow_add, hx1, hx2, hx3, hy1, hy3]

/-- Product of two homogeneous polynomials in $Q(a, -1, c)$ when $1 - a c$ is invertible and the
degree $n$ of the right factor is even, decomposed into the four index-parity blocks
`(even, even)`, `(odd, odd)`, `(even, odd)`, and `(odd, even)`. -/
theorem mul_homogeneous_even_a_negOne_c (hac : IsUnit (1 - a * c)) (m : ℕ) {n : ℕ} (hn : Even n)
    (e l : ℕ → R) :
    (∑ i ∈ Finset.range (m + 1), e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i)) *
        (∑ j ∈ Finset.range (n + 1), l j • (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j)) =
      (∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i) * l (2 * j)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j)) * y R a (-1) c ^ (2 * i + 2 * j))) +
      (∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (n / 2),
        (e (2 * i + 1) * l (2 * j + 1)) •
          (a • (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 1)) *
              y R a (-1) c ^ (2 * i + 2 * j + 1)) -
            x R a (-1) c ^ (m + n - (2 * i + 2 * j + 2)) *
              y R a (-1) c ^ (2 * i + 2 * j + 2) +
            c • (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 3)) *
              y R a (-1) c ^ (2 * i + 2 * j + 3)))) +
      (∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (n / 2),
        (e (2 * i) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1))) +
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i + 1) * l (2 * j)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1)) := by
  obtain ⟨k, rfl⟩ := hn
  have hn1 : (k + k + 1) / 2 = k := by omega
  have hn2 : (k + k) / 2 = k := by omega
  rw [sum_range_succ_split_parity m, sum_range_succ_split_parity (k + k), hn1, hn2]
  simp only [add_mul, mul_add]
  have h_ee :
      (∑ i ∈ Finset.range (m / 2 + 1),
          e (2 * i) • (x R a (-1) c ^ (m - 2 * i) * y R a (-1) c ^ (2 * i))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j) • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (2 * j))) =
      ∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i) * l (2 * j)) •
          (x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j)) *
            y R a (-1) c ^ (2 * i + 2 * j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_le : 2 * j ≤ k + k := by have := Finset.mem_range.mp hj; omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inr ⟨i, two_mul i⟩)]
  have h_oo :
      (∑ i ∈ Finset.range ((m + 1) / 2),
          e (2 * i + 1) •
            (x R a (-1) c ^ (m - (2 * i + 1)) * y R a (-1) c ^ (2 * i + 1))) *
        (∑ j ∈ Finset.range k,
          l (2 * j + 1) •
            (x R a (-1) c ^ (k + k - (2 * j + 1)) * y R a (-1) c ^ (2 * j + 1))) =
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range k,
        (e (2 * i + 1) * l (2 * j + 1)) •
          (a • (x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j + 1)) *
              y R a (-1) c ^ (2 * i + 2 * j + 1)) -
            x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j + 2)) *
              y R a (-1) c ^ (2 * i + 2 * j + 2) +
            c • (x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j + 3)) *
              y R a (-1) c ^ (2 * i + 2 * j + 3))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i + 1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj_le : (2 * j + 1) + 1 ≤ k + k := by omega
    have hodd_x : Odd (k + k - (2 * j + 1)) := ⟨k - 1 - j, by omega⟩
    have hodd_y : Odd (2 * i + 1) := ⟨i, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_odd hi_le hj_le hac hodd_x hodd_y]
    have hs1 : (2 * i + 1) + (2 * j + 1) - 1 = 2 * i + 2 * j + 1 := by omega
    have hs2 : (2 * i + 1) + (2 * j + 1) = 2 * i + 2 * j + 2 := by omega
    have hs3 : (2 * i + 1) + (2 * j + 1) + 1 = 2 * i + 2 * j + 3 := by omega
    rw [hs1, hs3, hs2]
  have h_eo :
      (∑ i ∈ Finset.range (m / 2 + 1),
          e (2 * i) • (x R a (-1) c ^ (m - 2 * i) * y R a (-1) c ^ (2 * i))) *
        (∑ j ∈ Finset.range k,
          l (2 * j + 1) •
            (x R a (-1) c ^ (k + k - (2 * j + 1)) * y R a (-1) c ^ (2 * j + 1))) =
      ∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range k,
        (e (2 * i) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_le : 2 * j + 1 ≤ k + k := by have := Finset.mem_range.mp hj; omega
    have hs : 2 * i + (2 * j + 1) = 2 * i + 2 * j + 1 := by omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inr ⟨i, two_mul i⟩), hs]
  have h_oe :
      (∑ i ∈ Finset.range ((m + 1) / 2),
          e (2 * i + 1) •
            (x R a (-1) c ^ (m - (2 * i + 1)) * y R a (-1) c ^ (2 * i + 1))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j) • (x R a (-1) c ^ (k + k - 2 * j) * y R a (-1) c ^ (2 * j))) =
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i + 1) * l (2 * j)) •
          (x R a (-1) c ^ (m + (k + k) - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i + 1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_le : 2 * j ≤ k + k := by have := Finset.mem_range.mp hj; omega
    have heven_x : Even (k + k - 2 * j) := ⟨k - j, by omega⟩
    have hs : (2 * i + 1) + 2 * j = 2 * i + 2 * j + 1 := by omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inl heven_x), hs]
  rw [h_ee, h_oo, h_eo, h_oe]
  abel

/-- Product of two homogeneous polynomials in $Q(a, -1, c)$ when $1 - a c$ is invertible and the
degree $n$ of the right factor is odd, decomposed into the four index-parity blocks
`(even, even)`, `(odd, odd)`, `(even, odd)`, and `(odd, even)`. -/
theorem mul_homogeneous_odd_a_negOne_c (hac : IsUnit (1 - a * c)) (m : ℕ) {n : ℕ} (hn : Odd n)
    (e l : ℕ → R) :
    (∑ i ∈ Finset.range (m + 1), e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i)) *
        (∑ j ∈ Finset.range (n + 1), l j • (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j)) =
      (∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i) * l (2 * j)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j)) * y R a (-1) c ^ (2 * i + 2 * j))) +
      (∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i + 1) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 2)) *
            y R a (-1) c ^ (2 * i + 2 * j + 2))) +
      (∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1))) +
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (n / 2 + 1),
        (e (2 * i + 1) * l (2 * j)) •
          (a • (x R a (-1) c ^ (m + n - (2 * i + 2 * j)) * y R a (-1) c ^ (2 * i + 2 * j)) -
            x R a (-1) c ^ (m + n - (2 * i + 2 * j + 1)) *
              y R a (-1) c ^ (2 * i + 2 * j + 1) +
            c • (x R a (-1) c ^ (m + n - (2 * i + 2 * j + 2)) *
              y R a (-1) c ^ (2 * i + 2 * j + 2))) := by
  obtain ⟨k, rfl⟩ := hn
  have hn1 : (2 * k + 1) / 2 = k := by omega
  have hn2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [sum_range_succ_split_parity m, sum_range_succ_split_parity (2 * k + 1), hn1, hn2]
  simp only [add_mul, mul_add]
  have h_ee :
      (∑ i ∈ Finset.range (m / 2 + 1),
          e (2 * i) • (x R a (-1) c ^ (m - 2 * i) * y R a (-1) c ^ (2 * i))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j) • (x R a (-1) c ^ (2 * k + 1 - 2 * j) * y R a (-1) c ^ (2 * j))) =
      ∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i) * l (2 * j)) •
          (x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j)) *
            y R a (-1) c ^ (2 * i + 2 * j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_le : 2 * j ≤ 2 * k + 1 := by have := Finset.mem_range.mp hj; omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inr ⟨i, two_mul i⟩)]
  have h_oo :
      (∑ i ∈ Finset.range ((m + 1) / 2),
          e (2 * i + 1) •
            (x R a (-1) c ^ (m - (2 * i + 1)) * y R a (-1) c ^ (2 * i + 1))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j + 1) •
            (x R a (-1) c ^ (2 * k + 1 - (2 * j + 1)) * y R a (-1) c ^ (2 * j + 1))) =
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i + 1) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j + 2)) *
            y R a (-1) c ^ (2 * i + 2 * j + 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i + 1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    have hj_le : 2 * j + 1 ≤ 2 * k + 1 := by omega
    have heven_x : Even (2 * k + 1 - (2 * j + 1)) := ⟨k - j, by omega⟩
    have hs : (2 * i + 1) + (2 * j + 1) = 2 * i + 2 * j + 2 := by omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inl heven_x), hs]
  have h_eo :
      (∑ i ∈ Finset.range (m / 2 + 1),
          e (2 * i) • (x R a (-1) c ^ (m - 2 * i) * y R a (-1) c ^ (2 * i))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j + 1) •
            (x R a (-1) c ^ (2 * k + 1 - (2 * j + 1)) * y R a (-1) c ^ (2 * j + 1))) =
      ∑ i ∈ Finset.range (m / 2 + 1), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i) * l (2 * j + 1)) •
          (x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j + 1)) *
            y R a (-1) c ^ (2 * i + 2 * j + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_le : 2 * j + 1 ≤ 2 * k + 1 := by have := Finset.mem_range.mp hj; omega
    have hs : 2 * i + (2 * j + 1) = 2 * i + 2 * j + 1 := by omega
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_comm hi_le hj_le hac (Or.inr ⟨i, two_mul i⟩), hs]
  have h_oe :
      (∑ i ∈ Finset.range ((m + 1) / 2),
          e (2 * i + 1) •
            (x R a (-1) c ^ (m - (2 * i + 1)) * y R a (-1) c ^ (2 * i + 1))) *
        (∑ j ∈ Finset.range (k + 1),
          l (2 * j) • (x R a (-1) c ^ (2 * k + 1 - 2 * j) * y R a (-1) c ^ (2 * j))) =
      ∑ i ∈ Finset.range ((m + 1) / 2), ∑ j ∈ Finset.range (k + 1),
        (e (2 * i + 1) * l (2 * j)) •
          (a • (x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j)) *
              y R a (-1) c ^ (2 * i + 2 * j)) -
            x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j + 1)) *
              y R a (-1) c ^ (2 * i + 2 * j + 1) +
            c • (x R a (-1) c ^ (m + (2 * k + 1) - (2 * i + 2 * j + 2)) *
              y R a (-1) c ^ (2 * i + 2 * j + 2))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi_le : 2 * i + 1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    have hj_le : 2 * j + 1 ≤ 2 * k + 1 := by omega
    have hodd_x : Odd (2 * k + 1 - 2 * j) := ⟨k - j, by omega⟩
    have hodd_y : Odd (2 * i + 1) := ⟨i, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      monomial_mul_monomial_odd hi_le hj_le hac hodd_x hodd_y]
    have hs1 : (2 * i + 1) + 2 * j - 1 = 2 * i + 2 * j := by omega
    have hs2 : (2 * i + 1) + 2 * j = 2 * i + 2 * j + 1 := by omega
    have hs3 : (2 * i + 1) + 2 * j + 1 = 2 * i + 2 * j + 2 := by omega
    rw [hs1, hs3, hs2]
  rw [h_ee, h_oo, h_eo, h_oe]
  abel

end CaseANegOneC

/-! ### Case $Q(a, 0, 0)$ -/

section CaseAZeroZero

variable {R : Type*} [CommRing R]

private theorem y_mul_x_a_zero_zero (a : R) :
    y R a 0 0 * x R a 0 0 = a • x R a 0 0 ^ 2 := by
  simpa using y_mul_x R a 0 0

private theorem y_pow_mul_x_pow_a_zero_zero (a : R) (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    y R a 0 0 ^ i * x R a 0 0 ^ k = a ^ i • x R a 0 0 ^ (i + k) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    calc
      y R a 0 0 ^ (i + 1) * x R a 0 0 ^ (k' + 1)
        = y R a 0 0 * (y R a 0 0 ^ i * x R a 0 0 ^ (k' + 1)) := by
          rw [pow_succ', mul_assoc]
      _ = a ^ i • (y R a 0 0 * x R a 0 0 ^ (i + (k' + 1))) := by
          rw [ih, mul_smul_comm]
      _ = a ^ i • ((y R a 0 0 * x R a 0 0) * x R a 0 0 ^ (i + k')) := by
          have hexp : i + (k' + 1) = 1 + (i + k') := by omega
          rw [hexp, pow_add, pow_one, mul_assoc]
      _ = a ^ (i + 1) • x R a 0 0 ^ (i + 1 + (k' + 1)) := by
          have hexp : 2 + (i + k') = i + 1 + (k' + 1) := by omega
          rw [y_mul_x_a_zero_zero, smul_mul_assoc, smul_smul, ← pow_add, hexp, pow_succ]

/-- Product of a degree-$m$ PBW monomial $x^{m - i} y^i$ ($i \le m$) with a degree-$n$ homogeneous
polynomial in $Q(a, 0, 0)$, separating the $j < n$ terms (where $y^i x^{n - j} = a^i x^{i + n - j}$)
from the $j = n$ boundary term $l_n x^{m - i} y^{i + n}$. -/
theorem monomial_mul_homogeneous_a_zero_zero (a : R) {m i : ℕ} (hi : i ≤ m) (n : ℕ)
    (l : ℕ → R) :
    (x R a 0 0 ^ (m - i) * y R a 0 0 ^ i) *
        (∑ j ∈ Finset.range (n + 1), l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j)) =
      (∑ j ∈ Finset.range n, (l j * a ^ i) • (x R a 0 0 ^ (m + n - j) * y R a 0 0 ^ j)) +
        l n • (x R a 0 0 ^ (m - i) * y R a 0 0 ^ (i + n)) := by
  rw [Finset.sum_range_succ, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hk : 1 ≤ n - j := by omega
    have hexp : m - i + (i + (n - j)) = m + n - j := by omega
    calc
      (x R a 0 0 ^ (m - i) * y R a 0 0 ^ i) *
          (l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j))
        = l j • (x R a 0 0 ^ (m - i) * (y R a 0 0 ^ i * x R a 0 0 ^ (n - j)) *
            y R a 0 0 ^ j) := by simp only [mul_smul_comm, mul_assoc]
      _ = (l j * a ^ i) •
            ((x R a 0 0 ^ (m - i) * x R a 0 0 ^ (i + (n - j))) * y R a 0 0 ^ j) := by
          rw [y_pow_mul_x_pow_a_zero_zero a i hk, mul_smul_comm, smul_mul_assoc, smul_smul,
            mul_assoc]
      _ = (l j * a ^ i) • (x R a 0 0 ^ (m + n - j) * y R a 0 0 ^ j) := by
          rw [← pow_add, hexp]
  · rw [Nat.sub_self, pow_zero, one_mul, mul_smul_comm, mul_assoc, ← pow_add]

/-- Product of two homogeneous polynomials in $Q(a, 0, 0)$, separating the $j < n$ terms from the
$j = n$ boundary sum $\sum_{i = 0}^m e_i l_n x^{m - i} y^{i + n}$. -/
theorem mul_homogeneous_a_zero_zero (a : R) (m n : ℕ) (e l : ℕ → R) :
    (∑ i ∈ Finset.range (m + 1), e i • (x R a 0 0 ^ (m - i) * y R a 0 0 ^ i)) *
        (∑ j ∈ Finset.range (n + 1), l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j)) =
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range n,
        (e i * l j * a ^ i) • (x R a 0 0 ^ (m + n - j) * y R a 0 0 ^ j)) +
      ∑ i ∈ Finset.range (m + 1),
        (e i * l n) • (x R a 0 0 ^ (m - i) * y R a 0 0 ^ (i + n)) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [smul_mul_assoc, monomial_mul_homogeneous_a_zero_zero a hi_le n l, smul_add, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, mul_assoc]
  · rw [smul_smul]

/-- Left multiplication of a degree-$n$ homogeneous polynomial by $y^n$ in $Q(a, 0, 0)$,
separating the $j < n$ terms from the $j = n$ term $l_n y^{2 n}$. -/
theorem y_pow_mul_homogeneous_a_zero_zero (a : R) (n : ℕ) (l : ℕ → R) :
    y R a 0 0 ^ n * (∑ j ∈ Finset.range (n + 1), l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j)) =
      (∑ j ∈ Finset.range n, (l j * a ^ n) • (x R a 0 0 ^ (2 * n - j) * y R a 0 0 ^ j)) +
        l n • y R a 0 0 ^ (2 * n) := by
  have h := monomial_mul_homogeneous_a_zero_zero a (le_refl n) n l
  simpa only [Nat.sub_self, pow_zero, one_mul, two_mul] using h

end CaseAZeroZero

/-! ### Case $Q(0, b, 0)$ (quantum plane) -/

section CaseZeroBZero

variable {R : Type*} [CommRing R]

private theorem y_mul_x_zero_b_zero (b : R) :
    y R 0 b 0 * x R 0 b 0 = b • (x R 0 b 0 * y R 0 b 0) := by
  simpa using y_mul_x R 0 b 0

private theorem y_mul_x_pow_zero_b_zero (b : R) (k : ℕ) :
    y R 0 b 0 * x R 0 b 0 ^ k = b ^ k • (x R 0 b 0 ^ k * y R 0 b 0) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      y R 0 b 0 * x R 0 b 0 ^ (k + 1)
        = (y R 0 b 0 * x R 0 b 0) * x R 0 b 0 ^ k := by rw [pow_succ', ← mul_assoc]
      _ = b • (x R 0 b 0 * (y R 0 b 0 * x R 0 b 0 ^ k)) := by
          rw [y_mul_x_zero_b_zero, smul_mul_assoc, mul_assoc]
      _ = b ^ (k + 1) • (x R 0 b 0 ^ (k + 1) * y R 0 b 0) := by
          rw [ih, mul_smul_comm, smul_smul, ← pow_succ' b k, ← mul_assoc, ← pow_succ']

private theorem y_pow_mul_x_pow_zero_b_zero (b : R) (i k : ℕ) :
    y R 0 b 0 ^ i * x R 0 b 0 ^ k = b ^ (i * k) • (x R 0 b 0 ^ k * y R 0 b 0 ^ i) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    calc
      y R 0 b 0 ^ (i + 1) * x R 0 b 0 ^ k
        = y R 0 b 0 * (y R 0 b 0 ^ i * x R 0 b 0 ^ k) := by rw [pow_succ', mul_assoc]
      _ = b ^ (i * k) • ((y R 0 b 0 * x R 0 b 0 ^ k) * y R 0 b 0 ^ i) := by
          rw [ih, mul_smul_comm, mul_assoc]
      _ = b ^ ((i + 1) * k) • (x R 0 b 0 ^ k * y R 0 b 0 ^ (i + 1)) := by
          rw [y_mul_x_pow_zero_b_zero, smul_mul_assoc, smul_smul, ← pow_add, mul_assoc,
            ← pow_succ', add_mul, one_mul]

/-- Product of a degree-$m$ PBW monomial $x^{m - i} y^i$ ($i \le m$) with a degree-$n$ homogeneous
polynomial in the quantum plane $Q(0, b, 0)$. -/
theorem monomial_mul_homogeneous_zero_b_zero (b : R) {m i : ℕ} (hi : i ≤ m) (n : ℕ)
    (e : ℕ → R) :
    (x R 0 b 0 ^ (m - i) * y R 0 b 0 ^ i) *
        (∑ j ∈ Finset.range (n + 1), e j • (x R 0 b 0 ^ (n - j) * y R 0 b 0 ^ j)) =
      ∑ j ∈ Finset.range (n + 1),
        (e j * b ^ (i * (n - j))) • (x R 0 b 0 ^ (m + n - (i + j)) * y R 0 b 0 ^ (i + j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hexp : m - i + (n - j) = m + n - (i + j) := by omega
  calc
    (x R 0 b 0 ^ (m - i) * y R 0 b 0 ^ i) * (e j • (x R 0 b 0 ^ (n - j) * y R 0 b 0 ^ j))
      = e j • (x R 0 b 0 ^ (m - i) * (y R 0 b 0 ^ i * x R 0 b 0 ^ (n - j)) *
          y R 0 b 0 ^ j) := by simp only [mul_smul_comm, mul_assoc]
    _ = (e j * b ^ (i * (n - j))) •
          ((x R 0 b 0 ^ (m - i) * x R 0 b 0 ^ (n - j)) *
            (y R 0 b 0 ^ i * y R 0 b 0 ^ j)) := by
        rw [y_pow_mul_x_pow_zero_b_zero, mul_smul_comm, smul_mul_assoc, smul_smul]
        simp only [mul_assoc]
    _ = (e j * b ^ (i * (n - j))) •
          (x R 0 b 0 ^ (m + n - (i + j)) * y R 0 b 0 ^ (i + j)) := by
        rw [← pow_add, ← pow_add, hexp]

/-- Product of two homogeneous polynomials in the quantum plane $Q(0, b, 0)$, with scalar factor
$e_i l_j b^{i (n - j)}$ (note $i n - i j = i (n - j)$). -/
theorem mul_homogeneous_zero_b_zero (b : R) (m n : ℕ) (e l : ℕ → R) :
    (∑ i ∈ Finset.range (m + 1), e i • (x R 0 b 0 ^ (m - i) * y R 0 b 0 ^ i)) *
        (∑ j ∈ Finset.range (n + 1), l j • (x R 0 b 0 ^ (n - j) * y R 0 b 0 ^ j)) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
        (e i * l j * b ^ (i * (n - j))) •
          (x R 0 b 0 ^ (m + n - (i + j)) * y R 0 b 0 ^ (i + j)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [smul_mul_assoc, monomial_mul_homogeneous_zero_b_zero b hi_le n l, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_assoc]

end CaseZeroBZero

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
