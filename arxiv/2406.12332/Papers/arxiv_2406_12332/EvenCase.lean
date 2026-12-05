module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic
import Papers.arxiv_2406_12332.PrepIdentities

/-!
# Even-Order Root-of-Unity Sum Identity (`arXiv:2406.12332`, Section 4)

This module formalizes Section 4 (`\label{evencase}`, lines 289--370) of Tewodros Amdeberhan and
Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials* (`arXiv:2406.12332`),
proving the rational root-of-unity sum identity for a primitive $(6N)$-th root of unity $q$ ($n =
2N$, $N > 0$) purely algebraically over an arbitrary field `K` and specializing it to $\mathbb{C}$.

Every field possessing a primitive $(6N)$-th root of unity ($N > 0$) automatically has
characteristic distinct from $2$ and $3$, and reflection reindexing replaces complex conjugation so
every step holds without order or analytic assumptions.

## Main declarations

- `Papers.arxiv_2406_12332.pfd_two_div_one_sub_sq`,
  `Papers.arxiv_2406_12332.pfd_three_mul_div_one_sub_cube`,
  `Papers.arxiv_2406_12332.pfd_three_div_one_sub_cube`,
  `Papers.arxiv_2406_12332.pfd_six_mul_div_one_sub_pow_six`: partial
  fraction decompositions of $2 / (1 - x^2)$, $3x / (1 - x^3)$, $3 / (1 - x^3)$,
  and $6x / (1 - x^6)$ for $\omega$ satisfying $1 - \omega + \omega^2 = 0$.
- `Papers.arxiv_2406_12332.evenA1`, `Papers.arxiv_2406_12332.evenA2`,
  `Papers.arxiv_2406_12332.evenA3`, `Papers.arxiv_2406_12332.evenA4`,
  `Papers.arxiv_2406_12332.evenA5`, `Papers.arxiv_2406_12332.evenA6`,
  `Papers.arxiv_2406_12332.evenB1`, `Papers.arxiv_2406_12332.evenB2`,
  `Papers.arxiv_2406_12332.evenB3`, `Papers.arxiv_2406_12332.evenC1`,
  `Papers.arxiv_2406_12332.evenC2`: auxiliary partial-fraction sums
  $A_1, \dots, A_6$, $B_1, B_2, B_3$, and $C_1, C_2$, together with `_def` unfolding lemmas and
  `@[simp]` base-case evaluations (`evenA1_def`--`evenC2_def`, `evenA1_zero`--`evenC2_zero`,
  `evenA1_one`--`evenA6_one`).
- `Papers.arxiv_2406_12332.isPrimitiveRoot_six_mul_omega_props`: for a primitive $(6N)$-th root of
  unity $q$
  ($N > 0$) and $\omega = q^N$, proves $(2 : K) \ne 0$, $(3 : K) \ne 0$, $\omega^3 = -1$, and
  $1 - \omega + \omega^2 = 0$.
- `Papers.arxiv_2406_12332.even_six_mul_sum_pow_div_one_sub_pow_six`: Step `(i)` expansion of
  $6 \sum_{k=1}^{N-1} q^k / (1 - q^{6k})$ in terms of $A_1, \dots, A_6$.
- `Papers.arxiv_2406_12332.even_three_mul_sum_odd_pow_div_eq_evenB`,
  `Papers.arxiv_2406_12332.evenB2_eq_half_natCast`,
  `Papers.arxiv_2406_12332.evenB1_add_evenB3`,
  `Papers.arxiv_2406_12332.even_three_mul_sum_odd_pow_div_eq_sub_half`,
  `Papers.arxiv_2406_12332.evenB1_eq_evenA`: Step `(ii)` identities $3 \sum_{k=1}^N q^{2k-1} / (1
  - q^{6k-3}) =
  B_1 - \omega B_2 + \omega^2 B_3 = (2 - \omega)(B_1 - N/2)$, $B_2 = N/2$, $B_1 + B_3 = N$, and
  $B_1 = A_1 / 2 + A_2 - A_4 / 2 + \omega$.
- `Papers.arxiv_2406_12332.evenC1_add_evenC2_eq_evenA`,
  `Papers.arxiv_2406_12332.evenC1_add_natCast_sub_evenC2`,
  `Papers.arxiv_2406_12332.evenC2_eq_evenA`: Step `(iii)` identities expressing $C_1 + C_2$,
  $C_1 + N - C_2 = \frac{2N}{3}(1 - q^{2N})$, and $C_2$ in terms of $A_1, A_2, A_3, A_5$.
- `Papers.arxiv_2406_12332.evenA1_add_evenA6`, `Papers.arxiv_2406_12332.evenA2_add_evenA5`,
  `Papers.arxiv_2406_12332.evenA3_add_evenA4`:
  reflection symmetries $A_\ell + A_{7-\ell} = N - 1$ for $\ell = 1, 2, 3$.
- `Papers.arxiv_2406_12332.even_case_lemma_field`,
  `Papers.arxiv_2406_12332.even_case_lemma_complex`: main even-order sum
  identity over an arbitrary field and over $\mathbb{C}$.

## Source correspondence

- Setup $\omega = q^N$, $1 - \omega + \omega^2 = 0$, $\omega^3 = -1$
  (`main.tex:291`):
  `Papers.arxiv_2406_12332.isPrimitiveRoot_six_mul_omega_props`.
- Lemma 4.1, `\label{even}` (`main.tex:293--297`):
  `Papers.arxiv_2406_12332.even_case_lemma_field`,
  `Papers.arxiv_2406_12332.even_case_lemma_complex`.
- Auxiliary quantities $A_1, \dots, A_6$ (`main.tex:302--308`), $B_1, B_2, B_3$
  (`main.tex:329--331`), and $C_1, C_2$ (`main.tex:347--348`):
  `Papers.arxiv_2406_12332.evenA1`--`Papers.arxiv_2406_12332.evenA6`,
  `Papers.arxiv_2406_12332.evenB1`--`Papers.arxiv_2406_12332.evenB3`,
  `Papers.arxiv_2406_12332.evenC1`, `Papers.arxiv_2406_12332.evenC2`.
- Step `(i)` and `\label{pfd6}` (`main.tex:311--319`):
  `Papers.arxiv_2406_12332.pfd_six_mul_div_one_sub_pow_six`,
  `Papers.arxiv_2406_12332.even_six_mul_sum_pow_div_one_sub_pow_six`.
- Step `(ii)` and `\label{pfd3}` (`main.tex:321--343`):
  `Papers.arxiv_2406_12332.pfd_three_mul_div_one_sub_cube`,
  `Papers.arxiv_2406_12332.pfd_two_div_one_sub_sq`,
  `Papers.arxiv_2406_12332.even_three_mul_sum_odd_pow_div_eq_evenB`,
  `Papers.arxiv_2406_12332.evenB2_eq_half_natCast`,
  `Papers.arxiv_2406_12332.evenB1_add_evenB3`,
  `Papers.arxiv_2406_12332.even_three_mul_sum_odd_pow_div_eq_sub_half`,
  `Papers.arxiv_2406_12332.evenB1_eq_evenA`.
- Step `(iii)` (`main.tex:346--365`):
  `Papers.arxiv_2406_12332.pfd_three_div_one_sub_cube`,
  `Papers.arxiv_2406_12332.evenC1_add_evenC2_eq_evenA`,
  `Papers.arxiv_2406_12332.evenC1_add_natCast_sub_evenC2`,
  `Papers.arxiv_2406_12332.evenC2_eq_evenA`.
- Symmetry $A_\ell + A_{7-\ell} = N - 1$ (`main.tex:367--369`):
  `Papers.arxiv_2406_12332.evenA1_add_evenA6`, `Papers.arxiv_2406_12332.evenA2_add_evenA5`,
  `Papers.arxiv_2406_12332.evenA3_add_evenA4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

section PartialFractions

private lemma one_sub_cube_fac {R : Type*} [CommRing R] {ω : R} (hω : 1 - ω + ω ^ 2 = 0)
    (x : R) :
    (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) = 1 - x ^ 3 := by
  linear_combination (-x + x ^ 2 + (1 - x) * (-1 - ω) * x ^ 2) * hω

private lemma factors_ne_zero_of_one_sub_cube {K : Type*} [Field K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx : 1 - x ^ 3 ≠ 0) :
    1 - x ≠ 0 ∧ 1 - ω ^ 2 * x ≠ 0 ∧ 1 + ω * x ≠ 0 := by
  rw [← one_sub_cube_fac hω x] at hx
  have h12 : (1 - x) * (1 - ω ^ 2 * x) ≠ 0 := left_ne_zero_of_mul hx
  exact ⟨left_ne_zero_of_mul h12, right_ne_zero_of_mul h12, right_ne_zero_of_mul hx⟩

/-- Partial fraction decomposition $\frac{2}{1 - x^2} = \frac{1}{1 - x} + \frac{1}{1 + x}$ in any
field whenever $1 - x^2 \ne 0$. -/
theorem pfd_two_div_one_sub_sq {K : Type*} [Field K] {x : K} (hx : 1 - x ^ 2 ≠ 0) :
    2 / (1 - x ^ 2) = 1 / (1 - x) + 1 / (1 + x) := by
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have h1 : 1 - x ≠ 0 := left_ne_zero_of_mul (hfac ▸ hx)
  have h2 : 1 + x ≠ 0 := right_ne_zero_of_mul (hfac ▸ hx)
  rw [hfac]
  field_simp
  ring

/-- Partial fraction decomposition
$\frac{3x}{1 - x^3} = \frac{1}{1 - x} - \frac{\omega}{1 - \omega^2 x} +
\frac{\omega^2}{1 + \omega x}$ over any field whenever $1 - \omega + \omega^2 = 0$ and
$1 - x^3 \ne 0$. -/
theorem pfd_three_mul_div_one_sub_cube {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx : 1 - x ^ 3 ≠ 0) :
    3 * x / (1 - x ^ 3) =
      1 / (1 - x) - ω / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) := by
  obtain ⟨h1, h2, h3⟩ := factors_ne_zero_of_one_sub_cube hω hx
  rw [← one_sub_cube_fac hω x]
  have hprod : (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) h3
  have hnum :
      (1 - ω ^ 2 * x) * (1 + ω * x) - ω * (1 - x) * (1 + ω * x) +
          ω ^ 2 * (1 - x) * (1 - ω ^ 2 * x) = 3 * x := by
    linear_combination (1 + (-3 - ω - ω ^ 2) * x + ω ^ 2 * x ^ 2) * hω
  rw [div_eq_iff hprod, ← hnum, eq_comm, add_mul, sub_mul,
    show 1 / (1 - x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
      (1 - ω ^ 2 * x) * (1 + ω * x) by rw [one_div, mul_assoc, inv_mul_cancel_left₀ h1],
    show ω / (1 - ω ^ 2 * x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
      ω * (1 - x) * (1 + ω * x) by
      rw [div_eq_mul_inv, show (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) =
        (1 - ω ^ 2 * x) * ((1 - x) * (1 + ω * x)) by ring, mul_assoc,
        inv_mul_cancel_left₀ h2, ← mul_assoc],
    show ω ^ 2 / (1 + ω * x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
      ω ^ 2 * (1 - x) * (1 - ω ^ 2 * x) by
      rw [div_eq_mul_inv, show (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) =
        (1 + ω * x) * ((1 - x) * (1 - ω ^ 2 * x)) by ring, mul_assoc,
        inv_mul_cancel_left₀ h3, ← mul_assoc]]

/-- Partial fraction decomposition
$\frac{3}{1 - x^3} = \frac{1}{1 - x} + \frac{1}{1 - \omega^2 x} + \frac{1}{1 + \omega x}$
over any field whenever $1 - \omega + \omega^2 = 0$ and $1 - x^3 \ne 0$. -/
theorem pfd_three_div_one_sub_cube {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx : 1 - x ^ 3 ≠ 0) :
    3 / (1 - x ^ 3) =
      1 / (1 - x) + 1 / (1 - ω ^ 2 * x) + 1 / (1 + ω * x) := by
  obtain ⟨h1, h2, h3⟩ := factors_ne_zero_of_one_sub_cube hω hx
  rw [← one_sub_cube_fac hω x]
  have hprod : (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) h3
  have hnum :
      (1 - ω ^ 2 * x) * (1 + ω * x) + (1 - x) * (1 + ω * x) +
          (1 - x) * (1 - ω ^ 2 * x) = 3 := by
    linear_combination (-2 * x - ω * x ^ 2) * hω
  rw [div_eq_iff hprod, ← hnum]
  have hsub :
      1 / (1 - x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
        (1 - ω ^ 2 * x) * (1 + ω * x) := by
    rw [one_div, mul_assoc, inv_mul_cancel_left₀ h1]
  have hω2 :
      1 / (1 - ω ^ 2 * x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
        (1 - x) * (1 + ω * x) := by
    rw [one_div, show (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) =
      (1 - ω ^ 2 * x) * ((1 - x) * (1 + ω * x)) by ring, inv_mul_cancel_left₀ h2]
  have hω1 :
      1 / (1 + ω * x) * ((1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x)) =
        (1 - x) * (1 - ω ^ 2 * x) := by
    rw [one_div, show (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) =
      (1 + ω * x) * ((1 - x) * (1 - ω ^ 2 * x)) by ring, inv_mul_cancel_left₀ h3]
  rw [add_mul, add_mul, hsub, hω2, hω1]

/-- Partial fraction decomposition
$\frac{6x}{1 - x^6} = \frac{1}{1 - x} - \frac{\omega}{1 - \omega^2 x} +
\frac{\omega^2}{1 + \omega x} - \frac{1}{1 + x} + \frac{\omega}{1 + \omega^2 x} -
\frac{\omega^2}{1 - \omega x}$ over any field whenever $1 - \omega + \omega^2 = 0$ and
$1 - x^6 \ne 0$. -/
theorem pfd_six_mul_div_one_sub_pow_six {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx : 1 - x ^ 6 ≠ 0) :
    6 * x / (1 - x ^ 6) =
      1 / (1 - x) - ω / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) -
        1 / (1 + x) + ω / (1 + ω ^ 2 * x) - ω ^ 2 / (1 - ω * x) := by
  have hfac : 1 - x ^ 6 = (1 - x ^ 3) * (1 + x ^ 3) := by ring
  have hx_pos : 1 - x ^ 3 ≠ 0 := left_ne_zero_of_mul (hfac ▸ hx)
  have hx_neg : 1 - (-x) ^ 3 ≠ 0 := by
    have : 1 - (-x) ^ 3 = 1 + x ^ 3 := by ring
    rw [this]
    exact right_ne_zero_of_mul (hfac ▸ hx)
  have hsplit : 6 * x / (1 - x ^ 6) = 3 * x / (1 - x ^ 3) - 3 * (-x) / (1 - (-x) ^ 3) := by
    have h1p : 1 + x ^ 3 ≠ 0 := right_ne_zero_of_mul (hfac ▸ hx)
    have hneg_cube : 1 - (-x) ^ 3 = 1 + x ^ 3 := by ring
    rw [hfac, hneg_cube]
    field_simp
    ring
  rw [hsplit, pfd_three_mul_div_one_sub_cube hω hx_pos, pfd_three_mul_div_one_sub_cube hω hx_neg]
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

end PartialFractions

section AuxiliarySums

variable {K : Type*} [Field K]

/-- Auxiliary partial-fraction sum $A_1 = \sum_{k=1}^{N-1} \frac{1}{1 - q^k}$. -/
def evenA1 (N : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA1`. -/
lemma evenA1_def (N : ℕ) (q : K) :
    evenA1 N q = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k) := rfl

@[simp, grind =]
lemma evenA1_zero (q : K) : evenA1 0 q = 0 := by simp [evenA1_def]

@[simp, grind =]
lemma evenA1_one (q : K) : evenA1 1 q = 0 := by simp [evenA1_def]

/-- Auxiliary partial-fraction sum $A_2 = \sum_{k=1}^{N-1} \frac{1}{1 - \omega q^k}$. -/
def evenA2 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA2`. -/
lemma evenA2_def (N : ℕ) (q ω : K) :
    evenA2 N q ω = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k) := rfl

@[simp, grind =]
lemma evenA2_zero (q ω : K) : evenA2 0 q ω = 0 := by simp [evenA2_def]

@[simp, grind =]
lemma evenA2_one (q ω : K) : evenA2 1 q ω = 0 := by simp [evenA2_def]

/-- Auxiliary partial-fraction sum $A_3 = \sum_{k=1}^{N-1} \frac{1}{1 - \omega^2 q^k}$. -/
def evenA3 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA3`. -/
lemma evenA3_def (N : ℕ) (q ω : K) :
    evenA3 N q ω = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k) := rfl

@[simp, grind =]
lemma evenA3_zero (q ω : K) : evenA3 0 q ω = 0 := by simp [evenA3_def]

@[simp, grind =]
lemma evenA3_one (q ω : K) : evenA3 1 q ω = 0 := by simp [evenA3_def]

/-- Auxiliary partial-fraction sum $A_4 = \sum_{k=1}^{N-1} \frac{1}{1 + q^k}$. -/
def evenA4 (N : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA4`. -/
lemma evenA4_def (N : ℕ) (q : K) :
    evenA4 N q = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k) := rfl

@[simp, grind =]
lemma evenA4_zero (q : K) : evenA4 0 q = 0 := by simp [evenA4_def]

@[simp, grind =]
lemma evenA4_one (q : K) : evenA4 1 q = 0 := by simp [evenA4_def]

/-- Auxiliary partial-fraction sum $A_5 = \sum_{k=1}^{N-1} \frac{1}{1 + \omega q^k}$. -/
def evenA5 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA5`. -/
lemma evenA5_def (N : ℕ) (q ω : K) :
    evenA5 N q ω = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k) := rfl

@[simp, grind =]
lemma evenA5_zero (q ω : K) : evenA5 0 q ω = 0 := by simp [evenA5_def]

@[simp, grind =]
lemma evenA5_one (q ω : K) : evenA5 1 q ω = 0 := by simp [evenA5_def]

/-- Auxiliary partial-fraction sum $A_6 = \sum_{k=1}^{N-1} \frac{1}{1 + \omega^2 q^k}$. -/
def evenA6 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenA6`. -/
lemma evenA6_def (N : ℕ) (q ω : K) :
    evenA6 N q ω = ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k) := rfl

@[simp, grind =]
lemma evenA6_zero (q ω : K) : evenA6 0 q ω = 0 := by simp [evenA6_def]

@[simp, grind =]
lemma evenA6_one (q ω : K) : evenA6 1 q ω = 0 := by simp [evenA6_def]

/-- Auxiliary odd-exponent partial-fraction sum
$B_1 = \sum_{k=1}^N \frac{1}{1 - q^{2k-1}}$. -/
def evenB1 (N : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (2 * k - 1))

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenB1`. -/
lemma evenB1_def (N : ℕ) (q : K) :
    evenB1 N q = ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (2 * k - 1)) := rfl

@[simp, grind =]
lemma evenB1_zero (q : K) : evenB1 0 q = 0 := by simp [evenB1_def]

/-- Auxiliary odd-exponent partial-fraction sum
$B_2 = \sum_{k=1}^N \frac{1}{1 - \omega^2 q^{2k-1}}$. -/
def evenB2 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 - ω ^ 2 * q ^ (2 * k - 1))

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenB2`. -/
lemma evenB2_def (N : ℕ) (q ω : K) :
    evenB2 N q ω = ∑ k ∈ Finset.Icc 1 N, 1 / (1 - ω ^ 2 * q ^ (2 * k - 1)) := rfl

@[simp, grind =]
lemma evenB2_zero (q ω : K) : evenB2 0 q ω = 0 := by simp [evenB2_def]

/-- Auxiliary odd-exponent partial-fraction sum
$B_3 = \sum_{k=1}^N \frac{1}{1 + \omega q^{2k-1}}$. -/
def evenB3 (N : ℕ) (q ω : K) : K :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 + ω * q ^ (2 * k - 1))

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenB3`. -/
lemma evenB3_def (N : ℕ) (q ω : K) :
    evenB3 N q ω = ∑ k ∈ Finset.Icc 1 N, 1 / (1 + ω * q ^ (2 * k - 1)) := rfl

@[simp, grind =]
lemma evenB3_zero (q ω : K) : evenB3 0 q ω = 0 := by simp [evenB3_def]

/-- Auxiliary mod-$3$ partial-fraction sum $C_1 = \sum_{k=1}^N \frac{1}{1 - q^{3k-1}}$. -/
def evenC1 (N : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 1))

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenC1`. -/
lemma evenC1_def (N : ℕ) (q : K) :
    evenC1 N q = ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 1)) := rfl

@[simp, grind =]
lemma evenC1_zero (q : K) : evenC1 0 q = 0 := by simp [evenC1_def]

/-- Auxiliary mod-$3$ partial-fraction sum $C_2 = \sum_{k=1}^N \frac{1}{1 - q^{3k-2}}$. -/
def evenC2 (N : ℕ) (q : K) : K :=
  ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2))

/-- Explicit unfolding of `Papers.arxiv_2406_12332.evenC2`. -/
lemma evenC2_def (N : ℕ) (q : K) :
    evenC2 N q = ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) := rfl

@[simp, grind =]
lemma evenC2_zero (q : K) : evenC2 0 q = 0 := by simp [evenC2_def]

end AuxiliarySums

section EvenCaseSteps

private lemma sum_Icc_reflect {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ k ∈ Finset.Icc 1 m, f (m + 1 - k) := by
  refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ham⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
    omega
  · intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
    exact ⟨m + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    congr 1; omega

private lemma sum_Icc_append {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Icc a c, f k =
      (∑ k ∈ Finset.Icc a b, f k) + ∑ k ∈ Finset.Icc (b + 1) c, f k := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma sum_Icc_add_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a m : ℕ) :
    ∑ k ∈ Finset.Icc (a + 1) (a + m), f k = ∑ k ∈ Finset.Icc 1 m, f (a + k) := by
  refine Finset.sum_bij (fun k _ ↦ k - a) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro x hx y hy hxy
    rcases Finset.mem_Icc.mp hx with ⟨hx1, _⟩
    rcases Finset.mem_Icc.mp hy with ⟨hy1, _⟩
    omega
  · intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
    exact ⟨a + b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    congr 1; omega

private lemma sum_Icc_two_mul_sub_one_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 (2 * N - 1), f k =
      (∑ m ∈ Finset.Icc 1 (N - 1), f (2 * m)) + ∑ m ∈ Finset.Icc 1 N, f (2 * m - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    replace ih := ih (by omega : 0 < d + 1)
    have hL := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 2 + 1) f
    have hL' := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 1 + 1) f
    have hR1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ f (2 * m))
    have hR2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1) (fun m ↦ f (2 * m - 1))
    have hf1 : f (2 * d + 1 + 1) = f (2 * (d + 1)) := congr_arg f (by omega)
    have hf2 : f (2 * d + 2 + 1) = f (2 * (d + 1 + 1) - 1) := congr_arg f (by omega)
    have hd_eq : Nat.succ d = d + 1 := rfl
    rw [show 2 * (d + 1 + 1) - 1 = 2 * d + 2 + 1 by omega, hL, hL', hf1, hf2,
      show 2 * d + 1 = 2 * (d + 1) - 1 by omega, ih, hd_eq,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega, hR1, hR2]
    abel

private lemma sum_Icc_three_mul_sub_one_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 (3 * N - 1), f k =
      (∑ m ∈ Finset.Icc 1 (N - 1), f (3 * m)) +
        (∑ m ∈ Finset.Icc 1 N, f (3 * m - 1)) +
        ∑ m ∈ Finset.Icc 1 N, f (3 * m - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction d with
  | zero =>
    rw [show 3 * (0 + 1) - 1 = 2 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2) f]
    simp [add_comm]
  | succ d ih =>
    replace ih := ih (by omega : 0 < d + 1)
    have hL1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 4 + 1) f
    have hL2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 3 + 1) f
    have hL3 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 2 + 1) f
    have hR1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ f (3 * m))
    have hR2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1) (fun m ↦ f (3 * m - 1))
    have hR3 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1) (fun m ↦ f (3 * m - 2))
    have hf1 : f (3 * d + 2 + 1) = f (3 * (d + 1)) := congr_arg f (by omega)
    have hf2 : f (3 * d + 3 + 1) = f (3 * (d + 1 + 1) - 2) := congr_arg f (by omega)
    have hf3 : f (3 * d + 4 + 1) = f (3 * (d + 1 + 1) - 1) := congr_arg f (by omega)
    have hd_eq : Nat.succ d = d + 1 := rfl
    rw [show 3 * (d + 1 + 1) - 1 = 3 * d + 4 + 1 by omega, hL1, hL2, hL3, hf1, hf2, hf3,
      show 3 * d + 2 = 3 * (d + 1) - 1 by omega, ih, hd_eq,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega, hR1, hR2, hR3]
    abel

private lemma inv_one_sub_add_inv_one_sub_of_mul_eq_one {K : Type*} [Field K] {u v : K}
    (huv : u * v = 1) (hu : 1 - u ≠ 0) :
    1 / (1 - u) + 1 / (1 - v) = 1 := by
  have hv : 1 - v ≠ 0 := by
    intro h0
    have hv1 : v = 1 := (sub_eq_zero.mp h0).symm
    apply hu
    rw [sub_eq_zero]
    exact (by rw [hv1, mul_one] at huv; exact huv.symm)
  field_simp
  linear_combination -huv

private lemma inv_one_sub_add_inv_one_add_of_mul_eq_neg_one {K : Type*} [Field K] {u w : K}
    (huw : u * w = -1) (hu : 1 - u ≠ 0) :
    1 / (1 - u) + 1 / (1 + w) = 1 := by
  have hsub : 1 + w = 1 - (-w) := by ring
  rw [hsub]
  exact inv_one_sub_add_inv_one_sub_of_mul_eq_one (by linear_combination -huw) hu

private lemma sum_Icc_pair_eq_natCast {K : Type*} [Field K] (f g : ℕ → K) (m : ℕ)
    (hfg : ∀ k ∈ Finset.Icc 1 m, f k + g (m + 1 - k) = 1) :
    ∑ k ∈ Finset.Icc 1 m, f k + ∑ k ∈ Finset.Icc 1 m, g k = (m : K) := by
  rw [sum_Icc_reflect g m, ← Finset.sum_add_distrib, Finset.sum_congr rfl hfg]
  simp

private lemma one_sub_pow_ne_zero_of_lt {K : Type*} [Field K] {N : ℕ}
    {q : K} (hq : IsPrimitiveRoot q (3 * (2 * N))) {m : ℕ} (hm0 : 0 < m) (hm6 : m < 6 * N) :
    1 - q ^ m ≠ 0 :=
  sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hm0.ne' (by omega)).symm

/-- If $q$ is a primitive $(6N)$-th root of unity ($N > 0$) in a field `K` and $\omega = q^N$,
then $(2 : K) \ne 0$, $(3 : K) \ne 0$, $\omega^3 = -1$, and $1 - \omega + \omega^2 = 0$. -/
theorem isPrimitiveRoot_six_mul_omega_props {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    (2 : K) ≠ 0 ∧ (3 : K) ≠ 0 ∧ ω ^ 3 = -1 ∧ 1 - ω + ω ^ 2 = 0 := by
  dsimp only
  set ω : K := q ^ N
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  have hω3 : ω ^ 3 = -1 := by
    rw [show ω ^ 3 = q ^ (3 * N) by simp only [ω, ← pow_mul]; congr 1; ring, hq3N]
  have hω2_eq : ω ^ 2 = q ^ (2 * N) := by simp only [ω, ← pow_mul]; congr 1; ring
  have hq2N_sub : 1 - ω ^ 2 ≠ 0 := by
    rw [hω2_eq]
    exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega)
  have hω_add : 1 + ω ≠ 0 := by
    intro h0
    have hω_neg1 : ω = -1 := by linear_combination h0
    apply hq2N_sub
    rw [hω_neg1]
    ring
  have hcyclo : 1 - ω + ω ^ 2 = 0 := by
    have hprod : (1 + ω) * (1 - ω + ω ^ 2) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hprod).resolve_left hω_add
  have h2 : (2 : K) ≠ 0 := by
    intro h20
    have hneg1 : (-1 : K) = 1 := by linear_combination -h20
    exact hq.pow_ne_one_of_pos_of_lt (by omega : 3 * N ≠ 0) (by omega) (hq3N.trans hneg1)
  have h3 : (3 : K) ≠ 0 := by
    have h3_eq : (1 - ω ^ 2) * (1 + ω) = 3 := by linear_combination -(2 + ω) * hcyclo
    rw [← h3_eq]
    exact mul_ne_zero hq2N_sub hω_add
  exact ⟨h2, h3, hω3, hcyclo⟩

/-- Expansion of $6 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}}$ as
$A_1 - \omega^2 A_2 - \omega A_3 - A_4 + \omega^2 A_5 + \omega A_6$ whenever
$1 - \omega + \omega^2 = 0$ and $1 - q^{6k} \ne 0$ for $1 \le k \le N - 1$. -/
theorem even_six_mul_sum_pow_div_one_sub_pow_six {K : Type*} [Field K] (N : ℕ) {q ω : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hq : ∀ k ∈ Finset.Icc 1 (N - 1), 1 - q ^ (6 * k) ≠ 0) :
    6 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) =
      evenA1 N q - ω ^ 2 * evenA2 N q ω - ω * evenA3 N q ω -
        evenA4 N q + ω ^ 2 * evenA5 N q ω + ω * evenA6 N q ω := by
  rw [Finset.mul_sum, evenA1_def, evenA2_def, evenA3_def, evenA4_def, evenA5_def, evenA6_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : (q ^ k) ^ 6 = q ^ (6 * k) := by rw [← pow_mul, mul_comm]
  have hpfd := pfd_six_mul_div_one_sub_pow_six hω (by rw [hpow]; exact hq k hk)
  rw [hpow] at hpfd
  linear_combination hpfd

/-- Expansion $3 \sum_{k=1}^N \frac{q^{2k-1}}{1 - q^{6k-3}} = B_1 - \omega B_2 + \omega^2 B_3$
whenever $1 - \omega + \omega^2 = 0$ and $1 - q^{6k-3} \ne 0$ for $1 \le k \le N$. -/
theorem even_three_mul_sum_odd_pow_div_eq_evenB {K : Type*} [Field K] (N : ℕ) {q ω : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hq : ∀ k ∈ Finset.Icc 1 N, 1 - q ^ (6 * k - 3) ≠ 0) :
    3 * ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) =
      evenB1 N q - ω * evenB2 N q ω + ω ^ 2 * evenB3 N q ω := by
  rw [Finset.mul_sum, evenB1_def, evenB2_def, evenB3_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpow : (q ^ (2 * k - 1)) ^ 3 = q ^ (6 * k - 3) := by
    rw [← pow_mul]; congr 1; omega
  have hpfd := pfd_three_mul_div_one_sub_cube hω (by rw [hpow]; exact hq k hk)
  rw [hpow] at hpfd
  linear_combination hpfd

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$), the auxiliary sum $B_2$ at
$\omega = q^N$ equals $N / 2$. -/
theorem evenB2_eq_half_natCast {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenB2 N q (q ^ N) = (N : K) / 2 := by
  obtain ⟨h2, -, -, -⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  have hq6N : q ^ (6 * N) = 1 := by simpa [show 6 * N = 3 * (2 * N) by ring] using hq.pow_eq_one
  have hsum : evenB2 N q (q ^ N) + evenB2 N q (q ^ N) = (N : K) := by
    rw [evenB2_def]
    refine sum_Icc_pair_eq_natCast _ _ N fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hu_eq : (q ^ N) ^ 2 * q ^ (2 * k - 1) = q ^ (2 * N + 2 * k - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hv_eq : (q ^ N) ^ 2 * q ^ (2 * (N + 1 - k) - 1) = q ^ (4 * N + 1 - 2 * k) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hu_eq, hv_eq]
    refine inv_one_sub_add_inv_one_sub_of_mul_eq_one ?_
      (one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    rw [← pow_add, show (2 * N + 2 * k - 1) + (4 * N + 1 - 2 * k) = 6 * N by omega, hq6N]
  rw [eq_div_iff h2]
  linear_combination hsum

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$) and $\omega = q^N$, the auxiliary sums
satisfy $B_1 + B_3 = N$. -/
theorem evenB1_add_evenB3 {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenB1 N q + evenB3 N q (q ^ N) = (N : K) := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  rw [evenB1_def, evenB3_def]
  refine sum_Icc_pair_eq_natCast _ _ N fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  refine inv_one_sub_add_inv_one_add_of_mul_eq_neg_one ?_
    (one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
  have hexp : q ^ (2 * k - 1) * (q ^ N * q ^ (2 * (N + 1 - k) - 1)) = q ^ (3 * N) := by
    simp only [← pow_add]; congr 1; omega
  rw [hexp, hq3N]

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$) and $\omega = q^N$,
$3 \sum_{k=1}^N \frac{q^{2k-1}}{1 - q^{6k-3}} = (2 - \omega)(B_1 - N / 2)$. -/
theorem even_three_mul_sum_odd_pow_div_eq_sub_half {K : Type*} [Field K] {N : ℕ} (hN : 0 < N)
    {q : K} (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    3 * ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) =
      (2 - ω) * (evenB1 N q - (N : K) / 2) := by
  dsimp only
  obtain ⟨h2, -, -, hcyclo⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  have hden : ∀ k ∈ Finset.Icc 1 N, 1 - q ^ (6 * k - 3) ≠ 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega)
  rw [even_three_mul_sum_odd_pow_div_eq_evenB N hcyclo hden, evenB2_eq_half_natCast hN hq]
  have hB3 : evenB3 N q (q ^ N) = (N : K) - evenB1 N q := by
    linear_combination evenB1_add_evenB3 hN hq
  rw [hB3]
  generalize hω_gen : q ^ N = ω at hcyclo ⊢
  apply mul_left_cancel₀ h2
  have h1 : 2 * (evenB1 N q - ω * ((N : K) / 2) + ω ^ 2 * ((N : K) - evenB1 N q)) =
      2 * evenB1 N q - ω * (N : K) + 2 * ω ^ 2 * ((N : K) - evenB1 N q) := by
    field_simp [h2]
  have h2_eq : 2 * ((2 - ω) * (evenB1 N q - (N : K) / 2)) =
      (2 - ω) * (2 * evenB1 N q - (N : K)) := by
    field_simp [h2]
  rw [h1, h2_eq]
  linear_combination 2 * ((N : K) - evenB1 N q) * hcyclo

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$) and $\omega = q^N$,
$B_1 = \frac{A_1}{2} + A_2 - \frac{A_4}{2} + \omega$. -/
theorem evenB1_eq_evenA {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    evenB1 N q = evenA1 N q / 2 + evenA2 N q ω - evenA4 N q / 2 + ω := by
  dsimp only
  obtain ⟨h2, -, -, hcyclo⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  set ω : K := q ^ N
  have hsplit_eo := sum_Icc_two_mul_sub_one_split (fun k ↦ (1 : K) / (1 - q ^ k)) hN
  have hblock1 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := 1) (b := N - 1) (c := 2 * N - 1) (by omega) (by omega)
  have hNb : N - 1 + 1 = N := by omega
  rw [hNb] at hblock1
  have hblock2 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := N) (b := N) (c := 2 * N - 1) (by omega) (by omega)
  have hshift2 : ∑ k ∈ Finset.Icc (N + 1) (2 * N - 1), (1 : K) / (1 - q ^ k) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (N + k)) := by
    rw [show 2 * N - 1 = N + (N - 1) by omega, sum_Icc_add_shift]
  rw [Finset.Icc_self, Finset.sum_singleton, hshift2] at hblock2
  have hA2_eq : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (N + k)) = evenA2 N q ω := by
    rw [evenA2_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
  have heven_sum :
      2 * ∑ m ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (2 * m)) =
        evenA1 N q + evenA4 N q := by
    rw [Finset.mul_sum, evenA1_def, evenA4_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hsq : (q ^ m) ^ 2 = q ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hpfd := pfd_two_div_one_sub_sq (x := q ^ m)
      (by rw [hsq]; exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    rw [hsq] at hpfd
    linear_combination hpfd
  have h1ω_ne : 1 - ω ≠ 0 := one_sub_pow_ne_zero_of_lt hq hN (by omega)
  have h1ω_inv : (1 : K) / (1 - ω) = ω := by
    rw [div_eq_iff h1ω_ne]
    linear_combination hcyclo
  rw [hblock2, hA2_eq, ← evenA1_def N q, h1ω_inv] at hblock1
  rw [hblock1, ← evenB1_def N q] at hsplit_eo
  apply mul_left_cancel₀ h2
  have hrhs : 2 * (evenA1 N q / 2 + evenA2 N q ω - evenA4 N q / 2 + ω) =
      evenA1 N q + 2 * evenA2 N q ω - evenA4 N q + 2 * ω := by
    field_simp [h2]
  rw [hrhs]
  linear_combination -2 * hsplit_eo - heven_sum

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$) and $\omega = q^N$,
$C_1 + C_2 = \frac{2 A_1}{3} + A_2 + \frac{2 A_3}{3} - \frac{A_5}{3} + \frac{4\omega + 1}{3}$. -/
theorem evenC1_add_evenC2_eq_evenA {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    evenC1 N q + evenC2 N q =
      2 * evenA1 N q / 3 + evenA2 N q ω + 2 * evenA3 N q ω / 3 -
        evenA5 N q ω / 3 + (4 * ω + 1) / 3 := by
  dsimp only
  obtain ⟨-, h3, -, hcyclo⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  set ω : K := q ^ N
  have hsplit3 := sum_Icc_three_mul_sub_one_split (fun k ↦ (1 : K) / (1 - q ^ k)) hN
  have hb1 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := 1) (b := N - 1) (c := 3 * N - 1) (by omega) (by omega)
  rw [show N - 1 + 1 = N by omega] at hb1
  have hb2 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := N) (b := N) (c := 3 * N - 1) (by omega) (by omega)
  rw [Finset.Icc_self, Finset.sum_singleton] at hb2
  have hb3 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := N + 1) (b := 2 * N - 1) (c := 3 * N - 1) (by omega) (by omega)
  have hshift3 : ∑ k ∈ Finset.Icc (N + 1) (2 * N - 1), (1 : K) / (1 - q ^ k) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (N + k)) := by
    rw [show 2 * N - 1 = N + (N - 1) by omega, sum_Icc_add_shift]
  rw [show 2 * N - 1 + 1 = 2 * N by omega, hshift3] at hb3
  have hb4 := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ k))
    (a := 2 * N) (b := 2 * N) (c := 3 * N - 1) (by omega) (by omega)
  have hshift4 : ∑ k ∈ Finset.Icc (2 * N + 1) (3 * N - 1), (1 : K) / (1 - q ^ k) =
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (2 * N + k)) := by
    rw [show 3 * N - 1 = 2 * N + (N - 1) by omega, sum_Icc_add_shift]
  rw [Finset.Icc_self, Finset.sum_singleton, hshift4] at hb4
  have hA2_eq : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (N + k)) = evenA2 N q ω := by
    rw [evenA2_def]; refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]
  have hA3_eq : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (2 * N + k)) = evenA3 N q ω := by
    rw [evenA3_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, show q ^ (2 * N) = ω ^ 2 by simp only [ω, ← pow_mul]; congr 1; ring]
  have h3m_sum :
      3 * ∑ m ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ (3 * m)) =
        evenA1 N q + evenA3 N q ω + evenA5 N q ω := by
    rw [Finset.mul_sum, evenA1_def, evenA3_def, evenA5_def,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hcube : (q ^ m) ^ 3 = q ^ (3 * m) := by rw [← pow_mul, mul_comm]
    have hpfd := pfd_three_div_one_sub_cube hcyclo
      (x := q ^ m) (by rw [hcube]; exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    rw [hcube] at hpfd
    linear_combination hpfd
  have h1ω_ne : 1 - ω ≠ 0 := one_sub_pow_ne_zero_of_lt hq hN (by omega)
  have h1ω_inv : (1 : K) / (1 - ω) = ω := by
    rw [div_eq_iff h1ω_ne]; linear_combination hcyclo
  have h1q2N_ne : 1 - q ^ (2 * N) ≠ 0 := one_sub_pow_ne_zero_of_lt hq (by omega) (by omega)
  have h1q2N_inv : 3 * ((1 : K) / (1 - q ^ (2 * N))) = 1 + ω := by
    have hω2 : q ^ (2 * N) = ω ^ 2 := by simp only [ω, ← pow_mul]; congr 1; ring
    rw [mul_div_assoc', div_eq_iff h1q2N_ne, hω2]
    linear_combination (2 + ω) * hcyclo
  rw [hb4, hA3_eq] at hb3
  rw [hb3, hA2_eq] at hb2
  rw [hb2, ← evenA1_def N q, h1ω_inv] at hb1
  rw [hb1, ← evenC1_def N q, ← evenC2_def N q] at hsplit3
  apply mul_left_cancel₀ h3
  have hrhs :
      3 * (2 * evenA1 N q / 3 + evenA2 N q ω + 2 * evenA3 N q ω / 3 -
          evenA5 N q ω / 3 + (4 * ω + 1) / 3) =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (4 * ω + 1) := by
    field_simp [h3]
  rw [hrhs]
  linear_combination -3 * hsplit3 - h3m_sum + h1q2N_inv

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$),
$C_1 + N - C_2 = \frac{2N}{3}(1 - q^{2N})$. -/
theorem evenC1_add_natCast_sub_evenC2 {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenC1 N q + (N : K) - evenC2 N q = 2 * (N : K) / 3 * (1 - q ^ (2 * N)) := by
  obtain ⟨-, h3, -, -⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  have hq6N : q ^ (6 * N) = 1 := by simpa [show 6 * N = 3 * (2 * N) by ring] using hq.pow_eq_one
  have hexp := sum_inv_one_sub_pow_three_mul_sub_one h3 (by omega : 0 < 2 * N) hq
  have hexp' : ∑ k ∈ Finset.Icc 1 (2 * N), (1 : K) / (1 - q ^ (3 * k - 1)) =
      2 * (N : K) / 3 * (1 - q ^ (2 * N)) := by
    have := hexp.1.trans hexp.2
    simpa only [one_div, Nat.cast_mul, Nat.cast_ofNat] using this
  have hsplit := sum_Icc_append (fun k ↦ (1 : K) / (1 - q ^ (3 * k - 1)))
    (a := 1) (b := N) (c := 2 * N) (by omega) (by omega)
  have hshiftN : ∑ k ∈ Finset.Icc (N + 1) (2 * N), (1 : K) / (1 - q ^ (3 * k - 1)) =
      ∑ k ∈ Finset.Icc 1 N, (1 : K) / (1 - q ^ (3 * (N + k) - 1)) := by
    rw [show 2 * N = N + N by ring, sum_Icc_add_shift]
  rw [hshiftN, ← evenC1_def N q] at hsplit
  have hpair :
      evenC2 N q + ∑ k ∈ Finset.Icc 1 N, (1 : K) / (1 - q ^ (3 * (N + k) - 1)) = (N : K) := by
    rw [evenC2_def]
    refine sum_Icc_pair_eq_natCast _ _ N fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine inv_one_sub_add_inv_one_sub_of_mul_eq_one ?_
      (one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    rw [← pow_add, show (3 * k - 2) + (3 * (N + (N + 1 - k)) - 1) = 6 * N by omega, hq6N]
  linear_combination hexp' - hsplit - hpair

/-- For a primitive $(6N)$-th root of unity $q$ ($N > 0$) and $\omega = q^N$,
$C_2 = \frac{A_1}{3} + \frac{A_2}{2} + \frac{A_3}{3} - \frac{A_5}{6} + \frac{1 + 4\omega}{6} +
\frac{N(2\omega - 1)}{6}$. -/
theorem evenC2_eq_evenA {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    evenC2 N q =
      evenA1 N q / 3 + evenA2 N q ω / 2 + evenA3 N q ω / 3 -
        evenA5 N q ω / 6 + (1 + 4 * ω) / 6 + (N : K) * (2 * ω - 1) / 6 := by
  dsimp only
  obtain ⟨h2, h3, -, hcyclo⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have hsum := evenC1_add_evenC2_eq_evenA hN hq
  have hdiff := evenC1_add_natCast_sub_evenC2 hN hq
  dsimp only at hsum
  have hω2 : q ^ (2 * N) = (q ^ N) ^ 2 := by rw [← pow_mul]; congr 1; ring
  rw [hω2] at hdiff
  generalize hω_gen : q ^ N = ω at hcyclo hsum hdiff ⊢
  apply mul_left_cancel₀ h6
  have hrhs :
      6 * (evenA1 N q / 3 + evenA2 N q ω / 2 + evenA3 N q ω / 3 -
          evenA5 N q ω / 6 + (1 + 4 * ω) / 6 + (N : K) * (2 * ω - 1) / 6) =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (1 + 4 * ω) + (N : K) * (2 * ω - 1) := by
    have h6_eq : (6 : K) = 2 * 3 := by norm_num
    rw [h6_eq]
    field_simp [h2, h3]
  have hsum_clear :
      3 * (evenC1 N q + evenC2 N q) =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (4 * ω + 1) := by
    have : 3 * (2 * evenA1 N q / 3 + evenA2 N q ω + 2 * evenA3 N q ω / 3 -
          evenA5 N q ω / 3 + (4 * ω + 1) / 3) =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (4 * ω + 1) := by
      field_simp [h3]
    rw [← this, hsum]
  have hdiff_clear : 3 * (evenC1 N q + (N : K) - evenC2 N q) = 2 * (N : K) * (1 - ω ^ 2) := by
    have : 3 * (2 * (N : K) / 3 * (1 - ω ^ 2)) = 2 * (N : K) * (1 - ω ^ 2) := by
      field_simp [h3]
    rw [← this, hdiff]
  rw [hrhs]
  linear_combination hsum_clear - hdiff_clear + 2 * (N : K) * hcyclo

/-- Reflection symmetry $A_1 + A_6 = N - 1$ for a primitive $(6N)$-th root of unity $q$
($N > 0$). -/
theorem evenA1_add_evenA6 {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenA1 N q + evenA6 N q (q ^ N) = (N : K) - 1 := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  rw [evenA1_def, evenA6_def]
  have hpair : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ k) +
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 + (q ^ N) ^ 2 * q ^ k) = ((N - 1 : ℕ) : K) := by
    refine sum_Icc_pair_eq_natCast _ _ (N - 1) fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    refine inv_one_sub_add_inv_one_add_of_mul_eq_neg_one ?_
      (one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    have hexp : q ^ k * ((q ^ N) ^ 2 * q ^ (N - 1 + 1 - k)) = q ^ (3 * N) := by
      rw [← pow_mul]; simp only [← pow_add]; congr 1; omega
    rw [hexp, hq3N]
  rw [hpair, Nat.cast_sub hN, Nat.cast_one]

/-- Reflection symmetry $A_2 + A_5 = N - 1$ for a primitive $(6N)$-th root of unity $q$
($N > 0$). -/
theorem evenA2_add_evenA5 {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenA2 N q (q ^ N) + evenA5 N q (q ^ N) = (N : K) - 1 := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  rw [evenA2_def, evenA5_def]
  have hpair : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - q ^ N * q ^ k) +
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 + q ^ N * q ^ k) = ((N - 1 : ℕ) : K) := by
    refine sum_Icc_pair_eq_natCast _ _ (N - 1) fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hu_eq : q ^ N * q ^ k = q ^ (N + k) := (pow_add q N k).symm
    refine inv_one_sub_add_inv_one_add_of_mul_eq_neg_one ?_
      (by rw [hu_eq]; exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    have hexp : (q ^ N * q ^ k) * (q ^ N * q ^ (N - 1 + 1 - k)) = q ^ (3 * N) := by
      simp only [← pow_add]; congr 1; omega
    rw [hexp, hq3N]
  rw [hpair, Nat.cast_sub hN, Nat.cast_one]

/-- Reflection symmetry $A_3 + A_4 = N - 1$ for a primitive $(6N)$-th root of unity $q$
($N > 0$). -/
theorem evenA3_add_evenA4 {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    evenA3 N q (q ^ N) + evenA4 N q = (N : K) - 1 := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  rw [evenA3_def, evenA4_def]
  have hpair : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 - (q ^ N) ^ 2 * q ^ k) +
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : K) / (1 + q ^ k) = ((N - 1 : ℕ) : K) := by
    refine sum_Icc_pair_eq_natCast _ _ (N - 1) fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hu_eq : (q ^ N) ^ 2 * q ^ k = q ^ (2 * N + k) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    refine inv_one_sub_add_inv_one_add_of_mul_eq_neg_one ?_
      (by rw [hu_eq]; exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega))
    have hexp : ((q ^ N) ^ 2 * q ^ k) * q ^ (N - 1 + 1 - k) = q ^ (3 * N) := by
      rw [← pow_mul]; simp only [← pow_add]; congr 1; omega
    rw [hexp, hq3N]
  rw [hpair, Nat.cast_sub hN, Nat.cast_one]

/-- For any field `K`, positive integer $N$, and primitive $(6N)$-th root of unity $q \in K$,
setting $\omega = q^N$,
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^N \frac{q^{2k-1}}{1 - q^{6k-3}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k-2}} = -\frac{N}{3}(1 + \omega) + \frac{1}{3} - \frac{\omega}{6}$. -/
theorem even_case_lemma_field {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : K := q ^ N
    ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
        ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) -
        ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
      -(N : K) / 3 * (1 + ω) + 1 / 3 - ω / 6 := by
  dsimp only
  obtain ⟨h2, h3, -, hcyclo⟩ := isPrimitiveRoot_six_mul_omega_props hN hq
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have hden6 : ∀ k ∈ Finset.Icc 1 (N - 1), 1 - q ^ (6 * k) ≠ 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact one_sub_pow_ne_zero_of_lt hq (by omega) (by omega)
  have hstep1 := even_six_mul_sum_pow_div_one_sub_pow_six N hcyclo hden6
  have hstep2 := even_three_mul_sum_odd_pow_div_eq_sub_half hN hq
  have hB1 := evenB1_eq_evenA hN hq
  have hC2 := evenC2_eq_evenA hN hq
  have hsym1 := evenA1_add_evenA6 hN hq
  have hsym2 := evenA2_add_evenA5 hN hq
  have hsym3 := evenA3_add_evenA4 hN hq
  dsimp only at hstep2 hB1 hC2
  rw [← evenC2_def N q]
  generalize hS1 :
      (∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k))) = S1 at hstep1 ⊢
  generalize hS2 :
      (∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3))) = S2 at hstep2 ⊢
  generalize hω_gen : q ^ N = ω at hcyclo hstep1 hstep2 hB1 hC2 hsym1 hsym2 hsym3 ⊢
  apply mul_left_cancel₀ h6
  have hB1_clear : 2 * evenB1 N q = evenA1 N q + 2 * evenA2 N q ω - evenA4 N q + 2 * ω := by
    have : 2 * (evenA1 N q / 2 + evenA2 N q ω - evenA4 N q / 2 + ω) =
        evenA1 N q + 2 * evenA2 N q ω - evenA4 N q + 2 * ω := by
      field_simp [h2]
    rw [← this, hB1]
  have hstep2_clear : 6 * S2 = (2 - ω) * (2 * evenB1 N q - (N : K)) := by
    have : 2 * ((2 - ω) * (evenB1 N q - (N : K) / 2)) =
        (2 - ω) * (2 * evenB1 N q - (N : K)) := by
      field_simp [h2]
    rw [← this, ← hstep2]
    ring
  have hC2_clear :
      6 * evenC2 N q =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (1 + 4 * ω) + (N : K) * (2 * ω - 1) := by
    have : 6 * (evenA1 N q / 3 + evenA2 N q ω / 2 + evenA3 N q ω / 3 -
          evenA5 N q ω / 6 + (1 + 4 * ω) / 6 + (N : K) * (2 * ω - 1) / 6) =
        2 * evenA1 N q + 3 * evenA2 N q ω + 2 * evenA3 N q ω -
          evenA5 N q ω + (1 + 4 * ω) + (N : K) * (2 * ω - 1) := by
      have h6_eq : (6 : K) = 2 * 3 := by norm_num
      rw [h6_eq]
      field_simp [h2, h3]
    rw [← this, hC2]
  have hrhs_clear : 6 * (-(N : K) / 3 * (1 + ω) + 1 / 3 - ω / 6) =
      -2 * (N : K) * (1 + ω) + 2 - ω := by
    have h6_eq : (6 : K) = 2 * 3 := by norm_num
    rw [h6_eq]
    field_simp [h2, h3]
  rw [hrhs_clear]
  linear_combination
    ω ^ 2 * hstep1 + hstep2_clear + (2 - ω) * hB1_clear - hC2_clear -
      hsym1 + (1 - ω) * hsym2 - hsym3 +
      ((-ω - ω ^ 2) * (evenA2 N q ω - evenA5 N q ω) -
        (1 + ω) * (evenA3 N q ω - evenA6 N q ω) +
        evenA1 N q - evenA4 N q - 2) * hcyclo

/-- Specialization of `Papers.arxiv_2406_12332.even_case_lemma_field` to complex primitive
$(6N)$-th roots of
unity: for $N > 0$ and $\omega = q^N$,
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^N \frac{q^{2k-1}}{1 - q^{6k-3}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k-2}} = -\frac{N}{3}(1 + \omega) + \frac{1}{3} - \frac{\omega}{6}$. -/
theorem even_case_lemma_complex {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    let ω : ℂ := q ^ N
    ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
        ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) -
        ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
      -(N : ℂ) / 3 * (1 + ω) + 1 / 3 - ω / 6 :=
  even_case_lemma_field hN hq

end EvenCaseSteps

end Papers.arxiv_2406_12332
