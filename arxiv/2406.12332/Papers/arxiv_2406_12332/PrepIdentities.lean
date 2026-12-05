module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic

/-!
# Preparatory Root-of-Unity Sum Identities (`arXiv:2406.12332`, Section 3)

This module formalizes Section 3 (`\label{prepare}`, lines 197--286) of Tewodros Amdeberhan and
Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials* (`arXiv:2406.12332`),
developing the rational and cyclotomic sum identities that reduce the primitive $(3n)$-th
root-of-unity sum `\label{main3n}` to the even-order target `\label{even}` ($n = 2N$) and odd-order
target `\label{odd}` ($n = 2N - 1$).

## Main declarations

- `Papers.arxiv_2406_12332.mid_identity_field`: characteristic-free field version of the
  partial-fraction
  transformation (`\label{mid}` with $z = w^2$).
- `Papers.arxiv_2406_12332.mid_identity_complex`: complex fractional-power partial-fraction
  identity.
- `Papers.arxiv_2406_12332.sum_inv_one_sub_inv_mul_primitive_pow`: logarithmic-derivative sum over
  powers of a
  primitive $m$-th root of unity.
- `Papers.arxiv_2406_12332.sum_inv_one_sub_pow_three_mul_sub_one`: evaluation of
  $\sum_{k=1}^n (1 - q^{3k-1})^{-1}$ at a primitive $(3n)$-th root of unity.
- `Papers.arxiv_2406_12332.main3n_lhs_natPow_eq_cpow`: agreement of natural-number exponent
  division and complex
  fractional powers on the left-hand side of `\label{main3n}`.
- `Papers.arxiv_2406_12332.main3n_iff_main3n_new`: equivalence between `\label{main3n}` and
  `\label{main3n_new}`
  for a complex primitive $(3n)$-th root of unity.
- `Papers.arxiv_2406_12332.isPrimitiveRoot_pow_three_mul_eq_neg_one`: $q^{3N} = -1$ for a
  primitive $(6N)$-th
  root of unity $q$ over a field.
- `Papers.arxiv_2406_12332.main3n_new_even_iff`: equivalence between `\label{main3n_new}` at $n =
  2N$,
  reduction `(a)`, and `\label{even}` with $\omega = q^N$.
- `Papers.arxiv_2406_12332.main3n_new_odd_iff`: equivalence between `\label{main3n_new}` at $n =
  2N - 1$,
  reduction `(b)`, and `\label{odd}` with $\omega = -q^{2(2N-1)}$.

## Source correspondence

- `\label{main3n}` (`main.tex:201--205`) and `\label{main3n_new}`
  (`main.tex:263--267`): `Papers.arxiv_2406_12332.main3n_lhs_natPow_eq_cpow`,
  `Papers.arxiv_2406_12332.main3n_iff_main3n_new`.
- Lemma 3.1, `\label{mid}` (`main.tex:209--218`): `Papers.arxiv_2406_12332.mid_identity_field`,
  `Papers.arxiv_2406_12332.mid_identity_complex`.
- Lemma 3.2, `\label{extan}` (`main.tex:242--246`):
  `Papers.arxiv_2406_12332.sum_inv_one_sub_inv_mul_primitive_pow`.
- Equation `\label{explicit}` (`main.tex:255--258`):
  `Papers.arxiv_2406_12332.sum_inv_one_sub_pow_three_mul_sub_one`.
- Reduction `(a)` (`main.tex:272--277`, `\label{even}` at `main.tex:295`):
  `Papers.arxiv_2406_12332.isPrimitiveRoot_pow_three_mul_eq_neg_one`,
  `Papers.arxiv_2406_12332.main3n_new_even_iff`.
- Reduction `(b)` (`main.tex:280--284`, `\label{odd}` at `main.tex:381`):
  `Papers.arxiv_2406_12332.main3n_new_odd_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

section MidIdentity

private lemma sum_Icc_geom_pow {K : Type*} [Field K] {x : K} (hx : 1 - x ≠ 0) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, x ^ k = (x - x ^ (m + 1)) / (1 - x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    field_simp
    ring

private lemma sub_sq_ne_zero_of_factors {K : Type*} [Field K] {x : K}
    (h1 : 1 - x ≠ 0) (h2 : 1 + x ≠ 0) : 1 - x ^ 2 ≠ 0 := by
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [hfac]
  exact mul_ne_zero h1 h2

private lemma factors_ne_zero_of_sub_sq {K : Type*} [Field K] {x : K}
    (h : 1 - x ^ 2 ≠ 0) : 1 - x ≠ 0 ∧ 1 + x ≠ 0 := by
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [hfac] at h
  exact ⟨ left_ne_zero_of_mul h, right_ne_zero_of_mul h ⟩

private lemma mid_rhs_geom_shift {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) (w : K)
    {a b : K} (ha : a = w ^ (3 * m + 5)) (hb : b = w ^ (3 * (m + 1)))
    (ha1 : 1 - a ≠ 0) (ha2 : 1 + a ≠ 0)
    (hw2' : ∀ k ∈ Finset.Icc 1 m, 1 - w ^ (3 * k) ≠ 0 ∧ 1 + w ^ (3 * k) ≠ 0) :
    ((-1 : K) ^ (m + 1) / 2 *
          (∑ k ∈ Finset.Icc 1 m, w ^ (k * (3 * (m + 2) + 2)) / (1 + w ^ (3 * k)) +
            w ^ ((m + 1) * (3 * (m + 2) + 2)) / (1 + b)) =
        (-1 : K) ^ m / 2 *
            ∑ k ∈ Finset.Icc 1 m, w ^ (k * (3 * (m + 1) + 2)) / (1 + w ^ (3 * k)) +
          (-1 : K) ^ (m + 1) / 2 * ((a - a ^ (m + 1)) / (1 - a)) +
          (-1 : K) ^ (m + 1) / 2 * (a ^ (m + 1) * b / (1 + b))) ∧
      (1 / 2 *
          (∑ k ∈ Finset.Icc 1 m,
              (-1 : K) ^ k * w ^ (k * (3 * (m + 2) + 2)) / (1 - w ^ (3 * k)) +
            (-1 : K) ^ (m + 1) * w ^ ((m + 1) * (3 * (m + 2) + 2)) / (1 - b)) =
        1 / 2 *
            ∑ k ∈ Finset.Icc 1 m, (-1 : K) ^ k * w ^ (k * (3 * (m + 1) + 2)) / (1 - w ^ (3 * k)) -
          1 / 2 * ((-a - (-a) ^ (m + 1)) / (1 + a)) +
          1 / 2 * ((-1 : K) ^ (m + 1) * (a ^ (m + 1) * b) / (1 - b))) := by
  have hexp_top : w ^ ((m + 1) * (3 * (m + 2) + 2)) = a ^ (m + 1) * b := by
    simp only [ha, hb, ← pow_mul, ← pow_add]
    congr 1; ring
  have hgeom1 : ∑ k ∈ Finset.Icc 1 m, a ^ k = (a - a ^ (m + 1)) / (1 - a) :=
    sum_Icc_geom_pow ha1 m
  have hgeom2 : ∑ k ∈ Finset.Icc 1 m, (-a) ^ k = (-a - (-a) ^ (m + 1)) / (1 + a) := by
    simpa [sub_neg_eq_add] using
      sum_Icc_geom_pow (x := -a) (by simpa [sub_neg_eq_add] using ha2) m
  have hdiff1 :
      (-1 : K) ^ (m + 1) / 2 *
          ∑ k ∈ Finset.Icc 1 m, w ^ (k * (3 * (m + 2) + 2)) / (1 + w ^ (3 * k)) -
        (-1 : K) ^ m / 2 *
          ∑ k ∈ Finset.Icc 1 m, w ^ (k * (3 * (m + 1) + 2)) / (1 + w ^ (3 * k)) =
        (-1 : K) ^ (m + 1) / 2 * ∑ k ∈ Finset.Icc 1 m, a ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkp : 1 + w ^ (3 * k) ≠ 0 := (hw2' k hk).2
    have hexp1 : w ^ (k * (3 * (m + 1) + 2)) = a ^ k := by
      simp only [ha, ← pow_mul]; congr 1; ring
    have hexp2 : w ^ (k * (3 * (m + 2) + 2)) = a ^ k * w ^ (3 * k) := by
      rw [← hexp1, ← pow_add]; congr 1; ring
    have hsign : (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) := by rw [pow_succ]; ring
    rw [hexp1, hexp2, hsign]
    field_simp
    ring
  have hdiff2 :
      1 / 2 * ∑ k ∈ Finset.Icc 1 m,
          (-1 : K) ^ k * w ^ (k * (3 * (m + 2) + 2)) / (1 - w ^ (3 * k)) -
        1 / 2 * ∑ k ∈ Finset.Icc 1 m,
          (-1 : K) ^ k * w ^ (k * (3 * (m + 1) + 2)) / (1 - w ^ (3 * k)) =
        -(1 / 2) * ∑ k ∈ Finset.Icc 1 m, (-a) ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : 1 - w ^ (3 * k) ≠ 0 := (hw2' k hk).1
    have hexp1 : w ^ (k * (3 * (m + 1) + 2)) = a ^ k := by
      simp only [ha, ← pow_mul]; congr 1; ring
    have hexp2 : w ^ (k * (3 * (m + 2) + 2)) = a ^ k * w ^ (3 * k) := by
      rw [← hexp1, ← pow_add]; congr 1; ring
    rw [hexp1, hexp2, neg_pow a k]
    field_simp
    ring
  constructor
  · rw [mul_add, hexp_top, ← hgeom1]; linear_combination hdiff1
  · rw [mul_add, hexp_top, ← hgeom2]; linear_combination hdiff2

/-- Algebraic rational-function identity over an arbitrary field `K` of characteristic not `2`:
whenever $1 \mp w^{3k-1} \neq 0$ for $1 \le k \le n$ and $1 \mp w^{3k} \neq 0$ for
$1 \le k \le n - 1$, the alternating sum
$\sum_{k=1}^n \frac{(-1)^k w^{k(3k-1)}}{1 - w^{2(3k-1)}} +
\sum_{k=1}^{n-1} \frac{(-1)^k w^{k(3k+5)}}{1 - w^{6k}}$ transforms into linear partial-fraction
sums with common numerator exponent $k(3n+2)$. -/
theorem mid_identity_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) (w : K)
    (hw1 : ∀ k ∈ Finset.Icc 1 n, 1 - w ^ (3 * k - 1) ≠ 0 ∧ 1 + w ^ (3 * k - 1) ≠ 0)
    (hw2 : ∀ k ∈ Finset.Icc 1 (n - 1), 1 - w ^ (3 * k) ≠ 0 ∧ 1 + w ^ (3 * k) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * w ^ (k * (3 * k - 1)) / (1 - w ^ (2 * (3 * k - 1))) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : K) ^ k * w ^ (k * (3 * k + 5)) / (1 - w ^ (6 * k)) =
      (-1 : K) ^ (n - 1) / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1), w ^ (k * (3 * n + 2)) / (1 + w ^ (3 * k)) +
        1 / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (-1 : K) ^ k * w ^ (k * (3 * n + 2)) / (1 - w ^ (3 * k)) +
        ∑ k ∈ Finset.Icc 1 n, 1 / (1 - w ^ (2 * (3 * k - 1))) -
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), 1 / (1 - w ^ (2 * (3 * k - 2))) -
        (2 * (n : K) - 1 + (-1 : K) ^ n) / 4 := by
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by norm_num
    rw [h4eq]
    exact mul_ne_zero h2 h2
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      have hw1_one := hw1 1 (by simp)
      have hden1 : 1 - w ^ 2 ≠ 0 := hw1_one.1
      have hden2 : 1 - w ^ 4 ≠ 0 := by
        have hpow : w ^ 4 = (w ^ 2) ^ 2 := by ring
        rw [hpow]
        exact sub_sq_ne_zero_of_factors hw1_one.1 hw1_one.2
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Finset.Icc_self,
        Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_singleton, Finset.sum_empty,
        Nat.cast_one, pow_one, mul_zero, add_zero]
      have h4eq : 1 - w ^ (2 * (3 * 1 - 1)) = (1 - w ^ 2) * (1 + w ^ 2) := by ring
      have h2eq : 1 - w ^ (2 * (3 * 1 - 2)) = 1 - w ^ 2 := by ring
      have hw1p : 1 + w ^ 2 ≠ 0 := hw1_one.2
      rw [h4eq, h2eq]
      field_simp
      ring
    | succ m =>
      have hw1' : ∀ k ∈ Finset.Icc 1 (m + 1),
          1 - w ^ (3 * k - 1) ≠ 0 ∧ 1 + w ^ (3 * k - 1) ≠ 0 :=
        fun k hk ↦ hw1 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have hw2' : ∀ k ∈ Finset.Icc 1 m, 1 - w ^ (3 * k) ≠ 0 ∧ 1 + w ^ (3 * k) ≠ 0 :=
        fun k hk ↦ hw2 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)
      replace ih := ih hw1' hw2'
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hlhs_s1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)
        (fun k ↦ (-1 : K) ^ k * w ^ (k * (3 * k - 1)) / (1 - w ^ (2 * (3 * k - 1))))
      have hlhs_s2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        (fun k ↦ (-1 : K) ^ k * w ^ (k * (3 * k + 5)) / (1 - w ^ (6 * k)))
      have hrhs_s1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        (fun k ↦ w ^ (k * (3 * (m + 2) + 2)) / (1 + w ^ (3 * k)))
      have hrhs_s2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
        (fun k ↦ (-1 : K) ^ k * w ^ (k * (3 * (m + 2) + 2)) / (1 - w ^ (3 * k)))
      have hrhs_s3 := Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)
        (fun k ↦ (1 : K) / (1 - w ^ (2 * (3 * k - 1))))
      rw [hlhs_s1, hlhs_s2,
        show ∑ k ∈ Finset.Icc 1 (m + 1), (-1 : K) ^ k * w ^ (k * (3 * k - 1)) /
              (1 - w ^ (2 * (3 * k - 1))) +
            (-1 : K) ^ (m + 2) * w ^ ((m + 2) * (3 * (m + 2) - 1)) /
              (1 - w ^ (2 * (3 * (m + 2) - 1))) +
            (∑ k ∈ Finset.Icc 1 m, (-1 : K) ^ k * w ^ (k * (3 * k + 5)) / (1 - w ^ (6 * k)) +
              (-1 : K) ^ (m + 1) * w ^ ((m + 1) * (3 * (m + 1) + 5)) /
                (1 - w ^ (6 * (m + 1)))) =
          (∑ k ∈ Finset.Icc 1 (m + 1), (-1 : K) ^ k * w ^ (k * (3 * k - 1)) /
              (1 - w ^ (2 * (3 * k - 1))) +
            ∑ k ∈ Finset.Icc 1 m, (-1 : K) ^ k * w ^ (k * (3 * k + 5)) / (1 - w ^ (6 * k))) +
            (-1 : K) ^ (m + 2) * w ^ ((m + 2) * (3 * (m + 2) - 1)) /
              (1 - w ^ (2 * (3 * (m + 2) - 1))) +
            (-1 : K) ^ (m + 1) * w ^ ((m + 1) * (3 * (m + 1) + 5)) /
              (1 - w ^ (6 * (m + 1))) by ring, ih, hrhs_s1, hrhs_s2, hrhs_s3]
      set a : K := w ^ (3 * m + 5)
      set b : K := w ^ (3 * (m + 1))
      have ha_mem : m + 2 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have ha1 : 1 - a ≠ 0 := by
        have := (hw1 (m + 2) ha_mem).1
        simpa [a, show 3 * (m + 2) - 1 = 3 * m + 5 by omega] using this
      have ha2 : 1 + a ≠ 0 := by
        have := (hw1 (m + 2) ha_mem).2
        simpa [a, show 3 * (m + 2) - 1 = 3 * m + 5 by omega] using this
      have hb_mem : m + 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hb1 : 1 - b ≠ 0 := (hw2 (m + 1) hb_mem).1
      have hb2 : 1 + b ≠ 0 := (hw2 (m + 1) hb_mem).2
      obtain ⟨hS1new, hS2new⟩ := mid_rhs_geom_shift h2 m w (a := a) (b := b) rfl rfl ha1 ha2 hw2'
      set S1old : K := (-1 : K) ^ m / 2 *
        ∑ k ∈ Finset.Icc 1 m, w ^ (k * (3 * (m + 1) + 2)) / (1 + w ^ (3 * k))
      set S2old : K := 1 / 2 *
        ∑ k ∈ Finset.Icc 1 m, (-1 : K) ^ k * w ^ (k * (3 * (m + 1) + 2)) / (1 - w ^ (3 * k))
      set S3old : K := ∑ k ∈ Finset.Icc 1 (m + 1), 1 / (1 - w ^ (2 * (3 * k - 1)))
      rw [hS1new, hS2new]
      have hlhs1 : w ^ ((m + 2) * (3 * (m + 2) - 1)) = a ^ (m + 1) * a := by
        simp only [a, ← pow_mul, ← pow_add]
        congr 1
        rw [show 3 * (m + 2) - 1 = 3 * m + 5 by omega]
        ring
      have hlhs1_den : 1 - w ^ (2 * (3 * (m + 2) - 1)) = (1 - a) * (1 + a) := by
        have : w ^ (2 * (3 * (m + 2) - 1)) = a ^ 2 := by
          simp only [a, ← pow_mul]
          congr 1; omega
        rw [this]; ring
      have hlhs2 : w ^ ((m + 1) * (3 * (m + 1) + 5)) = a ^ (m + 1) * b := by
        simp only [a, b, ← pow_mul, ← pow_add]
        congr 1; ring
      have hlhs2_den : 1 - w ^ (6 * (m + 1)) = (1 - b) * (1 + b) := by
        have : w ^ (6 * (m + 1)) = b ^ 2 := by
          simp only [b, ← pow_mul]
          congr 1; ring
        rw [this]; ring
      rw [hlhs1, hlhs1_den, hlhs2, hlhs2_den]
      set u : K := a ^ (m + 1)
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hdiv1 : (r + r + 1 + 1) / 2 = r + 1 := by omega
        have hdiv2 : (r + r + 2 + 1) / 2 = r + 1 := by omega
        have hsign0 : (-1 : K) ^ (r + r) = 1 := Even.neg_one_pow ⟨r, rfl⟩
        have hsign1 : (-1 : K) ^ (r + r + 1) = -1 := by rw [pow_succ, hsign0]; ring
        have hsign2 : (-1 : K) ^ (r + r + 2) = 1 := by rw [pow_succ, hsign1]; ring
        have hnega : (-a) ^ (r + r + 1) = -u := by
          change (-a) ^ (r + r + 1) = -(a ^ (r + r + 1))
          rw [neg_pow, hsign1]; ring
        rw [hdiv1, hdiv2, hnega, hsign1, hsign2]
        push_cast
        field_simp
        ring
      · have hdiv1 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
        have hdiv2 : (2 * r + 1 + 2 + 1) / 2 = r + 2 := by omega
        have hsign0 : (-1 : K) ^ (2 * r + 1) = -1 := Odd.neg_one_pow ⟨r, rfl⟩
        have hsign1 : (-1 : K) ^ (2 * r + 1 + 1) = 1 := by rw [pow_succ, hsign0]; ring
        have hsign2 : (-1 : K) ^ (2 * r + 1 + 2) = -1 := by rw [pow_succ, hsign1]; ring
        have hnega : (-a) ^ (2 * r + 1 + 1) = u := by
          change (-a) ^ (2 * r + 1 + 1) = a ^ (2 * r + 1 + 1)
          rw [neg_pow, hsign1]; ring
        rw [hdiv1, hdiv2, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 2)]
        have hs4 : w ^ (2 * (3 * (r + 2) - 2)) = a := by
          simp only [a]
          congr 1; omega
        rw [hs4, hnega, hsign1, hsign2]
        push_cast
        field_simp
        ring

/-- Complex fractional-power partial-fraction identity: for any $n \in \mathbb{N}$ and
$z \in \mathbb{C}$ with $1 - z^{3k-1} \neq 0$ for $1 \le k \le n$ and $1 - z^{3k} \neq 0$ for
$1 \le k \le n - 1$, the sum of $(-1)^k z^{k(3k-1)/2} / (1 - z^{3k-1})$ and
$(-1)^k z^{k(3k+5)/2} / (1 - z^{3k})$ equals the half-integer power partial-fraction decomposition
on the right-hand side. -/
theorem mid_identity_complex (n : ℕ) (z : ℂ)
    (hz1 : ∀ k ∈ Finset.Icc 1 n, 1 - z ^ (3 * k - 1) ≠ 0)
    (hz2 : ∀ k ∈ Finset.Icc 1 (n - 1), 1 - z ^ (3 * k) ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * z ^ (((k * (3 * k - 1) : ℕ) : ℂ) / 2) / (1 - z ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * z ^ (((k * (3 * k + 5) : ℕ) : ℂ) / 2) / (1 - z ^ (3 * k)) =
      (-1 : ℂ) ^ (n - 1) / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            z ^ (((k * (3 * n + 2) : ℕ) : ℂ) / 2) / (1 + z ^ (((3 * k : ℕ) : ℂ) / 2)) +
        1 / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (-1 : ℂ) ^ k * z ^ (((k * (3 * n + 2) : ℕ) : ℂ) / 2) /
              (1 - z ^ (((3 * k : ℕ) : ℂ) / 2)) +
        ∑ k ∈ Finset.Icc 1 n, 1 / (1 - z ^ (3 * k - 1)) -
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), 1 / (1 - z ^ (3 * k - 2)) -
        (2 * (n : ℂ) - 1 + (-1 : ℂ) ^ n) / 4 := by
  let w : ℂ := z ^ ((2 : ℂ)⁻¹)
  have hw_sq : w ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
  have hw_even (r : ℕ) : w ^ (2 * r) = z ^ r := by rw [pow_mul, hw_sq]
  have hw_six (r : ℕ) : w ^ (6 * r) = z ^ (3 * r) := by
    rw [show 6 * r = 2 * (3 * r) by ring, hw_even]
  have hw_half (m : ℕ) : w ^ m = z ^ (((m : ℕ) : ℂ) / 2) := by
    rw [div_eq_mul_inv, Complex.cpow_nat_mul]
  have hw1 : ∀ k ∈ Finset.Icc 1 n, 1 - w ^ (3 * k - 1) ≠ 0 ∧ 1 + w ^ (3 * k - 1) ≠ 0 := by
    intro k hk
    apply factors_ne_zero_of_sub_sq
    rw [← pow_mul, mul_comm, hw_even]
    exact hz1 k hk
  have hw2 : ∀ k ∈ Finset.Icc 1 (n - 1), 1 - w ^ (3 * k) ≠ 0 ∧ 1 + w ^ (3 * k) ≠ 0 := by
    intro k hk
    apply factors_ne_zero_of_sub_sq
    rw [← pow_mul, show 3 * k * 2 = 6 * k by ring, hw_six]
    exact hz2 k hk
  have hmid := mid_identity_field (two_ne_zero : (2 : ℂ) ≠ 0) n w hw1 hw2
  simpa only [hw_even, hw_six, hw_half] using hmid

end MidIdentity

section PrimitiveRootSums

private lemma prod_X_sub_C_pow_Icc {K : Type*} [Field K] {α : K} {m : ℕ}
    (hm : 0 < m) (hα : IsPrimitiveRoot α m) :
    ∏ k ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (α ^ k)) = Polynomial.X ^ m - 1 := by
  classical
  have hrange :
      ∏ k ∈ Finset.Icc 1 m, (Polynomial.X - Polynomial.C (α ^ k)) =
        ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (α ^ k)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext k; simp [Finset.mem_Icc]; omega
    have hrng : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext k; simp [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hIcc, hrng, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
      hα.pow_eq_one, pow_zero]
  rw [hrange]
  set S : Finset K := (Finset.range m).image (α ^ ·)
  have hinj : Set.InjOn (α ^ ·) (Finset.range m) := hα.injOn_pow
  rw [← Finset.prod_image (f := fun x ↦ Polynomial.X - Polynomial.C x) hinj]
  have hdvd : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ∣ Polynomial.X ^ m - 1 := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro x _ y _ hxy
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr hxy).isUnit)
    · intro x hx
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hmonic1 : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun x _ ↦ Polynomial.monic_X_sub_C x
  have hmonic2 : (Polynomial.X ^ m - (1 : Polynomial K)).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : K) hm.ne'
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hdeg1 : (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun x _ ↦ Polynomial.monic_X_sub_C x]
    simp [hcard]
  have hdeg2 : (Polynomial.X ^ m - (1 : Polynomial K)).natDegree = m := by
    simpa using Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : K))
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonic1 hmonic2 hdvd
    (by rw [hdeg1, hdeg2])).symm

/-- If $\alpha$ is a primitive $m$-th root of unity in a field `K` ($m > 0$) and $z \in K$
satisfies $z^m \neq 1$, then $\sum_{k=1}^m (1 - z^{-1} \alpha^k)^{-1} = m / (1 - (z^{-1})^m)$. -/
theorem sum_inv_one_sub_inv_mul_primitive_pow {K : Type*} [Field K] {α z : K} {m : ℕ}
    (hm : 0 < m) (hα : IsPrimitiveRoot α m) (hzm : z ^ m ≠ 1) :
    ∑ k ∈ Finset.Icc 1 m, (1 - z⁻¹ * α ^ k)⁻¹ = (m : K) / (1 - z⁻¹ ^ m) := by
  by_cases hz : z = 0
  · subst hz
    simp [zero_pow hm.ne']
  have hprod := prod_X_sub_C_pow_Icc hm hα
  have hderiv := congr_arg (fun p ↦ Polynomial.evalRingHom z (Polynomial.derivative p)) hprod
  rw [Polynomial.derivative_prod_finset, map_sum] at hderiv
  simp only [Polynomial.coe_evalRingHom, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    Polynomial.eval_mul, Polynomial.eval_pow] at hderiv
  have heval_prod : ∏ k ∈ Finset.Icc 1 m, (z - α ^ k) = z ^ m - 1 := by
    have := congr_arg (Polynomial.eval z) hprod
    simpa [Polynomial.eval_prod] using this
  have hzk : ∀ k ∈ Finset.Icc 1 m, z - α ^ k ≠ 0 := by
    intro k _ hsub
    have hzeq : z = α ^ k := sub_eq_zero.mp hsub
    apply hzm
    rw [hzeq, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
  have hzm_sub : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hzm
  have hsum_erase :
      ∑ x ∈ Finset.Icc 1 m, ∏ y ∈ (Finset.Icc 1 m).erase x, (z - α ^ y) =
        ∑ k ∈ Finset.Icc 1 m, (z ^ m - 1) / (z - α ^ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmul := Finset.mul_prod_erase (Finset.Icc 1 m) (fun y ↦ z - α ^ y) hk
    rw [heval_prod] at hmul
    exact eq_div_of_mul_eq (hzk k hk) (by rw [mul_comm, hmul])
  rw [hsum_erase] at hderiv
  have hterm :
      ∑ k ∈ Finset.Icc 1 m, (1 - z⁻¹ * α ^ k)⁻¹ =
        (z / (z ^ m - 1)) * ∑ k ∈ Finset.Icc 1 m, (z ^ m - 1) / (z - α ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hzk' := hzk k hk
    have h1z : 1 - z⁻¹ * α ^ k ≠ 0 := by
      intro h0
      apply hzk'
      have hmul0 : z * (1 - z⁻¹ * α ^ k) = 0 := by rw [h0, mul_zero]
      field_simp [hz] at hmul0
      linear_combination hmul0
    field_simp
  rw [hterm, hderiv]
  have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz
  have h1zinv : 1 - z⁻¹ ^ m ≠ 0 := by
    rw [inv_pow]
    intro h0
    apply hzm_sub
    have hmul0 : z ^ m * (1 - (z ^ m)⁻¹) = 0 := by rw [h0, mul_zero]
    field_simp [hzm0] at hmul0
    exact hmul0
  have hzp : z * z ^ (m - 1) = z ^ m := by
    cases m with
    | zero => omega
    | succ d => simp [pow_succ']
  rw [inv_pow]
  field_simp [hzm0, hzm_sub]
  linear_combination (m : K) * hzp

/-- If $q$ is a primitive $(3n)$-th root of unity ($n > 0$) in a field `K` of characteristic not
$3$, then $\sum_{k=1}^n (1 - q^{3k-1})^{-1} = n / (1 - (q^{-1})^n) = \frac{n}{3} (1 - q^n)$. -/
theorem sum_inv_one_sub_pow_three_mul_sub_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {n : ℕ}
    (hn : 0 < n) {q : K} (hq : IsPrimitiveRoot q (3 * n)) :
    ∑ k ∈ Finset.Icc 1 n, (1 - q ^ (3 * k - 1))⁻¹ = (n : K) / (1 - q⁻¹ ^ n) ∧
      (n : K) / (1 - q⁻¹ ^ n) = (n : K) / 3 * (1 - q ^ n) := by
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hα : IsPrimitiveRoot (q ^ 3) n := by
    simpa [Nat.mul_div_cancel_left n (by omega : 0 < 3)] using
      hq.pow_of_dvd (by omega : 3 ≠ 0) (dvd_mul_right 3 n)
  have hqn1 : q ^ n ≠ 1 := hq.pow_ne_one_of_pos_of_lt hn.ne' (by omega)
  have hex := sum_inv_one_sub_inv_mul_primitive_pow hn hα hqn1
  have hfirst : ∑ k ∈ Finset.Icc 1 n, (1 - q ^ (3 * k - 1))⁻¹ = (n : K) / (1 - q⁻¹ ^ n) := by
    rw [← hex]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : q⁻¹ * (q ^ 3) ^ k = q ^ (3 * k - 1) := by
      calc
        q⁻¹ * (q ^ 3) ^ k = q⁻¹ * q ^ (3 * k) := by rw [← pow_mul]
        _ = q⁻¹ * q ^ ((3 * k - 1) + 1) := by congr 2; omega
        _ = q ^ (3 * k - 1) := by
          rw [pow_succ, mul_comm (q ^ (3 * k - 1)) q, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
    rw [hpow]
  refine ⟨hfirst, ?_⟩
  set u : K := q ^ n
  have hu3 : u ^ 3 = 1 := by
    simp only [u, ← pow_mul, mul_comm n 3, hq.pow_eq_one]
  have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hqn1
  have hcyclo : u ^ 2 + u + 1 = 0 := by
    have hfac : (u - 1) * (u ^ 2 + u + 1) = 0 := by linear_combination hu3
    exact (mul_eq_zero.mp hfac).resolve_left hu_sub
  have hu_inv : q⁻¹ ^ n = u ^ 2 := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    linear_combination hu3
  have hprod3 : (1 - q⁻¹ ^ n) * (1 - u) = 3 := by
    rw [hu_inv]
    linear_combination hu3 - hcyclo
  have hden : 1 - q⁻¹ ^ n ≠ 0 := fun h0 ↦ h3 (by rw [← hprod3, h0, zero_mul])
  rw [div_eq_iff hden,
    show (n : K) / 3 * (1 - u) * (1 - q⁻¹ ^ n) = (n : K) / 3 * ((1 - q⁻¹ ^ n) * (1 - u)) by ring,
    hprod3]
  field_simp [h3]

end PrimitiveRootSums

section Main3nReductions

/-- For every $n \in \mathbb{N}$ and $q \in \mathbb{C}$, the even integer numerators
$k(3k-1)$ and $k(3k+5)$ ensure that natural-number division $q^{\lfloor m/2 \rfloor}$ agrees term
by term with complex exponentiation $q^{m/2}$ on the left-hand side of the $(3n)$-sum. -/
theorem main3n_lhs_natPow_eq_cpow (n : ℕ) (q : ℂ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k - 1) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k + 5) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k)) := by
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heven : Even (k * (3 * k - 1)) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (3 * (r + r) - 1), by ring⟩
      · rw [show 3 * (2 * r + 1) - 1 = 6 * r + 2 by omega]
        exact ⟨(2 * r + 1) * (3 * r + 1), by ring⟩
    rcases heven with ⟨m, hm⟩
    rw [hm, show (m + m) / 2 = m by omega]
    have hcast : (((m + m : ℕ) : ℂ) / 2) = (m : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_natCast]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heven : Even (k * (3 * k + 5)) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (3 * (r + r) + 5), by ring⟩
      · exact ⟨(2 * r + 1) * (3 * r + 4), by ring⟩
    rcases heven with ⟨m, hm⟩
    rw [hm, show (m + m) / 2 = m by omega]
    have hcast : (((m + m : ℕ) : ℂ) / 2) = (m : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_natCast]

/-- For $n > 0$ and a complex primitive $(3n)$-th root of unity $q$, the root-of-unity sum
identity with alternating quadratic exponents is equivalent to the transformed partial-fraction
identity obtained via `mid_identity_complex` and `sum_inv_one_sub_pow_three_mul_sub_one`. -/
theorem main3n_iff_main3n_new {n : ℕ} (hn : 0 < n) {q : ℂ} (hq : IsPrimitiveRoot q (3 * n)) :
    (∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k - 1) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k + 5) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k)) =
      1 / 3 + (3 * (n : ℂ) + 1) / 6 * q ^ (2 * n)) ↔
    ((-1 : ℂ) ^ (n - 1) / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            q ^ (((k * (3 * n + 2) : ℕ) : ℂ) / 2) / (1 + q ^ (((3 * k : ℕ) : ℂ) / 2)) +
        1 / 2 *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (-1 : ℂ) ^ k * q ^ (((k * (3 * n + 2) : ℕ) : ℂ) / 2) /
              (1 - q ^ (((3 * k : ℕ) : ℂ) / 2)) +
        (n : ℂ) / 3 * (1 - q ^ n) -
        ∑ k ∈ Finset.Icc 1 ((n + 1) / 2), 1 / (1 - q ^ (3 * k - 2)) -
        (2 * (n : ℂ) - 1 + (-1 : ℂ) ^ n) / 4 =
      1 / 3 + (3 * (n : ℂ) + 1) / 6 * q ^ (2 * n)) := by
  have hz1 : ∀ k ∈ Finset.Icc 1 n, 1 - q ^ (3 * k - 1) ≠ 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hz2 : ∀ k ∈ Finset.Icc 1 (n - 1), 1 - q ^ (3 * k) ≠ 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hmid := mid_identity_complex n q hz1 hz2
  have hexp := sum_inv_one_sub_pow_three_mul_sub_one (by norm_num : (3 : ℂ) ≠ 0) hn hq
  have hexp' : ∑ k ∈ Finset.Icc 1 n, 1 / (1 - q ^ (3 * k - 1)) = (n : ℂ) / 3 * (1 - q ^ n) := by
    simpa only [one_div] using hexp.1.trans hexp.2
  rw [hmid, hexp']

/-- If $q$ is a primitive $(6N)$-th root of unity ($N > 0$) in a field `K`, then $q^{3N} = -1$. -/
theorem isPrimitiveRoot_pow_three_mul_eq_neg_one {K : Type*} [Field K] {N : ℕ} (hN : 0 < N)
    {q : K} (hq : IsPrimitiveRoot q (3 * (2 * N))) : q ^ (3 * N) = -1 := by
  have hprim2 : IsPrimitiveRoot (q ^ (3 * N)) 2 := by
    have := hq.pow_of_dvd (by omega : 3 * N ≠ 0) ⟨2, by ring⟩
    have hdiv : 3 * (2 * N) / (3 * N) = 2 := by
      rw [show 3 * (2 * N) = 2 * (3 * N) by ring]
      exact Nat.mul_div_cancel 2 (by omega)
    rwa [hdiv] at this
  exact hprim2.eq_neg_one_of_two_right

private lemma sum_Icc_two_mul_sub_one_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 (2 * N - 1), f k =
      (∑ m ∈ Finset.Icc 1 (N - 1), f (2 * m)) + ∑ m ∈ Finset.Icc 1 N, f (2 * m - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : 0 < d + 1 := by omega
    replace ih := ih hd1
    have hL := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 2 + 1) f
    have hL' := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 1 + 1) f
    have hR1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ f (2 * m))
    have hR2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1) (fun m ↦ f (2 * m - 1))
    have hf1 : f (2 * d + 1 + 1) = f (2 * (d + 1)) := congr_arg f (by omega)
    have hf2 : f (2 * d + 2 + 1) = f (2 * (d + 1 + 1) - 1) := congr_arg f (by omega)
    have hd_eq : Nat.succ d = d + 1 := rfl
    rw [show 2 * (d + 1 + 1) - 1 = 2 * d + 2 + 1 by omega, hL, hL', hf1, hf2,
      show 2 * d + 1 = 2 * (d + 1) - 1 by omega, ih, hd_eq,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega,
      hR1, hR2]
    abel

private lemma sum_Icc_two_mul_sub_two_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 (2 * N - 1 - 1), f k =
      (∑ m ∈ Finset.Icc 1 (N - 1), f (2 * m)) + ∑ m ∈ Finset.Icc 1 (N - 1), f (2 * m - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    have hd1 : 0 < d + 1 := by omega
    replace ih := ih hd1
    have hL := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 1 + 1) f
    have hL' := Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * d + 1) f
    have hR1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ f (2 * m))
    have hR2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun m ↦ f (2 * m - 1))
    have hf1 : f (2 * d + 1) = f (2 * (d + 1) - 1) := congr_arg f (by omega)
    have hf2 : f (2 * d + 1 + 1) = f (2 * (d + 1)) := congr_arg f (by omega)
    have hd_eq : Nat.succ d = d + 1 := rfl
    rw [show 2 * (d + 1 + 1) - 1 - 1 = 2 * d + 1 + 1 by omega, hL, hL', hf1, hf2,
      show 2 * d = 2 * (d + 1) - 1 - 1 by omega, ih, hd_eq,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega,
      hR1, hR2]
    abel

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

private lemma even_half_pow_sum_eq {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    (-1 : ℂ) ^ (2 * N - 1) / 2 *
        ∑ k ∈ Finset.Icc 1 (2 * N - 1),
          q ^ (((k * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
            (1 + q ^ (((3 * k : ℕ) : ℂ) / 2)) +
      1 / 2 *
        ∑ k ∈ Finset.Icc 1 (2 * N - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
            (1 - q ^ (((3 * k : ℕ) : ℂ) / 2)) =
    q ^ (2 * N) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
      ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  have hq6N : q ^ (6 * N) = 1 := by simpa [show 6 * N = 3 * (2 * N) by ring] using hq.pow_eq_one
  let w : ℂ := q ^ ((2 : ℂ)⁻¹)
  have hw_sq : w ^ 2 = q := Complex.cpow_ofNat_inv_pow q 2
  have hw_even (r : ℕ) : w ^ (2 * r) = q ^ r := by rw [pow_mul, hw_sq]
  have hw_half (m : ℕ) : q ^ (((m : ℕ) : ℂ) / 2) = w ^ m := by
    rw [div_eq_mul_inv, Complex.cpow_nat_mul]
  have hsign2N1 : (-1 : ℂ) ^ (2 * N - 1) = -1 := Odd.neg_one_pow ⟨N - 1, by omega⟩
  rw [hsign2N1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [sum_Icc_two_mul_sub_one_split _ hN]
  congr 1
  · have hev :
        (∑ m ∈ Finset.Icc 1 (N - 1),
          (-1 / 2 * (q ^ (((2 * m * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
                (1 + q ^ (((3 * (2 * m) : ℕ) : ℂ) / 2))) +
            1 / 2 * ((-1 : ℂ) ^ (2 * m) *
                q ^ (((2 * m * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
              (1 - q ^ (((3 * (2 * m) : ℕ) : ℂ) / 2))))) =
        ∑ m ∈ Finset.Icc 1 (N - 1), q ^ (5 * m) / (1 - q ^ (6 * m)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
      rw [hw_half, hw_half,
        show 2 * m * (3 * (2 * N) + 2) = 2 * (m * (6 * N) + 2 * m) by ring, hw_even,
        show 3 * (2 * m) = 2 * (3 * m) by ring, hw_even,
        pow_add, pow_mul', hq6N, one_pow, one_mul,
        Even.neg_one_pow ⟨m, by ring⟩, one_mul]
      have hden6 : 1 - q ^ (6 * m) ≠ 0 :=
        sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      have hfac : 1 - q ^ (6 * m) = (1 - q ^ (3 * m)) * (1 + q ^ (3 * m)) := by
        rw [show 6 * m = 3 * m * 2 by ring, pow_mul]; ring
      have hd1 : 1 - q ^ (3 * m) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hden6)
      have hd2 : 1 + q ^ (3 * m) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hden6)
      rw [hfac]
      field_simp
      have hp5 : q ^ (2 * m) * q ^ (3 * m) = q ^ (5 * m) := by
        rw [← pow_add]; congr 1; ring
      linear_combination hp5
    rw [hev, sum_Icc_reflect _ (N - 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hsub : N - 1 + 1 - k = N - k := by omega
    rw [hsub]
    have hden_k : 1 - q ^ (6 * k) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hden_Nk : 1 - q ^ (6 * (N - k)) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hq6_compl : q ^ (6 * (N - k)) * q ^ (6 * k) = 1 := by
      rw [← pow_add, show 6 * (N - k) + 6 * k = 6 * N by omega, hq6N]
    have hq5_compl : q ^ (5 * (N - k)) * q ^ (6 * k) = -(q ^ (2 * N) * q ^ k) := by
      have : q ^ (5 * (N - k)) * q ^ (6 * k) = q ^ (3 * N) * (q ^ (2 * N) * q ^ k) := by
        simp only [← pow_add]
        congr 1; omega
      rw [this, hq3N, neg_one_mul]
    rw [← mul_div_assoc, div_eq_div_iff hden_Nk hden_k]
    set P : ℂ := q ^ (5 * (N - k))
    set Q : ℂ := q ^ (6 * (N - k))
    calc
      P * (1 - q ^ (6 * k))
        = P * 1 - P * q ^ (6 * k) := by ring
      _ = P * (Q * q ^ (6 * k)) - (-(q ^ (2 * N) * q ^ k)) := by rw [← hq6_compl, hq5_compl]
      _ = (P * q ^ (6 * k)) * Q + q ^ (2 * N) * q ^ k := by ring
      _ = (-(q ^ (2 * N) * q ^ k)) * Q + q ^ (2 * N) * q ^ k := by rw [hq5_compl]
      _ = q ^ (2 * N) * q ^ k * (1 - Q) := by ring
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [hw_half, hw_half]
    have hnum_even :
        (2 * m - 1) * (3 * (2 * N) + 2) = 2 * ((2 * m - 1) * (3 * N) + (2 * m - 1)) := by
      ring
    rw [hnum_even, hw_even]
    have hsign_m : (-1 : ℂ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
    have hq_odd : q ^ ((2 * m - 1) * (3 * N) + (2 * m - 1)) = -q ^ (2 * m - 1) := by
      rw [pow_add, pow_mul', hq3N, hsign_m, neg_one_mul]
    rw [hq_odd, hsign_m]
    have hden : 1 - q ^ (6 * m - 3) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hfac : 1 - q ^ (6 * m - 3) =
        (1 - w ^ (3 * (2 * m - 1))) * (1 + w ^ (3 * (2 * m - 1))) := by
      have : q ^ (6 * m - 3) = (w ^ (3 * (2 * m - 1))) ^ 2 := by
        rw [← pow_mul, mul_comm _ 2, hw_even]
        congr 1; omega
      rw [this]; ring
    have hd1 : 1 - w ^ (3 * (2 * m - 1)) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hden)
    have hd2 : 1 + w ^ (3 * (2 * m - 1)) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hden)
    rw [hfac]
    field_simp
    ring

/-- Even-order reduction ($n = 2N$, $N > 0$): for a complex primitive $(6N)$-th root of unity $q$,
the transformed $(3n)$-sum identity at $n = 2N$ is equivalent to the rational $q$-power identity
`(a)` and, setting $\omega = q^N$, to the target identity
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^N \frac{q^{2k-1}}{1 - q^{6k-3}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k-2}} = -\frac{N}{3}(1 + \omega) + \frac{1}{3} - \frac{\omega}{6}$. -/
theorem main3n_new_even_iff {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N))) :
    (((-1 : ℂ) ^ (2 * N - 1) / 2 *
            ∑ k ∈ Finset.Icc 1 (2 * N - 1),
              q ^ (((k * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
                (1 + q ^ (((3 * k : ℕ) : ℂ) / 2)) +
          1 / 2 *
            ∑ k ∈ Finset.Icc 1 (2 * N - 1),
              (-1 : ℂ) ^ k * q ^ (((k * (3 * (2 * N) + 2) : ℕ) : ℂ) / 2) /
                (1 - q ^ (((3 * k : ℕ) : ℂ) / 2)) +
          ((2 * N : ℕ) : ℂ) / 3 * (1 - q ^ (2 * N)) -
          ∑ k ∈ Finset.Icc 1 ((2 * N + 1) / 2), 1 / (1 - q ^ (3 * k - 2)) -
          (2 * ((2 * N : ℕ) : ℂ) - 1 + (-1 : ℂ) ^ (2 * N)) / 4 =
        1 / 3 + (3 * ((2 * N : ℕ) : ℂ) + 1) / 6 * q ^ (2 * (2 * N))) ↔
      (q ^ (2 * N) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) +
          2 * (N : ℂ) / 3 * (1 - q ^ (2 * N)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) - (N : ℂ) =
        1 / 3 - ((N : ℂ) + 1 / 6) * q ^ N)) ∧
    ((q ^ (2 * N) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) +
          2 * (N : ℂ) / 3 * (1 - q ^ (2 * N)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) - (N : ℂ) =
        1 / 3 - ((N : ℂ) + 1 / 6) * q ^ N) ↔
      (let ω : ℂ := q ^ N
       ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 N, q ^ (2 * k - 1) / (1 - q ^ (6 * k - 3)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
        -(N : ℂ) / 3 * (1 + ω) + 1 / 3 - ω / 6)) := by
  have hq3N : q ^ (3 * N) = -1 := isPrimitiveRoot_pow_three_mul_eq_neg_one hN hq
  constructor
  · have hsign2N : (-1 : ℂ) ^ (2 * N) = 1 := Even.neg_one_pow ⟨N, by ring⟩
    have hdiv : (2 * N + 1) / 2 = N := by omega
    have hq4N : q ^ (2 * (2 * N)) = -q ^ N := by
      rw [show 2 * (2 * N) = 3 * N + N by ring, pow_add, hq3N, neg_one_mul]
    rw [even_half_pow_sum_eq hN hq, hdiv, hsign2N, hq4N]
    push_cast
    constructor <;> intro h <;> linear_combination h
  · dsimp only
    set ω : ℂ := q ^ N
    have hω2 : q ^ (2 * N) = ω ^ 2 := by simp only [ω, ← pow_mul]; congr 1; ring
    have hω_ne_neg1 : ω + 1 ≠ 0 := by
      intro h0
      have hω_eq : ω = -1 := eq_neg_of_add_eq_zero_left h0
      have hq2N : q ^ (2 * N) = 1 := by rw [hω2, hω_eq]; norm_num
      exact hq.pow_ne_one_of_pos_of_lt (by omega : 2 * N ≠ 0) (by omega) hq2N
    have hω_cyclo : ω ^ 2 - ω + 1 = 0 := by
      have hω3 : ω ^ 3 + 1 = 0 := by
        have : ω ^ 3 = q ^ (3 * N) := by simp only [ω, ← pow_mul]; congr 1; ring
        rw [this, hq3N]; ring
      have hfac : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left hω_ne_neg1
    rw [hω2]
    constructor <;> intro h
    · linear_combination h + 2 * (N : ℂ) / 3 * hω_cyclo
    · linear_combination h - 2 * (N : ℂ) / 3 * hω_cyclo

private lemma odd_half_pow_sum_eq {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    (-1 : ℂ) ^ (2 * N - 1 - 1) / 2 *
        ∑ k ∈ Finset.Icc 1 (2 * N - 1 - 1),
          q ^ (((k * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
            (1 + q ^ (((3 * k : ℕ) : ℂ) / 2)) +
      1 / 2 *
        ∑ k ∈ Finset.Icc 1 (2 * N - 1 - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
            (1 - q ^ (((3 * k : ℕ) : ℂ) / 2)) =
    q ^ (2 * N - 1) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
      ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) := by
  have hqM : q ^ (3 * (2 * N - 1)) = 1 := hq.pow_eq_one
  let w : ℂ := q ^ ((2 : ℂ)⁻¹)
  have hw_sq : w ^ 2 = q := Complex.cpow_ofNat_inv_pow q 2
  have hw_even (r : ℕ) : w ^ (2 * r) = q ^ r := by rw [pow_mul, hw_sq]
  have hw_half (m : ℕ) : q ^ (((m : ℕ) : ℂ) / 2) = w ^ m := by
    rw [div_eq_mul_inv, Complex.cpow_nat_mul]
  have hsign_even : (-1 : ℂ) ^ (2 * N - 1 - 1) = 1 := Even.neg_one_pow ⟨N - 1, by omega⟩
  rw [hsign_even, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [sum_Icc_two_mul_sub_two_split _ hN, add_comm]
  congr 1
  · have hodd_sum :
        (∑ m ∈ Finset.Icc 1 (N - 1),
          (1 / 2 * (q ^ ((((2 * m - 1) * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
                (1 + q ^ (((3 * (2 * m - 1) : ℕ) : ℂ) / 2))) +
            1 / 2 * ((-1 : ℂ) ^ (2 * m - 1) *
                q ^ ((((2 * m - 1) * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
              (1 - q ^ (((3 * (2 * m - 1) : ℕ) : ℂ) / 2))))) =
        ∑ m ∈ Finset.Icc 1 (N - 1),
          -q ^ ((2 * m - 1) * (3 * N + 1)) / (1 - q ^ (3 * (2 * m - 1))) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
      rw [hw_half, hw_half, Odd.neg_one_pow ⟨m - 1, by omega⟩]
      have hden : 1 - q ^ (3 * (2 * m - 1)) ≠ 0 :=
        sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      have hfac : 1 - q ^ (3 * (2 * m - 1)) =
          (1 - w ^ (3 * (2 * m - 1))) * (1 + w ^ (3 * (2 * m - 1))) := by
        have : q ^ (3 * (2 * m - 1)) = (w ^ (3 * (2 * m - 1))) ^ 2 := by
          rw [← pow_mul, mul_comm _ 2, hw_even]
        rw [this]; ring
      have hd1 : 1 - w ^ (3 * (2 * m - 1)) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hden)
      have hd2 : 1 + w ^ (3 * (2 * m - 1)) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hden)
      have hnum : w ^ ((2 * m - 1) * (3 * (2 * N - 1) + 2)) * w ^ (3 * (2 * m - 1)) =
          q ^ ((2 * m - 1) * (3 * N + 1)) := by
        have hexp : (2 * m - 1) * (3 * (2 * N - 1) + 2) + 3 * (2 * m - 1) =
            2 * ((2 * m - 1) * (3 * N + 1)) := by
          have h2m : 1 ≤ 2 * m := by omega
          have h2N : 1 ≤ 2 * N := by omega
          zify [h2m, h2N]
          ring
        rw [← pow_add, hexp, hw_even]
      have hstep :
          1 / 2 * (w ^ ((2 * m - 1) * (3 * (2 * N - 1) + 2)) /
                (1 + w ^ (3 * (2 * m - 1)))) +
              1 / 2 * (-1 * w ^ ((2 * m - 1) * (3 * (2 * N - 1) + 2)) /
                (1 - w ^ (3 * (2 * m - 1)))) =
            -(w ^ ((2 * m - 1) * (3 * (2 * N - 1) + 2)) * w ^ (3 * (2 * m - 1))) /
              ((1 - w ^ (3 * (2 * m - 1))) * (1 + w ^ (3 * (2 * m - 1)))) := by
        set A : ℂ := w ^ ((2 * m - 1) * (3 * (2 * N - 1) + 2))
        set B : ℂ := w ^ (3 * (2 * m - 1))
        field_simp [hd1, hd2]
        ring
      rw [hstep, hnum, ← hfac, neg_div]
    rw [hodd_sum, sum_Icc_reflect _ (N - 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    have hsub : N - 1 + 1 - k = N - k := by omega
    rw [hsub]
    have hden_k : 1 - q ^ (6 * k) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hden_Nk : 1 - q ^ (3 * (2 * (N - k) - 1)) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hq_compl_den : q ^ (3 * (2 * (N - k) - 1)) * q ^ (6 * k) = 1 := by
      rw [← pow_add,
        show 3 * (2 * (N - k) - 1) + 6 * k = 3 * (2 * N - 1) by omega, hqM]
    have hq_compl_num :
        q ^ ((2 * (N - k) - 1) * (3 * N + 1)) * q ^ (6 * k) = q ^ (2 * N - 1) * q ^ k := by
      have hexp : (2 * (N - k) - 1) * (3 * N + 1) + 6 * k =
          (N - k) * (3 * (2 * N - 1)) + (2 * N - 1 + k) := by
        have hNk1 : 1 ≤ 2 * (N - k) := by omega
        have h2N1 : 1 ≤ 2 * N := by omega
        have hNk : k ≤ N := by omega
        zify [hNk1, h2N1, hNk]
        ring
      rw [← pow_add, hexp, pow_add, pow_mul', hqM, one_pow, one_mul, pow_add]
    rw [← mul_div_assoc, div_eq_div_iff hden_Nk hden_k]
    set P : ℂ := q ^ ((2 * (N - k) - 1) * (3 * N + 1))
    set Q : ℂ := q ^ (3 * (2 * (N - k) - 1))
    calc
      (-P) * (1 - q ^ (6 * k))
        = -P * 1 + P * q ^ (6 * k) := by ring
      _ = -P * (Q * q ^ (6 * k)) + q ^ (2 * N - 1) * q ^ k := by
        rw [← hq_compl_den, hq_compl_num]
      _ = -(P * q ^ (6 * k)) * Q + q ^ (2 * N - 1) * q ^ k := by ring
      _ = -(q ^ (2 * N - 1) * q ^ k) * Q + q ^ (2 * N - 1) * q ^ k := by rw [hq_compl_num]
      _ = q ^ (2 * N - 1) * q ^ k * (1 - Q) := by ring
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    rw [hw_half, hw_half,
      show 2 * m * (3 * (2 * N - 1) + 2) = 2 * (m * (3 * (2 * N - 1)) + 2 * m) by ring,
      hw_even, show 3 * (2 * m) = 2 * (3 * m) by ring, hw_even,
      pow_add, pow_mul', hqM, one_pow, one_mul,
      Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    have hden6 : 1 - q ^ (6 * m) ≠ 0 :=
      sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hfac : 1 - q ^ (6 * m) = (1 - q ^ (3 * m)) * (1 + q ^ (3 * m)) := by
      rw [show 6 * m = 3 * m * 2 by ring, pow_mul]; ring
    have hd1 : 1 - q ^ (3 * m) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hden6)
    have hd2 : 1 + q ^ (3 * m) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hden6)
    rw [hfac]
    field_simp
    ring

/-- Odd-order reduction ($n = 2N - 1$, $N > 0$): for a complex primitive $(3(2N - 1))$-th root of
unity $q$, the transformed $(3n)$-sum identity at $n = 2N - 1$ is equivalent to the rational
$q$-power identity `(b)` and, setting $\omega = -q^{2(2N-1)}$, to the target identity
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^{N-1} \frac{q^{2k}}{1 - q^{6k}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k-2}} = -\frac{N}{3}(1 + \omega)$. -/
theorem main3n_new_odd_iff {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    (((-1 : ℂ) ^ (2 * N - 1 - 1) / 2 *
            ∑ k ∈ Finset.Icc 1 (2 * N - 1 - 1),
              q ^ (((k * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
                (1 + q ^ (((3 * k : ℕ) : ℂ) / 2)) +
          1 / 2 *
            ∑ k ∈ Finset.Icc 1 (2 * N - 1 - 1),
              (-1 : ℂ) ^ k * q ^ (((k * (3 * (2 * N - 1) + 2) : ℕ) : ℂ) / 2) /
                (1 - q ^ (((3 * k : ℕ) : ℂ) / 2)) +
          ((2 * N - 1 : ℕ) : ℂ) / 3 * (1 - q ^ (2 * N - 1)) -
          ∑ k ∈ Finset.Icc 1 ((2 * N - 1 + 1) / 2), 1 / (1 - q ^ (3 * k - 2)) -
          (2 * ((2 * N - 1 : ℕ) : ℂ) - 1 + (-1 : ℂ) ^ (2 * N - 1)) / 4 =
        1 / 3 + (3 * ((2 * N - 1 : ℕ) : ℂ) + 1) / 6 * q ^ (2 * (2 * N - 1))) ↔
      (q ^ (2 * N - 1) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) +
          (2 * (N : ℂ) - 1) / 3 * (1 - q ^ (2 * N - 1)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) - ((N : ℂ) - 1) =
        1 / 3 + ((N : ℂ) - 1 / 3) * q ^ (2 * (2 * N - 1)))) ∧
    ((q ^ (2 * N - 1) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) +
          (2 * (N : ℂ) - 1) / 3 * (1 - q ^ (2 * N - 1)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) - ((N : ℂ) - 1) =
        1 / 3 + ((N : ℂ) - 1 / 3) * q ^ (2 * (2 * N - 1))) ↔
      (let ω : ℂ := -q ^ (2 * (2 * N - 1))
       ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
          ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) -
          ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
        -(N : ℂ) / 3 * (1 + ω))) := by
  have hqM : q ^ (3 * (2 * N - 1)) = 1 := hq.pow_eq_one
  constructor
  · have hsign_odd : (-1 : ℂ) ^ (2 * N - 1) = -1 := Odd.neg_one_pow ⟨N - 1, by omega⟩
    have hdiv : (2 * N - 1 + 1) / 2 = N := by omega
    have hcast2N1 : ((2 * N - 1 : ℕ) : ℂ) = 2 * (N : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [odd_half_pow_sum_eq hN hq, hdiv, hsign_odd, hcast2N1]
    constructor <;> intro h <;> linear_combination h
  · dsimp only
    set ω : ℂ := -q ^ (2 * (2 * N - 1))
    have hω_sq : ω ^ 2 = q ^ (2 * N - 1) := by
      have : (-q ^ (2 * (2 * N - 1))) ^ 2 = q ^ (3 * (2 * N - 1) + (2 * N - 1)) := by
        rw [neg_sq, ← pow_mul]
        congr 1; omega
      rw [show ω ^ 2 = (-q ^ (2 * (2 * N - 1))) ^ 2 from rfl, this, pow_add, hqM, one_mul]
    have hω_ne_neg1 : ω + 1 ≠ 0 := by
      intro h0
      have hq2 : q ^ (2 * (2 * N - 1)) = 1 := by linear_combination -h0
      exact hq.pow_ne_one_of_pos_of_lt (by omega : 2 * (2 * N - 1) ≠ 0) (by omega) hq2
    have hω_cyclo : ω ^ 2 - ω + 1 = 0 := by
      have hω3 : ω ^ 3 + 1 = 0 := by
        have : (-q ^ (2 * (2 * N - 1))) ^ 3 = -((q ^ (3 * (2 * N - 1))) ^ 2) := by
          rw [Odd.neg_pow ⟨1, by ring⟩, ← pow_mul, ← pow_mul]
          congr 2; ring
        rw [show ω ^ 3 = (-q ^ (2 * (2 * N - 1))) ^ 3 from rfl, this, hqM, one_pow]; ring
      have hfac : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left hω_ne_neg1
    have hq_negω : q ^ (2 * (2 * N - 1)) = -ω := by simp [ω]
    rw [← hω_sq, hq_negω]
    constructor <;> intro h
    · linear_combination h + (2 * (N : ℂ) - 1) / 3 * hω_cyclo
    · linear_combination h - (2 * (N : ℂ) - 1) / 3 * hω_cyclo

end Main3nReductions

end Papers.arxiv_2406_12332
